"""Stage 8: model roster, presets, routing. AuthorityEffect: None.
holds_on: roster.yaml is the single source (plan roster rows, 2026-12-24);
paid models refused before any call without allow_paid; free-tier fallback in
roster order; rate-limit backoff via injectable sleeper; exact int cost ledger
(free=0); empty content is a typed failure triggering fallback; a short-seat-only
model (GLM flash, 1024 cap) cannot take constructor/consolidator; consolidator
family != constructor family. Keys are never read or printed here.
Does not establish: that any listed model exists or answers; no live call is made by tests.
"""
from __future__ import annotations
from dataclasses import dataclass
from pathlib import Path
from .errors import Refusal, ProviderFailure, load_yaml_text, require_int, require_str, check_keys
LONG_SEATS={"constructor","consolidator"}
@dataclass
class RosterEntry:
    id:str; provider:str; cost_class:str; family:str
    max_output_tokens:int|None=None; short_seats_only:bool=False; cost_units:int=0
    @property
    def key(self): return f"{self.provider}:{self.id}"
    @property
    def paid(self): return self.cost_class!="free"
class Roster:
    def __init__(self, entries, presets):
        self.entries=entries; self.presets=presets
        self._by_key={}
        for e in entries:
            if e.key in self._by_key: raise Refusal("DUPLICATE_ROSTER_ENTRY",e.key)
            self._by_key[e.key]=e
    def resolve(self, ref):
        require_str(ref,"model ref",nonempty=True)
        if ref in self._by_key: return self._by_key[ref]
        hits=[e for e in self.entries if e.id==ref]
        if len(hits)==1: return hits[0]
        if not hits: raise Refusal("UNKNOWN_MODEL",ref)
        raise Refusal("AMBIGUOUS_MODEL",f"{ref} on {[e.provider for e in hits]}; use provider:id")
    def preset(self, name="default"):
        if name not in self.presets: raise Refusal("UNKNOWN_PRESET",name)
        seats={}
        for seat,ref in self.presets[name].items():
            e=self.resolve(ref)
            if e.short_seats_only and seat in LONG_SEATS:
                raise Refusal("SHORT_SEAT_ONLY",f"{e.key} (max_output_tokens={e.max_output_tokens}) cannot be {seat}")
            seats[seat]=e
        if "constructor" in seats and "consolidator" in seats:
            if seats["constructor"].family==seats["consolidator"].family:
                raise Refusal("SAME_FAMILY",f"constructor/consolidator family {seats['constructor'].family}")
        return seats
    def free_entries(self): return [e for e in self.entries if not e.paid]
def parse_roster(d):
    check_keys(d,{"models","presets"},"roster")
    entries=[]
    for m in d.get("models",[]):
        check_keys(m,{"id","provider","cost_class","family","max_output_tokens","short_seats_only","cost_units"},"model")
        e=RosterEntry(require_str(m.get("id"),"id",nonempty=True),
                      require_str(m.get("provider"),"provider",nonempty=True),
                      require_str(m.get("cost_class"),"cost_class",nonempty=True),
                      require_str(m.get("family"),"family",nonempty=True),
                      m.get("max_output_tokens"), bool(m.get("short_seats_only",False)),
                      require_int(m.get("cost_units",0),"cost_units"))
        if e.max_output_tokens is not None: require_int(e.max_output_tokens,"max_output_tokens")
        if e.cost_units<0 or (not e.paid and e.cost_units!=0):
            raise Refusal("COST_UNITS",f"{e.key}: free must be 0, paid >= 0")
        entries.append(e)
    if not entries: raise Refusal("ROSTER_EMPTY","no models")
    presets=d.get("presets",{})
    if not isinstance(presets,dict): raise Refusal("TYPE_ERROR","presets must be mapping")
    r=Roster(entries,presets)
    for name in presets: r.preset(name)  # validate all presets eagerly
    return r
def load_roster(path): return parse_roster(load_yaml_text(Path(path).read_text(encoding="utf-8"),"ROSTER_YAML"))
class RoutingProvider:
    """inner(entry, prompt) -> (text, usage). Raises ProviderFailure on failure."""
    def __init__(self, roster, inner, allow_paid=False, sleeper=lambda s: None, max_rate_retries=2):
        self.roster=roster; self.inner=inner; self.allow_paid=allow_paid
        self.sleeper=sleeper; self.max_rate_retries=max_rate_retries
        self.ledger=[]; self.delays=[]
    def total_cost_units(self): return sum(e["cost_units"] for e in self.ledger)
    def call(self, seat, model_ref, prompt):
        primary=self.roster.resolve(model_ref)
        if primary.short_seats_only and seat in LONG_SEATS:
            raise Refusal("SHORT_SEAT_ONLY",f"{primary.key} cannot be {seat}")
        if primary.paid and not self.allow_paid:
            raise ProviderFailure("paid_refused",f"{primary.key} is {primary.cost_class}; allow_paid required")
        order=[primary]+[e for e in self.roster.entries if e.key!=primary.key and (not e.paid or self.allow_paid)]
        errors=[]
        for entry in order:
            attempt=0
            while True:
                try:
                    text,usage=self.inner(entry,prompt)
                except ProviderFailure as e:
                    errors.append(f"{entry.key}: {e.kind}")
                    if e.kind=="rate_limit" and attempt<self.max_rate_retries:
                        delay=2**attempt; self.delays.append(delay); self.sleeper(delay); attempt+=1; continue
                    break
                if not isinstance(text,str) or not text.strip():
                    errors.append(f"{entry.key}: empty_content"); break
                self.ledger.append({"seat":seat,"model":entry.key,"cost_units":entry.cost_units,
                                    "usage":usage or {},"authority_effect":None})
                return {"text":text,"usage":usage or {},"model":entry.key,"cost_units":entry.cost_units}
        raise ProviderFailure("provider_error","all models failed: "+"; ".join(errors))
