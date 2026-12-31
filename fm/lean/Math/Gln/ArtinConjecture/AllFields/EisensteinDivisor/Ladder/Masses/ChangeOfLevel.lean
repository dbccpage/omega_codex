import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Masses.Family
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Masses.Levels
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symbol
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Level
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Step
noncomputable section
namespace ArtinAllFields.EisensteinLadder.MassSymbols
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m j : ℕ} {A : Set (Place p)} {S T V : F.Lev} {γ : 𝔾 p → ℤ_[p]} {f : 𝔾 p → ℤ} {ψ : F.G → ZMod p}

variable (Th n m) in
structure Ctx : Prop where
  H : Hyp Th n
  mode : Mode Th n 0
  hA : PartA Th (n + 1)
  ord : NuOrd n Th m

variable (σ : Site Th n A S)

theorem sym_iff {r s} : σ.IsSym 0 0 r s ↔ r = σ.Γ.c s := by simp [Site.IsSym, sub_eq_zero]

theorem form_iff {f : Fam F O n} {s} : σ.IsSym 0 0 (σ.form m (fun _ : Unit => 1) fun _ => f) s ↔ σ.Γ.lead m (σ.val f) = σ.Γ.c s := by
  simp [sym_iff, Site.form]

theorem lead_mul (H : Hyp Th n) {r s} (h : σ.t ^ m ∣ r) (e : σ.Γ.lead m r = σ.Γ.c s) (d : ℕ) : σ.Γ.lead m (d * r) = σ.Γ.c (d * s) := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, ← e, mul_left_comm, σ.lead_eq H, σ.lead_eq H, map_mul, map_natCast, map_natCast, mul_assoc]

include σ in
theorem full : S.Full := σ.Γ.ready.large.toFull
include σ in
theorem base : F.IsBase (n + 2) A := σ.Γ.ready.base

variable (X : Ctx Th n m)
include X σ

variable (j) in
theorem nuFam_ok_of_axis (hγ : Axis S γ) (hf : IsTestFn S f) : Fam.Ok Th (nuFam F n Th γ j f) S S := ok j X.H X.hA (base σ).f1 hγ hf fun _ a b => (b a).elim

variable (j) in
theorem exists_sym (hγ : Axis S γ) (hf : IsTestFn S f) : ∃ s, σ.Γ.lead m (nu Th γ j f σ.Γ.x) = σ.Γ.c s ∧ σ.IsBlindFlagInvariantSymbol 0 s ∧
    ∀ ξ β, IsSymmetry σ.𝒜.P ξ β → ξ s - m * β * s ∈ σ.ideal 0 := by
  obtain ⟨B, _, l, h⟩ := σ.exists_isSym_form X.H _ (hγ.fresh (full σ))
  obtain ⟨s, h, b⟩ := h X.mode (fun _ : Unit => 1) (fun _ => nuFam F n Th γ j f) m 0 (fun _ => ok j X.H X.hA (base σ).f1 hγ hf l)
    (fun T τ a b _ => X.ord τ γ j f (axis_le hγ a fun w m => l w (b m)) (hf.mono le_rfl a)) (by simp)
  exact ⟨s, (form_iff σ).1 h, b, fun ξ β k => by simpa using Site.IsSym.weight X.H σ h (w := 0) k (by simp)⟩

theorem exists_high (le : S ≤ T) (d : T.IsDeep) : BaseChange₃.HoldsAtLargerLevel T fun V _ => Dom n A S V ∧ Nonempty (Site Th n A V) :=
  exists_level_dom σ.Γ.ready le d fun _ _ d => (exists_larger_level_ready_std (base σ) d).mono Filter.univ_mem fun _ _ _ => Site.nonempty X.H

variable [IsLocalRing R] [IsArtinianRing R] [Algebra O R] {P : GPt F (n + 1) R}

variable (m P) in
def SymbolVanishesAt (r : σ.Γ.X) : Prop := σ.t ^ m ∣ r ∧ ∃ s, σ.Γ.lead m r = σ.Γ.c s ∧ ∀ y : σ.𝒜.A →ₐ[O] R, σ.IsPoint 0 y → σ.𝒜.P.map y = P → y s = 0

variable (Th A m γ j P) in
def MassSymbolsVanish : Prop := ∀ {T : F.Lev} (τ : Site Th n A T) f, Axis T γ → IsTestFn T f → SymbolVanishesAt m τ P (nu Th γ j f τ.Γ.x)

theorem dead_sum_of_forall {ι : Type} [Fintype ι] {r : ι → σ.Γ.X} (h : ∀ i, SymbolVanishesAt m σ P (r i)) : SymbolVanishesAt m σ P (∑ i, r i) := by
  refine Finset.sum_induction _ _ ?_ ⟨dvd_zero _, 0, by simpa using σ.lead_eq (m := m) X.H 0, by simp⟩ fun i _ => h i
  rintro _ _ ⟨⟨a, rfl⟩, s, e, u⟩ ⟨⟨b, rfl⟩, t, e', v⟩
  rw [← mul_add]
  exact ⟨⟨_, rfl⟩, s + t, by rw [map_add, ← e, ← e', σ.lead_eq X.H, σ.lead_eq X.H, σ.lead_eq X.H, map_add, add_mul], fun y a b => by simp [u y a b, v y a b]⟩

omit X in
theorem point_comp (τ : Site Th n A T) {π : τ.𝒜.A →ₐ[O] σ.𝒜.A} (l : IsLocalHom π.toRingHom) (e : τ.𝒜.P.map π = σ.𝒜.P) {y : σ.𝒜.A →ₐ[O] R} (h : σ.IsPoint 0 y) :
    τ.IsPoint 0 (y.comp π) ∧ τ.𝒜.P.map (y.comp π) = σ.𝒜.P.map y :=
  ⟨⟨⟨fun a u => l.1 a (h.1.1 _ u)⟩, h.c, (congrArg (fun P => y (P.t (.last n))) e).trans h.t⟩, by rw [← e]; rfl⟩

theorem dead_val_of_dom {τ : Site Th n A T} (D : Dom n A S T) {f} (o : Fam.Ok Th f S T) (h : SymbolVanishesAt m τ P (τ.val f)) : SymbolVanishesAt m σ P (σ.val f) := by
  obtain ⟨π, l, e, a, b⟩ := D.exists_lower X.H σ τ
  obtain ⟨d, s, h, z⟩ := h
  exact ⟨a f m o d, π s, (form_iff σ).1 (b X.mode _ _ m 0 (fun _ => o) (fun _ => d) s ((form_iff τ).2 h)), fun y u v =>
    z _ (point_comp σ τ l e u).1 ((point_comp σ τ l e u).2.trans v)⟩

theorem symbolVanishesAt_of_step {P' : GPt F' (n + 1) R} (r : ResStep A ψ P P') {S' : F'.Lev} (pt : IsLocPt (.std F' A) S' P') (sub : S'.set ⊆ S.set) (t : P'.t (.last n) = 0)
    (ih : MassSymbolsVanish Th m j A γ P') (hψ : ψ ∈ S.homs (ZMod p)) (onto : ∃ g ∈ F'.G, γ g = 1) (hγ : Axis S γ) (hf : IsTestFn S f) (d : ℕ)
    (pull : ∀ T, S ≤ T → ∀ hs : T.HasStep (T.above r.step.le) ψ, Axis T γ → Axis (T.above r.step.le) γ →
      ∃ f', IsTestFn (T.above r.step.le) f' ∧ Fam.IsPull Th (fun _ _ _ _ x => d * nu Th γ j f x) (nuFam F' n Th γ j f') hs) :
    SymbolVanishesAt m σ P (d * nu Th γ j f σ.Γ.x) := by
  obtain ⟨T, le, l, D, τ, τ', hs, tr⟩ := exists_level_dom σ.Γ.ready le_rfl σ.Γ.ready.deep
    (fun V le d => exists_larger_level_transports X.H (base σ) r.step d (S.homs_mono le hψ)) _ (hγ.fresh (full σ))
  have ax := axis_le hγ le l
  have ax' := ax.step r.step hs.mem onto
  have te : IsTestFn T f := hf.mono le_rfl le
  obtain ⟨f', te', pull⟩ := pull T le hs ax ax'
  obtain ⟨o', s', e', z⟩ := ih τ' f' ax' te'
  obtain ⟨s, e, -⟩ := exists_sym j τ X ax te
  have o := X.ord τ γ j f ax te
  replace e := lead_mul τ X.H o e d
  have : CA.IsCNL R := {}
  obtain ⟨y', ⟨lo, q⟩, -⟩ := τ'.existsUnique_hom (locPt_mono pt (sub.trans le))
  have u' : τ'.IsPoint 0 y' := ⟨lo, Nat.cast_zero, (congrArg (·.t (.last n)) q).trans t⟩
  refine dead_val_of_dom σ X (τ := τ) D (ok_natCast_mul (ok j X.H X.hA (base σ).f1 hγ hf l) d) ⟨o.mul_left _, _, e, fun y u v => .trans ?_ (z y' u' q)⟩
  exact tr X.mode (fun _ : Unit => 1) _ _ m 0 (by simp [Coef.IsSupportedOnFieldGroup]) (fun _ => ok_natCast_mul (nuFam_ok_of_axis j τ X ax te) d) (fun _ => nuFam_ok_of_axis j τ' X ax' te') (fun _ => pull)
    (fun _ => o.mul_left _) (fun _ => o') _ _ ((form_iff τ).2 e) ((form_iff τ').2 e') y y' u u' (by rwa [v, q])

omit σ in
theorem dies_of_actsFreely (hj : ¬ p ∣ j) (deep : S.IsDeep) (al : S.set ⊆ nonvanishingPlaces γ F) {K : ZMod p → Fld E} {P' : ∀ a, GPt (K a) (n + 1) R}
    (r : ∀ a, ResStep A (fun g => ψ g - a * PadicInt.toZMod (γ g)) P (P' a)) (pt : ∀ a, IsLocPt (.std _ A) (S.above (r a).step.le) (P' a))
    (t : ∀ a, (P' a).t (.last n) = 0) (ke : ∀ a, Keeps γ F (K a)) (fr : ∀ a, ActsFreely γ F (K a)) (ih : ∀ a, MassSymbolsVanish Th m j A γ (P' a)) : MassSymbolsVanish Th m j A γ P := by
  intro T τ f hγ hf
  choose U dU aU l hl s ms e using fr
  have lv a := nonvanishingPlaces_eq_and_isStable (axis_iff.1 hγ).1 (r a).step.le
  choose B dB aB sub hψ using fun a => exists_level (r a).step (lv a).2 (ke a).unram (dU a) ((aU a).trans (lv a).1.le)
  obtain ⟨V, ⟨dV, aV⟩, le⟩ : ∃ V : F.Lev, (V.IsDeep ∧ V.set ⊆ nonvanishingPlaces γ F) ∧ T ⊔ S ⊔ Finset.univ.sup' Finset.univ_nonempty B ≤ V := by
    have c : SupClosed {V : F.Lev | V.IsDeep ∧ V.set ⊆ nonvanishingPlaces γ F} := fun _ a _ b => ⟨fun w m => Or.elim m (a.1 w) (b.1 w), Set.union_subset a.2 b.2⟩
    exact ⟨_, c (c ⟨τ.Γ.ready.deep, hγ.subset (full τ)⟩ ⟨deep, al⟩) (c.finsetSup'_mem _ fun a _ => ⟨dB a, aB a⟩), le_rfl⟩
  obtain ⟨W, le', new, D, ⟨ω⟩⟩ := exists_high τ X (le_sup_left.trans (le_sup_left.trans le)) dV _ (hγ.fresh (full τ))
  obtain ⟨⟨lT, lS⟩, lB⟩ : (T ≤ W ∧ S ≤ W) ∧ ∀ a, B a ≤ W := by simpa using le.trans le'
  have aW w m (_ : w ∉ T) : w ∈ nonvanishingPlaces γ F := (em (w ∈ V)).elim (aV ·) (new w m)
  have ax := axis_le hγ lT aW
  have te : IsTestFn W f := hf.mono le_rfl lT
  have f1 := (base τ).f1
  have mem a := (B a).homs_mono (lB a) (hψ a)
  refine dead_val_of_dom τ X (τ := ω) D (ok j X.H X.hA f1 hγ hf aW) ?_
  rw [Site.val, nuFam, nu_fan X.H X.hA f1 (ω.onChain X.H) ax hj te Function.injective_id (fun a => (r a).step) mem fun _ _ => ⟨_, rfl⟩]
  refine dead_sum_of_forall ω X fun a => ?_
  have := symbolVanishesAt_of_step ω X (r a) (pt a) lS (t a) (ih a) (mem a) (ke a).onto ax (test_step te (full ω) (r a).step (mem a)) 1
  simp only [Nat.cast_one, one_mul] at this
  exact this fun Z le hs u v => exists_pull X.H X.hA f1 hs u v hj (te.mono le_rfl le) ((U a).homs_mono (fun _ m => le (lB a (sub a m))) (hl a)) (ms a) (e a)

end ArtinAllFields.EisensteinLadder.MassSymbols
