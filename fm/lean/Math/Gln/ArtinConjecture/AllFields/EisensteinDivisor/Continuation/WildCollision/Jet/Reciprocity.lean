import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Arrows
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.LocalInvariants
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p]

variable (F k) in
structure Dat where
  v : F.Prime
  ℓ : F.G →* k
  (b c e : F.G → k)
  (s s' : F.Prime → k)

variable (A S) in
structure Coll (X : Dat F k) : Prop where
  hp : (p : A) ∈ nonunits A
  f1 : F.F1
  full : S.Full
  deep : S.IsDeep
  wild : Wild X.v
  cont : IsCont A X.ℓ
  unr : ∀ g ∈ inertiaOff F.G S.set, X.ℓ g = 1
  inf : ∃ g, F.ε g = 1 ∧ ¬ IsOfFinOrder (X.ℓ g)
  triv : ∀ g ∈ Dec X.v, X.ℓ g = 1
  ne : ∀ w ∈ S.primes, w ≠ X.v → ∃ g ∈ Dec w, X.ℓ g ≠ 1
  hb : Coc S A X.ℓ X.b
  hc : Coc S A (fun g => (X.ℓ g)⁻¹) X.c
  sb : ∀ w, Wild w → up w = up X.v → Spl X.ℓ X.b w (X.s w) ∧ ∀ g ∈ Tors w, X.e g + X.s w * X.c g = 0
  sc : ∀ w, Wild w → up w ≠ up X.v → Spl (fun g => (X.ℓ g)⁻¹) X.c w (X.s' w) ∧ ∀ g ∈ Tors w, X.e g = X.s' w * ((X.ℓ g)⁻¹ * X.b g)
  e_map_mul : ∀ g h, X.e (g * h) = X.e g + X.e h + (X.ℓ g)⁻¹ * X.b g * X.c h
  econt : IsCont A X.e
  e_unramified : ∀ g ∈ inertiaOff F.G S.set, X.e g = 0
  nb : ∀ x m, (∀ g, F.ε g = 1 → x * X.b g = X.ℓ g * m - m) → x = 0 ∧ m = 0
  tors : ∀ g ∈ Tors X.v, X.c g = 0
  nc : ∃ g ∈ Dec X.v, F.ε g = 1 ∧ X.c g ≠ 0
  gen : ∀ ξ, ξ = cst k F.σ ∨ ξ = X.c → ∀ β (t : F.Prime → k) a, Coc S A X.ℓ β → (∀ w, Wild w → up w = up X.v → w ≠ X.v → Spl X.ℓ β w (t w)) →
    (∀ g ∈ Dec X.v, β g = ξ g * a) → a = 0 ∧ ∃ x m, ∀ g, β g = x * X.b g + (X.ℓ g * m - m)

theorem off_anti (l : S ≤ T) {g} (h : g ∈ inertiaOff F.G T.set) : g ∈ inertiaOff F.G S.set := h.imp fun _ h => ⟨fun a => h.1 (l a), h.2⟩
theorem Coc.mono {R : Type} [CommRing R] [Algebra A R] {L b : F.G → R} (h : Coc S A L b) (l : S ≤ T) : Coc T A L b :=
  ⟨h.mul, h.cont, fun g m => h.unr g (off_anti l m)⟩

namespace Coll
variable {X : Dat F k} (H : Coll S A X)
include H

theorem mono (l : S ≤ T) (dp : T.IsDeep) (sp : ∀ w ∈ T, w ∉ S → ∃ g : F.G, ↑g ∈ w.D ∧ X.ℓ g ≠ 1) : Coll T A X :=
  { H with
    full := BaseChange₃.full_mono H.full (dp.deepLE l), deep := dp, unr g m := H.unr g (off_anti l m), e_unramified g m := H.e_unramified g (off_anti l m)
    hb := H.hb.mono l, hc := H.hc.mono l
    ne w m n := (em (w.place ∈ S)).elim (fun h => H.ne w (S.mem_primes.2 h) n) (sp _ (T.mem_primes.1 m))
    gen ξ e β t a h := H.gen ξ e β t a ⟨h.mul, h.cont, fun g ⟨w, n, m⟩ => (em (w ∈ T)).elim (fun t => by
      obtain ⟨x, hx, ne⟩ := sp w t n
      obtain ⟨s, hs⟩ := h.deep ((dp.deepLE l).deep w t n) hx (sub_ne_zero.2 ne).isUnit
      simp [hs g (w.I_le_D m), H.unr g ⟨w, n, m⟩]) fun t => h.unr g ⟨w, t, m⟩⟩ }

theorem tame {w} (m : w ∈ S.primes) (h : ¬ Wild w) : Deep w ∧ ∃ g ∈ Dec w, X.ℓ g ≠ 1 :=
  ⟨(H.deep _ (S.mem_primes.1 m)).resolve_left h, H.ne w m fun e => h (e ▸ H.wild)⟩

theorem arr {R : Type} [CommRing R] [Algebra A R] {L b : F.G → R} (h : Coc S A L b) (u : ∀ g, X.ℓ g ≠ 1 → IsUnit (L g - 1)) {d} {s : F.Prime → R}
    (hs : ∀ w, Wild w → up w = d → Spl L b w (s w)) : ∃ t, Arr S A d L b t ∧ ∀ w, Wild w → t w = s w := by
  have K (w) (m : w ∈ S.primes) (n : ¬ Wild w) : ∃ t, Spl L b w t := let ⟨d, g, a, b⟩ := H.tame m n; h.deep d a (u g b)
  choose! t ht using K
  exact ⟨fun w => if Wild w then s w else t w, ⟨h, fun w m e => by split_ifs with a; exacts [hs w a e, ht w m a]⟩, fun _ h => if_pos h⟩

theorem lhom : LHom A X.v X.c := ⟨fun g m h _ => by simp [H.hc.mul, H.triv g m], H.hc.cont⟩

theorem span {β s t} (hs : Arr S A (up X.v) X.ℓ X.b s) (h : Arr S A (up X.v) X.ℓ β t) :
    ∃ x m, (∀ g, β g = x * X.b g + (X.ℓ g * m - m)) ∧ ∀ w ∈ S.primes, up w = up X.v → w ≠ X.v → t w = x * s w + m := by
  obtain ⟨-, x, m, e⟩ := H.gen _ (.inl rfl) β t 0 h.1 (fun w a b _ => h.spl w (a.mem S) b) fun g m => by simp [h.spl _ (H.wild.mem S) rfl g m, H.triv g m]
  refine ⟨x, m, e, fun w a b n => ?_⟩
  obtain ⟨g, hg, ne⟩ := H.ne w a n
  exact mul_left_cancel₀ (sub_ne_zero.2 ne) (by linear_combination e g - h.spl w a b g hg + x * hs.spl w a b g hg)

open Tate in
theorem recip {ξ : F.G → k} (hξ : LHom A X.v ξ)
    (h : Lifts S A (up X.v) (tw X.ℓ (cst k F.σ)) 0 (fun g => inl (ξ g)) fun w => inr (if w = X.v then 1 else 0)) : Invt A X.v (fun g h => ξ g * X.c h) 0 := by
  obtain ⟨β, t, hβ, ht⟩ := lifts_zero h
  have n0 (g) : X.ℓ g ≠ 0 := ((Group.isUnit g).map X.ℓ).ne_zero
  have σ := cst_hom A k S.σ_mem
  obtain ⟨s, hs, es⟩ := H.arr H.hb (by simp [sub_eq_zero]) fun w a b => (H.sb w a b).1
  obtain ⟨s', hs', es'⟩ := H.arr H.hc (d := !up X.v) (by simp [sub_eq_zero]) fun w a b => (H.sc w a (by simp [b])).1
  obtain ⟨x, m, e1, e2⟩ := H.span (β := fun g => (β g).fst) (t := fun w => (t w).fst) hs
    ⟨⟨by simp [hβ.mul], hβ.cont.map (fstHom A k k).toLinearMap, fun g m => by simp [hβ.unr g m]⟩, fun w a b g m => by simp [ht w a b g m, apply_ite fst]⟩
  obtain ⟨e, he, ec⟩ : ∃ e : F.G → k, (∀ g, e g = x * X.e g - m * X.c g) ∧ IsCont A e :=
    ⟨_, fun _ => rfl, ((IsCont.const x).mul H.econt).sub ((IsCont.const m).mul H.hc.cont)⟩
  have em (g h) : e (g * h) = e g + e h + (X.ℓ g)⁻¹ * (β g).fst * X.c h := by
    simp only [he, H.e_map_mul, H.hc.mul, e1]; field_simp [n0]; ring
  have ic : IsCont A fun g => (X.ℓ g)⁻¹ := by simpa [Function.comp_def] using H.cont.comp continuous_inv
  have γc := ic.mul (cont_snd hβ.cont)
  let f (g h) := (X.ℓ g)⁻¹ * (β g).snd * X.c h + cst k F.σ g * e h
  have C : IsTateTwistTwoCocycle A f := ⟨H.hp, ((γc.comp _root_.continuous_fst).mul (H.hc.cont.comp _root_.continuous_snd)).add
    ((σ.cont.comp _root_.continuous_fst).mul (ec.comp _root_.continuous_snd)), fun a b d => by
      rw [ep_smul_eq_self₃ H.hp a.2]; simp [f, em, σ.mul, hβ.mul, H.hc.mul]; field_simp [n0]; ring⟩
  have sum := C.sum_localInvariant_eq_zero (E.complex.mono F.le) S.isLevel (Mx.reps S) fun w hw a b j _ _ hj => by
    have m : j ∈ inertiaOff F.G S.set := ⟨w, hw, hj⟩
    simp [f, em, σ.mul, hβ.mul, H.hc.mul, H.unr j m, σ.unr j m, hβ.unr j m, H.hc.unr j m, he j, H.e_unramified j m]
  obtain ⟨y, hy⟩ : ∃ y, Invt A X.v (fun g h => ξ g * X.c h) y := ⟨_, invt_sym H.hp hξ H.lhom⟩
  rwa [← sum, Finset.sum_congr rfl (g := fun w : S.primes => if w = ⟨X.v, H.wild.mem S⟩ then y else 0), Fintype.sum_ite_eq']
  rintro ⟨w, hw⟩ -
  simp only [Subtype.mk.injEq]
  by_cases u : up w = up X.v
  · have I := ((invt_cob w H.hp H.hc.cont).mul (t w).snd).add <| (invt_sigma H.hp H.full H.f1 H.deep hw (c := fun g => e g + (t w).fst * X.c g)
      ⟨fun g a h _ => by simp [em, H.hc.mul, ht w hw u g a, apply_ite fst]; field_simp [n0]; ring, ec.add ((IsCont.const _).mul H.hc.cont)⟩).2 fun a g hg => by
        have := (H.sb w a u).2 g hg
        obtain rfl | n := eq_or_ne w X.v
        · rw [he]; linear_combination x * this + ((t X.v).fst - m - x * X.s X.v) * H.tors g hg
        · rw [he, e2 w hw u n, es w a]; linear_combination x * this
    obtain rfl | n := eq_or_ne w X.v
    · exact ((I.add hy).eq f fun g a h _ => by simp [f, H.hc.mul, ht _ hw u g a]; field_simp [n0]; ring).trans (by simp)
    · exact (I.eq f fun g a h _ => by simp [f, H.hc.mul, ht w hw u g a, n]; field_simp [n0]; ring).trans (by simp [n])
  have sp := hs'.spl w hw (Bool.eq_not.2 u)
  have I := ((invt_cob w H.hp γc).mul (-s' w)).add <| (invt_sigma H.hp H.full H.f1 H.deep hw (c := fun g => e g - s' w * ((X.ℓ g)⁻¹ * (β g).fst))
    ⟨fun g _ h a => by simp [em, hβ.mul, sp h a]; field_simp [n0]; ring,
      ec.sub ((IsCont.const _).mul (ic.mul (hβ.cont.map (fstHom A k k).toLinearMap)))⟩).2 fun a g hg => by
        simp only [he, e1, (H.sc w a u).2 g hg, sp g hg.1, es' w a]; field_simp [n0]; ring
  exact (I.eq f fun g _ h a => by simp [f, hβ.mul, sp h a]; field_simp [n0]; ring).trans (by simp [mt (congrArg up) u])

end Coll
end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
