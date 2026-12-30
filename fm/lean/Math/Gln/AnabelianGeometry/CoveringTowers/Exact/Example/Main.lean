import Gln.AnabelianGeometry.CoveringTowers.Algebra.Charpoly
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Asymmetry
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Statement
import Gln.AnabelianGeometry.CoveringTowers.Exact.Example.Weights
import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Asymmetric
import Gln.AnabelianGeometry.CoveringTowers.Lefschetz.Main
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Limit
import Gln.AnabelianGeometry.CoveringTowers.Surface.Example

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

namespace Exact.Example

open Function Matrix SurfaceGroup Tower.Profinite

variable {p g : ℕ} [Fact p.Prime]

section Automorphisms

variable {ρ : FullRepresentation p g (.of (ContinuousAut (SurfaceGroup p g)))}
  (hρ : ρ.hom = homologyRepresentation p g)
include hρ

theorem exists_not_isOfFinOrder_multiplier (hg : 0 < g) : ∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ) := by
  have hc : IsUnit ((p + 1 : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  have hA (c : ℤ_[p]) : c • 1 * J (Fin g) ℤ_[p] * (c • 1 : Matrix (Fin g ⊕ Fin g) _ ℤ_[p])ᵀ =
      c ^ 2 • J (Fin g) ℤ_[p] := by
    simp [smul_smul, sq]
  obtain ⟨φ, hφ⟩ := exists_equiv_of_similitude (hc.pow 2) (hA _)
  have hm := ρ.similitude (ContinuousAut.of φ)
  rw [show ρ.hom (ContinuousAut.of φ) = _ from (DFunLike.congr_fun hρ _).trans (homologyMatrix_eq hφ),
    hA] at hm
  have : NeZero g := ⟨hg.ne'⟩
  refine ⟨ContinuousAut.of φ, fun h => ?_⟩
  obtain ⟨n, hn, h⟩ := h.exists_pow_eq_one
  rw [← smul_left_injective ℤ_[p] ((isUnit_iff_isUnit_det _).2 (isUnit_det_J _ _)).ne_zero hm] at h
  have h : ((p + 1) ^ 2) ^ n = 1 := by exact_mod_cast h
  simp [hn.ne', (Fact.out : p.Prime).ne_zero] at h

theorem exists_surjective_conjugation (hg : 2 ≤ g) :
    ∃ (Φ : Extension (SurfaceGroup p g) (.of (ContinuousAut (SurfaceGroup p g))))
      (i : SurfaceGroup p g ≃ₜ* Φ.kernel), Φ.LiesOver ρ ∧ Surjective (ContinuousAut.conjugation i) := by
  obtain ⟨Φ, hΦ⟩ := (outerActionTheorem p g (.of (ContinuousAut (SurfaceGroup p g))) hg).1.exists_extension
    (quotientMap (ContinuousAut.inner _))
  obtain ⟨i, hi⟩ := Extension.induces_iff.1 hΦ
  have h (e) : ∃ y, ContinuousAut.conjugation i e * ContinuousAut.conj y = Φ.proj e :=
    (ContinuousAut.mem_inner.1 (QuotientGroup.eq.1 (hi e).symm)).imp fun _ => eq_inv_mul_iff_mul_eq.1
  choose y hy using h
  refine ⟨Φ, i, ⟨(abelianize p g).comp i.symm, (abelianize_surjective p g).comp i.symm.surjective,
    fun e => (EquivLike.surjective i).forall.2 fun x => ?_⟩,
    Φ.proj_surjective.forall.2 fun e => ⟨e * i (y e), by simp [← hy]⟩⟩
  have he : ρ.hom (Φ.proj e) =
      homologyMatrix (ContinuousAut.conjugation i e * ContinuousAut.conj (y e)) := by
    rw [hy, hρ]
    rfl
  rw [he, show MulAut.conjNormal e (i x) = i (ContinuousAut.conjugation i e x) from
    Subtype.ext (ContinuousAut.conjugation_eq_iff.1 rfl x).symm]
  simp [← abelianize_aut_apply]

end Automorphisms

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {C : Chain p g G} (c : C.Cone Φ)
  (k : ℕ)

omit [Fact p.Prime] in
theorem comap_comap_down (N : Subgroup (C.level k).group) :
    (N.comap (C.down k).hom.toMonoidHom).comap (c.toLevel (k + 1)).hom.toMonoidHom =
      N.comap (c.toLevel k).hom.toMonoidHom :=
  Subgroup.ext fun y => iff_of_eq (congrArg (· ∈ N) (c.compatible k y))

theorem family_toLevel (N : Subgroup (C.level k).group) [N.Normal] (hN : IsOpenIn N (C.level k).kernel)
    (e : Φ.group) : (C.down k).family p N ((c.toLevel k).hom e) =
      homologyTrace p (N.comap (c.toLevel k).hom.toMonoidHom) e := by
  rw [← c.compatible, ← comap_comap_down, homologyTrace_comap _ (c.toLevel (k + 1)).surjective
    (((C.down k).isOpenIn_comap hN).isClosed (C.level _).isClosed_kernel)]
  · exact Lift.family_down ⟨_, C.down k⟩ N _
  · rw [comap_comap_down, (c.toLevel (k + 1)).ker_eq_derived_of_surface]
    exact derived_mono ((c.toLevel k).ker_eq_derived_of_surface.ge.trans (Subgroup.ker_le_comap _ N)) 1

include c in
theorem hasNonzeroWeights_family (h : HasNonzeroWeights Φ (homologyTrace p)) :
    HasNonzeroWeights (C.level k) ((C.down k).family p) := fun N _ hN => by
  obtain ⟨n, r, -, hr⟩ := Lift.family_character ⟨_, C.down k⟩ N hN
  obtain ⟨n', r', hr', e, he⟩ := h _ ((c.toLevel k).isOpenIn_comap hN)
  have htrace (x) : (r ((c.toLevel k).hom x)).trace = (r' x).trace :=
    (hr _).symm.trans ((family_toLevel c k N hN x).trans (hr' x))
  obtain rfl : n = n' := by simpa using htrace 1
  refine ⟨n, r, hr, (c.toLevel k).hom e, fun j hj => ?_⟩
  have := congrArg (Polynomial.eval 1) <| Charpoly.eq_of_trace_pow_eq
    (A := r ((c.toLevel k).hom e) ^ j) (B := r' e ^ j) fun l => by simpa using htrace ((e ^ j) ^ l)
  rw [eval_charpoly, eval_charpoly, map_one] at this
  rw [← neg_sub, det_neg, this, ← det_neg, neg_sub]
  exact he j hj

end Exact.Example

open Exact.Example in
theorem normalisationExampleTheorem : NormalisationExampleTheorem := fun p g _ hg hp => by
  obtain ⟨ρ, hρ⟩ := SurfaceGroup.exists_fullRepresentation (p := p) (g := g) (by omega)
  obtain ⟨Φ, i, hΦ, hi⟩ := exists_surjective_conjugation hρ (by omega)
  obtain ⟨C, ⟨c⟩⟩ := Φ.exists_chain
  have hasymmetric := isAsymmetric hg hΦ hi
  have hweights := hasNonzeroWeights (by omega) hi
  have hover (k) : (C.level k).LiesOver ρ := hΦ.truncation (c.toLevel k) k.succ_pos
  refine ⟨_, ρ, exists_not_isOfFinOrder_multiplier hρ (by omega), ⟨Φ, hΦ, hasymmetric, hweights⟩, C,
    fun k => (C.down k).family p, hover 0, ((c.toLevel 1).isAsymmetric_iff le_rfl).1 hasymmetric,
    fun k => ⟨lefschetzStep ⟨by omega, hp, k.succ_pos, hover k⟩ ⟨_, C.down k⟩,
      hasNonzeroWeights_family c k hweights,
      fun _ => ⟨∅, by simp, fun _ _ _ => ⟨1, fun _ => (one_mul _).symm⟩⟩⟩,
    fun k N _ hN => (c.toLevel (k + 1)).surjective.forall.2 fun e => ?_⟩
  dsimp only
  rw [family_toLevel c _ _ ((C.down k).isOpenIn_comap hN), c.compatible, family_toLevel c k N hN,
    comap_comap_down]

end MainClauses.AnabelianReciprocity.Tower
