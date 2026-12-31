import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.StageZetaIntegrals

open IsLocalRing Filter
open ArtinSoluble ArtinSoluble.Iwasawa
open ArtinAllFields
open ArtinAllFields.Cx (IsClassFn)
open _root_.ArtinAllFields.Cx

section Local

variable {A : Type} [CommRing A] [IsLocalRing A]

theorem pow_p_sub_one {p k : ℕ} (hp : (p : A) ∈ maximalIdeal A) (hk : 1 ≤ k) {a : A} (ha : a - 1 ∈ maximalIdeal A ^ k) :
    a ^ p - 1 ∈ maximalIdeal A ^ (k + 1) := by
  have h1 : residue A a = 1 :=
    sub_eq_zero.1 (by rw [← map_one (residue A), ← map_sub]; exact (residue_eq_zero_iff _).2 (Ideal.pow_le_self (by omega) ha))
  have h2 : (∑ i ∈ Finset.range p, a ^ i) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_sum]
    simp [h1, ← map_natCast (residue A) p, (residue_eq_zero_iff (p : A)).2 hp]
  rw [← geom_sum_mul, pow_succ']
  exact Ideal.mul_mem_mul h2 ha

theorem pow_pow_sub_one {p : ℕ} (hp : (p : A) ∈ maximalIdeal A) {a : A} (ha : a - 1 ∈ maximalIdeal A) :
    ∀ k : ℕ, a ^ p ^ k - 1 ∈ maximalIdeal A ^ (k + 1)
  | 0 => by simpa using ha
  | k + 1 => by
    rw [pow_succ p k, pow_mul]
    exact pow_p_sub_one hp (by omega) (pow_pow_sub_one hp ha k)

theorem isLetter_char {p : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (hp : (p : A) ∈ maximalIdeal A)
    (φ : G →* A) (h : ∀ g, φ g - 1 ∈ maximalIdeal A) : CyclicPatchedModules.IsLetter (φ : G → A) := fun n => by
  refine ⟨Pat.pw G n, ?_⟩
  rintro g u ⟨v, rfl⟩
  rw [powMonoidHom_apply, map_mul, map_pow, ← mul_sub_one]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (pow_pow_sub_one hp (h v) (n + 1)))

theorem residue_padicIntHom_mem_nonZeroDivisors {p : ℕ} [Fact p.Prime] [PComplete p A] {G : Type} [CommGroup G] [TopologicalSpace G]
    [IsFiniteZpModule p G] [IsMulTorsionFree G] {μ : Iwasawa ℤ_[p] G} (h : ¬ (p : Iwasawa ℤ_[p] G) ∣ μ) :
    mapCoeff G (residue A) (mapCoeff G (padicIntHom p A) μ) ∈ nonZeroDivisors _ := by
  have : IsLocalHom (padicIntHom p A) := ⟨fun a u => by
    by_contra na
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ((PadicInt.maximalIdeal_eq_span_p (p := p)).le ((mem_maximalIdeal a).2 na))
    rw [map_mul, map_natCast] at u
    exact (mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p A) (isUnit_of_mul_isUnit_left u)⟩
  refine IsPrimitive.residue_mem_nonZeroDivisors ((isPrimitive_mapCoeff _).2 ?_)
  refine (isPrimitive_iff (ContinuousMonoidHom.id G) fun g e => by simp_all).2 fun z => h ?_
  rw [push_id, ← RingHom.mem_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, PadicInt.maximalIdeal_eq_span_p,
    Ideal.map_span, Set.image_singleton, map_natCast] at z
  exact Ideal.mem_span_singleton.1 z

end Local

section Stage

variable {p : ℕ} [Fact p.Prime]

theorem pCast_comp {W B : Type} [CommRing W] [Algebra ℤ_[p] W] [CommRing B] [Algebra ℤ_[p] B] [Algebra W B]
    (nil : IsNilpotent (p : B)) : ∀ a : ℤ_[p], algebraMap W B (algebraMap ℤ_[p] W a) = algebraMap ℤ_[p] B a := by
  obtain ⟨k, hk⟩ := nil
  intro a
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k a)
  rw [sub_eq_iff_eq_add'] at hc
  rw [hc]
  simp [hk]

def toAlg (W : Type) {B : Type} [CommRing W] [Algebra ℤ_[p] W] [CommRing B] [Algebra ℤ_[p] B] [Algebra W B]
    (nil : IsNilpotent (p : B)) : W →ₐ[ℤ_[p]] B :=
  { algebraMap W B with commutes' := pCast_comp nil }

theorem zetaOne_ext {K : Type} [Field K] [NumberField K] {X : Side p K} {B : Type} [CommRing B] [Algebra ℤ_[p] B]
    {κ κ' : X.KroneckerData B} {S : Set (Pl K)} (lev : Cx.IsLev p S) (nil : IsNilpotent (p : B))
    (e : ∀ s U, Zeta.kernel κ' 1 1 s U = Zeta.kernel κ 1 1 s U) {f} (hf : IsClassFn S f) :
    Zeta.zetaOne κ' S f = Zeta.zetaOne κ S f := by
  simpa using Zeta.zetaOne_map κ lev nil (AlgHom.id ℤ_[p] B) (κ' := κ') (by simpa using e) hf

theorem zetaOne_sameKroneckerClass {W : Type} [CommRing W] [Algebra ℤ_[p] W] {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {X : Side p K} {κ : X.KroneckerData W} {X' : Side p L} {κ' : X'.KroneckerData W} {f : (Af K)ˣ →* (Af L)ˣ} {g : Pl K → Pl L}
    (h : EF.Sh.StageRingComparison.SameKroneckerClass κ X' κ' f g) {B : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra W B] (nil : IsNilpotent (p : B))
    {κB : X.KroneckerData B} {κB' : X'.KroneckerData B} (e : ∀ s U, Zeta.kernel κB 1 1 s U = algebraMap W B (Zeta.kernel κ 1 1 s U))
    (e' : ∀ s U, Zeta.kernel κB' 1 1 s U = algebraMap W B (Zeta.kernel κ' 1 1 s U)) {S : Set (Pl K)} (lev : Cx.IsLev p S)
    {la : (Af L)ˣ → B} (hf : IsClassFn S (la ∘ f)) :
    Zeta.zetaOne κB' (g '' S) la = Zeta.zetaOne κB S (la ∘ f) := by
  cases h
  simp only [Set.image_id]
  exact zetaOne_ext lev nil (fun s U => (e' s U).trans (e s U).symm) hf

end Stage

end ArtinAllFieldsProofs.StageZetaIntegrals
