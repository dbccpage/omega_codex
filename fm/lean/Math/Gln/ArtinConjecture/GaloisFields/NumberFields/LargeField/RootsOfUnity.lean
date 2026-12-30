import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.Definitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.Frobenius
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.KummerInertia
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.TameInertia

set_option autoImplicit false
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LargeFieldExistence

theorem mem_gal_sup_iff {A B : Fld} {g : AbsGaloisRat} : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by
  rw [Gal, IntermediateField.fixingSubgroup_sup]; rfl

theorem gle {A B : Fld} (h : A ≤ B) {g : AbsGaloisRat} (hg : g ∈ Gal B) : g ∈ Gal A := gal_anti h hg

theorem le_of_gal {A B : Fld} (h : Gal A ≤ Gal B) : B ≤ A := fun x hx =>
  ArtinSoluble.FrobeniusInertiaGalois₂.mem_of_fixed fun g hg => mem_gal.1 (h hg) x hx

theorem conj_mem_gal_of_normal {N : Fld} (hN : Normal ℚ N) (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal N) : g * h * g⁻¹ ∈ Gal N :=
  SolubleTowers.FrobeniusMatching.normal_conj hN g hh

theorem inv_conj_mem_gal_of_normal {N : Fld} (hN : Normal ℚ N) (g : AbsGaloisRat) {h : AbsGaloisRat} (hh : h ∈ Gal N) : g⁻¹ * h * g ∈ Gal N := by
  simpa using conj_mem_gal_of_normal hN g⁻¹ hh

theorem gal_adjoin {S : Set Qb} {g : AbsGaloisRat} (h : ∀ x ∈ S, g x = x) : g ∈ Gal (IntermediateField.adjoin ℚ S) := by
  have : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer AbsGaloisRat x) (h x hx)) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

theorem fd_adjoin_fin {S : Set Qb} (hS : S.Finite) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) := by
  haveI := hS.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem fd_cyc (e : ℕ) (he : 0 < e) : FiniteDimensional ℚ (cyc e) := by
  refine fd_adjoin_fin (((Polynomial.nthRoots e (1 : Qb)).toFinset.finite_toSet).subset fun z hz => ?_)
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots he).2 hz

theorem mem_gal_cyclotomic_of_mem_inertia₂ {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : l ≠ p) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : (l : Zb) ∈ P) {g : AbsGaloisRat} (hg : g ∈ Ine P) : g ∈ Gal (cyc p) := by
  refine gal_adjoin fun z hz => ?_
  have hc : p.Coprime l := (Nat.coprime_primes hp hl).2 (Ne.symm hne)
  exact ArtinSoluble.FrobeniusInertiaGalois₂.inertia_fixes_rootOfUnity_of_coprime hP hl h hc hz hg

section tors
variable {p : ℕ} [Fact p.Prime]

theorem norm_nat_le (n : ℕ) : ‖(n : Ql p)‖ ≤ 1 := by
  have e : ((n : ℚ_[p]) : Ql p) = (n : Ql p) := map_natCast _ n
  rw [← e, PadicAlgCl.norm_extends]
  exact_mod_cast Padic.norm_int_le_one (p := p) n

theorem norm_nat_cop {n : ℕ} (h : ¬ p ∣ n) : ‖(n : Ql p)‖ = 1 := by
  have e : ((n : ℚ_[p]) : Ql p) = (n : Ql p) := map_natCast _ n
  rw [← e, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)).symm

theorem norm_p : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have e : ((p : ℚ_[p]) : Ql p) = (p : Ql p) := map_natCast _ p
  rw [← e, PadicAlgCl.norm_extends, Padic.norm_p]

theorem pow_sub_one {x : Ql p} (hx : ‖x - 1‖ < 1) (i : ℕ) : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  have h1 : ‖x‖ = 1 := by
    have e : x = (x - 1) + 1 := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hx.ne), norm_one]
    simp [hx.le]
  rw [← geom_sum_mul, norm_mul]
  have : ‖∑ j ∈ Finset.range i, x ^ j‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
      rw [norm_pow, h1, one_pow]
  nlinarith [norm_nonneg (x - 1), norm_nonneg (∑ j ∈ Finset.range i, x ^ j)]

theorem eq_one_of_pow {x : Ql p} {n : ℕ} (hx : ‖x - 1‖ < ‖(n : Ql p)‖) (h : x ^ n = 1) : x = 1 := by
  by_contra hne
  have hx1 : ‖x - 1‖ < 1 := hx.trans_le (norm_nat_le n)
  have hs : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    have := geom_sum_mul x n
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hb : ‖∑ i ∈ Finset.range n, (x ^ i - 1)‖ ≤ ‖x - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => pow_sub_one hx1 i
  rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, zero_sub,
    norm_neg] at hb
  exact absurd hx (not_lt.2 hb)

theorem tors {x : Ql p} (hx : ‖x - 1‖ < (p : ℝ)⁻¹) {m : ℕ} (hm : 0 < m) (h : x ^ m = 1) : x = 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.one_lt.ne'
  have hx1 : ‖x - 1‖ < 1 := hx.trans (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have h1 : x ^ p ^ e = 1 := by
    refine eq_one_of_pow (n := b) ?_ (by rw [← pow_mul]; exact h)
    rw [norm_nat_cop hb]
    exact (pow_sub_one hx1 _).trans_lt hx1
  clear h hm
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    refine ih (eq_one_of_pow (n := p) ?_ (by rw [← pow_mul, ← pow_succ]; exact h1))
    rw [norm_p]
    exact (pow_sub_one hx1 _).trans_lt hx

theorem near_one {Mf : Fld} (fd : FiniteDimensional ℚ Mf) {ψ : Rep p 1} (hψ : IsRep Mf ψ) {r : ℝ} (hr : 0 < r) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ ∀ x ∈ Gal Mf, x ∈ Gal K → ‖(ψ x).val 0 0 - 1‖ < r := by
  have o : IsOpen (Gal Mf : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen Mf
  have c : ContinuousOn (fun x => (ψ x).val 0 0) (Gal Mf : Set AbsGaloisRat) :=
    continuousOn_pi.1 (continuousOn_pi.1 hψ.2 0) 0
  have c1 := c.continuousAt (o.mem_nhds (one_mem _))
  have h1 : (ψ 1).val 0 0 = 1 := by
    have h := hψ.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    have h1 : ψ 1 = 1 := mul_left_cancel (h.symm.trans (mul_one _).symm)
    simp [h1]
  have hU : (fun x => (ψ x).val 0 0) ⁻¹' Metric.ball 1 r ∈ nhds (1 : AbsGaloisRat) :=
    c1.preimage_mem_nhds (by rw [h1]; exact Metric.ball_mem_nhds _ hr)
  obtain ⟨K, fdK, hK⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU
  exact ⟨K, fdK, fun x _ hx => by simpa [dist_eq_norm] using hK hx⟩

end tors

theorem qN_le_pow_finrank (k : Fld) [FiniteDimensional ℚ k] {P : Ideal Zb} {l : ℕ} (hl : l.Prime) (h : (l : Zb) ∈ P) :
    qN k P ≤ l ^ Module.finrank ℚ k := by
  haveI : NumberField k := {}
  have hle : Ideal.span {(l : 𝓞 k)} ≤ P.under (𝓞 k) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap (𝓞 k) Zb (l : 𝓞 k) ∈ P
    rwa [map_natCast]
  have hd := Ideal.absNorm_dvd_absNorm_of_le hle
  have e1 : (l : 𝓞 k) = algebraMap ℤ (𝓞 k) (l : ℤ) := by simp
  rw [Ideal.absNorm_span_singleton, e1, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
    Int.natAbs_pow, Int.natAbs_natCast] at hd
  have e2 : qN k P = Ideal.absNorm (P.under (𝓞 k)) := by
    rw [qN, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [e2]
  exact Nat.le_of_dvd (pow_pos hl.pos _) hd

theorem cosets (K : Fld) [FiniteDimensional ℚ K] : ∃ R : Finset AbsGaloisRat, ∀ τ : AbsGaloisRat, ∃ ρ ∈ R, ρ⁻¹ * τ ∈ Gal K := by
  have : (Gal K).FiniteIndex := ⟨by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  have : Fintype (AbsGaloisRat ⧸ Gal K) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun q : AbsGaloisRat ⧸ Gal K => q.out), fun τ =>
    ⟨(τ : AbsGaloisRat ⧸ Gal K).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
  exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (τ : AbsGaloisRat ⧸ Gal K))

end ArtinGaloisProofs.LargeFieldExistence
