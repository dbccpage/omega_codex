import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.UnramifiedCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.InertiaFiniteCyclic

set_option autoImplicit false

open scoped Classical Pointwise
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine Rep)
open ArtinSoluble (GQ QPlace)
noncomputable section

namespace ArtinGaloisProofs.F8B_unr

variable {p : ℕ} [Fact p.Prime]

theorem isOpen_gal (K : Fld) [NumberField K] : IsOpen (Gal K : Set AbsGaloisRat) :=
  IntermediateField.fixingSubgroup_isOpen K

def chi (ψ : Rep p 1) (g : AbsGaloisRat) : Ql p := (ψ g).val 0 0

variable {K : Fld} {ψ : Rep p 1}

theorem chi_mul (hψ : DworkFamily.St.IsRep K ψ) {a b : AbsGaloisRat} (ha : a ∈ Gal K) (hb : b ∈ Gal K) :
    chi ψ (a * b) = chi ψ a * chi ψ b := by
  simp [chi, hψ.1 a ha b hb, Matrix.mul_apply]

theorem chi_one (hψ : DworkFamily.St.IsRep K ψ) : chi ψ 1 = 1 := by
  have h : ψ 1 = ψ 1 * ψ 1 := by simpa using hψ.1 1 (one_mem _) 1 (one_mem _)
  have h1 : ψ 1 = 1 := by simpa using h.symm
  simp [chi, h1]

theorem chi_inv (hψ : DworkFamily.St.IsRep K ψ) {a : AbsGaloisRat} (ha : a ∈ Gal K) :
    chi ψ a⁻¹ = (chi ψ a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← chi_mul hψ (inv_mem ha) ha, inv_mul_cancel, chi_one hψ])

theorem chi_pow (hψ : DworkFamily.St.IsRep K ψ) {a : AbsGaloisRat} (ha : a ∈ Gal K) (n : ℕ) :
    chi ψ (a ^ n) = chi ψ a ^ n := by
  induction n with
  | zero => simpa using chi_one hψ
  | succ n ih => rw [pow_succ, chi_mul hψ (pow_mem ha n) ha, ih, pow_succ]

theorem eq_one_of_chi {g : AbsGaloisRat} (h : chi ψ g = 1) : ψ g = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simpa [chi] using h

def nearSub (hψ : DworkFamily.St.IsRep K ψ) (U : Subgroup AbsGaloisRat) (hU : U ≤ Gal K) (r : ℝ) (h0 : 0 < r)
    (h1 : r ≤ 1) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ U ∧ ‖chi ψ g - 1‖ < r}
  one_mem' := ⟨one_mem _, by rw [chi_one hψ, sub_self, norm_zero]; exact h0⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [chi_mul hψ (hU ha.1) (hU hb.1)]; exact near_mul h1 ha.2 hb.2⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    rw [chi_inv hψ (hU ha.1)]; exact near_inv h1 ha.2⟩

theorem isOpen_nearSub (hψ : DworkFamily.St.IsRep K ψ) (U : Subgroup AbsGaloisRat) (hU : U ≤ Gal K)
    (hUo : IsOpen (U : Set AbsGaloisRat)) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    IsOpen (nearSub hψ U hU r h0 h1 : Set AbsGaloisRat) := by
  have hc : ContinuousOn (chi ψ) (U : Set AbsGaloisRat) :=
    ((Continuous.matrix_elem (continuous_id (X := Matrix (Fin 1) (Fin 1) (Ql p))) 0 0).comp_continuousOn
      hψ.2).mono hU
  exact hc.isOpen_inter_preimage hUo
    (isOpen_lt (f := fun x : Ql p => ‖x - 1‖) (g := fun _ => r) (by fun_prop) continuous_const)

theorem chi_inertia (hψ : DworkFamily.St.IsRep K ψ) {U : Subgroup GQ} [U.Normal]
    (hUo : IsOpen (U : Set GQ)) (hU : U ≤ Gal K)
    (hsm : ∀ g ∈ U, ‖chi ψ g - 1‖ < ‖(p : Ql p)‖) (v : QPlace) (hv : v.char ≠ p)
    (hI : v.I ≤ U) {g : GQ} (hg : g ∈ v.I) : chi ψ g = 1 := by
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have := U.quotient_finite_of_isOpen hUo
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hφj : φ ^ U.index ∈ U := U.pow_index_mem φ
  have j0 : U.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  generalize U.index = j at hφj j0
  have hq : 1 < v.char ^ j := Nat.one_lt_pow j0 v.char_prime.one_lt
  have hgK : g ∈ Gal K := hU (hI hg)
  have hx := hsm g (hI hg)
  obtain ⟨hp1, hp0⟩ := norm_p_lt (p := p)
  suffices key : chi ψ g ^ (v.char ^ j - 1) = 1 from root_eq_one hx (by omega) key
  have key2 : ∀ k : ℕ, ‖chi ψ g ^ (v.char ^ j - 1) - 1‖ < ‖(p : Ql p)‖ ^ (k + 1) := by
    intro k
    have r1 : ‖(p : Ql p)‖ ^ (k + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hp1.le
    let V := nearSub hψ U hU (‖(p : Ql p)‖ ^ (k + 1)) (pow_pos hp0 _) r1
    have hWo : IsOpen (V.normalCore : Set GQ) :=
      isOpen_core (isOpen_nearSub hψ U hU hUo _ _ _)
    have hexp : ∀ a ∈ v.I, a ^ p ^ k ∈ V.normalCore := fun a ha b => by
      have hb : b * a * b⁻¹ ∈ U := Subgroup.Normal.conj_mem ‹U.Normal› a (hI ha) b
      rw [← conj_pow]
      exact ⟨pow_mem hb _, by rw [chi_pow hψ (hU hb)]; exact near_p_pow (hsm _ hb) k⟩
    have hc := coprime_relIndex (Fact.out : p.Prime) v.char_prime hv hWo k hexp
    have hmem := tame_iter hφ hWo hc hg j
    simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow] at hmem
    rw [QuotientGroup.eq] at hmem
    have hV := (V.normalCore_le hmem).2
    have hf : φ ^ j ∈ Gal K := hU hφj
    have hm : (φ ^ j)⁻¹ * g * φ ^ j ∈ Gal K := mul_mem (mul_mem (inv_mem hf) hgK) hf
    have g0 : chi ψ g ≠ 0 := norm_ne_zero_iff.1 (by
      rw [near_norm (hx.trans hp1)]; exact one_ne_zero)
    have hfn : chi ψ (φ ^ j) ≠ 0 := norm_ne_zero_iff.1 (by
      rw [near_norm ((hsm _ hφj).trans hp1)]; exact one_ne_zero)
    rw [chi_mul hψ (inv_mem hm) (pow_mem hgK _), chi_inv hψ hm, chi_pow hψ hgK,
      chi_mul hψ (mul_mem (inv_mem hf) hgK) hf, chi_mul hψ (inv_mem hf) hgK, chi_inv hψ hf] at hV
    rw [pow_sub₀ _ g0 hq.le, pow_one]
    convert hV using 3
    field_simp
  by_contra hne
  have hpos : 0 < ‖chi ψ g ^ (v.char ^ j - 1) - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hp1
  have := key2 k
  rw [pow_succ] at this
  nlinarith [pow_nonneg hp0.le k]

end ArtinGaloisProofs.F8B_unr

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8B_unr

theorem inUnr_holds : ArtinGalois.Fam.InUnr := by
  intro p _ K _ ψ hψ
  obtain ⟨hp1, hp0⟩ := norm_p_lt (p := p)
  let V := nearSub hψ (Gal K) le_rfl ‖(p : Ql p)‖ hp0 hp1.le
  have hUo : IsOpen (V.normalCore : Set GQ) :=
    isOpen_core (isOpen_nearSub hψ _ le_rfl (isOpen_gal K) _ _ _)
  obtain ⟨n, hn⟩ := QPlace.exists_ram_bound hUo
  refine ⟨Finset.range (n + p + 1), fun P hP hoff g hg => ?_⟩
  obtain ⟨hgI, hgK⟩ := Subgroup.mem_inf.1 hg
  let v : QPlace := ⟨P, hP⟩
  have norms_le_uniformBound : n + p < v.char := by
    by_contra h
    exact hoff v.char (Finset.mem_range.2 (by omega)) v.char_prime v.char_mem
  refine eq_one_of_chi (chi_inertia hψ hUo (fun a ha => (V.normalCore_le ha).1)
    (fun a ha => (V.normalCore_le ha).2) v (by omega) (hn v (by omega)) hgI)

end ArtinGalois.Fam
