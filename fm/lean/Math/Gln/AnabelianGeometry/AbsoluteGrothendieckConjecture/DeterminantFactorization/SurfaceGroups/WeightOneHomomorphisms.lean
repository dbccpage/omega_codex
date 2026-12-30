import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.ConjugationPullback

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {H0 : Subgroup (padicInertiaSubgroup p)}
  (ρ : H0 →* MulAut F)

theorem restrict_mem_weightHom {U U1 : Subgroup F} (h : U ≤ U1) {k : ℤ} {φ : U1 → ℂ_[p]}
    (hφ : φ ∈ HomsOfWeight₂ p ρ U1 k) : (fun u : U => φ ⟨u, h u.2⟩) ∈ HomsOfWeight₂ p ρ U k := by
  obtain ⟨H, hH, hHH0, hE, hEig⟩ := hφ
  refine ⟨H, hH, hHH0, ⟨hE.1.comp (Continuous.subtype_mk continuous_subtype_val _),
    fun u v => hE.2 ⟨u, h u.2⟩ ⟨v, h v.2⟩⟩, ?_⟩
  intro σ hσ u hu
  exact hEig σ hσ ⟨u, h u.2⟩ (h hu)

theorem conj_mem_weightHom (hAct : isJointlyContinuousAction p H0 F ρ) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) {U : Subgroup F}
    (hUo : IsOpen (U : Set F)) (hUn : U.Normal) {HK : Subgroup (padicInertiaSubgroup p)}
    (hHK : IsOpen (HK : Set (padicInertiaSubgroup p))) (hK : actionPreservesSubgroup p ρ HK U) (s : F) {k : ℤ}
    {φ : U → ℂ_[p]} (hφ : φ ∈ HomsOfWeight₂ p ρ U k) :
    (fun x : U => φ (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.conjOnNormalSubgroup U hUn s x)) ∈ HomsOfWeight₂ p ρ U k := by
  obtain ⟨H, hH, hHH0, hE⟩ := hφ
  have hE2 : isCyclotomicEigenHom p ρ U (H ⊓ HK) k φ := ⟨hE.1, fun σ hσ u hu => hE.2 σ hσ.1 u hu⟩
  have hK2 : actionPreservesSubgroup p ρ (H ⊓ HK) U := fun σ hσ u => hK σ hσ.2 u
  have hle : H ⊓ HK ≤ H0 := inf_le_left.trans hHH0
  have hHo : IsOpen ((H ⊓ HK : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hH.inter hHK
  refine ⟨AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_stab ρ U (H ⊓ HK) hle hK2 s,
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_stab_open ρ hAct hH0 U hUo _ hHo hle hK2 s,
    (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_stab_le ρ U _ hle hK2 s).trans hle, ?_⟩
  exact AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_conj_eig ρ U hUn s (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_conj U hUn s)
    (AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_conj_spec U hUn s) (H ⊓ HK) hle hK2 k ⟨φ, hE.1⟩ hE2

theorem gr_hom_one {U : Subgroup F} {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ) : φ 1 = 0 := by
  have := hφ.2 1 1
  rw [mul_one] at this
  linear_combination -this

theorem gr_hom_pow {U : Subgroup F} {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ) (u : U) (n : ℕ) :
    φ (u ^ n) = n * φ u := by
  induction n with
  | zero => rw [pow_zero, gr_hom_one p hφ]; simp
  | succ n ih => rw [pow_succ, hφ.2, ih]; push_cast; ring

theorem gr_hom_inv {U : Subgroup F} {φ : U → ℂ_[p]} (hφ : isContinuousHomToCp p U φ) (u : U) :
    φ u⁻¹ = - φ u := by
  have := hφ.2 u u⁻¹
  rw [mul_inv_cancel, gr_hom_one p hφ] at this
  linear_combination -this

theorem gr_fin_vanish (hP : ProP p F) {U U1 : Subgroup F} (hUo : IsOpen (U : Set F)) (hUn : U.Normal)
    (hUU1 : U ≤ U1) (N : Subgroup F) {φ : U1 → ℂ_[p]} (hφ : isContinuousHomToCp p U1 φ)
    (h0 : ∀ u : U, (u : F) ∈ N → φ ⟨u, hUU1 u.2⟩ = 0) : ∀ u : U1, (u : F) ∈ N → φ u = 0 := by
  obtain ⟨n, hn⟩ := hP U hUo hUn
  intro u huN
  have hmem : (u : F) ^ U.index ∈ U := Subgroup.pow_index_mem U (u : F)
  have h1 := h0 ⟨_, hmem⟩ (N.pow_mem huN _)
  have h2 : (⟨(u : F) ^ U.index, hUU1 hmem⟩ : U1) = u ^ U.index := Subtype.ext (by simp)
  simp only at h1
  rw [h2, gr_hom_pow p hφ, hn] at h1
  have hp : ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero
  exact (mul_eq_zero.1 h1).resolve_left hp

theorem gr_many_snoc {Z : Set F} {N U : Subgroup F} {m : ℕ} (ψ : Fin m → U → ℂ_[p])
    (hψ : ∀ i, ψ i ∈ HomsOfWeight₂ p ρ U 1 ∧ ∀ u : U, (u : F) ∈ Z → ψ i u = 0)
    (hind : ∀ r : Fin m → ℂ_[p], (∀ u : U, (u : F) ∈ N → ∑ i, r i * ψ i u = 0) → r = 0)
    (φ : U → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p ρ U 1) (hφZ : ∀ u : U, (u : F) ∈ Z → φ u = 0)
    (hout : ∀ s : Fin m → ℂ_[p], ∃ u : U, (u : F) ∈ N ∧ φ u ≠ ∑ i, s i * ψ i u) :
    AbsoluteGrothendieck.DeterminantFactorization.Many p ρ Z N U (m + 1) := by
  refine ⟨(Fin.snoc ψ φ : Fin (m + 1) → U → ℂ_[p]), ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact ⟨hφ, hφZ⟩
    · simp only [Fin.snoc_castSucc]
      exact hψ j
  · intro r hr
    have hsum : ∀ u : U, (u : F) ∈ N →
        ∑ j : Fin m, r j.castSucc * ψ j u + r (Fin.last m) * φ u = 0 := by
      intro u hu
      have := hr u hu
      rw [Fin.sum_univ_castSucc] at this
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
    have hl : r (Fin.last m) = 0 := by
      by_contra hne
      obtain ⟨u, hu, hne'⟩ := hout (fun j => -(r (Fin.last m))⁻¹ * r j.castSucc)
      apply hne'
      have h1 := hsum u hu
      have h2 : r (Fin.last m) * φ u = -∑ j : Fin m, r j.castSucc * ψ j u := by
        linear_combination h1
      have e : φ u = -(r (Fin.last m))⁻¹ * ∑ j : Fin m, r j.castSucc * ψ j u := by
        calc φ u = (r (Fin.last m))⁻¹ * (r (Fin.last m) * φ u) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = _ := by rw [h2]; ring
      rw [e, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hc : (fun j : Fin m => r j.castSucc) = 0 :=
      hind _ (fun u hu => by simpa [hl] using hsum u hu)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun hc j
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
