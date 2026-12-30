import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.DiagonalizableTraces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.LargerPowers

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

def weightSpace₂ (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ) (w : ℤ_[p]) :
    Submodule ℚ_[p] (ContinuousPadicHoms p N) where
  carrier := {lam | ∀ x y : N, (y : F) = (φ ^ p ^ j : MulAut F) (x : F) →
      (lam : N → ℚ_[p]) y = ((E ((p : ℤ_[p]) ^ j * w) : ℤ_[p]) : ℚ_[p]) * (lam : N → ℚ_[p]) x}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    intro x y hxy
    simp only [Submodule.coe_add, Pi.add_apply, ha x y hxy, hb x y hxy]
    ring
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro x y _
    simp
  smul_mem' := by
    intro r a ha
    simp only [Set.mem_ofPred_eq] at *
    intro x y hxy
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, ha x y hxy]
    ring

theorem continuousPadicHoms_apply_mul {N : Subgroup F} (lam : ContinuousPadicHoms p N) (a b : N) :
    (lam : N → ℚ_[p]) (a * b) = (lam : N → ℚ_[p]) a + (lam : N → ℚ_[p]) b :=
  lam.property.2 a b

theorem continuousPadicHoms_apply_inv {N : Subgroup F} (lam : ContinuousPadicHoms p N) (a : N) :
    (lam : N → ℚ_[p]) a⁻¹ = - (lam : N → ℚ_[p]) a := by
  have h1 := continuousPadicHoms_apply_mul p lam 1 1
  rw [mul_one] at h1
  have h0 : (lam : N → ℚ_[p]) 1 = 0 := by linear_combination -h1
  have h2 := continuousPadicHoms_apply_mul p lam a⁻¹ a
  rw [inv_mul_cancel, h0] at h2
  linear_combination -h2

theorem iSup_weightSpace_eq_top (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ)
    (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (hD : IsWeightEndomorphism p φ E N j D)
    (hu : ∀ D', IsWeightEndomorphism p φ E N j D' → D' = D) :
    (⨆ w : ℤ_[p], weightSpace₂ p φ E N j w) = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ (⨆ w : ℤ_[p], weightSpace₂ p φ E N j w) := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.mpr fun v _ => h v)
  obtain ⟨f, hfv, hle⟩ := Submodule.exists_le_ker_of_notMem hv
  have hD' : IsWeightEndomorphism p φ E N j (D + f.smulRight v) := by
    intro w lam hlam
    have h0 : f lam = 0 := LinearMap.mem_ker.mp (hle (Submodule.mem_iSup_of_mem w hlam))
    rw [LinearMap.add_apply, LinearMap.smulRight_apply, h0, zero_smul, add_zero]
    exact hD w lam hlam
  have h1 : (D + f.smulRight v) v = D v := by rw [hu _ hD']
  rw [LinearMap.add_apply, LinearMap.smulRight_apply] at h1
  have h2 : f v • v = 0 := by
    have := congrArg (· - D v) h1
    simpa using this
  rcases smul_eq_zero.mp h2 with h | h
  · exact hfv h
  · exact hv (h ▸ Submodule.zero_mem _)

theorem weightEndomorphismDiagonalizable_holds : weightEndomorphismDiagonalizable p := by
  intro F _ _ φ E N j D hD hu
  refine eq_top_iff.mpr ?_
  rw [← iSup_weightSpace_eq_top p φ E N j D hD hu]
  exact iSup_mono fun w lam hlam => Module.End.mem_eigenspace_iff.mpr (hD w lam hlam)

theorem conjugation_mem_weightSpace (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ)
    (hT : Triv (φ ^ p ^ j : MulAut F) N) (d : F) (hd : d ∈ Subgroup.normalizer (N : Set F))
    (c : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (hc : IsConjugationEndomorphism p N d c) (w : ℤ_[p]) (lam : ContinuousPadicHoms p N)
    (hlam : lam ∈ weightSpace₂ p φ E N j w) : c lam ∈ weightSpace₂ p φ E N j w := by
  have hdN : ∀ z ∈ N, d * z * d⁻¹ ∈ N := fun z hz =>
    (Subgroup.mem_normalizer_iff.mp hd z).mp hz
  intro x y hxy
  have hn : d⁻¹ * (φ ^ p ^ j : MulAut F) d ∈ N := hT d
  have e1 : (c lam : N → ℚ_[p]) y = (lam : N → ℚ_[p]) ⟨d * y * d⁻¹, hdN _ y.2⟩ :=
    hc lam y _ rfl
  have e2 : (c lam : N → ℚ_[p]) x = (lam : N → ℚ_[p]) ⟨d * x * d⁻¹, hdN _ x.2⟩ :=
    hc lam x _ rfl
  have e3 : (c lam : N → ℚ_[p]) (⟨_, hn⟩ * y * (⟨_, hn⟩ : N)⁻¹) = (c lam : N → ℚ_[p]) y := by
    rw [continuousPadicHoms_apply_mul, continuousPadicHoms_apply_mul, continuousPadicHoms_apply_inv]
    ring
  have e4 : (c lam : N → ℚ_[p]) (⟨_, hn⟩ * y * (⟨_, hn⟩ : N)⁻¹) =
      (lam : N → ℚ_[p]) ⟨d * ((⟨_, hn⟩ * y * (⟨_, hn⟩ : N)⁻¹ : N) : F) * d⁻¹, hdN _ (Subtype.prop _)⟩ :=
    hc lam _ _ rfl
  have e5 := hlam ⟨d * x * d⁻¹, hdN _ x.2⟩
    ⟨d * ((⟨_, hn⟩ * y * (⟨_, hn⟩ : N)⁻¹ : N) : F) * d⁻¹, hdN _ (Subtype.prop _)⟩ (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hxy]
      group)
  rw [e2, ← e5, ← e4, e3]

theorem commute_weight_conjugation (φ : MulAut F) (E : ℤ_[p] → ℤ_[p]) (N : Subgroup F) (j : ℕ)
    (D : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (hT : Triv (φ ^ p ^ j : MulAut F) N)
    (hD : IsWeightEndomorphism p φ E N j D) (hu : ∀ D', IsWeightEndomorphism p φ E N j D' → D' = D) (d : F)
    (hd : d ∈ Subgroup.normalizer (N : Set F)) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hc : IsConjugationEndomorphism p N d c) : Commute D c := by
  have hle : ∀ w, weightSpace₂ p φ E N j w ≤ LinearMap.ker (D * c - c * D) := by
    intro w lam hlam
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      hD w _ (conjugation_mem_weightSpace p φ E N j hT d hd c hc w lam hlam), hD w lam hlam, map_smul, sub_self]
  have htop : LinearMap.ker (D * c - c * D) = ⊤ :=
    eq_top_iff.mpr ((iSup_weightSpace_eq_top p φ E N j D hD hu) ▸ iSup_le hle)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)

theorem conjugationCommutesWeight_holds : conjugationCommutesWeight p := by
  intro F _ _ φ E N j D hT hD hu d hd c hc
  exact commute_weight_conjugation p φ E N j D hT hD hu d hd c hc

theorem isConjugationEndomorphism_pow (N : Subgroup F) (d : F) (hd : d ∈ Subgroup.normalizer (N : Set F))
    (c : Module.End ℚ_[p] (ContinuousPadicHoms p N)) (hc : IsConjugationEndomorphism p N d c) (b : ℕ) :
    IsConjugationEndomorphism p N (d ^ b) (c ^ b) := by
  induction b with
  | zero =>
    intro lam x y hxy
    simp only [pow_zero, one_mul, inv_one, mul_one] at hxy
    rw [pow_zero, Module.End.one_apply]
    rw [show x = y from Subtype.ext hxy.symm]
  | succ b ih =>
    intro lam x y hxy
    have hdb : d ^ b ∈ Subgroup.normalizer (N : Set F) := Subgroup.pow_mem _ hd b
    have hz : d ^ b * x * (d ^ b)⁻¹ ∈ N := (Subgroup.mem_normalizer_iff.mp hdb x).mp x.2
    rw [pow_succ, Module.End.mul_apply, ih (c lam) x ⟨_, hz⟩ rfl]
    apply hc lam ⟨_, hz⟩ y
    rw [hxy, pow_succ']
    group

theorem eq_one_of_isConjugationEndomorphism_of_mem (N : Subgroup F) (d : F) (hdN : d ∈ N) (c : Module.End ℚ_[p] (ContinuousPadicHoms p N))
    (hc : IsConjugationEndomorphism p N d c) : c = 1 := by
  refine LinearMap.ext fun lam => Subtype.ext (funext fun x => ?_)
  rw [Module.End.one_apply]
  have hm : d * x * d⁻¹ ∈ N := N.mul_mem (N.mul_mem hdN x.2) (N.inv_mem hdN)
  rw [hc lam x ⟨_, hm⟩ rfl]
  have : (⟨d * x * d⁻¹, hm⟩ : N) = ⟨d, hdN⟩ * x * (⟨d, hdN⟩ : N)⁻¹ := rfl
  rw [this, continuousPadicHoms_apply_mul, continuousPadicHoms_apply_mul, continuousPadicHoms_apply_inv]
  ring

theorem conjugationEndomorphismPowers_holds : conjugationEndomorphismPowers p := by
  intro F _ _ N
  exact ⟨fun d hd c hc b => isConjugationEndomorphism_pow p N d hd c hc b, fun d hd c hc => eq_one_of_isConjugationEndomorphism_of_mem p N d hd c hc⟩

end Group

theorem normalCore_isOpen_normal_le {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    IsOpen (V.normalCore : Set F) ∧ V.normalCore.Normal ∧ V.normalCore ≤ V := by
  haveI : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (V.normalCore_isClosed (Subgroup.isClosed_of_isOpen V hV)), V.normalCore_normal,
    V.normalCore_le⟩

theorem existsAdmissibleLevel_of_weightEndomorphism (hD1 : D1_Cut p) : existsAdmissibleLevel p := by
  intro F _ _ _ _ _ _ φ E hCA N hN
  have hCA' := hCA
  obtain ⟨⟨hφ, hPP, hE, hPro, hSS⟩, hAb⟩ := hCA'
  obtain ⟨j1, W, hK⟩ := hSS N hN
  obtain ⟨ho, hn, hle⟩ := normalCore_isOpen_normal_le N hN
  obtain ⟨j2, hT⟩ := hPro _ ho hn
  have hT' : Triv (φ ^ p ^ j2 : MulAut F) N := fun x => hle (hT x)
  have hK' := kills_level_add p φ hφ E hE N j1 W hK j2
  have hT'' : Triv (φ ^ p ^ (j1 + j2) : MulAut F) N := by
    rw [add_comm]
    exact triv_pow_prime_pow_add p φ N j2 j1 hT'
  obtain ⟨D, hD, hu⟩ := hD1 F φ E hCA N hN (j1 + j2) W hK'
  exact ⟨j1 + j2, W, D, hK', hT'', hD, hu⟩

theorem traceDistribution_pow_compatible_of_operators (hD1 : D1_Cut p) (hC1 : C1_Cut p) (hHQ1 : PadicHomsFiniteDimensional p) (firstDescentImplication : TracePowCoprimeEqTrace p) :
    T3_Cut p := by
  intro F _ _ _ _ _ _ φ E m Q hCA hPin N hN d hd b hb f g hf hg
  obtain ⟨j, W, D, hK, hT, hDs, hDu⟩ := existsAdmissibleLevel_of_weightEndomorphism p hD1 F φ E hCA N hN
  obtain ⟨c, hc, -⟩ := hC1 F N hN d hd
  haveI := hHQ1 F N hN (hCA.2 N hN)
  have hdb : d ^ b ∈ Subgroup.normalizer (N : Set F) := Subgroup.pow_mem _ hd b
  rw [hPin N hN (d ^ b) hdb j W D (c ^ b) hK hDs (isConjugationEndomorphism_pow p N d hd c hc b) g hg,
    hPin N hN d hd j W D c hK hDs hc f hf]
  obtain ⟨ho, hn, hle⟩ := normalCore_isOpen_normal_le N hN
  obtain ⟨n, hidx⟩ := hCA.1.2.1 _ ho hn
  haveI := hn
  have hdn0 := N.normalCore.pow_index_mem d
  rw [hidx] at hdn0
  have hcn : c ^ p ^ n = 1 :=
    eq_one_of_isConjugationEndomorphism_of_mem p N _ (hle hdn0) _ (isConjugationEndomorphism_pow p N d hd c hc _)
  rw [traceDiagonalizableCommutingPow_of_tracePowCoprime p firstDescentImplication _ D c _ n b (weightEndomorphismDiagonalizable_holds p F φ E N j D hDs hDu)
    (commute_weight_conjugation p φ E N j D hT hDs hDu d hd c hc) hcn hb]

end
end AbsoluteGrothendieck.SecondMomentModules
