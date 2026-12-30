import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Monomials

set_option autoImplicit false

namespace AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}
  {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}
  [IsUltrametricDist CC] [CharZero CC] {io : ℂ_[p] →+* CC} {Ξ : Fin (m + 1) → Finset (Fin h → ℤ_[p])}
  {χ χ' : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC} {τ τ' : PS m CC →ₗ[CC] PS m CC}

def isCharacterTranslation (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (m + 1) → ℝ)
    (χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC) (τ : PS m CC →ₗ[CC] PS m CC) : Prop :=
  ∀ (a : Fin (m + 1) → Fin h → ℤ_[p]) (g : PS m CC), MvPowerSeries.IsRestricted r g →
    τ (ex (fun i => β i (a i)) * g) = ex (fun i => β i (a i)) * (MvPowerSeries.C (χ a) * g)

def restrictedSeriesSubmodule (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] (r : Fin (m + 1) → ℝ) :
    Submodule CC (PS m CC) where
  carrier := {g | MvPowerSeries.IsRestricted r g}
  zero_mem' := MvPowerSeries.isRestricted_zero r
  add_mem' := MvPowerSeries.isRestricted.add r
  smul_mem' := fun c _ hg => by
    rw [MvPowerSeries.smul_eq_C_mul]; exact MvPowerSeries.isRestricted.mul r (MvPowerSeries.isRestricted_C r c) hg

theorem exists_characterTranslation (S : thickLeafComponentSetting io β r Ξ) (hG : Gen β r) (χ : AddChar (Fin (m + 1) → Fin h → ℤ_[p]) CC)
    (hχ : ∀ a, (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) → χ a = 1) : ∃ τ, isCharacterTranslation β r χ τ := by
  classical
  let Φ : ((Fin (m + 1) → Fin h → ℤ_[p]) → CC) → (Fintype.piFinset Ξ → restrictedSeriesSubmodule CC r) →ₗ[CC] PS m CC := fun c =>
    { toFun := fun u => ∑ q : Fintype.piFinset Ξ, ex (fun i => β i (q.1 i)) * (MvPowerSeries.C (c q) * (u q : PS m CC))
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [Finset.smul_sum] }
  have hΦ : LinearMap.ker (Φ 1) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun u hu => funext fun q => Subtype.ext ?_
    have := Cmp_unique S hG (f := 0) (g := fun q => if hq : q ∈ Fintype.piFinset Ξ then (u ⟨q, hq⟩ : PS m CC) else 0)
      (g' := fun _ => 0) ⟨by rw [← Finset.sum_coe_sort]; refine hu.symm.trans ?_; simp [Φ],
        fun q hq => by simp only [dif_pos hq]; exact (u ⟨q, hq⟩).2⟩
      ⟨by simp, fun _ _ => MvPowerSeries.isRestricted_zero r⟩ q.1 q.2
    simpa using this
  obtain ⟨Ψ, hΨ⟩ := (Φ 1).exists_leftInverse_of_injective hΦ
  refine ⟨Φ χ ∘ₗ Ψ, fun a g hg => ?_⟩
  choose π hπ _ using S.rep
  have hmem : (fun i => π i (a i)) ∈ Fintype.piFinset Ξ := Fintype.mem_piFinset.mpr fun i => (hπ i (a i)).1
  have hw : ex (fun i => β i (a i - π i (a i))) * g ∈ restrictedSeriesSubmodule CC r := MvPowerSeries.isRestricted.mul r
    (gaussLe_expSeries_one (extendsPadicNorm_of_thickLeaf S) (Set_nn S) fun i => (hπ i (a i)).2).1 hg
  have e : ∀ c, Φ c (Pi.single ⟨_, hmem⟩ ⟨_, hw⟩) =
      ex (fun i => β i (a i)) * (MvPowerSeries.C (c fun i => π i (a i)) * g) := fun c => by
    show ∑ q : Fintype.piFinset Ξ, _ = _
    rw [Finset.sum_eq_single ⟨_, hmem⟩ (fun q _ hq => by simp [hq]) (fun hq => absurd (Finset.mem_univ _) hq),
      Pi.single_eq_same, show (fun i => β i (a i)) = (fun i => β i (π i (a i))) + fun i => β i (a i - π i (a i)) from
        funext fun i => by simp [thickLeaf_beta_sub (Set_add S)], ← expSeries_mul_expSeries]
    ring
  have e1 := e 1
  rw [Pi.one_apply, map_one, one_mul] at e1
  have e2 := LinearMap.congr_fun hΨ (Pi.single ⟨_, hmem⟩ ⟨_, hw⟩)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at e2
  have e3 : χ a = χ fun i => π i (a i) := by
    rw [show a = (fun i => π i (a i)) + (a - fun i => π i (a i)) by simp, AddChar.map_add_eq_mul,
      hχ (a - fun i => π i (a i)) fun i => (hπ i (a i)).2]
    simp
  rw [LinearMap.comp_apply, ← e1, e2, e, e3]

theorem characterTranslation_sum (hτ : isCharacterTranslation β r χ τ) {ι : Type} (s : Finset ι) (a : ι → Fin (m + 1) → Fin h → ℤ_[p])
    (g : ι → PS m CC) (hg : ∀ x ∈ s, MvPowerSeries.IsRestricted r (g x)) :
    τ (∑ x ∈ s, ex (fun i => β i (a x i)) * g x) =
      ∑ x ∈ s, ex (fun i => β i (a x i)) * (MvPowerSeries.C (χ (a x)) * g x) := by
  rw [map_sum]; exact Finset.sum_congr rfl fun x hx => hτ _ _ (hg x hx)

theorem Tr_HLe (hτ : isCharacterTranslation β r χ τ) (hr : ∀ i, 0 ≤ r i) (hn : ∀ a, ‖χ a‖ ≤ 1) {f : PS m CC} {K : ℝ}
    (hf : HLe β r f K) : HLe β r (τ f) K := by
  obtain ⟨T, g, rfl, hg⟩ := hf
  exact ⟨T, _, characterTranslation_sum hτ T id g fun a ha => (hg a ha).1, fun a ha => gaussLe_mono
    (gaussLe_mul hr (gaussLe_C _) (hg a ha)) (mul_le_of_le_one_left (Le_nonneg hr (hg a ha)) (hn a))⟩

theorem Tr_restr (hτ : isCharacterTranslation β r χ τ) (hβ0 : ∀ i, β i 0 = 0) {g : PS m CC}
    (hg : MvPowerSeries.IsRestricted r g) : τ g = g := by
  have := hτ 0 g hg
  rwa [show (fun i => β i ((0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) = 0 from funext hβ0, expSeries_zero_eq_one, one_mul,
    AddChar.map_zero_eq_one, map_one, one_mul, one_mul] at this

theorem characterTranslation_expSeries (hτ : isCharacterTranslation β r χ τ) (a : Fin (m + 1) → Fin h → ℤ_[p]) :
    τ (ex fun i => β i (a i)) = MvPowerSeries.C (χ a) * ex fun i => β i (a i) := by
  simpa [mul_comm] using hτ a 1 (MvPowerSeries.isRestricted_one r)

theorem characterTranslation_mul (hτ : isCharacterTranslation β r χ τ) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) {f g : PS m CC}
    (hf : f ∈ HolomorphicFunctions β r) (hg : g ∈ HolomorphicFunctions β r) : τ (f * g) = τ f * τ g := by
  obtain ⟨_, T, u, rfl, hu⟩ := hf
  obtain ⟨_, T', v, rfl, hv⟩ := hg
  rw [Finset.sum_mul_sum, map_sum, map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have e : ex (fun i => β i ((a + b) i)) = (ex (fun i => β i (a i)) * ex (fun i => β i (b i)) : PS m CC) := by
    rw [expSeries_mul_expSeries]; congr 1; funext i; simp [hβ]
  have := hτ (a + b) _ (MvPowerSeries.isRestricted.mul r (hu a ha).1 (hv b hb).1)
  rw [e, AddChar.map_add_eq_mul, map_mul MvPowerSeries.C] at this
  rw [hτ a _ (hu a ha).1, hτ b _ (hv b hb).1, mul_mul_mul_comm, this]; ring

theorem characterTranslation_comp (hτ : isCharacterTranslation β r χ τ) (hτ' : isCharacterTranslation β r χ' τ') : isCharacterTranslation β r (χ' * χ) (τ' ∘ₗ τ) := fun a g hg => by
  rw [LinearMap.comp_apply, hτ a g hg,
    hτ' a _ (MvPowerSeries.isRestricted.mul r (MvPowerSeries.isRestricted_C r _) hg), AddChar.mul_apply, map_mul,
    mul_assoc]

theorem characterTranslation_unique (hτ : isCharacterTranslation β r χ τ) (hτ' : isCharacterTranslation β r χ τ') {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) : τ f = τ' f := by
  obtain ⟨_, T, u, rfl, hu⟩ := hf
  exact (characterTranslation_sum hτ T id u fun a ha => (hu a ha).1).trans (characterTranslation_sum hτ' T id u fun a ha => (hu a ha).1).symm

theorem characterTranslation_left_inv (hτ : isCharacterTranslation β r χ τ) (hτ' : isCharacterTranslation β r χ' τ') (h1 : χ' * χ = 1) {f : PS m CC}
    (hf : f ∈ HolomorphicFunctions β r) : τ' (τ f) = f :=
  characterTranslation_unique (characterTranslation_comp hτ hτ') (τ' := LinearMap.id) (fun a g _ => by simp [h1]) hf

theorem Tr_pderiv (hτ : isCharacterTranslation β r χ τ) (hr : ∀ i, 0 < r i) (j : Fin (m + 1)) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    MvPowerSeries.pderiv (R := CC) j (τ f) = τ (MvPowerSeries.pderiv (R := CC) j f) := by
  obtain ⟨_, T, u, rfl, hu⟩ := hf
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : ∀ g : PS m CC, MvPowerSeries.pderiv (R := CC) j (ex (fun i => β i (a i)) * g) = ex (fun i => β i (a i)) *
      (MvPowerSeries.C (β j (a j)) * g + MvPowerSeries.pderiv (R := CC) j g) := fun g => by
    rw [Derivation.leibniz, pderiv_expSeries, smul_eq_mul, smul_eq_mul]; ring
  rw [hτ a _ (hu a ha).1, e, e, hτ a _ (MvPowerSeries.isRestricted.add r (MvPowerSeries.isRestricted.mul r
    (MvPowerSeries.isRestricted_C r _) (hu a ha).1) (Le_pderiv (fun i => (hr i).le) j (hr j) (hu a ha)).1),
    Derivation.leibniz, MvPowerSeries.pderiv_C, smul_eq_mul, smul_eq_mul]
  ring

theorem seriesEuler_translation_comm (hτ : isCharacterTranslation β r χ τ) (hr : ∀ i, 0 ≤ r i) (w : Fin (m + 1) → ℤ) {f : PS m CC} (hf : f ∈ HolomorphicFunctions β r) :
    WeightedEulerOperator w (τ f) = τ (WeightedEulerOperator w f) := by
  obtain ⟨_, T, u, rfl, hu⟩ := hf
  rw [map_sum, GaussPointLeaf.seriesEuler_sum, GaussPointLeaf.seriesEuler_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : ∀ g : PS m CC, WeightedEulerOperator w (ex (fun i => β i (a i)) * g) = ex (fun i => β i (a i)) *
      ((∑ i, MvPowerSeries.C ((w i : CC) * β i (a i)) * MvPowerSeries.X i) * g + WeightedEulerOperator w g) := fun g => by
    rw [GaussPointLeaf.seriesEuler_mul, seriesEuler_exp_eq_mul]; ring
  have h1 : (∑ i, MvPowerSeries.C ((w i : CC) * β i (a i)) * MvPowerSeries.X i : PS m CC) ∈ restrictedSeriesSubmodule CC r :=
    Submodule.sum_mem _ fun i _ => (gaussLe_mul hr (gaussLe_C _) (gaussLe_X hr i)).1
  rw [hτ a _ (hu a ha).1, e, e, hτ a _ (MvPowerSeries.isRestricted.add r (MvPowerSeries.isRestricted.mul r h1
    (hu a ha).1) (le_seriesEuler_of_le w hr (hu a ha)).1), GaussPointLeaf.seriesEuler_C_mul]
  ring
end
end AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
