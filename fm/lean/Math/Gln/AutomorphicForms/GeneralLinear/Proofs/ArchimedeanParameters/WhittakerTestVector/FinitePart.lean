import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Equivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.TestFunctionGauge (norm_localPart_inv_mul_norm near_mono)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (near_inv infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (uni_inv uni_mul unipotent_local_component norm_sub_one_le_one_of_mem_integral)
open GeneralLinearForms.Proofs₂.L_c69 (placesOver_self₂ unitsMap_eq_id isModulus_pow₂)
open GeneralLinearForms.Proofs₂.TestFunctionUnits (norm_localPart_le_of_norm_inv_mul_le_one coeff_mul_eq_of_level split)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

def FinitePartIntegrand (h : m ≤ n) (w : AdelicBoundedContinuous k n) (P : (Fin m → Ad k) → Prop) (v' : AdelicBoundedContinuous k m) (g : G k m) : ℂ := cutoffCoefficient h w (fun _ => 1) P 0 g * co (-1) 0 v' g

theorem F_uni (hp : St_psi) (hco2 : St_co2) (Mt : St_mat) (hm : 0 < m) (h : m ≤ n) (w : AdelicBoundedContinuous k n) (P : (Fin m → Ad k) → Prop) (v' : AdelicBoundedContinuous k m)
    (hc : ∀ Y g, Uni Y → co 1 0 w (Y * g) = psi (sup 0 Y) * co 1 0 w g) (hv' : IsInvariantRationalUnipotentFromRow m v') (y g : G k m) (hy : Uni y) : FinitePartIntegrand h w P v' (y * g) = FinitePartIntegrand h w P v' g := by
  have c2 := (hco2 k m (-1) v' hv' 0).2.1 y g ((((Mt _ m).z0 y).2.2.1).1 hy)
  unfold FinitePartIntegrand cutoffCoefficient
  rw [lastRow_mul_of_unipotent (Mt _ _) hm y g hy, map_mul, hc _ _ (uni_up Mt h hy), ((Mt _ n).up m h y).2.2.2.1 0, c2]
  split_ifs
  · linear_combination (co 1 0 w (up h g) * co (-1) 0 v' g) * psi_can hp (sup 0 y)
  · simp

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → St_wSu → St_wOm := by
  intro _ hbas hcmp hpsi hmat hco1 hco2 hrt hext hfmT hwSu k _ _ _ m n h X S M₁ M e l T P v v' st hv hv' hL hL'
  have hX := hext k k X.toExt m n h
  have C := hcmp k m
  obtain ⟨L1, L2, L3, L4⟩ := base hfmT hco2 (hcmp k n) hmat (hrt k n) st v hv hL
  have hm := st.pos
  have L' : Lev Set.univ (M ^ e) v' := fun y g hy => hL' y g (near_mono hy subset_rfl fun w => (n2 st w).trans (n1 st w))
  have upE : ∀ (x : GL (Fin m) (EE k)) (u : Pl k), gv u (up h (jE x : G k m)) = 1 := fun x u => by rw [gv_up_comm hmat, (C.jE x).2 u, map_one]
  have c1 : ∀ x : GL (Fin m) (EE k), P (lastRow₄ (jE x : G k m)) := fun x =>
    (P_fin hmat st.cs (g' := 1) fun v => by rw [(C.jE x).2 v, map_one]).2 (P_one st.cs)
  have Fn : ∀ g σ, Near Set.univ 0 (M ^ e) σ → FinitePartIntegrand h (T v) P v' (g * σ) = FinitePartIntegrand h (T v) P v' g := fun g σ hσ => by
    unfold FinitePartIntegrand cutoffCoefficient
    rw [map_mul, coeff_mul_eq_of_level (hco1 k n 1) 0 L2 (near_up hX st hσ), coeff_mul_eq_of_level (hco1 k m (-1)) 0 L' hσ]
    simp only [P_near (hbas k) C hmat hm st.cs g hσ]
  have Fu := F_uni hpsi hco2 hmat hm h (T v) P v' L4 hv'
  refine ⟨fun x => ?_, fun g σ hσ => ⟨P_near (hbas k) C hmat hm st.cs g hσ, Fn g σ hσ⟩, fun z hz hNK hx => ?_⟩
  · simp only [cutoffCoefficient, c1 x, if_true, one_mul]
    rw [L3 _ fun u _ => upE x u]
  obtain ⟨x0, hx0⟩ := hx
  obtain ⟨g₁, x₁, e0, e1, e2, e3, e4, e5⟩ := split C S z
  have hNK1 : ∀ v ∉ S, NK v x₁ := fun v hv => by
    have := hNK v hv
    unfold NK at *
    rwa [e0, map_mul, e3 v (by simpa using hv), one_mul] at this
  obtain ⟨y, σ₀, hy, yi, yS, hσ₀, ex⟩ := off_dec (hbas k) C hmat S x₁ e4 e5 hNK1 (M ^ e) (isModulus_pow₂ st.md e)
  have E1 : ∀ x, FinitePartIntegrand h (T v) P v' (jE x * z) = FinitePartIntegrand h (T v) P v' (jE x * g₁) := fun x => by
    have : jE x * z = y * (jE x * g₁) * σ₀ := by
      rw [mul_comm_of_components_eq_one C y (jE x * g₁) (Or.inl yi) fun v => by
        by_cases hv : v ∈ S
        · exact Or.inl (yS v hv)
        · right; rw [map_mul, (C.jE x).2 v, e3 v (by simpa using hv), one_mul], e0, ex]
      simp only [mul_assoc]
    rw [this, Fn _ _ hσ₀, Fu _ _ hy]
  have hg1 : glInfiniteComponent g₁ = 1 := e1.trans hz
  have hx1 : FinitePartIntegrand h (T v) P v' (jE x0 * g₁) ≠ 0 := by rw [← E1]; exact hx0
  have hP0 : P (lastRow₄ (jE x0 * g₁)) := by
    by_contra hn
    exact hx1 (by simp [FinitePartIntegrand, cutoffCoefficient, hn])
  have hPg : P (lastRow₄ g₁) := (P_fin hmat st.cs fun v => by rw [map_mul, (C.jE x0).2 v, one_mul]).1 hP0
  have cm : ∀ (x : GL (Fin m) (EE k)) (g : G k m), glInfiniteComponent g = 1 → jE x * g = g * jE x := fun x g hg =>
    mul_comm_of_components_eq_one C _ _ (Or.inr hg) fun v => Or.inl ((C.jE x).2 v)
  rcases hwSu k m n h X S M₁ M e l T P st v hv L1 g₁ hg1 e3 hPg with h0 | ⟨uu, σ, hU, hN, hg, hval⟩
  · exfalso
    apply hx1
    simp only [FinitePartIntegrand, cutoffCoefficient, hP0, if_true]
    rw [cm x0 g₁ hg1, map_mul, h0 _ fun u _ => upE x0 u]; simp
  · have ui : glInfiniteComponent uu = 1 := by
      have := congrArg glInfiniteComponent hg
      rw [map_mul, hg1, infinite_component_eq_one_of_near_zero hN, mul_one] at this
      exact this.symm
    have E2 : ∀ x, FinitePartIntegrand h (T v) P v' (jE x * g₁) = co 1 0 v (up h (jE x)) * co (-1) 0 v' (jE x) := fun x => by
      have : jE x * g₁ = uu * (jE x * σ) := by rw [hg, ← mul_assoc, cm x uu ui, mul_assoc]
      rw [this, Fu _ _ hU]
      have hPσ : P (lastRow₄ (jE x * σ)) := (P_fin hmat st.cs (g' := σ) fun v => by rw [map_mul, (C.jE x).2 v, one_mul]).2 (by
        rw [hg, lastRow_mul_of_unipotent (hmat _ _) hm _ _ hU] at hPg; exact hPg)
      have a1 : co 1 0 (T v) (up h (jE x * σ)) = co 1 0 v (up h (jE x)) := by
        rw [cm x σ (infinite_component_eq_one_of_near_zero hN), map_mul, hval _ fun u _ => upE x u]
      have a2 : co (-1) 0 v' (jE x * σ) = co (-1) 0 v' (jE x) := coeff_mul_eq_of_level (hco1 k m (-1)) 0 hL' (near_mono hN (Set.subset_univ _) (n1 st)) _
      simp only [FinitePartIntegrand, cutoffCoefficient, hPσ, if_true, one_mul]
      rw [a1, a2]
    refine ⟨fun u => ?_, fun x => (E1 x).trans (E2 x)⟩
    by_cases hu : u ∈ S
    · refine ⟨(gv u uu)⁻¹, uni_inv (hmat _ _) _ (unipotent_local_component u uu hU), ?_⟩
      rw [← e2 u hu, hg, map_mul, inv_mul_cancel_left]
      exact (hN.2.2 u).1
    · exact hNK u hu

end GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
