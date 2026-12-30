import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.GaugeComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] {m n : ℕ}

theorem norm_localPart_inv_mul_norm (z : (Ad k)ˣ) (v : Pl k) : ‖pv v (z⁻¹).val‖ * ‖pv v z.val‖ = 1 := by
  rw [← norm_mul, ← map_mul, Units.inv_mul, map_one, norm_one]

theorem near_mono {S S' : Set (Pl k)} {ε : ℝ} {M M' : (Ad k)ˣ} {y : G k n} (hy : Near S ε M y) (hS : S ⊆ S')
    (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S' ε M' y :=
  ⟨hy.1, fun v hv => hy.2.1 v fun q => hv (hS q), fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans (hM v)⟩⟩

theorem unit_S (hmat : St_mat) (hcmp : AdelicGLComponentProperties k m) (hom : OmApi k m) (u : Pl k) (y o : G k m) (s : Fin m → (Ad k)ˣ) (C : ℝ)
    (hy : Uni y) (ho : o ∈ BoundedEntriesSet₂ C) (hnk : NK u (y * dg s * o)) (i : Fin m) : ‖pv u (s i).val‖ = 1 := by
  obtain ⟨y', hy', hk⟩ := hnk
  have e1 : y' * gv u (y * dg s * o) * (gv u o)⁻¹ = (y' * gv u y) * dg (fun i => Units.map (pv u).toMonoidHom (s i)) := by
    rw [map_mul, map_mul, GeneralLinearForms.Proofs₂.MirabolicFactorization.localComponent_diagonalUnits]; simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hb := (KO u m).mul_mem hk ((KO u m).inv_mem (hom.ko C o ho u))
  rw [e1] at hb
  have hU : Uni (y' * gv u y) := uni_mul hmat _ _ hy'
    (((hmat _ m).z0 _).2.1.2 ((((hmat (Ad k) m).map _ (pv u)).2.2.2 y).2.2.2 0 (((hmat _ m).z0 _).2.1.1 hy)))
  have h2 := (hcmp.ko u _).1 hb i i
  rw [diag_val _ _ hU, diag_inv hmat _ _ hU] at h2
  have a1 : ‖pv u (s i).val‖ ≤ 1 := h2.1
  have a2 : ‖pv u ((s i)⁻¹).val‖ ≤ 1 := by
    have := h2.2; rw [← map_inv] at this; exact this
  have a3 := norm_localPart_inv_mul_norm (s i) u
  refine le_antisymm a1 ?_
  rw [← a3]
  exact mul_le_of_le_one_left (norm_nonneg _) a2

theorem norm_localPart_root_eq_one (u : Pl k) (s : Fin m → (Ad k)ˣ) (hs : ∀ i, ‖pv u (s i).val‖ = 1) (i : Fin m) : ‖pv u (rt s i).val‖ = 1 := by
  unfold rt
  rw [Units.val_mul, map_mul, norm_mul, hs i, one_mul]
  split_ifs with h
  · have := norm_localPart_inv_mul_norm (s ⟨i.val + 1, h⟩) u
    rwa [hs, mul_one] at this
  · simp

theorem integral_natU_mul_of_integral_natU_mul_modulus_pow (hb : AdeleComponentProperties k) (S : Set (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ S M) (e N₀ : ℕ) (hN₀ : N₀ ≠ 0) (a : (Ad k)ˣ)
    (hu : ∀ u ∈ S, ‖pv u a.val‖ = 1) (h : IsIntegralAdele₂ ((natCastIdele k N₀ hN₀ * M ^ e).val * a.val)) : IsIntegralAdele₂ ((natCastIdele k N₀ hN₀).val * a.val) := by
  intro v
  by_cases hv : v ∈ S
  · rw [map_mul, norm_mul, hu v hv, mul_one, natCastIdele_val]; exact integralAdele_natCast₂ hb N₀ v
  · have := h v
    rwa [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow, hM.2.2 v hv, one_pow,
      mul_one, ← norm_mul, ← map_mul] at this

variable [AdeleTopologyProperties k] [AdeleTopologyProperties k']

theorem smooth_bound_level_of_average (hfmT : TranslateMeanProperties) (hcmp' : AdelicGLComponentProperties k' n) (hrt : RightTranslationProperties k' n) (X : Dat k k') (h : m ≤ n) (hext : ExtensionEmbeddingProperties X.toExt h)
    {η : (Ad k')ˣ →* ℂ} {S₁ : Finset (Pl k)} {A : Sys k'} {M₁ : (Ad k)ˣ} {φ : AdelicBoundedContinuous k' n} {V : Submodule ℂ (AdelicBoundedContinuous k' n)} {ε : ℝ}
    {v : (Fin m → EE k) → AdelicBoundedContinuous k' n} {t : Fin m → (Ad k)ˣ} {t' : Fin n → (Ad k')ˣ} {D : (Ad k)ˣ} {D' : (Ad k')ˣ} {S : Finset (Pl k)}
    {r : ℕ} {M : (Ad k)ˣ} {e l : ℕ} {T : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n} {P : (Fin m → Ad k) → Prop}
    (st : TestVectorBaseData X h η S₁ A M₁ φ V ε v t t') (ss : PlaceSetDependentData X h D D' M₁ S₁ t t' S r M e l T P) (x : Fin m → EE k) :
    IsInvariantRationalUnipotentFromRow n (T (v x)) ∧ IsSmoothVector₃ (T (v x)) ∧ (∀ N, pN N (T (v x)) ≤ pN N (v x)) ∧ ‖T (v x)‖ ≤ ‖v x‖ ∧ IsIntegralAdele₂ (X.ιu (M ^ e)).val ∧
      Lev Set.univ (X.ιu (M ^ e)) (T (v x)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hfmT k k' n X.toExt S (M ^ e) T ss.kf.1
  have hV := (st.mem (v x)).1 (st.ki.mem x).1
  have hsub : placesOver₉ k' (S₁ : Set (Pl k)) ⊆ placesOver₉ k' (S : Set (Pl k)) := fun u q => Finset.mem_coe.2 (ss.sub (Finset.mem_coe.1 q))
  have hin : In η (placesOver₉ k' (S : Set (Pl k))) A (v x) := ⟨hV.1.1, hV.1.2.1, fun u hu => hV.1.2.2 u fun q => hu (hsub q)⟩
  have hcard : ∀ u ∉ placesOver₉ k' (S : Set (Pl k)), (A u).card = n := fun u hu => (hin.2.2 u hu).1
  have n1 : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M₁.val‖ := fun v => by
    have a := ss.compatibleData.le v
    rw [Units.val_mul, map_mul, norm_mul] at a
    calc ‖pv v M.val‖ = ‖pv v M.val‖ * (‖pv v (M₁⁻¹).val‖ * ‖pv v M₁.val‖) := by rw [norm_localPart_inv_mul_norm, mul_one]
      _ = ‖pv v M.val‖ * ‖pv v (M₁⁻¹).val‖ * ‖pv v M₁.val‖ := by ring
      _ ≤ 1 * ‖pv v M₁.val‖ := mul_le_mul_of_nonneg_right a (norm_nonneg _)
      _ = _ := one_mul _
  have n2 : ∀ v, ‖pv v (M ^ e).val‖ ≤ ‖pv v M.val‖ := fun v => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
    exact pow_le_of_le_one (norm_nonneg _) (ss.compatibleData.md.2.1 v) ss.pos.ne'
  have n1' : ∀ w, ‖pv w (X.ιu M).val‖ ≤ ‖pv w (X.ιu M₁).val‖ := fun w => (hext.le w _ _).2 (n1 _)
  have n2' : ∀ w, ‖pv w (X.ιu (M ^ e)).val‖ ≤ ‖pv w (X.ιu M).val‖ := fun w => (hext.le w _ _).2 (n2 _)
  refine ⟨(f5 η A (v x) hcard hin).1.1, (f4 _ (st.ki.mem x).2).1, (f4 _ (st.ki.mem x).2).2, ?_, ?_, ?_⟩
  · exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) f1)
  · refine (hext.itg _).2 ?_
    rw [Units.val_pow_eq_pow_val]; exact integral_adele_pow ss.compatibleData.md.2.1 e
  · refine hcmp'.lev Set.univ _ _ (T (v x)).continuous fun u _ => ?_
    by_cases hu : u ∈ placesOver₉ k' (S : Set (Pl k))
    · have L1 : Lev (placesOver₉ k' (S : Set (Pl k))) (X.ιu M) (v x) := fun y g hy => hV.2 y g (near_mono hy (Set.subset_univ _) n1')
      have L2 := (ss.kf.2 (v x) hin.1.1 L1).1
      exact fun y g hy => L2 y g (near_mono hy (by rintro _ rfl; exact hu) fun _ => le_rfl)
    · intro y g hy
      have hoff : Off (S : Set (Pl k)) y := fun w hw => hy.2.1 w (by rintro rfl; exact hu hw)
      have e1 : RightTranslationOperator₂ y (v x) = v x := by
        ext g'
        rw [hrt.app]
        exact hV.2 y g' (near_mono hy (Set.subset_univ _) fun w => (n2' w).trans (n1' w))
      have e2 : RightTranslationOperator₂ y (T (v x)) = T (v x) := by
        have := congrArg (fun L : AdelicBoundedContinuous k' n →L[ℂ] AdelicBoundedContinuous k' n => L (v x)) (f3 y hoff)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [← this, e1]
      rw [← hrt.app, e2]

end GeneralLinearForms.Proofs₂.TestFunctionGauge
