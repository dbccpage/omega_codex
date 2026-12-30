import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Cutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.LogDeterminantNearIdentity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.TestFunctionGauge (norm_localPart_inv_mul_norm near_mono)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (near_inv infinite_component_eq_one_of_near_zero)
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (uni_inv uni_mul unipotent_local_component norm_sub_one_le_one_of_mem_integral)
open GeneralLinearForms.Proofs₂.L_c69 (placesOver_self₂ unitsMap_eq_id isModulus_pow₂)
open GeneralLinearForms.Proofs₂.TestFunctionUnits (norm_localPart_le_of_norm_inv_mul_le_one coeff_mul_eq_of_level)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem uni_of_comp (B : AdeleComponentProperties k) (g : G k m) (h1 : Uni (glInfiniteComponent g)) (h2 : ∀ v, Uni (gv v g)) : Uni g := fun a b hab => by
  refine B.ext _ _ ?_ fun v => ?_
  · have : pinf (g.val a b) = (glInfiniteComponent g).val a b := rfl
    rw [this, h1 a b hab]; split_ifs <;> simp
  · have : pv v (g.val a b) = (gv v g).val a b := rfl
    rw [this, h2 v a b hab]; split_ifs <;> simp

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin m) R) := fun a b _ => by simp [Matrix.one_apply]

theorem mul_comm_of_components_eq_one (C : AdelicGLComponentProperties k m) (a b : G k m) (hi : glInfiniteComponent a = 1 ∨ glInfiniteComponent b = 1) (hv : ∀ v, gv v a = 1 ∨ gv v b = 1) : a * b = b * a := by
  refine C.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul]; rcases hi with h | h <;> rw [h, one_mul, mul_one]
  · rw [map_mul, map_mul]; rcases hv v with h | h <;> rw [h, one_mul, mul_one]

theorem gv_up_comm (Mt : St_mat) (h : m ≤ n) (u : Pl k) (g : G k m) : gv u (up h g) = up h (gv u g) := ((Mt (Ad k) n).map _ (pv u)).2.1 m h g
theorem ginf_up_comm (Mt : St_mat) (h : m ≤ n) (g : G k m) : glInfiniteComponent (up h g) = up h (glInfiniteComponent g) := ((Mt (Ad k) n).map _ pinf).2.1 m h g
theorem uni_up (Mt : St_mat) (h : m ≤ n) {R : Type} [CommRing R] {y : GL (Fin m) R} (hy : Uni y) : Uni (up h y) := by
  rw [((Mt R n).z0 _).2.1]
  exact ((Mt R n).up m h y).2.2.1 0 ((((Mt R m).z0 _).2.1).1 hy)

theorem off_dec (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (Mt : St_mat) (S : Finset (Pl k)) (x₁ : G k m) (hinf : glInfiniteComponent x₁ = 1) (hS : ∀ u ∈ S, gv u x₁ = 1)
    (hNK : ∀ v ∉ S, NK v x₁) (M' : (Ad k)ˣ) (hM' : IsModulus₂ S M') :
    ∃ y σ : G k m, Uni y ∧ glInfiniteComponent y = 1 ∧ (∀ u ∈ S, gv u y = 1) ∧ Near Set.univ 0 M' σ ∧ x₁ = y * σ := by
  have key : ∀ v : Pl k, ∃ y : GL (Fin m) (v.adicCompletion k), Uni y ∧ y * gv v x₁ ∈ KO v m ∧ (gv v x₁ ∈ KO v m → y = 1) := by
    intro v
    by_cases hk : gv v x₁ ∈ KO v m
    · exact ⟨1, uni_one, by rwa [one_mul], fun _ => rfl⟩
    · have hv : v ∉ S := fun hv => hk (by rw [hS v hv]; exact one_mem _)
      obtain ⟨y, hy, hy'⟩ := hNK v hv
      exact ⟨y, hy, hy', fun h => absurd h hk⟩
  choose Y hY1 hY2 hY3 using key
  obtain ⟨y0, a, b⟩ := C.ex 1 Y ((C.ae x₁).mono fun v hv => by rw [hY3 v hv]; exact one_mem _)
  have hU : Uni y0 := uni_of_comp B y0 (by rw [a]; exact uni_one) fun v => by rw [b v]; exact hY1 v
  refine ⟨y0⁻¹, y0 * x₁, uni_inv (Mt _ _) _ hU, by rw [map_inv, a, inv_one], fun u hu => ?_, ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩, by group⟩
  · rw [map_inv, b u, hY3 u (by rw [hS u hu]; exact one_mem _), inv_one]
  · rw [map_mul, a, hinf, one_mul, ← map_one glInfiniteComponent]; exact (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.near_one (k := k) (n := m) Set.univ M').1
  · rw [map_mul, b v]
    refine ⟨hY2 v, fun a' b' => ?_⟩
    by_cases hv : v ∈ S
    · rw [hS v hv, hY3 v (by rw [hS v hv]; exact one_mem _)]; simp
    · rw [hM'.2.2 v (by simpa using hv)]
      exact norm_sub_one_le_one_of_mem_integral B C v _ (hY2 v) a' b'

theorem psi_can (hp : St_psi) (z : Ad k) : psi z * psi (algebraMap k _ (-1) * z) = 1 := by
  rw [← (hp k).1, map_neg, map_one, neg_one_mul, add_neg_cancel]
  have := (hp k).2.2.2.1 0
  rwa [map_zero] at this

section
variable [AdeleTopologyProperties k] {h : m ≤ n} {X : Dat k k} {S : Finset (Pl k)} {M₁ M : (Ad k)ˣ} {e l : ℕ} {T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n} {P : (Fin m → Ad k) → Prop}

theorem n1 (st : RamifiedCutoffData X h S M₁ M e l T P) (v : Pl k) : ‖pv v M.val‖ ≤ ‖pv v M₁.val‖ := by
  refine norm_localPart_le_of_norm_inv_mul_le_one _ M₁ _ ?_
  have := st.le v
  rwa [Units.val_mul, mul_comm] at this

theorem n2 (st : RamifiedCutoffData X h S M₁ M e l T P) (v : Pl k) : ‖pv v (M ^ e).val‖ ≤ ‖pv v M.val‖ := by
  rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]
  exact pow_le_of_le_one (norm_nonneg _) (st.md.2.1 v) st.epos.ne'

theorem j_eq (st : RamifiedCutoffData X h S M₁ M e l T P) (g : G k m) : X.j h g = up h g := by
  simp only [Ext.j, MonoidHom.comp_apply, st.id, GeneralLinearGroup.map_id, MonoidHom.id_apply]

theorem near_up (hX : ExtensionEmbeddingProperties X.toExt h) (st : RamifiedCutoffData X h S M₁ M e l T P) {S' : Set (Pl k)} {M' : (Ad k)ˣ} {y : G k m} (hy : Near S' 0 M' y) : Near S' 0 M' (up h y) := by
  have := hX.near _ _ _ _ hy
  rwa [placesOver_self₂, unitsMap_eq_id _ st.id, j_eq st] at this

theorem kf' (st : RamifiedCutoffData X h S M₁ M e l T P) (φ : AdelicBoundedContinuous k n) (hφ : IsInvariantRationalUnipotentFromRow n φ) (hL : Lev (S : Set (Pl k)) M φ) :
    Lev (S : Set (Pl k)) (M ^ e) (T φ) ∧ ∀ x, (∀ u ∈ S, gv u x = 1) → co 1 0 (T φ) x = co 1 0 φ x := by
  have := st.kf.2 φ hφ (by rw [placesOver_self₂, unitsMap_eq_id _ st.id]; exact hL)
  simp only [Off, placesOver_self₂, unitsMap_eq_id _ st.id, st.c1, MonoidHom.id_apply] at this
  exact ⟨this.1, fun x hx => this.2.1 x fun u hu => hx u (by simpa using hu)⟩

theorem base (hfmT : TranslateMeanProperties) (hco2 : St_co2) (C : AdelicGLComponentProperties k n) (Mt : St_mat) (hrt : RightTranslationProperties k n) (st : RamifiedCutoffData X h S M₁ M e l T P) (v : AdelicBoundedContinuous k n) (hv : IsInvariantRationalUnipotentFromRow n v)
    (hL : Lev Set.univ M₁ v) : Lev (S : Set (Pl k)) M v ∧ Lev Set.univ (M ^ e) (T v) ∧ (∀ x, (∀ u ∈ S, gv u x = 1) → co 1 0 (T v) x = co 1 0 v x) ∧
      ∀ Y g, Uni Y → co 1 0 (T v) (Y * g) = psi (sup 0 Y) * co 1 0 (T v) g := by
  obtain ⟨-, -, f3, -, -, f6⟩ := hfmT k k n X.toExt S (M ^ e) T st.kf.1
  have L1 : Lev (S : Set (Pl k)) M v := fun y g hy => hL y g (near_mono hy (Set.subset_univ _) (n1 st))
  obtain ⟨L2, L3⟩ := kf' st v hv L1
  refine ⟨L1, ?_, L3, fun Y g hY => ?_⟩
  · refine C.lev Set.univ _ _ (T v).continuous fun u _ => ?_
    by_cases hu : u ∈ S
    · exact fun y g hy => L2 y g (near_mono hy (by rintro _ rfl; exact hu) fun _ => le_rfl)
    · intro y g hy
      have hoff : Off (S : Set (Pl k)) y := fun w hw => hy.2.1 w (by
        rw [placesOver_self₂] at hw
        rintro rfl; exact hu hw)
      have e1 : RightTranslationOperator₂ y v = v := by
        ext g'
        rw [hrt.app]
        exact hL y g' (near_mono hy (Set.subset_univ _) fun w => (n2 st w).trans (n1 st w))
      have e2 : RightTranslationOperator₂ y (T v) = T v := by
        have := congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L v) (f3 y hoff)
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [← this, e1]
      rw [← hrt.app, e2]
  · have := f6 1 0 v v (Y * g) g (psi (sup 0 Y)) (fun y _ => by
      have := (hco2 k n 1 v hv 0).2.1 Y (g * y) ((((Mt _ n).z0 Y).2.2.1).1 hY)
      rwa [map_one, one_mul, ← mul_assoc] at this) 1 (map_one _)
    rwa [mul_one, mul_one] at this
end

end GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart
