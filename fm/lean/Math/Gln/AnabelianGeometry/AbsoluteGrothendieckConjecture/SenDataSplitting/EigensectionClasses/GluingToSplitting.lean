import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.SplittingConsequences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GluingStatements

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 Filter Topology PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}

theorem smul_eq_C_smul_pi (t : CC) (v : Fin R → PowerSeries CC) : t • v = (C t : PowerSeries CC) • v := by
  funext r
  simp [smul_eq_C_mul]

def formalEigenSolutions (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (y : CC) : Submodule CC (Fin R → PowerSeries CC) where
  carrier := {v | ∀ i, ThetaConnection T v i = (1 + C y * X) * v i}
  add_mem' := fun {a b} ha hb i => by rw [thetaOperator_add, Pi.add_apply, ha, hb, Pi.add_apply, mul_add]
  zero_mem' := fun i => by simp [thetaOperator_zero]
  smul_mem' := fun c v hv i => by
    rw [smul_eq_C_smul_pi, thetaOperator_smul₂, hv]
    simp only [derivative_C, Pi.smul_apply, smul_eq_mul]
    ring

theorem eq_zero_of_mem_formalEigenSolutions_of_X_sq_dvd {C0 : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hC : (1 - T) * T = (X : PowerSeries CC) • C0)
    {y : CC} {v : Fin R → PowerSeries CC} (hv : v ∈ formalEigenSolutions T y) (h2 : ∀ i, (X : PowerSeries CC) ^ 2 ∣ v i) : v = 0 := by
  have key : ∀ n : ℕ, ∀ i, (X : PowerSeries CC) ^ (n + 2) ∣ v i := by
    intro n
    induction n with
    | zero => exact h2
    | succ n ih =>
      choose u hu using ih
      have e : v = (X : PowerSeries CC) ^ (n + 2) • u := funext hu
      have h1 : ∀ i, ((n : PowerSeries CC) + 1) * u i + (T *ᵥ u) i = X * (C y * u i - derivative (R := CC) (u i)) := by
        intro i
        have h3 := hv i
        rw [e, thetaOperator_smul₂, Derivation.leibniz_pow, derivative_X] at h3
        simp only [ThetaConnection, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_succ_sub_one] at h3
        refine mul_left_cancel₀ (pow_ne_zero (n + 2) X_ne_zero) ?_
        push_cast at h3
        linear_combination h3
      have h4 : ((n : PowerSeries CC) + 1) • u + T *ᵥ u = (X : PowerSeries CC) • fun i =>
          C y * u i - derivative (R := CC) (u i) := funext h1
      have h5 := congrArg (fun z => (1 - T) *ᵥ z) h4
      simp only [mulVec_add, mulVec_smul, mulVec_mulVec, hC, smul_mulVec, sub_mulVec, one_mulVec] at h5
      intro i
      have h6 := congrFun h5 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h6
      have h7 := congrArg constantCoeff (h1 i)
      have h8 := congrArg constantCoeff h6
      simp only [map_add, map_mul, map_sub, map_natCast, map_one, constantCoeff_X, zero_mul, add_zero] at h7 h8
      have n1 : ((n : CC) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
      have n2 : ((n : CC) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := CC) (n + 1)
      have h9 := sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left n1)
      have h10 : ((n : CC) + 1 + 1) * constantCoeff (u i) = 0 := by linear_combination h7 + h9
      obtain ⟨g, hg⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp h10).resolve_left n2)
      exact ⟨g, by rw [hu i, hg]; ring⟩
  funext i
  ext n
  exact X_pow_dvd_iff.mp (key (n + 1) i) n (by omega)

theorem finiteDimensional_formalEigenSolutions {C0 : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hC : (1 - T) * T = (X : PowerSeries CC) • C0)
    (y : CC) : FiniteDimensional CC (formalEigenSolutions T y) := by
  let l : formalEigenSolutions T y →ₗ[CC] (Fin R → Fin 2 → CC) :=
    { toFun := fun v i k => coeff k (v.1 i)
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  refine FiniteDimensional.of_injective l ((injective_iff_map_eq_zero l).mpr fun v hv => Subtype.ext ?_)
  exact eq_zero_of_mem_formalEigenSolutions_of_X_sq_dvd hC v.2 fun i => X_pow_dvd_iff.mpr fun m hm => congrFun (congrFun hv i) ⟨m, hm⟩

theorem exists_radius_isEig_of_holR (hc : holomorphicClosureProperties β) (hm : ∀ r, 0 < r → ∀ f, IsHolomorphicOverRadius β r f → ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f)
    {C0 : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hC : (1 - T) * T = (X : PowerSeries CC) • C0) (y : CC) :
    ∃ r1 : ℝ, 0 < r1 ∧ ∀ r, r1 ≤ r → ∀ v ∈ formalEigenSolutions T y, (∀ i, IsHolomorphicOverRadius β r (v i)) → IsEig β T y v := by
  have := finiteDimensional_formalEigenSolutions hC y
  let V : {r : ℝ // 0 < r} → Submodule CC (formalEigenSolutions T y) := fun r =>
    { carrier := {v | ∀ i, IsHolomorphicOverRadius β r (v.1 i)}
      add_mem' := fun ha hb i => (holomorphicOnRadiusSubring hc r r.2).add_mem (ha i) (hb i)
      zero_mem' := fun _ => (holomorphicOnRadiusSubring hc r r.2).zero_mem
      smul_mem' := fun c v hv i => by
        have := (holomorphicOnRadiusSubring hc r r.2).mul_mem (holR_C₂ hc.zero r c) (hv i)
        show IsHolomorphicOverRadius β r (c • v.1 i)
        rw [smul_eq_C_mul]
        exact this }
  obtain ⟨r1, hr1⟩ : ∃ r1, ∀ r, Module.finrank CC (V r1) ≤ Module.finrank CC (V r) :=
    ⟨Function.argmin (fun r => Module.finrank CC (V r)), fun r => Function.argmin_le (fun r => Module.finrank CC (V r)) r⟩
  refine ⟨r1, r1.2, fun r hr v hv hh => ⟨fun i r' hr' => ?_, hv⟩⟩
  have h1 : (⟨v, hv⟩ : formalEigenSolutions T y) ∈ V r1 := fun i => hm r (r1.2.trans_le hr) _ (hh i) r1 r1.2 hr
  rcases le_total r' r1 with h2 | h2
  · exact hm r1 r1.2 _ (h1 i) r' hr' h2
  · have h3 : V ⟨r', hr'⟩ = V r1 := Submodule.eq_of_le_of_finrank_le
      (fun a ha i => hm r' hr' _ (ha i) r1 r1.2 h2) (hr1 _)
    rw [← h3] at h1
    exact h1 i

theorem eigensectionClass_expand (hc : holomorphicClosureProperties β)
    (hL3 : ∀ (y : CC) (f : PowerSeries CC), f ≠ 0 → Hol β f → Hol β (es y * f) → Eqv β 0 y)
    (hM : ∀ (y : CC) (f g : PowerSeries CC), g ≠ 0 → derivative (R := CC) f * g - f * derivative (R := CC) g =
      C y * (f * g) → ∃ c : CC, f = C c * es y * g)
    {x : Fin R → CC} {w : Fin R → Fin R → PowerSeries CC} (hd : (Matrix.of w).det ≠ 0)
    (hw : ∀ i, IsEig β T (x i) (w i)) {y : CC} {u : Fin R → PowerSeries CC} (hu : IsEig β T y u) :
    ∃ f : Fin R → PowerSeries CC, (∀ i, Hol β (f i)) ∧ u = ∑ i, f i • w i := by
  let W : Matrix (Fin R) (Fin R) (holomorphicSubring hc) := fun r i => ⟨w i r, (hw i).1 r⟩
  have hW : (holomorphicSubring hc).subtype.mapMatrix W = (Matrix.of w)ᵀ := rfl
  set g := ((Matrix.of w)ᵀ).det with hg
  have g0 : g ≠ 0 := by rwa [hg, det_transpose]
  have gh : Hol β g := by
    rw [hg, ← hW, ← RingHom.map_det]
    exact W.det.2
  set f := ((Matrix.of w)ᵀ).adjugate *ᵥ u with hf
  have fh : ∀ i, Hol β (f i) := mulVec_apply_mem_of_mem (holomorphicSubring hc) (fun i j => by
    rw [← hW, ← RingHom.map_adjugate]
    exact (W.adjugate i j).2) hu.1
  have e : g • u = ∑ i, f i • w i := by
    rw [← mulVec_w, hf, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  have h1 : ∑ i, (X * (derivative (R := CC) (f i) * g - f i * derivative (R := CC) g - C (y - x i) * (f i * g))) • w i = 0 := by
    funext r
    have h2 := congrFun (congrArg (ThetaConnection T) e) r
    have h3 := congrFun e r
    rw [thetaOperator_sum, thetaOperator_smul₂, hu.2] at h2
    simp only [Finset.sum_apply, thetaOperator_smul₂, (hw _).2, Pi.smul_apply, smul_eq_mul] at h2 h3
    have h4 : ∑ i, X * (derivative (R := CC) (f i) * g - f i * derivative (R := CC) g - C (y - x i) * (f i * g)) * w i r =
        g * ∑ i, (X * derivative (R := CC) (f i) * w i r + f i * ((1 + C (x i) * X) * w i r)) -
          (X * derivative (R := CC) g + g * (1 + C y * X)) * ∑ i, f i * w i r := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_sub]; ring
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [h4, ← h2, ← h3]
    ring
  choose c hcc using fun i => hM (y - x i) (f i) g g0
    (sub_eq_zero.mp ((mul_eq_zero.mp (congrFun (eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd h1) i)).resolve_left X_ne_zero))
  refine ⟨fun i => C (c i) * es (y - x i), fun i => ?_, smul_right_injective _ g0 ?_⟩
  · by_cases h0 : c i = 0
    · simp only [h0, map_zero, zero_mul]
      exact (holomorphicSubring hc).zero_mem
    · obtain ⟨a, ha⟩ := hL3 (y - x i) (C (c i) * g) (mul_ne_zero (by simpa using h0) g0)
        ((holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) gh) (by rw [mul_left_comm, ← mul_assoc, ← hcc]; exact fh i)
      simp only [ha, zero_add]
      exact (holomorphicSubring hc).mul_mem (hol_C₂ hc.zero _) (eigensection_hol_es a)
  · simp only [e, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hcc i, mul_comm g]

theorem gluing_of_discFunctionProperties (hF : FunAuxiliaryStatement p) : Glue_Cut p := by
  intro CC _ _ _ _ _ io h R β T C0 XX hio hβ hT hC hG
  obtain ⟨hops, -, -, -, -, -, hL3, hM, -, -⟩ := hF CC io h β hio hβ
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear hβ
  have hc : holomorphicClosureProperties β := ⟨l0, l1, l2, fun r hr f g hf hg =>
    ⟨(hops r hr f g hf hg).1, (hops r hr f g hf hg).2.1, (hops r hr f g hf hg).2.2.1⟩⟩
  have hm : ∀ r, 0 < r → ∀ f, IsHolomorphicOverRadius β r f → ∀ r', 0 < r' → r' ≤ r → IsHolomorphicOverRadius β r' f :=
    fun r hr f hf => (hops r hr f f hf hf).2.2.2
  choose r1 hr1 hst using fun y => exists_radius_isEig_of_holR hc hm hC y
  let rs : ℝ := 1 + ∑ y ∈ XX, r1 y
  have hs0 : 0 ≤ ∑ y ∈ XX, r1 y := Finset.sum_nonneg fun y _ => (hr1 y).le
  have hrs : ∀ y ∈ XX, r1 y ≤ rs := fun y hy => by
    have := Finset.single_le_sum (f := r1) (fun y _ => (hr1 y).le) hy
    simp only [rs]
    linarith
  obtain ⟨r, hr, hv⟩ := hG rs
  choose n f y u hu e using fun k => hv _ ⟨k, Or.inr rfl⟩
  have hdet : Matrix.detRowAlternating (fun k : Fin R => (Pi.single k X : Fin R → PowerSeries CC)) ≠ 0 := by
    have : (fun k : Fin R => (Pi.single k X : Fin R → PowerSeries CC)) = Matrix.diagonal fun _ => X := by
      ext k i : 2
      simp [Pi.single_apply, Matrix.diagonal_apply, eq_comm]
    rw [this]
    show Matrix.det _ ≠ 0
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero
  rw [funext e, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  rw [MultilinearMap.map_smul_univ] at hσ
  have hd : (Matrix.of fun k => u k (σ k)).det ≠ 0 := right_ne_zero_of_smul hσ
  have hw : ∀ k, IsEig β T (y k (σ k)) (u k (σ k)) := fun k =>
    hst _ r ((hrs _ (hu k _).2.1).trans hr) _ (fun i => ((hu k _).2.2 i).2) fun i => ((hu k _).2.2 i).1
  have key : ∀ v : Fin R → PowerSeries CC, (∃ k, v = (fun i => T i k) ∨ v = Pi.single k X) →
      ∃ a : Fin R → PowerSeries CC, (∀ i, Hol β (a i)) ∧ v = ∑ i, a i • u i (σ i) := by
    intro v hv
    have h1 : ∀ r0, ∃ r, r0 ≤ r ∧ 0 < r ∧ ∃ a : Fin R → PowerSeries CC, (∀ i, IsHolomorphicOverRadius β r (a i)) ∧
        v = ∑ i, a i • u i (σ i) := fun r0 => by
      obtain ⟨r, hr, hv'⟩ := hG (max r0 rs)
      have r0' : 0 < r := lt_of_lt_of_le (by simp only [rs]; linarith) ((le_max_right _ _).trans hr)
      obtain ⟨m, g, t, z, hz, ez⟩ := hv' v hv
      choose b hb eb using fun j => eigensectionClass_expand hc hL3 hM hd hw
        (hst _ r ((hrs _ (hz j).2.1).trans ((le_max_right _ _).trans hr)) _ (fun i => ((hz j).2.2 i).2)
          fun i => ((hz j).2.2 i).1)
      refine ⟨r, (le_max_left _ _).trans hr, r0', fun i => ∑ j, g j * b j i, fun i =>
        (holomorphicOnRadiusSubring hc r r0').sum_mem fun j _ => (holomorphicOnRadiusSubring hc r r0').mul_mem (hz j).1 (hb j i r r0'), ?_⟩
      rw [ez]
      simp only [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, ← eb j]
    obtain ⟨-, -, -, a, -, ea⟩ := h1 0
    refine ⟨a, fun i r' hr' => ?_, ea⟩
    obtain ⟨r2, h2, h3, a', ha', ea'⟩ := h1 r'
    have h4 : a - a' = 0 := eq_zero_of_sum_smul_eq_zero_of_det_ne_zero₂ hd (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [← ea, ← ea', sub_self])
    rw [sub_eq_zero.mp h4]
    exact hm r2 h3 _ (ha' i) r' hr' h2
  choose a1 ha1 e1 using fun k => key _ ⟨k, Or.inl rfl⟩
  choose a2 ha2 e2 using fun k => key _ ⟨k, Or.inr rfl⟩
  refine ⟨_, _, fun i j => (hT i j).1, ⟨C0, fun i j => (hT i j).2, hC⟩, hw, Matrix.of fun i k => a1 k i,
    Matrix.of fun i k => a2 k i, fun i j => ⟨ha1 j i, ha2 j i⟩, ?_, ?_⟩
  · refine Matrix.ext fun r k => ?_
    simpa [Matrix.mul_apply, mul_comm] using congrFun (e1 k) r
  · refine Matrix.ext fun r k => ?_
    simpa [Matrix.mul_apply, mul_comm, Matrix.one_apply, Pi.single_apply] using congrFun (e2 k) r

end
end AbsoluteGrothendieck.W71.Ch
