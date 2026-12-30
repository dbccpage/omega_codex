import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Whittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalIntegralFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ} {d : GivenVectorRankinSelbergData k m n} {c : RankinSelbergChoices k m n}

theorem up_jFin (hC : St_cmp) (hM : St_mat) (h : m ≤ n) (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) :
    up h (finitePlaceEmbedding v x : G k m) = finitePlaceEmbedding v (up h x) := by
  apply (hC k n).ext
  · show GeneralLinearGroup.map pinf (up h (finitePlaceEmbedding v x)) = _
    rw [((hM (Ad k) n).map _ pinf).2.1 m h]
    show up h (glInfiniteComponent (finitePlaceEmbedding v x)) = _
    rw [((hC k m).jF v x).1, ((hC k n).jF v _).1, map_one]
  · intro u
    show GeneralLinearGroup.map (pv u) (up h (finitePlaceEmbedding v x)) = _
    rw [((hM (Ad k) n).map _ (pv u)).2.1 m h]
    show up h (gv u (finitePlaceEmbedding v x)) = _
    by_cases hu : u = v
    · subst hu; rw [((hC k m).jF u x).2.1, ((hC k n).jF u _).2.1]
    · rw [((hC k m).jF v x).2.2 u hu, ((hC k n).jF v _).2.2 u hu, map_one]

theorem comm_v (hC : St_cmp) (v : Pl k) (X : GL (Fin n) (v.adicCompletion k)) (y : G k n) (hy : gv v y = 1) :
    finitePlaceEmbedding v X * y = y * finitePlaceEmbedding v X := by
  apply (hC k n).ext
  · rw [map_mul, map_mul, ((hC k n).jF v X).1, one_mul, mul_one]
  · intro u
    by_cases hu : u = v
    · subst hu; rw [map_mul, map_mul, hy, one_mul, mul_one]
    · rw [map_mul, map_mul, ((hC k n).jF v X).2.2 u hu, one_mul, mul_one]

theorem cutoff_mul_local_iff (hC : St_cmp) (hM : St_mat) (hd : d.Ok) (hcc : c.Ok d) (y : G k m) (x : GL (Fin m) (d.v.adicCompletion k)) (hy : gv d.v y = 1) :
    cut (c.M ^ c.e * d.Mv) (lastRow₄ (y * finitePlaceEmbedding d.v x)) ↔ cut (c.M ^ c.e * d.Mv) (lastRow₄ y) ∧ ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖pv d.v d.Mv.val‖ := by
  rw [RankinSelbergWhittakerCutoff.cut_iff (hM _ _), RankinSelbergWhittakerCutoff.cut_iff (hM _ _)]
  have hMe : ‖pv d.v (c.M ^ c.e).val‖ = 1 := (L_c69.isModulus_pow₂ hcc.compatibleChoice.md c.e).2.2 d.v (fun h => hd.nv h)
  have hinv : ‖pv d.v ((c.M ^ c.e * d.Mv)⁻¹).val‖ * ‖pv d.v d.Mv.val‖ = 1 := by
    have h5 : ‖pv d.v ((c.M ^ c.e * d.Mv)⁻¹).val‖ * ‖pv d.v (c.M ^ c.e * d.Mv).val‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, norm_one]
    rwa [Units.val_mul (c.M ^ c.e), map_mul, norm_mul, hMe, one_mul] at h5
  have hpos : 0 < ‖pv d.v ((c.M ^ c.e * d.Mv)⁻¹).val‖ := by
    rcases (norm_nonneg (pv d.v ((c.M ^ c.e * d.Mv)⁻¹).val)).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hinv; exact absurd hinv zero_ne_one
  have hloc : RankinSelbergWhittakerCutoff.cl d.v (pv d.v ((c.M ^ c.e * d.Mv)⁻¹).val) (lastRow₄ x) ↔ ∀ i, ‖lastRow₄ x i - lastRow₄ 1 i‖ ≤ ‖pv d.v d.Mv.val‖ := by
    unfold RankinSelbergWhittakerCutoff.cl
    refine forall_congr' fun i => ?_
    rw [norm_mul, ← hinv]
    exact mul_le_mul_iff_right₀ hpos
  have hgv : ∀ u, u ≠ d.v → gv u (y * finitePlaceEmbedding d.v x) = gv u y := fun u hu => by
    rw [map_mul, ((hC k m).jF d.v x).2.2 u hu, mul_one]
  have hgvv : gv d.v (y * finitePlaceEmbedding d.v x) = x := by rw [map_mul, hy, one_mul, ((hC k m).jF d.v x).2.1]
  constructor
  · intro h
    refine ⟨fun u => ?_, hloc.1 (hgvv ▸ h d.v)⟩
    by_cases hu : u = d.v
    · subst hu; rw [hy]; intro i; simp
    · rw [← hgv u hu]; exact h u
  · rintro ⟨h1, h2⟩ u
    by_cases hu : u = d.v
    · subst hu; rw [hgvv]; exact hloc.2 h2
    · rw [hgv u hu]; exact h1 u

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → ForcedZeros.St_gFac := by
  intro _ _ hC hM hCo hR _ _ k _ _ _ m n d c b C₀ hd hcc hF y x hy
  have hbase := base_placesOver hd
  have hvSv : d.v ∈ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := by
    rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas]; simp [GivenVectorRankinSelbergData.PlacesWithChosenPlace]
  obtain ⟨J, iJ, yy, a, hT, -, hyy⟩ := hcc.kf.1
  obtain ⟨L, -, hL⟩ := (hCo k n d.X.c).clm 0
  have coT : ∀ (w : AdelicBoundedContinuous k n) g, co d.X.c 0 (c.T w) g = ∑ j, a j * co d.X.c 0 w (g * yy j) := by
    intro w g
    rw [← hL, hT]
    simp only [ContinuousLinearMap.coe_sum', ContinuousLinearMap.coe_smul', Finset.sum_apply, Pi.smul_apply, map_sum, map_smul,
      BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hL, ← (hCo k n d.X.c).rt 0 w (yy j) g]
    congr 2
  have hyv : ∀ j, gv d.v (yy j) = 1 := fun j => (hyy j).2.1 d.v (by
    rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas]; exact fun h => hd.nv h)
  have hτv : gv d.v (tau m d.t') = 1 := TestFunctionSupport.localComponent_diagonalGL_eq_one hM d.v _ fun i => by
    split_ifs
    · simp
    · exact (hbase i).2.1 d.v hvSv
  have hτ : ∀ g', d.X.j d.h g' * tau m d.t' = tau m d.t' * d.X.j d.h g' := fun g' => RankinSelbergWhittakerCutoff.up_tau (hM _ _) d.h _ d.t'
  have hj : ∀ g', d.X.j d.h g' = up d.h g' := fun g' => UnequalRankTestFamily.j_id d.X.toExt hd.id d.h g'
  set z : G k n := d.X.j d.h y * tau m d.t' with hz
  have hzv : gv d.v z = 1 := by
    rw [hz, map_mul, hτv, mul_one, hj]
    show GeneralLinearGroup.map (pv d.v) (up d.h y) = 1
    rw [((hM (Ad k) n).map _ (pv d.v)).2.1 m d.h]
    show up d.h (gv d.v y) = 1
    rw [hy, map_one]
  have harg : d.X.j d.h (y * finitePlaceEmbedding d.v x) * tau m d.t' = z * finitePlaceEmbedding d.v (up d.h x) := by
    rw [map_mul, mul_assoc, hτ, ← mul_assoc, hz, hj (finitePlaceEmbedding d.v x), up_jFin hC hM]
  have hrow : pinf ∘ lastRow₄ (y * finitePlaceEmbedding d.v x) = pinf ∘ lastRow₄ y := by
    rw [← RankinSelbergWhittakerCutoff.lastRow_infiniteComponent (hM _ _), ← RankinSelbergWhittakerCutoff.lastRow_infiniteComponent (hM _ _), map_mul, ((hC k m).jF d.v x).1, mul_one]
  have hP : c.P (lastRow₄ (y * finitePlaceEmbedding d.v x)) ↔ c.P (lastRow₄ y) ∧ d.LastRowCongruence₂ x := by
    rcases hcc.cs with ⟨hmn, _, hP, _⟩ | ⟨hmn, _, hP⟩
    · rw [hP, cutoff_mul_local_iff hC hM hd hcc y x hy]
      exact and_congr_right fun _ => ⟨fun h _ => h, fun h => h hmn⟩
    · rw [hP]; exact ⟨fun _ => ⟨trivial, fun h => absurd h (by omega)⟩, fun _ => trivial⟩
  have key : ∀ w ∈ d.V, (if d.LastRowCongruence₂ x then co d.X.c 0 (c.T w) (z * finitePlaceEmbedding d.v (up d.h x)) * b (y * finitePlaceEmbedding d.v x) else 0) =
      C₀ x * (co d.X.c 0 (c.T w) z * b y) := by
    intro w hw
    have h1 : ∀ j, (if d.LastRowCongruence₂ x then co d.X.c 0 w (z * yy j * finitePlaceEmbedding d.v (up d.h x)) * b (y * finitePlaceEmbedding d.v x) else 0) =
        C₀ x * (co d.X.c 0 w (z * yy j) * b y) := fun j => by
      rw [hd.c1]; exact hF w hw (z * yy j) y x (by rw [map_mul, hzv, hyv, mul_one]) hy
    rw [coT, coT]
    by_cases hp : d.LastRowCongruence₂ x
    · rw [if_pos hp, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := h1 j
      rw [if_pos hp] at this
      rw [mul_assoc z, comm_v hC d.v _ _ (hyv j), ← mul_assoc z, mul_assoc (a j), this]; ring
    · rw [if_neg hp, Finset.sum_mul, Finset.mul_sum]
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      have := h1 j
      rw [if_neg hp] at this
      rw [mul_assoc (a j), mul_left_comm, ← this, mul_zero]
  show cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 (y * finitePlaceEmbedding d.v x) * _ = C₀ x * (cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 y * _)
  unfold cutoffFirstFactor
  rw [hrow, harg]
  have hk := key _ (hcc.ki.mem (pinf ∘ lastRow₄ y)).1
  by_cases hp : c.P (lastRow₄ y)
  · rw [if_pos hp]
    by_cases hv : d.LastRowCongruence₂ x
    · rw [if_pos (hP.2 ⟨hp, hv⟩)]; rw [if_pos hv] at hk; exact hk
    · rw [if_neg (fun h => hv (hP.1 h).2), zero_mul]; rw [if_neg hv] at hk; exact hk
  · rw [if_neg hp, if_neg (fun h => hp (hP.1 h).1)]; simp

end GeneralLinearForms.Proofs₂.GlobalIntegralFactorization
