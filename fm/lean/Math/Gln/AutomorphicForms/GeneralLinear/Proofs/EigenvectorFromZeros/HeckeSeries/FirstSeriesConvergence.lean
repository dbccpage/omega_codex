import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.Decomposition
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.LocalCommutation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FirstHeckeSeriesConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.SecondHeckeSeriesConvergence (logDet_mul_eq_add logDet_finiteEmbedding)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed)

theorem partialUnipotent_emb {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) {n l : ℕ} {w : GL (Fin n) A} (h : IsUnipotentTrivialColumns₂ l w) : IsUnipotentTrivialColumns₂ l (emb ι w : GL (Fin n) B) := by
  have e : ∀ a b, (emb ι w : GL (Fin n) B).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (w.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := fun _ _ => rfl
  refine ⟨fun a b hab => ?_, fun a b hb hne => ?_⟩
  · rw [e, h.1 a b hab, Matrix.one_apply, Matrix.one_apply, sub_self, map_zero, add_zero]
  · rw [e, h.2 a b hb hne, Matrix.one_apply_ne hne, Matrix.one_apply_ne hne, sub_self, map_zero, add_zero]

theorem conj_blockEmbed_eq_column_mul_blockEmbed (hm : St_mat) {K : Type} [Field K] {m : ℕ} (x : GL (Fin (m + 1)) K) (hx : HasLastRowZeroOffDiagonal x) (y : GL (Fin m) K) :
    ∃ (b : Fin m → K) (y' : GL (Fin m) K), x * up m.le_succ y * x⁻¹ = col m b * up m.le_succ y' ∧ GeneralLinearGroup.det y' = GeneralLinearGroup.det y := by
  have mat := hm K (m + 1)
  have d0 := IwasawaMirabolicDecomposition.last_ne x hx
  obtain ⟨d, hd⟩ : ∃ d : Kˣ, d = Units.mk0 _ d0 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : GL (Fin (m + 1)) K, p = (blockScalarDiagonal (m + 1) d)⁻¹ * x := ⟨_, rfl⟩
  have qp : IsUnipotentFromRow m p := fun a b ha _ => by
    have ea : a = Fin.last m := Fin.ext (by have := a.isLt; simp; omega)
    subst ea
    rw [hp, Units.val_mul, UnitEntryDecomposition.scalar_inv_val, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hb : Fin.last m = b
    · rw [if_pos hb, ← hb, hd]; exact inv_mul_cancel₀ d0
    · rw [if_neg hb, hx b (lt_of_le_of_ne (Nat.lt_succ_iff.1 b.isLt) fun e => hb (Fin.ext e.symm)), mul_zero]
  have ex : x = blockScalarDiagonal (m + 1) d * p := by rw [hp, mul_inv_cancel_left]
  have e1 : x * up m.le_succ y * x⁻¹ = p * up m.le_succ y * p⁻¹ := by
    have e0 : blockScalarDiagonal (m + 1) d * p * up m.le_succ y * (blockScalarDiagonal (m + 1) d * p)⁻¹ = blockScalarDiagonal (m + 1) d * (p * up m.le_succ y * p⁻¹) * (blockScalarDiagonal (m + 1) d)⁻¹ := by group
    rw [ex, e0, UnitEntryDecomposition.scalarMatrix_succ_mul_comm, mul_inv_cancel_right]
  have qy : IsUnipotentFromRow m (up m.le_succ y : GL (Fin (m + 1)) K) := ((mat.up m m.le_succ y).2.1 m le_rfl).2 fun a _ ha => absurd a.isLt (by omega)
  have qt := (mat.qs m).2.1 _ _ ((mat.qs m).2.1 _ _ qp qy) ((mat.qs m).2.2 _ qp)
  obtain ⟨z, a, hz, e2⟩ := (mat.qz m m.le_succ _).1 qt
  obtain ⟨b, z', hz', e3⟩ := mat.zc m z hz
  have z1 : z' = 1 := ((mat.z0 z').2.2.2.1).1 hz'
  refine ⟨b, a, by rw [e1, e2, e3, z1, one_mul], ?_⟩
  have h1 := congrArg GeneralLinearGroup.det e2
  rw [map_mul, map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det p), mul_assoc, mul_inv_cancel, mul_one, (mat.up m m.le_succ y).1,
    (mat.up m m.le_succ a).1, (mat.z0 z).2.2.2.2.2.2 hz.1, one_mul] at h1
  exact h1.symm

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → St_hpR → St_Acv := by
  intro kit cmp hR k _ _ m X hB hV g hg a
  have C := cmp k (m + 1)
  have mat := kit.mat (Ad k) (m + 1)
  obtain ⟨b₀, hb₀⟩ := hV g hg
  obtain ⟨C₀, hμ⟩ := hR k m X.v X.ϖ hB.unif
  have q1 : 1 < q X.v := lt_of_lt_of_le one_lt_two ((kit.q1 k).1 X.v)
  have lq : 0 < Real.log (q X.v) := Real.log_pos q1
  obtain ⟨J, hJ⟩ := exists_nat_gt ((b₀ - a) / Real.log (q X.v))
  refine ⟨J, fun j hj h x hh => ?_⟩
  obtain ⟨μ, μ', h1, _, _, _, h5⟩ := hμ j
  rw [((h5 X.Φ hB.kH).2.2 _).1]
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨b, y', e, hdet⟩ := conj_blockEmbed_eq_column_mul_blockEmbed kit.mat (gv X.v g) (hg.2 _ hB.mem) y
  have et : g * uh (finitePlaceEmbedding X.v y) = finitePlaceEmbedding X.v (col m b) * uh (finitePlaceEmbedding X.v y') * g := by
    rw [adelicBlockEmbed_localEmbed cmp, adelicBlockEmbed_localEmbed cmp, ← map_mul, ← e]
    refine C.ext _ _ ?_ fun w => ?_
    · rw [map_mul, map_mul, (C.jF _ _).1, (C.jF _ _).1, mul_one, one_mul]
    · by_cases hw : w = X.v
      · subst hw; rw [map_mul, map_mul, (C.jF _ _).2.1, (C.jF _ _).2.1, inv_mul_cancel_right]
      · rw [map_mul, map_mul, (C.jF _ _).2.2 w hw, (C.jF _ _).2.2 w hw, mul_one, one_mul]
  obtain ⟨x₁, z', hz', e3⟩ := mat.zc m _ (partialUnipotent_emb _ ((kit.mat _ (m + 1)).col m b b).1 : IsUnipotentTrivialColumns₂ m (finitePlaceEmbedding X.v (col m b) : G k (m + 1)))
  have z1 : z' = 1 := ((mat.z0 z').2.2.2.1).1 hz'
  rw [z1, one_mul] at e3
  have e3 : (finitePlaceEmbedding X.v (col m b) : G k (m + 1)) = col m x₁ := e3
  have key : uh h * (col m x * g) * uh (finitePlaceEmbedding X.v y) =
      uh (h * finitePlaceEmbedding X.v y') * (col m ((finitePlaceEmbedding X.v y' : G k m)⁻¹.val *ᵥ (x + x₁)) * g) := by
    have c1 := (mat.cj m m.le_succ (finitePlaceEmbedding X.v y' : G k m) ((finitePlaceEmbedding X.v y' : G k m)⁻¹.val *ᵥ (x + x₁))).1
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at c1
    rw [mul_assoc, mul_assoc, et, e3, map_mul, mul_assoc (uh h), ← mul_assoc (uh (finitePlaceEmbedding X.v y')), c1, (mat.col m x x₁).2.1]
    simp only [mul_assoc]
  show μ y * X.Φ (uh h * (col m x * g) * uh (finitePlaceEmbedding X.v y)) = 0
  rw [key, hb₀ _ _ ?_, mul_zero]
  rw [logDet_mul_eq_add kit.ln, logDet_finiteEmbedding cmp kit.ln]
  have hd : ‖y'.val.det‖ = q X.v ^ j := by
    have := congrArg Units.val hdet
    rw [show (GeneralLinearGroup.det y').val = y'.val.det from rfl, show (GeneralLinearGroup.det y).val = y.val.det from rfl] at this
    rw [this]; exact (h1 y hy).2
  rw [hd, Real.log_pow]
  have h2 : (J : ℝ) ≤ j := by exact_mod_cast hj
  have h3 : b₀ - a < j * Real.log (q X.v) := by
    rw [div_lt_iff₀ lq] at hJ
    nlinarith
  linarith

end GeneralLinearForms.Proofs₂.FirstHeckeSeriesConvergence
