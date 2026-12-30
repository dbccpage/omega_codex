import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandPairing.HeckeAdjoint
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Periods.LocalDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition

theorem esymm_card_eq_prod₄ (β : Multiset ℂ) (hp : β.prod ≠ 0) : β.esymm β.card = β.prod := by
  simp [Multiset.esymm]

theorem esymm_map_inv_eq_esymm_div_prod (β : Multiset ℂ) (hp : β.prod ≠ 0) (i : ℕ) (hi : i ≤ β.card) :
    (β.map (·⁻¹)).esymm i = β.esymm (β.card - i) / β.prod := by
  have := prod_mul_esymm_map_div β 1 hp i hi
  simp only [one_div, one_pow, one_mul] at this
  rw [← this]; field_simp

theorem bd_c {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} (A B : G k m → ℂ) (c : ℂ) (a b : ℝ) :
    bd (fun h => A h * (c * B h)) a b = c * bd (fun h => A h * B h) a b := by
  unfold bd
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun g => by show _ * (_ * _) = _ * (_ * _); ring)

theorem main : AdelicBasicFactsHold → SymmetricFunctions.St_cos → ReductionTheory.St_right → ReductionTheory.St_trans → GodementJacquet.BandVolumeFinite → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → HeckeSumPairingEigenvalue := by
  intro kit hcos hR hT hb _ k _ _ _ m v ϖ i F φ β hm hϖ hi cF cφ qF qφ bF bφ KF hS h0 a b
  have hl := kit.ln k
  obtain ⟨U, hU1, hU2⟩ := hcos k v m i ϖ hϖ hi
  obtain ⟨U', hU1', hU2'⟩ := hcos k v m (m - i) ϖ hϖ (Nat.sub_le _ _)
  obtain ⟨f1, n1⟩ := count (q v) i U _ _ (fun I => (hU1 I).1) hU2
  obtain ⟨f2, n2⟩ := count (q v) (m - i) U' _ _ (fun I => (hU1' I).1) hU2'
  have nn : (MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard =
      (MulAction.orbit (KO v m) ((blockScalarDiagonal (m - i) ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard := by
    have : ((MulAction.orbit (KO v m) ((blockScalarDiagonal i ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard : ℝ) =
      (MulAction.orbit (KO v m) ((blockScalarDiagonal (m - i) ϖ : GL (Fin m) _) : _ ⧸ KO v m)).ncard := by rw [n1, n2, cnt_symm _ i hi]
    exact_mod_cast this
  let w : GL (Fin m) (v.adicCompletion k) := ⟨submatrix 1 Fin.revPerm id, submatrix 1 id Fin.revPerm, by
    simpa using submatrix_mul_equiv (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) (1 : Matrix (Fin m) (Fin m) (v.adicCompletion k)) Fin.revPerm (.refl _) Fin.revPerm, by simp⟩
  have w1 : w ∈ KO v m := mem_integralGL_iff₅.2 fun a b => by simp only [w, submatrix_apply, Matrix.one_apply]; split_ifs <;> simp
  have w2 : ∀ i ≤ m, (blockScalarDiagonal i ϖ)⁻¹ * blockScalarDiagonal m ϖ * w = w * blockScalarDiagonal (m - i) ϖ := fun i hi => Units.ext (Matrix.ext fun a b => by
    show (diagonal _ * diagonal _ * _ : Matrix _ _ _) a b = (_ * diagonal _ : Matrix _ _ _) a b
    simp only [diagonal_mul_diagonal, diagonal_mul, mul_diagonal, w, submatrix_apply, Matrix.one_apply, Fin.ext_iff, Fin.revPerm_apply,
      Fin.val_rev, id, a.2, if_true]
    split_ifs <;> first | omega | simp)
  have z1 : (blockScalarDiagonal m ϖ⁻¹ : GL (Fin m) (v.adicCompletion k))⁻¹ = blockScalarDiagonal m ϖ := Units.ext (by
    show diagonal _ = diagonal _
    simp)
  have ce : ∀ g : GL (Fin m) _, blockScalarDiagonal m ϖ⁻¹ * g = g * blockScalarDiagonal m ϖ⁻¹ := fun g => Units.ext (by simp [blockScalarDiagonal, ← smul_one_eq_diagonal])
  have ce' : ∀ g : GL (Fin m) _, blockScalarDiagonal m ϖ * g = g * blockScalarDiagonal m ϖ := fun g => Units.ext (by simp [blockScalarDiagonal, ← smul_one_eq_diagonal])
  have e : (blockScalarDiagonal m ϖ⁻¹ * blockScalarDiagonal (m - i) ϖ)⁻¹ * w = w * blockScalarDiagonal i ϖ := by
    rw [_root_.mul_inv_rev, z1, w2 _ (Nat.sub_le _ _), Nat.sub_sub_self hi]
  obtain ⟨fi, ni⟩ := orb_fin (KO v m) (blockScalarDiagonal i ϖ) (blockScalarDiagonal (m - i) ϖ) (blockScalarDiagonal m ϖ⁻¹) w ce w1 e f2
  have hK0 : ∀ x ∈ KO v m, lnd (finitePlaceEmbedding v x : G k m) = 0 := fun x hx => by
    have h0 : Valued.v (GeneralLinearGroup.det x).val = WithZero.exp (-(0 : ℤ)) := by
      rw [GeneralLinearForms.Proofs₂.PairingPeriod.valued_det_eq_one_of_integral v hx, neg_zero, WithZero.exp_zero]
    rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed (kit.cmp k m) hl, (((kit.bas k).nrm v _).2.1 0).1 h0]; simp
  have hly : lnd (finitePlaceEmbedding v (blockScalarDiagonal i ϖ) : G k m) = -(i * Real.log (q v)) := by
    have hval : Valued.v (GeneralLinearGroup.det (blockScalarDiagonal i ϖ : GL (Fin m) _)).val = WithZero.exp (-(i : ℤ)) := by
      rw [GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ hi ϖ, Units.val_pow_eq_pow_val, map_pow, hϖ, ← WithZero.exp_nsmul]
      congr 1; simp
    rw [GeneralLinearForms.Proofs₂.VanishingFromTranslateRelation.logNormDet_finEmbed (kit.cmp k m) hl, (((kit.bas k).nrm v _).2.1 i).1 hval, Real.log_zpow]; push_cast; ring
  have gF : Gd v F := ⟨cF, qF, bF, KF⟩
  have gφ : Gd v φ := ⟨cφ, qφ, fun _ _ => bφ.imp fun C hC h _ => hC h, hS.2.1⟩
  have hp : β.prod ≠ 0 := fun h => h0 (Multiset.prod_eq_zero_iff.1 h)
  constructor
  · have := band_pairing_hecke_adjoint hb hR hT hl hm a b v F φ gF gφ hK0 (blockScalarDiagonal i ϖ)⁻¹ fi (by rw [inv_inv]; exact f1) (by rw [inv_inv, ni, nn])
    rw [this, inv_inv, map_inv, logDet_inv₂ hl, hly, neg_neg]
    simp only [hS.2.2 ϖ hϖ i hi]
    exact bd_c _ _ _ _ _
  · have := band_pairing_hecke_adjoint hb hR hT hl hm a b v F φ gF gφ hK0 (blockScalarDiagonal i ϖ) f1 fi (by rw [ni, nn])
    rw [this, hly, ← sub_eq_add_neg, ← sub_eq_add_neg]
    have hz : ∀ h, β.prod * φ (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹)) = φ h := fun h => by
      have h1 := hS.2.2 ϖ hϖ m le_rfl (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹))
      rw [hecke, orbit_one (KO v m) (blockScalarDiagonal m ϖ) (fun y => φ (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹) * finitePlaceEmbedding v y)) ce'
        (fun g x hx => by rw [(finitePlaceEmbedding v).map_mul, ← mul_assoc, hS.2.1 x hx]), Nat.sub_self, mul_zero, pow_zero, one_mul, mul_assoc,
        ← (finitePlaceEmbedding v).map_mul, ← z1, mul_inv_cancel, map_one, mul_one] at h1
      have e3 : β.esymm m = β.prod := by have := esymm_card_eq_prod₄ β hp; rwa [hS.1] at this
      rw [h1, e3]
    have hh : ∀ h, hecke v (blockScalarDiagonal i ϖ)⁻¹ φ h = √(q v) ^ (i * (m - i)) * (β.map (·⁻¹)).esymm i * φ h := fun h => by
      rw [hecke, orb_sum (KO v m) (blockScalarDiagonal i ϖ) (blockScalarDiagonal (m - i) ϖ) (blockScalarDiagonal m ϖ⁻¹) w ce w1 e (fun y => φ (h * finitePlaceEmbedding v y))
        (fun g x hx => by rw [(finitePlaceEmbedding v).map_mul, ← mul_assoc, hS.2.1 x hx])]
      have h2 := hS.2.2 ϖ hϖ (m - i) (Nat.sub_le _ _) (h * finitePlaceEmbedding v (blockScalarDiagonal m ϖ⁻¹))
      rw [hecke] at h2
      simp only [(finitePlaceEmbedding v).map_mul, ← mul_assoc]
      rw [h2, esymm_map_inv_eq_esymm_div_prod β hp i (hS.1 ▸ hi), hS.1, Nat.sub_sub_self hi, mul_comm (m - i) i, ← hz h]
      field_simp
    simp only [hh]
    exact bd_c _ _ _ _ _

end GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint
