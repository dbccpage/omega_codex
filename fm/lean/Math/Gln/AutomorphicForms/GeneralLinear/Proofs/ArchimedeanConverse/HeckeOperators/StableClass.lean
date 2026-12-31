import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.Adjoint
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.ClosureUnderTranslates

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.SymmetricHeckeAdjoint GeneralLinearForms.Proofs₂.LocalIwasawaDecomposition
open GeneralLinearForms.Proofs₂.PairingElementarySymmetricAdjoint (logDet_map_mul logDet_inv₂ logDet_rational_eq_zero continuous_logDet_of_ideleLogNorm meas_B tr rationalInvariant_mul_right BandPairingIntegral Ib_eq_Ib_swap_inv Ib_mul_left_of_invariant orb_fin bd_c)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem pairing_band_hecke_eq_esymm_mul (kit : St_base) (hcos : SymmetricFunctions.St_cos) (hR : St_right) (hT : St_trans) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ)
    (F φ : G k m → ℂ) (β : Multiset ℂ) (hϖ : Unif v ϖ) (hi : i ≤ m) (gF : Gd v F) (lF : IntegrableOnDetBands F) (cφ : Continuous φ) (qφ : IsInvariantRationalUnipotentFromRow m φ)
    (bφ : ∃ C, ∀ h, ‖φ h‖ ≤ C) (hS : Sat v φ β) :
    (MulAction.orbit (KO v m) (((blockScalarDiagonal i ϖ)⁻¹ : GL (Fin m) (v.adicCompletion k)) : _ ⧸ KO v m)).Finite ∧ ∀ a b : ℝ,
    bd (fun h => hecke v (blockScalarDiagonal i ϖ)⁻¹ F h * φ h) a b =
      √(q v) ^ (i * (m - i)) * β.esymm i * bd (fun h => F h * φ h) (a + i * Real.log (q v)) (b + i * Real.log (q v)) := by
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
  have gφ : Gd v φ := ⟨cφ, qφ, hS.2.1⟩
  refine ⟨fi, fun a b => ?_⟩
  have := pairing_band_hecke_adjoint hR hT hl a b v F φ gF gφ (pi1 hR hT hl gF.c gF.q lF cφ bφ) (pi2 lF cφ bφ) hK0 (blockScalarDiagonal i ϖ)⁻¹ fi
    (by rw [inv_inv]; exact f1) (by rw [inv_inv, ni, nn])
  rw [this, inv_inv, map_inv, logDet_inv₂ hl, hly, neg_neg]
  simp only [hS.2.2 ϖ hϖ i hi]
  exact bd_c _ _ _ _ _

theorem orb_K {H : Type} [Group H] (K : Subgroup H) (t x : H) (hx : x ∈ K) (f : H → ℂ) (hf : ∀ g, ∀ κ ∈ K, f (g * κ) = f g) :
    ∑ᶠ y ∈ MulAction.orbit K (t : H ⧸ K), f (x * y.out) = ∑ᶠ y ∈ MulAction.orbit K (t : H ⧸ K), f y.out := by
  have img : (fun y : H ⧸ K => x • y) '' MulAction.orbit K (t : H ⧸ K) = MulAction.orbit K (t : H ⧸ K) :=
    MulAction.smul_orbit (⟨x, hx⟩ : K) (t : H ⧸ K)
  conv_rhs => rw [← img, finsum_mem_image ((MulAction.injective x).injOn)]
  refine finsum_mem_congr rfl fun y _ => ?_
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul K (x * y.out)
  have : x • y = ((x * y.out : H) : H ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' y]
    rfl
  rw [this, hκ, hf _ _ κ.2]

structure HeckeStableClass (U : Set (Pl k)) (F : G k m → ℂ) : Prop where
  c : Continuous F
  q : IsInvariantRationalUnipotentFromRow m F
  l : IntegrableOnDetBands F
  K : ∀ w ∈ U, ∀ x ∈ KO w m, ∀ g, F (g * finitePlaceEmbedding w x) = F g

theorem cl_smul {U : Set (Pl k)} {F : G k m → ℂ} (h : HeckeStableClass U F) (c : ℂ) : HeckeStableClass U fun g => c * F g :=
  ⟨continuous_const.mul h.c, fun γ g hγ => by simp only [h.q γ g hγ], fun a b => (h.l a b).const_mul c,
    fun w hw x hx g => by simp only [h.K w hw x hx g]⟩

theorem cl_sum {U : Set (Pl k)} {σ : Type} (s : Finset σ) (Gs : σ → G k m → ℂ) (h : ∀ n ∈ s, HeckeStableClass U (Gs n)) : HeckeStableClass U fun g => ∑ n ∈ s, Gs n g :=
  ⟨continuous_finsetSum _ fun n hn => (h n hn).c, fun γ g hγ => Finset.sum_congr rfl fun n hn => (h n hn).q γ g hγ,
    fun a b => integrable_finsetSum _ fun n hn => (h n hn).l a b,
    fun w hw x hx g => Finset.sum_congr rfl fun n hn => (h n hn).K w hw x hx g⟩

theorem cl_tr (kit : St_base) (hR : St_right) (hT : St_trans) {U : Set (Pl k)} {F : G k m → ℂ} (h : HeckeStableClass U F) {v : Pl k}
    (y : GL (Fin m) (v.adicCompletion k)) : HeckeStableClass (U \ {v}) fun g => F (g * finitePlaceEmbedding v y) :=
  ⟨h.c.comp (continuous_mul_const _), rationalInvariant_mul_right h.q _, locallyIntegrable_rightTranslate hR hT (kit.ln k) h.c h.q h.l _, fun w hw x hx g => by
    have C := kit.cmp k m
    show F (g * finitePlaceEmbedding w x * finitePlaceEmbedding v y) = _
    rw [mul_assoc, GeneralLinearForms.Proofs₂.ClosurePreservation.comm kit.cmp (Or.inl (C.jF w x).1) (fun z => by
      by_cases hz : z = w
      · exact Or.inr ((C.jF v y).2.2 z (by rw [hz]; exact hw.2))
      · exact Or.inl ((C.jF w x).2.2 z hz)), ← mul_assoc, h.K w hw.1 x hx]⟩

theorem heckeStableClass_hecke (kit : St_base) (hR : St_right) (hT : St_trans) {U : Set (Pl k)} {F : G k m → ℂ} (h : HeckeStableClass U F) {v : Pl k} (hv : v ∈ U)
    (s : GL (Fin m) (v.adicCompletion k)) (f : (MulAction.orbit (KO v m) (s : _ ⧸ KO v m)).Finite) : HeckeStableClass U (hecke v s F) := by
  have e : hecke v s F = fun g => ∑ y ∈ f.toFinset, F (g * finitePlaceEmbedding v y.out) := funext fun g => by
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ f]
  have := cl_sum f.toFinset (fun y g => F (g * finitePlaceEmbedding v y.out)) fun y _ => cl_tr kit hR hT h y.out
  rw [← e] at this
  refine ⟨this.c, this.q, this.l, fun w hw x hx g => ?_⟩
  by_cases hwv : w = v
  · subst hwv
    unfold hecke
    simp only [mul_assoc, ← (finitePlaceEmbedding w).map_mul]
    exact orb_K (KO w m) s x hx (fun y => F (g * finitePlaceEmbedding w y)) fun y κ hκ => by
      rw [(finitePlaceEmbedding w).map_mul, ← mul_assoc, h.K w hw κ hκ]
  · exact this.K w ⟨hw, hwv⟩ x hx g

end GeneralLinearForms.Proofs₂.HeckeOperatorAnnihilation
