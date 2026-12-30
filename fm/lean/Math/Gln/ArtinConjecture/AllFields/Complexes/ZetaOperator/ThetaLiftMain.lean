import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.LeviConstants
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceNullHomotopy
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernelTrace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Levi
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTopClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.GroupRingBaseChange
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChangeOfRings
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaMap
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

set_option maxHeartbeats 600000

namespace ZetaThetaLift

theorem main (κ : X.KroneckerData R) {H : Hyp n R X S} {χ O U F₁} (h : H.Ok χ) (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) (b : Bool) (le : (big n X S O).V ≤ U)
    (t : Kron.IsTest .univ (U : Set (GA K (n + 1)))) (gd : ∀ a : GA K (n + 1), a • (U : Set (GA K (n + 1))) ∈ X.good)
    (l : (one X S O).IsLift (R := R) (· * ·) (deg K - 1) F₁) : ∃ e : H.low.Ch ⊗[R] (line X S χ).Ch →ₗ[R] (H.edge χ b).Ch,
    IsHom (deg K * n + (deg K - 1)) e ∧ Htpy R (deg K * n + (deg K - 1)) (inc _ (H.high χ {b}) ∘ₗ e) 0 ∧
      Htpy R (deg K - 1) (H.endMap χ b ∘ₗ e) (TensorProduct.map (X.zeta S (kernel κ n n) 1 H.low) (push₁ X S χ O ∘ₗ (one X S O).real _ F₁)) := by
  obtain ⟨tr, T, k₁⟩ := exists_radTr κ h ch sm b
  obtain ⟨F, E, l, hE, k₃⟩ := exists_levi h ch sm (isKernel κ n n) l
  have w : (base χ H).Valid := valid_base
  obtain ⟨Q, hQ, k₂⟩ := exists_theta T h.pos h.nil gd le t w (fun _ => rfl) (default, 1) l
  have fa := face_faceFib (X := X) (S := S) (O := O) h.pos b
  have A := ((valid_big.isHom_toFace fa w fun _ => rfl).comp hQ).comp hE
  obtain ⟨v, m, -⟩ := h.shapiro b
  obtain ⟨v', -, aw⟩ := h.kunneth
  refine ⟨inc _ _ ∘ₗ facePushforward χ O b H (kernel κ _ _) ∘ₗ ((big n X S O).toFace _ _ ∘ₗ Q) ∘ₗ E, ?_, ?_, ?_⟩
  · simp only [LinearMap.coe_comp]
    exact ((m.isHom v X.valid_rel).comp (((isCocycle_faceCap h ch sm b (isKernel κ _ _)).isHom ((valid_big.piece fa).tot w) v).comp A)).cast
      (by simp only [dimX, deg]; push_cast; ring)
  · exact (((htpy_face h ch sm b (isKernel κ _ _)).right hQ).right hE).cast (by simp only [dimX, deg]; push_cast; ring)
  simp only [← LinearMap.coe_comp] at A
  have a := ((k₁.right A).left aw.toIsHom).cast (e' := deg K - 1) (by simp only [dimX, deg]; push_cast; ring)
  have c := (((k₂.right hE).left ((isCocycle_capL h ch sm (isKernel κ n n)).isHom (valid_lev.tot w) v')).left aw.toIsHom).cast (e' := deg K - 1) (by ring)
  simp only [← h.toLevi_comp, Side.endMap, LinearMap.coe_comp, Function.comp_assoc] at a c ⊢
  exact (a.trans c).trans k₃

open RankOneChains in
theorem exists_times (H : Hyp n R X S) {M : Type} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc R q) M] (hM : IsDifferentialGraded (Cyc R q) M) {β : Fix R q M} {e : ℤ} (m : β ∈ DifferentialGrading.X e)
    (c : d β = 0) : ∃ σ : H.low.Ch →ₗ[R] Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] M), IsHom e σ ∧
      ∀ {i : ℤ} {x}, x ∈ DifferentialGrading.X i → ∀ k, σ x k = (i.negOnePow : ℤ) ^ k • (RankOneChains.up q H x ⊗ₜ[Cyc R q] β k) := by
  obtain ⟨σ, ap⟩ : ∃ σ : H.low.Ch →ₗ[R] Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] M),
      ∀ {i : ℤ} {x}, x ∈ DifferentialGrading.X i → ∀ k, σ x k = (i.negOnePow : ℤ) ^ k • (RankOneChains.up q H x ⊗ₜ[Cyc R q] β k) :=
    let f (i : ℤ) (k : ℕ) := (i.negOnePow : ℤ) ^ k • ((TensorProduct.mk (Cyc R q) (H.ext q).low.Ch M).flip (β k)).comp (RankOneChains.up q H)
    (KunnethModels.exists_map (P := Fix R q ((H.ext q).low.Ch ⊗[Cyc R q] M)) (isDifferentialGraded_low_chains H) fun i =>
      ⟨⟨fun x k => f i k x, fun x y => funext fun k => (f i k).map_add x y⟩, fun r x => funext fun k => (f i k).map_smulₛₗ r x⟩).imp fun _ e _ _ m => congrFun (e m)
  refine ⟨σ, ⟨fun i x h => Fix.mem_iff.2 fun k => ?_, KunnethModels.ind (isDifferentialGraded_low_chains H) (fun i x h => funext fun k => ?_) (by simp +contextual)⟩, ap⟩
  · rw [ap h]; exact zsmul_mem (KunnethModels.tmul_mem (RankOneChains.up_mem H h) (Fix.mem_iff.1 m k) (add_assoc ..).symm) _
  have dt := d_tmul (isDifferentialGraded_low_chains (H.ext q)) hM (RankOneChains.up_mem H h)
  have z : TensorProduct.mk (Cyc R q) _ _ (RankOneChains.up q H x) (d β k) = 0 := by rw [c]; exact map_zero _
  rw [ap ((isDifferentialGraded_low_chains H).d_mem h), Int.negOnePow_sub]
  cases k <;> simp only [Fix.d_zero, Fix.d_succ, ap h, map_zsmul, map_add, dt, (isHom_up H).comm, Units.val_mul, Int.coe_negOnePow_natCast,
    Int.negOnePow_one, Units.val_neg, Units.val_one, mul_pow] at z ⊢ <;> simp only [TensorProduct.mk_apply] at z
  · simp [z]
  rw [smul_comm (per R q _), ← TensorProduct.tmul_smul (per R q _), eq_neg_of_add_eq_zero_right z]
  rcases neg_one_pow_eq_or ℤ i with e | e <;> rw [e] <;> module

theorem exists_zeta (κ : X.KroneckerData R) {H : Hyp n R X S} (h : H.Ok 1) (q : ℕ) : IsHom 0 (X.zeta S (kernel κ n n) 1 H.low) ∧
    ∃ κ' : X.KroneckerData (Cyc R q), ∀ x, X.zeta S (kernel κ' n n) 1 _ (RankOneChains.up q H x) = RankOneChains.up q H (X.zeta S (kernel κ n n) 1 _ x) := by
  obtain ⟨κ', e⟩ := exists_kernel_eq_map κ (IsScalarTower.toAlgHom ℤ_[p] R (Cyc R q))
  have : NeZero n := ⟨h.pos⟩
  have z : X.IsStdZ S (kernel κ n n) 1 := Side.isStdZ h.lev h.nil (isKernel κ n n) ⟨.const _, by simp, by simp⟩
  have k : X.IsOrd S H.low := .sys _ _ (X.isSupp_allow h.lev)
  refine ⟨z.isHom k, κ', fun x => .trans ?_ (z.change k (.sys _ _ (X.isSupp_allow h.lev)) (RankOneChains.isChange_up H) (RankOneChains.isChange_up H) x)⟩
  rw [show kernel κ' n n = (algebraMap R _ ∘ kernel κ n n ·) from funext₂ (e n n), Pi.comp_one, map_one,
    show algebraMap R (Cyc R q) ∘ (stdTest : Mat K n n → R) = stdTest from funext fun _ => by simp only [Function.comp, stdTest, apply_ite (algebraMap R (Cyc R q)), map_one, map_zero]]
  rfl

end ZetaThetaLift

theorem down (κ : X.KroneckerData R) {H : Hyp n R X S} (h : H.Ok 1) (ch : (p : R) = 0) {τ : Chr q K} (hτ : IsRetr p S τ) (b : Bool) :
    ∃ ω, IsTop X S τ ω ∧ H.FromEnd τ b ω (X.zeta S (kernel κ n n) 1 H.low) 0 := by
  have : NeZero q := by obtain ⟨e, rfl⟩ := hτ.pow; infer_instance
  obtain ⟨O, sm, ⟨U, le, t, gd⟩, F₁, β, l, m, c, top⟩ := ZetaThetaLift.exists_one X n h.lev ch hτ
  obtain ⟨hz, κ', ez⟩ := ZetaThetaLift.exists_zeta κ h q
  obtain ⟨e, he, k₁, k₂⟩ := ZetaThetaLift.main κ' (BocksteinCap.admissible_ext_univ h hτ.smooth) (by rw [← map_natCast (algebraMap R _), ch, map_zero]) sm b le t gd l
  obtain ⟨σ, hσ, ap⟩ := ZetaThetaLift.exists_times H ZetaThetaLift.valid_line.isDifferentialGraded₂ m c
  have r : (rk S : ℤ) = S.ncard + (deg K - 1) := by have : deg K ≠ 0 := Fintype.card_ne_zero; rw [rk]; omega
  generalize ZetaThetaLift.push₁ X S _ O ∘ₗ (ZetaThetaLift.one X S O).real _ F₁ = g at top k₂
  refine ⟨_, top, Fix.map e ∘ₗ σ, ((Fix.isHom_map he).comp hσ).cast (by push_cast; omega),
    ((Fix.htpy_map (F' := 0) k₁).right hσ).symm.cast (by push_cast; omega), (((Fix.htpy_map k₂).right hσ).cast r.symm).trans (.of_eq ?_)⟩
  refine (RankOneChains.isDifferentialGraded_low_chains H).induct (fun i x m => funext fun k => ?_) (by simp +contextual only [Function.comp, map_add, (RankOneChains.linear_times H _).1, implies_true])
  refine (congrArg (TensorProduct.map _ g) (ap m k)).trans (.trans ?_ (RankOneChains.times_apply H (hz.deg m) k).symm)
  rw [map_zsmul, TensorProduct.map_tmul, ez, add_zero]; rfl

end ArtinAllFields.Zeta
