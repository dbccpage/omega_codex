import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.CharacterTwist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.WeilDeligneBasics
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilGroupInclusion
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertiaInvariantVector
open LocalCorrespondence (WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.e_r1 (tw1)
open ArtinGaloisProofs.e_comp (iso_symm iso_trans)
variable {x : LocalCorrespondence.LF} {n m l k : ℕ}

def InertiaEmbeds (V : WD x n) (U : WD x m) : Prop := ∃ M : Matrix (Fin m) (Fin n) ℂ,
  (∀ z, M *ᵥ z = 0 → z = 0) ∧ ∀ w, deg w = 0 → U.ρ w * M = M * V.ρ w

theorem emb_trans {V : WD x n} {U : WD x m} {T : WD x l} (h : InertiaEmbeds V U) (h' : InertiaEmbeds U T) : InertiaEmbeds V T := by
  obtain ⟨M, hM, hM'⟩ := h
  obtain ⟨M', hm, hm'⟩ := h'
  refine ⟨M' * M, fun z hz => hM z (hm _ (by rw [Matrix.mulVec_mulVec]; exact hz)), fun w hw => ?_⟩
  rw [← Matrix.mul_assoc, hm' w hw, Matrix.mul_assoc, hM' w hw, Matrix.mul_assoc]

theorem gl_inj (X : GL (Fin n) ℂ) (z : Fin n → ℂ) (h : X.val *ᵥ z = 0) : z = 0 := by
  have := congrArg (fun y => (X⁻¹).val *ᵥ y) h
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this

theorem emb_iso {V : WD x n} {U : WD x m} (e : n = m) (h : (e ▸ V : WD x m).Iso U) : InertiaEmbeds V U ∧ InertiaEmbeds U V := by
  subst e
  obtain ⟨Y, -, hY⟩ := iso_symm h
  obtain ⟨X, -, hX⟩ := h
  exact ⟨⟨X.val, gl_inj X, fun w _ => hX w⟩, ⟨Y.val, gl_inj Y, fun w _ => hY w⟩⟩

theorem tensor_character_iso_twist {V : WD x n} {C : WD x 1} {U : WD x l} (h : V.IsTensorProductWD C U) :
    ∃ e : n = l, (e ▸ tw1 V C : WD x l).Iso U := by
  obtain ⟨hl, t, hs, ht⟩ := h
  have hln : n = l := by rw [hl, mul_one]
  subst hln
  refine ⟨rfl, ?_⟩
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := t.flip fun _ => 1
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hs, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    refine ⟨b 0 • a, ?_⟩
    have hb : b = b 0 • fun _ => (1 : ℂ) := funext fun i => by fin_cases i; simp
    conv_rhs => rw [hb]
    simp [L]
  have hinj : Function.Injective L := LinearMap.injective_iff_surjective.2 hsurj
  have hu : IsUnit (LinearMap.toMatrix' L) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro a b hab
    apply hinj
    simpa using hab
  have hval : ∀ a, LinearMap.toMatrix' L *ᵥ a = t a (fun _ => 1) := fun a => by simp [L]
  refine ⟨hu.unit, ?_, fun w => ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
    simp only [IsUnit.unit_spec, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hval]
    rw [(ht a _).1, ArtinGaloisProofs.e_r1.monodromy_rank_one_eq_zero C, Matrix.zero_mulVec, map_zero, add_zero]
    rfl
  · refine Matrix.toLin'.injective (LinearMap.ext fun a => ?_)
    simp only [IsUnit.unit_spec, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hval]
    rw [((ht a _).2 w)]
    have hC : C.ρ w *ᵥ (fun _ => (1 : ℂ)) = (C.ρ w).det • fun _ => (1 : ℂ) := funext fun i => by
      fin_cases i; simp [Matrix.mulVec, dotProduct, Matrix.det_unique]
    rw [hC, map_smul, ← LinearMap.map_smul₂]
    show t ((C.ρ w).det • (V.ρ w *ᵥ a)) _ = t (((C.ρ w).det • V.ρ w) *ᵥ a) _
    rw [Matrix.smul_mulVec]

theorem cast_det {x : LocalCorrespondence.LF} {a b : ℕ} (e : a = b) (V : WD x a) (w : x.W) :
    ((e ▸ V : WD x b).ρ w).det = (V.ρ w).det := by subst e; rfl

theorem tensor_character_iso_of_iso {c c' : ℕ} {V : WD x n} {V' : WD x m} {C : WD x l} {U : WD x c} {U' : WD x c'} (hl : l = 1)
    (e : n = m) (hi : (e ▸ V : WD x m).Iso V') (h : V.IsTensorProductWD C U) (h' : V'.IsTensorProductWD C U') :
    ∃ e' : c = c', (e' ▸ U : WD x c').Iso U' := by
  subst hl e
  obtain ⟨e1, i1⟩ := tensor_character_iso_twist h
  obtain ⟨e2, i2⟩ := tensor_character_iso_twist h'
  subst e1 e2
  obtain ⟨X, hN, hX⟩ := hi
  refine ⟨rfl, iso_trans (iso_symm i1) (iso_trans ?_ i2)⟩
  refine ⟨X, hN, fun w => ?_⟩
  show ((C.ρ w).det • V'.ρ w) * X.val = X.val * ((C.ρ w).det • V.ρ w)
  rw [Matrix.smul_mul, hX w, Matrix.mul_smul]

theorem emb0_of_unramified_character_twist {V : WD x n} {C : WD x m} {U : WD x l} (hm : m = 1) (hC : C.Unr) (h : V.IsTensorProductWD C U) :
    InertiaEmbeds V U ∧ InertiaEmbeds U V := by
  subst hm
  obtain ⟨e, i⟩ := tensor_character_iso_twist h
  have hd := (ArtinGaloisProofs.e_r1.unramified_rank_one_iff_det C).1 hC
  subst e
  obtain ⟨h1, h2⟩ := emb_iso rfl i
  have a : InertiaEmbeds V (tw1 V C) := ⟨1, fun z hz => by simpa using hz, fun w hw => by
    show ((C.ρ w).det • V.ρ w) * 1 = 1 * V.ρ w
    rw [hd w hw, one_smul, mul_one, one_mul]⟩
  have b : InertiaEmbeds (tw1 V C) V := ⟨1, fun z hz => by simpa using hz, fun w hw => by
    show V.ρ w * 1 = 1 * ((C.ρ w).det • V.ρ w)
    rw [hd w hw, one_smul, mul_one, one_mul]⟩
  exact ⟨emb_trans a h1, emb_trans h2 b⟩

theorem emb_sum {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {U : WD x n}
    (hs : ∀ i, s i = 0) (h : WD.IsSum V s U) (i : ι) : InertiaEmbeds (V i) U := by
  obtain ⟨hd, j, hr, hj⟩ := h
  let L : (∀ i, Fin (d i) → ℂ) →ₗ[ℂ] (Fin n → ℂ) := ∑ i, (j i).mulVecLin.comp (LinearMap.proj i)
  have hL : ∀ i (z : Fin (d i) → ℂ), L (Pi.single i z) = j i *ᵥ z := fun i z => by
    simp only [L, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun hh => (hh (Finset.mem_univ i)).elim)]
    simp
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hr, iSup_le_iff]
    rintro i c ⟨z, rfl⟩
    exact ⟨Pi.single i z, hL i z⟩
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_pi_fintype, hd])).2 hsurj
  refine ⟨j i, fun z hz => ?_, fun w _ => ?_⟩
  · have : Pi.single (M := fun i => Fin (d i) → ℂ) i z = 0 := hinj (by rw [hL, hz, map_zero])
    simpa using congrFun this i
  · rw [((hj i).2 w), hs i]
    simp [LocalCorrespondence.LF.nrm]

theorem inv_eq_bot_of_inverse_lFactor_eq_one {V : WD x n} {Φ : x.W} (h : ∀ s, V.WeilDeligneLFactorInv Φ s = 1) : V.inv = ⊥ := by
  have hq1 : (1 : ℝ) < x.q := by
    show (1 : ℝ) < (Ideal.absNorm x.v.asIdeal : ℕ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have hq : (x.q : ℂ) ≠ 0 := by
    intro h0; rw [Nat.cast_eq_zero] at h0; rw [h0] at hq1; norm_num at hq1
  have hnr : ∀ w : x.W, LocalCorrespondence.LF.nrm 1 w ≠ 0 := fun w h0 => hq (by simpa using (Complex.cpow_eq_zero_iff _ _).1 h0 |>.1)
  have hdeg : ∀ a b : x.W, deg (a * b) = deg a + deg b := fun a b => by simp [deg]
  have hdi : ∀ a : x.W, deg a⁻¹ = - deg a := fun a => by simp [deg]
  have hmem := ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity.mem_inv' V
  have hsW : ∀ g, ∀ v ∈ V.inv, V.ρ g *ᵥ v ∈ V.inv := fun g v hv => (hmem _).2 fun w hw => by
    have h2 := (hmem v).1 hv (g⁻¹ * w * g) (by rw [hdeg, hdeg, hdi, hw]; ring)
    calc V.ρ w *ᵥ (V.ρ g *ᵥ v) = V.ρ (g * (g⁻¹ * w * g)) *ᵥ v := by
          rw [Matrix.mulVec_mulVec, ← map_mul]; congr 2; group
      _ = V.ρ g *ᵥ v := by rw [map_mul, ← Matrix.mulVec_mulVec, h2]
  have hsN : ∀ v ∈ V.inv, V.N *ᵥ v ∈ V.inv := fun v hv => (hmem _).2 fun w hw => by
    rw [Matrix.mulVec_mulVec, V.rel w, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, (hmem v).1 hv w hw]
    simp [LocalCorrespondence.LF.nrm, hw]
  by_contra hbot
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hbot
  obtain ⟨p, hp⟩ := V.nil
  have hpow : ∀ i, (V.N ^ i) *ᵥ v ∈ V.inv := fun i => by
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hsN _ ih
  have hex : ∃ i, (V.N ^ i) *ᵥ v = 0 := ⟨p, by rw [hp, Matrix.zero_mulVec]⟩
  have hne : V.inertiaInvariantsKerMonodromy ≠ ⊥ := by
    have h0 : Nat.find hex ≠ 0 := fun h0 => hv0 (by simpa [h0] using Nat.find_spec hex)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine (Submodule.ne_bot_iff _).2 ⟨(V.N ^ i) *ᵥ v, ⟨hpow i, ?_⟩, Nat.find_min hex (by omega)⟩
    have := Nat.find_spec hex
    rw [hi, pow_succ', ← Matrix.mulVec_mulVec] at this
    exact this
  have hst : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := fun u hu => by
    refine ⟨hsW Φ u hu.1, ?_⟩
    have h2 : V.N *ᵥ u = 0 := hu.2
    have h3 := congrArg (fun A => A *ᵥ u) (V.rel Φ)
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero] at h3
    show V.N *ᵥ (V.ρ Φ *ᵥ u) = 0
    exact (smul_eq_zero.1 h3.symm).resolve_left (hnr Φ)
  let A : Module.End ℂ V.inertiaInvariantsKerMonodromy := (V.ρ Φ).mulVecLin.restrict hst
  have : Nontrivial V.inertiaInvariantsKerMonodromy := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have hμu : V.ρ Φ *ᵥ (u : Fin n → ℂ) = μ • (u : Fin n → ℂ) := congrArg Subtype.val hu.apply_eq_smul
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hμu
    have := congrArg (fun y => V.ρ Φ⁻¹ *ᵥ y) hμu
    simp only [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact hu.2 (Subtype.ext this)
  have hlog : Complex.log (x.q : ℂ) ≠ 0 := by
    rw [show (x.q : ℂ) = ((x.q : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (by linarith)]
    exact Complex.ofReal_ne_zero.2 (Real.log_pos hq1).ne'
  let s : ℂ := Complex.log μ / Complex.log (x.q : ℂ)
  have hz : (x.q : ℂ) ^ (-s) * μ = 1 := by
    rw [Complex.cpow_def_of_ne_zero hq, show Complex.log (x.q : ℂ) * -s = -Complex.log μ by simp only [s]; field_simp,
      Complex.exp_neg, Complex.exp_log hμ0, inv_mul_cancel₀ hμ0]
  have hst' : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := fun u hu => by
    simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem hu (Submodule.smul_mem _ _ (hst u hu))
  have h1 := h s
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.detOn at h1
  rw [dif_pos hst'] at h1
  have hker : ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst') u = 0 := by
    apply Subtype.ext
    show (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ (u : Fin n → ℂ) = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hμu, smul_smul, hz, one_smul, sub_self]
  have hbo : LinearMap.ker ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst') ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨u, LinearMap.mem_ker.2 hker, hu.2⟩
  exact one_ne_zero (h1 ▸ LinearMap.det_eq_zero_iff_ker_ne_bot.2 hbo)

theorem fixed_vec {c n' : ℕ} {P : WD x n} {C : WD x c} {P' : WD x n'} {D : WD x k} {θ : WD x m} {V : WD x l}
    (hc : c = 1) (hn : 0 < n) (hP : P.IsTensorProductWD C P') (e : n' = k) (hD : (e ▸ P' : WD x k).IsDual D) (hθ : InertiaEmbeds D θ)
    (hV : P.IsTensorProductWD θ V) :
    ∃ y, y ≠ 0 ∧ ∀ w, deg w = 0 → (C.ρ w).det • (V.ρ w *ᵥ y) = y := by
  subst hc e
  obtain ⟨e1, X, -, hX⟩ := tensor_character_iso_twist hP
  subst e1
  obtain ⟨B, -, hB⟩ := hD
  obtain ⟨j, hj, hj'⟩ := hθ
  obtain ⟨hl, t, hs, ht⟩ := hV
  let T : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] (Fin l → ℂ) :=
    { toFun := fun M => ∑ a, ∑ b, M a b • t (Pi.single a 1) (Pi.single b 1)
      map_add' := fun M M' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r M => by simp [Finset.smul_sum, mul_smul] }
  have hT : ∀ u z, T (vecMulVec u z) = t u z := fun u z => by
    conv_rhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' z]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    simp only [Finset.smul_sum, smul_smul]
    show ∑ a, ∑ b, (u a * z b) • t (Pi.single a 1) (Pi.single b 1) = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [mul_comm]
  have hTs : Function.Surjective T := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hs, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    exact ⟨vecMulVec a b, hT a b⟩
  have hTi : Function.Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hl, Module.finrank_matrix])).2 hTs
  have hequ : ∀ w M, V.ρ w *ᵥ T M = T (P.ρ w * M * (θ.ρ w)ᵀ) := by
    intro w
    let R : Matrix (Fin n) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin m) ℂ :=
      { toFun := fun M => P.ρ w * M * (θ.ρ w)ᵀ
        map_add' := fun M M' => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M => by simp }
    have : (V.ρ w).mulVecLin.comp T = T.comp R := by
      refine (Matrix.stdBasis ℂ (Fin n) (Fin m)).ext fun p => ?_
      obtain ⟨a, b⟩ := p
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.stdBasis_eq_single,
        Matrix.single_eq_single_vecMulVec_single, R, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, hT]
      exact (ht _ _).2 w
    exact fun M => LinearMap.congr_fun this M
  have hU : IsUnit ((X.val)ᵀ * B.val) := ((Matrix.isUnit_transpose _).2 X.isUnit).mul B.isUnit
  let Bp : GL (Fin n) ℂ := hU.unit
  have hBp : ∀ w, ((C.ρ w).det • P.ρ w)ᵀ * Bp.val * D.ρ w = Bp.val := fun w => by
    show ((C.ρ w).det • P.ρ w)ᵀ * ((X.val)ᵀ * B.val) * D.ρ w = (X.val)ᵀ * B.val
    calc _ = (X.val * ((C.ρ w).det • P.ρ w))ᵀ * B.val * D.ρ w := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (P'.ρ w * X.val)ᵀ * B.val * D.ρ w := by rw [hX w]; rfl
      _ = (X.val)ᵀ * ((P'.ρ w)ᵀ * B.val * D.ρ w) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB w]
  let M : Matrix (Fin n) (Fin m) ℂ := (j * (Bp⁻¹).val)ᵀ
  have hM : M ≠ 0 := by
    intro h0
    have h1 : j * (Bp⁻¹).val = 0 := Matrix.transpose_eq_zero.1 h0
    have h2 : j = 0 := by
      calc j = j * (Bp⁻¹).val * Bp.val := by rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
        _ = 0 := by rw [h1, Matrix.zero_mul]
    exact one_ne_zero (congrFun (hj (fun _ => 1) (by rw [h2, Matrix.zero_mulVec])) ⟨0, hn⟩)
  refine ⟨T M, fun h => hM (hTi (h.trans (map_zero T).symm)), fun w hw => ?_⟩
  rw [hequ w, ← map_smul]
  congr 1
  have h1 : (Bp⁻¹).val * ((C.ρ w).det • P.ρ w)ᵀ * (Bp.val * D.ρ w) = 1 := by
    calc _ = (Bp⁻¹).val * (((C.ρ w).det • P.ρ w)ᵀ * Bp.val * D.ρ w) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hBp w, Units.inv_mul]
  have h2 : D.ρ w * ((Bp⁻¹).val * ((C.ρ w).det • P.ρ w)ᵀ) = (Bp⁻¹).val := by
    have h3 := mul_eq_one_comm.1 h1
    calc _ = (Bp⁻¹).val * (Bp.val * D.ρ w * ((Bp⁻¹).val * ((C.ρ w).det • P.ρ w)ᵀ)) := by
          rw [← Matrix.mul_assoc (Bp⁻¹).val, ← Matrix.mul_assoc (Bp⁻¹).val, Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [h3, Matrix.mul_one]
  apply Matrix.transpose_injective
  rw [← Matrix.smul_mul, ← Matrix.smul_mul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  show θ.ρ w * (((j * (Bp⁻¹).val)ᵀ)ᵀ * ((C.ρ w).det • P.ρ w)ᵀ) = ((j * (Bp⁻¹).val)ᵀ)ᵀ
  rw [Matrix.transpose_transpose, Matrix.mul_assoc j, ← Matrix.mul_assoc (θ.ρ w), hj' w hw, Matrix.mul_assoc j, h2]

end ArtinGaloisProofs.InertiaInvariantVector
