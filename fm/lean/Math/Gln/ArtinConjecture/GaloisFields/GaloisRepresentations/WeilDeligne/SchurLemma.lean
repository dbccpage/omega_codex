import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Part06
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneDecomposition
open LocalCorrespondence ArtinGalois.EL Matrix

variable {x : LocalCorrespondence.LF}

theorem mem_Hom {n m : ℕ} {V : WD x n} {U : WD x m} {M : Matrix (Fin n) (Fin m) ℂ} :
    M ∈ Hom V U ↔ ∀ w, V.ρ w * M = M * U.ρ w := Iff.rfl

theorem sum_mulVec' {n m : ℕ} {ι : Type} (s : Finset ι) (A : ι → Matrix (Fin n) (Fin m) ℂ) (v : Fin m → ℂ) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

def Dec {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (V : WD x n) (U : ∀ i, WD x (d i))
    (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) : Prop :=
  n = ∑ i, d i ∧ ⨆ i, LinearMap.range (j i).mulVecLin = ⊤ ∧ ∀ i w, V.ρ w * j i = j i * (U i).ρ w

theorem proj_ex {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} (j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ)
    (hn : n = ∑ i, d i) (hj : ⨆ i, LinearMap.range (j i).mulVecLin = ⊤) :
    ∃ p : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ, ∑ i, j i * p i = 1 ∧ (∀ i, p i * j i = 1) ∧
      ∀ i k, i ≠ k → p i * j k = 0 := by
  let E := LinearEquiv.ofBijective (WeilDeligneDictionary.WeilDeligneDirectSum₂.SumMulVec₂ j) (WeilDeligneDictionary.WeilDeligneDirectSum₂.sumMulVec_bijective hn hj)
  have hE : ∀ v, E v = WeilDeligneDictionary.WeilDeligneDirectSum₂.SumMulVec₂ j v := fun v => rfl
  have hs : ∀ k (a : Fin (d k) → ℂ), j k *ᵥ a = E (Pi.single k a) := by
    intro k a
    rw [hE, WeilDeligneDictionary.WeilDeligneDirectSum₂.sumMulVec_apply, Finset.sum_eq_single k (fun b _ hb => by rw [Pi.single_eq_of_ne hb, Matrix.mulVec_zero])
      (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same]
  let p : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ := fun i => LinearMap.toMatrix' ((LinearMap.proj i).comp E.symm.toLinearMap)
  have hp : ∀ i y, p i *ᵥ y = E.symm y i := fun i y => by
    simp only [p, LinearMap.toMatrix'_mulVec]
    rfl
  have hpj : ∀ i k (a : Fin (d k) → ℂ), (p i * j k) *ᵥ a = (Pi.single k a : ∀ i, Fin (d i) → ℂ) i := by
    intro i k a
    rw [← Matrix.mulVec_mulVec, hs, hp, LinearEquiv.symm_apply_apply]
  refine ⟨p, ?_, fun i => ?_, fun i k hik => ?_⟩
  · apply WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext
    intro y
    rw [Matrix.one_mulVec, sum_mulVec']
    have : ∑ i, (j i * p i) *ᵥ y = WeilDeligneDictionary.WeilDeligneDirectSum₂.SumMulVec₂ j (E.symm y) := by
      rw [WeilDeligneDictionary.WeilDeligneDirectSum₂.sumMulVec_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mulVec_mulVec, hp]
    rw [this, ← hE, LinearEquiv.apply_symm_apply]
  · apply WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext
    intro a
    rw [hpj, Pi.single_eq_same, Matrix.one_mulVec]
  · apply WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext
    intro a
    rw [hpj, Pi.single_eq_of_ne hik, Matrix.zero_mulVec]

theorem proj_comm {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ}
    {p : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ} (h1 : ∑ i, j i * p i = 1) (h2 : ∀ i, p i * j i = 1)
    (h3 : ∀ i k, i ≠ k → p i * j k = 0) {A : Matrix (Fin n) (Fin n) ℂ} {B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ}
    (hA : ∀ i, A * j i = j i * B i) (i : ι) : p i * A = B i * p i := by
  calc p i * A = p i * A * (∑ k, j k * p k) := by rw [h1, Matrix.mul_one]
  _ = ∑ k, p i * (A * j k) * p k := by
      rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [Matrix.mul_assoc]
  _ = ∑ k, p i * j k * B k * p k := Finset.sum_congr rfl fun k _ => by rw [hA k]; simp only [Matrix.mul_assoc]
  _ = p i * j i * B i * p i := Finset.sum_eq_single i (fun k _ hk => by rw [h3 i k (Ne.symm hk)]; simp)
      (fun h => absurd (Finset.mem_univ i) h)
  _ = B i * p i := by rw [h2, Matrix.one_mul]

theorem tr_dec {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) : V.tr = ∑ i, (U i).tr := by
  obtain ⟨hn, hj, hr⟩ := h
  obtain ⟨p, h1, h2, h3⟩ := proj_ex j hn hj
  funext w
  rw [Finset.sum_apply]
  calc (V.ρ w).trace = (V.ρ w * ∑ i, j i * p i).trace := by rw [h1, Matrix.mul_one]
  _ = ∑ i, (j i * (U i).ρ w * p i).trace := by
      rw [Matrix.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc, hr i w]
  _ = ∑ i, ((U i).ρ w).trace := Finset.sum_congr rfl fun i _ => by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h2, Matrix.one_mul]

theorem hom_dec_left {n m : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) (X : WD x m) : hom V X = ∑ i, hom (U i) X := by
  obtain ⟨hn, hj, hr⟩ := h
  obtain ⟨p, h1, h2, h3⟩ := proj_ex j hn hj
  have hp : ∀ i w, p i * V.ρ w = (U i).ρ w * p i := fun i w => proj_comm h1 h2 h3 (fun i => hr i w) i
  let e : Hom V X ≃ₗ[ℂ] ∀ i, Hom (U i) X :=
    { toFun := fun M i => ⟨p i * M.1, mem_Hom.2 fun w => by
          rw [← Matrix.mul_assoc, ← hp i w, Matrix.mul_assoc, mem_Hom.1 M.2 w, ← Matrix.mul_assoc]⟩
      map_add' := fun M M' => by funext i; apply Subtype.ext; simp [Matrix.mul_add]
      map_smul' := fun c M => by funext i; apply Subtype.ext; simp [Matrix.mul_smul]
      invFun := fun N => ⟨∑ i, j i * (N i).1, mem_Hom.2 fun w => by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Matrix.mul_assoc, hr i w, Matrix.mul_assoc, mem_Hom.1 (N i).2 w, Matrix.mul_assoc]⟩
      left_inv := fun M => by
          apply Subtype.ext
          show ∑ i, j i * (p i * M.1) = M.1
          simp only [← Matrix.mul_assoc]
          rw [← Matrix.sum_mul, h1, Matrix.one_mul]
      right_inv := fun N => by
          funext i; apply Subtype.ext
          show p i * ∑ k, j k * (N k).1 = (N i).1
          rw [Matrix.mul_sum, Finset.sum_eq_single i (fun k _ hk => by rw [← Matrix.mul_assoc, h3 i k (Ne.symm hk), Matrix.zero_mul])
            (fun h => absurd (Finset.mem_univ i) h), ← Matrix.mul_assoc, h2, Matrix.one_mul] }
  show Module.finrank ℂ (Hom V X) = ∑ i, Module.finrank ℂ (Hom (U i) X)
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem hom_dec_right {n m : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : WD x n} {U : ∀ i, WD x (d i)}
    {j : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ} (h : Dec V U j) (X : WD x m) : hom X V = ∑ i, hom X (U i) := by
  obtain ⟨hn, hj, hr⟩ := h
  obtain ⟨p, h1, h2, h3⟩ := proj_ex j hn hj
  have hp : ∀ i w, p i * V.ρ w = (U i).ρ w * p i := fun i w => proj_comm h1 h2 h3 (fun i => hr i w) i
  let e : Hom X V ≃ₗ[ℂ] ∀ i, Hom X (U i) :=
    { toFun := fun M i => ⟨M.1 * j i, mem_Hom.2 fun w => by
          rw [← Matrix.mul_assoc, mem_Hom.1 M.2 w, Matrix.mul_assoc, hr i w, ← Matrix.mul_assoc]⟩
      map_add' := fun M M' => by funext i; apply Subtype.ext; simp [Matrix.add_mul]
      map_smul' := fun c M => by funext i; apply Subtype.ext; simp [Matrix.smul_mul]
      invFun := fun N => ⟨∑ i, (N i).1 * p i, mem_Hom.2 fun w => by
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Matrix.mul_assoc, mem_Hom.1 (N i).2 w, Matrix.mul_assoc, ← hp i w, Matrix.mul_assoc]⟩
      left_inv := fun M => by
          apply Subtype.ext
          show ∑ i, M.1 * j i * p i = M.1
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_sum, h1, Matrix.mul_one]
      right_inv := fun N => by
          funext i; apply Subtype.ext
          show (∑ k, (N k).1 * p k) * j i = (N i).1
          rw [Matrix.sum_mul, Finset.sum_eq_single i (fun k _ hk => by rw [Matrix.mul_assoc, h3 k i hk, Matrix.mul_zero])
            (fun h => absurd (Finset.mem_univ i) h), Matrix.mul_assoc, h2, Matrix.mul_one] }
  show Module.finrank ℂ (Hom X V) = ∑ i, Module.finrank ℂ (Hom X (U i))
  rw [e.finrank_eq, Module.finrank_pi_fintype]

theorem dec_iso {n : ℕ} {V V' : WD x n} (g : GL (Fin n) ℂ) (hg : ∀ w, V.ρ w * g.val = g.val * V'.ρ w) :
    Dec V (fun _ : Fin 1 => V') (fun _ => g.val) := by
  refine ⟨by simp, ?_, fun _ w => hg w⟩
  rw [iSup_const, LinearMap.range_eq_top]
  intro y
  refine ⟨(g⁻¹).val *ᵥ y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem hom_iso {n m : ℕ} {V V' : WD x n} (g : GL (Fin n) ℂ) (hg : ∀ w, V.ρ w * g.val = g.val * V'.ρ w)
    (X : WD x m) : hom V X = hom V' X ∧ hom X V = hom X V' := by
  have h := dec_iso g hg
  refine ⟨(hom_dec_left h X).trans ?_, (hom_dec_right h X).trans ?_⟩ <;> simp

theorem schur {n m : ℕ} (U : WD x n) (U' : WD x m) (hU : U.Irr) (hU' : U'.Irr)
    (H : U.tr = U'.tr → ∃ h : m = n, ∃ g : GL (Fin n) ℂ, ∀ w, U.ρ w * g.val = g.val * (h ▸ U' : WD x n).ρ w) :
    hom U U' = if U.tr = U'.tr then 1 else 0 := by
  split_ifs with e
  · obtain ⟨h, g, hg⟩ := H e
    subst h
    have : Nonempty (Fin m) := ⟨⟨0, hU.1⟩⟩
    have hg' : ∀ w, U.ρ w * g.val = g.val * U'.ρ w := hg
    have hgi : ∀ w, (g⁻¹).val * U.ρ w = U'.ρ w * (g⁻¹).val := fun w => by
      have := congrArg (fun A => (g⁻¹).val * A * (g⁻¹).val) (hg' w)
      simp only [← Matrix.mul_assoc] at this
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at this
      exact this
    let v : Hom U U' := ⟨g.val, mem_Hom.2 hg'⟩
    have v0 : v ≠ 0 := fun h0 => g.ne_zero (congrArg Subtype.val h0)
    show Module.finrank ℂ (Hom U U') = 1
    refine (finrank_eq_one_iff_of_nonzero' v v0).2 fun M => ?_
    set C := M.1 * (g⁻¹).val with hC
    have hCc : ∀ w, U.ρ w * C = C * U.ρ w := fun w => by
      rw [hC, ← Matrix.mul_assoc, mem_Hom.1 M.2 w, Matrix.mul_assoc, ← hgi w, Matrix.mul_assoc]
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue C.mulVecLin
    obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
    have hcomm : ∀ w, (C - c • (1 : Matrix (Fin m) (Fin m) ℂ)) * U.ρ w = U.ρ w * (C - c • 1) := fun w => by
      rw [Matrix.sub_mul, Matrix.mul_sub, hCc w, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    let S := LinearMap.ker (C - c • (1 : Matrix (Fin m) (Fin m) ℂ)).mulVecLin
    have hS : ∀ w, ∀ a ∈ S, U.ρ w *ᵥ a ∈ S := fun w a ha => by
      simp only [S, LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
      rw [Matrix.mulVec_mulVec, hcomm w, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
    have hyS : y ∈ S := by
      simp only [S, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have := hy.apply_eq_smul
      rw [Matrix.mulVecLin_apply] at this
      rw [Matrix.sub_mulVec, this, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    have htop : S = ⊤ := (hU.2 S hS).resolve_left fun h0 => hy.2 (by rw [← Submodule.mem_bot ℂ, ← h0]; exact hyS)
    have hC1 : C = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      rw [← sub_eq_zero]
      refine WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext fun a => ?_
      have : a ∈ S := htop ▸ Submodule.mem_top
      simp only [S, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
      rw [this, Matrix.zero_mulVec]
    refine ⟨c, Subtype.ext ?_⟩
    show c • g.val = M.1
    have : M.1 = C * g.val := by
      rw [hC, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [this, hC1, Matrix.smul_mul, Matrix.one_mul]
  · show Module.finrank ℂ (Hom U U') = 0
    rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro M hM
    by_contra hM0
    have hM' := mem_Hom.1 hM
    have hR : LinearMap.range M.mulVecLin = ⊤ := by
      rcases hU.2 (LinearMap.range M.mulVecLin) (fun w a ha => by
        obtain ⟨b, rfl⟩ := ha
        exact ⟨U'.ρ w *ᵥ b, by simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM' w]⟩) with h | h
      · exact absurd (WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext fun a => by
          have : M *ᵥ a ∈ LinearMap.range M.mulVecLin := ⟨a, rfl⟩
          rw [h, Submodule.mem_bot] at this; rw [this, Matrix.zero_mulVec]) hM0
      · exact h
    have hK : LinearMap.ker M.mulVecLin = ⊥ := by
      rcases hU'.2 (LinearMap.ker M.mulVecLin) (fun w a ha => by
        simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha ⊢
        rw [Matrix.mulVec_mulVec, ← hM' w, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]) with h | h
      · exact h
      · exact absurd (WeilDeligneDictionary.WeilDeligneDirectSum₂.mat_ext fun a => by
          have : a ∈ LinearMap.ker M.mulVecLin := h ▸ Submodule.mem_top
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this; rw [this, Matrix.zero_mulVec]) hM0
    have hnm : m = n := by
      have := (LinearEquiv.ofBijective M.mulVecLin ⟨LinearMap.ker_eq_bot.1 hK, LinearMap.range_eq_top.1 hR⟩).finrank_eq
      simpa using this
    subst hnm
    have hu : IsUnit M := Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 hK)
    have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hu
    apply e
    funext w
    show (U.ρ w).trace = (U'.ρ w).trace
    calc (U.ρ w).trace = (U.ρ w * M * M⁻¹).trace := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv M hd, Matrix.mul_one]
    _ = (M * (U'.ρ w * M⁻¹)).trace := by rw [hM' w, Matrix.mul_assoc]
    _ = (U'.ρ w).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hd, Matrix.mul_one]

end ArtinGaloisProofs.WeilDeligneDecomposition
