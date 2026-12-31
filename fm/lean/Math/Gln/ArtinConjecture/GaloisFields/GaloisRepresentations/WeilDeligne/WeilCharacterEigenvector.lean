import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.l4
open LocalCorrespondence (WD)

theorem q_gt (x : LocalCorrespondence.LF) : (1 : ℝ) < x.q := by
  have := HeightOneSpectrum.one_lt_absNorm x.v
  unfold LocalCorrespondence.LF.q
  exact_mod_cast this

theorem val_one_of_norm {x : LocalCorrespondence.LF} (u : x.K) (h : ‖u‖ = 1) : Valued.v u = 1 :=
  le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge)

theorem norm_unif {x : LocalCorrespondence.LF} (ϖ : x.Kˣ) (h : RamanujanSelberg.Unif x.v ϖ) : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ) := by
  rw [FinitePlace.norm_def]
  unfold RamanujanSelberg.Unif at h
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  simp only [LocalCorrespondence.LF.q]
  erw [WithZero.unzero_coe]
  simp

def degHom (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_eq {x : LocalCorrespondence.LF} (w : x.W) : LocalCorrespondence.LF.deg w = (degHom x w).toAdd := rfl

theorem deg_mul {x : LocalCorrespondence.LF} (w w' : x.W) : LocalCorrespondence.LF.deg (w * w') = LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w' := by
  simp [deg_eq]

theorem deg_zpow {x : LocalCorrespondence.LF} (w : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (w ^ k) = k * LocalCorrespondence.LF.deg w := by
  simp [deg_eq, map_zpow]

theorem deg_Phi {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x : LocalCorrespondence.LF} (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (Φ : x.W)
    (hΦ : (a x Φ : x.K) = ϖ) : LocalCorrespondence.LF.deg Φ = -1 := by
  have h1 := (ha x).2.1 Φ
  rw [hΦ, norm_unif ϖ hϖ] at h1
  have hq := q_gt x
  exact (zpow_right_injective₀ (by linarith) (ne_of_gt hq) h1).symm

theorem unit_val {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {x : LocalCorrespondence.LF} (w : x.W) (hw : LocalCorrespondence.LF.deg w = 0) :
    Valued.v (a x w : x.K) = 1 := by
  apply val_one_of_norm
  rw [(ha x).2.1 w, hw]; simp

theorem chi_ne {x : LocalCorrespondence.LF} (ψ : x.K →*₀ ℂ) (u : x.Kˣ) : ψ (u : x.K) ≠ 0 := by
  intro h
  have := map_mul ψ (u : x.K) ((u⁻¹ : x.Kˣ) : x.K)
  rw [Units.mul_inv, map_one, h, zero_mul] at this
  exact one_ne_zero this

theorem char_ext {a : LocalCorrespondence.ArtinMapFamily} {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (y : Fin n → ℂ) (ψ : x.K →*₀ ℂ) (Φ : x.W)
    (hdeg : LocalCorrespondence.LF.deg Φ = -1) (hΦ : V.ρ Φ *ᵥ y = ψ (a x Φ : x.K) • y)
    (h0 : ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ y = ψ (a x w : x.K) • y) :
    ∀ w, V.ρ w *ᵥ y = ψ (a x w : x.K) • y := by
  let S : Subgroup x.W :=
    { carrier := {w | V.ρ w *ᵥ y = ψ (a x w : x.K) • y}
      mul_mem' := fun {w w'} hw hw' => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, ← Matrix.mulVec_mulVec, hw', Matrix.mulVec_smul, hw, map_mul, Units.val_mul, map_mul,
          smul_smul, mul_comm]
      one_mem' := by simp
      inv_mem' := fun {w} hw => by
        simp only [Set.mem_setOf_eq] at *
        have e1 : V.ρ w⁻¹ *ᵥ (V.ρ w *ᵥ y) = y := by
          rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
        rw [hw, Matrix.mulVec_smul] at e1
        have hne := chi_ne ψ (a x w)
        have e2 : (ψ (a x w⁻¹ : x.K)) * ψ (a x w : x.K) = 1 := by
          rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
        calc V.ρ w⁻¹ *ᵥ y = (ψ (a x w⁻¹ : x.K) * ψ (a x w : x.K)) • V.ρ w⁻¹ *ᵥ y := by rw [e2, one_smul]
          _ = ψ (a x w⁻¹ : x.K) • y := by rw [mul_smul, e1] }
  intro w
  have hΦS : Φ ∈ S := hΦ
  have hw0 : Φ ^ (LocalCorrespondence.LF.deg w) * w ∈ S := h0 _ (by rw [deg_mul, deg_zpow, hdeg]; ring)
  have : w = (Φ ^ (LocalCorrespondence.LF.deg w))⁻¹ * (Φ ^ (LocalCorrespondence.LF.deg w) * w) := by group
  have hmem : w ∈ S := by
    rw [this]; exact S.mul_mem (S.inv_mem (S.zpow_mem hΦS _)) hw0
  exact hmem

end ArtinGaloisProofs.l4

namespace ArtinGaloisProofs.l4
open LocalCorrespondence (WD)

def chW (a : LocalCorrespondence.ArtinMapFamily) (x : LocalCorrespondence.LF) (ψ : x.K →*₀ ℂ) : x.W →* ℂ :=
  (ψ : x.K →* ℂ).comp ((Units.coeHom x.K).comp (a x))

theorem scalar1_eq_one (c : ℂ) : Matrix.scalar (Fin 1) c = 1 ↔ c = 1 :=
  ⟨fun h => by simpa using congrFun (congrFun h 0) 0, fun h => by simp [h]⟩

def ofChar {x : LocalCorrespondence.LF} (θ : x.W →* ℂ) (hs : IsOpen {w | θ w = 1}) : WD x 1 where
  ρ := (Matrix.scalar (Fin 1) : ℂ →+* LocalCorrespondence.Mat 1).toMonoidHom.comp θ
  N := 0
  smooth := by
    convert hs using 1
    ext w
    exact scalar1_eq_one (θ w)
  nil := IsNilpotent.zero
  rel := fun w => by simp
  ss := fun w => by
    have : (Matrix.scalar (Fin 1) (θ w)).mulVecLin = θ w • (LinearMap.id : Module.End ℂ (Fin 1 → ℂ)) := by
      ext v j; simp [Matrix.mulVecLin_apply, Pi.single_apply]
    simp only [MonoidHom.coe_comp, Function.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [this]
    exact Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id

theorem isOpen_ker_weilCharacter {a : LocalCorrespondence.ArtinMapFamily} {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (y : Fin n → ℂ) (hy : y ≠ 0) (ψ : x.K →*₀ ℂ)
    (h : ∀ w, V.ρ w *ᵥ y = ψ (a x w : x.K) • y) : IsOpen {w | chW a x ψ w = 1} := by
  let H : Subgroup x.W :=
    { carrier := {w | chW a x ψ w = 1}
      mul_mem' := fun {w w'} hw hw' => by simp only [Set.mem_setOf_eq, map_mul] at *; rw [hw, hw', mul_one]
      one_mem' := by simp
      inv_mem' := fun {w} hw => by
        simp only [Set.mem_setOf_eq] at *
        have := map_mul (chW a x ψ) w⁻¹ w
        rw [inv_mul_cancel, map_one, hw, mul_one] at this
        exact this.symm }
  change IsOpen (H : Set x.W)
  apply Subgroup.isOpen_of_mem_nhds H (g := 1)
  refine Filter.mem_of_superset (V.smooth.mem_nhds (by simp)) ?_
  intro w hw
  simp only [Set.mem_setOf_eq] at hw
  have e := h w
  rw [hw, Matrix.one_mulVec] at e
  have : (ψ (a x w : x.K) - 1) • y = 0 := by rw [sub_smul, ← e, one_smul, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · show chW a x ψ w = 1
    simp only [chW, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, MonoidHom.coe_coe]
    exact (sub_eq_zero.mp h1)
  · exact absurd h1 hy

theorem suppAB_of (a : LocalCorrespondence.ArtinMapFamily) (r : LocalCorrespondence.Rec) {x : LocalCorrespondence.LF} {n i : ℕ} (σ : LocalCorrespondence.Irr x n) (hi : i ≤ n)
    (A : Fin i → x.K →*₀ ℂ) (B : Fin (n - i) → x.K →*₀ ℂ) (yA : Fin i → Fin n → ℂ) (yB : Fin (n - i) → Fin n → ℂ)
    (hA : ∀ k w, (r x n σ).ρ w *ᵥ yA k = A k (a x w : x.K) • yA k)
    (hB : ∀ k w, (r x n σ).ρ w *ᵥ yB k = B k (a x w : x.K) • yB k)
    (hA0 : ∀ k, yA k ≠ 0) (hB0 : ∀ k, yB k ≠ 0)
    (hsp : Submodule.span ℂ (Set.range yA ∪ Set.range yB) = ⊤) : ArtinGalois.ParahoricJacquetModule.SuppAB a r σ i A B := by
  let e : Fin i ⊕ Fin (n - i) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hi))
  let ψ : Fin i ⊕ Fin (n - i) → (x.K →*₀ ℂ) := Sum.elim A B
  let yv : Fin i ⊕ Fin (n - i) → Fin n → ℂ := Sum.elim yA yB
  have hv : ∀ s w, (r x n σ).ρ w *ᵥ yv s = ψ s (a x w : x.K) • yv s := by
    intro s w; cases s with
    | inl k => exact hA k w
    | inr k => exact hB k w
  have hv0 : ∀ s, yv s ≠ 0 := by
    intro s; cases s with
    | inl k => exact hA0 k
    | inr k => exact hB0 k
  let U : Fin n → WD x 1 := fun t =>
    ofChar (chW a x (ψ (e.symm t))) (isOpen_ker_weilCharacter (r x n σ) (yv (e.symm t)) (hv0 _) _ (hv _))
  let j : Fin n → Matrix (Fin n) (Fin 1) ℂ := fun t => Matrix.of fun r _ => yv (e.symm t) r
  have hj : ∀ t, yv (e.symm t) ∈ LinearMap.range (j t).mulVecLin := by
    intro t
    refine ⟨fun _ => 1, ?_⟩
    ext r; simp [j, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨U, ⟨by simp, j, ?_, fun t => ⟨?_, fun w => ?_⟩⟩, e, fun k w => ?_, fun k w => ?_⟩
  · rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro v (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · have := hj (e (.inl k))
      simp only [Equiv.symm_apply_apply] at this
      exact (le_iSup (fun t => LinearMap.range (j t).mulVecLin) (e (.inl k))) this
    · have := hj (e (.inr k))
      simp only [Equiv.symm_apply_apply] at this
      exact (le_iSup (fun t => LinearMap.range (j t).mulVecLin) (e (.inr k))) this
  · simp [ArtinGalois.ParahoricJacquetModule.forgetMonodromy, U, ofChar]
  · have hn : LocalCorrespondence.LF.nrm ((0 : Fin n → ℂ) t) w = 1 := by simp [LocalCorrespondence.LF.nrm]
    rw [hn, one_smul]
    ext r c
    have h1 := congrFun (hv (e.symm t) w) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    simp only [ArtinGalois.ParahoricJacquetModule.forgetMonodromy, Matrix.mul_apply, j, Matrix.of_apply, U, ofChar, MonoidHom.coe_comp,
      Function.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [h1]
    simp [Matrix.scalar_apply, chW]
    rw [Fin.fin_one_eq_zero c]; simp [mul_comm]
  · simp [U, ofChar, chW, ψ, ArtinGalois.ParahoricJacquetModule.IsCharacterOfWeilDeligneRep]
  · simp [U, ofChar, chW, ψ, ArtinGalois.ParahoricJacquetModule.IsCharacterOfWeilDeligneRep]

end ArtinGaloisProofs.l4
