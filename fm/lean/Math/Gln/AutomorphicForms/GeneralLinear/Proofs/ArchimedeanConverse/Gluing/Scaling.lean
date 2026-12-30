import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.BlockMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingScaling
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (lastRow_eq₂)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem scalarMatrix_val_eq_diagonal {R : Type} [CommRing R] {n : ℕ} (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = diagonal fun _ => (z : R) := by
  show (diagonal fun a : Fin n => if a.val < n then (z : R) else 1) = _
  congr 1; funext a; simp [a.isLt]

theorem mul_scalarMatrix_comm₅ {R : Type} [CommRing R] {n : ℕ} (z : Rˣ) (x : GL (Fin n) R) : x * blockScalarDiagonal n z = blockScalarDiagonal n z * x := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, scalarMatrix_val_eq_diagonal, ← Matrix.smul_one_eq_diagonal]; simp

theorem scalar_mul_scalar_inv {R : Type} [CommRing R] {n : ℕ} (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R) * blockScalarDiagonal n z⁻¹ = 1 := by
  apply Units.ext
  rw [Units.val_mul, scalarMatrix_val_eq_diagonal, scalarMatrix_val_eq_diagonal, diagonal_mul_diagonal]; simp

theorem map_scalarMatrix₃ {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) (z : Rˣ) : GeneralLinearGroup.map f (blockScalarDiagonal n z : GL (Fin n) R) = (blockScalarDiagonal n (Units.map f.toMonoidHom z) : GL (Fin n) S) := by
  apply Units.ext
  show (blockScalarDiagonal n z : GL (Fin n) R).val.map f = _
  rw [scalarMatrix_val_eq_diagonal, scalarMatrix_val_eq_diagonal]
  ext a b
  simp [diagonal_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem map_col {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (b : Fin m → R) : GeneralLinearGroup.map f (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) = RankinSelbergDefinitions.col m fun a => f (b a) := by
  apply Units.ext
  show (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R).val.map f = _
  rw [col_val, col_val]
  refine ext2 (fun a c => ?_) (fun a => ?_) (fun c => ?_) ?_ <;> simp [Matrix.map_apply, Matrix.one_apply]

theorem gv_rat_col (u : Pl k) (β : Fin m → k) : gv u (rat (RankinSelbergDefinitions.col m β : GL (Fin (m + 1)) k)) = RankinSelbergDefinitions.col m (cw u β) := by
  show GeneralLinearGroup.map (pv u) (GeneralLinearGroup.map (algebraMap k (Ad k)) _) = _
  rw [map_col, map_col]; rfl

theorem cong_col (C : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {N : (Ad k)ˣ} (hN : ∀ u ∈ T, ‖pv u N.val‖ ≤ 1) {β : Fin m → k} (h : IsZeroModOn T N β) : Cong T N (rat (RankinSelbergDefinitions.col m β : GL (Fin (m + 1)) k)) := by
  intro u hu
  rw [gv_rat_col]
  have hb : ∀ a, ‖cw u β a‖ ≤ ‖pv u N.val‖ := fun a => h u hu a
  have ent : ∀ (b : Fin m → u.adicCompletion k), (∀ a, ‖b a‖ ≤ ‖pv u N.val‖) → ∀ i j, ‖((mk 1 b 0 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) - 1) i j‖ ≤ ‖pv u N.val‖ := by
    intro b hb i j
    rw [mk_one]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp [Matrix.sub_apply, hb]
  have ent1 : ∀ (b : Fin m → u.adicCompletion k), (∀ a, ‖b a‖ ≤ ‖pv u N.val‖) → ∀ i j, ‖(mk 1 b 0 1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) i j‖ ≤ 1 := by
    intro b hb i j
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp
    · simpa using (hb i').trans (hN u hu)
    · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨(C.ko u _).2 fun i j => ⟨?_, ?_⟩, fun i j => ?_⟩
  · rw [col_val]; exact ent1 _ hb i j
  · show ‖((RankinSelbergDefinitions.col m (cw u β) : GL (Fin (m + 1)) _)⁻¹).val i j‖ ≤ 1
    rw [GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance.col_inv, col_val]
    exact ent1 _ (fun a => by rw [Pi.neg_apply, norm_neg]; exact hb a) i j
  · rw [col_val]; exact ent _ hb i j

theorem co_scale {T : Finset (Pl k)} {x : G k (m + 1)} {z : (Ad k)ˣ} (h : IsLastRowContentOff T x z) : IsLastRowContentOff T (blockScalarDiagonal (m + 1) z⁻¹ * x) 1 := by
  intro u hu
  have hz : pv u z.val * pv u (z⁻¹).val = 1 := by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have e : lastRow₄ (gv u (blockScalarDiagonal (m + 1) z⁻¹ * x)) = pv u (z⁻¹).val • lastRow₄ (gv u x) := by
    rw [map_mul, lastRow_eq₂, lastRow_eq₂, Units.val_mul]
    have : (gv u (blockScalarDiagonal (m + 1) z⁻¹ : G k (m + 1))).val = diagonal fun _ => pv u (z⁻¹).val := by
      show (GeneralLinearGroup.map (pv u) (blockScalarDiagonal (m + 1) z⁻¹)).val = _
      rw [map_scalarMatrix₃, scalarMatrix_val_eq_diagonal]; rfl
    rw [this]
    funext j
    rw [diagonal_mul]; rfl
  rw [e, norm_smul, h u hu, ← norm_mul, mul_comm, hz, Units.val_one, map_one]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.CongruenceSubgroupWeakApproximation → St_blk → GluingCongruenceInvariance → St_red → GluingEqualContentInvariance := by
  intro _ hcmp hwap hblk hgl0 hred k _ _ m T M A B hm hT hM hG γ y z hγ hy hγy
  have C := hcmp k (m + 1)
  set y' : G k (m + 1) := blockScalarDiagonal (m + 1) z⁻¹ * y with hy'
  have hyy : y = blockScalarDiagonal (m + 1) z * y' := by rw [hy', ← mul_assoc, scalar_mul_scalar_inv, one_mul]
  have c1 : IsLastRowContentOff T y' 1 := co_scale hy
  have hcomm : rat γ * y' = blockScalarDiagonal (m + 1) z⁻¹ * (rat γ * y) := by rw [hy', ← mul_assoc, mul_scalarMatrix_comm₅, mul_assoc]
  have c2 : IsLastRowContentOff T (rat γ * y') 1 := by rw [hcomm]; exact co_scale hγy
  obtain ⟨w, hw⟩ := hG.cen z
  have e1 : A (rat γ * y) = w * A (rat γ * y') := by rw [hyy, ← mul_assoc, mul_scalarMatrix_comm₅, mul_assoc, hw]
  have e2 : A y = w * A y' := by rw [hyy, hw]
  rw [e1, e2]; congr 1
  obtain ⟨β, hβ, hHK⟩ := hred k m T (M ^ 2) y' c1
  have hM2 : ∀ u ∈ T, ‖pv u (M ^ 2).val‖ ≤ ‖pv u M.val‖ := fun u hu => by
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, pow_two]
    exact mul_le_of_le_one_left (norm_nonneg _) (hM u hu).le
  have hM2' : ∀ u ∈ T, ‖pv u (M ^ 2).val‖ ≤ 1 := fun u hu => (hM2 u hu).trans (hM u hu).le
  have hnβ : IsZeroModOn T (M ^ 2) (-β) := fun u hu a => by
    have := hβ u hu a
    show ‖pv u (algebraMap k (Ad k) ((-β) a))‖ ≤ _
    rw [Pi.neg_apply, map_neg, map_neg, norm_neg]
    exact this
  have hci : (RankinSelbergDefinitions.col m (-β) : GL (Fin (m + 1)) k) = (RankinSelbergDefinitions.col m β)⁻¹ := ((hblk k m 1 0 β).2.2.2.1).symm
  have e3 : rat (γ * RankinSelbergDefinitions.col m (-β)) * (rat (RankinSelbergDefinitions.col m β) * y') = rat γ * y' := by
    rw [map_mul, hci, map_inv]; group
  have hc' : Cong T (M ^ 2) (rat (γ * RankinSelbergDefinitions.col m (-β))) := by
    rw [map_mul]
    exact ((hwap k (m + 1) T (M ^ 2)).2.2 (rat γ)).2 hγ |>.2 _ (cong_col C hM2' hnβ)
  have g0 := hgl0 k m T M A B hm hT hM hG (γ * RankinSelbergDefinitions.col m (-β)) _ hHK hc' (by rw [e3]; exact c2)
  rw [e3] at g0
  rw [g0]
  exact hG.invP (RankinSelbergDefinitions.col m β) ((hblk k m 1 0 β).2.2.2.2.1) (cong_col C (fun u hu => (hM u hu).le) fun u hu a => (hβ u hu a).trans (hM2 u hu)) y'

end GeneralLinearForms.Proofs₂.GluingScaling
