import Gln.AnabelianGeometry.Foundations.TraceFormula.NormMap.CompanionMatrix
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K}

theorem exists_charpoly_norm_descends (hX : X.IsValidConstantExtension) (δ : G X k) : ∃ Q : K[X], Q.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly :=
  exists_map_eq_of_map_twist_eq hX (by
    rw [← charpoly_map]
    show (tg X (TwistedNorm₃ X δ)).val.charpoly = _
    rw [tg_Nm_eq_conj hX, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left])

theorem exists_twistedConj_of_charpoly_norm_eq (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (δ : G X k) {γ : GL (Fin k) K} (hγ : Irreducible γ.val.charpoly)
    (h : γ.val.charpoly.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly) : ∃ u, IsEllipticNormPair X γ (u⁻¹ * δ * tg X u) := by
  have e : γ.val.charpoly.map (algebraMap K X.L) = (io X γ).val.charpoly := (charpoly_map _ _).symm
  obtain ⟨C, hC⟩ := exists_conj_companion_of_charpoly_dvd _ (charpoly_dvd_of_aeval_eq_zero hX hk (tg_Nm_eq_conj hX δ) hγ h)
  obtain ⟨D, hD⟩ := exists_conj_companion_of_charpoly_dvd _ (charpoly_dvd_of_aeval_eq_zero hX hk (A := io X γ) (δ := 1) (by simp [tg_io]) hγ e)
  rw [← e, h, ← Units.inv_mul_eq_iff_eq_mul] at hD
  rw [← hD] at hC
  have h1 : TwistedNorm₃ X δ * C = C * (D⁻¹ * (io X γ * D)) := Units.ext hC
  have h2 : TwistedNorm₃ X ((C * D⁻¹)⁻¹ * δ * tg X (C * D⁻¹)) = io X γ := by
    rw [norm_twistedConj hX, eq_mul_inv_of_mul_eq h1]; group
  refine ⟨C * D⁻¹, hγ, ?_, h2⟩
  have h3 := tg_Nm_eq_conj hX ((C * D⁻¹)⁻¹ * δ * tg X (C * D⁻¹))
  rw [h2, tg_io, mul_assoc, eq_inv_mul_iff_mul_eq] at h3
  exact h3.symm

theorem commute_of_commute_elliptic_baseChange (hk : 1 ≤ k) {γ : GL (Fin k) K} (hγ : Irreducible γ.val.charpoly) {y z : G X k}
    (hy : Commute (io X γ) y) (hz : Commute (io X γ) z) : Commute y z :=
  Units.ext (commute_of_commute_irreducible_charpoly hk hγ hy.units_val hz.units_val).eq

theorem mem_twistedCentralizer_iff_of_isEllipticNormPair (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {δ : G X k} {γ : GL (Fin k) K} (h : IsEllipticNormPair X γ δ) (c) :
    c ∈ TwistedCentralizer₂ X δ ↔ ∃ e, Commute γ e ∧ io X e = c := by
  constructor
  · intro hc
    induction hc using Subgroup.closure_induction with
    | mem c hc =>
      have hc : c * δ = δ * tg X c := hc
      have h1 := norm_twistedConj hX c δ
      rw [mul_assoc, ← hc, inv_mul_cancel_left, h.2.2, mul_assoc, eq_inv_mul_iff_mul_eq] at h1
      rw [(commute_of_commute_elliptic_baseChange hk h.1 h1.symm h.2.1).eq] at hc
      obtain ⟨e, rfl⟩ := exists_baseChange_eq_of_twist_fixed hX (mul_left_cancel hc).symm
      refine ⟨e, Units.ext (matrixBaseChangeHom_injective (X := X) ?_), rfl⟩
      rw [← map_mul, ← map_mul] at h1
      exact (congrArg Units.val h1).symm
    | one => exact ⟨1, Commute.one_right _, map_one _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨a * b, ha.mul_right hb, map_mul _ _ _⟩
    | inv a _ ha =>
      obtain ⟨a, ha, rfl⟩ := ha
      exact ⟨a⁻¹, ha.inv_right, map_inv _ _⟩
  · rintro ⟨e, he, rfl⟩
    refine Subgroup.subset_closure ?_
    show _ = δ * tg X _
    rw [tg_io]
    exact (commute_of_commute_elliptic_baseChange hk h.1 (he.map (io X)) h.2.1).eq

theorem one_mem_of_twisted_intertwiners_mem (hX : X.IsValidConstantExtension) {δ δ' : G X k} {γ : GL (Fin k) K} (h : IsEllipticNormPair X γ δ) (h' : IsEllipticNormPair X γ δ')
    (W : Submodule X.kb (Matrix (Fin k) (Fin k) X.L))
    (hW : ∀ y, Commute (io X γ).val y → δ.val * MatrixTwistHom X y * (δ'⁻¹).val = y → y ∈ W) : 1 ∈ W := by
  let ps : Matrix (Fin k) (Fin k) X.L →+ Matrix (Fin k) (Fin k) X.L :=
    { toFun := fun y => δ.val * MatrixTwistHom X y * (δ'⁻¹).val
      map_zero' := by simp
      map_add' := fun a b => by rw [map_add, mul_add, add_mul] }
  have e : ∀ y, ps y = δ.val * MatrixTwistHom X y * (δ'⁻¹).val := fun _ => rfl
  have hs : ∀ (c : X.kb) v, ps (c • v) = c ^ Nat.card ka • ps v := fun c v => by
    rw [e, e, matrixTwistHom_smul hX, mul_smul_comm, smul_mul_assoc]
  have h1 : ∀ j y, Commute (io X γ).val y → Commute (io X γ).val (ps^[j] y) := fun j y hy => by
    induction j with
    | zero => exact hy
    | succ j ih =>
      rw [Function.iterate_succ_apply', e]
      have := ih.map (MatrixTwistHom X)
      rw [show MatrixTwistHom X (io X γ).val = (io X γ).val from matrixTwistHom_matrixBaseChangeHom _] at this
      exact (h.2.1.units_val.mul_right this).mul_right h'.2.1.inv_right.units_val
  have h2 : ∀ j y, ps^[j] y = (nm (tg X) j δ).val * (MatrixTwistHom X)^[j] y * ((nm (tg X) j δ')⁻¹).val := fun j => by
    induction j with
    | zero => simp [nm]
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply, ih, e, iterate_map_mul, iterate_map_mul, ← val_iterate_twist, ← val_iterate_twist, iterate_map_inv,
        twistedNorm_succ, twistedNorm_succ, _root_.mul_inv_rev, Function.iterate_succ_apply]
      simp only [Units.val_mul, mul_assoc]
  refine mem_of_sum_iterate_smul_mem ps hX hs W 1 fun d => ?_
  have h3 : Commute (io X γ).val (d • 1) := (Commute.one_right _).smul_right d
  refine hW _ (Commute.sum_right _ _ _ fun j _ => h1 j _ h3) (map_sum_iterate_of_periodic ps _ _ ?_)
  rw [h2, matrixTwistHom_iterate_degree hX, show nm _ _ δ = _ from h.2.2, show nm _ _ δ' = _ from h'.2.2, h3.eq, Units.mul_inv_cancel_right]

theorem twistedConj_of_isEllipticNormPair (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {δ δ' : G X k} {γ : GL (Fin k) K} (h : IsEllipticNormPair X γ δ) (h' : IsEllipticNormPair X γ δ') :
    ∃ u, Commute (io X γ) u ∧ δ' = u⁻¹ * δ * tg X u := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  by_contra hn
  refine one_ne_zero ((Submodule.mem_bot _).1 (one_mem_of_twisted_intertwiners_mem hX h h' ⊥ fun y hy ey => ?_))
  have := one_mem_of_twisted_intertwiners_mem hX h' h (LinearMap.ker (LinearMap.mulLeft X.kb y)) fun z hz ez => by
    show y * z = 0
    by_contra h0
    have h1 : δ.val * MatrixTwistHom X (y * z) = δ.val * (y * z) := by
      rw [Units.mul_inv_eq_iff_eq_mul] at ey ez
      rw [map_mul, ← mul_assoc, ey, mul_assoc, ez, ← mul_assoc]
      exact (commute_of_commute_irreducible_charpoly hk h.1 (hy.mul_right hz) h.2.1.units_val).eq
    obtain ⟨w, hw⟩ := exists_matrixBaseChangeHom_eq_of_fixed hX ((Units.mul_right_inj _).1 h1)
    have h2 : IsUnit (y * z) := hw ▸ (isUnit_of_commute_of_irreducible_charpoly hk h.1 (y := w) (matrixBaseChangeHom_injective (X := X) (by
      rw [map_mul, map_mul, hw]; exact (hy.mul_right hz).eq)) (by rintro rfl; exact h0 (by rw [← hw, map_zero]))).map _
    obtain ⟨u, rfl⟩ := isUnit_of_mul_isUnit_left h2
    refine hn ⟨u, Units.ext hy.eq, ?_⟩
    have : δ * tg X u * δ'⁻¹ = u := Units.ext ey
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.1 this, inv_mul_cancel_left]
  simpa using this

theorem norm_conjugacy_classes : E0 → TwistedClassNorms := fun _ _ _ _ _ _ _ _ _ _ _ hX hk δ =>
  ⟨exists_charpoly_norm_descends hX δ, fun _ hγ => ⟨exists_twistedConj_of_charpoly_norm_eq hX hk δ hγ, fun h => ⟨mem_twistedCentralizer_iff_of_isEllipticNormPair hX hk h, fun _ h' => twistedConj_of_isEllipticNormPair hX hk h h'⟩⟩⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
