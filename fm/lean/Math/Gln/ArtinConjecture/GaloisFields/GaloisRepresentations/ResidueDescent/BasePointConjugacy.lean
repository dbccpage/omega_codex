import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Family
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ResidualConjugacy
open ArtinSoluble ArtinSoluble.Main ArtinSoluble.Main.CrystallineBoundaryPoints
open R.Construct (mem_sup)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open ArtinGalois.Data (Cosets)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {Bz : Z.Base B.p} (M : G.Model Bz)

omit M in
theorem gal_le_subfieldGal : Gal Δ.d9.F ≤ Gal Δ.d2.kp :=
  Gal_anti ((R.Construct.field_le_largerField _).trans (le_sup_left.trans (R.Construct.base_le _)))

theorem toGQ_mem_gal_compositum (low : G.D.F = Δ.d9.F) {x : 𝔾 B.p} (h : x ∈ M.S.kF) : toAbsoluteGalois B.p x ∈ Gal (Δ.d2.k ⊔ Δ.d9.F) := by
  have hF : toAbsoluteGalois B.p x ∈ Gal Δ.d9.F := by
    have := (M.fits.F x).1 (Subgroup.mem_inf.1 h).1
    rw [low] at this; exact this
  have hE : toAbsoluteGalois B.p x ∈ Gal Δ.d2.E := by
    have := (M.fits.E x).1 (Subgroup.mem_inf.1 h).2
    rw [Δ.base.2.2.2.2] at this; exact this
  exact mem_sup.2 ⟨(R.Construct.mem_k (gal_le_subfieldGal (Δ := Δ) hF)).2 (R.Construct.quadChar_eq_one.2 hE), hF⟩

open Classical in
theorem induced_matrix_entries (low : G.D.F = Δ.d9.F) {A : Type} [CommRing A] (r : M.S.GkF →* Matrix (ZMod B.p) (ZMod B.p) A) {H : Fld}
    (h1 : Δ.d2.kp ≤ H) (h2 : H ≤ Δ.d2.k ⊔ Δ.d9.F)
    (b : GQ → A) (hb : ∀ x ∈ Gal (H ⊔ Δ.d6.M), ∀ y ∈ Gal (H ⊔ Δ.d6.M), b (x * y) = b x * b y)
    (hr : ∀ g : M.S.GkF, r g 0 0 = if M.S.rot g = 0 then b (toAbsoluteGalois B.p g) else 0) {s : Fin B.p → GQ} (hs : Cosets H (H ⊔ Δ.d6.M) s) :
    ∃ (P : Matrix (Fin B.p) (ZMod B.p) A) (Q : Matrix (ZMod B.p) (Fin B.p) A), P * Q = 1 ∧ ∀ (g : M.S.GkF) x y, (P * r g * Q) x y =
      if (s x)⁻¹ * toAbsoluteGalois B.p g * s y ∈ Gal (H ⊔ Δ.d6.M) then b ((s x)⁻¹ * toAbsoluteGalois B.p g * s y) else 0 := by
  have m := fun g : M.S.GkF => Gal_anti h2 (toGQ_mem_gal_compositum M low g.2)
  have rot : ∀ g : M.S.GkF, M.S.rot g = Δ.d6.c (toAbsoluteGalois B.p g) := fun g => by
    rw [M.fits.rot _ (Subgroup.mem_inf.1 g.2).1, G.initialFamilyOf.2.2.1]
  have mM : ∀ {g}, g ∈ Gal H → (g ∈ Gal (H ⊔ Δ.d6.M) ↔ Δ.d6.c g = 0) := fun h =>
    mem_sup.trans ((and_iff_right h).trans ((Δ.d6.hM _).trans (and_iff_right (Gal_anti h1 h))))
  refine exists_conj r ((toAbsoluteGalois B.p).toMonoidHom.comp (Subgroup.subtype _)) _ b hb 0
    (fun g => (hr g).trans (if_congr (by rw [rot]; exact (mM (m g)).symm) rfl rfl)) s hs.2.1 fun x => ?_
  obtain ⟨t, ht, e⟩ := M.S.rot_surj (Δ.d6.c (s x))
  lift t to M.S.GkF using M.S.K_le_kF (M.S.Kω_le_K ht)
  have k := Δ.d6.cocyc _ (Gal_anti h1 (inv_mem (m t)))
  refine ⟨t, _, (mM (mul_mem (inv_mem (m t)) (hs.1 x))).2 ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [k _ (Gal_anti h1 (hs.1 x)), ← e, rot, ← k _ (Gal_anti h1 (m t)), inv_mul_cancel]
  exact (mM (one_mem _)).1 (one_mem _)

theorem toQ_psi_eq_entry (g : M.S.GkF) (h : M.S.rot g = 0) : toQ M (M.Y.ψ 0 g) = (Δ.d8.ψ (toAbsoluteGalois B.p g)).val 0 0 := by
  have hF := (Subgroup.mem_inf.1 g.2).1
  have hE := (Subgroup.mem_inf.1 g.2).2
  have m : toAbsoluteGalois B.p g ∈ Gal (G.D.kF ⊔ G.A.M) := mem_sup.2 ⟨mem_sup.2 ⟨(M.fits.E _).1 hE, (M.fits.F _).1 hF⟩,
    (G.A.hM _).2 ⟨(M.fits.F _).1 hF, (M.fits.rot _ hF).symm.trans h⟩⟩
  have e : toQ M (M.Y.ψ 0 g) = (G.A.ψ (toAbsoluteGalois B.p g)).val 0 0 :=
    congrArg Subtype.val ((M.ψ g g.2 h).trans (dif_pos (G.seed.2.2.1 _ m)))
  exact G.initialFamilyOf.1 ▸ e

theorem seed_conj_over_kF (low : G.D.F = Δ.d9.F) : ∃ (P : Matrix (Fin B.p) (ZMod B.p) (PadicHodge.Qp B.p)) (Q : Matrix (ZMod B.p) (Fin B.p) (PadicHodge.Qp B.p)),
    P * Q = 1 ∧ Q * P = 1 ∧
    ∀ g : M.S.GkF, (Δ.d8.r0 (toAbsoluteGalois B.p g)).val = P * (M.Y.seed.map (toQ M)) g * Q := by
  obtain ⟨P, Q, pq, h⟩ := induced_matrix_entries M low (M.Y.seed.map (toQ M)) (H := Δ.d7.kk)
    ((R.Construct.field_le_largerField _).trans le_sup_right) (sup_le_sup_left (le_sup_left.trans (R.Construct.base_le Δ.d9)) _) (fun g => (Δ.d8.ψ g).val 0 0)
    (fun x hx y hy => by simp [Δ.d8.hψ.1.1 x hx y hy, Matrix.mul_apply]) (fun g => by
      change toQ M (if 0 = M.S.act g 0 then (M.Y.ψ 0 g).val else 0) = _
      by_cases k : M.S.rot g = 0
      exacts [by simp [R.Setting.act, k, toQ_psi_eq_entry M g k], by simp [R.Setting.act, k, Ne.symm k]]) Δ.d8.cos
  generalize M.Y.seed.map (toQ M) = r at h ⊢
  have qp := (Matrix.mul_eq_one_comm_of_equiv (ZMod.finEquiv B.p).toEquiv).1 pq
  refine ⟨P, Q, pq, qp, fun g => ?_⟩
  have u : IsUnit (P * r g * Q) := .of_mul_eq_one (P * r g⁻¹ * Q) (by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Q P, qp, Matrix.mul_one, Matrix.mul_assoc P, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, pq])
  have k : ∀ (A : Matrix (Fin B.p) (Fin B.p) (PadicHodge.Qp B.p)) {_ : Decidable (IsUnit A)}, P * r g * Q = A →
      (if h : IsUnit A then h.unit else 1).val = P * r g * Q := by rintro _ _ rfl; rw [dif_pos u]; rfl
  exact k _ (Matrix.ext (h g))

end ArtinGaloisProofs.ResidualConjugacy
