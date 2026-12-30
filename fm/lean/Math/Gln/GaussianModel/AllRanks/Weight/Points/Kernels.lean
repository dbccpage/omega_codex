import Gln.GaussianModel.AllRanks.Weight.Points.Basic

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Filter Topology Lin.Sub
open Maass (HaarGroup Profile)

variable {E : Type} [VField E] {G : HaarGroup} {F : FunField (lin E) G}

theorem rksQuot_layer {K Y : (lin E).Sub Unit} {e a : E} (h : 0 ≤ v e) (i : e * e = e) (l : K ≤ ran e) (o : (K, e) ⫫ (Y, a)) (s : ℝ) :
    rksQuot s (K ⊔ Y ⊓ ran e) (e * a) = exc (ran e) K * rksQuot s Y a := by
  obtain ⟨p, P, b⟩ := exists_projAlong_apart (prod_apart.1 o).1
  replace o := prod_apart.1 (b.prod (prod_apart.1 o).2).symm
  obtain ⟨q, Q, c⟩ := exists_projAlong_apart o.1
  obtain ⟨qp, qe⟩ := apart_prod.1 c
  obtain ⟨ap, ae⟩ := apart_prod.1 o.2
  have k : e * (1 - p) = 1 - p := (ran_le_idem i).1 (P.ker.trans_le l)
  have j : p * e * (p * e) = p * e := by
    rw [show p * e * (p * e) = p * (e * e) - p * (e * (1 - p)) * e by noncomm_ring, k, i]; simp [mul_sub, P.idem]
  have m : p * e * (q * a) = p * q * (e * a) := by rw [mul_assoc, ← mul_assoc e, ← qe.commute.eq]; simp only [mul_assoc]
  rw [← P.rank_mul, Q.rksQuot, ← rks_idem_mul (by apart) j (v_mul_nonneg P.int h)]
  refine le_antisymm ?_ (by rw [m, ← (P.mul Q qp.commute.symm).rksQuot]; exact rksQuot_anti (sup_le_sup_left inf_le_left _) ..)
  nth_rw 1 [show e * a = p * e * (q * a) + ((1 - p) * (e * q * a) + e * (1 - q) * a) by noncomm_ring]
  grw [rksQuot_add_of_le, rksQuot_le_rks]
  refine ran_add_le (le_sup_of_le_left ((ran_mul_le ..).trans P.ker.le)) (le_sup_of_le_right ((ran_mul_le ..).trans ?_))
  rw [ran_mul (by apart), Q.ker, inf_comm]

namespace FunField

theorem exists_test {S : Set (Maass.Frame F.K G F.P)} (mem : S ⊆ F.var.frames)
    (wide : ∀ w, ∀ R : Set Site, R.Countable → ∃ T ∈ S, T.width = w ∧ Disjoint T.sites R) (s : ℝ) (A : F.K.Sub Unit) (a : E) {ε : ℝ} (p : 0 < ε) :
    ∃ T ∈ S, ∃ (α : Profile G) (c b : E) (u : ℝ), ∀ (L : Type) [VField L] (x : F.VPoint L),
      |lenQuot s (x.pt A) (x.hom a) - lenQuot s (ran (x.hom c) ⊔ x.K T α) (x.hom b) / u| ≤ |s| * (2 * ε) := by
  obtain ⟨B, b, d⟩ := F.var.exists_subbundle_dist_lt₃ (F.field A) p
  obtain ⟨W, h⟩ := F.var.dist_Γ_val b p
  obtain ⟨α, h, q⟩ := (h.and Maass.thin_mass_pos).exists
  obtain ⟨R, n, o⟩ := exists_lies (B, a)
  obtain ⟨ob, oa⟩ := lies_prod.1 o
  obtain ⟨T, t, w, r⟩ := wide (max W α.mass) R n
  have m := mem t
  have l : α.mass ≤ T.width := by simp [w]
  have off : On T.sitesᶜ B := On.compl ob r
  replace h := h T m (by simp [w]) off F.var.pt
  obtain ⟨c, ec⟩ := ran_surjective (F.down (F.var.Γ T B))
  obtain ⟨e, ⟨ve, i, ee⟩, oe⟩ : ∃ e, (0 ≤ v e ∧ e * e = e ∧ ran e = F.down (T.K 0)) ∧ Lies Rᶜ e := by
    obtain ⟨e, ve, i, ee⟩ := exists_int_idem (F.down (T.K 0))
    have : On Rᶜ (F.down (T.K 0)) := F.emb.on_iff.1 (by rw [F.emb_down (F.var.const_K_zero m)]; exact On.compl (T.on_K 0) r.symm)
    obtain ⟨g, f, l⟩ := (Grand.on_iff_lies.1 this).exists_copy n (Nominal.lies e)
    exact ⟨g • e, ⟨by simpa, by rw [← smul_mul', i], by rw [← smul_ran, ee, f]⟩, l⟩
  refine ⟨T, t, α, c, e * a, T.unit * α.mass, fun L _ x => ?_⟩
  have xc : x.pt (F.var.Γ T B) = ran (x.hom c) := by rw [x.pt_const (F.var.const_Γ T B), ← ec]; simp
  have xe : x.pt (T.K 0) = ran (x.hom e) := by rw [x.pt_const (F.var.const_K_zero m), ← ee]; simp
  have sum : x.pt (F.var.Γ T B ⊔ T.K (α.about F.var.pt)) = ran (x.hom c) ⊔ x.K T α := xc ▸ x.pt.map_sup_of_rk (by
    have := (Maass.Values.counts_pt F.var m ⟨b.1, off⟩ α).trans (F.var.excess_sections_point_eq m ⟨b.1, off⟩ x.extends α).symm
    simpa [exc, x.pt_const (F.var.const_Γ T B)] using this.le)
  have mark : x.pt (T.mark (α.about F.var.pt) B) = x.K T α ⊔ x.pt B ⊓ ran (x.hom e) := by
    rw [Maass.Frame.mark, x.pt.map_layer_pow (On.indep ob (T.on_K 0) r.symm) (On.indep ob (T.on_K _) r.symm) (T.K_le _)]; simp [xe, VPoint.K]
  have len : lenQuot s (x.K T α ⊔ x.pt B ⊓ ran (x.hom e)) (x.hom (e * a)) = T.unit * α.mass * lenQuot s (x.pt B) (x.hom a) := by
    have u : exc (ran (x.hom e)) (x.K T α) = T.unit * α.mass := by
      rw [← xe, exc, sup_of_le_left (x.K_le α)]; simp [x.rk_K, T.rk_K, l, q.le.trans l]; ring
    have := rksQuot_layer (by simpa) (by rw [← map_mul, i]) ((x.K_le α).trans xe.le) <| Lies.apart
      (lies_prod.2 ⟨Grand.on_iff_lies.1 (On.compl (x.on_K α) r.symm), x.hom.toNHom.lies oe⟩)
      (lies_prod.2 ⟨Grand.on_iff_lies.1 (x.pt.on ob), show Lies R (x.hom a) from x.hom.toNHom.lies oa⟩) disjoint_compl_left
    simp only [lenQuot, map_mul, this, u, MeasureTheory.integral_const_mul]
  replace h := (x.pt.dist_le ..).trans h
  rw [F.var.val_pt b.1, pow_unit, sum, mark] at h
  have u := mul_pos T.unit_pos q
  grw [abs_sub_le _ (lenQuot s (x.pt B) (x.hom a)), abs_lenQuot_sub_le, x.pt.dist_le, d, sub_div' u.ne', mul_comm _ (T.unit * _), ← len, abs_div,
    abs_lenQuot_sub_le, dist_comm, h, abs_of_pos u]
  field_simp [T.unit_pos.ne']; linarith

end FunField

end Grand
