import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.InitialFormSlopes
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct NumberField
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum LieOverSamePlace)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : R.Setting p} {Bz : Z.Base p} {g r : GQ} {v w : QPlace}

theorem samePl_mono {k L : Fld} (l : k ≤ L) (v w : QPlace) (h : LieOverSamePlace L v.ideal w.ideal) : LieOverSamePlace k v.ideal w.ideal :=
  samePl_iff.2 ((samePl_iff.1 h).imp fun _ h => ⟨Gal_anti l h.1, h.2⟩)

theorem Hyp.samePl (h : Hyp d10 S Bz g) (hF : LieOverSamePlace d9.F w.ideal (Bz.inducedPlace g).ideal) (hw : LieOverSamePlace d7.kk w.ideal d7.fv) :
    LieOverSamePlace d7.kk (Bz.inducedPlace g).ideal d7.fv := by
  have l : d2.E ≤ d2.k := le_sup_left.trans le_sup_left
  obtain ⟨s, hs, es⟩ := (samePl_iff (w := w) (v := Bz.inducedPlace g)).1 ((samePl_mono (l.trans le_sup_left) w ⟨_, d7.hfv.1.1⟩ hw).trans
    ((samePl_mono l ⟨_, d7.hfv.1.1⟩ ⟨_, d3.o0.1⟩ d7.hfv.2).trans (d3.e0.trans h.place.symm)))
  obtain ⟨t, ht, et⟩ := samePl_iff.1 hF
  have o := isOver (Bz.char_inducedPlace g)
  have := (mem_sup.1 (mem_Gal.2 (d3.split _ o.1 o.2 (s⁻¹ * t) ((Bz.inducedPlace g).D_eq.le
    (QPlace.mem_D.2 (by rw [mul_smul, et, ← es, inv_smul_smul]))) 1))).1
  rw [mul_mem_cancel_left (inv_mem hs)] at this
  exact ((samePl_iff (A := d7.kk)).2 ⟨t, mem_sup.2 ⟨(mem_k (h.inOmega.gal_le_gal_subfield ht)).2 (quadChar_eq_one.2 this),
    Gal_anti h.inOmega.kkp_le_field ht⟩, et⟩).symm.trans hw

theorem Hyp.exists_data (h : Hyp d10 S Bz g) (hr : IsReg d10 r) (c6 : d6.Claims) (sp : d8.Spread) (Y : D.Fam (h.fields hr))
    (seed : ∃ (A : Matrix (Fin p) (ZMod p) (PadicHodge.Qp p)) (B : Matrix (ZMod p) (Fin p) (PadicHodge.Qp p)), A * B = 1 ∧ B * A = 1 ∧
      ∀ x : S.GK, (d8.r0 (toAbsoluteGalois p x)).val = A * Y.ρ.map (IsLocalization.lift Y.extends_seed) x * B)
    (det : ∀ x : S.GK, ↑x ∈ (Bz.place g).I → (Y.ρ x).det = 1) (τ) (N : ℤ) :
    ∃ (X : D.Data (h.fields hr)) (C : D.Local.Crit (h.fields hr)), X.toFam = Y ∧ (∀ τ, X.vert.k τ = d3.b * d4.κ) ∧ X.τ₁ = τ ∧
      X.χ₀ = C.χ.toMonoidHom ∧ ∀ x ∈ S.E.E, (D.Local.IsEmb (h.fields hr) τ x → C.wt x = -X.vert.k τ) ∧
        (¬ D.Local.IsEmb (h.fields hr) τ x → C.wt x = N) := by
  obtain ⟨V, hH, hk, mat, tors, up⟩ := h.exists_seed c6 sp
  obtain ⟨C, wt, hC⟩ := D.Local.exists_critical (h.fields hr) τ (V.k τ) N
  obtain ⟨A, B, ab, ba, e⟩ := seed
  have eH : V.H = (h.fields hr).low.H 1 := hH.trans <| Subgroup.ext fun s => by
    change Bz.dec g s ∈ S.K ↔ 1 * Bz.dec g s * 1⁻¹ ∈ S.K ⊓ S.F
    rw [one_mul, inv_one, mul_one]; exact ⟨fun k => ⟨k, S.K_le_F k⟩, And.left⟩
  refine ⟨{
    toFam := Y, vert := V, vert_H := eH, vert_eq := ⟨B, A, ba, ab, fun s hs => ?_⟩, vert_tors := fun i _ => tors i, vert_up := up
    vert_all := fun γ hγ => ?_
    det_const := fun x hx => ⟨1, by rw [det x hx, map_one, map_one]⟩
    τ₁ := τ, χ₀ := C.χ.toMonoidHom, χ₀_wt := wt _
    χ₀_eq := ⟨C.k, fun i x => C.l i x, C.ξ, fun i => (C.anti i).isCoord _, fun _ => rfl⟩ }, C, rfl, hk, rfl, rfl, hC⟩
  · rw [← mat s hs, D.Fam.rep, dif_pos Y.extends_seed, D.Local.loc_eq _ (eH.le hs)]
    exact (e ⟨_, (eH.le hs).1⟩).symm.trans (by simp)
  obtain ⟨g', h', eg⟩ : ∃ g', Hyp d10 S Bz g' ∧ ∀ s, toAbsoluteGalois p (γ * Bz.dec g s * γ⁻¹) = Bz.loc g' s :=
    ⟨g * (toAbsoluteGalois p γ)⁻¹, { h with place := (samePl_mul (inv_mem (h.mem_E.1 ((h.fields hr).𝔨_le hγ)))).trans h.place },
      fun s => by simp [Bz.loc_mul_left]⟩
  have le : (h.fields hr).low.H γ ≤ Bz.locSub g' S.K := fun s hs => by
    rw [Bz.mem_locSub, h.mem_K, Bz.toAbsoluteGalois_decomposition_eq_local, ← eg]; exact h.mem_K.1 hs.1
  have j : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  have ch := fun a => P.Slope.isChar (h'.crys a).1
  refine ⟨((Pi.basisFun _ _).map (Matrix.toLin'OfInv ab ba)).reindex j, fun i => P.Slope.chr (vertex d8 Bz g' (j.symm i)),
    fun i => ⟨fun a ha b hb => (ch _).1 a (le ha) b (le hb), (ch _).2.mono le⟩, fun s hs i => ?_, fun i s τ _ =>
    (Int.le.dest ((le_of_abs_le ((h'.weights s).2.1 (j.symm i))).trans (hk τ).ge)).imp fun m hm => ?_⟩
  · have : Y.rep _ Y.x₀.toRingHom ((h.fields hr).low.loc γ s) * B = B * (d8.r0 (Bz.loc g' s)).val := by
      rw [D.Fam.rep, dif_pos Y.extends_seed, D.Local.loc_eq _ hs, ← eg, e ⟨γ * Bz.dec g s * γ⁻¹, hs.1⟩]
      simp only [← Matrix.mul_assoc, ba, Matrix.one_mul]; rfl
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, show ⇑(Matrix.toLin'OfInv ab ba) = B.mulVec from rfl, Matrix.mulVec_mulVec,
      this, h'.r0_eq c6 (le hs)]
    ext k; simp [mul_comm]
  · simpa [← hm] using P.weight_eq_neg_of_hodgeTateWeight (Bz.isOpen_locSub g' S.K) (ch _) (fun s _ => (P.Slope.val_chr s).symm) (h'.hasHodgeTate_vertex c6 (j.symm i) s)

end ArtinSoluble.Main.BoundaryDataConstruction
