import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Places
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.SumChart
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Cube.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Basic

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R
open Bundle Setting Layer Charts

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {O O₀ : Type} [CommRing O] [CommRing O₀]
variable {L B : D.Layer} {Q Q' : Finset D.Probe}

namespace Layers

theorem splits_of_le (h : L.Splits Q') (hle : L ≤ B) (hQ : Q ⊆ Q') : B.Splits Q :=
  ⟨fun q hq q' hq' => h.1 q (hQ hq) q' (hQ hq'), fun q hq _ hg => hle (h.2 q (hQ hq) hg)⟩

theorem safe_inf (h : L.Safe) (hB : B.IsAnticyclotomic₂) : (L ⊓ B).Safe := by
  have F : ∀ {g}, g ∈ D.Kω → g ∈ D.F := fun h => D.K_le_F (D.Kω_le_K h)
  have rot : ∀ a, ∃ l ∈ (L ⊓ B).U, D.rot l = a ∧ eps p l = 1 := fun a => by
    obtain ⟨g, hg, e⟩ := D.rot_surj (-a / 2)
    obtain ⟨l, hl, e1, -⟩ := h g hg
    have k := L.le_Kω hl
    have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two)
    have i := D.rot_mul_Kω k (F (inv_mem k))
    rw [mul_inv_cancel, D.rot_one] at i
    refine ⟨D.σ * l * D.σ⁻¹ * l⁻¹, ⟨L.U.mul_mem (L.conj_mem _ (D.setting_le_conjugationFixedField D.σ_mem_K) l hl) (inv_mem hl),
      hB.abelian _ D.σ_mem_K _ (L.le_K hl)⟩, ?_, by simp⟩
    rw [D.rot_mul_Kω (D.conj_mem_Kω (D.K_le_F D.σ_mem_K) k) (F (inv_mem k)), D.rot_conj (D.K_le_F D.σ_mem_K) k]
    have := (eq_div_iff h2).1 (e1.trans e)
    simp; linear_combination -this - i
  intro g hg
  obtain ⟨l, hl, -, e⟩ := h g hg
  obtain ⟨n, hn⟩ := Cube.layer_pow B
  obtain ⟨k, hk⟩ := D.p_odd.pow (n := n)
  obtain ⟨x, hx, ex⟩ : ∃ x ∈ (L ⊓ B).U, eps p x = eps p l := by
    have a : l ^ p ^ n ∈ (L ⊓ B).U := ⟨L.U.pow_mem hl _, hn l (L.le_Kω hl)⟩
    have b : D.c * l * D.c⁻¹ * l ∈ (L ⊓ B).U :=
      ⟨L.U.mul_mem (L.conj_mem _ D.conjugation_mem_conjugationFixedField l hl) hl, hB.inverts l (L.le_Kω hl)⟩
    refine ⟨_, mul_mem a (inv_mem (pow_mem b k)), ?_⟩
    simp only [map_mul, map_pow, map_inv, hk, mul_inv_cancel_comm, pow_succ, pow_mul]
    rw [sq, mul_inv_cancel_comm]
  obtain ⟨y, hy, y1, y2⟩ := rot (D.rot g - D.rot x)
  exact ⟨x * y, mul_mem hx hy, by rw [D.rot_mul_Kω (L.le_Kω hx.1) (F (L.le_Kω hy.1)), y1]; ring,
    by simp [ex, y2, e]⟩

def Above (J : Finset (B.Places Q)) (q : D.Probe) (g : D.GK) : Prop := ∃ h : q ∈ Q, (⟨q, h⟩, B.toGal g) ∈ J

def coords (J : Finset (B.Places Q)) : D.Probe ⊕ D.Probe → D.GK → Prop :=
  Sum.elim (fun q g => ¬ Above J q g) (Above J)

theorem shape_coords (J : Finset (B.Places Q)) : Shape B.sub Q (coords J) := by
  refine ⟨?_, fun q hq g h => hq h.1, fun q hq g h => hq h.1⟩
  rintro (q | q) g b hb <;> simp [coords, Above, (B.toGal_eq_one).2 hb]

def incl (L : D.Layer) (h : Q ⊆ Q') : L.Places Q ↪ L.Places Q' :=
  ⟨fun a => (⟨a.1, h a.1.2⟩, a.2), fun a b e => by simpa [Prod.ext_iff] using e⟩

theorem chartAt (S : SafeModules D O₀) (f : O →+* O₀) (J : Finset (B.Places Q)) (hle : L ≤ B) (hQ : Q ⊆ Q')
    (hL : L.Safe) (hs : L.Splits Q') {I : Finset (L.Places Q)} (hI : ∀ a, a ∈ I ↔ (a.1, res hle a.2) ∈ J)
    (A : Matrix (L.Places Q') (L.Places Q') O) (h' : S.mod L Q' = graph (I.map (incl L hQ)) (A.map f))
    (h : S.mod L Q = graph I ((A.map f).submatrix (incl L hQ) (incl L hQ))) :
    S.family.ChartAt f L Q Q' (coords J) := by
  have hJ : ∀ (q : Q') g, (q, L.toGal g) ∈ I.map (incl L hQ) ↔ Above J q g := fun q g => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨⟨a, b⟩, ha, e⟩
      obtain ⟨rfl, e'⟩ := Prod.mk.inj e
      obtain rfl : b = _ := e'
      exact ⟨a.2, (hI _).1 ha⟩
    · rintro ⟨h, e⟩
      exact ⟨(⟨q, h⟩, L.toGal g), (hI _).2 e, rfl⟩
  have surj : ∀ v : D.Probe ⊕ D.Probe → D.GK → O, IsFn L.sub (Q'.disjSum Q') v →
      ∃ w, Bundle.push f w ∈ S.family.mod L Q' ∧ ∀ i g, coords J i g → w i g = v i g := fun v hv => by
    have e := frame_mulVec_comp_chartCoordinate (I.map (incl L hQ)) A (L.toFin Q' v ∘ sel (I.map (incl L hQ)))
    refine ⟨_, S.push_ofFin_mem f hL hs (h'.ge (map_mem_graph f
      (frame_mulVec_mem _ A (L.toFin Q' v ∘ sel (I.map (incl L hQ)))))), fun i g z => ?_⟩
    conv_rhs => rw [← ofFin_toFin hv]
    rcases i with q | q <;> refine dite_congr rfl (fun hq => ?_) fun _ => rfl
    · rw [← show sel (I.map (incl L hQ)) (⟨q, hq⟩, L.toGal g) = .inl _ from if_neg ((hJ ⟨q, hq⟩ g).not.2 z)]
      exact congrFun e _
    · rw [← show sel (I.map (incl L hQ)) (⟨q, hq⟩, L.toGal g) = .inr _ from if_pos ((hJ ⟨q, hq⟩ g).2 z)]
      exact congrFun e _
  refine ⟨fun w hw z => eq_zero_of_toFin hw.1 ?_, surj, fun v hv => ?_⟩
  · have : L.toFin Q' w ∘ sel (I.map (incl L hQ)) = 0 := funext fun a => by
      have := hJ a.1 (L.lift a.2)
      rw [toGal_lift] at this
      simp only [Function.comp, sel]
      split_ifs with ha
      · exact z (.inr _) _ (this.1 ha)
      · exact z (.inl _) _ (this.not.1 ha)
    rw [eq_frame_mulVec (h'.le hw.2.1), this, Matrix.mulVec_zero]
  · obtain ⟨w, w1, w2⟩ := surj v (hv.mono le_rfl (Finset.disjSum_mono hQ hQ))
    refine ⟨w, w1, (S.mem_family hL (splits_of_le hs le_rfl hQ)).2 ⟨w1.1.cut, ?_⟩, w2⟩
    have H := mem_graph'.1 (h'.le w1.2.1)
    have e1 : ∀ a, L.toFin Q (cut (Q.disjSum Q) (Bundle.push f w)) (sel I a) =
        L.toFin Q' (Bundle.push f w) (sel (I.map (incl L hQ)) (incl L hQ a)) := fun a => by
      simp only [sel, Finset.mem_map']
      split_ifs <;> exact cut_of_mem (by simp [coordOf]) _
    have e2 : ∀ a, L.toFin Q (cut (Q.disjSum Q) (Bundle.push f w)) (complementCoordinate I a) =
        L.toFin Q' (Bundle.push f w) (complementCoordinate (I.map (incl L hQ)) (incl L hQ a)) := fun a => by
      simp only [complementCoordinate, Finset.mem_map']
      split_ifs <;> exact cut_of_mem (by simp [coordOf]) _
    rw [h, mem_graph']
    intro a
    rw [e2, H]
    refine (Fintype.sum_of_injective _ (incl L hQ).injective _ _ (fun b hb => ?_) fun b => by rw [e1]; rfl).symm
    have hq : b.1.1 ∉ Q := fun hq => hb ⟨(⟨_, hq⟩, b.2), rfl⟩
    rw [sel, if_neg fun x => hb ((Finset.mem_map.1 x).imp fun _ => And.right), toFin_inl, push_apply,
      w2 _ _ ((shape_coords J).inl _ hq _), hv.supp _ (by simpa), map_zero, mul_zero]

theorem rank_le (S S' : SafeModules D O₀) :
    Module.rank O₀ ((S.family.sum S'.family).mod L Q) ≤ Module.rank O₀ ↥(S.mod L Q ⊔ S'.mod L Q) := by
  let φ : (D.Probe ⊕ D.Probe → D.GK → O₀) →ₗ[O₀] (L.Places Q ⊕ L.Places Q → O₀) :=
    ⟨⟨L.toFin Q, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h : ∀ v ∈ (S.family.sum S'.family).mod L Q, φ v ∈ S.mod L Q ⊔ S'.mod L Q := fun v hv => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    exact Submodule.add_mem_sup ha.2.1 hb.2.1
  exact LinearMap.rank_le_of_injective (φ.restrict h) ((injective_iff_map_eq_zero _).2 fun v e =>
    Subtype.ext (eq_zero_of_toFin ((S.family.sum S'.family).isFn _ v.2) (congrArg Subtype.val e)))

theorem card_add_r (L : D.Layer) (Q : Finset D.Probe) :
    Fintype.card (L.Places Q) + L.r = (Q.card + p * (D.K : Subgroup (𝔾 p)).relIndex D.E.E) * L.sub.index := by
  have e : Fintype.card L.Gal = L.sub.index := Fintype.card_eq_nat_card
  have e' : L.sub.index = (L.U : Subgroup (𝔾 p)).relIndex D.K := rfl
  rw [Fintype.card_prod, Fintype.card_coe, e, Layer.r,
    ← Subgroup.relIndex_mul_relIndex (L.U : Subgroup (𝔾 p)) D.K D.E.E L.le_K D.K_le_E, e']
  ring

theorem exists_dual {k ι κ : Type} [Field k] [Fintype ι] [DecidableEq ι] [Fintype κ] (π : O →+* k)
    [IsLocalHom π] (Y : Submodule O (κ → O)) (x : ι → κ → O) (hx : ∀ j, x j ∈ Y)
    (li : LinearIndependent k fun j => π ∘ x j) :
    ∃ (a : ι → κ) (y : ι → κ → O), (∀ j, y j ∈ Y) ∧ ∀ j i, y j (a i) = if j = i then 1 else 0 := by
  let M : Matrix ι κ k := .of fun j c => π (x j c)
  have top : Submodule.span k (Set.range M.col) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank_eq_finrank_span_cols, LinearIndependent.rank_matrix (M := M) li]; simp)
  obtain ⟨β, b, -, b1, b2⟩ := exists_linearIndependent' k M.col
  let e : ι ≃ β := (Pi.basisFun k ι).indexEquiv (Module.Basis.mk b2 (b1.trans top).ge)
  let N : Matrix ι ι O := .of fun j i => x j (b (e i))
  have : IsUnit (N.map π) := Matrix.linearIndependent_cols_iff_isUnit.1 (b2.comp e e.injective)
  have hN : IsUnit N.det := IsUnit.of_map π _ (by rw [π.map_det]; exact (Matrix.isUnit_iff_isUnit_det _).1 this)
  refine ⟨b ∘ e, fun j => ∑ l, N⁻¹ j l • x l, fun j => sum_mem fun l _ => Y.smul_mem _ (hx l), fun j i => ?_⟩
  rw [← Matrix.one_apply, ← N.nonsing_inv_mul hN]
  exact Finset.sum_apply _ _ _

end Layers
end ArtinSoluble.R
