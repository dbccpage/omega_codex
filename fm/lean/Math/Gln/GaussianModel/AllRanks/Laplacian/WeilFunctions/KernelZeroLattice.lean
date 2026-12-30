import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.CellContact
import Gln.GaussianModel.AllRanks.Weight.Points.Kernels
import Gln.GaussianModel.AllRanks.Weight.Sections.Cells

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology FunField Pointwise Laplace
open Maass (HaarGroup Profile)

variable {E E' : Type} [VField E] [VField E'] {G : HaarGroup} {F : FunField (lin E) G} {a : 𝒪 E}

theorem Laplace.dvd_of_idem {e : 𝒪 E} (i : (e : E) * e = e) (l : ran (a : E) ≤ ran (e : E)) : e ∣ a := ⟨a, 𝒪.ext ((ran_le_idem i).1 l).symm⟩

theorem Laplace.exists_idem_pair {X N : (lin E).Sub Unit} {Y K : (lin E').Sub Unit} (φ : E →ᵥ E') (h : (X, Y) ⫫ (N, K)) :
    ∃ f e : E, (0 ≤ v f ∧ f * f = f ∧ ran f = X) ∧ (0 ≤ v e ∧ e * e = e ∧ ran e = N) ∧ e ⫫ f ∧ (K, φ e) ⫫ (Y, φ f) := by
  simp only [prod_apart, apart_prod] at h
  obtain ⟨f, p, a⟩ := exists_int_idem_apart (show X ⫫ (N, K) by simp only [apart_prod, h, and_self])
  obtain ⟨a, b⟩ := apart_prod.1 a
  obtain ⟨e, q, c⟩ := exists_int_idem_apart (apart_prod.2 ⟨a.symm, (show Y ⫫ N by simp only [h]).symm⟩)
  obtain ⟨c, d⟩ := apart_prod.1 c
  have : Y ⫫ K := by simp only [h]
  exact ⟨f, e, p, q, c, by apart⟩

namespace FunField.System
variable (S : F.System)

def Full (a : 𝒪 E) : Prop := ∀ δ > 0, ∃ D, S.Zeros (ran (a : E)) (S.deg - δ) D

theorem ontoAt_iff_sup (n : ran (a : E) ≤ S.N) (y : F.VPoint E') : S.OntoAt a y.space ↔ y.pt (F.emb (ran (a : E))) ⊔ y.pt S.B = y.pt (F.emb S.N) := by
  rw [ontoAt_iff, ← S.exc_linEmb_pt_eq_unit y, exc, excess_of_ge₂ (S.pt_le y), sub_left_inj, y.pt_emb, y.pt_emb]
  exact ⟨fun e => (sup_le ((Emb.le_iff _).2 n) (S.pt_le y)).eq_of_not_lt fun l => (rk_strictMono l).ne e, congrArg rk⟩

theorem tail_sat_le {S₁ S₂ : F.System} {R R' Y} (j : Disjoint R R') (B : S.B ≤ (S₁.B ⊔ S₂.B) ⊓ F.emb S₂.N) (u : S.unit = S₁.unit * S₂.unit)
    (o₁ : On R S₁.B) (o₂ : On R' S₂.B) (o : On R (ran (a : E))) (o' : On R' S₂.N) (l : ran (a : E) ⊓ S₂.N ≤ Y) (s x) :
    S.tail (sat Y) s x ≤ S₁.tail a s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have l₁ := Grand.on_iff_lies.1 (y.pt.on o₁)
  have l₂ := Grand.on_iff_lies.1 (y.pt.on (On.mono o₂ j.subset_compl_left))
  have ap : (ran (a : E), y.pt S₁.B) ⫫ (S₂.N, y.pt S₂.B) :=
    ⟨R, lies_prod.2 ⟨Grand.on_iff_lies.1 o, l₁⟩, lies_prod.2 ⟨Grand.on_iff_lies.1 (On.mono o' j.subset_compl_left), l₂⟩⟩
  obtain ⟨f, e, ⟨vf, idf, rf⟩, ⟨ve, ide, re⟩, ef, ap⟩ := exists_idem_pair y.hom ap
  refine (S.tail_le_of_dvd _ (b := .mk e ve * .mk f vf) (dvd_of_idem (sat_idem Y) ?_)).trans
    (le_trans ?_ (S₁.tail_le_of_dvd _ (a := .mk f vf) (dvd_of_idem idf rf.ge)))
  · rwa [ran_sat, 𝒪.coe_mul, 𝒪.coe_mk, 𝒪.coe_mk, ran_mul ef, re, rf, inf_comm]
  have r : ran (y.hom e) = linEmb y.hom.toOpHom S₂.N := by rw [← re, linEmb_ran]; rfl
  have k := rksQuot_layer (K := y.pt S₂.B) (Y := y.pt S₁.B) (e := y.hom e) (a := y.hom f) (by simpa) (by rw [← map_mul, ide]) (r ▸ S₂.pt_le y) ap s
  rw [r, S₂.exc_linEmb_pt_eq_unit, ← sup_inf_assoc_of_le _ (S₂.pt_le y), sup_comm, ← y.pt.map_sup_of_indep (by sites), ← y.pt_emb] at k
  have := k ▸ rksQuot_anti (le_inf (y.pt.mono (B.trans inf_le_left)) (y.pt.mono (B.trans inf_le_right))) s (y.hom e * y.hom f)
  rw [tail_space, tail_space, sub_le_sub_iff_left, u, mul_comm, ← mul_div_mul_left _ _ S₂.unit_pos.ne']
  exact div_le_div_of_nonneg_right (by simpa using this) (mul_pos S₂.unit_pos S₁.unit_pos).le

end FunField.System

namespace Laplace.Cell
variable (c d : Cell F) (j : Disjoint c.T.sites d.T.sites)

def other (ψ : Profile G) (e : ψ.mass = c.ψ.mass) : Cell F := ⟨c.T, ψ, c.α, c.mem, c.pos, e ▸ c.width⟩

def pair : F.System := cellPair c.mem c.pos c.le d.mem d.pos d.le j

theorem pair_unit : (c.pair d j).unit = c.sys.unit * d.sys.unit := by
  have e (S : F.System) : S.unit = rk (F.emb S.N) - rk S.B := by simp [System.unit]
  have i (A B) := (Maass.Frames.indep_K j A B).rk_inf
  have := excess_eq_rank_sub_rank_inf₂ (c.sys.B ⊓ d.T.K 0) (c.T.K 0 ⊓ d.sys.B)
  rw [exc, sys_B, sys_B, inf_inf_inf_comm, inf_of_le_left (c.T.K_le _), inf_of_le_right (d.T.K_le _), i, i, i] at this
  rw [e, e, e, emb_N, emb_N, pair, emb_cellPair, i, cellPair_B, Maass.Frame.box, sys_B, sys_B]
  linarith

variable [NoncompactSpace G]

theorem exists_far {K : Set G} (k : IsCompact K) : ∃ ψ e, Disjoint (c.other ψ e).poles K := by
  obtain ⟨g, n⟩ := (ne_univ_iff_exists_notMem _).1 ((c.α.hasCompactSupport.isCompact.mul k).mul c.ψ.hasCompactSupport.isCompact.inv).ne_univ
  refine ⟨g • c.ψ, by simp, disjoint_left.2 ?_⟩
  rintro _ ⟨u, a, w, b, rfl⟩ m
  exact n ⟨_, mul_mem_mul a m, _, inv_mem_inv.2 (tsupport_comp_subset_preimage c.ψ (continuous_const_mul g⁻¹) b :), by simp⟩

variable [Divisible G] [F.Line]

def zeros : Set F.Space := (fun g => (F.point (F.tor g)).space) '' c.poles

theorem isClosed_zeros : IsClosed c.zeros := (c.isCompact_poles.image F.continuous_tor).isClosed

variable {c d} in
theorem disjoint_zeros (h : Disjoint c.poles d.poles) : Disjoint c.zeros d.zeros := disjoint_image_of_injective (F.point_injective.comp F.tor_injective) h

def Spans (a : 𝒪 E) : Prop := F.emb (ran (a : E)) = c.T.K (c.ψ.about 0)

namespace Spans
variable {c} (s : c.Spans a)
include s

theorem eq : ran (a : E) = ran (c.lattice 0 : E) := by simpa using congrArg (F.down ·) (Eq.trans s (c.emb_lattice 0).symm)

theorem le : ran (a : E) ≤ c.sys.N := s.eq ▸ c.lattice_le 0

theorem onto {x} (n : x ∉ c.zeros) : c.sys.OntoAt a x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  rw [System.ontoAt_iff, s.eq, ← System.ontoAt_iff]; exact c.onto n

omit [NoncompactSpace G] [Divisible G] in
theorem full : c.sys.Full a := fun δ p => by
  have := exists_zeros_cell c.mem c.pos c.le F.rational_zero c.width.ge p
  rw [← s, down_emb] at this
  rwa [sys, deg_cell_eq, sub_eq_of_eq_add c.width]

end Spans

theorem onto_pair {x} (u : x ∉ c.zeros) (w : x ∉ d.zeros) : (c.pair d j).OntoAt (sat (F.down (c.T.K (c.ψ.about 0) ⊓ d.T.K (d.ψ.about 0)))) x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have a := (c.sys.ontoAt_iff_sup (c.lattice_le 0) y).1 (c.onto u)
  have b := (d.sys.ontoAt_iff_sup (d.lattice_le 0) y).1 (d.onto w)
  have e : F.emb (F.down (c.T.K (c.ψ.about 0) ⊓ d.T.K (d.ψ.about 0))) = _ := F.emb_down (Class.inf _ (c.const_K 0) (d.const_K 0))
  have i (A B) : Indep (y.pt (c.T.K A)) (y.pt (d.T.K B)) := y.pt.indep (Maass.Frames.indep_K j A B)
  have m (A B) := y.pt.map_inf_of_indep (Maass.Frames.indep_K j A B)
  have n : F.down (c.T.K (c.ψ.about 0) ⊓ d.T.K (d.ψ.about 0)) ≤ (c.pair d j).N :=
    (Emb.le_iff F.emb.toEmb).1 (e.trans_le ((inf_le_inf (c.T.K_le _) (d.T.K_le _)).trans_eq (emb_cellPair ..).symm))
  rw [emb_lattice, emb_N, sys_B, ZeroMemClass.coe_zero] at a b
  rw [System.ontoAt_iff_sup _ (by rwa [ran_sat]), ran_sat]
  refine le_antisymm (sup_le (y.pt.mono ((Emb.le_iff _).2 n)) (y.pt.mono (System.lt _).le)) ?_
  rw [e, pair, emb_cellPair, m, m, cellPair_B, Maass.Frame.box, ← a, (i ..).sup_inf (i ..)]
  refine sup_le ?_ (le_sup_of_le_right ((m ..).ge.trans (y.pt.mono le_sup_left)))
  rw [← b, (i ..).inf_sup (i ..)]
  exact sup_le_sup_left ((m ..).ge.trans (y.pt.mono (le_sup_of_le_right (inf_le_inf_right _ (c.T.K_le _))))) _

theorem exists_part (s : c.Spans a) {φ : Profile G} (l : φ ≤ Sections.cross c.ψ c.α) {O} (o : IsOpen O) (sub : tsupport φ ⊆ O) {ε : ℝ} (p : 0 < ε) :
    ∃ (S : F.System) (b b' : 𝒪 E) (D : ℝ), S.Zeros (ran (b : E)) (φ.mass / c.α.mass - ε) D ∧ S.Full b' ∧ (∀ s x, S.tail b s x ≤ c.sys.tail a s x) ∧
      (∀ x ∉ (fun g => (F.point (F.tor g)).space) '' O, S.OntoAt b x) ∧ ∃ Z, IsClosed Z ∧ Disjoint Z c.zeros ∧ ∀ x ∉ Z, S.OntoAt b' x := by
  obtain ⟨M, -, H⟩ := exists_zeros_part c.mem c.pos c.le F.rational_zero c.width.ge (Maass.Divisor.le_def.1 l) p
  obtain ⟨V, v, near⟩ := compact_open_separated_mul_left φ.hasCompactSupport o sub
  obtain ⟨α, pos, small, H⟩ := (Maass.thin_mass_pos.and ((Maass.thin_support (inv_mem_nhds_one G v)).and H)).exists
  obtain ⟨U, u, w, j⟩ := F.var.exists_frame ((M • φ).mass + α.mass) c.T.countable
  let d : Cell F := ⟨U, M • φ, α, u, pos, w⟩
  obtain ⟨D, z⟩ := H U u pos d.le j.symm
  obtain ⟨ψ₁, e₁, far₁⟩ := c.exists_far c.isCompact_poles
  obtain ⟨ψ₂, e₂, far₂⟩ := d.exists_far c.isCompact_poles
  have on {T : Maass.Frame F.K G F.P} {X A} (e : F.emb X = T.K A) : On T.sites X := by simpa [← e, ValuedFieldHom.id] using (F.point 0).pt.on (T.on_K A)
  have box : F.emb (F.down (c.T.box U (c.ψ.about 0) ((M • φ).about 0))) = _ :=
    F.emb_down (Class.sup _ (Class.inf _ (c.const_K 0) (F.var.const_K_zero u)) (Class.inf _ (F.var.const_K_zero c.mem) (d.const_K 0)))
  have B := (c.T.box_eq U j.symm (c.α.about F.var.pt) (α.about F.var.pt)).le
  refine ⟨c.pair d j.symm, sat _, sat (F.down (c.T.K (ψ₁.about 0) ⊓ U.K (ψ₂.about 0))), D, by rw [ran_sat]; exact z, fun δ q => ?_,
    System.tail_sat_le _ (S₂ := d.sys) j.symm (B.trans (inf_le_inf_left _ (inf_le_right.trans d.emb_N.ge))) (pair_unit ..)
      (c.T.on_K _) (U.on_K _) (on s) (on d.emb_N) ((Emb.le_iff F.emb.toEmb).1 ?_), fun x n => ?_,
    _, (c.other ψ₁ e₁).isClosed_zeros.union (d.other ψ₂ e₂).isClosed_zeros, (disjoint_zeros far₁).union_left (disjoint_zeros far₂),
    fun x n => (c.other ψ₁ e₁).onto_pair (d.other ψ₂ e₂) j.symm (mt .inl n) (mt .inr n)⟩
  · obtain ⟨e, z⟩ := exists_zeros_inf c.mem c.pos c.le u pos d.le j.symm F.rational_zero F.rational_zero (c.other ψ₁ e₁).width.symm (d.other ψ₂ e₂).width.symm q
    rw [ran_sat, show (c.pair d j.symm).deg = _ from e]; exact z
  · rw [box, F.emb.map_inf]; exact le_sup_of_le_left (inf_le_inf (Eq.le s) d.emb_N.le)
  refine squeeze_zero (fun _ => System.tail_nonneg _ x ((ran_sat _).trans_le ((Emb.le_iff F.emb.toEmb).1 z.le)))
    (fun r => (c.pair d j.symm).tail_sat_le (S₁ := d.sys) (S₂ := c.sys) j
      (B.trans (inf_le_inf (sup_comm ..).le (inf_le_left.trans c.emb_N.ge))) ((pair_unit ..).trans (mul_comm ..))
      (U.on_K _) (c.T.on_K _) (on (d.emb_lattice 0)) (on c.emb_N) ((Emb.le_iff F.emb.toEmb).1 ?_) r x)
    (d.onto fun m => n (image_mono ((mul_subset_mul (inv_subset.2 small) tsupport_mul_subset_right).trans near) m))
  rw [box, F.emb.map_inf]; exact le_sup_of_le_right ((inf_comm ..).trans_le (inf_le_inf c.emb_N.le (d.emb_lattice 0).le))

end Grand.Laplace.Cell
