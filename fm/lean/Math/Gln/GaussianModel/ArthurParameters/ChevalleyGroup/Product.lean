import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LocalRings

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters
open Matrix
variable {ι ι' n n' R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype ι'] [DecidableEq ι'] [Fintype n'] [DecidableEq n']
  [CommRing R] [CommRing S]

theorem Chevalley.posDef_blocks {B : Matrix n n ℤ} {B' : Matrix n' n' ℤ} (p : B.PosDef) (q : B'.PosDef) : (fromBlocks B 0 0 B').PosDef := by
  refine .of_dotProduct_mulVec_pos (p.1.fromBlocks (by simp) q.1) fun x ne => ?_
  suffices 0 < star (x ∘ .inl) ⬝ᵥ B *ᵥ (x ∘ .inl) + star (x ∘ .inr) ⬝ᵥ B' *ᵥ (x ∘ .inr) by simpa [fromBlocks_mulVec, dotProduct]
  obtain ⟨a | a, h⟩ := Function.ne_iff.1 ne
  · exact add_pos_of_pos_of_nonneg (p.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨a, h⟩)) (q.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos (p.posSemidef.dotProduct_mulVec_nonneg _) (q.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨a, h⟩))

def Cartan.times (C : Cartan ι) (C' : Cartan ι') : Cartan (ι ⊕ ι') where
  A := fromBlocks C.A 0 0 C'.A
  finite.diag := by simp
  finite.offDiag_nonpos := by simpa using ⟨C.finite.offDiag_nonpos, C'.finite.offDiag_nonpos⟩
  finite.zero_comm := by simpa using ⟨C.finite.zero_comm, C'.finite.zero_comm⟩
  finite.exists_posDef := by
    obtain ⟨⟨d, p, h⟩, d', p', h'⟩ := And.intro C.finite.exists_posDef C'.finite.exists_posDef
    exact ⟨Sum.elim d d', by simp [p, p'], by rw [← fromBlocks_diagonal, fromBlocks_multiply]; simpa using Chevalley.posDef_blocks h h'⟩

namespace Chevalley
open Cartan
variable {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (G' : Chevalley C' n') {X : Matrix n n ℤ} {Y : Matrix n' n' ℤ}

theorem Divided.zero : Divided (0 : Matrix n n ℤ) := ⟨.zero, fun k => by cases k <;> simp⟩

theorem Divided.blocks (p : Divided X) (q : Divided Y) : Divided (fromBlocks X 0 0 Y) :=
  ⟨⟨Fintype.card n + Fintype.card n', by simp only [fromBlocks_diagonal_pow]; simp [pow_add, p.pow_card, q.pow_card]⟩,
    by simp [fromBlocks_diagonal_pow, p.dvd, q.dvd]⟩

theorem Divided.exp_apply (p : Divided X) {m} (le : Fintype.card n ≤ m) (c : R) (a b) : exp X c a b = ∑ k ∈ Finset.range m, c ^ k * dpow X k a b :=
  (Chevalley.exp_apply c a b).trans <| Finset.sum_subset (Finset.range_mono le) fun k _ h => by
    simp [dpow, pow_eq_zero_of_le (show Fintype.card n ≤ k by simpa using h) p.pow_card]

theorem exp_blocks (p : Divided X) (q : Divided Y) (c : R) : exp (fromBlocks X 0 0 Y) c = fromBlocks (exp X c) 0 0 (exp Y c) := by
  ext (a | a) (b | b) <;> rw [exp_apply] <;>
    simp [p.exp_apply (Nat.le_add_right _ (Fintype.card n')), q.exp_apply (Nat.le_add_left _ (Fintype.card n)), dpow, fromBlocks_diagonal_pow]

theorem zero_exp (c : R) : exp (0 : Matrix n n ℤ) c = 1 := by simpa using Divided.zero.semiconj (n := n) .zero (g := 1) (u := 0) (by simp) c

theorem divided_e (i) : Divided (G.e i) := (G.simpleTriple i).divided
theorem divided_f (i) : Divided (G.f i) := (G.simpleTriple i).divided_f

def times : Chevalley (C.times C') (n ⊕ n') where
  wt := Sum.elim (fun a => Sum.elim (G.wt a) 0) fun a => Sum.elim 0 (G'.wt a)
  span_wt := by
    set M := Submodule.span ℤ (Set.range (Sum.elim (fun a => Sum.elim (G.wt a) 0) fun a => Sum.elim 0 (G'.wt a)))
    let e := (LinearEquiv.sumArrowLequivProdArrow ι ι' ℤ ℤ).symm.toLinearMap
    refine eq_top_iff.2 fun μ _ => ?_
    convert M.add_mem (G.mem_of_wt (M.comap (e ∘ₗ .inl ..)).toAddSubgroup (fun a => Submodule.subset_span ⟨.inl a, rfl⟩) (μ ∘ .inl))
      (G'.mem_of_wt (M.comap (e ∘ₗ .inr ..)).toAddSubgroup (fun a => Submodule.subset_span ⟨.inr a, rfl⟩) (μ ∘ .inr))
    ext (i | i) <;> simp [e]
  e := Sum.elim (fun i => fromBlocks (G.e i) 0 0 0) fun i => fromBlocks 0 0 0 (G'.e i)
  f := Sum.elim (fun i => fromBlocks (G.f i) 0 0 0) fun i => fromBlocks 0 0 0 (G'.f i)
  wt_e := by
    rintro (i | i) (a | a) (b | b) h <;> try exact (h rfl).elim
    all_goals ext (j | j) <;> simp [Cartan.times, wt_e _ i a b h]
  wt_f := by
    rintro (i | i) (a | a) (b | b) h <;> try exact (h rfl).elim
    all_goals ext (j | j) <;> simp [Cartan.times, wt_f _ i a b h]
  lie := by
    rintro (i | i) (j | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add] <;>
      simp [← sub_eq_add_neg, G.lie, G'.lie] <;> split_ifs <;> first | rfl | (ext (a | a) (b | b) <;> simp [diagonal_apply])
  dvd_e := Sum.forall.2 ⟨fun i => ((G.divided_e i).blocks .zero).dvd, fun i => (Divided.zero.blocks (G'.divided_e i)).dvd⟩
  dvd_f := Sum.forall.2 ⟨fun i => ((G.divided_f i).blocks .zero).dvd, fun i => (Divided.zero.blocks (G'.divided_f i)).dvd⟩
  exists_form := by
    obtain ⟨⟨B, p, h⟩, B', p', h'⟩ := And.intro G.exists_form G'.exists_form
    exact ⟨_, posDef_blocks p p', by simp [fromBlocks_transpose, fromBlocks_multiply, h, h']⟩

def pair : GL n R × GL n' R →* GL (n ⊕ n') R :=
  MonoidHom.toHomUnits ⟨⟨fun g => fromBlocks g.1.1 0 0 g.2.1, by simp⟩, by simp [fromBlocks_multiply]⟩

@[simp] theorem coe_pair (g : GL n R × GL n' R) : (pair g).1 = fromBlocks g.1.1 0 0 g.2.1 := rfl

theorem pair_injective : Function.Injective (pair : GL n R × GL n' R → _) := fun g h e => by
  simpa [Prod.ext_iff, Units.ext_iff] using congr(($e).1)

theorem map_pair (f : R →+* S) (g : GL n R × GL n' R) :
    GeneralLinearGroup.map f (pair g) = pair (GeneralLinearGroup.map f g.1, GeneralLinearGroup.map f g.2) :=
  Units.ext (by simp [coe_map, fromBlocks_map])

theorem continuous_pair [TopologicalSpace R] [IsTopologicalRing R] : Continuous (pair : GL n R × GL n' R → _) :=
  Continuous.of_coeHom_comp (.matrix_fromBlocks (by fun_prop) continuous_const continuous_const (by fun_prop))

theorem times_cochar (ν) (z : Rˣ) : (G.times G').cochar ν z = pair (G.cochar (ν ∘ .inl) z, G'.cochar (ν ∘ .inr) z) :=
  Units.ext (by simp [coe_cochar, times, dotProduct])

theorem times_torus (z : _ → Rˣ) : (G.times G').torus z = pair (G.torus (z ∘ .inl), G'.torus (z ∘ .inr)) :=
  Units.ext (by simp [coe_torus, times, char])

theorem times_points : (G.times G').points R = ((G.points R).prod (G'.points R)).map pair := by
  have l (i) (c : R) : pair (G.x (C.simple i) c, 1) = (G.times G').x (simple _ (.inl i)) c ∧ pair (G.x (-C.simple i) c, 1) = (G.times G').x (-simple _ (.inl i)) c := by
    simp [Units.ext_iff, coe_x, E_simple, E_neg_simple, times, exp_blocks, divided_e, divided_f, Divided.zero, zero_exp]
  have r (i) (c : R) : pair (1, G'.x (C'.simple i) c) = (G.times G').x (simple _ (.inr i)) c ∧ pair (1, G'.x (-C'.simple i) c) = (G.times G').x (-simple _ (.inr i)) c := by
    simp [Units.ext_iff, coe_x, E_simple, E_neg_simple, times, exp_blocks, divided_e, divided_f, Divided.zero, zero_exp]
  refine le_antisymm (points_le _ ?_) (Subgroup.map_le_iff_le_comap.2 (Subgroup.prod_le_iff.2
    ⟨Subgroup.map_le_iff_le_comap.2 (G.points_le (by simp [l, x_mem])), Subgroup.map_le_iff_le_comap.2 (G'.points_le (by simp [r, x_mem]))⟩))
  rintro (i | i) c
  · exact (l i c).imp (⟨_, ⟨G.x_mem _ _, one_mem _⟩, ·⟩) (⟨_, ⟨G.x_mem _ _, one_mem _⟩, ·⟩)
  · exact (r i c).imp (⟨_, ⟨one_mem _, G'.x_mem _ _⟩, ·⟩) (⟨_, ⟨one_mem _, G'.x_mem _ _⟩, ·⟩)

theorem pair_mem_points {g g'} : pair (g, g') ∈ (G.times G').points R ↔ g ∈ G.points R ∧ g' ∈ G'.points R := by
  rw [times_points, Subgroup.mem_map_iff_mem pair_injective]; rfl

theorem isUnipotent_iff_above {ν} (d : ∀ i, 0 < C.A i ⬝ᵥ ν) {g} : G.IsUnipotent g ↔ g ∈ G.points R ∧ G.Above ν 1 (g.1 - 1) := by
  have pos (α : C.Root) (p : α.Pos) := cone_pos d p.mem_cone α.wt_ne_zero
  have : G.U R C.reg = G.U R ν := le_antisymm (G.U_le _ fun α p => G.x_mem_U α _ (pos α p))
    (G.U_le _ fun α p => G.x_mem_U α _ (by_contra fun q => p.not_gt (by simpa using pos _ (Root.neg_pos.2 q))))
  rw [isUnipotent_iff, this]
  exact ⟨fun m => ⟨G.U_le_points ν m, ((G.mem_U ν).1 m).2⟩, fun m => (G.mem_U ν).2 ⟨G.points_le_scheme m.1, m.2⟩⟩

theorem isUnipotent_pair {g : GL n R} {g'} : (G.times G').IsUnipotent (pair (g, g')) ↔ G.IsUnipotent g ∧ G'.IsUnipotent g' := by
  rw [G.isUnipotent_iff_above C.A_reg_pos, G'.isUnipotent_iff_above C'.A_reg_pos, isUnipotent_iff_above _ (ν := Sum.elim C.reg C'.reg)
    (by simpa [Cartan.times, dotProduct] using ⟨C.A_reg_pos, C'.A_reg_pos⟩), pair_mem_points, and_and_and_comm]
  simp [Above, times, dotProduct, one_apply]

end Chevalley
end ArthurParameters
