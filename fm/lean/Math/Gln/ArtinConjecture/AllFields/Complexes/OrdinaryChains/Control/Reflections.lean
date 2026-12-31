import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.SplitSubspaces
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {a : GA K (n + 1)} {l V F : CoordSubspace K (n + 1)} {v : Pl K} {γ : GeneralLinearOver K (n + 1)} {x : Fin (n + 1) → K}
open EndAndLeviPositions

def coP (a : GA K N) (v : Pl K) : (Fin N → K) →ₗ[K] Fin N → v.adicCompletion K :=
  (evG v a).val.vecMulLinear.restrictScalars K ∘ₗ (Algebra.linearMap K _).compLeft _
def coQ (a : GA K N) (v : Pl K) : (Fin N → K) →ₗ[K] Fin N → v.adicCompletion K :=
  (evG v a⁻¹).val.mulVecLin.restrictScalars K ∘ₗ (Algebra.linearMap K _).compLeft _

theorem rowCoord_apply : coP a v x = (algebraMap K _ ∘ x) ᵥ* (evG v a).val := rfl
theorem colCoord_apply : coQ a v x = (evG v a⁻¹).val *ᵥ (algebraMap K _ ∘ x) := rfl

theorem rowCoord_mulVec (hv : v ∈ X.P) : coP a v (γ.val *ᵥ x) = coP a v x ᵥ* (evG v (a⁻¹ * X.emb γ⁻¹ * a)).val := by
  rw [rowCoord_apply, rowCoord_apply, vecMul_vecMul, ← Units.val_mul, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, Units.val_mul, ← vecMul_vecMul,
    val_evalGL v (X.emb _), map_emb, if_pos hv, inv_inv, transpose_map, vecMul_transpose]
  exact congrArg (· ᵥ* _) (funext ((algebraMap K _).map_mulVec _ _))

theorem colCoord_mulVec (hv : v ∉ X.P) : coQ a v (γ.val *ᵥ x) = (evG v (a⁻¹ * X.emb γ * a)).val *ᵥ coQ a v x := by
  rw [colCoord_apply, colCoord_apply, mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel_right, map_mul, Units.val_mul, ← mulVec_mulVec,
    val_evalGL v (X.emb _), map_emb, if_neg hv]
  exact congrArg _ (funext ((algebraMap K _).map_mulVec _ _))

theorem exists_colCoord_last_ne_zero (hv : v ∉ X.P) (m : n ∈ X.pos F a v) : ∃ x ∈ F, coQ a v x (.last n) ≠ 0 := by
  by_contra! z
  refine hv ((last_mem.1 m).1 fun y hy => ?_)
  rw [mem_localSubspaceInFrame, loc_eq, if_neg hv] at hy
  have : ((evG v a⁻¹).val *ᵥ (evG v a).val *ᵥ y) (.last n) = 0 :=
    (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (Fin.last n) ∘ₗ (evG v a⁻¹).val.mulVecLin))).2 (Set.image_subset_iff.2 z) hy
  rwa [mulVec_mulVec, map_inv, Units.inv_mul, one_mulVec] at this

variable (X a) in
def axis : CoordSubspace K (n + 1) := ⨅ v ∈ X.P, ⨅ j : Fin n, LinearMap.ker (LinearMap.proj j.castSucc ∘ₗ coP a v)

theorem mem_axis : x ∈ axis X a ↔ ∀ v ∈ X.P, ∀ j : Fin n, coP a v x j.castSucc = 0 := by simp [axis]

theorem pos_axis (hv : v ∈ X.P) : X.pos (axis X a) a v ⊆ {n} := fun i m => Finset.mem_singleton.2 (by_contra fun ne => by
  obtain ⟨lt, h⟩ := (mem_pos X _ a v).1 m
  refine h.1 ⟨Pi.single ⟨i, lt⟩ 1, ?_, by simp, fun j gt => Pi.single_eq_of_ne gt.ne' _⟩ hv
  rw [mem_localSubspaceInFrame, loc_eq, if_pos hv, bc_ann_comm, mem_ann, mulVec_single_one]
  exact (Submodule.span_le (p := LinearMap.ker (dotProductEquiv _ _ ((a.val.map (ev v)).col ⟨i, lt⟩)))).2
    (Set.image_subset_iff.2 fun x hx => (dotProduct_comm ((a.val.map (ev v)).col ⟨i, lt⟩) (algebraMap K _ ∘ x)).trans (mem_axis.1 hx v hv ⟨i, by omega⟩)))

variable (X a γ) in
def Refl : Prop := ∀ v ∈ X.P, ∀ i (j : Fin n), (evG v (a⁻¹ * X.emb γ⁻¹ * a)).val i j.castSucc = if i = j.castSucc then 1 else 0

theorem Refl.sub_mem (h : Refl X a γ) (x) : γ.val *ᵥ x - x ∈ axis X a := mem_axis.2 fun v hv j => by
  simp only [map_sub, rowCoord_mulVec hv, Pi.sub_apply, vecMul, dotProduct, h v hv]
  simp

theorem Refl.fixes (h : Refl X a γ) (st : γ ∈ par F) (d : Disjoint (axis X a) F) (hx : x ∈ F) : γ.val *ᵥ x = x :=
  sub_eq_zero.1 (Submodule.disjoint_def.1 d _ (h.sub_mem x) (F.sub_mem (mem_par.1 st x hx) hx))

variable {G : Type} [Group G] [Finite G] (ι : G →* GeneralLinearOver K (n + 1))

theorem exists_compl (st : ∀ g, ι g ∈ par l) : ∃ V, IsCompl l V ∧ ∀ g, ι g ∈ par V := by
  let ρ : Representation K G (Fin (n + 1) → K) := (Units.coeHom _).comp (GeneralLinearGroup.toLin.toMonoidHom.comp ι)
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨V, c⟩ := exists_isCompl (⟨l, fun g x => mem_par.1 (st g) x⟩ : Subrepresentation ρ)
  exact ⟨V.1, .of_eq (congrArg Subrepresentation.toSubmodule c.inf_eq_bot) (congrArg Subrepresentation.toSubmodule c.sup_eq_top),
    fun g => mem_par.2 fun _ h => V.2 g h⟩

theorem exists_axis (lev : IsLev p S) (hyp : ∀ g, ∀ v ∈ S, ∀ j : Fin n, (evG v (a⁻¹ * X.emb (ι g) * a)).val (.last n) j.castSucc = 0)
    {r : G} (hr : Refl X a (ι r)) (ne : ι r ≠ 1) :
    ∃ l V, IsAxis X a l V ∧ (∀ v ∈ S, n ∈ X.pos l a v → n ∉ X.pos V a v) ∧ (∀ g, ι g ∈ par l) ∧ (∀ g, ι g ∈ par V) ∧
      ∀ g F, Refl X a (ι g) → ι g ∈ par F → ¬ F ≤ V → ¬ l ≤ F → ι g = 1 := by
  have one {γ : GeneralLinearOver K (n + 1)} (h : ∀ x, γ.val *ᵥ x = x) : γ = 1 := Units.ext (ext_iff_mulVec.2 fun x => by simp [h])
  obtain ⟨z, hz⟩ := not_forall.1 (mt one ne)
  replace hz := sub_ne_zero.2 hz
  have st (g) : ι g ∈ par (axis X a) := mem_par.2 fun x hx => mem_axis.2 fun v hv j => by
    simp only [rowCoord_mulVec hv, ← map_inv ι, vecMul, dotProduct, Fin.sum_univ_castSucc, hyp _ v (lev.wild (X.nonempty.2.1 hv)), mem_axis.1 hx v hv,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨V, c, stV⟩ := exists_compl ι st
  have pos (v) (hv : v ∈ X.P) : X.pos (axis X a) a v = {n} := Finset.eq_of_subset_of_card_le (pos_axis hv) (by
    rw [EndAndLeviPositions.card_pos]; exact Submodule.one_le_finrank_iff.2 fun e => hz (e.le (hr.sub_mem z)))
  have ax : IsAxis X a (axis X a) V := ⟨c, X.nonempty.1.elim fun v hv => by rw [← EndAndLeviPositions.card_pos X _ a v, pos v hv]; rfl, fun v hv => by simp [pos v hv]⟩
  have atom := Submodule.isAtom_iff_finrank_eq_one.2 ax.dim
  refine ⟨_, V, ax, fun v hv ml mV => ?_, st, stV, fun g F hg stF nV nl => one fun x => ?_⟩
  · have vP : v ∉ X.P := fun k => ax.notMem le_rfl k mV
    obtain ⟨t, ht⟩ : ∃ t, ∀ x, coQ a v ((ι r).val *ᵥ x) (.last n) = t * coQ a v x (.last n) :=
      ⟨(evG v (a⁻¹ * X.emb (ι r) * a)).val (.last n) (.last n), fun x => by
        rw [colCoord_mulVec vP]; simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, hyp r v hv, zero_mul, Finset.sum_const_zero, zero_add]⟩
    obtain ⟨y, hy, ny⟩ := exists_colCoord_last_ne_zero vP mV
    obtain ⟨x, hx, nx⟩ := exists_colCoord_last_ne_zero vP ml
    obtain rfl : t = 1 := (mul_eq_right₀ ny).1 (by rw [← ht, hr.fixes (stV r) c.1 hy])
    exact hz (Submodule.disjoint_def.1 ((atom.not_le_iff_disjoint (b := LinearMap.ker (LinearMap.proj (Fin.last n) ∘ₗ coQ a v))).1 fun le => nx (le hx))
      _ (hr.sub_mem z) (by simp [ht]))
  · obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 (((c.isAtom_iff_isCoatom.1 atom).not_le_iff_codisjoint.1 nV).eq_top.ge (Submodule.mem_top (x := x)))
    rw [mulVec_add, hg.fixes (stV g) c.1 hy, hg.fixes stF (atom.not_le_iff_disjoint.1 nl) hw]

end ArtinAllFields.Cx.OrdinaryControl
