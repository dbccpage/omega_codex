import Gln.GaussianModel.ArthurParameters.Trace.Limit.InitialIdeal
import Gln.GaussianModel.ArthurParameters.Chow.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Module Function IsLocalRing RamanujanBound Variety Chow
open scoped Classical
variable {k K L : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Field L] [Algebra k L] {X Y : Variety k} [X.Projective] [Y.Projective] {τ : K}

theorem field_comp {v : X.Coords K} {w : X.Coords L} {j : K →ₐ[k] L} (e : ∀ f, w.eval f = j (v.eval f)) : w.pt = v.pt ∧ field w = (field v).map j := by
  refine ⟨Point.ext_forms fun s => by simp [Coords.mem_pt _ s.mem, e], le_antisymm ?_ ?_⟩
  · rintro _ ⟨g, a, p, b, q, -, rfl⟩; exact ⟨_, div_mem_field v p q, by simp [e]⟩
  · rintro _ ⟨_, ⟨g, a, p, b, q, -, rfl⟩, rfl⟩; simpa [e] using div_mem_field w p q

def image (v : X.Coords K) : Chow.Cycle X := .single v.pt (finrank (field v) K)

theorem push_single_field (f : Variety.Map Y X) [f.Linear] (v : Y.Coords K) {E} (l : field v ≤ E) :
    push f.pt (.single v.pt ((field v).relfinrank E)) = .single (v.map f).pt ((field (v.map f)).relfinrank E) := by
  rw [← Finsupp.smul_single_one, map_smul, push_field, ← IntermediateField.relfinrank_mul_relfinrank (field_map_le f v) l]; simp [mul_comm]

theorem push_image (f : Variety.Map Y X) [f.Linear] (v : Y.Coords K) : push f.pt (image v) = image (v.map f) := by
  simpa only [image, IntermediateField.relfinrank_top_right] using push_single_field f v le_top

theorem exists_couple (v : Y.Coords K) (w : X.Coords K) : ∃ z : (Y.prod X).Coords K, v = z.map (Y.fst X) ∧ w = z.map (Y.snd X) := by
  let e := Algebra.TensorProduct.productMap v.eval w.eval
  have a (f) : e ((Y.fst X).ring f) = v.eval f := Algebra.TensorProduct.productMap_left_apply ..
  have b (f) : e ((Y.snd X).ring f) = w.eval f := Algebra.TensorProduct.productMap_right_apply ..
  exact ⟨⟨e, fun h => ((RingHom.ker_isPrime e).mul_le.1 h).elim (fun h => v.relevant fun f m => (a f).symm.trans (h (Ideal.mem_map_of_mem _ m)))
    fun h => w.relevant fun f m => (b f).symm.trans (h (Ideal.mem_map_of_mem _ m))⟩, Coords.ext (AlgHom.ext a).symm, Coords.ext (AlgHom.ext b).symm⟩

theorem push_graph {S} {f : Y.Point → X.Point} (m : IsMap S f) (z : (Y.prod X).Coords K) (s : (Y.fst X).pt z.pt ∈ S)
    (h : ∀ y ≥ z.pt, IsMax y → f ((Y.fst X).pt y) = (Y.snd X).pt y) : push f (image (z.map (Y.fst X))) = image (z.map (Y.snd X)) := by
  have i := isMap (Y.fst X) (isUpperSet_Ici z.pt)
  have t : Set.MapsTo (Y.fst X).pt (.Ici z.pt) S := fun _ l => m.upper (Variety.Map.pt_mono _ l) s
  have o : image z ∈ Chow.on (.Ici z.pt) := Finsupp.single_mem_supported _ _ Set.self_mem_Ici
  rw [← push_image, ← push_image, ← m.push_comp i t o]; exact (m.comp i t).push_congr (isMap _ i.upper) h o

open Polynomial in
theorem finrank_line (E : IntermediateField k K) :
    finrank ↥(E.map (IsScalarTower.toAlgHom k K (RatFunc K)) ⊔ .adjoin k {RatFunc.X}) (RatFunc K) = finrank E K := by
  set F := E.map (IsScalarTower.toAlgHom k K (RatFunc K)) ⊔ .adjoin k {RatFunc.X}
  let := Polynomial.algebra E K
  let i : E[X] →ₐ[k] RatFunc K := (IsScalarTower.toAlgHom k K[X] _).comp (mapAlgHom E.val)
  have mem (P : E[X]) : i P ∈ F := by
    induction P using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | monomial n c =>
      refine Set.mem_of_eq_of_mem (by simp [i, ← C_mul_X_pow_eq_monomial]) (F.mul_mem (x := algebraMap K (RatFunc K) c.1) ?_ (pow_mem (x := RatFunc.X) ?_ n))
      exacts [(le_sup_left : _ ≤ F) ⟨c, c.2, rfl⟩, (le_sup_right : _ ≤ F) (IntermediateField.mem_adjoin_simple_self k _)]
  let : Algebra E[X] F := (i.toRingHom.codRestrict F mem).toAlgebra
  have : IsScalarTower E[X] F (RatFunc K) := .of_algebraMap_eq (IsScalarTower.algebraMap_apply _ K[X] _)
  have : FaithfulSMul E[X] F := (faithfulSMul_iff_algebraMap_injective ..).2 <|
    .of_comp (f := Subtype.val) ((RatFunc.algebraMap_injective K).comp (map_injective E.val.toRingHom Subtype.val_injective))
  have : IsFractionRing E[X] F := .of_field _ _ fun x => by
    have le : F ≤ .adjoin k i.range := sup_le (by rintro _ ⟨c, m, rfl⟩; exact IntermediateField.subset_adjoin _ _ ⟨C ⟨c, m⟩, by simp [i]⟩)
      (IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨.X, by simp [i]⟩))
    obtain ⟨a, m, b, n, e⟩ := IntermediateField.mem_adjoin_iff_div.1 (le x.2)
    rw [Algebra.adjoin_eq] at m n
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro m n
    exact ⟨a, b, Subtype.ext e⟩
  exact (IsFractionRing.finrank_eq E[X] F K[X] (RatFunc K)).trans (IsBaseChange.finrank_eq (Algebra.IsPushout.out (R := E) (S := E[X]) (R' := K) (S' := K[X])))

namespace Family
variable [IsDomain Y.A] (F : Family Y τ) (U : Set Y.Point) (f : Y.Point → X.Point) (x : X.Point) {V : ValuationSubring K}

def share (V : ValuationSubring K) : ℂ := F.weight V (U.indicator fun y => push f (.single y 1) x)

variable {F U f}

theorem push_eq (p : ℕ) [Fact p.Prime] [CharP k p] [Algebra.EssFiniteType k K] {d : ℕ} (t : Algebra.trdeg k K ≤ d + 1) (u : U ⊆ F.U) {S} (m : IsMap S f)
    (s : U ⊆ S) {z : Chow.Cycle Y} (e : ∀ y, z y = if y ∈ U ∧ y.dim = d then y.mult (Y.A ⧸ F.ideal) else 0) :
    finrank F.ratios K * push f z x = if x.dim = d then ∑ᶠ V, order V τ * F.share U f x V else 0 := by
  have dim {y} (h : y ∈ U) (ne : push f (.single y 1) x ≠ 0) : y.dim = x.dim := by
    obtain ⟨n, i, e⟩ := m.push_single (s h)
    obtain ⟨rfl, nz⟩ := Finsupp.single_apply_ne_zero.1 (e 1 ▸ ne)
    exact (i.1 (by simpa using nz)).symm
  have : push f z x = ∑ᶠ y, z y * push f (.single y 1) x := by
    rw [finsum_eq_sum_of_support_subset (s := z.support) _ (by simp)]
    conv_lhs => rw [← z.sum_single, Finsupp.sum, map_sum, Finset.sum_apply']
    congr! 1 with y; rw [← Finsupp.smul_single_one, map_smul]; rfl
  rw [this]; split_ifs with h
  · simp only [share]
    rw [← F.sum_mult p t fun y ne => have ⟨a, b⟩ := Set.indicator_apply_ne_zero.1 ne; ⟨u a, (dim a b).trans h⟩]
    congr! 3 with y
    by_cases a : y ∈ U <;> by_cases b : push f (.single y 1) x = 0 <;> simp [e, a, b, dim, h]
  · refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun y => ?_)
    by_cases a : y ∈ U <;> by_cases b : push f (.single y 1) x = 0 <;> simp [e, a, b, dim, h]

theorem share_eq_zero (h : ∀ y ∈ U, ¬F.Over y V) : F.share U f x V = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun y => by by_cases m : y ∈ U <;> simp [m, h]

theorem Tends.share_eq [Algebra k (ResidueField V)] {w} (t : F.Tends V (.id _) w) (u : U ⊆ F.U) (m : w.pt ∈ U) : F.share U f x V = push f (image w) x := by
  rw [share, t.weight (u m), image, ← Finsupp.smul_single_one _ (_ : ℂ), map_smul, Set.indicator_of_mem m, RingHom.fieldRange_eq_top_iff.2 surjective_id,
    Subfield.relfinrank_top_right]; rfl

theorem Over.exists_algebra {y} (o : F.Over y V) : ∃ (_ : Algebra k V) (_ : IsScalarTower k V K) (t : V), t = τ ∧ residue V t = 0 := by
  have h (a) (m : a ∈ F.M 0) := o 0 a m 1 (SetLike.one_mem_graded _) y.ideal.one_notMem
  let : Algebra k V := ((algebraMap k K).codRestrict V fun c => (V.valuation_le_one_iff _).1 (by simpa using (h _ (SetLike.algebraMap_mem_graded _ c)).1)).toAlgebra
  have lt : V.valuation τ < 1 := by simpa using (h _ F.τ_mem).2
  exact ⟨this, .of_algebraMap_eq fun _ => rfl, ⟨τ, (V.valuation_le_one_iff _).1 lt.le⟩, rfl, (residue_eq_zero_iff _).2 ((V.valuation_lt_one_iff _).2 lt)⟩

end Family
end ArthurParameters.Limit
