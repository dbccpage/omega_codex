import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Tower.FixedVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.OrthogonalWeightZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.F ProPGrothendieck.SO.C ProPGrothendieck.SO.U Module Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open Subgroup (zpowers)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {t s : MulAut Y.Q} {U V : Subgroup Y.Q} {L M : ℂ_[p]} {k : ℕ}
def isTowerCuttingForm (t s : MulAut Y.Q) (U : Subgroup Y.Q) (l : Y.Q → ℂ_[p]) : Prop := lg t l = 0 ∧ (∀ z, IsRootDifference (zpowers t) U z → l z = 0) ∧ ∀ m, ∃ l', IsZeroExtendedHom U l' ∧ l = (lg s)^[m] l'
theorem isTowerCuttingForm.ho {l : Y.Q → ℂ_[p]} (w : isTowerCuttingForm t s U l) : IsZeroExtendedHom U l := let ⟨_, a, b⟩ := w.2.2 0; b ▸ a
theorem mem_imageRootWeightZeroSubgroup_iff {y : Y.Q} : y ∈ ImageRootWeightZeroSubgroup t s U ↔ y ∈ U ∧ ∀ l, isTowerCuttingForm t s U l → l y = 0 := by
  refine ⟨fun m => ?_, fun h => Subgroup.subset_closure ⟨h.1, fun l a b c => h.2 l ⟨a, b, c⟩⟩⟩
  induction m using Subgroup.closure_induction with
  | mem y h => exact ⟨h.1, fun l w => h.2 l w.1 w.2.1 w.2.2⟩
  | one => exact ⟨U.one_mem, fun l w => form_apply_one_eq_zero w.ho⟩
  | mul x y _ _ a b => exact ⟨U.mul_mem a.1 b.1, fun l w => by rw [w.ho.2.2 x a.1 y b.1, a.2 l w, b.2 l w, add_zero]⟩
  | inv x _ a => exact ⟨U.inv_mem a.1, fun l w => by rw [form_apply_inv w.ho a.1, a.2 l w, neg_zero]⟩
theorem affineTower_st : IsSaturatedLatticePreimage U (ImageRootWeightZeroSubgroup t s U) := fun y => ⟨fun m => ⟨(mem_imageRootWeightZeroSubgroup_iff.1 m).1, fun _ _ z => z y m⟩, fun ⟨u, h⟩ => mem_imageRootWeightZeroSubgroup_iff.2 ⟨u, fun l w => h l w.ho fun _ q => (mem_imageRootWeightZeroSubgroup_iff.1 q).2 l w⟩⟩
theorem eq_zero_of_mu_eq_zero (o : IsOpen (V : Set Y.Q)) {g} {x : Fin g ⊕ Fin g → V} (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {a : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom V a) (z : ∀ m, IsZeroExtendedHom V m → mu (fun i => a (x i)) (fun i => m (x i)) = 0) : a = 0 := by
  obtain ⟨l, bs⟩ := exists_dual_basis_of_isProPSurfaceGroup Y o sf
  have c := fun j => z _ (isForm_padicComplex_comp (bs.1 j).1)
  simp only [IR.mu_eq_symplecticRow_dotProduct, dotProduct, Function.comp_apply, show ∀ i j, l i (x j) = _ from fun i => (bs.1 i).2.2, apply_ite (zC p), map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at c
  funext y
  rw [bs.2 a h]
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
  rcases i with i | i
  exacts [c (.inr i), neg_eq_zero.1 (c (.inl i))]
theorem end_tfH_iterate {S : End ℂ_[p] (formSubmodule (p := p) V)} {κ : MulAut Y.Q} (e : ∀ l, (S l).1 = lg κ l) (j : ℕ) (l) : ((S ^ j) l).1 = (lg κ)^[j] l.1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', End.mul_apply, e, ih, Function.iterate_succ_apply']
theorem end_tfH_foldr {S : End ℂ_[p] (formSubmodule (p := p) V)} (e : ∀ l, (S l).1 = lg s l) (B : List ℂ_[p]) (l : formSubmodule (p := p) V) : (B.foldr (fun β f => S f - β • f) l).1 = B.foldr (fun β f => lg s f - β • f) l.1 := by
  induction B with
  | nil => rfl
  | cons β B ih => rw [List.foldr_cons, List.foldr_cons, ← ih, ← e]; rfl
theorem foldr_lg_replicate (n : ℕ) (f : Y.Q → ℂ_[p]) : (List.replicate n s).foldr lg f = (lg s)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
def coeffFinsupp (P : ℂ_[p][X]) : ℕ →₀ ℂ_[p] := ⟨P.support, P.coeff, fun _ => mem_support_iff⟩
theorem affineTower_A {S : End ℂ_[p] (formSubmodule (p := p) V)} (e : ∀ l, (S l).1 = lg s l) (P : ℂ_[p][X]) (l : formSubmodule (p := p) V) :
    (Finsupp.mapDomain (fun j => List.replicate j s) (coeffFinsupp P)).sum (fun w a => a • w.foldr lg l.1) = (aeval S P l).1 := by
  rw [Finsupp.sum_mapDomain_index_inj (fun a b e => by simpa using congrArg List.length e), aeval_def, eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [foldr_lg_replicate, ← end_tfH_iterate e, ← Algebra.smul_def]
  rfl
section
variable (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) (bk : LongBlocksRootsSpan t s L M k)
  (fr : L ≠ 0 ∧ HasMultiplier₂ t 1 ∧ IsVirtuallyUnipotentOnLayers (zpowers t) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) U y → lg t l = 0 → lg s l y = L * l y)
include hs ht bk fr
theorem exists_log_endomorphisms_formSubmodule (o : IsOpen (V : Set Y.Q)) : ∃ S N : End ℂ_[p] (formSubmodule (p := p) V), (∀ l, (S l).1 = lg s l) ∧ (∀ l, (N l).1 = lg t l) ∧ N * S - S * N = L • N ∧ (∀ x, N x = 0 → N (S x) = 0 ∧ ∀ z, IsRootDifference (zpowers t) V z → (S x).1 z = L * x.1 z) ∧
    ∀ l, N ((weightList L 1 (k + 1)).foldr (fun β f => S f - β • f) l) = 0 ∧ ∀ z, IsRootDifference (zpowers t) V z → ((weightList L 1 (k + 1)).foldr (fun β f => S f - β • f) l).1 z = 0 := by
  obtain ⟨S, s1, -⟩ := exists_log_end_formSubmodule hs o
  obtain ⟨N, n1, -⟩ := exists_log_end_formSubmodule ht o
  have a : N * S - S * N = L • N := LinearMap.ext fun l => Subtype.ext (by
    have := (fr.2.2.2 V o l.1 l.2).1
    rw [← s1, ← n1, ← n1, ← s1] at this
    exact this)
  have e : ∀ x, N x = 0 → ∀ z, IsRootDifference (zpowers t) V z → (S x).1 z = L * x.1 z := fun x h z r => (congrFun (s1 x) z).trans ((fr.2.2.2 V o x.1 x.2).2 z r ((n1 x).symm.trans (congrArg Subtype.val h)))
  have B := fun l : formSubmodule (p := p) V => bk.2.2.2 V o l.1 l.2
  refine ⟨S, N, s1, n1, a, fun x h => ⟨by simpa using apply_sub_smul_eq_zero_of_ker a h 0, e x h⟩, fun l => ?_⟩
  have := weightList_foldr_mem_ker (ρ := fun z : {z // IsRootDifference (zpowers t) V z} => (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : Y.Q => ℂ_[p]) z.1).comp (formSubmodule (p := p) V).subtype) a (k := k)
    (LinearMap.ext fun l => Subtype.ext ((end_tfH_iterate n1 _ l).trans (B l).1))
    (fun l h => Subtype.ext ((end_tfH_iterate n1 k l).trans ((B l).2.2.1 fun y r => (congrFun (end_tfH_iterate n1 k l).symm y).trans (h ⟨y, r⟩))))
    (fun l h => let ⟨l', u, v⟩ := (B l).2.2.2 ((end_tfH_iterate n1 k l).symm.trans (congrArg Subtype.val h)); ⟨⟨l', u⟩, Subtype.ext (by rw [n1, n1, n1]; exact v)⟩)
    (fun z x h => e x h z.1 z.2) l
  exact ⟨this.1, fun z r => this.2 ⟨z, r⟩⟩
end
section
variable (hs : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (ht : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t) {u : ℤ_[p]ˣ} (hu : HasMultiplier₂ s u) (hM : M = lm p (zC p u)) (bk : LongBlocksRootsSpan t s L M k)
  (fr : L ≠ 0 ∧ HasMultiplier₂ t 1 ∧ IsVirtuallyUnipotentOnLayers (zpowers t) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) U y → lg t l = 0 → lg s l y = L * l y)
include bk fr in
theorem ne_natCast_mul_weight (i : ℕ) (h : i < k + 2) : M ≠ (i : ℂ_[p]) * L := fun e => by
  have := mul_right_cancel₀ fr.1 (bk.2.1.symm.trans e)
  have : ((k + 2 : ℕ) : ℂ_[p]) = (i : ℂ_[p]) := by rw [← this]; push_cast; rfl
  exact absurd (Nat.cast_injective this) (by omega)
include hs ht hu hM bk fr
theorem foldr_weightList_comp_conj (o : IsOpen (V : Set Y.Q)) (n : V.Normal) {g : Y.Q} (h : ∀ y ∈ V, g * y * g⁻¹ * y⁻¹ ∈ ImageRootWeightZeroSubgroup t s V) {l : Y.Q → ℂ_[p]} (hl : IsZeroExtendedHom V l) :
    (weightList L 1 (k + 1)).foldr (fun β f => lg s f - β • f) l ∘ conj g = (weightList L 1 (k + 1)).foldr (fun β f => lg s f - β • f) l := by
  obtain ⟨S, N, s1, n1, a, es, ep⟩ := exists_log_endomorphisms_formSubmodule hs ht bk fr o
  obtain ⟨_, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
  have := finiteDimensional_formSubmodule (p := p) o
  let γ : End ℂ_[p] (formSubmodule (p := p) V) := ⟨⟨fun l => ⟨l.1 ∘ conj g, gr_hc o n l.2 g⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have key := fixed_of_fixed_off_weight_zero (S := S) (γ := γ) (M := M) (ω := fun a b => mu (fun i => a.1 (x i)) fun i => b.1 (x i)) (P := ((weightList L 1 (k + 1)).map fun β => X - C β).prod)
    (E := fun x => N x = 0 ∧ ∀ z, IsRootDifference (zpowers t) V z → x.1 z = 0)
    (show γ * S = S * γ from LinearMap.ext fun l => Subtype.ext (by
      show (S l).1 ∘ conj g = (S (γ l)).1
      rw [s1, s1]; exact (log_comp_conj hs o l.2 g).symm))
    (fun a b => by
      show mu (fun i => (S a).1 (x i)) _ = mu _ (fun i => (M • b.1 - (S b).1) (x i))
      rw [s1, s1, hM]; exact mu_log_left_eq_mu_smul_sub_log_right hs hu o sf a.2 b.2)
    (fun a b => by
      show mu (fun i => a.1 (conj g (x i))) (fun i => b.1 (conj g (x i))) = _
      rw [mu_comp_aut_eq_unit_mul_mu o sf (hasMultiplier_conj_one g) (conj_preserves_open_normal_subgroup o n g) a.2 b.2]; simp)
    (fun a h => Subtype.ext (eq_zero_of_mu_eq_zero o sf a.2 fun m hm => h ⟨m, hm⟩))
    (fun a b c => by
      simp only [mu, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun a b c => by
      simp only [mu, AddSubgroupClass.coe_sub, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (by simpa using ne_natCast_mul_weight bk fr 0 (by omega))
    (eval_prod_X_sub_C_ne_zero₂ _ fun β m => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m
      exact ne_natCast_mul_weight bk fr i (by have := (List.mem_range'_1.1 hi).2; omega))
    (fun x e => ⟨(es x e.1).1, fun z r => by rw [(es x e.1).2 z r, e.2 z r, mul_zero]⟩)
    (fun x => by rw [← foldr_sub_smul_eq_aeval_prod]; exact ep x)
    (fun x e hm => Subtype.ext (funext fun y => by
      have w : isTowerCuttingForm t s V x.1 := ⟨(n1 x).symm.trans (congrArg Subtype.val e.1), e.2, fun m => let ⟨y, q⟩ := hm m; ⟨y.1, y.2, (congrArg Subtype.val q).trans (end_tfH_iterate s1 m y)⟩⟩
      show x.1 (g * y * g⁻¹) = x.1 y
      by_cases yV : y ∈ V
      · have q := mem_imageRootWeightZeroSubgroup_iff.1 (h y yV)
        rw [← inv_mul_cancel_right (g * y * g⁻¹) y, x.2.2.2 _ q.1 _ yV, q.2 _ w, zero_add]
      · rw [x.2.2.1 _ yV]; exact x.2.2.1 _ (mt ((conj_preserves_open_normal_subgroup o n g).2 y).1 yV)))
    (ep ⟨l, hl⟩)
  rw [← end_tfH_foldr s1 _ ⟨l, hl⟩]
  exact congrArg Subtype.val key
theorem Fx_Xb_of_GR_CT (gr : FixingNormalSubgroupKillsImage) (ct : WeightCountingStatement) : NoNormalSubgroupFixesQuotients (ImageRootWeightZeroSubgroup t s) := by
  classical
  intro 𝒩 nn h
  by_contra ne
  have e : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ l, IsZeroExtendedHom V l → (Finsupp.mapDomain (fun j => List.replicate j s) (coeffFinsupp ((weightList L 1 (k + 1)).map fun β => X - C β).prod)).sum (fun w a => a • w.foldr lg l) =
      (weightList L 1 (k + 1)).foldr (fun β f => lg s f - β • f) l := fun V o l hl => by
    obtain ⟨S, s1, -⟩ := exists_log_end_formSubmodule hs o
    rw [affineTower_A s1 _ ⟨l, hl⟩, ← foldr_sub_smul_eq_aeval_prod, end_tfH_foldr s1]
  have z := gr p Y (Finsupp.mapDomain (fun j => List.replicate j s) (coeffFinsupp ((weightList L 1 (k + 1)).map fun β => X - C β).prod))
    (fun l => (Finsupp.mapDomain (fun j => List.replicate j s) (coeffFinsupp ((weightList L 1 (k + 1)).map fun β => X - C β).prod)).sum fun w a => a • w.foldr lg l) 𝒩 (fun w hw κ hκ => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    rw [List.eq_of_mem_replicate hκ]; exact hs) (fun _ => rfl) nn ne fun V nV o l hl g gN => by
      show (Finsupp.sum _ _) ∘ conj g = Finsupp.sum _ _
      rw [e V o l hl]; exact foldr_weightList_comp_conj hs ht hu hM bk fr o nV (h V nV o g gN) hl
  obtain ⟨i, hi, q⟩ := List.mem_map.1 (ct p Y s u (weightList L 1 (k + 1)) hs hu fun V cV l hl => (e V cV.1 l hl).symm.trans (z V cV.1 l hl))
  rcases mul_eq_zero.1 q with q | q
  · exact absurd (Nat.cast_eq_zero.1 q) (by have := (List.mem_range'_1.1 hi).1; omega)
  · exact fr.1 q
end
end ProPGrothendieck.SO.A.B
