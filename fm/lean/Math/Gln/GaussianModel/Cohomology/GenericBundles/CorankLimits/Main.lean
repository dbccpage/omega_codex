import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.OppositeAction
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Limit
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.LinearWords
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.Main

set_option backward.isDefEq.respectTransparency false

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall FormsAsCovers.Hall.Angles GaussianFoundations.Laurent Exact Finset
open GaussianFoundations (Site)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R O ι : Type} [OpField R] [Ring O] [Fintype ι]

abbrev IsExplicit (g : Pencil ι (Values R) → ℝ) : Prop := Explicit (Mirror R) (V := fun _ : PUnit => Values R) fun _ => g

variable (R) in
theorem explicit_integral {P Q : Type} [Fintype P] [Fintype Q] (y : ι → Matrix P Q ℤ) : IsExplicit fun A : Pencil ι (Values R) =>
    len (cokernel (biproduct.matrix (f := fun _ : P => A.src) (g := fun _ : Q => A.tgt) fun p q => ∑ i, y i p q • A.map i)) := by
  classical
  obtain ⟨E, -, u, -⟩ := exists_units (Option (P ⊕ Q)) (Mirror R) Set.countable_empty
  let s : P ↪ Option (P ⊕ Q) := .trans .inl .some
  let t : Q ↪ Option (P ⊕ Q) := .trans .inr .some
  have norm (I : Finset Q) : Fintype.card (Option (P ⊕ Q)) * ‖∑ q ∈ I, E (t q) (t q)‖ = #I := by
    induction I using Finset.induction with
    | empty => simp
    | insert q I n k =>
      have := u.norm_corner (fun _ _ => Commute.one_right _) (t q)
      rw [mul_one] at this
      rw [sum_insert n, IsRank.split (e := E (t q) (t q)), mul_add, k, this, add_comm] <;> simp [mul_sum, sum_mul, u.mul, n]
  refine ⟨Fintype.card (Option (P ⊕ Q)), by positivity, fun _ pos => ⟨(∑ q, E (t q) (t q), fun i => ∑ p, ∑ q, y i p q • E (t q) (s p)), fun _ A =>
    le_of_eq_of_le (abs_eq_zero.2 (sub_eq_zero.2 ?_)) (mul_nonneg pos.le A.size_nonneg)⟩⟩
  dsimp only
  rw [Model.corank_eq, mul_sub, ← mul_assoc, norm, len_cokernel, rank_matrix u none s t]; congr 1
  · simp
  congr 2; simp only [FormsAsCovers.Hall.Angles.Action.mat, mul_sum]; simp [-zsmul_eq_mul, mul_smul_comm, sum_mul, u.mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm

variable [IsHard (GaussianFoundations.Laurent.lin R)] {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

theorem Exact.exists_hom {Φ : Frame R O D} {b : ι → O} (span : Submodule.span ℤ (.range b) = ⊤) {F : RankFn D} {c : ℝ} (pos : 0 < c)
    (h : ExplicitWith (Mirror R) c (V := fun _ : PUnit => Values R) fun _ => Φ.corank b F) : ∃ κ : O →ₙ+* R, ∀ {p q : Type} [Fintype p] [Fintype q] (A : p → q → ι → R),
      F.r (biproduct.matrix fun s t => ∑ i, Φ.G.map (scalar (A s t i)) ≫ (Φ.op.act (b i)).app _) = c * 2 * pencilRank A fun i => κ (b i) := by
  have lin {p q : Type} [Fintype p] [Fintype q] (A : p → q → ι → R) :
      F.r (Φ.lin b (Exact.free A)) = F.r (biproduct.matrix fun s t => ∑ i, Φ.G.map (scalar (A s t i)) ≫ (Φ.op.act (b i)).app _) := by
    rw [Frame.lin, sum_matrix, F.iso_comp, F.comp_iso]
  obtain ⟨y, e⟩ := Exact.exists_limit (g := fun A => F.r (Φ.lin b (Exact.free A)) / c) fun η p => by
    obtain ⟨z, h⟩ := h.2 (η * c / 2) (by positivity)
    refine ⟨fun i => Mirror.of.symm (z.1 * z.2 i), fun p q _ _ A => ?_⟩
    have u := h .unit (Exact.free A)
    have v := h .unit { Exact.free A with map := 0 }
    rw [Model.corank_eq, rank_free] at u
    have one : len (unit R) = 1 := realDim_self
    simp [-Mirror.symm_mul, Frame.corank, Pencil.size, one, abs_le] at u
    simp [Frame.corank, Frame.lin, F.zero, Model.corank, Pencil.size, one, abs_le] at v
    rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le]; constructor <;> linarith
  have agrees : Agrees Φ b odds (fun i => evens (y i)) F (c * 2) := fun A => by rw [← lin, mul_assoc, mul_comm, ← div_eq_iff pos.ne']; exact e A
  obtain ⟨κ, u, v, k⟩ := agrees.exists_hom span (by positivity)
  exact ⟨κ, fun A => (agrees A).trans <| congrArg _ <| le_antisymm (a := pencilRank A y)
    (by simpa only [one_mul, k] using pencilRank_mul_le A (fun i => κ (b i)) 1 v) (by simpa only [one_mul, k] using pencilRank_mul_le A y 1 u)⟩

theorem exists_realises (Φ : Frame R O D) {b : ι → O} (span : Submodule.span ℤ (.range b) = ⊤) {T : Type} [Fintype T] {F : T → RankFn D}
    (h : ∀ t, IsExplicit (Φ.corank b (F t))) : ∃ (c : ℝ) (S : Set Site) (j : R →+* R) (κ : O →ₙ+* R) (x : T → R), 0 < c ∧ S.Countable ∧
      j.range = lying R Sᶜ ∧ (∀ a ∈ Subring.center R, j a = a) ∧ (∀ o, Lies S (κ o)) ∧ (∀ t, Lies S (x t)) ∧ OrthogonalIdempotents x ∧ κ 1 = ∑ t, x t ∧
      ∀ t, Realises Φ.words (F t) c (FreeRing.lift (Sum.elim j κ)) (x t) := by
  classical
  obtain ⟨c, pos, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun t =>
    (Filter.eventually_ge_atTop _).mono fun _ => (h t).choose_spec.mono)).exists
  choose k e using fun t => Exact.exists_hom span pos (h t)
  obtain ⟨E, -, u, -⟩ := exists_units (Option T) R Set.countable_empty
  let y (t : T) (o) := odds (E t t) * evens (k t o)
  have mul (s t o o') : y s o * y t o' = if s = t then y t (o * o') else 0 := by by_cases h : s = t <;> simp [y, tensor_mul, u.mul, h]
  let κ : O →ₙ+* R := ⟨⟨(∑ t, y t ·), by simp [sum_mul_sum, mul]⟩, by simp [y], by simp [y, mul_add, sum_add_distrib]⟩
  have on (o t) : κ o * y t 1 = y t o ∧ y t 1 * κ o = y t o := by simp [show κ o = ∑ t, y t o from rfl, sum_mul, mul_sum, mul]
  obtain ⟨S, small, l⟩ := exists_lies fun t i => y t (b i)
  replace l (t o) : Lies S (y t o) := by
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (span.ge (x := o) trivial)
    simp only [y, map_sum, map_zsmul, mul_sum, mul_smul_comm]
    exact (lying R S).sum_mem fun i _ => (lying R S).zsmul_mem ((l.apply t).apply i) _
  have all (o) : Lies S (κ o) := (lying R S).sum_mem fun t _ => l t o
  obtain ⟨w, onto⟩ := exists_onto_compl small
  have off (r : R) : Lies Sᶜ (copyAlong w r) := onto ▸ lies_copyAlong w r
  refine ⟨c * 2 * Fintype.card (Option T), S, copyAlong w, κ, (y · 1), by positivity, small, onto ▸ range_copy w, copy_centre w, all, (l · 1),
    OrthogonalIdempotents.iff_mul_eq.2 (by simp +contextual [mul]), rfl, fun t => Agrees.realises span (fun A => ?_) (fun o r => Apart.commute ⟨S, all o, off r⟩)
      (by simp [mul]) (on ..).1 (fun _ => (on ..).1.trans (on ..).2.symm) fun r => (Apart.commute ⟨S, l .., off r⟩).symm⟩
  have := u.norm_corner (fun _ _ => Commute.one_right _) t
  simp only [on, mul_one, norm_one] at this ⊢
  rw [e, ← pencilRank_apart (fun _ _ _ => off _) fun _ => l .., pencilRank_left, pencilRank_spectator, mul_assoc (c * 2), ← mul_assoc _ ‖_‖, this, one_mul]

end GaussianCohomology.Angles
