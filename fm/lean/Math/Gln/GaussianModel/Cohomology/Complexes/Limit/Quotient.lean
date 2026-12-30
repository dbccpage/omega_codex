import Gln.GaussianModel.Cohomology.Complexes.Limit.Cohomology
import Gln.GaussianModel.Cohomology.Classes.BaseChange.FiniteCoefficients

noncomputable section
namespace GaussianCohomology.Cut.Limit
open CategoryTheory Filter Topology Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) (π : (∀ i, R i) →ₐ[k] L) {X : Variety k} [X.Projective]
  {E : ∀ i, Cx X (R i)} {b c t : ℕ} {j : ℤ} {K : X.Rep L}

section
variable {Λ V : Type} [Ring Λ] [Algebra k Λ] [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V]

variable (X Λ) in
abbrev free (m t : ℕ) : X.Rep Λ := X.freeOn Λ (Fin m → Λ) (-(t • X.pol))

theorem reg_free (m : ℕ) (l : t + gap X ≤ b := by omega) : Reg b (free X Λ m t) := fun n e => by
  obtain ⟨n, rfl⟩ := exists_add_of_le (show t ≤ n by omega)
  have g : (free X Λ m t).Good ((t + n) • X.pol) := Mod.good_twist.2 (Present.good (by simpa [add_smul] using (exists_gap X).choose_spec.2 n (by unfold gap at l; omega)) _)
  exact ⟨g, (space_free _ ⟨inferInstance, inferInstance⟩ _ 0 _).congr (.symm (.ofBijective _ (bijective_toCohomology_part g)))⟩

theorem fromFree_mem {M : X.Rep Λ} {g a : X.G} (f : V →ₗ[Λ] M.Part g) {α : Type} (β : Module.Basis α k (X.deg (a + -g))) (A : Submodule Λ (M.Part a))
    (h : ∀ p v, M.mulPart ⟨_, _, (β p).2⟩ g a (by simp) (f v) ∈ A) (x) : (M.fromFree f).part a x ∈ A := by
  suffices ∃ y ∈ A, y.1 = M.fromFree f x.1 from have ⟨y, m, e⟩ := this; (Rep.Part.ext e : y = (M.fromFree f).part a x) ▸ m
  refine Mod.times_induction (M := X.O) x.2 (fun m hm v => ?_) fun _ _ ⟨y, a, e⟩ ⟨z, b, e'⟩ => ⟨y + z, add_mem a b, by rw [map_add, ← e, ← e']; rfl⟩
  refine ⟨_, A.sum_mem (t := (β.repr ⟨m, hm⟩).support) fun p _ => A.smul_of_tower_mem (β.repr ⟨m, hm⟩ p) (h p v), .trans ?_ (M.fromFree_tmul f m v).symm⟩
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, -Module.Basis.linearCombination_repr] using congr($(β.linearCombination_repr ⟨m, hm⟩).1 • (f v).1)

end

theorem exists_free (o : Surjective π) {M : ∀ i, X.Rep (R i)} (w : K ⟶ ulim π M) (r : Reg b K) : ∃ (m : ℕ) (φ : ∀ i, free X (R i) m (b + X.width) ⟶ M i),
    ∀ n ≥ b + X.width, Set.range ((limMap π φ).part (n • X.pol)) = .range (w.part _) := by
  have := (r (b + X.width) le_self_add).2.1
  obtain ⟨m, s, sp⟩ := Module.Finite.exists_fin (R := L) (M := K.Part ((b + X.width) • X.pol))
  choose v e using fun a => mk_surjective π M o _ (w.part _ (s a))
  let φ i : free X (R i) m (b + X.width) ⟶ M i := (M i).fromFree (Fintype.linearCombination (R i) (v · i))
  refine ⟨m, φ, fun n l => subset_antisymm (Set.range_subset_iff.2 <| (mk_surjective π _ o _).forall.2 fun x => ?_) (Set.range_subset_iff.2 fun x => ?_)⟩
  · have : Module.Finite k (X.deg (n • X.pol + -((b + X.width) • X.pol))) := Module.Finite.iff_fg.2 (X.fg_deg _)
    let β := Module.finBasis k (X.deg (n • X.pol + -((b + X.width) • X.pol)))
    let y (p : _ × Fin m) i := (M i).mulPart ⟨_, _, (β p.1).2⟩ _ (n • X.pol) (by simp) (v p.2 i)
    have h i : (φ i).part _ (x i) ∈ Submodule.span (R i) (.range (y · i)) := fromFree_mem _ β _ (fun p c => by
      simp only [Fintype.linearCombination_apply, map_sum, map_smul]
      exact sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(p, a), rfl⟩)) _
    choose c h using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (h i)
    rw [limMap_mk, show (fun i => (φ i).part _ (x i)) = ∑ p, (c · p) • y p by ext1; simp [← h], map_sum]
    refine (w.part _).range.sum_mem fun p _ => ?_
    rw [map_smulₛₗ, ← mul_mk, e]
    exact Submodule.smul_mem _ _ ⟨K.mulPart ⟨_, _, (β p.1).2⟩ _ _ (by simp) (s p.2), Rep.Part.ext (w.hom.map_smul ..)⟩
  · refine mem_range_part.2 (r.mem le_rfl l (A := (limMap π φ).hom.range.comap w.hom) (fun x => mem_range_part (n := w.part _ x).1 ?_) x)
    refine (sp.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) : _ ≤ ((limMap π φ).part _).range.comap (w.part _)) trivial
    choose y h using fun i => mem_range_part (u := φ i) (n := v a i).2 ⟨(1 : X.A) ⊗ₜ Pi.single a 1, ((M i).fromFree_tmul ..).trans (by simp)⟩
    exact ⟨mk π _ _ y, by simp only [limMap_mk, h, e]⟩

theorem Bdd.exists_kill (o : Surjective π) (h : Bdd E) (w : K ⟶ ultralimitCohomology π j E) (inj : Injective w.hom) (r : Reg b K) (z : Van π b (j - 1) E)
    (le : b + X.width + gap X ≤ c) : ∃ (G : ∀ i, Cx X (R i)) (g : ∀ i, E i ⟶ G i), Bdd G ∧ Reg c (ultralimitCohomology π (j - 1) G) ∧
      (∀ n ≥ c, Exact (w.part (n • X.pol)) ((hmap π j g).part _) ∧ (∀ l ≠ j, Injective ((hmap π l g).part (n • X.pol))) ∧
        ∀ l ≠ j - 1, Surjective ((hmap π l g).part (n • X.pol))) ∧ (j ≤ 0 → ∀ i, (E i).Degrees b (.Iic 0) → (G i).Degrees c (.Iic 0)) := by
  obtain ⟨m, φ, e⟩ := exists_free π o w r
  have reg i : Reg c (free X (R i) m (b + X.width)) := reg_free m
  have bd n (l : n ≥ c) : ∃ c : ℕ, ∀ i, rdim (R i) ((free X (R i) m (b + X.width)).Part (n • X.pol)) ≤ c :=
    ⟨X.O.h 0 (n • X.pol + -((b + X.width) • X.pol)) * m, fun i => by rw [← dimH_of_good (reg i n l).1, dimH_twist, dimH_times _ .of_finite]; simp⟩
  obtain ⟨B, d, s⟩ := sheaves π reg bd j
  choose u hu using fun i => (Cx.unit_bijective _ (E i) j).2 (φ i)
  have rg n (l : n ≥ c) : Set.range ((hmap π j u).part (n • X.pol)) = .range (w.part _) := by
    rw [← e n (by omega), ← (limMap_surjective π (u := fun i => (Cx.unit X _ j).app (free X (R i) m (b + X.width))) fun i =>
      have ⟨g, _, _⟩ := reg i n l; (Cx.unit_part g).2).range_comp]
    refine congrArg _ (funext ((mk_surjective π _ o _).forall.2 fun x => ?_))
    exact (congrArg _ (limMap_mk ..)).trans ((limMap_mk ..).trans (.trans (by simp only [← hu]; rfl) (limMap_mk π φ x).symm))
  choose G g t using fun i => IsTri.cone (u i)
  have ex n (l : n ≥ c) : Exact (w.part (n • X.pol)) ((hmap π j g).part _) := fun x => rg n l ▸ exact_limitCohomologyMap π t j _ x
  refine ⟨G, g, B.cone (t · |>.isExt) h, ?_, fun n l => ⟨ex n l, fun p e => injective_of (exact_limitCohomologyMap π t p _) (van_of_degrees π d e n l), fun p e =>
    surjective_of ((exists_connecting π t p _ rfl).choose_spec _).1 (van_of_degrees π d (by grind) n l)⟩, fun _ i e => (d i).ext₃ (t i).isExt (e.mono (J := .Iic 0))⟩
  obtain ⟨δ, x⟩ := exists_connecting π t (j - 1) j
  have o : Surjective (toImage (hmap π j u)).hom := Mod.toImage_surjective (hmap π j u).mod
  have im : Reg c (Variety.Rep.image (hmap π j u)) := (Same.of_sub w (fromImage (hmap π j u)) (fun _ _ => part_injective inj _)
    (fun _ _ => part_injective Subtype.val_injective _) fun n l x => by rw [← rg n l, ← (part_surjective o _).range_comp]; rfl).reg.1 r.mono
  refine (Same.of_sub (fromKer (toImage (hmap π j u))) δ (fun _ _ => injective_fromKer ..) (fun n l => injective_of (x _).1 (z n (by omega))) fun n l y => ?_).reg.1
    ((s.reg.1 ((reg_family reg bd).map π)).ker im _ fun _ _ => part_surjective o _)
  rw [← exact_fromKer _ _ y, ← (x _).2 y, ← Part.val_eq_zero, ← Part.val_eq_zero]
  exact Subtype.ext_iff

variable (X) in
def loss : ℕ := (2 * depth X + 1) * (X.width + gap X)

variable {π} in
theorem Pure.exists_quotient [IsUltra U π] (h : Pure π b E) (q : ultralimitCohomology π 0 E ⟶ K) (r : Reg b K) (o : ∀ n ≥ b, Surjective (q.part (n • X.pol))) :
    ∃ (G : ∀ i, Cx X (R i)) (g : ∀ i, E i ⟶ G i), Pure π (b + loss X) G ∧ (ultralimitCohomology π 0 G).Like K ∧
      (∀ n ≥ b + loss X, Surjective ((hmap π 0 g).part (n • X.pol)) ∧ ∀ x, (hmap π 0 g).part (n • X.pol) x = 0 ↔ q.part _ x = 0) ∧
      ∀ i, (E i).Degrees b (.Iic 0) → (G i).Degrees (b + loss X) (.Iic 0) := by
  have key (m : ℕ) : ∀ c j, c = b + (m + 1) * (X.width + gap X) → j = (-m - 1 : ℤ) → ∃ (G : ∀ i, Cx X (R i)) (g : ∀ i, E i ⟶ G i), Bdd G ∧ Reg c (ultralimitCohomology π j G) ∧
      (∀ l ≠ 0, l ≠ j → Van π c l G) ∧ (∀ n ≥ c, Surjective ((hmap π 0 g).part (n • X.pol)) ∧ ∀ x, (hmap π 0 g).part (n • X.pol) x = 0 ↔ q.part _ x = 0) ∧
      ∀ i, (E i).Degrees b (.Iic 0) → (G i).Degrees c (.Iic 0) := by
    induction m with
    | zero =>
      intro c j hc hj
      obtain rfl : j = 0 - 1 := hj
      obtain ⟨G, g, B, r, e, d⟩ := h.bdd.exists_kill π (c := c) (IsUltra.surjective U) (fromKer q) Subtype.val_injective (h.reg.ker r q o) (h.van _ (by omega)) (by omega)
      exact ⟨G, g, B, r, fun l a z n m => have := h.van l a n (by omega); ((e n m).2.2 l z).subsingleton,
        fun n m => ⟨(e n m).2.2 0 (by omega), fun x => ((e n m).1 x).trans (exact_fromKer q _ x).symm⟩, d le_rfl⟩
    | succ m ih =>
      intro c j hc hj
      rw [add_one_mul] at hc
      obtain rfl : j = -m - 1 - 1 := by omega
      obtain ⟨F, f, B, r, v, p, d⟩ := ih _ _ rfl rfl
      obtain ⟨G, g, B, r, e, d'⟩ := B.exists_kill π (c := c) (IsUltra.surjective U) (𝟙 _) injective_id r (v _ (by omega) (by omega)) (by omega)
      refine ⟨G, fun i => f i ≫ g i, B, r, fun l a z n s => ?_, fun n s => ?_, fun i e => d' (by omega) i (d i e)⟩
      · obtain rfl | y := eq_or_ne l (-m - 1)
        · exact subsingleton_of_forall_eq 0 (((e n s).2.2 _ z).forall.2 (e n s).1.apply_apply_eq_zero)
        · exact have := v l a y n (by omega); ((e n s).2.2 l z).subsingleton
      · rw [limitCohomologyMap_comp₂]
        exact ⟨((e n s).2.2 0 (by omega)).comp (p n (by omega)).1, fun x => (map_eq_zero_iff _ ((e n s).2.1 0 (by omega))).trans ((p n (by omega)).2 x)⟩
  obtain ⟨F, f, B, -, v, p, d⟩ := key (2 * depth X) (b + loss X) _ rfl rfl
  obtain ⟨G, g, B, z, e⟩ := B.exists_top U π fun l _ _ => v l (by omega) (by omega)
  have w n (s : n ≥ b + loss X) : Surjective ((hmap π 0 fun i => f i ≫ g i).part (n • X.pol)) ∧
      ∀ x, (hmap π 0 fun i => f i ≫ g i).part (n • X.pol) x = 0 ↔ q.part _ x = 0 := by
    rw [limitCohomologyMap_comp₂]
    exact ⟨(e 0 le_rfl _).1.2.comp (p n s).1, fun x => (map_eq_zero_iff _ (e 0 le_rfl _).1.1).trans ((p n s).2 x)⟩
  have s := Same.of_quot _ q (w · · |>.1) (fun n _ => o n (by omega)) (w · · |>.2)
  exact ⟨G, _, ⟨B, fun l a => a.lt_or_gt.elim (z l) fun c n m => have := v l a (by omega) n m; (e l c.le _).1.2.subsingleton, s.reg.2 r.mono⟩, s.like, w,
    fun i a n m l c => nonpos_iff_eq_zero.1 (((e l (by grind) _).2 i).trans (d i a n m l c).le)⟩

end GaussianCohomology.Cut.Limit
