import Gln.GaussianModel.ArthurParameters.Degeneration.Orbifold.FirstJets
import Gln.GaussianModel.Ramanujan.Variety.Lefschetz.Basic

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Dim TensorProduct Module Submodule Filter
variable {k ι : Type} [Field k] {X : Variety k}

theorem finite_isolated [IsNoetherianRing X.A] {Z S : Set X.Point} (hZ : IsClosed Z) (l : S ⊆ Z)
    (h : ∀ y ∈ Z, ∃ a ∉ y.ideal, ∀ x ∈ S, y < x → a ∈ x.ideal) : S.Finite := by
  have glue {Z : Set X.Point} (hZ : IsClosed Z) (h : ∀ y ∈ Z, (S ∩ .Ici y).Finite) : (S ∩ Z).Finite := by
    obtain ⟨t, e⟩ := exists_finset_generic hZ
    exact (t.finite_toSet.biUnion fun y m => h y ((e y).2 ⟨y, m, le_rfl⟩)).subset fun x m =>
      ((e x).1 m.2).elim fun y c => Set.mem_biUnion c.1 ⟨m.1, c.2⟩
  refine (glue hZ fun y m => ?_).subset (Set.subset_inter le_rfl l)
  induction y using WellFoundedGT.induction with | _ y ih =>
  obtain ⟨a, n, H⟩ := h y m
  refine ((glue ((isClosed_Ici (a := y)).inter (isClosed_zeros (.span {a}))) fun z c => ?_).insert y).subset fun x c => ?_
  · exact ih z (lt_of_le_of_ne c.1 fun e => n (by simpa [e] using c.2)) (Point.mem_of_isClosed hZ m c.1)
  · exact (eq_or_lt_of_le' c.2).imp_right fun l => ⟨c.1, c.2, by simpa using H x c.1 l⟩

theorem exists_basic [IsNoetherianRing X.A] [Infinite k] [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] [∀ i, Module k (M i)]
    [∀ i, IsScalarTower k X.A (M i)] [∀ i, Module.Finite X.A (M i)] (L : ∀ i, X.A →ₗ[k] M i) {Z : ι → Set X.Point} (hZ : ∀ i, IsClosed (Z i))
    (d : X.Point → ℕ) (hd : ∀ y : X.Point, ∃ a ∉ y.ideal, ∀ x, y < x → a ∉ x.ideal → d x < d y) {V : Submodule k X.A} {U : Set (Submodule k X.A)}
    (finU : U.Finite) {n : ℕ} (v : Fin (n + 1) → X.A) (hv : ∀ i, v i ∈ V) (hU : ∀ u ∈ U, ∃ j, v j ∉ u)
    (H : ∀ i, ∀ x ∈ Z i, min n (d x) < rankAt x.ideal (L i ∘ v)) :
    ∃ F ∈ V, (∀ u ∈ U, F ∉ u) ∧ ∀ i, ∀ x ∈ Z i, (1 : x.ideal.ResidueField) ⊗ₜ[X.A] L i F ≠ 0 := by
  have (i : ι) := finitePresentation_of_finite X.A (M i)
  induction n with
  | zero =>
    exact ⟨v 0, hv 0, by simpa using hU, fun i x m z => (H i x m).ne_bot (finrank_eq_zero.2 (span_eq_bot.2 (Set.forall_mem_range.2 (Fin.forall_fin_one.2 z))))⟩
  | succ n ih =>
    have fin (i) : {x ∈ Z i | rankAt x.ideal (L i ∘ v) ≤ min n (d x) + 1}.Finite := finite_isolated (hZ i) (fun _ => And.left) fun y m => by
      obtain ⟨⟨a, ha, h⟩, b, hb, h'⟩ := And.intro (rankAt_nearby y.ideal (L i ∘ v)) (hd y)
      refine ⟨_, y.isPrime.mul_notMem ha hb, fun x ⟨_, _⟩ l => by_contra fun c => ?_⟩
      have := h x.ideal l.le (mt (Ideal.mul_mem_right _ _) c)
      have := h' x l (mt (Ideal.mul_mem_left _ _) c)
      have := H i y m
      omega
    have avoid (u) (m : u ∈ U) : ∀ᶠ t : k in cofinite, ∃ j : Fin (n + 1), v j.succ - t ^ (j.1 + 1) • v 0 ∉ u := by
      by_cases z : v 0 ∈ u
      · obtain ⟨j, h⟩ := (Fin.exists_fin_succ.1 (hU u m)).resolve_left (not_not.2 z)
        exact .of_forall fun t => ⟨j, (u.sub_mem_iff_left (u.smul_mem _ z)).not.2 h⟩
      refine Set.Subsingleton.finite fun s hs t ht => by_contra fun c => z ((u.smul_mem_iff (sub_ne_zero.2 c)).1 ?_)
      simpa [sub_smul] using sub_mem (not_exists_not.1 ht 0) (not_exists_not.1 hs 0)
    obtain ⟨t, avoid, ht⟩ := Eventually.exists <| (finU.eventually_all.2 avoid).and <| eventually_all.2 fun i => (fin i).eventually_all.2 fun x m =>
      (algebraMap k x.ideal.ResidueField).injective.tendsto_cofinite.eventually <|
      eventually_span_le (fun j => (1 : x.ideal.ResidueField) ⊗ₜ[X.A] (L i ∘ v) j) fun h => by
        have := m.2
        rw [rankAt, finrank_span_eq_card h, Fintype.card_fin] at this
        omega
    refine ih (fun j => v j.succ - t ^ (j.1 + 1) • v 0) (fun _ => sub_mem (hv _) (V.smul_mem _ (hv _))) avoid fun i x m => ?_
    have e (j : Fin (n + 1)) : (1 : x.ideal.ResidueField) ⊗ₜ[X.A] L i (v j.succ - t ^ (j.1 + 1) • v 0) =
        1 ⊗ₜ L i (v j.succ) - algebraMap k x.ideal.ResidueField t ^ (j.1 + 1) • 1 ⊗ₜ L i (v 0) := by
      rw [map_sub, map_smul, tmul_sub, tmul_smul, ← map_pow, algebraMap_smul]
    rw [Function.comp_def, rankAt, funext e]
    obtain l | l := le_or_gt (rankAt x.ideal (L i ∘ v)) (min n (d x) + 1)
    · exact lt_of_le_of_lt (by omega) ((H i x m).trans_le (finrank_mono (ht i x ⟨m, l⟩)))
    refine Nat.lt_of_add_lt_add_right (l.trans_le ((finrank_mono (span_le_shift _ (algebraMap k _ t))).trans ?_))
    exact (finrank_add_le_finrank_add_finrank ..).trans (Nat.add_le_add_left ((finrank_span_le_card {_}).trans (by simp)) _)

variable (X) in
def IsOrbifoldAmple (θ : X.G) : Prop := ∀ (y : X.Point) (g : X.G), ∃ m n : ℕ, 0 < m ∧ m • g + n • θ ∈ y.cone

variable {θ g : X.G}

theorem IsOrbifoldAmple.of_span (h : IsOrbifoldAmple X θ) {x : X.Point} (m : g ∈ AddSubgroup.closure (x.cone : Set X.G)) : ∃ n : ℕ, g + n • θ ∈ x.cone := by
  induction m using AddSubgroup.closure_induction'' with
  | mem g m => exact ⟨0, by simpa⟩
  | neg_mem g m =>
    obtain ⟨_ | i, n, pos, h⟩ := h x (-g)
    · omega
    exact ⟨n, by convert add_mem h (nsmul_mem (S := x.cone) m i) using 1; module⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => exact a.elim fun m a => b.elim fun n b => ⟨m + n, by convert add_mem a b using 1; module⟩

variable [Algebra.FiniteType k X.A] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (amp : IsOrbifoldAmple X θ) (gen : X.Generated θ)
include hp amp gen

theorem exists_jets : ∃ N, 0 < N ∧ ∀ (x : X.Point) (f : X.Form), f.deg ∈ AddSubgroup.closure (x.cone : Set X.G) →
    ∃ u ∉ x.ideal, ∃ b ∉ x.ideal, b • jet k (u * f.val) ∈ span X.A (jet k '' X.deg (N • θ)) := by
  have := Algebra.FiniteType.isNoetherianRing k X.A
  let T (n : ℕ) := span X.A (jet k '' (X.deg ((p * n) • θ) : Set X.A))
  obtain ⟨N, stable⟩ := WellFoundedGT.monotone_chain_condition (partialSups T)
  refine ⟨p * (N + 1), Nat.mul_pos hp.1.pos N.succ_pos, fun x f m => ?_⟩
  obtain ⟨n, h⟩ := amp.of_span (neg_mem m)
  obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n hp.1.pos)
  obtain ⟨u, hu, nu⟩ := add_mem h (gen.nsmul i x)
  have le : partialSups T N ≤ x.near (T (N + 1)) := partialSups_le _ _ _ fun n l => span_le.2 <| Set.image_subset_iff.2 fun a m => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
    obtain ⟨u, hu, nu⟩ := gen.nsmul (i + 1) x
    exact ⟨⟨_, _, X.pow_mem hu p⟩, mt (x.isPrime.mem_of_pow_mem p) nu, subset_span ⟨_, X.mul_mem (X.pow_mem hu p) m (by module),
      by simp [← Nat.cast_smul_eq_nsmul k p]⟩⟩
  obtain ⟨b, nb, h⟩ := le ((stable _ (le_max_left N n)).ge (le_partialSups_of_le T (le_max_right N n)
    (subset_span ⟨_, X.mul_mem hu f.mem (by rw [e]; module), rfl⟩)))
  exact ⟨u, nu, _, nb, h⟩

theorem bertini [IsAlgClosed k] [AddGroup.FG X.G] [Finite ι] (J : ι → Ideal X.A) : ∃ N, 0 < N ∧ ∀ U : Set (Submodule k X.A), U.Finite →
    (∀ u ∈ U, ∃ F ∈ X.deg (N • θ), F ∉ u) →
    ∃ F ∈ X.deg (N • θ), (∀ u ∈ U, F ∉ u) ∧ ∀ i, ∀ x ∈ X.zeros (J i), ∀ b ∉ x.ideal, b * F ∉ J i ⊔ x.ideal ^ 2 := by
  have := Algebra.FiniteType.isNoetherianRing k X.A
  refine (exists_jets p amp gen).imp fun N => .imp_right fun all U fin hU => ?_
  choose! w hw nw using hU
  obtain ⟨n, v, hv, hU, sp⟩ : ∃ (n : ℕ) (v : Fin (n + 1) → X.A), (∀ i, v i ∈ X.deg (N • θ)) ∧ (∀ u ∈ U, ∃ j, v j ∉ u) ∧
      span X.A (jet k '' X.deg (N • θ)) ≤ span X.A (jet k '' .range v) := by
    obtain ⟨s, l, e⟩ := (fg_span_iff_fg_span_finset_subset (R := X.A) (jet k '' (X.deg (N • θ) : Set X.A))).1 (IsNoetherian.noetherian _)
    obtain ⟨t, l, f, e'⟩ := s.finite_toSet.exists_subset_finite_image_eq l
    obtain ⟨n, v, -, r⟩ := (f.union (fin.image w)).fin_param
    have le : t ∪ w '' U ⊆ .range (Fin.cons 0 v) := by simp only [Fin.range_cons, r, Set.subset_insert]
    refine ⟨n, Fin.cons 0 v, Fin.cases (zero_mem _) fun i => Set.union_subset l (Set.image_subset_iff.2 hw) (r.le ⟨i, rfl⟩),
      fun u m => Set.exists_range_iff (p := (· ∉ u)) |>.1 ⟨_, le (.inr ⟨u, m, rfl⟩), nw u m⟩, ?_⟩
    rw [e, ← e']; exact span_mono (Set.image_mono (Set.subset_union_left.trans le))
  let L (J : Ideal X.A) : X.A →ₗ[k] _ := (jets k J).mkQ.restrictScalars k ∘ₗ jet k
  have key (x : X.Point) {J} (l : J ≤ x.ideal) (f : X.Form) (d : f.deg ∈ AddSubgroup.closure (x.cone : Set X.G))
      (n : ¬ ∃ b ∉ x.ideal, b * f.val ∈ J ⊔ x.ideal ^ 2) {M : Type} [AddCommGroup M] [Module X.A M] (φ : _ →ₗ[X.A] M) (z : ∀ u, φ (L J (u * f.val)) = 0) :
      rankAt x.ideal (φ ∘ L J ∘ v) < rankAt x.ideal (L J ∘ v) := by
    obtain ⟨u, hu, b, hb, m⟩ := all x f d
    refine rankAt_map_lt φ ⟨b, hb, ?_⟩ (fun e => n ?_) (z u)
    · have := mem_map_of_mem (f := (jets k J).mkQ) (sp m)
      rwa [map_span, ← Set.range_comp, ← Set.range_comp] at this
    obtain ⟨c, hc, m⟩ := (jet_eq_zero l).1 e
    exact ⟨_, x.isPrime.mul_notMem hc hu, by rwa [mul_assoc]⟩
  have pos (x : X.Point) : 0 < rankAt x.ideal (L x.ideal ∘ v) := Nat.zero_lt_of_lt <|
    key x le_rfl 1 (zero_mem _) (by simp [sup_eq_left.2 (x.ideal.pow_le_self two_ne_zero)]) (M := X.A) 0 fun _ => rfl
  have mono {I J : Ideal X.A} (l : I ≤ J) : jets k I ≤ jets k J := span_mono (Set.image_mono l)
  refine (exists_basic (fun i => L (J i)) (fun i => isClosed_zeros (J i)) (fun x => rankAt x.ideal (L x.ideal ∘ v) - 1) (fun y => ?_) fin v hv hU
    fun i x l => min_lt_of_right_lt ((Nat.sub_one_lt (pos x).ne').trans_le (rankAt_map_le (v := L (J i) ∘ v) (factor (mono l))))).imp
    fun F ⟨a, b, c⟩ => ⟨a, b, fun i x l b n m => c i x l ((jet_eq_zero l).2 ⟨b, n, m⟩)⟩
  obtain ⟨a, ha, upper⟩ := rankAt_le_nearby y.ideal (L y.ideal ∘ v)
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 ‹_›
  obtain ⟨s, l, e⟩ := (fg_span_iff_fg_span_finset_subset (R := ℤ) (y.cone : Set X.G)).1 (IsNoetherian.noetherian _)
  choose! c hc nc using fun g (m : g ∈ s) => Point.mem_cone.1 (l m)
  refine ⟨a * ∏ g ∈ s, c g, y.isPrime.mul_notMem ha (y.ideal.primeCompl.prod_mem nc), fun x lt n => ?_⟩
  obtain ⟨f, m, nf⟩ := exists_form fun h => lt.not_ge (le_of_jets (p := x.ideal) (q := y.ideal) lt.le (Ideal.map_le_iff_le_comap.2 h))
  refine Nat.sub_lt_sub_right (pos x) (lt_of_lt_of_le (key x (J := y.ideal) lt.le f ?_ (mem_local.not.1 nf) (factor (mono (J := x.ideal) lt.le)) fun u => ?_)
    (upper _ lt.le (mt (Ideal.mul_mem_right _ _) n)))
  · rw [← span_int_eq_addSubgroupClosure]
    exact span_mono (s := (s : Set X.G)) (t := x.cone) (fun g m => ⟨_, hc g m, fun h => n (Ideal.mul_mem_left _ _ (Ideal.prod_mem _ m h))⟩)
      (e.le (subset_span ⟨_, f.mem, fun h => nf (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left h))⟩))
  · exact (Quotient.mk_eq_zero _).2 (subset_span ⟨_, Ideal.mul_mem_left _ u m, rfl⟩)

end ArthurParameters.Cut.Orbifold₂
