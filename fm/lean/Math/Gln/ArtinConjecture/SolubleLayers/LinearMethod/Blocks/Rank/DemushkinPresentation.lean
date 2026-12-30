import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.Demushkin
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank.EulerCharacteristicDuality
open Function Filter Topology Lovasz Matrix
variable {G Λ k n J M M' : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [Fintype k] [Fintype n] [DecidableEq n]
  [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] {ρ : G → n → n → Λ} {τ : J → n → Λ} {N : ℕ}

def Coc (ρ : G → n → n → Λ) (h : G × n → M) : Prop :=
  (∀ a b i, h (a * b, i) = h (a, i) + ∑ j, ρ a i j • h (b, j)) ∧ ∀ i, IsLocallyConstant fun g => h (g, i)

omit [DecidableEq n] in
theorem Coc.map {h : G × n → M} (c : Coc ρ h) (f : M →ₗ[Λ] M') : Coc ρ (f ∘ h) := ⟨by simp [c.1], fun i => (c.2 i).comp f⟩
omit [DecidableEq n] in
theorem Coc.comap {h : G × n → M} {f : M →ₗ[Λ] M'} (hf : Injective f) (c : Coc ρ (f ∘ h)) : Coc ρ h :=
  ⟨fun a b i => hf (by simpa using c.1 a b i), fun i => .desc _ f (c.2 i) hf⟩

variable (ρ M) in
def matrixCocycles (S : Type) [Ring S] [Module S M] [SMulCommClass S Λ M] : Submodule S (G × n → M) where
  carrier := {h | Coc ρ h}
  zero_mem' := ⟨by simp, fun _ => .const 0⟩
  add_mem' c d := ⟨by simp [c.1, d.1, Finset.sum_add_distrib, add_add_add_comm], fun i => (c.2 i).add (d.2 i)⟩
  smul_mem' s _ c := ⟨by simp [c.1, Finset.smul_sum, smul_comm s], fun i => (c.2 i).comp (s • ·)⟩

variable (τ M) in
def rel : AddSubgroup (n → M) := .closure (Set.range fun (a : J × M) i => τ a.1 i • a.2)

omit [Fintype n] [DecidableEq n] in
theorem sum_mem_rel (j : k → J) (y : k → M) : (fun i => ∑ l, τ (j l) i • y l) ∈ rel M τ := by
  rw [← Finset.sum_fn]; exact sum_mem fun l _ => AddSubgroup.subset_closure ⟨(j l, y l), rfl⟩

omit [Fintype n] [DecidableEq n] in
theorem index_quot (T : Submodule Λ M) : (rel (M ⧸ T) τ).index = (rel M τ ⊔ (T.mkQ.toAddMonoidHom.compLeft n).ker).index := by
  rw [← AddSubgroup.comap_map_eq, AddSubgroup.index_comap_of_surjective _ T.mkQ_surjective.comp_left, rel, rel, AddMonoidHom.map_closure,
    ← Set.range_comp, ← (surjective_id.prodMap T.mkQ_surjective).range_comp]; rfl

variable (ρ τ N M) in
def Euler : Prop := Nat.card {h : G × n → M // Coc ρ h} = Nat.card M ^ N * (rel M τ).index

variable (ρ M) in
def Gens (x : k → G × n) : Prop := ∀ h : G × n → M, Coc ρ h → (∀ i, h (x i) = 0) → h = 0

variable (ρ M) in
def Rels (x : k → G × n) (B : n → k → Λ) : Prop := ∀ y : k → M, (∀ i, ∑ l, B i l • y l = 0) ↔ ∃ h, Coc ρ h ∧ ∀ l, h (x l) = y l

theorem exists_finite [Finite Λ] [CompactSpace G] {x : Fin (N + Nat.card n) → G × n}
    (E : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Euler M ρ τ N ∧ Gens M ρ x) (j : n → J) :
    ∃ B : n → _ → Λ, (∀ (M : Type) [AddCommGroup M] [Module Λ M], Gens M ρ x ∧ Rels M ρ x B) ∧ (τ = 0 → ∀ i l, B i l = 0) ∧
      ∀ v : n → Λ, ∃ y : _ → Λ, ∀ i, ∑ l, B i l * y l = (of (τ ∘ j)).det * v i := by
  obtain ⟨B, u, P, hu⟩ := LineModel.exists_relations (Λ := Λ) (l := n) (r := Empty) (t := x) (F := fun M _ _ => matrixCocycles M ρ ℤ)
    ⟨fun f _ c => Coc.map c f, fun _ _ hf c => Coc.comap hf c, fun c e => (E _).2 _ c e⟩ 0
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _) fun M _ _ _ T => by
      have : Finite {h : G × n → M ⧸ T // Coc ρ h} := Nat.finite_of_card_ne_zero <| by
        rw [(E _).1]; exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite
      obtain ⟨s, hs⟩ := T.mkQ_surjective.hasRightInverse
      let f (a : {h : G × n → M ⧸ T // Coc ρ h} × (Fin (N + Nat.card n) → T)) (i) := s (a.1.1 (x i)) + a.2 i
      refine ((Nat.card_mono (Set.finite_range f) ?_).trans (Finite.card_range_le f)).trans ?_
      · rintro y ⟨-, b, hb, e⟩
        exact ⟨(⟨b, hb⟩, fun i => ⟨y i - s (b (x i)), (Submodule.Quotient.eq T).1 ((hs _).trans (e i)).symm⟩), by ext; simp [f]⟩
      have h1 := (index_quot (τ := τ) T).trans_le (AddSubgroup.index_antitone le_sup_left)
      show _ ≤ Nat.card {h : G × n → M // Coc ρ h} * _
      rw [Nat.card_prod, (E _).1, (E _).1, Nat.card_fun, T.card_eq_card_quotient_mul_card, Nat.card_fin]
      grw [h1]; exact le_of_eq (by ring)
  have h1 (M : Type) [AddCommGroup M] [Module Λ M] (y : _ → M) : mvec (fromRows B (0 : Matrix Empty _ Λ)) y = 0 ↔ ∀ i, ∑ l, B i l • y l = 0 := by
    simp [funext_iff, mvec]
  let β (M : Type) [AddCommGroup M] [Module Λ M] : (Fin (N + Nat.card n) → M) →+ n → M :=
    .mk' (fun y i => ∑ l, B i l • y l) fun _ _ => by ext; simp [Finset.sum_add_distrib]
  have rg (M : Type) [AddCommGroup M] [Module Λ M] : rel M (fun l i => B i l) = (β M).range := le_antisymm
    ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun a => ⟨Pi.single a.1 a.2, by simp [β, Pi.single_apply]⟩))
    (by rintro _ ⟨y, rfl⟩; exact sum_mem_rel (τ := fun l i => B i l) id y)
  have ix (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] : (rel M fun l i => B i l).index = (rel M τ).index := by
    have a := (β M).ker.card_mul_index
    have b : Nat.card (β M).ker = _ := (Nat.card_congr ((Equiv.subtypeEquivRight fun y => funext_iff.trans (h1 M y).symm).trans ((P M).equiv _))).trans (E M).1
    rw [b, AddSubgroup.index_ker, Nat.card_fun, Nat.card_fin, pow_add, ← Nat.card_fun, ← (β M).range.index_mul_card, ← mul_assoc] at a
    rw [rg]; exact (mul_left_cancel₀ (pow_ne_zero _ Nat.card_pos.ne') (mul_right_cancel₀ Nat.card_pos.ne' a)).symm
  refine ⟨B, fun M _ _ => ?_, fun e i l => ?_, fun v => ?_⟩
  · have fin {I : Type} (h : I → M) (f : (Set.range h).Finite) : ∃ (T : Submodule Λ M) (_ : Finite T) (h' : I → T), T.subtype ∘ h' = h :=
      have := Module.Finite.span_of_finite Λ f
      ⟨.span Λ (Set.range h), Module.finite_of_finite Λ, fun i => ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
    have fin' (h : G × n → M) (c : Coc ρ h) := fin h ((Set.finite_iUnion fun i => (c.2 i).range_finite).subset
      (Set.range_subset_iff.2 fun g => Set.mem_iUnion.2 ⟨g.2, g.1, rfl⟩))
    refine ⟨fun h c e => ?_, fun y => ⟨fun e => ?_, fun ⟨h, c, e⟩ i => ?_⟩⟩
    · obtain ⟨T, _, h, rfl⟩ := fin' h c
      rw [(E T).2 h (c.comap T.injective_subtype) fun i => Subtype.ext (e i)]; rfl
    · obtain ⟨T, _, y, rfl⟩ := fin y (Set.finite_range y)
      have := (h1 T y).2 fun i => Subtype.ext (by simpa using e i)
      exact ⟨_, Coc.map ((P T).mapsTo this) T.subtype, fun l => congrArg T.subtype (hu T y this l)⟩
    · obtain ⟨T, _, h, rfl⟩ := fin' h c
      obtain ⟨z, hz, rfl⟩ := (P T).surjOn (c.comap T.injective_subtype)
      simpa only [← e, Function.comp, hu T z hz, map_sum, map_smul, map_zero] using congrArg T.subtype ((h1 T z).1 hz i)
  · have := (rel Λ fun l i => B i l).card_mul_index
    rw [ix, show rel Λ τ = ⊥ by simp [rel, e, ← Pi.zero_def], AddSubgroup.index_bot, mul_eq_right₀ Nat.card_pos.ne', AddSubgroup.card_eq_one] at this
    simpa using congrFun (AddSubgroup.mem_bot.1 (this.le (AddSubgroup.subset_closure ⟨(l, 1), rfl⟩))) i
  · let T : Submodule Λ Λ := Ideal.span {(of (τ ∘ j)).det}
    have ker (v : n → Λ) : v ∈ (T.mkQ.toAddMonoidHom.compLeft n).ker ↔ ∀ i, (of (τ ∘ j)).det ∣ v i :=
      funext_iff.trans (forall_congr' fun i => (Submodule.Quotient.mk_eq_zero T).trans Ideal.mem_span_singleton)
    have := ix (Λ ⧸ T)
    rw [index_quot, index_quot, sup_of_le_left (a := rel Λ τ) fun v hv => ?_, ← ix, rg] at this
    · exact Exists.imp (fun _ => congrFun) ((eq_of_le_of_not_lt le_sup_left fun h => (AddSubgroup.index_strictAnti h).ne this).ge
        (AddSubgroup.mem_sup_right ((ker _).2 fun i => dvd_mul_right _ (v i))))
    choose w hw using (ker v).1 hv
    rw [show v = (of (τ ∘ j)).det • w from funext hw, ← det_transpose, ← mulVec_cramer]
    exact sum_mem_rel j _

omit [DecidableEq n] in
theorem exists_gens [Nonempty n] (P : Ideal Λ) [hP : P.IsMaximal] [Finite (Λ ⧸ P)] (E : Euler (Λ ⧸ P) ρ τ N) : ∃ x : Fin (N + Nat.card n) → G × n,
    ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], P ≤ (Module.annihilator Λ M).radical → Gens M ρ x := by
  let _ := Ideal.Quotient.field P
  let V := matrixCocycles (Λ ⧸ P) ρ (Λ ⧸ P)
  have : Finite V := Nat.finite_of_card_ne_zero (E.trans_ne (mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') AddSubgroup.index_ne_zero_of_finite))
  have h1 : Nat.card V ≤ _ := E.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (AddSubgroup.index_dvd_card _)))
  rw [Module.natCard_eq_pow_finrank (K := Λ ⧸ P) (V := V), Nat.card_fun, ← pow_add, Nat.pow_le_pow_iff_right Finite.one_lt_card] at h1
  obtain ⟨x, -, H⟩ := Demushkin.exists_points (V := V) (fun g : G × n => LinearMap.proj g ∘ₗ V.subtype) (fun z hz => Subtype.ext (funext hz)) rfl
  refine ⟨extend (Fin.castLE h1) x Classical.ofNonempty, fun M _ _ _ le h c h0 => ?_⟩
  let T := Submodule.span Λ (Set.range h)
  let h' (g) : T := ⟨h g, Submodule.subset_span ⟨g, rfl⟩⟩
  rcases subsingleton_or_nontrivial T with _ | _
  · exact funext fun g => congrArg Subtype.val (Subsingleton.elim (h' g) 0)
  obtain ⟨W, hW⟩ := IsCoatomic.exists_coatom (Submodule Λ T)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hW)
  obtain rfl := hP.eq_of_le hI.ne_top (le.trans (hI.isPrime.radical_le_iff.2 ((T.subtype.annihilator_le_of_injective T.injective_subtype).trans
    ((W.mkQ.annihilator_le_of_surjective W.mkQ_surjective).trans (e.annihilator_eq.trans Ideal.annihilator_quotient).le))))
  let f := e.toLinearMap ∘ₗ W.mkQ
  have h2 := H ⟨_, (Coc.comap (h := h') T.injective_subtype c).map f⟩ fun i =>
    (congrArg f (Subtype.ext ((congrArg h ((Fin.castLE_injective h1).extend_apply x _ i)).symm.trans (h0 _)) : h' (x i) = 0)).trans f.map_zero
  refine (hW.1 (top_unique ?_)).elim
  rw [← (Submodule.span_range_subtype_eq_top_iff T fun g => (h' g).2).2 rfl, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero W).1 (e.map_eq_zero_iff.1 (congrFun (congrArg Subtype.val h2) g))

variable {C : Type} [NormedField C] [IsUltrametricDist C] {Λ : Subring C} [CompactSpace Λ] [CompactSpace G] [Nonempty n] {ρ : G → n → n → Λ} {τ : J → n → Λ}

def Near (ρ : G → n → n → Λ) (δ : ℝ) (h : G × n → C) : Prop := (∀ g, ‖h g‖ ≤ 1) ∧
  (∀ a b i, dist (h (a * b, i)) (h (a, i) + ∑ j, ρ a i j * h (b, j)) < δ) ∧ ∀ i a, ∀ᶠ b in 𝓝 a, dist (h (b, i)) (h (a, i)) < δ

theorem exists_levels (le : ∀ a : Λ, ‖a.1‖ ≤ 1) (E : ∀ δ > 0, ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M],
    (∀ a : Λ, ‖a.1‖ < δ → ∀ m : M, a • m = 0) → Euler M ρ τ N) (j : n → J) : ∃ x : Fin (N + Nat.card n) → G × n, ∀ η > 0,
    ∃ B W : n → Fin (N + Nat.card n) → Λ, (τ = 0 → ∀ i l, dist (B i l) 0 < η) ∧
    (∀ a i, dist (∑ l, B i l * W a l) ((of (τ ∘ j)).det * (Pi.single a 1 : n → Λ) i) < η) ∧ ∀ δ ≥ η,
    (∀ h h', Near ρ δ h → Near ρ δ h' → (∀ l, dist (h (x l)) (h' (x l)) < δ) → ∀ g, dist (h g) (h' g) < δ) ∧
    ∀ y : _ → C, (∀ l, ‖y l‖ ≤ 1) → ((∀ i, dist (∑ l, B i l * y l) 0 < δ) ↔ ∃ h, Near ρ δ h ∧ ∀ l, dist (h (x l)) (y l) < δ) := by
  have sm (a : Λ) (y : C) : ‖a • y‖ ≤ ‖y‖ := (norm_mul_le_of_le (le a) le_rfl).trans_eq (one_mul _)
  let T (δ : ℝ) (h : 0 < δ) : Submodule Λ C := ⟨⟨⟨{y | ‖y‖ < δ}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)⟩, by simpa⟩,
    fun a y => (sm a y).trans_lt⟩
  have ex (δ : ℝ) (h : 0 < δ) : ∃ I : Ideal Λ, Finite (Λ ⧸ I) ∧ ∀ a, a ∈ I ↔ ‖a.1‖ < δ :=
    ⟨(T δ h).comap (Algebra.linearMap Λ C), AddSubgroup.quotient_finite_of_isOpen _ (isOpen_lt continuous_subtype_val.norm continuous_const), fun _ => .rfl⟩
  obtain ⟨P, _, hP⟩ := ex 1 one_pos
  have : P.IsPrime := ⟨by simp [Ideal.eq_top_iff_one, hP], fun {a b} => by
    simp only [hP, Subring.coe_mul, norm_mul]; contrapose!; exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2⟩
  have := Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain _)
  obtain ⟨x, D⟩ := exists_gens P (E 1 one_pos _ fun a h => Module.mem_annihilator.1 (Ideal.annihilator_quotient.ge ((hP a).2 h)))
  refine ⟨x, fun η h0 => ?_⟩
  obtain ⟨I, _, hI⟩ := ex η h0
  let π := Ideal.Quotient.mk I
  have hπ : Surjective π := Ideal.Quotient.mk_surjective
  have eπ (a b : Λ) : dist a b < η ↔ π a = π b := by rw [Ideal.Quotient.eq, hI, dist_eq_norm]; rfl
  obtain ⟨B, H, z, s⟩ := exists_finite (ρ := fun g i j => π (ρ g i j)) (τ := fun j i => π (τ j i)) (x := x) (fun M _ _ _ => by
    let _ := Module.compHom M π
    have k (a : Λ) (h : ‖a.1‖ < η) (m : M) : a • m = 0 := smul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2 ((hI a).2 h)) m
    exact ⟨E η h0 M k, D M fun a h => (exists_pow_lt_of_lt_one h0 ((hP a).1 h)).imp fun _ h => Module.mem_annihilator.2 (k _ (by simpa using h))⟩) j
  choose W hW using fun a => s fun i => π ((Pi.single a 1 : n → Λ) i)
  obtain ⟨B, rfl⟩ := hπ.comp_left.comp_left B
  obtain ⟨W, rfl⟩ := hπ.comp_left.comp_left W
  refine ⟨B, W, fun e i l => (eπ _ _).2 (z (by subst e; rfl) i l), fun a i => by rw [eπ, map_sum, map_mul π (det _), RingHom.map_det]; exact hW a i, fun δ hδ => ?_⟩
  let O : Submodule Λ C := ⟨⟨⟨{y | ‖y‖ ≤ 1}, fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)⟩, by simp⟩, fun a y => (sm a y).trans⟩
  obtain ⟨M, _, _, q, sur, e⟩ : ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Λ M) (q : O →ₗ[Λ] M), Surjective q ∧ ∀ a b, q a = q b ↔ dist a.1 b.1 < δ :=
    ⟨_, _, _, ((T δ (h0.trans_le hδ)).comap O.subtype).mkQ, Submodule.mkQ_surjective _, fun a b => by rw [dist_eq_norm]; exact Submodule.Quotient.eq _⟩
  obtain ⟨H1, H2⟩ : Gens M ρ x ∧ Rels M ρ x B := by
    have : Module.IsTorsionBySet Λ M I := sur.forall.2 fun y a => by
      rw [← q.map_smul, ← q.map_zero, e]; exact (dist_zero_right _).trans_lt ((norm_mul_le_of_le le_rfl y.2).trans_lt ((mul_one _).trans_lt (((hI a).1 a.2).trans_le hδ)))
    let _ := this.module
    exact H M
  have lift {I : Type} (h : I → C) (b : ∀ i, ‖h i‖ ≤ 1) : ∃ h' : I → O, (fun i => (h' i).1) = h := ⟨fun i => ⟨h i, b i⟩, rfl⟩
  have c (h : G × n → O) : Near ρ δ (fun g => h g) ↔ Coc ρ (q ∘ h) := (and_iff_right fun g => (h g).2).trans (by
    simp only [Coc, Function.comp, ← q.map_smul, ← map_sum q, ← q.map_add, IsLocallyConstant.iff_eventually_eq, e, Submodule.coe_add, Submodule.coe_sum]; rfl)
  refine ⟨fun h h' a b k g => ?_, fun y b => ?_⟩
  · obtain ⟨h, rfl⟩ := lift h a.1
    obtain ⟨h', rfl⟩ := lift h' b.1
    exact (e _ _).1 (sub_eq_zero.1 (congrFun (H1 _ ((matrixCocycles M ρ ℤ).sub_mem ((c h).1 a) ((c h').1 b)) fun l => sub_eq_zero.2 ((e _ _).2 (k l))) g))
  obtain ⟨y, rfl⟩ := lift y b
  refine Iff.trans ?_ ((H2 fun l => q (y l)).trans ⟨fun ⟨h, a, k⟩ => ?_, fun ⟨h, a, k⟩ => ?_⟩)
  · simp only [← q.map_smul, ← map_sum q, ← q.map_zero, e, Submodule.coe_sum]; rfl
  · obtain ⟨h, rfl⟩ := sur.comp_left h; exact ⟨_, (c h).2 a, fun l => (e _ _).1 (k l)⟩
  · obtain ⟨h, rfl⟩ := lift h a.1; exact ⟨_, (c h).1 a, fun l => (e _ _).2 (k l)⟩

theorem finrank_eq [CompleteSpace C] (le : ∀ a : Λ, ‖a.1‖ ≤ 1) (E : ∀ δ > 0, ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M],
    (∀ a : Λ, ‖a.1‖ < δ → ∀ m : M, a • m = 0) → Euler M ρ τ N) (j : n → J) (Z : Submodule C (G → n → C))
    (hZ : ∀ z, z ∈ Z ↔ Continuous z ∧ ∀ a b i, z (a * b) i = z a i + ∑ j, ρ a i j * z b j) :
    (τ = 0 → Module.finrank C Z = N + Nat.card n) ∧ ((of (τ ∘ j)).det ≠ 0 → Module.finrank C Z = N) := by
  obtain ⟨x, H⟩ := exists_levels le E j
  choose! Bs Ws z s H using H
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ))
  have pos : ∀ᶠ η in (U : Filter ℝ), 0 < η := hU self_mem_nhdsWithin
  have sml {δ : ℝ} (h : 0 < δ) : ∀ᶠ η in (U : Filter ℝ), 0 < η ∧ η ≤ δ := hU (Ioc_mem_nhdsGT h)
  have lim {Y : Type} [MetricSpace Y] {f g : ℝ → Y} {a b} (h : ∀ η > 0, dist (f η) (g η) < η) (hf : Tendsto f U (𝓝 a)) (hg : Tendsto g U (𝓝 b)) : a = b :=
    dist_le_zero.1 (le_of_tendsto_of_tendsto (g := id) (hf.dist hg) (hU.trans nhdsWithin_le_nhds) (pos.mono fun η e => (h η e).le))
  have (f : ℝ → Λ) : ∃ a, Tendsto f U (𝓝 a) := ⟨_, (U.map f).le_nhds_lim⟩
  choose L hL using this
  let B : Matrix n (Fin (N + Nat.card n)) C := fun i l => L (Bs · i l)
  have tB (y : _ → C) (i) : Tendsto (fun η => ∑ l, Bs η i l * y l) U (𝓝 ((B *ᵥ y) i)) :=
    tendsto_finset_sum _ fun l _ => (tendsto_subtype_rng.1 (hL _)).mul_const _
  have scale {I : Type} [TopologicalSpace I] [CompactSpace I] (y : I → C) (c : Continuous y) :
      y = 0 ∨ ∃ a ≠ (0 : C), (∀ i, ‖a * y i‖ ≤ 1) ∧ ∃ i, a * y i = 1 := or_iff_not_imp_left.2 fun h => by
    obtain ⟨i, hi⟩ := ne_iff.1 h
    obtain ⟨m, -, hm⟩ := isCompact_univ.exists_isMaxOn ⟨i, trivial⟩ c.norm.continuousOn
    have := norm_pos_iff.1 ((norm_pos_iff.2 hi).trans_le (hm (Set.mem_univ i)))
    exact ⟨_, inv_ne_zero this, fun i => by rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ (hm trivial) (norm_nonneg _), m, inv_mul_cancel₀ this⟩
  let ev : Z →ₗ[C] Fin (N + Nat.card n) → C := ⟨⟨fun z l => uncurry z.1 (x l), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have fw (z : Z) : B *ᵥ ev z = 0 ∧ (ev z = 0 → z = 0) := by
    let _ : TopologicalSpace n := ⊥
    have : DiscreteTopology n := ⟨rfl⟩
    rcases scale (uncurry z.1) (continuous_prod_of_discrete_right.2 (continuous_pi_iff.1 ((hZ _).1 z.2).1)) with e | ⟨a, a0, b, g, hg⟩
    · simp [show z = 0 from Subtype.ext (congrArg Function.curry e)]
    have m := (hZ _).1 (a • z).2
    have nr (δ : ℝ) (h : 0 < δ) : Near ρ δ (uncurry (a • z).1) := ⟨b, fun a b i => (dist_eq_zero.2 (m.2 a b i)).trans_lt h,
      fun i g => Metric.continuous_iff'.1 (continuous_pi_iff.1 m.1 i) g δ h⟩
    refine ⟨(smul_eq_zero_iff_right a0).1 ((B.mulVec_smul a _).symm.trans (funext fun i => lim
      (fun η h => ((H η h η le_rfl).2 (a • ev z) fun l => b _).2 ⟨_, nr η h, fun l => (dist_self _).trans_lt h⟩ i) (tB _ i) tendsto_const_nhds)), fun e => ?_⟩
    have : dist (a * uncurry z.1 g) 0 < 1 := (H 1 one_pos 1 le_rfl).1 _ 0 (nr 1 one_pos) (by simp [Near]) (fun l => show dist (a * ev z l) 0 < 1 by simp [e]) g
    simp [hg] at this
  have rg : LinearMap.range ev = LinearMap.ker B.mulVecLin := le_antisymm (by rintro _ ⟨z, rfl⟩; exact (fw z).1) fun y hy => by
    rcases scale y continuous_of_discreteTopology with rfl | ⟨a, a0, b, -⟩
    · exact zero_mem _
    rw [← Submodule.smul_mem_iff _ a0] at hy ⊢
    have (δ : ℝ) (h : 0 < δ) : ∃ h, Near ρ δ h ∧ ∀ l, dist (h (x l)) ((a • y) l) < δ := by
      obtain ⟨η, e, k⟩ := ((sml h).and (eventually_all.2 fun i => Metric.tendsto_nhds.1 (tB (a • y) i) δ h)).exists
      exact ((H η e.1 δ e.2).2 _ b).1 (by rwa [show B *ᵥ (a • y) = 0 from hy] at k)
    choose! h nr e using this
    have cau {δ : ℝ} (d : 0 < δ) (g) : ∀ᶠ η in U, dist (h η g) (h δ g) < δ := (sml d).mono fun η k =>
      (H δ d δ le_rfl).1 _ _ ⟨(nr η k.1).1, fun a b i => ((nr η k.1).2.1 a b i).trans_le k.2, fun i a => ((nr η k.1).2.2 i a).mono fun _ h => h.trans_le k.2⟩
        (nr δ d) (fun l => (dist_triangle_max _ _ _).trans_lt (max_lt ((e η k.1 l).trans_le k.2) ((dist_comm _ _).trans_lt (e δ d l)))) g
    have (g : G × n) : ∃ v, Tendsto (h · g) U (𝓝 v) := CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun δ d =>
      ⟨Metric.ball (h δ g) δ, cau d g, fun _ a _ b => (dist_triangle_max _ _ _).trans_lt (max_lt a (Metric.mem_ball'.1 b))⟩⟩)
    choose v hv using this
    refine ⟨⟨curry v, (hZ _).2 ⟨continuous_pi fun i => Metric.continuous_iff'.2 fun g δ d => ((nr δ d).2.2 i g).mono fun g' k => ?_,
      fun a b i => lim (fun η k => (nr η k).2.1 a b i) (hv _) ((hv _).add (tendsto_finset_sum _ fun j _ => (hv _).const_mul _))⟩⟩,
      funext fun l => lim (fun η k => e η k l) (hv _) tendsto_const_nhds⟩
    have c (g : G × n) := (IsUltrametricDist.isClosed_ball (h δ g) δ).mem_of_tendsto (hv g) (cau d g)
    exact (dist_triangle_max _ _ _).trans_lt (max_lt (c (g', i)) ((dist_triangle_max _ _ _).trans_lt (max_lt k (Metric.mem_ball'.1 (c (g, i))))))
  have dim := B.mulVecLin.finrank_range_add_finrank_ker
  rw [← rg, LinearMap.finrank_range_of_inj (f := ev) ((injective_iff_map_eq_zero ev).2 fun z => (fw z).2), Module.finrank_fin_fun] at dim
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rwa [show B = 0 from Matrix.ext fun i l => congrArg Subtype.val (lim (fun η h => z η h e i l) (hL _) tendsto_const_nhds),
      mulVecLin_zero, LinearMap.range_zero, finrank_bot, zero_add] at dim
  rw [(Submodule.eq_top_iff_forall_basis_mem (p := LinearMap.range B.mulVecLin) (Pi.basisFun C n)).2 fun a => ?_, finrank_top, Module.finrank_pi, ← Nat.card_eq_fintype_card] at dim
  · omega
  refine (Submodule.smul_mem_iff _ (Subtype.coe_injective.ne e)).1 ⟨fun l => L (Ws · a l), funext fun i => ?_⟩
  refine (map_sum Λ.subtype (fun l => L (Bs · i l) * L (Ws · a l)) .univ).symm.trans ((congrArg Λ.subtype (lim (fun η h => s η h a i) (tendsto_finset_sum _ fun l _ => (hL (Bs · i l)).mul (hL (Ws · a l))) tendsto_const_nhds)).trans ?_)
  by_cases h : i = a <;> simp [h]

end ArtinSoluble.L.Blk.BlockBundleRank.EulerCharacteristicDuality
