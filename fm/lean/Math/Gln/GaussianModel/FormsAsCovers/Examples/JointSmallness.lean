import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Main

noncomputable section
namespace FormsAsCovers.Blur.JointSmallnessExamples
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal Different
open scoped Pointwise

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

def NoContact (S : Square L n) : Prop := ∀ (E : Type) [QuaternionForms.VField E] (z : S.F →ₒ E) h, ¬S.IsContact z h

theorem nearly_of {S : Square L n} (h : NoContact S) (A θ ε f) : S.Nearly A θ ε f :=
  fun _ _ _ _ _ _ => .of_forall fun _ E _ z g _ c => (h E z g c).elim

theorem not_thick {S : Square L n} (h : NoContact S) (A θ D) : S.length A θ D = 0 := by
  rw [Square.length_eq, S.G.eq_zero]; · rfl
  exact le_trans (b := S.im 1 D) (fun x m => ⟨x, m, by simp⟩) (Square.im_le_null (nearly_of h A θ 0 1) D)

theorem glues_of {S : Square L n} (h : NoContact S) (θ) {Ω : Type} (A : Ω → Set (Label n)) : S.Glues θ 0 A := fun D _ =>
  S.G.eq_zero <| le_sup_of_le_right <| Submodule.pi_mono fun ω _ =>
    le_iSup_of_le ((0, 0) : ℝ × ℝ) <| le_iSup₂_of_le (S.theta (0, 0)) ⟨(Square.IsDenom.theta le_rfl).mem, nearly_of h _ _ _ _⟩ (by rw [add_sub_cancel_left])

theorem small_of {S : Square L n} (h : NoContact S) {G ℒ : Type} [Group G] [Preorder ℒ] [OrderBot ℒ] (𝓒 : Cells n G ℒ) : 𝓒.IsSmall S 0 :=
  ⟨fun _ _ _ _ _ _ _ => ⟨0, le_rfl, 1, ⟨S.one_mem, nearly_of h _ _ _ _⟩, 0, ⟨zero_mem _, nearly_of h _ _ _ _⟩, by rw [add_zero]; exact .one⟩, le_rfl, fun _ _ => glues_of h _ _⟩

theorem one_not {S : Square L n} {E : Type} [QuaternionForms.VField E] {z : S.F →ₒ E} {h A} (m : h ∈ A) (c : S.IsContact z h) : ¬S.Nearly A 1 0 1 := fun k => by
  obtain ⟨i, l⟩ := (k 1 (map_one _) 0 one_pos (1 / 2) one_half_pos).exists
  have := l h m c
  norm_num [QuaternionForms.rks_one] at this

variable [NeZero (2 * frank n - 2)]

theorem primes : ∃ᶠ q in atTop, ∃ (_ : Fact q.Prime) (ι : Fld n →+* ℚ_[q]), IsLarge ι :=
  ((Hodge.frequently_prime n).and_eventually (eventually_isLarge n Bridge.two_le)).mono fun _ ⟨⟨p, ⟨ι⟩⟩, h⟩ => ⟨p, ι, h ι⟩

omit [NeZero (2 * frank n - 2)] in
theorem fits {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)
    {β : Set (Label n)} (h : β ∈ 𝓝 1) : ∃ U ∈ 𝓝 (1 : Label n), ∀ᶠ m in atTop, ∀ E ⊆ U, labels ι inj '' Different.level q (frank n) m * E ⊆ β := by
  obtain ⟨U, o, m, l⟩ := exists_open_nhds_one_mul_subset h
  refine ⟨U, o.mem_nhds m, ?_⟩
  have : labels ι inj ⁻¹' U ∈ 𝓝 1 := (o.preimage (continuous_labels ι inj)).mem_nhds (by simpa using m)
  exact (eventually_level this).mono fun _ k E e => (Set.mul_subset_mul (Set.image_subset_iff.2 k) e).trans l

variable (L) in
theorem joint {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)
    (large : ∀ p, IsLarge (ι p)) {G₀ : Set (GL (Fin n) 𝔸)} (s₀ : G₀ ⊆ special n) (c₀ : G₀.Countable) : ∃ c : Choice L n, G₀ ⊆ c.𝔾 ∧
      c.M.X.geometry.Uniform (ℕ → c.𝔾) ((frank n * frank n : ℕ) + 2) ∧ c.square.HasRatios ∧ c.square.HasMonomials ∧
      ∃ β ∈ 𝓝 1, ∀ m E (compact : IsCompact E) (off : ∀ p, E ⊆ away (ι p)), labels ι inj '' Different.level q (frank n) m * E ⊆ β →
        ∃ C, (cells m ι inj Bridge.two_le compact off).IsSmall c.square C := by
  choose G count steps dense using fun p => Different.exists_countable (ι p)
  obtain ⟨c, sub', hom, ratios, h⟩ := exists_choice L one_ne_zero (Set.union_subset s₀ Set.inter_subset_left) (c₀.union (((Set.countable_iUnion count).image Subtype.val).mono Set.inter_subset_right))
  have sub := Set.subset_union_right.trans sub'
  have mem {p g} (m : label (ι p) g ∈ G p) : label (ι p) g ∈ c.𝔾.subgroupOf (Label n) := sub ⟨label_special .., _, Set.mem_iUnion_of_mem p m, rfl⟩
  refine ⟨c, Set.subset_union_left.trans sub', hom, ratios, h.1, ?_⟩
  obtain ⟨β, m, sep⟩ := h.2
  obtain ⟨β', m', apart⟩ := c.square.exists_separated ratios
  exact ⟨_, inter_mem m m', fun m E compact off => isSmall ι inj _ compact off (β := β ∩ β') (isPure c.Q c.mem) one_ne_zero large
    (fun A x A' y => sep 1 one_pos A (x.trans Set.inter_subset_left) A' (y.trans Set.inter_subset_left)) (fun p i => mem (steps p i))
    (fun p g m => (dense p g m).imp fun _ => .imp_left mem) fun A x A' y i j k => apart A (x.trans Set.inter_subset_right) A' (y.trans Set.inter_subset_right) i j k 1⟩

end FormsAsCovers.Blur.JointSmallnessExamples
