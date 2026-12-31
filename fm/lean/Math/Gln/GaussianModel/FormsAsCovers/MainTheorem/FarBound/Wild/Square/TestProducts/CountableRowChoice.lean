import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.AbsorbingTower
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.EnoughThetaFunctions

namespace FormsAsCovers.Summit.Robustness.Polytopes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True FormsAsCovers.Blur.Equation FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Different
open Grand.Variety (late)
open scoped Pointwise

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]

variable {L n}

def Absorbs (c : Blur.ModuleRanks.Setup L n) (𝓡 : Set (Set (Op (Sht (matrices L) n)))) : Prop := ∀ ⦃p : Set (Op (Sht (matrices L) n)) → Prop⦄,
  (∀ l, c.M.X.tower.Terms l 0 (Variety.emb (Op (Sht (matrices L) n)) c.M.X.F '' ·) → ∀ᶠ R in l, p R) → ∃ δ > 0, ∀ R ∈ 𝓡, Variety.Cover.Tiny c.𝓖.factor.H δ R → p R

theorem absorbs_of {c : Blur.ModuleRanks.Setup L n} {𝓡}
    (h : c.M.X.tower.Terms (Blur.True.tinyMembersFilter ((ground c.𝓖).fibre c.𝓖).smallness.TinySet 𝓡) 0 (Variety.emb _ c.M.X.F '' ·)) : Absorbs c 𝓡 := fun p k => by
  obtain ⟨δ, z, sub⟩ := (hasBasis_biInf_principal' (p := fun δ : ℝ => δ > 0) (s := fun δ => {R ∈ 𝓡 | ((ground c.𝓖).fibre c.𝓖).smallness.TinySet δ R}) (fun a x b y =>
    ⟨min a b, lt_min x y, fun _ => And.imp_right (·.mono (min_le_left ..)), fun _ => And.imp_right (·.mono (min_le_right ..))⟩) ⟨1, one_pos⟩).eventually_iff.1 (k _ h)
  exact ⟨_, half_pos z, fun R m t => sub ⟨m, (((ground c.𝓖).fibre c.𝓖).tinySet_op (j := ()) z.le t).subset fun a i =>
    .inr ⟨a, i, Op.graph_inj.1 (by simp [Powers.Compositum.op]; rfl)⟩⟩⟩

variable (L)

set_option maxHeartbeats 1600000 in
theorem exists_absorbs {G : Set (GL (Fin n) 𝔸)} (sub : G ⊆ special n) (count : G.Countable) : ∃ 𝔾 : Subgroup (GL (Fin n) 𝔸), Countable 𝔾 ∧ 𝔾 ≤ special n ∧ G ⊆ 𝔾 ∧
    ∀ 𝓖 : Setting L n, Suits 𝓖 𝔾 → ∃ φ₀ ∈ thetas n, ∀ ⦃T : Set (Grand.Test (Fin n) ℝ)⦄ ⦃A : Set (Op (Sht (matrices L) n))⦄, T.Countable → A.Countable →
      ∀ (𝓡 : Set (Set (Op (Sht (matrices L) n)))) [Countable 𝓡], ∃ c : Ready L n, c.φ₀ = φ₀ ∧ c.𝔾 = 𝔾 ∧ c.𝓖 = 𝓖 ∧ T ⊆ c.V ∧ A ⊆ c.A ∧ Absorbs c.toSetup 𝓡 := by
  have two : 2 ≤ frank n := Bridge.two_le
  have z : (1 : ℕ) ≠ 0 := one_ne_zero
  obtain ⟨q, _, ι, inj, large, good⟩ := exists_primes (n := n)
  let φ := (Label n).subtype.comp (labels ι inj)
  have spec (g) : φ g ∈ special n := labels_mem (H := (special n).subgroupOf _) _ inj fun _ => label_special ..
  obtain ⟨G₁, c₁, sub₁, hom⟩ := Bridge.uniform_at L (place_ne (ι true) (ι false) (inj.ne nofun)) (good true) (good false)
  replace sub₁ : G₁ ⊆ special n := fun _ m => (group_le ι inj (sub₁ m)).elim fun g e => Set.mem_of_eq_of_mem e.symm (spec g)
  obtain ⟨G₂, c₂, sub₂, halves⟩ := Equation.exists_halves two
  choose Z cZ steps meets using fun p => Different.exists_countable (ι p)
  let G₃ := ⋃ p, Z p
  have c₃ : G₃.Countable := Set.countable_iUnion cZ
  obtain ⟨G₄, sub₄, c₄, dense⟩ := (TopologicalSpace.IsSeparable.of_subtype (special n : Set (GL (Fin n) 𝔸))).exists_countable_dense_subset
  obtain ⟨G₅, c₅, dense'⟩ := TopologicalSpace.exists_countable_dense (Special q (frank n))
  obtain ⟨𝔾, _, le, all⟩ : ∃ 𝔾 : Subgroup (GL (Fin n) 𝔸), Countable 𝔾 ∧ 𝔾 ≤ special n ∧
      G ∪ (G₁ ∪ (resGL n '' G₂ ∪ (special n ∩ Subtype.val '' G₃ ∪ (G₄ ∪ φ '' G₅)))) ⊆ 𝔾 := by
    have := (count.union <| c₁.union <| (c₂.image (resGL n)).union <| ((c₃.image Subtype.val).mono (Set.inter_subset_right (s := special n))).union <| c₄.union (c₅.image φ)).to_subtype
    refine ⟨.closure _, ?_, (Subgroup.closure_le _).2 (Set.union_subset sub <| Set.union_subset sub₁ <| Set.union_subset (Set.image_mono sub₂) <|
      Set.union_subset Set.inter_subset_left <| Set.union_subset sub₄ (Set.image_subset_iff.2 fun g _ => spec g)), Subgroup.subset_closure⟩
    simpa only [FreeGroup.closure_eq_range] using! (Set.countable_range (FreeGroup.lift (Subtype.val : ↥(G ∪ (G₁ ∪ (resGL n '' G₂ ∪ (special n ∩ Subtype.val '' G₃ ∪ (G₄ ∪ φ '' G₅))))) → _))).to_subtype
  have lin := le.trans special_le
  have det (g) (m : g ∈ 𝔾) := absDet_special g (le m)
  refine ⟨𝔾, ‹_›, le, fun _ m => all (.inl m), fun 𝓖 suits => ?_⟩
  obtain ⟨φ₀, m₀, T₂, t₂, interior⟩ := exists_interior 𝓖
  refine ⟨φ₀, m₀, fun T A₀ t₀ cA₀ 𝓡 _ => ?_⟩
  obtain ⟨T₇, t₇, divisor_small⟩ := exists_thetas (n := n) two
  obtain ⟨T₁, t₁, hom⟩ := hom 𝓖
  obtain ⟨T₃, t₃, rows⟩ := exists_rows two z fun _ => (Size.mixed z m₀).lower
  have t₄ : (⋃ Φ ∈ criterion n, Exponent.val '' Φ).Countable :=
    have h := (exists_generic_criterion n).choose_spec; h.1.biUnion fun Φ m => (h.2.1 Φ m).1.countable.image _
  obtain ⟨A, subA, cA, gen⟩ : ∃ A ⊇ A₀, A.Countable ∧ Powers.Generates (Op (ground 𝓖).k.lin) A :=
    let ⟨A, c, h⟩ := (ground 𝓖).exists_generates 𝓖; ⟨_, Set.subset_union_left, cA₀.union c, fun s => generated_mono (h s) Set.subset_union_right⟩
  obtain ⟨V, stable, l, M, absorbs⟩ := Blur.True.exists_hodge_absorbs 𝓡 two (ground 𝓖) lin det (fun g m => fixes_special g (le m)) suits
    (t₁.union <| t₂.union <| t₃.union <| t₄.union <| (Set.countable_range (mixed 1 · φ₀)).union ((countable_majorants n).union (t₇.union t₀))) cA
  simp only [Set.union_subset_iff] at l all
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₀⟩ := l
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ := all
  obtain ⟨Q, generated⟩ := exists_isGenerated M le
  obtain ⟨γ, eq⟩ : ∃ γ : ℕ → V, ∀ i, (γ i).1 = mixed 1 i φ₀ := ⟨fun i => ⟨_, l₅ ⟨i, rfl⟩⟩, fun _ => rfl⟩
  have mem (i) : (γ i).1 ∈ thetas n := eq i ▸ mixed_mem z m₀
  have local' := @hom _ _ _ _ _ M _ lin det suits l₁ a₁ (𝔾.comap φ) _ (restrict M (φ.subgroupComap 𝔾)) (φ.subgroupComap 𝔾) (fun _ => rfl)
    fun g m => (group_le ι inj m).elim fun h e => ⟨⟨h, show φ h ∈ 𝔾 from (congrArg (· ∈ 𝔾) e).mpr g.2⟩, Subtype.ext e⟩
  replace hom := hom M lin det suits l₁ a₁ id (fun _ => rfl) fun g _ => ⟨g, rfl⟩
  have facts := Q.facts mem gen (interior V l₂ γ fun i => ⟨_, gamma_mem z, eq i⟩)
  have tests (Φ) (m : Φ ∈ criterion n) (ψ) (k : ψ ∈ Φ) : ψ.val ∈ V := l₄ (Set.mem_biUnion m ⟨ψ, k, rfl⟩)
  replace halves := halves 𝔾 (fun g m => a₂ ⟨g, m, rfl⟩) (Size.mixed z m₀)
  have remote := Q.seesRemote mem l₆
  have isTrue := Q.isTrue mem z m₀ eq le halves tests remote
  obtain ⟨β, m, sep⟩ := Q.hasSeparation mem z m₀ eq le halves tests gen remote facts (Sound.true_hasFrames Q mem lin det hom (Lines.hasLineRatios M gen))
  obtain ⟨β', m', apart⟩ := (Q.square mem).exists_separated (Q.hasRatios mem gen)
  replace dense := dense.trans (closure_mono a₄)
  have inside {p g} (m : label (ι p) g ∈ Z p) : label (ι p) g ∈ 𝔾.subgroupOf (Label n) := a₃ ⟨label_special .., _, Set.mem_iUnion_of_mem p m, rfl⟩
  obtain ⟨Θ, terms, exhausts⟩ := divisor_small V M.countable l₇ m₀ γ eq
  refine ⟨{
    suits, generates := gen, Θ, terms, exhausts, φ₀, theta := m₀, eq, rows := rows V l₃, isTrue, interior := interior V l₂ γ fun i => ⟨_, gamma_mem z, eq i⟩
    M, Q, mem, le, dense, generated, uniform := hom, uniform' := local', settles := Diagonal.settles mem isTrue.tail, ratios := Q.hasRatios mem gen
    monomials := hasMonomials_of_modular Q mem (rows V l₃) (Q.isModular mem z m₀ eq) facts (isTrue.isHodge facts).generic
    divides := exists_divides Q mem le isTrue facts
    𝔎 := Special q (frank n), ℒ := fun m => Depth q (frank n) m, H := 𝔾.comap φ, ι := φ.subgroupComap 𝔾, incl := Subgroup.subtype _
    cells U near := ?_ }, rfl, rfl, rfl, l₀, subA, absorbs_of absorbs⟩
  obtain ⟨W, near, fits⟩ := JointSmallnessExamples.fits ι inj (inter_mem near (inter_mem m m'))
  obtain ⟨m, fits⟩ := fits.exists
  obtain ⟨E, sub, compact, one, off, sp, wide⟩ := exists_cell ι inj near
  replace fits := fits E sub
  have set : (Different.cells m ι inj two compact off).set ⊥ = labels ι inj '' Different.level q (frank n) m * E :=
    congrArg₂ (· * ·) rfl (Set.inter_univ E)
  obtain ⟨U', near, wide⟩ := wide _ ((isCell_level m).isOpen.mem_nhds (Subgroup.one_mem _))
  have shrinks : Tendsto (fun l : Depth q (frank n) m => labels ι inj '' l.cell) atTop (𝓝 1).smallSets := tendsto_smallSets_iff.2 fun U h =>
    have ⟨j, k⟩ := (eventually_level ((continuous_labels ι inj).tendsto' 1 1 (map_one _) h)).exists
    (eventually_ge_atTop (⟨_, (isCell_level m).inf (isCell_level j), inf_le_left⟩ : Depth q (frank n) m)).mono fun _ l => Set.image_subset_iff.2 fun _ i => k (l i).2
  refine ⟨m, _, set.le.trans (fits.trans Set.inter_subset_left), ⟨U', near, wide.trans set.ge⟩, fun g l => ?_, fun _ => rfl, ⟨1, one⟩,
    (Set.image_subset_iff.2 sp).trans dense, shrinks, isSmall _ inj _ compact _ (β := β ∩ β') (isPure Q mem) one_ne_zero large
      (fun A x A' y => sep 1 one_pos A (x.trans Set.inter_subset_left) A' (y.trans Set.inter_subset_left)) (fun p i => inside (steps p i))
      (fun p g m => (meets p g m).imp fun _ => .imp_left inside)
      (fun A x A' y i j k => apart A (x.trans Set.inter_subset_right) A' (y.trans Set.inter_subset_right) i j k 1) (fits.trans Set.inter_subset_right)⟩
  obtain ⟨x, i, k⟩ := dense'.exists_mem_open (l.isCell.isOpen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩
  exact ⟨⟨x, a₅ ⟨x, i, rfl⟩⟩, k⟩

end FormsAsCovers.Summit.Robustness.Polytopes
