import Gln.GaussianModel.AllRanks.Variety.Product

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open scoped Pointwise

variable {J K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {d : ℕ}

theorem exists_sequences (ℱ : Filter J) [ℱ.NeBot] : ∃ 𝒢 : Filter (ℕ → J), 𝒢.NeBot ∧ CountableInterFilter 𝒢 ∧
    ∀ {R : J → J → Prop}, (∀ᶠ a in ℱ, ∀ᶠ b in ℱ, R a b) → ∀ᶠ f in 𝒢, ∀ᶠ m in late, ∀ᶠ n in late, R (f m) (f n) := by
  let A (R : {R : J → J → Prop // ∀ᶠ a in ℱ, ∀ᶠ b in ℱ, R a b}) := {f : ℕ → J | ∀ᶠ m in late, ∀ᶠ n in late, R.1 (f m) (f n)}
  refine ⟨countableGenerate (range A), forall_mem_nonempty_iff_neBot.1 fun U m => ?_, inferInstance, fun h => .basic ⟨⟨_, h⟩, rfl⟩⟩
  obtain ⟨S, sub, c, l⟩ := mem_countableGenerate_iff.1 m
  obtain ⟨S, rfl, inj⟩ := exists_image_eq_injOn_of_subset_range sub
  have : Nonempty {R : J → J → Prop // ∀ᶠ a in ℱ, ∀ᶠ b in ℱ, R a b} := ⟨⊤, by simp⟩
  obtain ⟨R, sub⟩ := countable_iff_exists_subset_range.1 (countable_of_injective_of_countable_image inj c)
  obtain ⟨f, -, h⟩ := exists_seq_of_forall_finset_exists (fun a : ℕ × J => ∀ c ∈ Iic a.1, ∀ᶠ b in ℱ, (R c).1 a.2 b)
    (fun a b => a.1 < b.1 ∧ ∀ c ∈ Iic a.1, (R c).1 a.2 b.2) fun s h => by
      obtain ⟨b, u, v⟩ := (((finite_Iic (s.sup Prod.fst + 1)).eventually_all.2 fun c _ => (R c).2).and
        (s.eventually_all.2 fun a m => (finite_Iic _).eventually_all.2 (h a m))).exists
      exact ⟨(_, b), u, fun a m => ⟨Nat.lt_succ_of_le (Finset.le_sup m), v a m⟩⟩
  refine ⟨fun n => (f n).2, l (mem_sInter.2 (forall_mem_image.2 fun _ m => ?_))⟩
  obtain ⟨c, rfl⟩ := sub m
  exact Nat.hyperfilter_le_atTop <| (eventually_ge_atTop c).mono fun m l => Nat.hyperfilter_le_atTop <| (eventually_gt_atTop m).mono fun n k =>
    (h m n k).2 c (l.trans (StrictMono.id_le (f := fun n => (f n).1) (fun _ _ l => (h _ _ l).1) m))

theorem mul_excess_le {S T : Set F} {a b : ℝ} (p : 0 < a) (l : a ≤ b) (κ : ℝ) : a * excess K (κ * a) S T ≤ b * excess K (κ * b) S T := by
  grw [excess_le_mul ((one_le_div p).2 l), mul_assoc κ, ← mul_assoc a, mul_div_cancel₀ _ p.ne']

theorem isStable_of_rat {U : Ultrafilter J} {κ} {A : J → Set F} {v : ℝ}
    (upper : ∀ Λ w : ℚ, 0 < (Λ : ℝ) → v < w → ∀ᶠ i in U, Λ * excess K ((κ i : ℕ) * Λ) (A i) ∅ ≤ w)
    (lower : ∀ Λ c : ℚ, 0 < (Λ : ℝ) → Λ < v → (c : ℝ) < 1 → ∀ᶠ i in U, c ≤ excess K (κ i * Λ) (A i) ∅) : IsStable K U κ A v := fun Λ p => by
  refine tendsto_order.2 ⟨fun a l => ?_, fun a l => ?_⟩
  · obtain n | z := lt_or_ge a 0
    · exact .of_forall fun _ => n.trans_le excess_nonneg
    obtain ⟨l, k⟩ := lt_min_iff.1 l
    obtain ⟨w, k, lt⟩ := exists_rat_btwn ((lt_div_iff₀ p).1 k)
    have q : (0 : ℝ) < w := lt_of_le_of_lt (by positivity) k
    obtain ⟨c, m, one⟩ := exists_rat_btwn (max_lt l ((div_lt_one q).2 k))
    rw [max_lt_iff, div_lt_iff₀ q] at m
    filter_upwards [lower w c q lt one] with i h
    obtain l | l := le_total Λ w
    · exact m.1.trans_le (h.trans (by gcongr))
    · exact lt_of_mul_lt_mul_left (lt_of_lt_of_le (by nlinarith) (mul_excess_le q l _)) p.le
  obtain l | l := min_lt_iff.1 l
  · exact .of_forall fun _ => excess_le_one.trans_lt l
  obtain ⟨w, k, lt⟩ := exists_rat_btwn ((div_lt_iff₀' p).1 l)
  obtain ⟨c, m⟩ := exists_rat_gt Λ
  exact (upper c w (p.trans m) k).mono fun i h => lt_of_mul_lt_mul_left (((mul_excess_le p m.le _).trans h).trans_lt lt) p.le

def padOf (x : AddChar E F) (grid : AddSubgroup E) (base : Set F) (D : Val E → ℝ) : Set F := x '' {φ ∈ grid | ∀ G : Val E, G φ ≤ D G} * base

variable [Module ℚ E] [Module.Finite ℚ E] [HasPoints K F]

theorem exists_variety_of_filter (ℱ : Filter J) [ℱ.NeBot] (Y : Numbers E d) {x : AddChar E F} (scalar : ∀ (g : 𝔖) φ, g • x φ = x φ) {H : Val E → ℝ}
    (poly : IsPolytope H) (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Y.num (.of H ^ d)) {grid : J → AddSubgroup E}
    (mem : ∀ φ, ∀ᶠ j in ℱ, φ ∈ grid j) (discrete : ∀ j (D : Val E → ℝ), {φ ∈ grid j | ∀ G : Val E, G φ ≤ D G}.Finite) {base : J → Set F}
    (fin : ∀ j, (base j).Finite) {κ : J → ℕ} (pos : ∀ j, 0 < κ j) (top : Tendsto κ ℱ atTop)
    (upper : ∀ D, IsPolytope D → ∀ Λ > 0, ∀ w > Y.num (.of D ^ d) / d.factorial, ∀ᶠ j in ℱ, Λ * excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅ ≤ w)
    (lower : ∀ D, IsPolytope D → ∀ Λ > 0, Λ < Y.num (.of D ^ d) / d.factorial → ∀ c < 1, ∀ᶠ j in ℱ, c ≤ excess K (κ j * Λ) (padOf x (grid j) (base j) D) ∅)
    (Narrow : ℝ → Set F → Prop) (finite : ∀ s N, Narrow s N → N.Finite) (defect : ∀ t : ℚ, 0 < t → ∀ ε > 0, ∃ s > 0, ∀ N, Narrow s N →
      ∀ᶠ j in ℱ, excess K (κ j) (tens N (padOf x (grid j) (base j) ((t : ℝ) • H))) (od '' padOf x (grid j) (base j) (0 + (2 * t : ℝ) • H)) ≤ ε)
    (narrow : ∀ s > 0, ∀ᶠ j in ℱ, Narrow s (base j))
    (growth : ∀ s > 0, ∀ n : ℕ, ∀ δ > 0, ∃ e C, ∀ᶠ j in ℱ, ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, Narrow s R.prod ∧
      excess K (C * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) R.prod) ∅ ≤ δ) : ∃ X : Variety K E d, X.numbers = Y := by
  obtain ⟨𝒢, _, _, two⟩ := exists_sequences ℱ
  have one {R : J → Prop} (h : ∀ᶠ a in ℱ, R a) : ∀ᶠ f in 𝒢, ∀ᶠ m in late, R (f m) := by simpa using two (R := fun a _ => R a) (by simpa)
  have : Countable E := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {D : Val E → ℝ // IsPolytope D} := by
    choose s a b using fun D : {D : Val E → ℝ // IsPolytope D} => isPolytope_iff.1 D.2
    have l D D' (e : s D = s D') : D.1 ≤ D'.1 := fun G => let ⟨φ, m, k⟩ := b D G; k ▸ a D' φ (e ▸ m) G
    exact Injective.countable (f := s) fun D D' e => Subtype.ext ((l _ _ e).antisymm (l _ _ e.symm))
  choose s z defect using fun t ε : {q : ℚ // 0 < q} => defect t t.2 ε (mod_cast ε.2)
  choose e C growth using fun t ε (δ : {q : ℚ // 0 < q}) n => growth _ (z t ε) n δ (mod_cast δ.2)
  choose N growth using fun t ε δ n => Eventually.choice (r := fun j N => Narrow (s t ε) N ∧ ∃ μ ≥ 1, ∃ R : Ray K F (e t ε δ n) μ δ.1, R.prod = N ∧
    excess K (C t ε δ n * μ) (tens (padOf x (grid j) (base j) ((n : ℝ) • H)) N) ∅ ≤ δ.1) ((growth t ε δ n).mono fun _ ⟨μ, l, R, a, b⟩ => ⟨_, a, μ, l, R, rfl, b⟩)
  have all {α : Type} [Countable α] {p : α → (ℕ → J) → Prop} (h : ∀ a, ∀ᶠ f in 𝒢, p a f) : ∀ᶠ f in 𝒢, ∀ a, p a f := eventually_countable_forall.2 h
  have imp {a : Prop} {p : (ℕ → J) → Prop} (h : a → ∀ᶠ f in 𝒢, p f) : ∀ᶠ f in 𝒢, a → p f := eventually_imp_distrib_left.2 h
  refine (eventually_const (f := 𝒢)).1 ?_
  filter_upwards [all fun φ => one (mem φ), all fun n => one (top.eventually_ge_atTop n),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun w : ℚ => imp fun p => imp fun l => one (upper D.1 D.2 Λ p w l),
    all fun D : {D // IsPolytope D} => all fun Λ : ℚ => all fun c : ℚ => imp fun p => imp fun l => imp fun k => one (lower D.1 D.2 Λ p l c k),
    all fun t : {q : ℚ // 0 < q} => all fun ε : {q : ℚ // 0 < q} => two ((narrow _ (z t ε)).mono fun _ => defect t ε _),
    all fun t => all fun ε => all fun δ => all fun n => (one (growth t ε δ n)).and (two ((growth t ε δ n).mono fun _ h => defect t ε _ h.1))]
    with f mem top upper lower narrow growth
  let X : Pads K E := ⟨F, inferInstance, x, scalar, H, poly, absorbs, grid ∘ f, mem, fun _ => discrete _, base ∘ f, fun _ => fin _, κ ∘ f, fun _ => pos _,
    tendsto_atTop.2 top⟩
  have stable {D} (p : IsPolytope D) : IsStable K late X.κ (X.pad D) _ := isStable_of_rat (upper ⟨D, p⟩) (lower ⟨D, p⟩)
  have basis {U} (u : U ∈ X.sections 0) : ∃ t ε : {q : ℚ // 0 < q}, ∀ N : Set F, N.Finite → (∀ᶠ i in late, X.defect 0 t.1 N i ≤ ε.1) → N ∈ U := by
    obtain ⟨n, z, ε, p, h⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_nat.eventually (X.eventually_basis u))).exists
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    exact ⟨⟨(n : ℚ)⁻¹, by simpa⟩, ⟨q, p⟩, fun N f e => h N f (e.mono fun i e => by simpa using e.trans l.le)⟩
  have ax : X.Axioms := by
    refine ⟨fun t p => ⟨_, ?_, stable (poly.ratCast_smul p.le)⟩, fun U u => ?_, fun u n δ p => ?_⟩
    · rw [Chow.of_ratCast_smul poly.toric, smul_pow, map_smul, smul_eq_mul]; positivity
    · obtain ⟨t, ε, h⟩ := basis u; exact (narrow t ε).mono fun m => h _ (fin _)
    obtain ⟨t, ε, h⟩ := basis u
    obtain ⟨q, p, l⟩ := exists_pos_rat_lt p
    refine ⟨e t ε ⟨q, p⟩ n, C t ε ⟨q, p⟩ n, (eventually_and.2 (growth t ε ⟨q, p⟩ n)).mono ?_⟩
    rintro m ⟨⟨a, μ, z, R, e, few⟩, b⟩
    rw [← e] at a b few
    exact ⟨μ, z, R.weaken l.le, h _ (finite _ _ a) b, few.trans l.le⟩
  refine ⟨⟨X, ax, Y, fun {D} p => ?_⟩, rfl⟩
  have c : Continuous fun t : ℝ => Y.num ((.of D + t • .of H) ^ d) / d.factorial := by
    simp only [add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]; fun_prop
  refine tendsto_nhds_unique ((ax.tendsto_dim D).comp tendsto_inv_nat) (((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).congr fun n => ?_)
  have s := stable (p.add (X.isPolytope_narrow n))
  have z := (le_min_iff.1 (ge_of_tendsto' (s 1 one_pos) fun _ => excess_nonneg)).2
  rw [div_one] at z
  simp only [comp_apply, Pads.dim, Pads.Rk_space s, ENNReal.toReal_ofReal z]
  rw [Chow.of_add p.toric (X.isPolytope_narrow n).toric]; congr; simpa using (Chow.of_ratCast_smul poly.toric (n : ℚ)⁻¹).symm

end Grand.Variety
