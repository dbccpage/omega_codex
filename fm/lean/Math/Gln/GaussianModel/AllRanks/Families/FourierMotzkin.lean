import Gln.GaussianModel.AllRanks.Toric.Basic

noncomputable section

namespace Grand

open Finset Filter

variable {E L : Type} [AddCommGroup E] [AddCommGroup L] {D D' : Val E → ℝ}

namespace ParametrisedFamilies

theorem exists_between {A B : Set ℝ} (a : A.Finite) (b : B.Finite) (h : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) : ∃ r, (∀ x ∈ A, x ≤ r) ∧ ∀ y ∈ B, r ≤ y := by
  rcases A.eq_empty_or_nonempty with rfl | n
  · exact b.bddBelow.imp fun r h => ⟨by simp, h⟩
  · exact ⟨sSup A, fun x m => le_csSup a.bddAbove m, fun y m => csSup_le n fun x n => h x n y m⟩

theorem eliminate [Module ℚ E] {C : ConvexCone ℚ E} {s : Set E} (fin : s.Finite) (sub : s ⊆ C) (ℓ : E →ₗ[ℚ] ℚ) :
    ∃ t : Set E, t.Finite ∧ (∀ ψ ∈ t, ψ ∈ C ∧ ℓ ψ = 0) ∧ ∀ G : Val E, (∀ ψ ∈ t, G ψ ≤ 0) → ∃ r : ℝ, ∀ φ ∈ s, G φ + r * ℓ φ ≤ 0 := by
  refine ⟨{φ ∈ s | ℓ φ = 0} ∪ .image2 (fun φ ψ => ℓ φ • ψ + (-ℓ ψ) • φ) {φ ∈ s | 0 < ℓ φ} {φ ∈ s | ℓ φ < 0},
    (fin.sep _).union ((fin.sep _).image2 _ (fin.sep _)), ?_, fun G h => ?_⟩
  · rintro _ (h | ⟨φ, a, ψ, b, rfl⟩)
    · exact ⟨sub h.1, h.2⟩
    · exact ⟨C.add_mem (C.smul_mem a.2 (sub b.1)) (C.smul_mem (neg_pos.2 b.2) (sub a.1)), by simp [mul_comm]⟩
  obtain ⟨r, lo, hi⟩ := exists_between ((fin.sep (ℓ · < 0)).image fun φ => -G φ / ℓ φ) ((fin.sep (0 < ℓ ·)).image fun φ => -G φ / ℓ φ) (by
    rintro _ ⟨ψ, b, rfl⟩ _ ⟨φ, a, rfl⟩
    have := h _ (.inr ⟨φ, a, ψ, b, rfl⟩)
    simp only [map_add, Val.map_rat, Rat.cast_neg] at this
    dsimp only
    rw [neg_div, ← div_neg, div_le_div_iff₀ (by simpa using b.2) (by simpa using a.2)]
    linarith)
  refine ⟨r, fun φ m => ?_⟩
  rcases lt_trichotomy (ℓ φ) 0 with c | c | c
  · linarith [(div_le_iff_of_neg (by simpa using c)).1 (lo _ ⟨φ, ⟨m, c⟩, rfl⟩)]
  · simpa [c] using h φ (.inl ⟨m, c⟩)
  · linarith [(le_div_iff₀ (by simpa using c)).1 (hi _ ⟨φ, ⟨m, c⟩, rfl⟩)]

theorem eliminate_finset [Module ℚ E] {C : ConvexCone ℚ E} {s : Set E} (fin : s.Finite) (sub : s ⊆ C) {κ : Type} (ℓ : κ → E →ₗ[ℚ] ℚ) (J : Finset κ) :
    ∃ t : Set E, t.Finite ∧ (∀ ψ ∈ t, ψ ∈ C ∧ ∀ j ∈ J, ℓ j ψ = 0) ∧
      ∀ G : Val E, (∀ ψ ∈ t, G ψ ≤ 0) → ∃ r : κ → ℝ, ∀ φ ∈ s, G φ + ∑ j ∈ J, r j * ℓ j φ ≤ 0 := by
  classical
  induction J using Finset.induction with
  | empty => exact ⟨s, fin, fun _ m => ⟨sub m, by simp⟩, by simp⟩
  | insert j J new ih =>
    obtain ⟨t, ft, mem, H⟩ := ih
    obtain ⟨u, fu, mem', H'⟩ := eliminate (C := ⟨{ψ | ψ ∈ C ∧ ∀ j ∈ J, ℓ j ψ = 0}, fun c p x h => ⟨C.smul_mem p h.1, by simp +contextual [h.2]⟩,
      fun x a y b => ⟨C.add_mem a.1 b.1, by simp +contextual [a.2, b.2]⟩⟩) ft mem (ℓ j)
    refine ⟨u, fu, fun ψ m => ⟨(mem' ψ m).1.1, (forall_mem_insert ..).2 ⟨(mem' ψ m).2, (mem' ψ m).1.2⟩⟩, fun G h => ?_⟩
    obtain ⟨a, ha⟩ := H' G h
    obtain ⟨r, hr⟩ := H (G + a • (Rat.castHom ℝ).toAddMonoidHom.comp (ℓ j).toAddMonoidHom) ha
    refine ⟨Function.update r j a, fun φ m => le_of_eq_of_le ?_ (hr φ m)⟩
    rw [sum_insert new, sum_congr rfl fun i m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m new)]]
    simp [add_assoc]

theorem motzkin {ι : Type} [Fintype ι] (m : ι → L) : ∃ t : Set (ι → ℚ), t.Finite ∧
    (∀ p ∈ t, 0 ≤ p ∧ 0 < ∑ i, p i ∧ ∀ w : Val L, ∑ i, p i * w (m i) = 0) ∧
      ∀ a : ι → ℝ, (∀ p ∈ t, ∑ i, p i * a i ≤ 0) → ∃ w : Val L, ∀ i, a i + w (m i) ≤ 0 := by
  classical
  let e : L →+ Val L → ℝ := .mk' (fun x w => w x) fun _ _ => by ext; simp
  let b := Module.Basis.ofVectorSpace ℚ (Val L → ℝ)
  let π := Fintype.linearCombination ℚ fun i => e (m i)
  let J := univ.biUnion fun i => (b.repr (e (m i))).support
  obtain ⟨t, fin, mem, H⟩ := eliminate_finset (C := ⟨{p : ι → ℚ | 0 ≤ p ∧ 0 < ∑ i, p i},
    fun c p x h => ⟨smul_nonneg p.le h.1, by simpa [← mul_sum] using mul_pos p h.2⟩,
    fun x a y b => ⟨add_nonneg a.1 b.1, by simpa [sum_add_distrib] using add_pos a.2 b.2⟩⟩)
    (Set.finite_range fun i : ι => Pi.single i (1 : ℚ)) (Set.range_subset_iff.2 fun i => ⟨by simp, by simp⟩) (fun j => b.coord j ∘ₗ π) J
  refine ⟨t, fin, fun p h => ⟨(mem p h).1.1, (mem p h).1.2, fun w => ?_⟩, fun a h => ?_⟩
  · have : π p = 0 := b.forall_coord_eq_zero_iff.1 fun j => by
      by_cases c : j ∈ J
      · exact (mem p h).2 j c
      · simp only [J, mem_biUnion, mem_univ, true_and, not_exists, Finsupp.notMem_support_iff] at c
        simp [π, Fintype.linearCombination_apply, c]
    simpa [π, e, Fintype.linearCombination_apply, Rat.smul_def] using congrFun this w
  · obtain ⟨r, hr⟩ := H (Fintype.linearCombination ℚ a).toAddMonoidHom (by simpa [Fintype.linearCombination_apply, Rat.smul_def] using h)
    exact ⟨∑ j ∈ J, r j • ((Rat.castHom ℝ).toAddMonoidHom.comp (b.coord j).toAddMonoidHom).comp e, fun i => by simpa [π] using hr _ ⟨i, rfl⟩⟩

def cone (s : Finset E) : Set (Val E) := {G | ∀ φ ∈ s, G φ ≤ 0}

theorem cone_anti : Antitone (cone (E := E)) := fun _ _ l _ h _ m => h _ (l m)

def unitPoleBound (s : Finset E) (G : Val E) : ℝ := ∑ φ ∈ s, max (G φ) 0

@[fun_prop] theorem isPolytope_coneDefect (s : Finset E) : IsPolytope (unitPoleBound s) := by unfold unitPoleBound; fun_prop

theorem boundaryTerm_nonneg (s : Finset E) (G) : 0 ≤ unitPoleBound s G := by unfold unitPoleBound; positivity

theorem coneDefect_eq_zero_iff {s : Finset E} {G} : unitPoleBound s G = 0 ↔ G ∈ cone s := by simp [unitPoleBound, sum_eq_zero_iff_of_nonneg, cone]

theorem le_unitPoleBound {s : Finset E} {φ : E} (m : φ ∈ s) (G : Val E) : G φ ≤ unitPoleBound s G :=
  (le_max_left _ 0).trans (single_le_sum (f := fun φ => max (G φ) 0) (fun _ _ => le_max_right ..) m)

theorem farkas {s : Finset E} {φ : E} (h : ∀ G ∈ cone s, G φ ≤ 0) : ∃ n : ℕ, ∀ G : Val E, G φ ≤ n * unitPoleBound s G := by
  obtain ⟨t, -, mem, H⟩ := motzkin fun i : Option s => i.elim (-φ) (↑)
  obtain ⟨p, m, pos⟩ : ∃ p ∈ t, (0 : ℝ) < p none := by
    by_contra! c
    obtain ⟨G, g⟩ := H (fun i => i.elim 1 0) fun p m => by simpa using c p m
    have a : 1 + G (-φ) ≤ 0 := g none
    linarith [h G fun ψ m => by simpa using g (some ⟨ψ, m⟩), map_neg G φ]
  obtain ⟨n, l⟩ := exists_nat_ge ((∑ i : s, (p i : ℝ)) / p none)
  refine ⟨n, fun G => le_trans ?_ (mul_le_mul_of_nonneg_right l (boundaryTerm_nonneg ..))⟩
  have e := (mem p m).2.2 G
  simp only [Fintype.sum_option, Option.elim, map_neg] at e
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, sum_mul]
  linarith [sum_le_sum (s := univ) fun (i : s) _ => mul_le_mul_of_nonneg_left (le_unitPoleBound i.2 G) (Rat.cast_nonneg.2 ((mem p m).1 (some i)))]

variable (E) in
def fine : Filter (Finset E) := ⨅ φ : E, 𝓟 {s | φ ∈ s ∨ -φ ∈ s}

theorem eventually_mem (φ : E) : ∀ᶠ s in fine E, φ ∈ s ∨ -φ ∈ s := mem_iInf_of_mem φ (mem_principal_self _)

theorem fine_induction [DecidableEq E] {p : Finset E → Prop} (h : ∀ᶠ s in fine E, p s)
    (split : ∀ s φ, p (insert φ s) → p (insert (-φ) s) → p (insert φ (insert (-φ) s)) → p s) (s : Finset E) : p s := by
  obtain ⟨T, fin, H⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  suffices ∀ A : Set E, A.Finite → ∀ s, (∀ φ ∈ T, φ ∈ A ∨ φ ∈ s ∨ -φ ∈ s) → p s from this T fin s fun _ => .inl
  intro A a
  induction A, a using Set.Finite.induction_on with
  | empty => exact fun s h => H (by simpa using h)
  | @insert φ A _ _ ih => exact fun s h => split s φ (ih _ (by grind)) (ih _ (by grind)) (ih _ (by grind))

private theorem exists_least {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → Val E → ℝ} {S : Set (Val E)}
    (h : ∀ i j, (∀ G ∈ S, f i G ≤ f j G) ∨ ∀ G ∈ S, f j G ≤ f i G) : ∃ i, ∀ j, ∀ G ∈ S, f i G ≤ f j G := by
  obtain ⟨i, -, m⟩ := Set.finite_univ.exists_minimalFor (fun i (G : S) => f i G) _ Set.univ_nonempty
  exact ⟨i, fun j => (h i j).elim id fun l G g => m trivial (fun G => l G G.2) ⟨G, g⟩⟩

private theorem eventually_unit (φ : E) : ∀ᶠ s in fine E, (∀ G ∈ cone s, G φ ≤ 0) ∨ ∀ G ∈ cone s, 0 ≤ G φ :=
  (eventually_mem φ).mono fun _ h => h.imp (fun m _ g => g _ m) fun m _ g => by simpa using g _ m

theorem eventually_linear (h : IsToric D) : ∃ T : Finset E, ∀ᶠ s in fine E, ∃ φ ∈ T, ∀ G ∈ cone s, D G = G φ := by
  classical
  have key {P : Val E → ℝ} (p : IsPolytope P) : ∃ T : Finset E, ∀ᶠ s in fine E, ∃ φ ∈ T, ∀ G ∈ cone s, P G = G φ := by
    obtain ⟨T, n, rfl⟩ := p
    have := n.to_subtype
    refine ⟨T, (eventually_all.2 fun i : T => eventually_all.2 fun j : T => eventually_unit (i.1 - j)).mono fun s h => ?_⟩
    obtain ⟨i, l⟩ := exists_least (f := fun (i : T) (G : Val E) => -G i.1) (S := cone s) fun i j => by simpa using h j i
    exact ⟨i, i.2, fun G g => le_antisymm (sup'_le _ _ fun j m => by simpa using l ⟨j, m⟩ G g) (le_sup' G i.2)⟩
  obtain ⟨P, Q, p, q, rfl⟩ := h
  obtain ⟨A, a⟩ := key p
  obtain ⟨B, b⟩ := key q
  exact ⟨image₂ (· - ·) A B, (a.and b).mono fun s ⟨⟨φ, m, e⟩, ψ, n, f⟩ => ⟨_, mem_image₂_of_mem m n, fun G g => by simp [e G g, f G g]⟩⟩

theorem eventually_sign (h : IsToric D) : ∀ᶠ s in fine E, (∀ G ∈ cone s, D G ≤ 0) ∨ ∀ G ∈ cone s, 0 ≤ D G := by
  obtain ⟨T, t⟩ := eventually_linear h
  filter_upwards [t, (eventually_all_finset T).2 fun φ _ => eventually_unit φ] with s ⟨φ, m, e⟩ u
  simpa +contextual only [e] using u φ m

theorem eventually_nonpos {ι : Type*} [Finite ι] {D : ι → Val E → ℝ} (h : ∀ i, IsToric (D i)) (c : ∀ G, ∃ i, D i G ≤ 0) :
    ∀ᶠ s in fine E, ∃ i, ∀ G ∈ cone s, D i G ≤ 0 := by
  have := (c 0).nonempty
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_sign ((h i).sub (h j))] with s t
  obtain ⟨i, l⟩ := exists_least (f := D) (S := cone s) fun i j => by simpa using t i j
  exact ⟨i, fun G g => (c G).elim fun j => (l j G g).trans⟩

end ParametrisedFamilies

open ParametrisedFamilies in
theorem IsToric.hoffman_lemma_toric (a : IsToric D) (b : IsToric D') (pos : 0 ≤ D') (h : ∀ G, D' G = 0 → D G ≤ 0) : ∃ n : ℕ, ∀ G, D G ≤ n * D' G := by
  classical
  suffices ∃ n : ℕ, ∀ G ∈ cone ∅, D G ≤ n * D' G by simpa [cone] using this
  refine fine_induction (p := fun s => ∃ n : ℕ, ∀ G ∈ cone s, D G ≤ n * D' G) ?_ (fun s φ ⟨m, x⟩ ⟨n, y⟩ _ => ⟨m + n, fun G g => ?_⟩) ∅
  · filter_upwards [(eventually_linear a).choose_spec, (eventually_linear b).choose_spec] with s ⟨φ, _, e⟩ ⟨ψ, _, f⟩
    obtain ⟨n, l⟩ := farkas (s := insert ψ s) (φ := φ) fun G g => by
      have g' := cone_anti (subset_insert ..) g
      exact e G g' ▸ h G (le_antisymm (f G g' ▸ g _ (mem_insert_self ..)) (pos G))
    refine ⟨n, fun G g => (e G g).trans_le ((l G).trans (mul_le_mul_of_nonneg_left ?_ n.cast_nonneg))⟩
    by_cases m : ψ ∈ s
    · rw [insert_eq_of_mem m, coneDefect_eq_zero_iff.2 g]; exact pos G
    · rw [unitPoleBound, sum_insert m, ← unitPoleBound, coneDefect_eq_zero_iff.2 g, ← f G g]; simpa using pos G
  · have p : 0 ≤ D' G := pos G
    rcases le_total (G φ) 0 with c | c
    · exact (x G ((forall_mem_insert ..).2 ⟨c, g⟩)).trans (by gcongr; omega)
    · exact (y G ((forall_mem_insert ..).2 ⟨by simpa, g⟩)).trans (by gcongr; omega)

theorem IsToric.exists_le_nat_mul_rim (a : IsToric D) {s : Finset E} (h : ∀ G ∈ ParametrisedFamilies.cone s, D G ≤ 0) : ∃ n : ℕ, ∀ G, D G ≤ n * ParametrisedFamilies.unitPoleBound s G :=
  a.hoffman_lemma_toric (ParametrisedFamilies.isPolytope_coneDefect s).toric (ParametrisedFamilies.boundaryTerm_nonneg s) fun G z => h G (ParametrisedFamilies.coneDefect_eq_zero_iff.1 z)

end Grand
