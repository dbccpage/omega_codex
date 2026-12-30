import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.RelatedLifts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Filter Topology Worlds
open Hall (act act_comp)
open FormsAsCovers.Bound.Flat (Values)
open Words (Onto Layout)
open scoped NNReal

variable {I : Type} {γ δ η η' : ℝ}

section
variable {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {X X' Y Y' : Ops I (Spaces R)} {U M M' : Spaces R} {o : I}

theorem reach_graph_le {κ : Type} {f : κ → (X.obj ⟶ M)} {s} (row : X.e o ≫ s = s) (h : ∀ i, ∃ a, f i = act (poly X.e) a ≫ s) (x y : Y ⟶ X) :
    (reach fun i => biprod.lift (x.f ≫ f i) (y.f ≫ f i)) ≤ rank (Y.e o) :=
  (reach_le (Y.e o ≫ biprod.lift (x.f ≫ s) (y.f ≫ s)) fun i => let ⟨a, e⟩ := h i; ⟨act (poly Y.e) a, by
    apply biprod.hom_ext <;> simp [e, x.comm_assoc, y.comm_assoc, row, reassoc_of% poly_comm x.comm a, reassoc_of% poly_comm y.comm a]⟩).trans (rank_comp_le_left ..)

theorem rank_pair_le {p : U ⟶ M} {p' : U ⟶ M'} (e e') : rank (biprod.lift (p ≫ e) (p' ≫ e')) ≤ min (rank e + isoError p) (rank e' + isoError p') + imageInvarianceDefectLeak p p' e e' := by
  obtain ⟨W, k, l, a, b, big⟩ := exists_keep p p' e e'
  have s := rank_sylvester k (biprod.lift (p ≫ e) (p' ≫ e'))
  rw [show k ≫ biprod.lift (p ≫ e) (p' ≫ e') = l ≫ biprod.lift p p' by apply biprod.hom_ext <;> simpa] at s
  have key {M} {q : U ⟶ M} {e} (π) (h : biprod.lift p p' ≫ π = q) (a : k ≫ q ≫ e = l ≫ q) : rank (l ≫ biprod.lift p p') ≤ rank e + isoError q := by
    have f := rank_frobenius l (biprod.lift p p') π
    rw [h, ← a, ← Category.assoc k] at f
    linarith [rank_comp_le_right (k ≫ q) e, isoError_eq q, rank_le_tgt q, rank_le_src (biprod.lift p p')]
  linarith [le_min (key _ (biprod.lift_fst ..) a) (key _ (biprod.lift_snd ..) b)]

theorem exists_large {Γ : Type} [AddCommMonoid Γ] {p : U ⟶ X.obj} {p' : U ⟶ X'.obj} {𝓐 s s'} (Φ : Γ →+ (X.obj ⟶ M)) (Φ' : Γ →+ (X'.obj ⟶ M')) (pos : 0 < γ)
    (tie : IsBond 𝓐 γ p p' X.e X'.e) (mem : .of o ∈ 𝓐) (row : X.e o ≫ s = s) (row' : X'.e o ≫ s' = s')
    (h : ∀ z, ∃ a ∈ 𝓐, Φ z = act (poly X.e) a ≫ s ∧ Φ' z = act (poly X'.e) a ≫ s') : ∃ (W : _) (k : W ⟶ U), len U ≤ rank k + 2 * γ ∧
      (reach fun z => biprod.lift ((k ≫ p) ≫ Φ z) ((k ≫ p') ≫ Φ' z)) ≤ min (rank (X.e o)) (rank (X'.e o)) + 4 * γ := by
  obtain ⟨m, hm⟩ : ∃ m, m = biprod.lift (p ≫ s) (p' ≫ s') := ⟨_, rfl⟩
  obtain ⟨c, ⟨big, small⟩, kill⟩ := Wild.exists_corner (η := γ) (.mk ⟨fun z => biprod.lift (p ≫ Φ z) (p' ≫ Φ' z) ≫ cokernel.π m, by simp [biprod.lift_eq]⟩
    fun _ _ => by dsimp only; rw [← Preadditive.add_comp]; congr 1; apply biprod.hom_ext <;> simp) (fun z => by
      obtain ⟨a, i, e, e'⟩ := h z
      obtain ⟨W, k, l, u, v, big⟩ := exists_keep p p' (act (poly X.e) a) (act (poly X'.e) a)
      rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk, e, e']
      refine (le_sub_iff_add_le'.2 (rank_add_rank_le (f := k) ?_)).trans (by linarith only [big, tie.3 a i])
      rw [← Category.assoc, show k ≫ _ = l ≫ m by apply biprod.hom_ext <;> simp [hm, reassoc_of% u, reassoc_of% v]]; simp) pos
  have := c.mono; have := c.epi
  have l := rank_pair_le (p := p) (p' := p') (X.e o) (X'.e o)
  grw [tie.1, tie.2, min_add_add_right, show imageInvarianceDefectLeak p p' (X.e o) (X'.e o) ≤ γ by simpa using tie.3 _ mem, ← rank_comp_le_left _ (biprod.map s s'),
    show _ ≫ biprod.map s s' = m by apply biprod.hom_ext <;> simp [hm, row, row']] at l
  exact ⟨_, c.k, by rw [rank_of_mono]; linarith only [big], (le_sub_iff_add_le.2 (reach_add_rank (cokernel.π m ≫ c.q) fun z => by simpa [biprod.lift_eq] using kill z)).trans
    (by rw [rank_of_epi (_ ≫ c.q)]; linarith only [small, len_cokernel m, l])⟩

theorem passes {c c' : Ops I (Spaces R) → ℝ} {C 𝓐} (one : 1 ≤ C) (le₁ : ∀ X, c X ≤ C * len X.obj) (le₂ : ∀ X, c' X ≤ C * len X.obj) (pos : 0 < γ)
    (h : ∀ ⦃U⦄ ⦃p : U ⟶ _⦄ ⦃p'⦄, IsBond 𝓐 (7 * γ) p p' X.e X'.e → Joins c c' X X' p p' (7 * γ) (C * (7 * γ))) (φ : X ⟶ Y) (φ' : X' ⟶ Y') (u : isoError φ ≤ γ)
    (u' : isoError φ' ≤ γ) (v : c X ≤ c Y + γ) (v' : c' X' ≤ c' Y' + γ) (le : δ ≤ γ) : Passes δ (10 * C * γ) 𝓐 c c' Y Y' := by
  intro U p p' tie
  obtain ⟨W, k, k', a, a', pull⟩ := exists_pulled φ.f φ'.f (tie.1.trans le) (tie.2.trans le) (isoError_f φ ▸ u) (isoError_f φ' ▸ u')
  have old (y) (m : y ∈ 𝓐) : imageInvarianceDefectLeak k k' (act (poly X.e) y) (act (poly X'.e) y) ≤ 7 * γ := keeps_iff.1 <|
    pull (by simp [poly_comm φ.comm]) (by simp [poly_comm φ'.comm]) ((isoError_of_isIso _).trans_le pos.le) ((isoError_of_isIso _).trans_le pos.le) ((tie.3 y m).trans le)
  obtain ⟨V, H, H', l, l', Z, q, q', _, _, keep⟩ := h ⟨a, a', old⟩
  have big : γ ≤ C * γ := le_mul_of_one_le_left pos.le one
  have error {c : Ops I (Spaces R) → ℝ} {H : _ ⥤ V.V} (le : ∀ X, c X ≤ C * len X.obj) (l : Lifts H c) {X Y} (φ : X ⟶ Y) (u : isoError φ ≤ γ) :
      isoError (H.map φ) ≤ c X - c Y + 2 * (C * γ) := by
    have := (le (cokernel φ)).trans (mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_right u (len_nonneg _)) (by positivity))
    rw [isoError_eq, l.len, l.len, l.rank]; linarith
  refine ⟨V, H, H', l, l', Z, q ≫ H.map φ, q' ≫ H'.map φ', by grw [isoError_comp_le, error le₁ l φ u]; linarith, by grw [isoError_comp_le, error le₂ l' φ' u']; linarith, fun e e' h => ?_⟩
  obtain ⟨P, f, g, i⟩ : ∃ (P : _) (f g : P ⟶ X), IsPullback f g (φ ≫ e) φ := ⟨_, _, _, .of_hasPullback ..⟩
  obtain ⟨P', f', g', i'⟩ : ∃ (P : _) (f g : P ⟶ X'), IsPullback f g (φ' ≫ e') φ' := ⟨_, _, _, .of_hasPullback ..⟩
  have j := (isoError_f _).trans_le ((isoError_pullback i).trans u); have j' := (isoError_f _).trans_le ((isoError_pullback i').trans u')
  exact (keeps_push (by simpa using H.congr_map i.w) (by simpa using H'.congr_map i'.w)
    (keep f g f' g' (by linarith) (by linarith) (pull congr($(i.w).f) congr($(i'.w).f) j j' (h.trans le)))).trans (by linarith)

end

variable {J K Λ Γ : Type} [Fintype K] {C : ℝ≥0} {V V' V'' : Values} {𝓐 : Set (FreeRing I)}

def _root_.FormsAsCovers.Summit.Far.Lift.Worlds.Family.reads (f : Family J C) (ι : J → I) : Family I C :=
  ⟨fun V X => f.c V ((Wider.reads ι _).obj X), fun V => (f.sylvester V).comap _, fun V _ => f.le V _⟩

variable (𝓐) in
def Bonds (f f' : Family I C) (η η' : ℝ) (Z : Ops I (Spaces V.R)) (Z' : Ops I (Spaces V'.R)) : Prop := ∀ ⦃s s' : ℝ≥0⦄ ⦃γ⦄, 0 < s → 0 < s' → 0 < γ → s * η ≤ γ → s' * η' ≤ γ →
  ∀ᶠ W : LimitModel in valueSystemUltrafilter, letI X := (W.ops V s).obj Z; letI X' := (W.ops V' s').obj Z'
    ∀ ⦃U⦄ ⦃p : U ⟶ _⦄ ⦃p'⦄, IsBond 𝓐 γ p p' X.e X'.e → Joins (f.c W.U) (f'.c W.U) X X' p p' γ (C * γ)

theorem Bonds.mono {f f' : Family I C} {Z : Ops I (Spaces V.R)} {Z' : Ops I (Spaces V'.R)} (h : Bonds 𝓐 f f' η η' Z Z') (a : η ≤ γ) (b : η' ≤ δ) : Bonds 𝓐 f f' γ δ Z Z' :=
  fun _ _ _ p q z x y => h p q z (by grw [a, x]) (by grw [b, y])

variable {f f' : K → Family I C} (w : K → Λ → ℤ) {Z : Words.Ops I V} {Z' : Words.Ops I V'}

theorem tied {L : Layout Γ I Λ} {X Y : Words.Ops Γ V''} {m T U} {s s' : ℝ} (big : (1 : ℝ) ≤ C) (link : ∀ k, Bonds 𝓐 (f k) (f' k) η η' Z.spaces Z'.spaces)
    (v : L.Valid X) (v' : L.Valid Y) (pos : 0 < γ) (p : 0 < s) (p' : 0 < s') (l : s * η ≤ γ) (l' : s' * η' ≤ γ)
    (near : Words.Near .univ γ (s • Z.type) (X.comap (L.arr m)).type) (near' : Words.Near .univ γ (s' • Z'.type) (Y.comap (L.arr m)).type)
    (long : s * (rule f w).len Z ≤ (rule f w).len (X.comap (L.arr m)) + γ) (long' : s' * (rule f' w).len Z' ≤ (rule f' w).len (Y.comap (L.arr m)) + γ)
    (sub : T ⊆ (Orders.polys {g | L.tag m g = 1} : Set (FreeRing Γ)) ∪ .range .of) (tie : X.IsApproximateGraph Y (FreeRing.map (L.arr m) '' 𝓐 ∪ T) γ U) :
    L.Tied T (10 * (Fintype.card K * C) * (Fintype.card K * C + 3) * γ) ((rule f w).type L [m] X) ((rule f' w).type L [m] Y) := by
  lift s to ℝ≥0 using p.le; lift s' to ℝ≥0 using p'.le
  have := one_pos.trans_le big
  have _ := mul_pos this pos
  have _ : 0 ≤ Fintype.card K * C * γ := by positivity
  obtain ⟨δ, e⟩ : ∃ δ, δ = (Fintype.card K * C + 3) * γ := ⟨_, rfl⟩
  have side {f : K → Family I C} {V} (k) {s : ℝ≥0} {Z : Words.Ops _ V} {X : Words.Ops _ V''} (near : Words.Near .univ γ ((s : ℝ) • Z.type) X.type)
      (long : s * (rule f w).len Z ≤ (rule f w).len X + γ) : ∀ᶠ W : LimitModel in valueSystemUltrafilter, (∃ φ : (W.ops V s).obj Z.spaces ⟶ (W.ops _ 1).obj X.spaces, isoError φ ≤ δ) ∧
        (f k).c _ ((W.ops V s).obj Z.spaces) ≤ (f k).c _ ((W.ops _ 1).obj X.spaces) + δ := by
    have one := Finset.single_le_sum (fun k _ => sub_nonneg.2 ((f k).le_of_onto near.1)) (Finset.mem_univ k)
    rw [rule_len, rule_len] at long
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at one
    filter_upwards [eventually_near near, ((f k).tendsto V s Z.spaces).eventually_lt (((f k).tendsto_one _ X.spaces).add_const δ) (by linarith)] with W ⟨φ, _⟩ lt
    exact ⟨⟨φ, by linarith⟩, lt.le⟩
  rw [show 10 * _ * _ * γ = Fintype.card K * (10 * C * δ) by rw [e]; ring]
  refine rule_tied w v v' sub tie fun k => ?_
  filter_upwards [side k near long, side k near' long', link k (s := s) (s' := s') (γ := 7 * δ) p p' (by linarith) (by linarith) (by linarith)] with W ⟨⟨φ, a⟩, b⟩ ⟨⟨φ', a'⟩, b'⟩ h
  exact passes big ((f k).le _) ((f' k).le _) (by linarith) h φ φ' a a' b b' (by linarith)

end FormsAsCovers.Summit.Far.Lift.Wider
