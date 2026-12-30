import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalPart
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.RepeatedPencils

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks Filter Topology Worlds
open FormsAsCovers.Bound.Flat (Values)
open Words (Layout Lat Setup)
open scoped NNReal
open FormsAsCovers.Shear (sec)
open Language.Thick (coh)
open scoped Grand.GradedComplexes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸}
  {I J K Λ Γ : Type} [Fintype K] {C C₀ c : ℝ≥0} {V V' : Values} {η u : ℝ} (w : K → Λ → ℤ)

theorem global_rule_gauges_of_bonds {f f' : K → Family I C₀} {𝓐} {Z : Words.Ops I V} {Z' : Words.Ops I V'} (big : (1 : ℝ) ≤ C₀) (p : 0 < η) (link : ∀ k, Bonds 𝓐 (f k) (f' k) η η Z.spaces Z'.spaces) :
    letI C : ℝ := 10 * (Fintype.card K * C₀) * (Fintype.card K * C₀ + 3)
    (rule f w).PreserveApproximateGraphs (rule f' w) 𝓐 C (C * η) ((rule f w).len Z) ((rule f' w).len Z') Z.type Z'.type := fun _ _ m T L X Y Γ γ s v v' pos a b x y sub tie => by
  have z := (FormsAsCovers.Bound.Flat.Mod.dim_nonneg ..).trans tie.ker.1
  have l : γ ≤ γ + s * η := le_add_of_nonneg_right (by positivity)
  rw [Words.Rule.type_single] at x y
  rw [mul_left_comm s, ← mul_add]
  exact Wider.tied w big link v v' (by positivity) pos pos (by linarith) (by linarith) (a.weaken l) (b.weaken l) (by linarith) (by linarith) sub (tie.mono le_rfl l)

theorem limit_reads (f : Family J C₀) (ι : J → I) (X) : (f.reads ι).limit.c V X = f.limit.c V ((reads ι _).obj X) := rfl

theorem one_le_huge : 1 ≤ huge r := by linarith [le_huge (r := r) (n := 0)]

section
variable (f : K → Family J C₀) (ι : J → I)

abbrev reading : Words.Rule I Λ := rule (f · |>.reads ι) w

theorem len_reading_eq_len_comap (Z : Words.Ops I V) : (reading w f ι).len Z = (rule f w).len (Z.comap ι) := (rule_len ..).trans (rule_len f w (Z.comap ι)).symm

abbrev _root_.FormsAsCovers.Summit.Far.Words.Layout.reads (L : Layout Γ I Λ) : Layout Γ J Λ := ⟨fun m a => L.arr m (ι a), L.tag, fun _ _ _ => L.tag_arrow ..⟩

theorem type_reading_eq {L : Layout Γ I Λ} {X : Words.Ops Γ V} (v : L.Valid X) (l) : (reading w f ι).type L l X = (rule f w).type (L.reads ι) l X := by
  have less {V} {X : Words.Ops Γ V} (v : L.Valid X) : (L.reads ι).Valid X := fun m g n a => v m g n (ι a)
  induction l generalizing V with
  | nil => rfl
  | cons m l ih =>
  obtain ⟨_, Y, y, e⟩ := (reading w f ι).exists_word v [m]
  refine ((reading w f ι).type_append v y e l).symm.trans ((ih y).trans ((rule f w).type_append (l := [m]) (less v) (less y) (e.trans ?_) l))
  rw [rule_type, rule_type]
  refine Finset.sum_congr rfl fun k _ => (lifted_comap ((f k).limit.sylvester V) (reads ι _) _).trans (congrArg _ (funext fun g => ?_))
  rw [Functor.map_zsmul]
  by_cases z : L.tag m g = 0
  · simp only [z, map_zero, zero_smul]
  rw [hom_eq (v.isHom_comap (X := X.comap _) rfl z), hom_eq ((less v).isHom_comap (X := X.comap _) rfl z)]

variable {w f} in
theorem bounded_reading_of_bounded (b : (rule f w).Bounded C) : (reading w f ι).Bounded C := ⟨b.1, fun _ X z => (len_reading_eq_len_comap ..).trans (b.2 (X.comap ι) fun a => z (ι a))⟩

end

theorem firm_ruleOf_of_near {P : K → Part A} {Z : Words.Ops (Sym A) V} {C e : ℝ} (a : ∀ k, ∃ F, Nonempty ((P k).D.Near Z.spaces.e F η)) (big : 3 * (Fintype.card K * huge r) ≤ C)
    (pos : 0 ≤ η) (le : η ≤ e) : (ruleOf P w).LiftContinuousAt C e Z.type := fun _ _ X Y δ N p onto near => by
  choose F a using a
  have k := len_le_of_near P w (fun k => (a k).some) p.le onto near
  have : 0 ≤ δ := by simpa using near.onto (.image 1)
  have := huge_pos (r := r)
  grw [k, ruleOf_C, ← le, ← big]
  · linarith [show 0 ≤ Fintype.card K * huge r * (N * η) by positivity]
  exact big.trans' (by positivity)

section
variable {P Q : K → Part A} {y : Axes.Form 𝒜} {𝒰 : K → Set (Chart A)} {h : ∀ k, Under u (P k) (Q k) y (𝒰 k)} {Z : Words.Ops (Sym A) V}

variable (P y) in
abbrev localRule : Words.Rule (Sym A) Λ := reading w (P · |>.family) (widen y)

variable (x : ∀ k, (h k).Holds η Z.spaces)
include x

theorem abs_len_sub_le : |(localRule w P y).len Z - (ruleOf Q w).len Z| ≤ 3 * (Fintype.card K * huge r) * η := by
  choose F a b le using fun k => (x k).exists_near
  rw [rule_len, rule_len, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (3 * huge r * η) fun k _ => ?_).trans_eq (by simp; ring))
  have p := (P k).abs_le (Z := (reads (widen y) _).obj Z.spaces) (a k).some
  have q := (Q k).abs_le (Z := Z.spaces) (b k).some
  rw [limit_reads]
  have := (le k).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (le k)) (one_le_huge (r := r)))
  rw [abs_le] at p q this ⊢; constructor <;> linarith only [p.1, p.2, q.1, q.2, this.1, this.2]

theorem firm_localRule_type {C e : ℝ} (big : 3 * (Fintype.card K * huge r) ≤ C) (pos : 0 ≤ η) (le : η ≤ e) : (localRule w P y).LiftContinuousAt C e Z.type := fun _ _ X Y δ N p onto near => by
  choose F a _ _ using fun k => (x k).exists_near
  obtain ⟨_, W, like⟩ := Z.exists_scale p.le
  replace onto := Words.Onto.comap (X := W) (Y := Y) (S := .univ) (η := 0) (like.type ▸ onto) (widen y) fun _ => trivial
  rw [Words.Ops.type_comap_smul like.type] at onto
  have k := len_le_of_near P w (Z := Z.comap (widen y)) (fun k => (a k).some) p.le onto ⟨near.onto.comap (widen y) fun _ => trivial, by simpa only [Words.Ops.type_one] using near.len⟩
  have : 0 ≤ δ := by simpa using near.onto (.image 1)
  have := huge_pos (r := r)
  rw [len_reading_eq_len_comap, len_reading_eq_len_comap]
  grw [k, ruleOf_C, ← le, ← big]
  · linarith [show 0 ≤ Fintype.card K * huge r * (N * η) by positivity]
  exact big.trans' (by positivity)

theorem localRule_preserves_ties (pos : 0 < η) : letI C := 10 * (Fintype.card K * huge r) * (Fintype.card K * huge r + 3)
    (localRule w P y).PreserveApproximateGraphs (ruleOf Q w) .univ C (C * η) ((localRule w P y).len Z) ((ruleOf Q w).len Z) Z.type Z.type := global_rule_gauges_of_bonds w one_le_huge pos fun k => (x k).bonds_far

end

theorem tied_of_span {L : Layout Γ I Λ} {X Y Z : Words.Ops Γ V} {f g} (v : L.Valid X) (v' : L.Valid Y) (p : Z.IsHom X .univ f) (q : Z.IsHom Y .univ g)
    (ker : Z.space.dim f.ker ≤ η ∧ Z.space.dim g.ker ≤ η) (onto : Words.codim f ≤ η ∧ Words.codim g ≤ η) (T) : L.Tied T η X.type Y.type := by
  let u : Z.M →ₗ[V.R] (X.prod Y).M := f.prod g
  have hom : Z.IsHom (X.prod Y) .univ u := fun a t x => Prod.ext (p a t x) (q a t x)
  have small {W : Words.Ops Γ V} (π : (X.prod Y).M →ₗ[V.R] W.M) : (X.prod Y).space.dim (u.range ⊓ π.ker) ≤ Z.space.dim (π ∘ₗ u).ker := by
    rw [← Submodule.map_comap_eq]; exact Words.dim_map_le u _
  have large {W : Words.Ops Γ V} (π : (X.prod Y).M →ₗ[V.R] W.M) (l : Words.codim (π ∘ₗ u) ≤ η) : W.space.len ≤ W.space.dim (u.range.map π) + η := by
    rw [← LinearMap.range_comp]; exact sub_le_iff_le_add'.1 l
  refine ⟨V, X, Y, u.range, v, v', rfl, rfl, ⟨(small (W := X) _).trans ker.1, (small (W := Y) _).trans ker.2⟩, ⟨large (W := X) _ onto.1, large (W := Y) _ onto.2⟩,
    fun y _ => le_add_of_le_of_nonneg ((X.prod Y).space.dim_mono (sup_le ?_ le_rfl)) ((Z.space.dim_nonneg _).trans ker.1)⟩
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, hom.act y x⟩

open GaussianFoundations GaussianFoundations.Laurent Grand.Variety Words

variable {𝕂 Φ : Type} [OpField 𝕂] [OpField Φ] [Consts 𝕂 Φ] [Serves 𝕂 Φ]

theorem simple_localRule {P Q : K → Part A} {y} {𝒰 : K → _} {h : ∀ k, Under u (P k) (Q k) y (𝒰 k)} {D : Degrees 𝕂 Φ} {L : Layout Γ (Lift.Sym A) Λ} {σ : Setup D L} {X : Lat D} {n}
    (simple : σ.Simple (ruleOf Q w) η c C n X) (big : 3 * (Fintype.card K * huge r) ≤ C) (first : ∀ k, (h k).Holds η (X.ops σ.tame σ.arrow).spaces)
    (later : ∀ s ⊆ Finset.range n, ∀ m ∈ s, ∀ k, (h k).Holds η (X.ops (σ.rings s).tame fun a => σ.x (L.arr m a)).spaces) : σ.Simple (localRule w P y) (η + C * η) c C n X := by
  have z := simple.frame.nonneg
  have le : η ≤ η + C * η := le_add_of_nonneg_right (by positivity)
  have k := abs_le.1 ((abs_len_sub_le w first).trans (mul_le_mul_of_nonneg_right big z))
  exact ⟨fun s l => (simple.tight s l).weaken le, simple.frame.weaken le, by linarith only [k.2, simple.le], by linarith only [k.1, simple.lower],
    fun s l m i => firm_localRule_type w (later s l m i) big z le⟩

theorem valid_levels_ops {D : Degrees 𝕂 Φ} {L : Layout Γ I Λ} (σ : Setup D L) (P : Lat D) (s T) : L.levels.Valid (P.ops (σ.rings s).tame (σ.restrictedSymbolValue s T)) := by
  rw [σ.ops_tame_eq]; exact ((σ.wild_zero (P := P)).cube.valid_word _).mask _

theorem tied_self {L : Layout Γ I Λ} {X : Words.Ops Γ V} (v : L.Valid X) (pos : 0 ≤ η) (T) : L.Tied T η X.type X.type :=
  tied_of_span (f := .id) (g := .id) v v (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by rwa [and_self, LinearMap.ker_id, FormsAsCovers.Bound.Flat.Mod.dim_bot])
    (by rwa [and_self, codim, LinearMap.range_id, FormsAsCovers.Bound.Flat.Mod.dim_top, sub_self]) T

def HoldsOnQuotients {D : Degrees 𝕂 Φ} (J : ℕ → Site ↪ Site) (n : ℕ) (p : Lat D → Prop) (P : Lat D) : Prop := p P ∧ ∀ m ∈ Set.Iio n, ∀ ⦃Z⦄ (z : (P.move (J m)).Between Z), p z.quot

theorem HoldsOnQuotients.mono {D : Degrees 𝕂 Φ} {J n p q} {P : Lat D} (h : HoldsOnQuotients J n p P) (l : ∀ P, p P → q P) : HoldsOnQuotients J n q P := ⟨l _ h.1, fun m i _ z => l _ (h.2 m i z)⟩

theorem eventually_holdsOnQuotients {D : Degrees 𝕂 Φ} {𝓕 : Filter (Lat D)} {p} (closed : Lat.Closed 𝓕) (h : ∀ᶠ P in 𝓕, p P) (J n) : ∀ᶠ P in 𝓕, HoldsOnQuotients J n p P :=
  h.and ((Set.finite_Iio n).eventually_all.2 fun m _ => (closed.move (J m)).eventually (closed.quot h))

variable (𝕂 I Λ) in
theorem exists_same_gauge (pos : 0 < (c : ℝ)) (C T : ℝ≥0) (k n : ℕ) (y : FreeRing (Words.Sym Γ Φ)) : ∃ E : ℝ≥0, ∀ ⦃D : Degrees 𝕂 Φ⦄ ⦃L : Layout Γ I Λ⦄ ⦃σ τ : Setup D L⦄
    ⦃R R' : Words.Rule I Λ⦄ ⦃P : Lat D⦄ ⦃S⦄ ⦃η : ℝ⦄, R.Bounded C → R'.Bounded C → L.arrows (.range' k n) ⊆ S → HoldsOnQuotients σ.J (k + n) (σ.Simple R η c C (k + n)) P →
      HoldsOnQuotients τ.J (k + n) (τ.Simple R' η c C (k + n)) P → letI Z := P.ops σ.tame σ.arrow; letI Z' := P.ops τ.tame τ.arrow
        letI X := P.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) S); letI X' := P.ops (τ.rings (.Ico k (k + n))).tame (τ.restrictedSymbolValue (.Ico k (k + n)) S)
        R.PreserveApproximateGraphs R' .univ T (T * η) (R.len Z) (R'.len Z') Z.type Z'.type → L.levels.Tied .univ ((n + 1) * η) X.type X'.type →
          |R.gauge L.levels (.range' k n) y X - R'.gauge L.levels (.range' k n) y X'| ≤ E * η := by
  obtain ⟨E, tied⟩ := exists_tied (A := I) (B := Λ) pos T k n (Orders.mem_polys y)
  obtain ⟨F, repeats⟩ := Setup.exists_repeats_at (G := Γ) (A := I) (B := Λ) pos C k n
  refine ⟨E * (F + T + n + 1), fun D L σ τ R R' P S η b b' sub simple simple' => ?_⟩
  have z := simple.1.frame.nonneg
  have le : F * η ≤ (F + T + n + 1) * η := by gcongr; linarith only [F.coe_nonneg, T.coe_nonneg, n.cast_nonneg (α := ℝ)]
  have x := repeats b sub le simple.1 simple.2; have x' := repeats b' sub le simple'.1 simple'.2
  intro ties ⟨V, X, Y, U, i₁, i₂, i₃, i₄, tie⟩
  simpa [mul_assoc] using tied (𝓐 := .univ) (valid_levels_ops σ P _ S) (valid_levels_ops τ P _ S) one_pos x (by rw [div_one]; exact x') (by
    rw [one_mul, one_smul]
    intro _ _ _ _ _ _ _ _ γ s v v' p a b c d e f
    obtain ⟨V, X, Y, U, i, j, k, l, tie⟩ := ties v v' p a b c d e f
    exact ⟨V, X, Y, U, i, j, k, l, tie.mono le_rfl (by gcongr; linarith only [F.coe_nonneg, T.coe_nonneg, n.cast_nonneg (α := ℝ)])⟩)
    (by rw [one_smul]; exact ⟨V, X, Y, U, i₁, i₂, i₃, i₄, tie.mono (Set.subset_univ _) (by gcongr; linarith only [F.coe_nonneg, T.coe_nonneg])⟩)

end FormsAsCovers.Summit.Far.Lift.Wider
