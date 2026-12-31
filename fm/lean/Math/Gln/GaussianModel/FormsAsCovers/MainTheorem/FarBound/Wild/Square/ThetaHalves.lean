import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.Pullback
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.Shtukas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.BigPolytope
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.TotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open Filter Set Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField Counted Total Robustness Robustness.Bridge
open GaussianFoundations (Lin World)
open Grand.Variety (emb)
open FormsAsCovers.Blur.True (thetas)
open scoped Grand.Volume

variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d₀ d' : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P d₀} {X' : Summit.Model P' d'}

namespace Half

variable {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π) (f : X₀.Hom X' π) {Q V : P → ℝ} {E : P' → ℝ} (big : X₀.IsBig (Q + V)) (mem : E ∈ h.cone) (le : π V ≤ E)
include f big mem le

theorem exists_below {A} (c : IsConvex A) : ∃ C > (0 : ℝ), h.Below A (C • π Q) := by
  obtain ⟨D, c, F, m, l⟩ := h.exists_le c
  obtain ⟨C, z, k⟩ := exists_effective c big
  refine ⟨C, z, fun t p => ⟨_, add_mem (h.cone.smul_mem (mul_pos z p).le mem) (h.cone.smul_mem p.le m), ((k t p).pull f).mono fun x => ?_⟩⟩
  simp only [map_sub, map_smul, map_add]
  have := mul_le_mul_of_nonneg_left (l x) p.le
  dsimp at this ⊢; linarith [mul_le_mul_of_nonneg_left (le x) (mul_pos z p).le]

theorem below {Z A B} (k : X₀.AtMost Z A B) (z : 0 ≤ Z) (m : π Z ∈ h.cone) {a : ℝ} (pos : 0 < a) : h.Below (π A) (π B + a • π Q) := fun t p => by
  obtain ⟨N, k, z⟩ := ((Model.Negligible.smul k z (posPart_nonneg _) t (big.smul (mul_pos pos p))).and (eventually_ge_atTop 0)).exists
  refine ⟨_, add_mem (h.cone.smul_mem (mul_pos pos p).le mem) (h.cone.smul_mem z m),
    ((k.mono (sub_le_sub_left (smul_le_smul_of_nonneg_left (le_posPart _) p.le) _)).pull f).mono fun x => ?_⟩
  simp only [map_sub, map_smul, map_add]
  dsimp; linarith [mul_le_mul_of_nonneg_left (le x) (mul_pos pos p).le]

end Half

theorem Kind.polytope_mem {E : Type} [AddCommGroup E] {K : Kind X} {v : P → Val E} (h : ∀ ψ, (v · ψ) ∈ K.cone) {D} (q : IsPolytope D) : D ∘ v ∈ K.cone := by
  obtain ⟨s, ne, rfl⟩ := q
  exact mem_of_eq_of_mem (s := (K.cone : Set (P → ℝ))) (y := s.sup' ne fun ψ p => v p ψ) (funext fun _ => by simp) (Finset.sup'_mem _ (fun _ a _ => K.sup_mem a) s ne _ fun ψ _ => h ψ)

theorem exists_polytope {n} (s : Finset (X.E n)) : ∃ Δ, IsPolytope Δ ∧ 0 ≤ Δ ∧ span₀ (fun ψ p => X.val n p ψ) s = Δ ∘ X.val n := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, .zero, le_rfl, rfl⟩
  | cons ψ s no ih => obtain ⟨Δ, q, z, eq⟩ := ih; exact ⟨Toric.lin ψ ⊔ Δ, by fun_prop, le_sup_of_le_right z, (Finset.fold_cons no).trans (congrArg _ eq)⟩

theorem exists_vertices {P : Type} {n} [HasField n] [NeZero n] [Meets d P] {W : Counted P} {A : W.Atlas} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} (Θ : Polytopes.Thetas n)
    (all : ⋃ j, Θ.Φ j = ↑V ∩ thetas n) (χ : P → Chain n) (u : V →+ W.E) (val : ∀ {v : V}, v.1 ∈ thetas n → ∀ p, W.val p (u v) = (χ p).G (Θ.γ 0) - (χ p).G v.1)
    (has : ∀ v, ∀ᶠ m in atTop, u v ∈ (A.piece m).V) (j) : ∃ (m : ℕ) (s : Finset (A.piece m).V),
    Θ.Q χ j = span₀ (fun ψ p => A.model.val m p ψ) s ∧ ∀ ψ ∈ Submodule.span ℚ (s : Set (A.piece m).V), ψ.1 ∈ range u := by
  have fin := ((Θ.finite j).preimage (Subtype.val_injective (p := (· ∈ V))).injOn)
  obtain ⟨m, has⟩ := (fin.eventually_all.2 fun v _ => has v).exists
  refine ⟨m, ((fin.image u).preimage Subtype.val_injective.injOn).toFinset, (eq_of_forall_ge_iff fun D =>
    (Finset.fold_op_rel_iff_and (r := fun a b : P → ℝ => b ≤ a) sup_le_iff).trans ⟨fun k p => ?_, fun l => ⟨(Θ.Q_nonneg _ j).trans l, fun ψ i p => ?_⟩⟩).symm,
    Submodule.span_le (p := u.toRatLinearMap.range.comap (A.piece m).V.subtype).2 fun _ i => by obtain ⟨v, -, e⟩ := (Finite.mem_toFinset _).1 i; exact ⟨v, e⟩⟩
  · obtain ⟨φ, i, e⟩ := Polytopes.exists_vertex (c := χ) (Θ.finite j) (Θ.nonempty j) (Θ.γ 0) p
    let v : V := ⟨φ, (all.le (mem_iUnion_of_mem j i)).1⟩
    exact (e.symm.trans (val (v := v) (Θ.subset j i) p).symm).trans_le (k.2 ⟨_, has v i⟩ ((Finite.mem_toFinset _).2 ⟨v, i, rfl⟩) p)
  obtain ⟨v, i, e⟩ := (Finite.mem_toFinset _).1 i
  exact ((congrArg (W.val p) e.symm).trans (val (Θ.subset j i) p)).trans_le ((Polytopes.le_hull (Θ.finite j) i _ p).trans (l p))

theorem Core.pad_eq {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {B : Diagonal.True.Fibred 𝓖 X Unit}
    {B' : Diagonal.True.Fibred 𝓖 X' ι} {i π K} (k : Core B B' i π K) (D j) :
    emb k.half.B.Ω (moved X X' k.change).F '' k.half.B.chart.variety.pad D j = k.change.hom '' (emb B.Ω X.F '' B.chart.variety.pad D j) :=
  (congrArg _ (B.chart.pad_map (K := X.k) (K' := X'.k) k.lower.hom D j)).trans (by simp only [image_image]; rfl)

open Diagonal.True Summit.Model in
theorem Core.exists_common {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [Fintype ι] {B : Diagonal.True.Fibred 𝓖 X Unit}
    {B' : Diagonal.True.Fibred 𝓖 X' ι} {i π K} (k : Core B B' i π K) (ψ : B.V) (q : ℚ) : ∃ n χ,
    (X'.line.chart n).x χ ∈ range (emb k.line.half.B.L (moved X X'.line k.line.change).F) ∧ (X'.line.val n · χ) = fun p => X.val B.stage (π p.1) (B.exp ψ) + q * p.2 := by
  obtain ⟨m, f, maps, val⟩ := k.maps
  refine ⟨m, (f ψ, q), mem_of_eq_of_mem (y := new X' q * up X' ((X'.chart m).x (f ψ))) (by first | rfl | exact ((Line.rational X'.k X'.F ℚ).commute ..).eq.symm) ?_, funext fun p => by rw [← val]; rfl⟩
  exact (@emb _ X'.line.F _ _ k.toWider.line.consts).toRingHom.range.mul_mem (k.fibred.new_mem q) (k.fibred.mem_range_emb_large (k.small_le ⟨_, maps.x ψ⟩))

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (c : Polytopes.Ready L n)
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total c.𝓖 𝓗 S) (full : T.IsFull) (C : full.fibres.base.Small)
  (E : Source.Has.Embedding (W := T.source) (𝓖 := c.𝓖) (T.source.has (some true)) c.M (c.Θ.γ 0))

local notation "𝔠" => fun p => Pair.chain (Prod.fst (Total.place T p))

def exps : c.V →+ T.counted.E := (T.source.has (some true)).exp.comp E.exp

theorem val_exps {v : c.V} (m : v.1 ∈ thetas n) (p) : T.counted.val p (exps c T E v) = (𝔠 p).G (c.Θ.γ 0) - (𝔠 p).G v.1 := by
  have this (ψ) : T.counted.val p ((T.source.has (some true)).exp ψ) = -(𝔠 p).val ψ := by
    change Over.val (T.place p) (-((ψ + Total.legs n 0, 0), 0)) = _; rw [map_neg]; simp [Over.val, Pair.val]
  exact (this _).trans (by simp only [E.val _ v (m.2.1.trans m.2.2.symm), m.2.1, one_mul, neg_sub])

variable [Fintype ι]

set_option maxHeartbeats 3200000 in
theorem eventually_half_cover_condition (far := false) : ∀ᶠ A₀ in T.counted.models, ∀ᶠ A in T.counted.models, ∀ (good : IsGood (W := T.counted) T.P full.fibres C A) (R) {X' : Summit.Model P' d'}
    {F : Diagonal.True.Fibred c.𝓖 X' ι} {i π K} (k : Core (good.fibred A.places R) F i π K) (f : A₀.model.Hom X' (· ∘ π)), f.change.hom = k.change.hom →
    (∀ m (ψ : (A.piece m).V), ψ.1 ∈ range (exps c T E) → k.Shares m ψ) → (∀ ψ : C.V, (fun p => T.counted.val (π p) (full.fibres.hom.exp ψ.1)) ∈ K.cone) →
    Polytopes.legs 𝔠 ∘ π ∈ K.cone → ∃ B : k.half.AveragingModelData c.M.X (c.Θ.Q 𝔠) far, B.hom = k.change.hom.comp E.hom ∧
      (∃ Z : Widths A₀.model, (∀ (good : IsGood (W := T.counted) T.P full.fibres C A₀) R, Z.Absorbs (good.fibred A₀.places R).toFibration) ∧ c.Θ.Q 𝔠 ≤ Z.W ∧
        ∀ j, B.Z.W j = Z.W j ∘ π + cond far 0 X'.first ∧ ∃ D, IsPolytope D ∧ Z.W j ∘ π = (A₀.model.first + c.Θ.Q 𝔠 j) ∘ π + k.half.polytope D) ∧
      ∀ᶠ j in atTop, ∀ ⦃U V⦄, A₀.model.AtMost (Polytopes.legs 𝔠) U V → ∀ a > (0 : ℝ), k.half.Below (U ∘ π) (V ∘ π + a • c.Θ.Q 𝔠 j ∘ π) := by
  have := c.M.countable
  have has := eventually_countable_forall.2 fun v : c.V => T.counted.eventually_mem (exps c T E v)
  have big {A : T.counted.Atlas} (has : ∀ v, ∀ᶠ m in atTop, exps c T E v ∈ (A.piece m).V) (good : IsGood (W := T.counted) T.P full.fibres C A) (R) :
      ∀ᶠ j in atTop, ∃ K : ℝ, A.model.IsBig (c.Θ.Q 𝔠 j + K • (good.fibred A.places R).Z) := by
    obtain ⟨v, pos, lim⟩ := (isShtukas T A).exists_volume c.Θ
    refine (lim.eventually_const_lt pos).mono fun j pos => ?_
    obtain ⟨m, s, e, -⟩ := exists_vertices (W := T.counted) c.Θ c.exhausts 𝔠 (exps c T E) (val_exps c T E) has j
    obtain ⟨Δ, q, z, eq⟩ := exists_polytope (X := A.model) s
    rw [e.trans eq] at pos ⊢
    exact exists_isBig good R q z pos
  filter_upwards [true_holds c T full C E, eventually_isGood (W := T.counted) T.P full.fibres C, has] with A₀ holds good₀ has₀
  filter_upwards [true_holds c T full C E, has] with A inside has good R X' F i π K k f same shares base legs
  obtain ⟨g, same⟩ : ∃ g : Pull A₀.model X' π, g.hom = k.change.hom := ⟨.of f, same⟩
  obtain ⟨⟨I, hom, -⟩, I₀, hom₀, -, holds⟩ := And.intro (inside good R) (holds good₀ someSplit)
  have true := isShtukas T A₀
  have convex (j) : IsConvex (c.Θ.Q 𝔠 j) := by
    obtain ⟨m, s, e, -⟩ := exists_vertices (W := T.counted) c.Θ c.exhausts 𝔠 (exps c T E) (val_exps c T E) has j
    obtain ⟨Δ, q, -, eq⟩ := exists_polytope (X := A.model) s
    exact e.trans eq ▸ A.model.isConvex q
  obtain ⟨Z, absorbs, le, shape⟩ := exists_widths (good₀.fibred A₀.places someSplit).toFibration A₀.model.isConvex_first le_rfl convex (c.Θ.Q_nonneg 𝔠) (c.Θ.Q_mono 𝔠)
  have cone {D} (q : IsPolytope D) : k.half.polytope D ∈ K.cone := Kind.polytope_mem (v := fun p => (A.model.val k.half.B.stage (π p)).comp k.half.B.exp) base q
  have box (t : ℝ) := And.intro (K.cone.smul_mem (abs_nonneg t) (cone (good₀.fibred A₀.places someSplit).isPolytope_cube))
    fun p => mul_le_mul_of_nonneg_right (le_abs_self t) ((good₀.fibred A₀.places someSplit).Z_nonneg (π p))
  have below : ∀ᶠ j in atTop, ∀ ⦃U V⦄, A₀.model.AtMost (Polytopes.legs 𝔠) U V → ∀ a > (0 : ℝ), k.half.Below (U ∘ π) (V ∘ π + a • c.Θ.Q 𝔠 j ∘ π) :=
    (big has₀ good₀ someSplit).mono fun j ⟨t, big⟩ _ _ l _ p => k.half.below f big (box t).1 (box t).2 l (add_nonneg true.areLegs.nonneg.1 true.areLegs.nonneg.2) legs p
  have value {v : c.V} (m : v.1 ∈ thetas n) (a : ℚ) : (fun p => T.counted.val (π p) (exps c T E (a • v))) = (a : ℝ) • fun p => (𝔠 (π p)).G (c.Θ.γ 0) - (𝔠 (π p)).G v.1 :=
    funext fun p => by rw [map_rat_smul, map_rat_smul, val_exps c T E m, Rat.smul_def]; rfl
  obtain ⟨gen, scalars⟩ := generates_of_scalars (X := X') (M := c.M) c.Θ c.exhausts (c := (𝔠 <| π ·)) (f := X'.self.embed.comp (k.change.hom.comp E.hom))
    (fun v m => funext (val_exps c T E m <| π ·) ▸ g.convex (Divisors.unit_mem (A.places.unit (exps c T E v)))) fun a v m => by
      obtain ⟨j, mem⟩ := (has (a • v)).exists
      exact value m a ▸ mem_of_eq_of_mem (congrArg (X'.self.embed <| k.change.hom ·) ((E.hom_x _).trans ((A.piece j).x ⟨_, mem⟩).symm)) (shares j ⟨_, mem⟩ ⟨_, rfl⟩).common.1
  obtain ⟨U, cU, pU, eU⟩ : ∃ U, IsConvex U ∧ 0 ≤ U ∧ cond far 0 X'.first = U := by
    cases far; exacts [⟨_, X'.isConvex_first, X'.first_nonneg, rfl⟩, ⟨0, Divisors.unit_mem (zero_mem _), le_rfl, rfl⟩]
  rw [eU]
  let Z' : Widths X' far := ⟨(Z.W · ∘ π + U), fun j => eU.trans_le (le_add_of_nonneg_left fun _ => Z.nonneg j _), fun _ _ l _ => add_le_add (Z.mono l _) le_rfl,
    fun j => Divisors.add_mem (g.convex (Z.convex j)) cU⟩
  replace holds := holds Z absorbs le
  rw [Inside.fn, hom₀] at holds
  have lower (a) : k.change.hom (emb _ A.model.F (I.legs a)) = k.change.hom.comp E.hom (emb _ _ a) := congrArg k.change.hom (hom ▸ I.hom_emb a).symm
  obtain ⟨j, inv⟩ := open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Diagonal in exists_lift k.change.j (.id _) k.onto
  refine ⟨{ hom := k.change.hom.comp E.hom, small := I.small.comp j, legs a := k.small_le ⟨_, lower a⟩, lower a := ⟨_, lower a⟩, convex, Z := Z', generates := gen
            const a := (lower _).symm.trans ((congrArg k.change.hom ((congrArg _ (I.legs_small _)).trans ((good.fibred A.places R).tower _))).trans
              ((k.change.const _).trans (congrArg _ (inv a))))
            hull := I.hull.mono fun _ h t Λ p => (h t Λ p).trans ((k.excess_eq ((c.M.X.tower.finite ..).image _) p).ge.trans (by rw [hom, image_image]; rfl))
            flows := ⟨k.flow.hom, k.flow.inv, k.flow.const, k.stable, (k.flow.systems · ·)⟩
            dim := show _ + 2 = _ by have := T.rank; omega
            fits := (big has good R).mono fun j big => ⟨big, let ⟨m, s, e, mem⟩ := exists_vertices (W := T.counted) c.Θ c.exhausts 𝔠 (exps c T E) (val_exps c T E) has j; ⟨m, s, e, fun ψ i => (shares m ψ (mem ψ i)).common⟩⟩
            holds := by have := g.holds (Z' := Z') (fun _ => le_add_of_nonneg_right pU) holds; rw [same] at this; exact this scalars
            pad {D ε} q p := (absorbs.pad (ε := ε / 4) q (by positivity)).mono fun i h => ((g.gen (Z' := Z') (fun _ => le_add_of_nonneg_right pU) (h.subset (image_comp A₀.model.self.embed (emb (good₀.fibred A₀.places someSplit).Ω A₀.places.model.F) _).ge)
              (by positivity)).mono (by linarith)).subset (by
                rw [same]
                exact ((image_comp X'.self.embed ..).trans (congrArg _ (k.pad_eq D i))).le)
            close := fun a one => ?_, narrow := ?_, maps := fun {D} q => ?_ }, rfl,
    ⟨Z, fun _ _ => absorbs, le, fun j => ⟨rfl, (shape j).imp fun _ => .imp_right (congrArg (· ∘ π))⟩⟩, below⟩
  · have p := half_pos (sub_pos.2 one)
    filter_upwards [below, true.eventually_atMost_add_smul_div c.Θ p] with j below late m
    exact (below (late 0 m) _ p).trans (.of_le fun x => show c.Θ.Q 𝔠 j (π x) + _ * c.Θ.Q 𝔠 j (π x) + _ * c.Θ.Q 𝔠 j (π x) ≤ a * c.Θ.Q 𝔠 j (π x) by linarith)
  · obtain ⟨j, t, big⟩ := (big has₀ good₀ someSplit).exists
    obtain ⟨b, z, l⟩ := k.half.exists_below f big (box t).1 (box t).2 (Divisors.add_mem (g.convex A₀.model.isConvex_first) cU)
    refine ⟨b + 1, by positivity, fun m => ⟨max j m, ?_⟩⟩
    obtain ⟨D, q, e⟩ := shape m
    have null : k.half.Below (k.half.polytope D) 0 := fun t p => ⟨_, K.cone.smul_mem p.le (cone q), .of_nonneg (by simp)⟩
    refine ((Half.Below.of_le fun x => ?_).trans ((l.add null).add (.of_le (le_refl (c.Θ.Q 𝔠 m ∘ π))))).trans (.of_le fun x => ?_)
    · change Z.W m (π x) + U x ≤ A₀.model.first (π x) + U x + k.half.polytope D x + c.Θ.Q 𝔠 m (π x)
      linarith [show Z.W m (π x) = A₀.model.first (π x) + c.Θ.Q 𝔠 m (π x) + k.half.polytope D x from congrFun e _]
    change b * c.Θ.Q 𝔠 j (π x) + 0 + c.Θ.Q 𝔠 m (π x) ≤ (b + 1) * c.Θ.Q 𝔠 _ (π x)
    nlinarith [c.Θ.Q_mono 𝔠 (le_max_left j m) (π x), c.Θ.Q_mono 𝔠 (le_max_right j m) (π x)]
  obtain ⟨m, f, maps, val⟩ := k.maps
  convert! sections_systems (X := X') (A := (good.fibred A.places R).chart.map k.lower) (φ := emb k.Small X'.F) (m := m) (f := f) (⟨·, (k.tower _).symm⟩)
    ⟨maps.x, maps.base.congr fun _ => image_comp (emb k.Small X'.F) k.lower.hom _⟩ q using 2
  exact funext fun p => congrArg D (AddMonoidHom.ext fun φ => (val p φ).symm)

set_option maxHeartbeats 3200000 in
theorem product_line_admits_averaging : ∀ᶠ A₀ in T.counted.models, ∃ (A : T.counted.Atlas) (h : Half A.model A₀.model.line (LinearMap.funLeft ℝ ℝ Prod.fst)) (B : h.AveragingModelData c.M.X (c.Θ.Q 𝔠)),
    B.hom = (Diagonal.True.old A₀.model).comp E.hom ∧ (|·.2|) ∈ h.cone ∧ Polytopes.legs 𝔠 ∘ Prod.fst ∈ h.cone ∧
    (∀ U ∈ (rest A₀.places (full.fibres.index ())).cone, U ∘ Prod.fst ∈ h.cone) ∧
    (∀ U ∈ h.cone, ∀ V ∈ h.cone, U ⊔ V ∈ h.cone) ∧ (∀ (ψ : C.V) (q : ℚ), h.Common fun p => T.counted.val p.1 (full.fibres.hom.exp ψ.1) + q * p.2) ∧
    (∀ D, IsPolytope D → ∃ Δ, IsPolytope Δ ∧ h.polytope D = fun p => Δ (((T.counted.val p.1).comp full.fibres.hom.exp).comp C.V.subtype.toAddMonoidHom)) ∧
    (∃ Z : Widths A₀.model, (∀ (good : IsGood (W := T.counted) T.P full.fibres C A₀) R, Z.Absorbs (good.fibred A₀.places R).toFibration) ∧ c.Θ.Q 𝔠 ≤ Z.W ∧
      ∀ j, B.Z.W j = Z.W j ∘ Prod.fst + A₀.model.line.first ∧ ∃ D, IsPolytope D ∧ Z.W j ∘ Prod.fst = (A₀.model.first + c.Θ.Q 𝔠 j) ∘ Prod.fst + h.polytope D) ∧
    ∀ᶠ j in atTop, ∀ ⦃U V⦄, A₀.model.AtMost (Polytopes.legs 𝔠) U V → ∀ a > (0 : ℝ), h.Below (U ∘ Prod.fst) (V ∘ Prod.fst + a • c.Θ.Q 𝔠 j ∘ Prod.fst) := by
  have := c.M.countable
  have : Countable C.V := have : Module.Finite ℚ C.V := C.chart.finite
    Finsupp.Countable.of_moduleFinite (R := ℚ)
  obtain ⟨⟨Δ, q, -, eq⟩, A⟩ := And.intro (exists_legs_polytope full) (nonempty_of_neBot T.counted.models)
  have log := Real.log_pos one_lt_two
  filter_upwards [eventually_half_cover_condition (P' := T.P × ℝ) (ι := Unit) c T full C E, eventually_core (W := T.counted) full.fibres (exp_fibre full) C,
    eventually_isGood (W := T.counted) T.P full.fibres C, eventually_countable_forall.2 fun v : c.V => T.counted.eventually_mem (exps c T E v),
    eventually_countable_forall.2 fun ψ : C.V => T.counted.eventually_mem (full.fibres.hom.exp ψ.1), eventually_rest (W := T.counted) T.P (exp_fibre full) (val := T.counted.val)
      (w := Graph.weak) (Divisors.smul_mem log.le (isShtukas T A.some).convex_legs) fun ε p => ⟨Δ, q, fun x => by
        rw [← eq]; exact (abs_eq_zero.2 (sub_self _)).trans_le (mul_nonneg p.le ((majorant_pos x).le.trans (A.some.model.le_weak x)))⟩] with A₀ hosts core good₀ has base legs
  obtain ⟨A, hosts, core, good⟩ := (hosts.and (core.and (eventually_isGood (W := T.counted) T.P full.fibres C))).exists
  obtain ⟨k, e⟩ := core good someSplit C good₀ someSplit
  replace legs := Kind.fst_mem (inv_smul_smul₀ log.ne' (Polytopes.legs 𝔠) ▸ PointedCone.smul_mem _ (inv_pos.2 log).le (legs A₀.places rfl rfl))
  obtain ⟨B, hom, rest⟩ := hosts good someSplit k.line A₀.model.toLine (DFunLike.ext _ _ fun a => by rw [Core.line_hom, e, same_hom]; rfl)
    (fun m ψ ⟨v, i⟩ => (Core.shares e (fun _ _ => rfl) (k := (has v).exists.choose) (mem_of_eq_of_mem i.symm (has v).exists.choose_spec)).line)
    (fun ψ => Kind.fst_mem (val_mem_rest A₀.places (base ψ).exists.choose_spec (exp_fibre full _))) legs
  refine ⟨A, k.line.half, B, hom.trans (DFunLike.ext _ _ fun a => (k.line_hom _).trans (by rw [e, same_hom]; rfl)),
    mem_of_eq_of_mem (funext fun _ => by simp [abs_eq_max_neg]) (Kind.sup_mem (Kind.snd_mem 1) (Kind.snd_mem (-1))), legs, fun _ => Kind.fst_mem,
    fun _ m _ => Kind.sup_mem m, fun ψ q => ⟨Submodule.add_mem _ (Kind.fst_mem (val_mem_rest A₀.places (base ψ).exists.choose_spec (exp_fibre full _))) (Kind.snd_mem q), ?_⟩,
    fun D q => ⟨D, q, rfl⟩, rest⟩
  exact k.exists_common ψ q

end FormsAsCovers.Summit.Far.Halves
