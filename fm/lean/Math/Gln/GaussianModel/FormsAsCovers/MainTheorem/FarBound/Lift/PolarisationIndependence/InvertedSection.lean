import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PolarisationIndependence.TriangulatedClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PolarisationIndependence.RowCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ClosureProperties
import Gln.GaussianModel.Ramanujan.Stability.Lines.Gluing

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Same
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Transport GenericFibreTheory.Rational ZeroObject
open FormsAsCovers.Shear (tw sec twAdd natural_sec)
open Robustness.Ranks (isIso_sec isIso_of_split)
open Hall.Angles.Ordinary (h₀ isLength_h₀)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' 𝔸'' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R} {g : G} {y : Subring.center B} {θ : ℝ}

variable (𝔸 R y g) in
def inverts : ObjectProperty (𝔸.Mod R) := fun X => ∀ a : G, lossAt a (a + g) y.1 X ≤ 0

instance : (inverts 𝔸 R g y).IsClosedUnderIsomorphisms := ⟨fun e x a => ((isSize_lossAt ..).iso e).ge.trans (x a)⟩

instance : (inverts 𝔸 R g y).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun _ => (isSize_lossAt ..).zero.le⟩
  isStableUnderShiftBy n := ⟨fun _ x a => (lossAt_shift n).trans_le (x a)⟩
  ext₂' _ t x z := ObjectProperty.le_isoClosure _ _ fun a => (lossAt_ext ⟨_, _, _, t⟩).trans (add_nonpos (x a) (z a))

theorem inverts_tw (u : G) (x : inverts 𝔸 R g y X) : inverts 𝔸 R g y ((tw 𝔸 R u).obj X) := fun a => by
  rw [lossAt_tw, add_right_comm]; exact x _

theorem inverts_onMod (V) (x : inverts 𝔸 R g y X) : inverts 𝔸 R g y (((onMod 𝔸 R).obj V).obj X) :=
  ObjectProperty.prop_of_iso _ (matSum (onMod 𝔸 R ⋙ (evaluation _ _).obj X) V ≪≫ biproduct.isoProduct _).symm
    (ObjectProperty.prop_product _ fun i => ObjectProperty.prop_of_iso _ ((onModIso 𝔸 R (V.X i)).app X).symm (inverts_tw _ x))

theorem inverts_switch [Transport.Same 𝔸 𝔸'] : inverts 𝔸' R g y ((switch 𝔸').obj X) ↔ inverts 𝔸 R g y X := forall_congr' fun a => by
  refine iff_of_eq (congrArg (· ≤ 0) ((hasSum_lossAt ..).unique ((hasSum_lossAt a (a + g) y.1 X).congr_fun fun j => ?_)))
  obtain ⟨e⟩ := coh_switch 𝔸' j X
  have := (GrMod.isIso_iff e.hom).1 inferInstance
  rw [isoError_eq, isoError_eq, ← rank_comp_mono _ (e.hom.app _), e.hom.comm, rank_epi_comp, len_congr (asIso (e.hom.app _)), len_congr (asIso (e.hom.app _))]

theorem inverts_cut {σ : Stability (𝔸.Mod R)} (t : σ.Cuts θ X Y Z) (up : σ.below θ ((tw 𝔸 R g).obj X)) (m : inverts 𝔸 R g y Y) :
    inverts 𝔸 R g y X ∧ inverts 𝔸 R g y Z := by
  suffices x : inverts 𝔸 R g y X from ⟨x, fun a => ((isSize_lossAt ..).le₃ t.1).trans (add_nonpos (x a) (m a))⟩
  obtain ⟨i, q, k⟩ := t.1
  have c : σ.IsCut θ i q := ⟨k, t.2, t.3⟩
  have := isIso_sec.2 m
  obtain ⟨v, k⟩ := c.lift up ((tw 𝔸 R g).map i ≫ inv (sec y g Y))
  exact isIso_sec.1 (isIso_of_split v (.inl (c.lo_ext t.2 (by rw [Category.assoc, k, ← Category.assoc, ← natural_sec]; simp))))

def period (x : inverts 𝔸 R g y X) (u : G) : (tw 𝔸 R u).obj X ≅ (tw 𝔸 R (u + g)).obj X :=
  @asIso _ _ _ _ _ (isIso_sec.2 (inverts_tw u x)) ≪≫ twAdd rfl X

variable [Module ℝ G]

theorem iff_of_periodic {p : G → Prop} (per : Function.Periodic p g) (up : ∀ u, ∀ x ≥ (0 : ℝ), p u → p (u + x • g)) (u) (x : ℝ) : p u ↔ p (u + x • g) := by
  have key (u) (x : ℝ) (h : p u) : p (u + x • g) := by
    rw [← per.nsmul ⌈-x⌉₊, add_assoc, ← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
    exact up u _ (by linarith [Nat.le_ceil (-x)]) h
  exact ⟨key u x, fun h => by simpa using key _ (-x) h⟩

variable (A : Rich 𝔸) (A' : Rich 𝔸')

theorem up_of_good {σ : Stability (𝔸.Mod R)} {z K} (good : Hall.Angles.Regular.Good (s := A.divisible.setting R one_pos) σ z K) (nef : g ∈ A.nef) :
    σ.below θ X → σ.below θ ((tw 𝔸 R g).obj X) :=
  (Frame.turns_of_multiples (σ := σ) A .polar (Hall.Angles.Regular.speed_nonneg r K) fun a p => by
    have t : σ.Turns _ (tw 𝔸 R (A.divisible.deg (1 * -a))).obj _ := good.speed (-a)
    rw [one_mul, map_neg, Rich.deg_eq, Rat.cast_neg, abs_neg, abs_of_nonneg (by positivity)] at t
    exact t.below).1 nef

theorem twist_iff {σ : Stability (𝔸.Mod R)} {z K} (good : Hall.Angles.Regular.Good (s := A.divisible.setting R one_pos) σ z K) (nef : g ∈ A.nef)
    (m : inverts 𝔸 R g y X) (u) (x θ : ℝ) : (σ.below θ ((tw 𝔸 R u).obj X) ↔ σ.below θ ((tw 𝔸 R (u + x • g)).obj X)) ∧
      (σ.above θ ((tw 𝔸 R u).obj X) ↔ σ.above θ ((tw 𝔸 R (u + x • g)).obj X)) := by
  refine ⟨iff_of_periodic (p := fun u => σ.below θ ((tw 𝔸 R u).obj X)) (fun u => propext (below_congr (period m u).symm))
    (fun u x p b => (up_of_good A good (A.nef.smul_mem p nef) b).of_iso (twAdd rfl X)) u x,
    not_iff_not.1 (iff_of_periodic (p := fun u => ¬ σ.above θ ((tw 𝔸 R u).obj X)) (fun u => propext (above_congr (period m u).symm).not) (fun u x p => mt fun b => ?_) u x)⟩
  exact σ.above_iff.2 fun Y k => (Perp.map_iff (tw 𝔸 R (x • g))).1 ((up_of_good A good (A.nef.smul_mem p nef) k).perp (b.of_iso (twAdd rfl X).symm))

include A in
theorem inverts_limit {μ : 𝔸.Mod R → ℝ} {K : ℝ} (le : ∀ X, ‖X‖ ≤ K * μ X) (pos : ∀ X, 0 ≤ μ X)
    (h : ∀ ε > 0, ∃ X Z, inverts 𝔸 R g y X ∧ μ Z ≤ ε ∧ (IsExt X Y Z ∨ IsExt Z Y X)) : inverts 𝔸 R g y Y := fun a => by
  obtain ⟨c, u, v⟩ := (((IsAmple.polar (A := A)).eventually a).and ((IsAmple.polar (A := A)).eventually (a + g))).exists
  refine le_of_forall_gt fun ε p => ?_
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (2 * |(cost r c : ℝ)| * |K|)
  obtain ⟨X, Z, x, l, t⟩ := h δ δ0
  have k : lossAt a (a + g) y.1 Y ≤ lossAt a (a + g) y.1 Z := by
    obtain t | t := t <;> linarith [x a, lossAt_ext (a := a) (b := a + g) (s := y.1) t]
  have := pos Z; have := size_nonneg 𝔸.h Z
  grw [k, lossAt_le, row_le A.mem u, row_le A.mem v, le_abs_self (cost r c : ℝ), size_polar, le, le_abs_self K, l]
  linarith only [small]

variable (R y g) in
abbrev part : Part (A.divisible.setting R one_pos) := ⟨inverts 𝔸 R g y, Hall.Angles.Ordinary.hasKoszul _ _, fun _ _ => inverts_tw _⟩

variable [Transport.Same 𝔸 𝔸']

variable (R y g) in
abbrev into : (part R g y A).setting.D ⥤ (A'.divisible.setting R one_pos).D := (inverts 𝔸 R g y).ι ⋙ switch 𝔸'

theorem χ_switch {c : ℚ} (e : 𝔸'.h = 𝔸.h + (c : ℝ) • g) (m : inverts 𝔸 R g y X) :
    (A'.divisible.setting R one_pos).χ ((switch 𝔸').obj X) = (A.divisible.setting R one_pos).χ X := by
  have per : Function.Periodic X.obj.chi g := fun u => by
    simpa only [Frame.chi_shift, zero_add] using (GenericFibreTheory.Test.additive_chi (0 : G)).iso (period m u).symm
  refine congrArg (fun q : Polynomial ℝ => Hall.Angles.Regular.jet r (q.comp _)) (Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem (f := fun n : ℤ => ((n * c.den : ℚ) : ℝ)) (fun a b h => by simpa using h) fun n => ?_))
  refine ((A'.divisible.exists_poly _).choose_spec.2 _).symm.trans (.trans ?_ ((A.divisible.exists_poly X).choose_spec.2 _))
  rw [Rich.deg_eq, Rich.deg_eq, e, smul_add, smul_smul, ← Rat.cast_mul, mul_assoc, c.den_mul_eq_num, ← Int.cast_mul, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
  refine .trans ?_ (per.zsmul (n * c.num) _)
  simp only [Large.chi, show ∀ a j, ((switch 𝔸').obj X).obj.hl a j = _ from Same.homologyLength_large_obj X.obj]

theorem embeds {c : ℚ} (e : 𝔸'.h = 𝔸.h + (c : ℝ) • g) (nef : g ∈ A'.nef) : Embeds (into R g y A A') := by
  refine ⟨fun X => χ_switch A A' e X.2, fun {σ z K} good => ?_, fun {σ z K} good a θ X => ?_⟩
  · let τ : Stability (𝔸.Mod R) := Stability.comap (D := 𝔸'.Mod R) σ (switch 𝔸')
    have cut (θ X) (m : inverts 𝔸 R g y X) : inverts 𝔸 R g y (τ.lo θ X) ∧ inverts 𝔸 R g y (τ.hi θ X) :=
      have t := τ.cuts θ X
      (inverts_cut (σ := σ) ⟨t.1.map (switch 𝔸'), t.2, t.3⟩ (up_of_good A' good nef t.2) (inverts_switch.2 m)).imp inverts_switch.1 inverts_switch.1
    exact ⟨⟨τ.restrict (inverts 𝔸 R g y) cut, _, τ.additive.comp (inverts 𝔸 R g y).ι,
      fun a b l n => τ.sector a b l (mt (IsZero.of_full_of_faithful_of_isZero (inverts 𝔸 R g y).ι _) n)⟩, .rfl, .rfl, fun _ => rfl⟩
  · have k := twist_iff A' good nef (inverts_switch.2 X.2) (A.divisible.deg (1 * a)) ((1 * a : ℚ) * c) θ
    rw [show A.divisible.deg (1 * a) + (((1 * a : ℚ) : ℝ) * c) • g = A'.divisible.deg (1 * a) by rw [Rich.deg_eq, Rich.deg_eq, e, smul_add, smul_smul]] at k
    exact ⟨(below_congr (switchTw _ X.obj).symm).trans k.1, (above_congr (switchTw _ X.obj).symm).trans k.2⟩

variable (R) in
abbrev IsBased (τ : Stability (𝔸.Mod R)) : Prop := Based (s := A.divisible.setting R one_pos) h₀ (fun X : 𝔸.Mod R => ‖X‖) τ

include A' in
theorem complete {σ : Stability (inverts 𝔸 R g y).FullSubcategory} {τ : Stability (𝔸'.Mod R)} {K} (c : τ.Complete τ.mass) (le : ∀ X, ‖X‖ ≤ K * τ.mass X)
    (mass : ∀ X, τ.mass ((switch 𝔸').obj X.obj) = σ.mass X) (lo : ∀ θ X, σ.below θ X → τ.below θ ((switch 𝔸').obj X.obj))
    (hi : ∀ θ X, σ.above θ X → τ.above θ ((switch 𝔸').obj X.obj)) : σ.Complete σ.mass := by
  rw [show σ.mass = fun X => (τ.comap (switch 𝔸')).mass X.obj from funext fun X => by rw [Stability.mass_comap, mass]]
  refine Slicing.Complete.restrict (inverts 𝔸 R g y) (Shear.isComplete_comap (switch 𝔸') c) (ε := 0)
    ⟨fun θ X b => by rw [add_zero]; exact lo θ X b, fun θ X b => by rw [sub_zero]; exact hi θ X b⟩
    fun X h => (inverts_switch (𝔸' := 𝔸')).1 (inverts_limit A' le τ.mass_nonneg fun ε pos => ?_)
  obtain ⟨Y, Z, m, l, t⟩ := h ε pos
  rw [Stability.mass_comap] at l
  exact ⟨(switch 𝔸').obj Y, (switch 𝔸').obj Z, inverts_switch.2 m, l, t.imp (·.map (switch 𝔸')) (·.map (switch 𝔸'))⟩

variable (y) in
theorem exists_rooted {c : ℚ} (e : 𝔸'.h = 𝔸.h + (c : ℝ) • g) (nef : g ∈ A'.nef) {τ} (b : IsBased R A' τ) :
    ∃ ρ, Pulls (into R g y A A') ρ τ ∧ Rooted (s := (part R g y A).setting) (margin r) (width r) (fun X => h₀ X.obj) ρ := by
  have k := embeds (R := R) (y := y) A A' e nef
  obtain ⟨ρ, p⟩ := k.pull b.1
  refine ⟨ρ, p, p.rooted k b (isLength_h₀ _) (fun X => ?_) fun {σ σ' K} q c le => ?_⟩
  · exact congrArg ENNReal.toReal (Same.homologyLength_large_obj (𝔸' := 𝔸') X.obj.obj 0 0)
  · exact complete (𝔸 := 𝔸) (g := g) (y := y) (σ := σ) (τ := σ') A' c le q.mass (fun _ _ => q.below.1) fun _ _ => q.above.1

include A in
theorem agree [Transport.Same 𝔸 𝔸''] (A'' : Rich 𝔸'') {c d : ℚ} (e : 𝔸'.h = 𝔸.h + (c : ℝ) • g) (e' : 𝔸''.h = 𝔸.h + (d : ℝ) • g) (nef : g ∈ A'.nef) (nef' : g ∈ A''.nef)
    {σ τ} (b : IsBased R A' σ) (b' : IsBased R A'' τ) (m : inverts 𝔸 R g y X) (θ) :
    (σ.below θ ((switch 𝔸').obj X) ↔ τ.below θ ((switch 𝔸'').obj X)) ∧ (σ.above θ ((switch 𝔸').obj X) ↔ τ.above θ ((switch 𝔸'').obj X)) := by
  obtain ⟨ρ, p, u⟩ := exists_rooted y A A' e nef b
  obtain ⟨ρ', q, v⟩ := exists_rooted y A A'' e' nef' b'
  obtain rfl : ρ = ρ' := u.eq ((part R g y A).action (Hall.Angles.Ordinary.action A.divisible R) fun V _ => inverts_onMod V) (Part.hasKoszul _) (Part.isLength _ (isLength_h₀ _)) v
  exact ⟨(p.below (X := ⟨X, m⟩)).symm.trans q.below, (p.above (X := ⟨X, m⟩)).symm.trans q.above⟩

end FormsAsCovers.Summit.Far.Lift.Same
