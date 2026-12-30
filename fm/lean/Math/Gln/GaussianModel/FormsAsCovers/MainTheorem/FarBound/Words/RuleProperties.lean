import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SingleLiftBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RelatedWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.LimitModels.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Lift.Worlds

open CategoryTheory Limits RamanujanBound FormsAsCovers.Language GenericFibreTheory.Rational Hall GaussianFoundations GaussianFoundations.Laurent Grand.Variety
open Words (System Case Slot)
open scoped NNReal

attribute [local instance] Abelian.hasFiniteBiproducts

section

variable {G B S K Λ : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r]
  {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} [Fintype K] {𝓐 : Set (FreeRing (Sym A))} (P P' : K → Part A) (w : K → Λ → ℤ) {V V' : FormsAsCovers.Bound.Flat.Values} {F : K → 𝔸.Mod V.R}
  {Z : Words.Ops (Sym A) V} {Z' : Words.Ops (Sym A) V'} {η : ℝ} {C : ℝ≥0}

theorem ruleOf_bounded (l : Fintype.card K * huge r ≤ C) : (ruleOf P w).Bounded C :=
  ⟨(ruleOf_C P w).trans_le l, fun _ _ z => len_eq_zero P w (LinearMap.ext (z _))⟩

theorem ruleOf_of_linked (p : 0 < η) (link : ∀ k, (P k).Linked η η 𝓐 (P' k) Z.spaces Z'.spaces) : letI C := 10 * (Fintype.card K * huge r) * (Fintype.card K * huge r + 3)
    (ruleOf P w).PreserveApproximateGraphs (ruleOf P' w) 𝓐 C (C * η) ((ruleOf P w).len Z) ((ruleOf P' w).len Z') Z.type Z'.type := fun _ _ m T L X Y Γ γ s v v' pos a b x y sub tie => by
  have z := (FormsAsCovers.Bound.Flat.Mod.dim_nonneg ..).trans tie.ker.1
  have l : γ ≤ γ + s * η := le_add_of_nonneg_right (by positivity)
  rw [Words.Rule.type_single] at x y
  rw [mul_left_comm s, ← mul_add]
  exact tied P P' w link v v' (by positivity) pos pos (by linarith) (by linarith) (a.weaken l) (b.weaken l) (by linarith) (by linarith) sub (tie.mono le_rfl l)

end

variable {K Φ Arr B J I E G ι : Type} [Fintype ι]

def joined (y : ι → FreeRing G) : System G := ⟨y, (Empty.elim ·)⟩

theorem type_joined {V} (X : Words.Ops G V) (y : Bool → FreeRing G) : X.type (joined y) = X.space.dim ((X.act (y true)).range ⊔ (X.act (y false)).range) :=
  congrArg X.space.dim <| Submodule.ext fun _ => Words.Ops.mem_solved.trans <| .trans
    ⟨fun ⟨v, _, e⟩ => ⟨_, ⟨v true, rfl⟩, _, ⟨v false, rfl⟩, (Fintype.sum_bool fun i => X.act (y i) (v i)).symm.trans e⟩,
      fun ⟨_, ⟨a, p⟩, _, ⟨b, q⟩, e⟩ => ⟨(cond · a b), nofun, (Fintype.sum_bool _).trans (by simpa [joined, p, q])⟩⟩ Submodule.mem_sup.symm

theorem eval_of {C : Type*} [Category C] [Abelian C] {X : C} (ω : G → (X ⟶ X)) (g) : Hall.act (poly ω) (.of g) = ω g := FreeRing.lift_of (R := End X) ω g

theorem eval_mul {C : Type*} [Category C] [Abelian C] {X : C} (ω : G → (X ⟶ X)) (x y) : Hall.act (poly ω) (x * y) = Hall.act (poly ω) y ≫ Hall.act (poly ω) x := (poly ω).map_mul x y

theorem map_act {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (H : C ⥤ D) [H.Additive] {X : C} (ω : G → (X ⟶ X)) (y) :
    H.map (Hall.act (poly ω) y) = Hall.act (poly (H.map <| ω ·)) y := by
  induction y using FreeRing.induction_on with
  | neg_one => simp
  | of => rw [eval_of, eval_of]
  | add _ _ a b => simp only [map_add, H.map_add, a, b]
  | mul _ _ a b => simp only [eval_mul, H.map_comp, a, b]

theorem lifted_joined {D : Type*} [Category D] [Abelian D] [Linear ℚ D] {c : D → ℝ} (h : IsSylvester c) {X : D} (ω : G → (X ⟶ X)) (y : ι → FreeRing G) :
    lifted c ω (joined y) = c X - c (cokernel (biproduct.desc fun i => act (poly ω) (y i))) := by
  obtain ⟨_, H, l⟩ := h.exists_lift
  have := l.1
  have := kernel.ι_of_zero (biproduct.hom_ext (mat (poly (H.map <| ω ·)) (.of (joined y).b)) 0 nofun)
  rw [← typeOf_lifts l, ← l.rank, ← biproduct.mapBiproduct_hom_desc, rank_epi_comp]
  refine (rank_epi_comp ..).trans (congrArg (rank <| biproduct.desc ·) (funext fun i => (map_act H ω (y i)).symm))

variable [OpField K] [OpField Φ] [Consts K Φ] {Q : Set Site} {C : ℝ≥0} {f : ι → Family Arr C} {w : ι → B → ℤ} (X : Case K Φ Arr B J I E Q) {part : Fin 3 → Option B} {o : I}

def onPencil (g : J ⊕ I ⊕ E) : (X.single.comap .inl).spaces ⟶ (X.single.comap .inl).spaces := hom _ _ (X.single.op (.inr (Case.onPart 0 g)))

variable (w part) in
def weight (k : ι) (p : Fin 3) : ℤ := (part p).elim 0 (w k)

variable {X} (eq : X.R = rule f w) (one : X.F.letter (.inl o) = 1) (bits : ∀ k p, weight w part k p = 0 ∨ weight w part k p = 1)

include eq in
theorem type_onPart (p) : ((X.lift part).comap (Case.onPart p)).type =
    ∑ k, lifted ((f k).limit.c X.P.V) fun g : J ⊕ I ⊕ E => (Sum.elim (1 : J → ℤ) (fun _ => weight w part k p) g) • onPencil X g := by
  have (R : Words.Rule Arr B) (e : R = rule f w) {Y : Unit → Words.Ops Arr X.P.V} {s : Words.Stage _ _ Y} (h : R.IsLift s) : (rule f w).IsLift s := e ▸ h
  refine (this _ eq (X.R.nonempty _).choose_spec () _ _).trans (Finset.sum_congr rfl fun k _ => congrArg _ (funext ?_))
  rintro (j | i)
  · exact congrArg (· • _) (map_one (FreeRing.lift (w k)))
  · exact congrArg (· • onPencil X (.inr i)) (show FreeRing.lift (w k) ((part p).elim 0 .of) = (part p).elim 0 (w k) by cases part p <;> simp)

include one in
theorem onPencil_one : onPencil X (.inr (.inl o)) = 𝟙 _ :=
  (congrArg _ (show X.single.op (.inr (.inr (0, .inl o))) = 1 by simp [one])).trans ((hom_eq .one).trans (Ops.hom_ext (by dsimp only; unfold spaceMap; exact CategoryTheory.Functor.map_id _ _)))

include eq one bits

theorem rank_idem (p) : letI e : FreeRing (Slot J I E) := .of (.inr (p, .inl o)); (X.lift part).type (.image (e * e - e)) = 0 := by
  let e : FreeRing (J ⊕ I ⊕ E) := .of (.inr (.inl o))
  refine .trans (b := ((X.lift part).comap (Case.onPart p)).type (.image (e * e - e))) (by simp only [Words.Ops.type_image, e, map_sub, map_mul, Words.Ops.act_of]; rfl) ?_
  rw [type_onPart eq, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨_, H, l⟩ := ((f k).limit.2 X.P.V).exists_lift
  have := l.1
  rw [← typeOf_lifts l, typeOf_image]
  simp only [e, map_sub, eval_mul, eval_of, Sum.elim_inr, onPencil_one one]
  obtain z | z := bits k p <;> simp [z]

set_option maxHeartbeats 600000 in
theorem excess_eq (y : Bool → FreeRing (J ⊕ I ⊕ E)) (p) : X.excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)) p = ∑ k, weight w part k p *
    ((f k).limit.c X.P.V (cokernel (act (poly (onPencil X)) (y false))) - (f k).limit.c X.P.V (cokernel (biproduct.desc fun i => act (poly (onPencil X)) (y i)))) := by
  let Y := (X.lift part).comap (Case.onPart p)
  let e : FreeRing (J ⊕ I ⊕ E) := .of (.inr (.inl o))
  refine .trans (b := Y.type (joined (cond · (y true * e) (y false))) - Y.type (.image (y false))) ?_ ?_
  · rw [type_joined, Y.type_image, Bool.cond_false, Bool.cond_true, ← Words.real_eq_dim, map_mul, Module.End.mul_eq_comp, LinearMap.range_comp, QuaternionForms.Gauge.real, QuaternionForms.Gauge.map_left,
      ← Submodule.map_top (Y.act (y false))]
    exact (Words.real_eq_dim ..).symm
  rw [type_onPart eq, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := (f k).limit.2 X.P.V
  obtain ⟨_, H, l⟩ := h.exists_lift
  have := l.1
  rw [lifted_joined h, ← typeOf_lifts l, typeOf_image, ← map_act, l.rank, sub_sub_sub_cancel_left]
  obtain z | z := bits k p <;> rw [z]
  · rw [Int.cast_zero, zero_mul, sub_eq_zero]
    refine h.congr ⟨cokernel.desc _ (cokernel.π _) ?_, cokernel.desc _ (cokernel.π _) ?_, 
      coequalizer.hom_ext (by rw [cokernel.π_desc_assoc, cokernel.π_desc, Category.comp_id]), coequalizer.hom_ext (by rw [cokernel.π_desc_assoc, cokernel.π_desc, Category.comp_id])⟩
    · exact (biproduct.ι_desc_assoc (f := fun _ : Bool => _) (fun i => act (poly _) (cond i (y true * e) (y false))) false _).symm.trans (by rw [cokernel.condition, comp_zero])
    · refine biproduct.hom_ext' _ _ fun i => ?_
      cases i
      exacts [by simp, by simp only [biproduct.ι_desc_assoc, Bool.cond_true, e, eval_mul, eval_of, Sum.elim_inr, zero_smul, zero_comp, comp_zero]]
  · rw [Int.cast_one, one_mul]
    generalize same : (fun g : J ⊕ I ⊕ E => (Sum.elim (1 : J → ℤ) (fun _ => (1 : ℤ)) g) • onPencil X g) = ω
    obtain rfl : ω = onPencil X := same ▸ funext (by rintro (_ | _) <;> exact one_zsmul _)
    refine congrArg (fun g : Bool → _ => _ - (f k).limit.c X.P.V (cokernel (biproduct.desc g))) (funext fun i => ?_)
    cases i
    exacts [rfl, by simp only [Bool.cond_true, e, eval_mul, eval_of, onPencil_one one, Category.id_comp]]

end FormsAsCovers.Summit.Far.Lift.Worlds
