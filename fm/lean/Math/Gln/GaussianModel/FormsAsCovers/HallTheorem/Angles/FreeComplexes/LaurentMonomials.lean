import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.LaurentMonomials

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes MvPolynomial
open RamanujanBound.Lines.Box (lin lin_monomial)

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] {ω : V → G}

abbrev Deg (ω : V → G) := weightedHomogeneousSubmodule ℤ ω

variable [GradedRing (Deg ω)] {C : Type*} [Category C] [Abelian C] [HasCoproducts.{0} C] {W Y : C}

def wt (ω : V → G) : (V → ℤ) →+ G := .mk' (fun d => ∑ s, d s • ω s) (by simp [add_smul, Finset.sum_add_distrib])

@[simps!] def expo : (V →₀ ℕ) →+ V → ℤ := .mk' (fun m s => m s) fun _ _ => rfl

theorem weight_exponent (m : V →₀ ℕ) : Finsupp.weight ω m = wt ω (expo m) := by simp [wt, Finsupp.weight_apply, Finsupp.sum_fintype]

structure Signs (ω : V → G) where
  (pos neg : Finset V)
  deg : G

namespace Signs
variable (U U' : Signs ω) {a b c : G} {d : V → ℤ}

def Mem (d : V → ℤ) : Prop := (∀ s ∈ U.pos, 0 ≤ d s) ∧ ∀ s ∈ U.neg, d s < 0

def Has (a : G) (d : V → ℤ) : Prop := U.Mem d ∧ wt ω d + U.deg = a

def part (W : C) (a : G) : C := ∐ fun _ : {d // U.Has a d} => W

open Classical in
def ι (W : C) (a : G) (d : V → ℤ) : W ⟶ U.part W a :=
  if h : U.Has a d then Sigma.ι (fun _ : {d // U.Has a d} => W) ⟨d, h⟩ else 0

def desc (a : G) (f : (V → ℤ) → (W ⟶ Y)) : U.part W a ⟶ Y := Sigma.desc fun d => f d.1

variable {U U'}

theorem ι_zero (h : ¬ U.Has a d) : U.ι W a d = 0 := dite_eq_right h

@[reassoc] theorem ι_desc (h : U.Has a d) (f : _ → (W ⟶ Y)) : U.ι W a d ≫ U.desc a f = f d :=
  (dite_eq_left h =≫ _).trans (Sigma.ι_comp_desc ..)

theorem hom_ext {f g : U.part W a ⟶ Y} (h : ∀ d, U.Has a d → U.ι W a d ≫ f = U.ι W a d ≫ g) : f = g :=
  Sigma.hom_ext _ _ fun d => (dite_eq_left d.2 =≫ f).symm.trans ((h d d.2).trans (dite_eq_left d.2 =≫ g))

theorem isZero_part (h : ∀ d, ¬ U.Has a d) : IsZero (U.part W a) := (IsZero.iff_id_eq_zero _).2 (hom_ext (by simp [h]))

variable (U) in
def act (W : C) (a b : G) : MvPolynomial V ℤ →+ (U.part W a ⟶ U.part W b) :=
  lin fun m => U.desc a fun d => U.ι W b (expo m + d)

@[reassoc] theorem ι_act (h : U.Has a d) (m k) : U.ι W a d ≫ U.act W a b (monomial m k) = k • U.ι W b (expo m + d) := by
  simp [act, ι_desc h]

theorem Has.add_iff (h : U.Has a d) (e) : U.Has b (e + d) ↔ U.Mem (e + d) ∧ wt ω e + a = b := by rw [Has, map_add, add_assoc, h.2]

variable (U) in
abbrev obj (W : C) : GrMod (Deg ω) C where
  obj := U.part W
  act := U.act W
  act_of_ne {g a b x} m n := by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp [p, q]
    | monomial m k e => exact hom_ext fun d h => by rw [ι_act h, ι_zero (by simp [h.add_iff, ← weight_exponent, e, n])]; simp
  act_one a := hom_ext fun d h => by simpa using ι_act (W := W) (b := a) h 0 1
  act_mul {g a b x} c y m e := by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp [mul_add, p, q]
    | monomial m k w =>
      induction y using MvPolynomial.induction_on' with
      | add _ _ p q => simp [add_mul, p, q]
      | monomial n l =>
        refine hom_ext fun d h => ?_
        rw [monomial_mul_monomial, ι_act h, ι_act_assoc h, map_add]
        by_cases p : U.Has b (expo m + d)
        · simp [ι_act p, add_assoc, smul_smul, mul_comm]
        · rw [ι_zero p, ι_zero fun q => p ((h.add_iff _).2 ⟨⟨fun s u => ?_, fun s u => ?_⟩, by rw [← weight_exponent, w, e]⟩)]
          · simp
          · have := h.1.1 s u; simp; omega
          · have := q.1.2 s u; simp at this ⊢; omega

variable (U) in
def map (f : W ⟶ Y) (a : G) : U.part W a ⟶ U.part Y a := U.desc a fun d => f ≫ U.ι Y a d

@[reassoc (attr := simp)] theorem ι_map (f : W ⟶ Y) : U.ι W a d ≫ U.map f a = f ≫ U.ι Y a d := by
  by_cases h : U.Has a d
  exacts [ι_desc h _, by simp [ι_zero h]]

abbrev homMk {M : GrMod (Deg ω) C} (f : ∀ a, U.part W a ⟶ M.obj a)
    (h : ∀ a b d m, U.Has a d → wt ω (expo m) + a = b → U.ι W b (expo m + d) ≫ f b = U.ι W a d ≫ f a ≫ M.act a b (monomial m 1)) : U.obj W ⟶ M :=
  ⟨f, (GrMod.homMk (E := U.obj W) f fun a b x m => by
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simp_all
    | monomial m k w =>
      refine hom_ext fun d p => ?_
      rw [ι_act_assoc p, Preadditive.zsmul_comp, h a b d m p (by simp [← weight_exponent, w]),
        show monomial m k = k • monomial m (1 : ℤ) by rw [smul_monomial, smul_eq_mul, mul_one], map_zsmul]
      simp).comm⟩

variable (U C) in
abbrev functor : C ⥤ GrMod (Deg ω) C where
  obj := U.obj
  map f := homMk (M := U.obj _) (U.map f) fun a b d m h _ => by simp [ι_act h]
  map_id _ := GrMod.hom_ext fun _ => hom_ext (by simp)
  map_comp _ _ := GrMod.hom_ext fun _ => hom_ext (by simp)

instance : (U.functor C).Additive := ⟨GrMod.hom_ext fun _ => hom_ext (by simp)⟩

abbrev compare (e : U.deg = U'.deg) (h : ∀ d m, U.Mem d → (U.Mem (expo m + d) ∧ U'.Mem (expo m + d) ↔ U'.Mem d ∧ U'.Mem (expo m + d))) :
    U.functor C ⟶ U'.functor C where
  app W := homMk (M := U'.obj W) (fun a => U.desc a (U'.ι W a)) fun a b d m p w => by
    have k := h d m p.1
    have u := p.add_iff (b := b) (expo m)
    have v : U'.Has a d ↔ U'.Mem d := and_iff_left (e ▸ p.2)
    rw [ι_desc_assoc p]
    by_cases x : U.Has b (expo m + d) <;> by_cases y : U'.Has a d
    · simp [ι_desc x, ι_act y]
    · simp [ι_desc x, ι_zero y, ι_zero (U := U') (a := b) (d := expo m + d) fun z => by have := z.1; tauto]
    · simp [ι_zero x, ι_act y, ι_zero (U := U') (a := b) (d := expo m + d) fun z => by have := z.1; tauto]
    · simp [ι_zero x, ι_zero y]
  naturality _ _ _ := GrMod.hom_ext fun _ => hom_ext fun d h => by simp [ι_desc h, ι_desc_assoc h]

variable (U C) in
abbrev split (s : V) : ShortComplex (C ⥤ GrMod (Deg ω) C) where
  f := compare (U := { U with pos := insert s U.pos }) (U' := U) rfl (by simp [Mem, -Prod.forall]; grind)
  g := compare (U := U) (U' := { U with neg := insert s U.neg }) rfl (by simp [Mem, -Prod.forall]; grind)
  zero := NatTrans.ext <| funext fun W => GrMod.hom_ext fun a => hom_ext fun d h => by
    dsimp
    rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), ι_zero (by grind [Has, Mem]), comp_zero]

theorem split_exact (U : Signs ω) (s : V) (W : C) : ((U.split C s).map ((evaluation _ _).obj W)).ShortExact :=
  (GrMod.shortExact_iff _).2 fun a => ShortComplex.Splitting.shortExact
    { r := U.desc a (ι _ W a)
      s := desc _ a (U.ι W a)
      f_r := hom_ext fun d h => by
        change _ ≫ desc _ a (U.ι W a) ≫ U.desc a _ = _ ≫ 𝟙 (part _ W a)
        rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), Category.comp_id]
      s_g := hom_ext fun d h => by
        change _ ≫ desc _ a (U.ι W a) ≫ U.desc a _ = _ ≫ 𝟙 (part _ W a)
        rw [ι_desc_assoc h, ι_desc (by grind [Has, Mem]), Category.comp_id]
      id := by
        change U.desc a (ι { U with pos := insert s U.pos } W a) ≫ desc _ a (U.ι W a) +
          U.desc a (ι { U with neg := insert s U.neg } W a) ≫ desc _ a (U.ι W a) = 𝟙 _
        refine hom_ext fun d h => ?_
        rw [Preadditive.comp_add, ι_desc_assoc h, ι_desc_assoc h, Category.comp_id]
        obtain l | l := le_or_gt 0 (d s)
        · rw [ι_desc (by grind [Has, Mem]), add_eq_left, ι_zero (by grind [Has, Mem]), zero_comp]
        · rw [add_comm, ι_desc (by grind [Has, Mem]), add_eq_left, ι_zero (by grind [Has, Mem]), zero_comp] }

theorem isIso_act {m : V →₀ ℕ} (h : ∀ s ∈ U.pos ∪ U.neg, m s = 0) (w : wt ω (expo m) + a = b) : IsIso (U.act W a b (monomial m 1)) := by
  have k (d) : U.Has b (expo m + d) ↔ U.Has a d := by
    simp +contextual [Has, Mem, -Prod.forall, h, ← w, add_assoc]
  refine ⟨U.desc b fun d => U.ι W a (d - expo m), hom_ext fun d p => ?_, hom_ext fun d p => ?_⟩
  · simp [ι_act_assoc p, ι_desc ((k d).2 p)]
  · simp [ι_desc_assoc p, ι_act ((k (d - expo m)).1 (by simpa))]

abbrev poly (ω : V → G) (a : G) : Signs ω := ⟨.univ, ∅, a⟩

theorem has_poly : (poly ω a).Has b d ↔ ∃ m, expo m = d ∧ wt ω (expo m) + a = b := by
  refine ⟨fun h => ?_, by rintro ⟨m, rfl, h⟩; exact ⟨by simp [Mem], h⟩⟩
  have : expo (Finsupp.equivFunOnFinite.symm fun s => (d s).toNat) = d := funext fun s => by simpa using h.1.1 s
  exact ⟨_, this, this.symm ▸ h.2⟩

def value (M : GrMod (Deg ω) C) (a b : G) : (poly ω a).part (M.obj a) b ⟶ M.obj b :=
  desc _ b fun d => M.act a b (monomial (Finsupp.equivFunOnFinite.symm fun s => (d s).toNat) 1)

@[reassoc] theorem ι_value (M : GrMod (Deg ω) C) {m} (h : wt ω (expo m) + a = b) : ι _ _ b (expo m) ≫ value M a b = M.act a b (monomial m 1) := by
  simp [value, ι_desc (has_poly.2 ⟨m, rfl, h⟩)]

variable (C) in
abbrev counit (a : G) : GrMod.eval (Deg ω) C a ⋙ (poly ω a).functor C ⟶ 𝟭 _ where
  app M := homMk (M := M) (value M a) fun b c d m h w => by
    obtain ⟨n, rfl, e⟩ := has_poly.1 h
    rw [← map_add, ι_value M (by simp only [map_add, add_assoc, e, w]), ι_value_assoc M e,
      ← M.act_mul _ _ (isWeightedHomogeneous_monomial _ n 1 (weight_exponent n)) e, monomial_mul_monomial, mul_one]
  naturality M N f := GrMod.hom_ext fun b => hom_ext fun d h => by
    obtain ⟨n, rfl, e⟩ := has_poly.1 h
    simp [ι_value _ e, ι_value_assoc _ e, f.comm]

variable (C) in
abbrev unit (a : G) : 𝟭 C ⟶ (poly ω a).functor C ⋙ GrMod.eval (Deg ω) C a where
  app W := (poly ω a).ι W a 0

@[reassoc (attr := simp)] theorem unit_counit (M : GrMod (Deg ω) C) : ι _ _ a 0 ≫ value M a a = 𝟙 _ := by
  simpa [M.act_one] using ι_value M (m := 0) (a := a) (b := a) (by simp)

end FormsAsCovers.Hall.Angles.Free.Signs
