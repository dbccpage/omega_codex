import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.PointsWithModels
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.PointsWithModels
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
def castInfiniteLevelPoint₂ {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {s s' : 𝓞 k →+* Ω} (h : s = s')
    (p : InfiniteLevelPoint₂ D s) : InfiniteLevelPoint₂ D s' := ⟨p.toPObj, p.pos, h ▸ p.kott, p.μ⟩
variable {c : UnitaryAlgebraSetting} {w : Pl c.k} (l : Loc c.D w) (v : UnitarySimilitudeShimura.Over c.k w)
structure Cx where
  𝒪 : ValuationSubring Qb
  e : UnitarySimilitudeShimura.ClosureValuationRing v.P ≃+* 𝒪
  val : ∀ x, ((e x : 𝒪) : Qb) = UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P x
  ov : l.LiesOverPlace₃ ((e.toRingHom.comp v.toO).comp (sW w))
  loc : IsLocalHom (e.toRingHom.comp v.toO)
  inj : Function.Injective (e.toRingHom.comp v.toO)
  eq : 𝒪.subtype.comp ((e.toRingHom.comp v.toO).comp (sW w)) = sQ c.k
variable {l v} (X : Cx l v) {i : Lev c.D} (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f)
include hi S hp in
theorem nonempty_of_existsLocalSetting (h : ExistsLocalSetting) (v : UnitarySimilitudeShimura.Over c.k w) : Nonempty (Cx l v) := by
  obtain ⟨𝒪, e, h1, h2, h3, h4, -, -, h5⟩ := h c.k c.D w l i S v hi hp
  exact ⟨𝒪, e, h1, h2, h3, h4, h5⟩
theorem isAlgebraic_algebraicClosure_rat (x : Qb) : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
namespace Cx
abbrev r : UnitarySimilitudeShimura.LocalizedIntegers w →+* X.𝒪 := X.e.toRingHom.comp v.toO
abbrev ctx : Ctx where
  k := c.k
  D := c.D
  w := w
  l := l
  Ω := Qb
  alg := isAlgebraic_algebraicClosure_rat
  𝒪 := X.𝒪
  s := X.r.comp (sW w)
  ov := X.ov
  t := i.t
  ht := hi.2.1
abbrev primeProjectiveModelSetting : ProjectiveModelSetting (X.ctx hi) where
  i := i
  ht := rfl
  good := hi
  R := UnitarySimilitudeShimura.LocalizedIntegers w
  dvr := localRing_dvr w
  s₀ := sW w
  r := X.r
  loc := X.loc
  inj := X.inj
  inj₀ := toLocalRing_injective w
  alg := fun x => ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (isAlgebraic_algebraicClosure_rat x)).extendScalars (RingHom.injective_int _)
  hs := rfl
  res := localRing_res w
  S := S
  proper := hp
theorem r_toQ : X.𝒪.subtype.comp X.r = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  exact X.eq.trans (congrArg (algebraMap c.k Qb).comp (toK_comp_eq_algebraMap w)).symm
def ρ : ResidueField X.𝒪 ≃+* UnitarySimilitudeShimura.primeResidueField v.P := ResidueField.mapEquiv X.e.symm
theorem ρ_res : X.ρ.toRingHom.comp (residue _) = (residue _).comp X.e.symm.toRingHom := rfl
theorem er : X.e.symm.toRingHom.comp X.r = v.toO := by ext1 x; simp
theorem ρ_r : X.ρ.toRingHom.comp ((residue _).comp X.r) = v.toRes := by
  rw [← RingHom.comp_assoc, ρ_res, RingHom.comp_assoc, er]; rfl
theorem ρ1 : spm X.ρ.symm.toRingHom ≫ spm X.ρ.toRingHom = 𝟙 _ := by
  rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext1; simp
theorem ρ2 : spm X.ρ.toRingHom ≫ spm X.ρ.symm.toRingHom = 𝟙 _ := by
  rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext1; simp
theorem toQ_e : (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P).comp X.e.symm.toRingHom = X.𝒪.subtype := by
  ext1 x; rw [RingHom.comp_apply, ← X.val]; simp

theorem exists_integralPointModel {c : Ctx} (h : ProjectiveModelSetting c) (H : Hy) (p : c.P) : ∃ B, Nonempty (c.M B p) := by
  obtain ⟨B, y, -, o⟩ := (H.rc c h).2.2.1 p
  exact ⟨B, ((H.rc c h).2.2.2.1 B p y o).1⟩
variable {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) (H : Hy)
  (hN : ∀ a : c.D.G, (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) → l.InP a → (∀ y, l.Et y → a • y - y ∈ c.D.Λ) →
      (∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) → l.InMirabolicUnitSubgroup a)
abbrev sec (L : ShimuraTowerIdentification₂ c T) (x : T.Pt) : InfiniteLevelPoint₂ c.D (sQ c.k) := Function.surjInv L.surj x
theorem cls_sec (x : T.Pt) : L.cls (sec L x) = x := Function.surjInv_eq _ _
def fam : Fam (X.primeProjectiveModelSetting hi S hp) where
  X := T.Pt
  act x δ := T.act x (c.b.eG δ)
  act_one x := by rw [map_one, T.act_one]
  act_mul x a b := by rw [map_mul, T.act_mul]
  P x := castInfiniteLevelPoint₂ X.eq.symm (sec L x)
  B x := (exists_integralPointModel (X.primeProjectiveModelSetting hi S hp) H _).choose
  M x := (exists_integralPointModel (X.primeProjectiveModelSetting hi S hp) H _).choose_spec.some
  z x := ((H.rc _ (X.primeProjectiveModelSetting hi S hp)).1 _).exists.choose
  hz x := ((H.rc _ (X.primeProjectiveModelSetting hi S hp)).1 _).exists.choose_spec
  rel x x' δ := by
    have := L.rel (sec L x) (sec L x') δ
    rw [cls_sec, cls_sec] at this
    exact this
  surj p := ⟨L.cls (castInfiniteLevelPoint₂ X.eq p), (L.rel _ (castInfiniteLevelPoint₂ X.eq p) 1).1 (by rw [cls_sec, map_one, T.act_one])⟩
  hN := hN

theorem z_over (x : T.Pt) : (spm X.ρ.toRingHom ≫ (fam X hi S hp L H hN).z x) ≫ S.f = spm v.toRes := by
  obtain ⟨u, y, -, h1, -, h3⟩ := (fam X hi S hp L H hN).hz x
  have h1' : y ≫ S.f = spm X.r := h1
  rw [← h3, Category.assoc, Category.assoc, h1', ← X.ρ_r, ← specMap_comp₂₈, ← specMap_comp₂₈]
def red (x : T.Pt) : UnitarySimilitudeShimura.Pts S.f v.toRes := ⟨_, z_over X hi S hp L H hN x⟩
theorem red_iff (x x' : T.Pt) : red X hi S hp L H hN x = red X hi S hp L H hN x' ↔ (fam X hi S hp L H hN).z x = (fam X hi S hp L H hN).z x' := by
  refine ⟨fun e => ?_, fun e => Subtype.ext (congrArg (spm X.ρ.toRingHom ≫ ·) e)⟩
  have := congrArg (fun z => spm X.ρ.symm.toRingHom ≫ z.1) e
  simp only [red] at this
  rwa [← Category.assoc, ← Category.assoc, ρ1, Category.id_comp, Category.id_comp] at this
theorem red_surj : Function.Surjective (red X hi S hp L H hN) := fun z => by
  obtain ⟨x, hx⟩ := (fam X hi S hp L H hN).z_surj H (spm X.ρ.symm.toRingHom ≫ z.1) (by
    show _ ≫ S.f = spm ((residue _).comp X.r)
    rw [Category.assoc, z.2, ← X.ρ_r]
    refine (congrArg (_ ≫ ·) (specMap_comp₂₈ ((residue _).comp X.r) X.ρ.toRingHom)).trans ?_
    show spm _ ≫ spm _ ≫ spm _ = _
    rw [← Category.assoc, ρ1, Category.id_comp])
  exact ⟨x, Subtype.ext (by
    show spm X.ρ.toRingHom ≫ _ = _
    rw [hx, ← Category.assoc, ρ2, Category.id_comp])⟩
theorem red_spec (j : T.S (c.b.K i) ⟶ S.X)
    (hj : ∀ p u, IsImageAtLevel₂ i p u → (T.pt (c.b.K i) (L.cls p)).1 ≫ j ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) (p : T.Pt)
    (x : UnitarySimilitudeShimura.Pts S.f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hx : x.1 = (T.pt _ p).1 ≫ j) : v.Red x (red X hi S hp L H hN p) := by
  obtain ⟨u, y, h0, h1, h2, h3⟩ := (fam X hi S hp L H hN).hz p
  have h1' : y ≫ S.f = spm X.r := h1
  have h2' : spm X.𝒪.subtype ≫ y ≫ S.c = S.pt (X.𝒪.subtype.comp X.r) u := h2
  have h4 := hj (sec L p) u h0
  haveI := S.cl
  refine ⟨⟨spm X.e.symm.toRingHom ≫ y, by rw [Category.assoc, h1', ← specMap_comp₂₈, er]⟩, ?_, ?_⟩
  · show spm _ ≫ spm _ ≫ y = _
    rw [← Category.assoc, ← specMap_comp₂₈, toQ_e, hx, ← cancel_mono S.c, Category.assoc, h2', r_toQ, ← h4, cls_sec,
      Category.assoc]
  · show spm _ ≫ spm _ ≫ y = spm X.ρ.toRingHom ≫ _
    rw [← h3, ← Category.assoc, ← Category.assoc, ← specMap_comp₂₈, ← specMap_comp₂₈, ρ_res]
theorem red_frob {x δ} {a : ℕ} (hδ : l.FrT δ a)
    (hW : ∀ y, IntV y → ∃ y', IntV y' ∧ l.cw δ *ᵥ y - y' ∈ (fam X hi S hp L H hN).W x) :
    v.Fr a (red X hi S hp L H hN x) (red X hi S hp L H hN (T.act x (c.b.eG δ))) := by
  obtain ⟨σ, h1, h2⟩ := (fam X hi S hp L H hN).frob H (x := x) (δ := δ) hδ hW
  refine ⟨X.ρ.toRingHom.comp (σ.comp X.ρ.symm.toRingHom), fun y => ?_, ?_⟩
  · show X.ρ (σ (X.ρ.symm y)) = _
    rw [h1, map_pow, RingEquiv.apply_symm_apply]; rfl
  · show spm X.ρ.toRingHom ≫ (fam X hi S hp L H hN).z ((fam X hi S hp L H hN).act x δ) = spm _ ≫ spm X.ρ.toRingHom ≫ _
    rw [h2, specMap_comp₂₈, specMap_comp₂₈, Category.assoc, Category.assoc, ← Category.assoc (spm X.ρ.symm.toRingHom), ρ1,
      Category.id_comp]

theorem val_iff (lam μ : Qb) (m : ℕ) (hm : 0 < m) (e : μ * lam = m) (t : Kw w) :
    (∀ a b : 𝓞 c.k, b ≠ 0 → Valued.v (integersToCompletion w a) = Valued.v (integersToCompletion w b * t) →
      X.𝒪.valuation (μ * (X.r.comp (sW w)) a) = X.𝒪.valuation (m * (X.r.comp (sW w)) b)) ↔
    ∀ a : c.k, Valued.v (algebraMap c.k (Ew c.k w) a) = Valued.v t →
      ∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u := by
  have hs : ∀ a : 𝓞 c.k, (((X.r.comp (sW w)) a : X.𝒪) : Qb) = ((a : c.k) : Qb) := fun a => RingHom.congr_fun X.eq a
  have hμ : X.𝒪.valuation μ ≠ 0 := by
    rw [Valuation.ne_zero_iff]; rintro rfl
    rw [zero_mul] at e; exact hm.ne' (by exact_mod_cast e.symm)
  have k1 : ∀ a : Qb, (∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u) ↔ X.𝒪.valuation lam = X.𝒪.valuation a :=
    fun a => by
      rw [ValuationSubring.valuation_eq_iff]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨Units.map X.e.toRingHom.toMonoidHom u, by rw [hu, mul_comm, ← X.val]; rfl⟩
      · rintro ⟨u, hu⟩
        exact ⟨Units.map X.e.symm.toRingHom.toMonoidHom u, by rw [← hu, mul_comm, ← X.val]; simp⟩
  have k2 : ∀ a b : 𝓞 c.k, b ≠ 0 → (Valued.v (integersToCompletion w a) = Valued.v (integersToCompletion w b * t) ↔
      Valued.v (algebraMap c.k (Ew c.k w) ((a : c.k) / b)) = Valued.v t) := fun a b hb => by
    have : Valued.v (integersToCompletion w b) ≠ 0 := by
      rw [Valuation.ne_zero_iff, integersToCompletion, RingHom.comp_apply, map_ne_zero]
      exact fun h => hb (RingOfIntegers.coe_injective (by simpa using h))
    rw [map_div₀, map_div₀, map_mul, mul_comm]
    exact (div_eq_iff this).symm
  have k3 : ∀ a b : 𝓞 c.k, b ≠ 0 →
      (X.𝒪.valuation (μ * (X.r.comp (sW w)) a) = X.𝒪.valuation (m * (X.r.comp (sW w)) b) ↔
        X.𝒪.valuation lam = X.𝒪.valuation (((a : c.k) / b : c.k) : Qb)) := fun a b hb => by
    have : X.𝒪.valuation ((b : c.k) : Qb) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h => hb (RingOfIntegers.coe_injective (by simpa using h))
    rw [hs, hs, ← e, mul_assoc, map_mul, map_mul _ μ, mul_right_inj' hμ, map_mul, IntermediateField.coe_div,
      map_div₀, eq_div_iff this, eq_comm]
  constructor
  · intro h a ha
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 c.k) a
    have hy' := nonZeroDivisors.ne_zero hy
    exact (k1 _).2 ((k3 x y hy').1 (h x y hy' ((k2 x y hy').2 ha)))
  · intro h a b hb ha
    exact (k3 a b hb).2 ((k1 _).1 (h _ ((k2 a b hb).1 ha)))

theorem lie (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus) (ui : UnIff) (x : T.Pt) (τ : UnitarySimilitudeShimura.Tri c.C c.I) (γ) (lam : Qb)
    (δ : c.D.G) (hu : T.Un x τ) (hh : τ.Hom τ γ (c.I.φ lam) (c.b.eG δ).1) (hδ : l.Slope δ) :
    (fam X hi S hp L H hN).Std x ↔ ∀ a : c.k, Valued.v (algebraMap c.k (Ew c.k w) a) = Valued.v (l.cw δ 0 0) →
      ∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u := by
  have r : Rel δ ((fam X hi S hp L H hN).P x) ((fam X hi S hp L H hN).P x) := ((fam X hi S hp L H hN).rel _ _ _).1 ((T.un_iff x τ x τ _ hu hu).2 ⟨γ, _, hh⟩)
  obtain ⟨p', b, u⟩ := (L.un (sec L x) τ).1 (by rwa [cls_sec])
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have t := tp _ c.D Qb ℂ (X.𝒪.subtype.comp (X.r.comp (sW w))) (sC c.k c.I.φ) c.I.φ (by rw [X.eq])
    (ReductionValuativeLifting.isUnit_subtype_comp_discriminant (c := X.ctx hi))
  have b' : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ ((fam X hi S hp L H hN).P x) p' := b
  have r' := (t.2.1 _ _ _ _ δ b' b').1 r
  obtain ⟨φ, o, -, f, -⟩ := (H.rd.rc _ c.D Qb _).2.2.2.2.1 δ _ _ m r hm hΛ
  obtain ⟨φ', o', -, f', -⟩ := (H.rd.rc _ c.D ℂ _).2.2.2.2.1 δ _ _ m r' hm hΛ
  have i1 : Function.Injective (sQ c.k) := (algebraMap c.k Qb).injective.comp RingOfIntegers.coe_injective
  obtain ⟨μ, hμ⟩ := ls _ c.D w l Qb _ _ φ (by rw [show X.𝒪.subtype.comp (X.ctx hi).s = _ from X.eq]; exact i1) o
  obtain ⟨μ', hμ'⟩ := ls _ c.D w l ℂ _ _ φ' (c.I.φ.injective.comp i1) o'
  have e1 := t.2.2.2.2 _ _ δ m φ φ' μ μ' b' f f' hμ hμ'
  have e2 := (ui c).2.2.2 p' τ γ _ δ m φ' μ' u hh f' hμ'
  have e3 : μ * lam = m := c.I.φ.injective (by rw [map_mul, ← e1, e2, map_natCast])
  rw [← val_iff X lam μ m hm e3]
  exact lm (X.ctx hi) _ _ ((fam X hi S hp L H hN).M x) δ m φ μ hm o f hμ hδ
end Cx
end UnitaryShimuraModels.PointsWithModels
end
end
section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace UnitaryShimuraModels.PointsWithModels
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
variable {c : UnitaryAlgebraSetting} {w : Pl c.k} {l : Loc c.D w} {i : Lev c.D} (hi : l.Good i) (S : Sh i (sW w))
  {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T)
include hi in
theorem proj (sp : ShProj) (far : UnitarySimilitudeShimura.Far c.S w) : IsProj S.f := by
  obtain ⟨s, hs, h⟩ := far
  obtain ⟨dv, hd⟩ := c.div s hs
  haveI := localRing_dvr w
  haveI := charZero_ow w
  haveI := auxiliary_finiteness w
  refine sp _ c.D dv i _ _ S (toLocalRing_injective w) (ok_of_good₂ w l hi) ?_
  simpa using localRing_unit w fun hw => h dv.l dv.prime hw hd
include hi in
theorem gen_ex (sh : ShEx) : ∃ (S' : Sh i ((UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w))) (j : S'.X ⟶ S.X),
    IsPullback j S'.f S.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧ ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A)
      (x : Sp A ⟶ S'.X), x ≫ S'.c = S'.pt s u → x ≫ j ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u := by
  letI := localRingAlgebra₂ w
  haveI := localRing_frac w
  haveI := localRing_dvr w
  obtain ⟨S', jM, j, h1, h2, h3⟩ := ((sh _ c.D i _ _ (toLocalRing_injective w) (ok_of_good₂ w l hi)).2 S).1 c.k (nonZeroDivisors _)
  exact ⟨S', j, h1, fun A _ s u x hx => by rw [h2, ← Category.assoc, hx]; exact h3 A s u⟩
theorem pure (gp : GenPure) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) (S' : Sh i s₀) :
    ∀ Z ∈ irreducibleComponents S'.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  subst hs; exact gp c i S'
theorem sh_k (sh : ShEx) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) (j : Lev c.D) : Nonempty (Sh j s₀) := by
  subst hs
  have h1 := j.hn
  have h2 := j.ht
  refine (sh _ c.D j _ _ RingOfIntegers.coe_injective ⟨?_, ?_, ?_⟩).1
  · exact (Nat.cast_ne_zero.2 (by omega)).isUnit
  · exact (Nat.cast_ne_zero.2 (by omega)).isUnit
  · exact ((map_ne_zero_iff _ RingOfIntegers.coe_injective).2 (dis_ne_zero c.D)).isUnit

include hi in
theorem corr {v : UnitarySimilitudeShimura.Over c.k w} (X : Cx l v) (hp : IsProper S.f) (hsm : Smooth S.f) (sh : ShEx) (gf : GenFib)
    (hm : HeckeMap) (gl : Glue) (en : Entry) (ce : HeckeCorrespondenceExists₂) (S' : Sh i ((UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w))) (j : S'.X ⟶ S.X)
    (pb : IsPullback j S'.f S.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)))
    (hj : ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A)
      (x : Sp A ⟶ S'.X), x ≫ S'.c = S'.pt s u → x ≫ j ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u)
    {ε} (hε : IsTowerModelIso L S' ε) (g K' h₁ h₂ h₃ h₄) : ∃ (C : UnitarySimilitudeShimura.IntegralCorrespondence S.f) (j' : T.S K' ⟶ C.C),
    IsPullback j' (T.f K') C.g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧ j' ≫ C.c₂ = T.t 1 K' _ h₁ h₂ h₃ ≫ ε.hom ≫ j ∧
      j' ≫ C.c₁ = T.t g K' _ h₁ h₂ h₄ ≫ ε.hom ≫ j := by
  obtain ⟨n, h, η, e0, e1⟩ := conj_iso L h₁
  obtain ⟨Sn⟩ := sh_k sh (toK_comp_eq_algebraMap w) n
  obtain ⟨εn, hn⟩ := iso_ex L (toK_comp_eq_algebraMap w) Sn
  obtain ⟨k1, f1⟩ := e1 g _ h₂ h₄
  obtain ⟨k2, f2⟩ := e1 1 _ h₂ h₃
  obtain ⟨a₁, p1, -, -, q1⟩ := exists_heckeMap_eq_transition₂ L gf hm gl en (toK_comp_eq_algebraMap w) Sn S' hn hε _ (smK L n) h₂ k1
  obtain ⟨a₂, p2, fi, et, q2⟩ := exists_heckeMap_eq_transition₂ L gf hm gl en (toK_comp_eq_algebraMap w) Sn S' hn hε _ (smK L n) h₂ k2
  letI := localRingAlgebra₂ w
  haveI := localRing_frac w
  obtain ⟨C, g', c₁, c₂, j', r1, r2, r3, -, r5, r6, r7⟩ :=
    ce (X.ctx hi) (X.primeProjectiveModelSetting hi S hp) c.k n Sn S' j _ _ a₁ a₂ pb hj p1 p2 fi et hsm
  refine ⟨⟨C, g', c₁, c₂, r1, r2, r3, fe_bcMap_of_finite_etale r2 pb r5 p2.1 r6 fi et⟩, (η ≪≫ εn).hom ≫ j', ?_, ?_, ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := (η ≪≫ εn).hom) (snd := T.f K') (f := Sn.f) (g := 𝟙 _)
      ⟨by rw [Iso.trans_hom, Category.assoc, hn.1, e0, Category.comp_id]⟩).paste_horiz r5
    rwa [Category.id_comp] at this
  · show ((η.hom ≫ εn.hom) ≫ j') ≫ c₂ = _
    rw [Category.assoc, r6, Category.assoc, ← Category.assoc εn.hom, q2, ← f2]; simp
  · show ((η.hom ≫ εn.hom) ≫ j') ≫ c₁ = _
    rw [Category.assoc, r7, Category.assoc, ← Category.assoc εn.hom, q1, ← f1]; simp
end UnitaryShimuraModels.PointsWithModels

namespace UnitaryShimuraModels
open AbS CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup PointsWithModels
set_option maxHeartbeats 1000000 in
theorem ModelEx_of (H : PointsWithModels.Hy) (cx : ExistsLocalSetting) (sp : ShProj) (ss : ShSmooth) (gp : GenPure) (gf : GenFib)
    (hm : HeckeMap) (gl : Glue) (bd : PELDatumDictionary) (ce : HeckeCorrespondenceExists₂) (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus)
    (ui : UnIff) : ModelEx := by
  intro c T L w l ψ i S loc spl far hi
  have hpj := proj hi S sp far
  have hp := proper_of hpj
  have X : ∀ v, Cx l v := fun v => (nonempty_of_existsLocalSetting hi S hp cx v).some
  obtain ⟨v₀⟩ := over_ex w
  obtain ⟨S', j, pb, hj⟩ := gen_ex hi S H.rd.sh
  obtain ⟨ε, hε⟩ := iso_ex L (toK_comp_eq_algebraMap w) S'
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    letI := localRingAlgebra₂ w
    haveI := localRing_frac w
    exact ss ((X v₀).ctx hi) ((X v₀).primeProjectiveModelSetting hi S hp) c.k _ S'.f j (auxiliary_finiteness w) pb (pure gp (toK_comp_eq_algebraMap w) S')
  have hsm' : Smooth S.f := SmoothOfRelativeDimension.smooth (c.D.N - 1) _
  obtain ⟨-, dN, hN, dF, -⟩ := (bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ loc spl
  have cw := loc.1
  have dP : ∀ δ, l.InP δ ↔ UnitarySimilitudeShimura.InP ψ (c.b.eG δ) := fun δ => by rw [Loc.InP, cw]; rfl
  have dS : ∀ δ, l.Slope δ ↔ UnitarySimilitudeShimura.Slope ψ (c.b.eG δ) := fun δ => by rw [Loc.Slope, dP, cw]; rfl
  have gpr : ∀ (K : Type) [Field K] [Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) K] [IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) K] (j : Lev c.D)
      (T : Sh j ((algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) K).comp (sW w))), IsProper T.f := fun K _ _ _ j T => by
    haveI := charZero_ow w
    have inj := IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) K
    haveI : CharZero K := charZero_of_injective_ringHom inj
    exact proper_of (gf c K _ (inj.comp (toLocalRing_injective w)) j T)
  let F := fun v => Cx.fam (X v) hi S hp L H hN
  refine ⟨{
    X := S.X
    f := S.f
    sp := ⟨hsm, hpj⟩
    j := ε.hom ≫ j
    pb := ?_
    corr := corr hi S L (X v₀) hp hsm' H.rd.sh gf hm gl H.rd.ent ce S' j pb hj hε
    red := fun v => Cx.red (X v) hi S hp L H hN
    red_spec := fun v p x hx => Cx.red_spec (X v) hi S hp L H hN _ (fun p u h => ?_) p x hx
    red_surj := fun v => Cx.red_surj (X v) hi S hp L H hN
    W := fun v p => (F v).W p
    W_act := fun v p δ => ?_
    W_ne := fun v p => (F v).W_ne H p
    W_red := fun v p p' e => (F v).W_red H ((Cx.red_iff (X v) hi S hp L H hN p p').1 e)
    frob := fun v p δ c' a h1 h2 h3 h4 h5 => ?_
    Ig := fun v p p' => (F v).IsSameIgusaPointInFamily p p'
    igusa_standard_line := fun v p p' h => ⟨h.1, (show (F v).W p' = _ from h.2.1).trans (show (F v).W p = _ from h.1).symm⟩
    ig_N := fun v p δ h1 h2 => ?_
    ig_symm := fun v p p' => (F v).isSameIgusaPoint_symm
    ig_trans := fun v p p' p'' => (F v).isSameIgusaPoint_trans
    ig_act := fun v p p' δ h1 h2 => ?_
    ig_red := fun v p p' h1 h2 => ?_
    ig_free := fun v p a h1 h2 => ?_
    lift := fun v p δ h1 h2 => ?_
    lift_uniq := fun v p p' δ n n' h1 h2 h3 h4 h5 h6 => ?_
    lie := fun v p τ γ lam δ h1 h2 h3 => ?_ }, fun oa v => ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := ε.hom) (snd := T.f _) (f := S'.f) (g := 𝟙 _)
      ⟨by rw [hε.1, Category.comp_id]⟩).paste_horiz pb
    rwa [Category.id_comp] at this
  · have := hj Qb (algebraMap c.k Qb) u (_ ≫ ε.hom) ((Category.assoc _ _ _).trans (hε.2 p u h))
    rw [Category.assoc] at this ⊢
    exact this
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]; exact (F v).W_act H p δ
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨c', rfl⟩ := c.b.eG.surjective c'
    rw [← map_inv, ← cw] at h2
    rw [← cw] at h3 h4
    obtain ⟨e1, e2⟩ := dF δ c' a h1 h2 h4 h5
    rw [← map_mul]
    exact Cx.red_frob (X v) hi S hp L H hN e1 (by rw [e2]; exact h3)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act_of_inN H h1 ((dN δ).2 h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act H h1 ((dP δ).2 h2)
  · refine (Cx.red_iff (X v) hi S hp L H hN p p').trans (((F v).reduction_eq_iff_isSameIgusaPoint H h1.1 h2.1).trans ⟨?_, ?_⟩)
    · rintro ⟨a, a1, a2, a3⟩
      exact ⟨_, mem_K.2 a1, (dP a).1 a2, a3⟩
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨a, rfl⟩ := c.b.eG.surjective a
      exact ⟨a, mem_K.1 a1, (dP a).2 a2, a3⟩
  · obtain ⟨a, rfl⟩ := c.b.eG.surjective a
    exact (dN a).1 ((F v).inN_of_isSameIgusaPoint_act H (mem_K.1 h1) h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨p', n, a1, a2, a3⟩ := (F v).lift H (auxiliary_finiteness w) hsm' gpr ((dP δ).2 h1.1) h2
    exact ⟨p', c.b.eG n, a1, (dN n).1 a2, by rw [← map_mul]; exact a3⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨n, rfl⟩ := c.b.eG.surjective n
    obtain ⟨n', rfl⟩ := c.b.eG.surjective n'
    rw [← map_mul] at h5 h6
    obtain ⟨m, a1, a2⟩ := (F v).uniq H (slope_r ((dS δ).2 h1) ((dN n).2 h3)) (slope_r ((dS δ).2 h1) ((dN n').2 h4))
      h5 h6 h2
    exact ⟨_, (dN m).1 a1, a2⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]
    exact Cx.lie (X v) hi S hp L H hN lm ls tp ui p τ γ lam δ h1 h2 ((dS δ).2 h3)
  · obtain ⟨U, h1, h2⟩ := oa v
    refine ⟨U, h1, fun p hU => (F v).aff H p (X v).ρ fun o ho => h2 _ o ?_ hU⟩
    exact ho.trans (congrArg (S.pt · o) (X v).ρ_r)

theorem modelExists_of_hypotheses (ob : ModuliObjectBaseChange) (sh : ShEx) (lv : LevelStructureCalculus) (ent : Entry) (rl : RelCalc) (db : ModelUniquenessDescent) (sl : SpecialPointIsReduction)
    (cl : FlatClosureGenericFibre) (rc : RedCalc) (ws : SpecialisationMapProperties) (ig : IgusaCalculus) (ir : IgusaOfEqualReduction) (lu : LiftUniq) (le : LiftEx) (la : LocAlg)
    (cx : ExistsLocalSetting) (sp : ShProj) (ss : ShSmooth) (gp : GenPure) (gf : GenFib) (hm : HeckeMap) (gl : Glue)
    (bd : PELDatumDictionary) (ce : HeckeCorrespondenceExists₂) (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus) (ui : UnIff) : ModelEx :=
  ModelEx_of ⟨⟨ob, sh, lv, ent, rl, db, sl, cl⟩, rc, ws, ig, ir, lu, le, la⟩ cx sp ss gp gf hm gl bd ce lm ls tp ui
end UnitaryShimuraModels
end
end
