import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.Coefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Existence
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Dictionary
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

variable (𝔬 : FieldChoices 𝔨 𝔫) {a b : ℕ}

variable (V U) in
def grUnit (τ : 𝔬.Cyc A) (φ : A →+* R) (δ₁ : Fin (a + 1) → (Af 𝔫.K)ˣ →* Rˣ) (δ₂ : Fin (b + 1) → (Af 𝔫.K)ˣ →* Rˣ) : FiniteClassGroupRing R U := letI := 𝔬.alg; haveI := Fact.mk B.seven_le
  let ω {N} (δ : Fin N → (Af 𝔫.K)ˣ →* Rˣ) : (Af 𝔫.K)ˣ →* (FiniteClassGroupRing R U)ˣ :=
    (Units.map ((algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)).comp (HahnSeries.C (Γ := ℤ) (R := R))).toMonoidHom).comp ((𝔫.X.wt V δ).comp (Pi.constMonoidHom _ _)) / taut 𝔫 R U ^ N
  EF.Op.Bd.thetaUnit (a + 1) (b + 1) τ.1 ((algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)).comp (lmap φ)) (ω δ₁) (ω δ₂)

section
open ArtinAllFields.Cx Lc

theorem exists_sum {Z Y : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {q : Z → Y} (h : IsLocallyConstant q) : ∃ (ι : Type) (_ : Fintype ι) (c : ι → Set Z) (r : ι → Z),
    (∀ i, IsClopen (c i)) ∧ ∀ {R : Type} [CommRing R] {μ : Set Z → R} {f : Z → R}, Kron.IsDist .univ μ → (∀ x y, q x = q y → f x = f y) → integ μ f = ∑ i, μ (c i) * f (r i) := by
  let := h.range_finite.fintype
  choose r e using fun y : Set.range q => y.2
  refine ⟨Set.range q, inferInstance, fun y => {z | q z = y}, r, fun y => h.isClopen_fiber y, fun {R} _ μ f d k => ?_⟩
  simp only [← smul_eq_mul, ← integ_ite d.empty]
  rw [← integ_sum d fun i _ => by exact EF.Op.Bd.CentralCharacter₄.isSchwartz_of_isLocallyConstant_compact (h.comp fun y => if y = i.1 then f (r i) else 0)]
  refine congrArg _ (funext fun z => ?_)
  rw [Fintype.sum_eq_single ⟨q z, z, rfl⟩ fun y ne => if_neg fun e => ne (Subtype.ext e.symm)]
  simp [k _ z (e ⟨q z, z, rfl⟩)]

theorem part_lev {K : Type} [Field K] [NumberField K] {V : Set (Pl K)} (lev : IsLev p V) {z : (Af K)ˣ} (h : Cx.part (wild p K)ᶜ z = 1) : Cx.part V z = z := by
  rw [← part_mul_compl (wild p K) z, h, mul_one, part_part, Set.inter_eq_right.2 lev.2]

variable {x : (Af 𝔫.K)ˣ} (w : Cx.part (wild p 𝔫.K)ᶜ x = 1)
include w

theorem art_mapH_toH_eq_limCl : T.art ((wildLev F).mapH T le_rfl (𝔫.toH _ x)) = 𝔫.limCl T fun _ => x := by
  have e := part_lev (V := wild p 𝔫.K) ⟨(𝔫.isLev T 0).finite.subset (𝔫.isLev T 0).wild, le_rfl⟩ w
  rw [Sh.FixedFieldPlaces.wildPartLimit_apply, 𝔫.map_lim_eq_lim_part, e, (𝔫.isLimCl T).unram _ (.of_forall fun m => (Sh.FixedFieldPlaces.sunit_iff _).2 fun v n => ?_)]
  · simp only [part_lev (𝔫.isLev _ _) w]
  rw [← e, Sh.FixedFieldPlaces.lg_part_eq_ite, if_neg fun k => n ((𝔫.isLev T m).wild k)]

theorem wt_eq (lev : IsLev p V) {δ : Fin (a + 1) → (Af 𝔫.K)ˣ →* Rˣ} {z : R →+* C} {u : Cˣ} (h : u.1 = ∏ i, z (δ i (Cx.part (wild p 𝔫.K) x)).1) :
    z (𝔫.X.wt V δ fun _ => x).1 = z (algebraMap _ _ (cenWt 𝔫 a x).1) * u⁻¹.1 := by
  have e := part_lev (V := wild p 𝔫.K) ⟨lev.finite.subset lev.wild, le_rfl⟩ w
  have ep (T) : Units.map (algebraMap ℤ_[p] R).toMonoidHom (eps p T ℤ_[p] x) = eps p T R x := rfl
  rw [Units.eq_mul_inv_iff_mul_eq, h, e, ← map_prod, ← map_mul, ← Units.coe_prod]
  refine congrArg (fun u : Rˣ => z u) (?_ : 𝔫.X.wt V δ (fun _ => x) * ∏ i, δ i x = Units.map (algebraMap ℤ_[p] R).toMonoidHom (𝔫.X.wt (wild p 𝔫.K) 1 fun _ : Fin (a + 1) => x))
  simp only [Side.wt, MonoidHom.finsetProd_apply, map_prod, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, map_inv, map_one,
    map_mul, map_pow, ep, e, ← Finset.prod_mul_distrib, Pi.evalMonoidHom_apply, part_lev lev w, Pi.one_apply, MonoidHom.one_apply]
  exact Finset.prod_congr rfl fun _ _ => by group
end

theorem cens_mul_and_part_eq_one : Continuous 𝔬.blockCentres ∧ (∀ x y, 𝔬.blockCentres (x * y) = 𝔬.blockCentres x * 𝔬.blockCentres y) ∧ ∀ z, ArtinAllFields.Cx.part (wild p 𝔫.K)ᶜ (𝔬.blockCentres z).1 = 1 ∧ ArtinAllFields.Cx.part (wild p 𝔫.K)ᶜ (𝔬.blockCentres z).2 = 1 := by
  let := 𝔬.alg
  have c := EF.Op.Bd.CentralCharacter₄.continuous_cen 𝔬.𝔰
  exact ⟨(c.comp (continuous_pi fun v => (continuous_apply v).fst)).prodMk (c.comp (continuous_pi fun v => (continuous_apply v).snd)),
    fun x y => Prod.ext (EF.Op.Bd.CentralCharacter₄.cen_mul 𝔬.𝔰 (Prod.fst ∘ x) (Prod.fst ∘ y)) (EF.Op.Bd.CentralCharacter₄.cen_mul 𝔬.𝔰 (Prod.snd ∘ x) (Prod.snd ∘ y)), fun _ => ⟨EF.Op.Bd.CentralCharacter₄.part_cen 𝔬.𝔰 _, EF.Op.Bd.CentralCharacter₄.part_cen 𝔬.𝔰 _⟩⟩

theorem unitDist (a b) (τ : 𝔬.Cyc A) : EF.Op.IsUnitDist (𝔬.kapDist a b τ) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  exact EF.Op.isUnitDist_kappaAll (Q := 𝔨.Q) (F := 𝔬.M) (a := a + 1) (b := b + 1) (𝔟 := τ.1.𝔟) (s := τ.1.s) (EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X)

def pos (z : B.PrimesAboveP F.K → (L.Loc.Z2 p)ˣ × (L.Loc.Z2 p)ˣ) : (wildLev F).H × (wildLev F).H := (𝔫.toH _ (𝔬.blockCentres z).1, 𝔫.toH _ (𝔬.blockCentres z).2)⁻¹

def nu (a b : ℕ) : (B.PrimesAboveP F.K → (L.Loc.Z2 p)ˣ × (L.Loc.Z2 p)ˣ) →* ℤ_[p]ˣ := ((cenWt 𝔫 a).coprod (cenWt 𝔫 b)).comp (.mk' _ (cens_mul_and_part_eq_one 𝔬).2.1)

theorem kapOn_eq (τ : 𝔬.Cyc A) (s) : 𝔬.kapOn a b τ s = ArtinAllFields.Cx.integ (𝔬.kapDist a b τ) fun z => if pos 𝔬 z ∈ s then algebraMap _ (LaurentRing₃ A) (nu 𝔬 a b z).1 else 0 := rfl

theorem pos_smooth (O : OpenSubgroup ((wildLev F).H × (wildLev F).H)) : IsLocallyConstant fun z => QuotientGroup.mk (s := O.toSubgroup) (pos 𝔬 z) :=
  (ArtinAllFields.Cx.GlobalReciprocity.smooth_mk O.isOpen').comp_continuous (((𝔫.continuous_wildPartLimit _).prodMap (𝔫.continuous_wildPartLimit _)).comp (cens_mul_and_part_eq_one 𝔬).1).inv

theorem nu_smooth (a b) (nil : IsNilpotent (p : A)) : IsLocallyConstant fun z => algebraMap _ (LaurentRing₃ A) (nu 𝔬 a b z).1 := by
  obtain ⟨c, -, w⟩ := cens_mul_and_part_eq_one 𝔬
  have s (a) := ArtinAllFields.Cx.BorelIwasawa.wt_smooth 𝔫.X (δ := (1 : Fin (a + 1) → _ →* Aˣ)) ⟨𝔫.isLev 𝔬.X 0, nil, fun _ => .const 1⟩
  have e (a) {x} (w) := (wt_eq (x := x) w (𝔫.isLev 𝔬.X 0) (a := a) (δ := 1) (z := .id A) (u := 1) (by simp)).trans (mul_one _)
  refine (congrArg _ (funext fun z => ?_)).mp (((s a).comp_continuous (continuous_pi fun _ => c.fst)).comp₂ ((s b).comp_continuous (continuous_pi fun _ => c.snd))
    fun x y => show LaurentRing₃ A from HahnSeries.C (x.1 * y.1))
  exact congrArg HahnSeries.C ((congrArg₂ (· * ·) (e a (w z).1) (e b (w z).2)).trans ((algebraMap ℤ_[p] A).map_mul _ _).symm)

theorem kapOn_map [Algebra (Witt p) R] (nil : IsNilpotent (p : A)) (φ : A →ₐ[Witt p] R) (τ : 𝔬.Cyc A) (τ' : 𝔬.Cyc R) (O : OpenSubgroup _) (g : _ ⧸ O.toSubgroup) :
    lmap φ.toRingHom (𝔬.kapOn a b τ {x | QuotientGroup.mk x = g}) = 𝔬.kapOn a b τ' {x | QuotientGroup.mk x = g} := by
  have al (x : PowerSeries (Witt p)) : lmap φ.toRingHom (algebraMap _ _ x) = algebraMap _ _ x := by
    change (HahnSeries.ofPowerSeries ℤ A (x.map (algebraMap _ A))).map φ.toRingHom = HahnSeries.ofPowerSeries ℤ R (x.map (algebraMap _ R))
    ext i; simp [PowerSeries.coeff_coe, apply_ite φ]
  have zp (x : ℤ_[p]) : algebraMap _ _ x = lmap φ.toRingHom (algebraMap _ _ x) :=
    ((HahnSeries.map_C (Γ := ℤ) _ φ.toRingHom).trans (congrArg _ (EF.Op.Bd.BoundaryCoefficients.map_padic nil φ.toRingHom x))).symm
  have k {s} (h : IsClopen s) : lmap φ.toRingHom (𝔬.kapDist a b τ s) = 𝔬.kapDist a b τ' s := by
    let := 𝔬.alg; have := Fact.mk B.seven_le
    have : IsLocalHom (AlgHom.id (Witt p) (PowerSeries (Witt p))) := ⟨fun _ => id⟩
    exact EF.Op.kappaAll_map (F := 𝔬.M) (a := a + 1) (b := b + 1) (AlgHom.id _ _) _ al 𝔨.Q (EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X) τ.1.𝔟 τ'.1.𝔟 _
      (fun v u n => by rw [← τ.1.unit v u n, ← τ'.1.unit v u n, τ.2, τ'.2, al]) h
  obtain ⟨_, _, c, r, cl, e⟩ := exists_sum ((pos_smooth 𝔬 O).prodMk (nu_smooth 𝔬 a b nil))
  rw [kapOn_eq, kapOn_eq, e (unitDist 𝔬 a b τ).dist (by simp +contextual), e (unitDist 𝔬 a b τ').dist (by simp +contextual [zp])]
  simp only [map_sum, map_mul, k (cl _), zp, apply_ite (lmap φ.toRingHom), map_zero]

variable (p) in
abbrev WittQuotient (e : ℕ) : Type := Witt p ⧸ maximalIdeal (Witt p) ^ e

theorem isNilpotent_prime_wittQuotient (e) : IsNilpotent (p : WittQuotient p e) := ⟨e, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p (Witt p)) _)⟩

theorem exists_wittQuotient_algHom (nil : IsNilpotent (p : A)) : ∃ e, Nonempty (WittQuotient p e →ₐ[Witt p] A) := nil.imp fun e h =>
  ⟨Ideal.Quotient.liftₐ _ (Algebra.ofId _ _) (show _ ≤ RingHom.ker (algebraMap (Witt p) A) by
    rwa [EF.Op.WittRing.max_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_pow, map_natCast])⟩

theorem kap_spec (a b) (nil : IsNilpotent (p : A)) (τ : 𝔬.Cyc A) (O g k) :
    algebraMap _ A (co (𝔬.kap a b) O g k) = LaurentRing₃.coeff k (𝔬.kapOn a b τ {x | QuotientGroup.mk (s := O.toSubgroup) x = QuotientGroup.mk g}) := by
  let _ (O : OpenSubgroup ((wildLev F).H × (wildLev F).H)) := Fintype.ofFinite (_ ⧸ O.toSubgroup)
  let _ := (padicIntHom p (Witt p)).toAlgebra
  have σ (e) : 𝔬.Cyc (WittQuotient p e) := (𝔬.nonempty_cyc _ (isNilpotent_prime_wittQuotient e)).some
  have this (O : OpenSubgroup ((wildLev F).H × (wildLev F).H)) (g : _ ⧸ O.toSubgroup) (k) :
      ∃ x : Witt p, ∀ e, Ideal.Quotient.mk _ x = LaurentRing₃.coeff k (𝔬.kapOn a b (σ e) {x | QuotientGroup.mk x = g}) := by
    choose x h using fun e => Ideal.Quotient.mk_surjective (LaurentRing₃.coeff k (𝔬.kapOn a b (σ e) {x | QuotientGroup.mk x = g}))
    have := IsPrecomplete.prec' (I := maximalIdeal (Witt p)) x
    simp only [smul_eq_mul, Ideal.mul_top] at this
    refine (this fun {m n} l => (h m).trans ?_).imp fun y k e => Eq.trans (Eq.symm (k e)) (h e)
    let φ : WittQuotient p n →ₐ[Witt p] WittQuotient p m := Ideal.Quotient.factorₐ _ (Ideal.pow_le_pow_right l)
    rw [← kapOn_map 𝔬 (isNilpotent_prime_wittQuotient n) φ (σ n)]
    exact congrArg φ (h n).symm
  choose x h using this
  obtain ⟨κ, eq⟩ := Th.exists_meas x (fun O g e => by
      simp only [← Ideal.Quotient.eq_zero_iff_mem, h]
      generalize 𝔬.kapOn a b (σ e) _ = f
      exact (eventually_lt_atBot (HahnSeries.order f)).mono fun _ => HahnSeries.coeff_eq_zero_of_lt_order) fun O O' s g k m => BoundaryRing₂.sep fun I e l => Ideal.Quotient.eq.2 <| l <| Ideal.Quotient.eq.1 <| by
    simp only [map_sum, h, kapOn_eq, Set.mem_setOf_eq, ← m]
    rw [← map_sum, ← ArtinAllFields.Cx.Lc.integ_sum (unitDist 𝔬 a b (σ e)).dist fun g _ => by
      exact EF.Op.Bd.CentralCharacter₄.isSchwartz_of_isLocallyConstant_compact ((pos_smooth 𝔬 O).comp₂ (nu_smooth 𝔬 a b (isNilpotent_prime_wittQuotient (p := p) e)) fun q y => if q = g then y else 0)]
    simp only [Finset.sum_ite_eq]
  refine Classical.epsilon_spec (p := fun κ : 𝔸 (Witt p) _ => ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∀ (τ : 𝔬.Cyc A) U g k,
    algebraMap _ A (co κ U g k) = LaurentRing₃.coeff k (𝔬.kapOn a b τ {x | QuotientGroup.mk (s := U.toSubgroup) x = QuotientGroup.mk g})) ⟨κ, fun A _ _ _ nil τ O g k => ?_⟩ A nil τ O g k
  obtain ⟨e, ⟨φ⟩⟩ := exists_wittQuotient_algHom nil
  rw [eq, ← kapOn_map 𝔬 (isNilpotent_prime_wittQuotient e) φ (σ e), ← φ.commutes]
  exact congrArg φ (h O g k e)

theorem isUnit_kap (a b) : IsUnit (𝔬.kap a b) := by
  have nil : IsNilpotent (p : Witt p ⧸ maximalIdeal (Witt p)) := ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (PComplete.mem_maximalIdeal p (Witt p)))⟩
  let _ := (padicIntHom p (Witt p)).toAlgebra
  obtain ⟨τ⟩ := 𝔬.nonempty_cyc _ nil
  have u := EF.Op.Bd.CentralCharacter₄.isUnit_integ (.id _) (unitDist 𝔬 a b τ).dist (unitDist 𝔬 a b τ).inv ((Units.map (algebraMap ℤ_[p] _).toMonoidHom).comp (nu 𝔬 a b)) (nu_smooth 𝔬 a b nil)
  have : Nontrivial (LaurentRing₃ (Witt p ⧸ maximalIdeal (Witt p))) := inferInstanceAs (Nontrivial (LaurentSeries _))
  obtain ⟨O, s⟩ : ∃ O : OpenSubgroup ((wildLev F).H × (wildLev F).H), Subsingleton (_ ⧸ O.toSubgroup) := ⟨⊤, QuotientGroup.subsingleton_quotient_top⟩
  have sp := kap_spec 𝔬 a b nil τ O 1
  simp only [kapOn_eq, Set.mem_setOf_eq, eq_true (s.elim _ _), if_true] at sp
  generalize 𝔬.kap a b = κ at sp
  have e : Iwasawa.proj O κ = .single (QuotientGroup.mk 1) ((Iwasawa.proj O κ).coeff (QuotientGroup.mk 1)) := MonoidAlgebra.ext (Finsupp.ext fun g => by simp [s.elim g 1])
  refine .of_map (Iwasawa.aug _ _) _ ?_
  rw [Iwasawa.aug_eq O, e, Iwasawa.evalLevel_single]
  exact .mul (by_contra fun n => u.ne_zero (HahnSeries.ext (funext fun k => (sp k).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (BoundaryRing₂.memMap.1 ((𝕆.maximalIdeal_eq (R := Witt p)).le n) k))))) (Units.isUnit _)

section
open Iwasawa
variable [IsCNL C] [IsArtinianRing C] [PComplete p C] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

variable (p) in
include hp in
theorem isOpen_ker {χ : G →* Cˣ} (sm : ∀ g, (χ g).1 - 1 ∈ maximalIdeal C) : IsOpen (χ.ker : Set G) := by
  have st : Sh.IsSt p C := ⟨inferInstance, inferInstance, (exists_nil C).imp fun n z => z.le (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p C) n)⟩
  obtain ⟨N, o⟩ := Sh.FixedFieldPlaces.exists_exponent st
  exact Subgroup.isOpen_mono (by rintro _ ⟨x, rfl⟩; exact (map_pow χ _ _).trans (Units.ext (o _ ((Sh.FixedFieldPlaces.nil_iff st _).2 (sm x))))) (IsFiniteZpModule.isOpen_range_pow (p := p) G N)

theorem co_tw {χ : G →* Cˣ} (sm : ∀ g, (χ g).1 - 1 ∈ maximalIdeal C) (P : 𝔸 C G →ₐ[𝕆 C] 𝔸 C T.LevelClassGroup) {π : G → T.LevelClassGroup} (hP : ∀ g, P (of _ g) = of _ (π g)) {O : OpenSubgroup G}
    (le : ∀ g ∈ O, χ g = 1 ∧ π g ∈ U) {ι : Type} [Fintype ι] (r : ι → G) (x : ι → LaurentRing₃ C) {θ : 𝔸 C G}
    (e : ∀ g k, co θ O g k = ∑ i, if (r i : G ⧸ O.toSubgroup) = g then LaurentRing₃.coeff k (x i) else 0) (g k) :
    co (P (tw χ θ)) U g k = ∑ i, if (π (r i) : T.LevelClassGroup ⧸ U.toSubgroup) = g then (χ (r i)).1 * LaurentRing₃.coeff k (x i) else 0 := by
  choose y h using fun i => (BoundaryRing₂.exists_iff' (c := (LaurentRing₃.coeff · (x i)))).2 fun _ => (eventually_lt_atBot (HahnSeries.order (x i))).mono fun k l => by
    rw [show LaurentRing₃.coeff k (x i) = 0 from HahnSeries.coeff_eq_zero_of_lt_order l]; exact zero_mem _
  obtain ⟨c, hc⟩ : ∃ c : ℤ → 𝕆 C →ₗ[C] C, ∀ k x, 𝕆.coeff k x = c k x := ⟨fun k => (BoundaryRing₂.lin k).mk', fun _ _ => rfl⟩
  obtain ⟨ta, tg, -⟩ := Det.tw_spec sm
  simp only [← Algebra.smul_def] at tg
  have ts (a : 𝕆 C) (θ : 𝔸 C G) : tw χ (a • θ) = a • tw χ θ := by rw [Algebra.smul_def, map_mul, ta, Algebra.smul_def]
  have ker : RingHom.ker (proj (A := 𝕆 C) O) ≤ RingHom.ker (((proj U).comp P).toRingHom.comp (tw χ)) := by
    rw [ker_proj]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨g, m, rfl⟩
    simp [tg, hP, (le g m).1, (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2 (le g m).2, ← MonoidAlgebra.one_def]
  have : proj U (P (tw χ θ)) = proj U (P (tw χ (∑ i, y i • of _ (r i)))) := (RingHom.sub_mem_ker_iff (((proj U).comp P).toRingHom.comp (tw χ)) (x := θ) (y := ∑ i, y i • of _ (r i))).1 <| ker <| (RingHom.sub_mem_ker_iff _).2 <|
    MonoidAlgebra.ext <| Finsupp.ext <| QuotientGroup.forall_mk.2 fun g => BoundaryRing₂.ext_coeff₂ fun k => (e g k).trans (by simp [← h, hc, Finsupp.single_apply, apply_ite (c k)])
  rw [co, this]
  simp only [map_sum, ts, tg, map_smul, hP]
  simp [← h, hc, Finsupp.single_apply, apply_ite (c k)]
end

variable (R) in
def laurentConst : R →+* LaurentRing₃ R := HahnSeries.C

theorem coeff_mul_C (f : LaurentRing₃ C) (r k) : LaurentRing₃.coeff k (f * laurentConst C r) = LaurentRing₃.coeff k f * r := HahnSeries.coeff_mul_single_zero

theorem grUnit_eq (τ : 𝔬.Cyc A) (φ : A →+* R) (δ₁ δ₂) : grUnit (a := a) (b := b) V U 𝔬 τ φ δ₁ δ₂ = ArtinAllFields.Cx.integ (fun s => algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U) (lmap φ (𝔬.kapDist a b τ s))) fun z =>
    .single (((𝔫.limCl T fun _ => (𝔬.blockCentres z).1 : T.LevelClassGroup) : T.LevelClassGroup ⧸ U.toSubgroup)⁻¹ ^ (a + 1) * ((𝔫.limCl T fun _ => (𝔬.blockCentres z).2 : T.LevelClassGroup) : T.LevelClassGroup ⧸ U.toSubgroup)⁻¹ ^ (b + 1))
      (laurentConst R ((𝔫.X.wt V δ₁ fun _ => (𝔬.blockCentres z).1).1 * (𝔫.X.wt V δ₂ fun _ => (𝔬.blockCentres z).2).1)) := by
  have this (r : Rˣ) (g : T.LevelClassGroup ⧸ U.toSubgroup) (N : ℕ) : (Units.map ((algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)).comp (laurentConst R)).toMonoidHom r / (MonoidAlgebra.of (LaurentRing₃ R) _).toHomUnits g ^ N).1 =
      .single (g⁻¹ ^ N) (laurentConst R r) := by
    rw [div_eq_mul_inv, ← inv_pow, ← map_inv, ← map_pow]; generalize g⁻¹ ^ N = h; simp
  simp only [map_mul, ← MonoidAlgebra.single_mul_single, ← this]; rfl

theorem reads_unit [IsCNL C] [IsArtinianRing C] [PComplete p C] (nil : IsNilpotent (p : A)) (τ : 𝔬.Cyc A) (φ : A →+* R) (md : Mod 𝔬.X T) (U : OpenSubgroup T.LevelClassGroup)
    {δ₁ : Fin (a + 1) → (Af 𝔫.K)ˣ →* Rˣ} {δ₂ : Fin (b + 1) → (Af 𝔫.K)ˣ →* Rˣ} (c₁ : IsChar p V δ₁) (c₂ : IsChar p V δ₂) (f : Witt p →+* C) [IsLocalHom f] {z : R →+* C}
    (w : ∀ w, z (φ (algebraMap _ _ w)) = f w) {ω₁ ω₂ : (wildLev F).H →* Cˣ} (sm : ∀ h, (ω₁ h).1 - 1 ∈ maximalIdeal C ∧ (ω₂ h).1 - 1 ∈ maximalIdeal C)
    (e₁ : ∀ x, (ω₁ (𝔫.toH _ x)).1 = ∏ i, z (δ₁ i (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1) (e₂ : ∀ x, (ω₂ (𝔫.toH _ x)).1 = ∏ i, z (δ₂ i (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1) :
    Reads z (grUnit V U 𝔬 τ φ δ₁ δ₂) (glob (wildLev F) T (𝔬.unit f a b ω₁ ω₂)) := by
  intro g k
  replace sm (h) : (ω₁.coprod ω₂ h).1 - 1 ∈ maximalIdeal C := by simpa using Ideal.mul_sub_mul_mem _ (sm h.1).1 (sm h.2).2
  let pw : (wildLev F).H × (wildLev F).H →ₜ* (wildLev F).H := ContinuousMonoidHom.fst _ _ ^ (a + 1) * ContinuousMonoidHom.snd _ _ ^ (b + 1)
  let ar := T.art.comp ((wildLev F).mapH T le_rfl)
  obtain ⟨O, le⟩ : ∃ O : OpenSubgroup _, ∀ h ∈ O, ω₁.coprod ω₂ h = 1 ∧ ar (pw h) ∈ U := ⟨⟨_, isOpen_ker p sm⟩ ⊓ U.comap (ar.comp pw).toMonoidHom (ar.comp pw).continuous, fun _ => id⟩
  obtain ⟨ct, -, wi⟩ := cens_mul_and_part_eq_one 𝔬
  have s {N} {δ : Fin N → (Af 𝔫.K)ˣ →* Rˣ} (c : IsChar p V δ) := ((ArtinAllFields.Cx.BorelIwasawa.wt_smooth 𝔫.X c).comp_continuous (continuous_pi fun _ => continuous_id')).prodMk (Th.cls_fixed 𝔫 md.fixed U).smooth
  obtain ⟨_, _, c, r, -, e⟩ := exists_sum (((pos_smooth 𝔬 O).prodMk (nu_smooth 𝔬 a b nil)).prodMk (((s c₁).comp_continuous ct.fst).prodMk ((s c₂).comp_continuous ct.snd)))
  simp only [Function.comp_apply, Prod.mk.injEq] at e
  have d := (unitDist 𝔬 a b τ).dist
  refine .trans ?_ (co_tw sm ((Iwasawa.push _ ar).comp (Iwasawa.push _ pw)) (by simp) le (fun i => pos 𝔬 (r i))
    (fun i => lmap (z.comp φ) (𝔬.kapDist a b τ (c i) * algebraMap _ _ (nu 𝔬 a b (r i)).1)) (θ := measureRingMap f (𝔬.kap a b)) (fun g k => ?_) g k).symm
  · rw [grUnit_eq, e (by exact d.map ((algebraMap (LaurentRing₃ R) (FiniteClassGroupRing R U)).comp (lmap φ)).toAddMonoidHom) (by simp +contextual only [implies_true]), cf, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Algebra.smul_def, MonoidAlgebra.smul_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, apply_ite (LaurentRing₃.coeff k), apply_ite z]
    refine if_congr (Eq.congr_left ?_) ?_ (by simp)
    · have this (h) : ar (pw h) = T.art ((wildLev F).mapH T le_rfl (h.1 ^ (a + 1) * h.2 ^ (b + 1))) := congrArg ar (by simp [pw])
      rw [this, pos, Prod.fst_inv, Prod.snd_inv]
      simp only [map_mul, map_pow, map_inv, art_mapH_toH_eq_limCl (wi _).1, art_mapH_toH_eq_limCl (wi _).2]; rfl
    · change _ = (ω₁ (𝔫.toH _ _)⁻¹).1 * (ω₂ (𝔫.toH _ _)⁻¹).1 * z (φ (LaurentRing₃.coeff k (𝔬.kapDist a b τ (c i) * laurentConst A (algebraMap _ _ ((cenWt 𝔫 a (𝔬.blockCentres (r i)).1).1 * (cenWt 𝔫 b (𝔬.blockCentres (r i)).2).1)))))
      rw [smul_eq_mul, coeff_mul_C, coeff_mul_C]
      simp only [map_mul, map_inv, wt_eq (wi _).1 c₁.lev (e₁ _), wt_eq (wi _).2 c₁.lev (e₂ _), EF.Op.Bd.BoundaryCoefficients.map_padic nil, show ∀ x, LaurentRing₃.coeff k (lmap φ x) = φ (LaurentRing₃.coeff k x) from fun _ => rfl]
      ring
  · rw [Th.coeff_measureRingMap_eq_map, ← w, kap_spec 𝔬 a b nil τ, kapOn_eq, e d (by simp +contextual)]
    simp only [map_sum, Set.mem_setOf_eq]
    exact Finset.sum_congr rfl fun i _ => by split_ifs; exacts [rfl, by simp]

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
