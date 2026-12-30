import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Coordinate
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.ExtendedTower
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.Faithfulness


namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
set_option autoImplicit false

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

section
variable (H : towerEnlargementHypothesesAtEveryPrime X A) (T : PreAtEveryPrime A) (hT : T.Tower)
include H hT

def enlargedGeometricActionAtEveryPrime : ((curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl) →* RingAut T.KK :=
  (enlargedActionAtEveryPrime H T hT).comp ((SemidirectProduct.inl).subgroupComap (curveStabiliserAtEveryPrime H T hT))

theorem enlargedGeometricAction_apply_atEveryPrime (d : (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl) (z : T.KK) :
    enlargedGeometricActionAtEveryPrime H T hT d z = enlargedHomAtEveryPrime H T hT ⟨_, d.2⟩ z := rfl
variable {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hMx : MxAtEveryPrime T.toPre0AtEveryPrime V)
include hV hMx

theorem enlargedAction_injective_atEveryPrime : Function.Injective (enlargedActionAtEveryPrime H T hT) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have hid : ∀ z, enlargedHomAtEveryPrime H T hT f z = z := fun z => by rw [← enlargedAction_apply_atEveryPrime, hf]; rfl
  have hσ : ∀ s : Qb p, galoisComponent₂AtEveryPrime (f : ArithSemidirectProduct₂AtEveryPrime A) s = s := fun s => by
    apply (algebraMap (Qb p) T.KK).injective
    rw [← (enlargedHom_good_atEveryPrime H T hT f).1, hid]
  have hr : (f : ArithSemidirectProduct₂AtEveryPrime A).right = 1 := by
    apply Subtype.ext
    exact AlgEquiv.ext hσ
  have hf' : (f : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (f : ArithSemidirectProduct₂AtEveryPrime A).left := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (f : ArithSemidirectProduct₂AtEveryPrime A), hr, map_one, mul_one]
  obtain ⟨n, hn, hdn⟩ := exists_pow_mem_D_of_mem_curveStabiliser_atEveryPrime H T hT hV hMx (d := (f : ArithSemidirectProduct₂AtEveryPrime A).left) (by rw [← hf']; exact f.2)
  have hE : SemidirectProduct.inl ((f : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) ∈ T.E := hdn
  have hfn : (⟨_, le_curveStabiliser_atEveryPrime H T hT hE⟩ : curveStabiliserAtEveryPrime H T hT) = f ^ n := Subtype.ext (by
    show SemidirectProduct.inl ((f : ArithSemidirectProduct₂AtEveryPrime A).left ^ n) = (f : ArithSemidirectProduct₂AtEveryPrime A) ^ n
    rw [map_pow, ← hf'])
  have h1 : T.act ⟨_, hE⟩ = 1 := by
    ext z
    rw [← enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ z]
    show enlargedActionAtEveryPrime H T hT ⟨_, le_curveStabiliser_atEveryPrime H T hT hE⟩ z = z
    rw [hfn, map_pow, hf, one_pow]; rfl
  have h2 : (⟨_, hE⟩ : T.E) = 1 := T.faith (h1.trans (map_one _).symm)
  have h3 : (f : ArithSemidirectProduct₂AtEveryPrime A).left ^ n = 1 := e3_inl_inj_atEveryPrime (by
    have := congrArg Subtype.val h2
    simpa using this)
  exact Subtype.ext (by rw [hf', eq_one_of_pow_eq_one_surface_atEveryPrime H.gi X hn h3, map_one]; rfl)

theorem enlargedGeometricAction_fix_of_mem_atEveryPrime (d : (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl) (hd : (d : X.F) ∈ V) (z : T.KK)
    (hz : z ∈ T.M ⊤) : enlargedGeometricActionAtEveryPrime H T hT d z = z := by
  have hD := mem_D_of_mem_curveStabiliser_of_mem_atEveryPrime H T hT hV hMx d.2 hd
  have k := enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hD⟩ z
  rw [enlargedGeometricAction_apply_atEveryPrime]
  refine k.trans ?_
  have hE : SemidirectProduct.inl (d : X.F) ∈ T.E := hD
  have := hz d ⟨hD, trivial⟩
  rw [Pre0AtEveryPrime.a, dif_pos hE] at this
  exact this

theorem finite_orbit_x_enlargedGeometricAction_atEveryPrime : (Set.range fun d => enlargedGeometricActionAtEveryPrime H T hT d T.x).Finite := by
  classical
  have := Subgroup.quotient_finite_of_isOpen V hV
  refine (Set.finite_range (fun c : X.F ⧸ V =>
    if h : ∃ d : (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl, (QuotientGroup.mk (d : X.F) : X.F ⧸ V) = c
    then enlargedGeometricActionAtEveryPrime H T hT h.choose T.x else 0)).subset ?_
  rintro _ ⟨d, rfl⟩
  refine ⟨QuotientGroup.mk (d : X.F), ?_⟩
  have h : ∃ d' : (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl,
      (QuotientGroup.mk (d' : X.F) : X.F ⧸ V) = QuotientGroup.mk (d : X.F) := ⟨d, rfl⟩
  dsimp only
  rw [dif_pos h]
  have hq : ((h.choose⁻¹ * d : (curveStabiliserAtEveryPrime H T hT).comap SemidirectProduct.inl) : X.F) ∈ V := by
    have := QuotientGroup.eq.1 h.choose_spec
    simpa using this
  have hx : T.x ∈ T.M ⊤ := (T.M ⊤).algebraMap_mem RatFunc.X
  calc enlargedGeometricActionAtEveryPrime H T hT h.choose T.x
      = enlargedGeometricActionAtEveryPrime H T hT h.choose (enlargedGeometricActionAtEveryPrime H T hT (h.choose⁻¹ * d) T.x) := by
        rw [enlargedGeometricAction_fix_of_mem_atEveryPrime H T hT hV hMx _ hq _ hx]
    _ = enlargedGeometricActionAtEveryPrime H T hT (h.choose * (h.choose⁻¹ * d)) T.x := by rw [map_mul (enlargedGeometricActionAtEveryPrime H T hT) h.choose]; rfl
    _ = enlargedGeometricActionAtEveryPrime H T hT d T.x := by rw [mul_inv_cancel_left]

theorem exists_invariant_coordinate_finite_span₂_atEveryPrime : ∃ φ : RatFunc (Qb p) →ₐ[Qb p] T.KK,
    (∀ (e : curveStabiliserAtEveryPrime H T hT), (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → ∀ r, enlargedActionAtEveryPrime H T hT e (φ r) = φ r) ∧
    ∃ B : Finset T.KK, ∀ P : T.KK → Prop, (∀ b ∈ B, P b) → P 0 →
      (∀ a b, P a → P b → P (a + b)) → (∀ r z, P z → P (φ r * z)) → ∀ z ∈ T.M ⊤, P z := by
  have hfd := e3_fd_atEveryPrime H.gal T.toPre0AtEveryPrime (V := ⊤) isOpen_univ
  have hx : Transcendental (Qb p) T.x :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) T.KK).injective).2 RatFunc.transcendental_X
  obtain ⟨y, hy, hyf⟩ := e3_fixed_tr (K := Qb p) (enlargedGeometricActionAtEveryPrime H T hT) T.x hx (finite_orbit_x_enlargedGeometricAction_atEveryPrime H T hT hV hMx)
  have hyM : y ∈ T.M ⊤ := fun d hd => by
    have hE : SemidirectProduct.inl d ∈ T.E := hd.1
    have k := enlargedAction_eq_act_atEveryPrime H T hT ⟨_, hE⟩ y
    rw [Pre0AtEveryPrime.a, dif_pos hE, ← k]
    exact hyf ⟨d, le_curveStabiliser_atEveryPrime H T hT hd.1⟩
  obtain ⟨φ, hφ, hB⟩ := e3_coord (T.M ⊤) y hyM hy
  refine ⟨φ, fun e he r => ?_, hB⟩
  have he' : (e : ArithSemidirectProduct₂AtEveryPrime A) = SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left := e3_eq_inl_atEveryPrime he
  have hd : SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ curveStabiliserAtEveryPrime H T hT := by rw [← he']; exact e.2
  have ee : e = ⟨_, hd⟩ := Subtype.ext he'
  have k := ratFunc_ringHom_ext_const_X ((enlargedActionAtEveryPrime H T hT e : T.KK →+* T.KK).comp (φ : RatFunc (Qb p) →+* T.KK))
    (φ : RatFunc (Qb p) →+* T.KK)
    (fun c => by
      show enlargedHomAtEveryPrime H T hT e (φ _) = φ _
      rw [φ.commutes, (enlargedHom_good_atEveryPrime H T hT e).1]
      congr 1
      show ((((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p)) c = c
      rw [he]; rfl)
    (by
      show enlargedActionAtEveryPrime H T hT e (φ _) = φ _
      rw [hφ, ee]; exact hyf ⟨_, hd⟩)
  exact congrArg (fun ψ : RatFunc (Qb p) →+* T.KK => ψ r) k

end

end

end AbsoluteGrothendieck.W82.En
