import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianPrimaryTorsionDense
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteFlatOfFiniteKernel
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.IsogenyPullback
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.PullbackMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianFiniteReducedSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupSchemeQuotients.JacobianAbelianSchemeByFiniteFlatSubgroup
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianAffineNeighbourhoodOfFiniteSet
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreFiniteSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.LiftAlongSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.ExtRationalPointsAlgebraicallyClosed
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.ConstantScalarUnique
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RiemannForm.LevelPairingRootOfUnity
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationIntegrality
open AbS Cl HeckeRelationCalculus
variable {Ω : Type} [Field Ω] {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'}

theorem proper_m (φ : Hom X Y) : IsProper (Hom.m φ) := by
  have := X.bundle.proper
  have := Y.bundle.proper
  have h : IsProper (Hom.m φ ≫ Y.f) := by rw [Hom.over]; exact X.bundle.proper
  exact IsProper.of_comp (Hom.m φ) Y.f

theorem specMap_algebraMap_self₅ : spm (algebraMap Ω Ω) = 𝟙 (Sp Ω) := by
  show Spec.map (CommRingCat.ofHom (RingHom.id Ω)) = _
  simp

theorem bot_ideal (z : Sp Ω) : z.asIdeal = RingHom.ker (RingHom.id Ω) := by
  rw [(RingHom.injective_iff_ker_eq_bot _).1 Function.injective_id]
  exact Ideal.eq_bot_of_prime _

variable [IsAlgClosed Ω]

theorem lift_pt (φ : Hom X Y) (y : Y.P Ω) (pt : Sp Ω) (h : y.1.base pt ∈ Set.range (Hom.m φ).base) :
    ∃ x : X.P Ω, Hom.app φ _ x = y := by
  have := proper_m φ
  obtain ⟨a, ha⟩ := h
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := Hom.m φ) (g := y.1) a pt ha
  obtain ⟨yb, h1, -⟩ := ValuativeTestSquares.geomPt Ω Ω (RingHom.id Ω) (pullback (Hom.m φ) y.1) (pullback.snd _ _) Set.univ
    isClosed_univ z trivial (bot_ideal _)
  have h1' : yb ≫ pullback.snd (Hom.m φ) y.1 = 𝟙 _ := h1.trans specMap_algebraMap_self₅
  have h2 : (yb ≫ pullback.fst (Hom.m φ) y.1) ≫ Hom.m φ = y.1 := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, h1', Category.id_comp]
  refine ⟨⟨yb ≫ pullback.fst (Hom.m φ) y.1, ?_⟩, Subtype.ext h2⟩
  rw [← Hom.over φ, ← Category.assoc, h2]
  exact y.2

variable [CharZero Ω]

theorem surj (φ : Hom X Y) (hs : ∀ (y : Y.P Ω) (n : ℕ), 0 < n → n • y = 0 → ∃ x, Hom.app φ _ x = y) :
    Surjective (Hom.m φ) := by
  have := proper_m φ
  have hZ : IsClosed (Set.range (Hom.m φ).base) := (Scheme.Hom.isClosedMap (Hom.m φ)).isClosed_range
  let H : AddSubgroup (Y.L.AlgPoints Y.comm Ω) :=
    { carrier := {Q | ∃ x : X.P Ω, Hom.app φ _ x = RelativeGroupLaw.AlgPoints.toPoint Q}
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := fun {a b} ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
      neg_mem' := fun {a} ⟨x, hx⟩ => ⟨-x, by rw [map_neg, hx]; rfl⟩ }
  have hH : ∀ Q : Y.L.AlgPoints Y.comm Ω, Q ∈ H ↔ (RelativeGroupLaw.AlgPoints.toPoint Q).1.base
      (IsLocalRing.closedPoint Ω) ∈ Set.range (Hom.m φ).base := fun Q => by
    constructor
    · rintro ⟨x, hx⟩
      rw [← hx]
      exact ⟨x.1.base (IsLocalRing.closedPoint Ω), by simp⟩
    · exact lift_pt φ _ _
  have all := fun Q => AbelianSchemePropertyBundle.forall_mem_of_isClosed_of_forall_torsion_mem Ω Y.f Y.L Y.comm
    Y.bundle g' Y.dim 2 (Nat.cast_ne_zero.2 two_ne_zero) _ hZ H hH (fun n Q hQ =>
      hs _ (2 ^ n) (pow_pos two_pos n)
        ((RelativeGroupLaw.AlgPoints.toPoint_nsmul _ Q).symm.trans
          (congrArg RelativeGroupLaw.AlgPoints.toPoint hQ))) Q
  refine ⟨fun v => ?_⟩
  by_contra hv
  have : LocallyOfFiniteType Y.f := by have := Y.bundle.proper; infer_instance
  have : JacobsonSpace Y.A := LocallyOfFiniteType.jacobsonSpace Y.f
  obtain ⟨y₀, hy₀, hcl⟩ := nonempty_inter_closedPoints (Z := (Set.range (Hom.m φ).base)ᶜ) ⟨v, hv⟩
    hZ.isOpen_compl.isLocallyClosed
  obtain ⟨yb, h1, h2⟩ := ValuativeTestSquares.geomPt Ω Ω (RingHom.id Ω) Y.A Y.f {y₀} hcl y₀ rfl (bot_ideal _)
  have hQ := (hH (RelativeGroupLaw.AlgPoints.ofPoint ⟨yb, h1⟩)).1 (all _)
  exact hy₀ ((h2 _ : _ = y₀) ▸ hQ)

end UnitaryShimuraModels.HeckeRelationIntegrality
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationIntegrality
open AbS Cl HeckeRelationCalculus
variable {Ω : Type} [Field Ω] {g g' : ℕ} {X : AbS Ω g} {Y : AbS Ω g'}

theorem smul_eq_zero_of_app_eq_zero_scheme_point (φ : Hom X Y) (c : ℕ)
    (h : ∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.P T), Hom.app φ _ x = 0 → c • x = 0)
    {S : SmallScheme₄} (t : S ⟶ Sp Ω) (x : X.Pt t) (hx : Hom.app φ t x = 0) : c • x = 0 := by
  apply Subtype.ext
  refine Scheme.Cover.hom_ext S.affineCover _ _ fun i => ?_
  let U := S.affineCover.X i
  let T : CommRingCat := Γ(U, ⊤)
  let ι : Spec T ⟶ S := U.isoSpec.inv ≫ S.affineCover.f i
  suffices e : ι ≫ (c • x).1 = ι ≫ (0 : X.Pt t).1 by
    rw [← cancel_epi U.isoSpec.inv]
    simpa [ι, Category.assoc] using e
  let f : Ω →+* T := (Spec.preimage (ι ≫ t)).hom
  let _ : Algebra Ω T := f.toAlgebra
  have hf : ι ≫ t = spm (algebraMap Ω T) := (Spec.map_preimage (ι ≫ t)).symm
  have h1 := h T (Pt.res X (t' := spm (algebraMap Ω T)) ι hf x) (by
    rw [Hom.app_res, hx, map_zero])
  rw [← map_nsmul, ← map_zero (Pt.res X (t' := spm (algebraMap Ω T)) ι hf)] at h1
  exact congrArg Subtype.val h1


theorem ker_finite [IsAlgClosed Ω] [CharZero Ω] (φ : Hom X Y) (c : ℕ) (hc : 0 < c)
    (h : ∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.P T), Hom.app φ _ x = 0 → c • x = 0) :
    IsFinite (pullback.snd (Hom.m φ) (e0 Y)) := by
  have := X.bundle.proper
  have := Y.bundle.proper
  have : IsClosedImmersion (e0 Y) := by
    have : IsClosedImmersion (e0 Y ≫ Y.f) := by rw [e0_f]; infer_instance
    exact IsClosedImmersion.of_comp (e0 Y) Y.f
  have hm : IsFinite (Hom.m (c • Hom.id X)) :=
    (isogOf_holds Ω g X X (c • Hom.id X) (Hom.id X) c hc (Hom.id_comp _)).1.1
  let a := pullback.fst (Hom.m φ) (e0 Y)
  let b := pullback.snd (Hom.m φ) (e0 Y)
  have hab : a ≫ Hom.m φ = b ≫ e0 Y := pullback.condition
  have hb : a ≫ X.f = b := by
    rw [← Hom.over φ, ← Category.assoc, hab, Category.assoc, e0_f, Category.comp_id]
  let x₀ : X.Pt b := ⟨a, hb⟩
  have h0 : Hom.app φ b x₀ = 0 := Subtype.ext (hab.trans (zero_val Y b).symm)
  have h1 := smul_eq_zero_of_app_eq_zero_scheme_point φ c h b x₀ h0
  have h2 : a ≫ Hom.m (c • Hom.id X) = b ≫ e0 X := by
    have := congrArg Subtype.val ((Hom.app_nsmul_id c b x₀).trans h1)
    exact this.trans (zero_val X b)
  let ι := pullback.lift a b h2
  have : IsFinite (ι ≫ pullback.fst (Hom.m (c • Hom.id X)) (e0 X)) := by
    rw [pullback.lift_fst]; infer_instance
  have := IsFinite.of_comp ι (pullback.fst (Hom.m (c • Hom.id X)) (e0 X))
  have e : ι ≫ pullback.snd (Hom.m (c • Hom.id X)) (e0 X) = b := pullback.lift_snd _ _ _
  show IsFinite b
  rw [← e]
  infer_instance

end UnitaryShimuraModels.HeckeRelationIntegrality
namespace UnitaryShimuraModels
open AbS HeckeRelationIntegrality

theorem isogCrit_holds : HeckeRelationCalculus.IsogCrit := by
  intro Ω _ _ _ g X Y φ c hc hk hs
  have hS := surj φ hs
  have hF := RelativeGroupLaw.isFinite_and_flat_of_surjective_of_isFinite_pullback_snd X.L X.comm X.bundle
    Y.L Y.comm Y.bundle φ.1 (fun t x y => φ.2 t x y) hS (ker_finite φ c hc hk)
  exact ⟨hF.1, hF.2, hS⟩

end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationIntegrality
open AbS Cl HeckeRelationCalculus Lvc

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_rat (δ : D.G) (r : ℚ) (y : D.V) : δ • (r • y) = r • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) r y

theorem smul_nat (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem pair_eq {δ : D.G} {q : ℚ} (hq : q ≠ 0) {u : RatModInt ≃+ RatModInt}
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (q • y) y')) (n m : ℕ) (w b : D.V) :
    D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = u (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b)) := by
  have h := hu ((q⁻¹ * (m : ℚ) ^ 2) • δ⁻¹ • w) (n • δ⁻¹ • b)
  rw [smul_rat, smul_nat, smul_inv_smul, smul_inv_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    show q⁻¹ * (m : ℚ) ^ 2 = (m : ℚ) ^ 2 / q by ring] at h
  rw [h]
  congr 1
  have e : ((m : ℚ) ^ 2) • δ⁻¹ • w = (m ^ 2) • δ⁻¹ • w := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; rfl
  rw [e]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
  congr 1
  ring

theorem inK_pullback_iff {δ : D.G} {p p' : InfiniteLevelPoint₂ D s} {m : ℕ} {φ : Hom p.X p'.X} {q : ℚ} (hq : 0 < q)
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (hsim : D.Sim δ q) (w : D.V) :
    MemPolarisationKernel p.X (pb (Hom.m φ) p'.L) (p.μ.η w) ↔ ((m : ℚ) ^ 2 / q) • w ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hsim
  obtain ⟨n, hn, hnw⟩ := D.tors w
  obtain ⟨ζ, hζ, hw⟩ := p'.μ.weil
  have ht : ∀ b, n • b ∈ D.Λ → n • p.μ.η b = 0 := fun b hb => by rw [← map_nsmul, p.μ.ker]; exact hb
  have hx := ht w hnw
  have hφ : ∀ b, Hom.app φ _ (p.μ.η b) = p'.μ.η (m • δ⁻¹ • b) := fun b => by rw [← hη, smul_inv_smul]
  have tors' : ∀ b, n • b ∈ D.Λ → n • (m • δ⁻¹ • b) ∈ D.Λ := fun b hb => by
    rw [← p'.μ.ker, map_nsmul, ← hφ, ← map_nsmul, ht b hb, map_zero]
  have key : ∀ b, n • b ∈ D.Λ → (W p.X (pb (Hom.m φ) p'.L) n (p.μ.η w) (p.μ.η b) 1 ↔
      D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = 0) := fun b hb => by
    have h1 : W p'.X p'.L n (Hom.app φ _ (p.μ.η w)) (Hom.app φ _ (p.μ.η b))
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) : Ωˣ) := by
      rw [hφ, hφ]; exact hw n _ _ hn (tors' w hnw) (tors' b hb)
    have h2 := W.pb φ hx h1
    have uq := W.existsUnique_weilPairing_value (invertible_pullback (Hom.m φ) p'.inv) hn hx (ht b hb)
    rw [pair_eq hq.ne' hu, map_eq_zero_iff u u.injective]
    constructor
    · intro h
      have h3 := uq.unique h h2
      have h4 : ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) = 1 :=
        Units.val_eq_one.1 h3.symm
      have h5 := hζ (h4.trans (map_one ζ).symm)
      exact Multiplicative.ofAdd.injective h5
    · intro h
      rw [h] at h2
      simpa using h2
  rw [mem_polarisationKernel_iff_weilPairing (invertible_pullback (Hom.m φ) p'.inv) hn hx, D.perf]
  constructor
  · intro H z hz
    have hb : n • ((n : ℚ)⁻¹ • z) ∈ D.Λ := by rw [div_nsmul n hn]; exact hz
    have := (key _ hb).1 (H _ (ht _ hb))
    rwa [div_nsmul n hn] at this
  · intro H x' hx'
    obtain ⟨b, rfl⟩ := p.μ.surj x' n hn hx'
    have hb : n • b ∈ D.Λ := by rw [← p.μ.ker, map_nsmul]; exact hx'
    exact (key b hb).2 (H _ hb)

end UnitaryShimuraModels.HeckeRelationIntegrality
namespace UnitaryShimuraModels
open AbS Cl HeckeRelationIntegrality HeckeRelationCalculus Lvc

theorem simConst_holds : HeckeRelationCalculus.SimConst := by
  intro k _ _ D Ω _ _ _ s δ p p' m c c' φ q hm hc hc' hL hη hsim hq
  have cc := clCalc_of_bcEx bcEx_holds Ω D.g D.g p.X p.X
  have hc0 : (0 : ℚ) < c := by exact_mod_cast hc
  have hc'0 : (0 : ℚ) < c' := by exact_mod_cast hc'
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hR : 0 < (m : ℚ) ^ 2 / q * c' := by positivity
  have step : ∀ w : D.V, (((m : ℚ) ^ 2 / q * c') • w ∈ D.Λ ↔ c • w ∈ D.Λ) := fun w => by
    have a1 := cc.2.2.2.2.2.2.1 _ _ (invertible_tensorPower (invertible_pullback (Hom.m φ) p'.inv) c') (invertible_tensorPower p.inv c) hL Ω (p.μ.η w)
    have a2 := cc.2.2.2.2.2.2.2.1 _ c' (invertible_pullback (Hom.m φ) p'.inv) Ω (p.μ.η w)
    have a3 := cc.2.2.2.2.2.2.2.1 _ c p.inv Ω (p.μ.η w)
    rw [a2, a3, ← map_nsmul, ← map_nsmul, inK_pullback_iff hq hη hsim, p.ker, one_smul, p.μ.ker] at a1
    rwa [mul_smul, Nat.cast_smul_eq_nsmul]
  have fin : (m : ℚ) ^ 2 / q * c' = c := by
    generalize (m : ℚ) ^ 2 / q * c' = R at hR step
    let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
    have h1 : (R / c) • D.e j ∈ D.Λ := by
      have := (step ((c : ℚ)⁻¹ • D.e j)).2 (by rw [div_nsmul c hc]; exact D.e_mem j)
      rwa [smul_smul] at this
    have h2 : (R / c)⁻¹ • D.e j ∈ D.Λ := by
      have := (step (R⁻¹ • D.e j)).1 (by rw [smul_inv_smul₀ hR.ne']; exact D.e_mem j)
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← div_eq_mul_inv, ← inv_div] at this
    have hs : 0 < R / c := by positivity
    have d1 := den_one _ j h1
    have d2 := den_one _ j h2
    rw [Rat.den_inv_of_ne_zero hs.ne'] at d2
    have d3 := Rat.num_pos.2 hs
    have : R / c = 1 := Rat.ext (by rw [Rat.num_one]; omega) d1
    rwa [div_eq_one_iff_eq hc0.ne'] at this
  rw [← fin]
  field_simp
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Polarisation
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'} {Z : AbS R g''}

theorem comp_nsmul_right (χ : Hom Y Z) (φ : Hom X Y) (n : ℕ) : Hom.comp χ (n • φ) = n • Hom.comp χ φ :=
  Subtype.ext (map_nsmul (Hom.app χ X.f) n φ.1)
theorem comp_nsmul_left (χ : Hom Y Z) (φ : Hom X Y) (n : ℕ) : Hom.comp (n • χ) φ = n • Hom.comp χ φ :=
  Subtype.ext (map_nsmul (Pt.res Z φ.1.1 φ.1.2) n χ.1)
theorem comp_id (χ : Hom X Y) : Hom.comp χ (Hom.id X) = χ := Hom.ext' (Category.id_comp _)
theorem id_comp (χ : Hom X Y) : Hom.comp (Hom.id Y) χ = χ := Hom.ext' (Category.comp_id _)
theorem comp_assoc {g''' : ℕ} {V : AbS R g'''} (a : Hom Z V) (b : Hom Y Z) (c : Hom X Y) :
    Hom.comp (Hom.comp a b) c = Hom.comp a (Hom.comp b c) := Hom.ext' (Category.assoc _ _ _).symm

theorem pullPair_holds : PullPair := by
  intro Ω _ _ _ g X X' φ ψ n L hn e1 e2 hL r x x' c hr hx hx' h
  exact Lvc.W.pb ψ hx h

theorem cancel_right {Ω : Type} [Field Ω] {X X' : AbS Ω g} {Z : AbS Ω g''} (φ : Hom X X') (ψ : Hom X' X) (n : ℕ)
    (hn : 0 < n) (e1 : Hom.comp ψ φ = n • Hom.id X) {a b : Hom X' Z} (h : Hom.comp a φ = Hom.comp b φ) : a = b := by
  have hi := (isogOf_holds Ω g X X' φ ψ n hn e1).1
  exact (factor_holds Ω g g g'' X X' Z φ (Hom.comp a φ) hi (fun T _ _ x hx => by
    rw [Hom.comp_app]; erw [hx]; exact map_zero _)).unique rfl h.symm

theorem quasiInverse_comp_action_comm {Ω : Type} [Field Ω] {O : Type} [Ring O] {X X' : AbS Ω g} (i : O →+* End X) (i' : O →+* End X')
    (φ : Hom X X') (ψ : Hom X' X) (n : ℕ) (hn : 0 < n) (hO : IsOrderLinearHom i i' φ) (e1 : Hom.comp ψ φ = n • Hom.id X)
    (b : O) : Hom.comp ψ (End.h (i' b)) = Hom.comp (End.h (i b)) ψ := by
  refine cancel_right φ ψ n hn e1 ?_
  rw [comp_assoc, ← hO b, ← comp_assoc, e1, comp_assoc, e1, comp_nsmul_left, comp_nsmul_right,
    comp_id, id_comp]

theorem mumfordClass_pullback {R' : Type} [CommRing R'] {T : SmallScheme₄} (s : T ⟶ Sp R') {t : T ⟶ Sp R} (ψ : Hom X Y) {M : Y.A.Modules}
    (h : Inv M) (h' : Inv (pb (Hom.m ψ) M)) (x y : X.Pt t) :
    RosatiCalculusLemmas.Lam s h' x y = RosatiCalculusLemmas.Lam s h (Hom.app ψ t x) (Hom.app ψ t y) := by
  unfold RosatiCalculusLemmas.Lam
  rw [RosatiCalculusLemmas.ev_pullback s h _ h' x (Hom.app ψ t x) rfl, RosatiCalculusLemmas.ev_pullback s h _ h' y (Hom.app ψ t y) rfl,
    RosatiCalculusLemmas.ev_pullback s h _ h' (x + y) (Hom.app ψ t (x + y)) rfl, map_add]

theorem rosatiPullbackIsogeny_holds : RosatiPullbackIsogeny := by
  intro Ω _ _ _ g X X' O _ _ i i' φ ψ n L hn hO e1 e2 hL hR
  refine (RosatiCalculusLemmas.rosati_iff_mumfordClass i' (hL.pullback _)).2 fun b => ?_
  have hlin : ∀ (c : O) {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : X'.Pt t),
      Hom.app ψ t (i' c • x) = i c • Hom.app ψ t x := fun c T t x => by
    have := congrArg (fun u => Hom.app u t x) (quasiInverse_comp_action_comm i i' φ ψ n hn hO e1 c)
    simp only [Hom.comp_app] at this
    exact this
  rw [mumfordClass_pullback _ ψ hL, mumfordClass_pullback _ ψ hL, hlin, hlin, RosatiCalculusLemmas.Lam_smul_right_eq_Lam_star_smul_left i _ (RosatiCalculusLemmas.w0 _) hL hR]

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

theorem sec_zero {Y Z : SmallScheme₄} (p : Y ⟶ Z) [Surjective p] [IsReduced Z] {M : Z.Modules} (hM : Inv M)
    (s : Γ(M, ⊤)) (h0 : Scheme.Modules.pullbackLocalSection p s = 0) : s = 0 := by
  let FM : TopCat.Sheaf Ab Z.carrier := ⟨M.presheaf, M.isSheaf⟩
  choose U e hx he using fun x => hM.exists_isFrameOn_monoidalV2 x
  refine FM.eq_of_locally_eq' U ⊤ (fun x => homOfLE le_top) (fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩) s 0 fun x => ?_
  obtain ⟨a, ha⟩ := (he x le_rfl le_rfl).2 (M.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op s)
  have hp := (he x).pullbackLocalSection_monoidalV2 p
  have inj := (hp (W := p ⁻¹ᵁ U x) le_rfl le_rfl).1
  have h1 : Scheme.Modules.pullbackLocalSection p (U := U x) (M.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op s) = 0 := by
    have := Scheme.Modules.map_homOfLE_pullbackLocalSection p (le_top : U x ≤ ⊤) s
    rw [← this]
    erw [h0]
    exact map_zero _
  have h2 : p.app (U x) a = 0 := by
    apply inj
    show p.app (U x) a • _ = (0 : Γ(Y, p ⁻¹ᵁ U x)) • _
    rw [zero_smul, Scheme.Modules.map_homOfLE_pullbackLocalSection p le_rfl (e x),
      ← Scheme.Modules.pullbackLocalSection_smul]
    have ha' : a • (M.presheaf.map (homOfLE (le_refl (U x))).op (e x)) = _ := ha
    rw [ha', h1]
  have h3 : a = 0 := by
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    have h4 : p ⁻¹ᵁ (Z.basicOpen a) = ⊥ := by
      rw [Scheme.preimage_basicOpen, h2, Scheme.basicOpen_zero]
    refine eq_bot_iff.2 fun z hz => ?_
    obtain ⟨y, rfl⟩ := p.surjective z
    exact (h4 ▸ (show y ∈ p ⁻¹ᵁ (Z.basicOpen a) from hz) : y ∈ (⊥ : Y.Opens))
  have h5 : a • (M.presheaf.map (homOfLE (le_refl (U x))).op (e x)) = _ := ha
  rw [h3, zero_smul] at h5
  exact h5.symm.trans (map_zero _).symm

theorem pullPos_holds : PullPos := by
  intro Ω _ _ _ g X X' φ ψ n L hn e1 e2 hL hPos k _ _ sk
  have hi := (isogOf_holds Ω g X' X ψ φ n hn e2).1
  obtain ⟨-, -, hs⟩ := hi
  have hGI : GeometricallyIntegral X.f := X.bundle.geometricallyIntegral
  have : IsIntegral (pullback X.f (spm sk)) :=
    hGI.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback X.f (spm sk))
  obtain ⟨v, hv⟩ := (RosatiCalculusLemmas.pos_iff X hL k sk).1 (hPos k sk)
  have hw : pullback.fst X'.f (spm sk) ≫ Hom.m ψ ≫ X.f = pullback.snd X'.f (spm sk) ≫ spm sk := by
    rw [Hom.over ψ]; exact pullback.condition
  let q : pullback X'.f (spm sk) ⟶ pullback X.f (spm sk) :=
    pullback.lift (pullback.fst X'.f (spm sk) ≫ Hom.m ψ) (pullback.snd X'.f (spm sk)) (by rw [Category.assoc]; exact hw)
  have hq : IsPullback q (pullback.fst X'.f (spm sk)) (pullback.fst X.f (spm sk)) (Hom.m ψ) := by
    have ho : IsPullback (q ≫ pullback.snd X.f (spm sk)) (pullback.fst X'.f (spm sk)) (spm sk) (Hom.m ψ ≫ X.f) := by
      rw [Hom.over ψ, pullback.lift_snd]
      exact (IsPullback.of_hasPullback X'.f (spm sk)).flip
    exact IsPullback.of_right ho (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback X.f (spm sk)).flip
  have : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) hq.flip hs
  have hm : q ≫ pullback.fst X.f (spm sk) = pullback.fst X'.f (spm sk) ≫ Hom.m ψ := pullback.lift_fst _ _ _
  let E : pb q (pb (pullback.fst X.f (spm sk)) L) ≅ pb (pullback.fst X'.f (spm sk)) (pb (Hom.m ψ) L) :=
    (Scheme.Modules.pullbackComp _ _).app L ≪≫ (Scheme.Modules.pullbackCongr hm).app L ≪≫
      ((Scheme.Modules.pullbackComp _ _).app L).symm
  refine (RosatiCalculusLemmas.pos_iff X' (hL.pullback _) k sk).2 (RosatiCalculusLemmas.ex_iso E (RosatiCalculusLemmas.exists_unit_hom _
    (Scheme.Modules.pullbackLocalSection q ((v.app ⊤) (1 : Γ(pullback X.f (spm sk), ⊤)))) fun h => ?_))
  exact RosatiCalculusLemmas.app_top_one_ne_zero v hv (sec_zero q (hL.pullback _) _ h)

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {Ω : Type} [Field Ω] {g : ℕ} {X : AbS Ω g}

def e1 (X : AbS Ω g) : X.P Ω →+ X.Pt (𝟙 (Sp Ω)) :=
  Pt.res X (𝟙 _) (by rw [Category.id_comp, RosatiCalculusLemmas.specMap_algebraMap_eq_id₂])
theorem e1_val (x : X.P Ω) : (e1 X x).1 = x.1 := Category.id_comp _

def cpt {B T : SmallScheme₄} {gB : B ⟶ Sp Ω} {t : T ⟶ Sp Ω} (iB : SchemeHomOver gB X.f) (a : SchemeHomOver t gB) : X.Pt t :=
  schemeHomOverComp a iB

variable [IsAlgClosed Ω] [CharZero Ω]

theorem sub_scheme (H : AddSubgroup (X.P Ω)) (N : ℕ) (hN : 0 < N) (hH : ∀ x ∈ H, N • x = 0) :
    ∃ (B : SmallScheme₄) (gB : B ⟶ Sp Ω) (ι : B ⟶ X.A), IsReduced B ∧ IsFinite gB ∧ IsClosedImmersion ι ∧ ι ≫ X.f = gB ∧
      (∀ x : X.P Ω, x ∈ H ↔ ∃ e : Sp Ω ⟶ B, e ≫ ι = x.1) ∧
      (∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω), ∃ e : T ⟶ B, e ≫ ι = (0 : X.Pt t).1) ∧
      (∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x y : X.Pt t), (∃ e : T ⟶ B, e ≫ ι = x.1) → (∃ e : T ⟶ B, e ≫ ι = y.1) →
        ∃ e : T ⟶ B, e ≫ ι = (x + y).1) ∧
      ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : X.Pt t), (∃ e : T ⟶ B, e ≫ ι = x.1) → ∃ e : T ⟶ B, e ≫ ι = (-x).1 := by
  have := X.bundle.proper
  have hZ : (e1 X '' (H : Set (X.P Ω))).Finite :=
    ((RosatiCalculusLemmas.fin_tors (X := X) N hN).subset fun x hx => hH x hx).image _
  obtain ⟨B, gB, LB, iB, hred, hfin, hcl, hmul, eB, heB⟩ :=
    X.L.exists_isReduced_isFinite_isClosedImmersion_forall_iff_mem_of_finite_of_isAlgClosed X.f
      (e1 X '' (H : Set (X.P Ω))) hZ ⟨0, H.zero_mem, map_zero (e1 X)⟩
      (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, H.add_mem ha hb, map_add (e1 X) a b⟩)
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, H.neg_mem ha, map_neg (e1 X) a⟩)
  have hone : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω), @Eq (X.Pt t) (schemeHomOverComp (LB.one t) iB) 0 := fun t => by
    have h := hmul t (LB.one t) (LB.one t)
    rw [LB.one_mul] at h
    have h' : cpt iB (LB.one t) = cpt iB (LB.one t) + cpt iB (LB.one t) := h
    exact left_eq_add.1 h'
  refine ⟨B, gB, iB.1, hred, hfin, hcl, iB.2, fun x => ⟨fun hx => ?_, ?_⟩, fun t => ⟨(LB.one t).1, ?_⟩,
    ?_, ?_⟩
  · refine ⟨(eB.symm ⟨e1 X x, x, hx, rfl⟩).1, ?_⟩
    have := heB (eB.symm ⟨e1 X x, x, hx, rfl⟩)
    rw [Equiv.apply_symm_apply] at this
    exact (congrArg Subtype.val this).symm.trans (e1_val x)
  · rintro ⟨e, he⟩
    have hy : e ≫ gB = 𝟙 _ := by
      rw [← iB.2, ← Category.assoc, he, x.2, RosatiCalculusLemmas.specMap_algebraMap_eq_id₂]
    obtain ⟨h, hh, h1⟩ := (eB ⟨e, hy⟩).2
    have h2 := heB ⟨e, hy⟩
    rw [← h1] at h2
    have h3 : h = x := Subtype.ext ((e1_val h).symm.trans ((congrArg Subtype.val h2).trans he))
    exact h3 ▸ hh
  · exact congrArg Subtype.val (hone t)
  · rintro T t x y ⟨a, ha⟩ ⟨b, hb⟩
    have oa : a ≫ gB = t := by rw [← iB.2, ← Category.assoc, ha, x.2]
    have ob : b ≫ gB = t := by rw [← iB.2, ← Category.assoc, hb, y.2]
    refine ⟨(LB.mul t ⟨a, oa⟩ ⟨b, ob⟩).1, ?_⟩
    have h := hmul t ⟨a, oa⟩ ⟨b, ob⟩
    have e₁ : schemeHomOverComp (⟨a, oa⟩ : SchemeHomOver t gB) iB = x := Subtype.ext ha
    have e₂ : schemeHomOverComp (⟨b, ob⟩ : SchemeHomOver t gB) iB = y := Subtype.ext hb
    rw [e₁, e₂] at h
    exact congrArg Subtype.val h
  · rintro T t x ⟨a, ha⟩
    have oa : a ≫ gB = t := by rw [← iB.2, ← Category.assoc, ha, x.2]
    refine ⟨(LB.inv t ⟨a, oa⟩).1, ?_⟩
    have h := hmul t (LB.inv t ⟨a, oa⟩) ⟨a, oa⟩
    have e₁ : schemeHomOverComp (⟨a, oa⟩ : SchemeHomOver t gB) iB = x := Subtype.ext ha
    rw [e₁, LB.inv_mul_cancel, hone] at h
    have h' : cpt iB (LB.inv t ⟨a, oa⟩) + x = 0 := h.symm
    have h'' : cpt iB (LB.inv t ⟨a, oa⟩) = -x := eq_neg_of_add_eq_zero_left h'
    exact congrArg Subtype.val h''

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization
variable {Ω : Type} [Field Ω] {g : ℕ} {X : AbS Ω g} [IsAlgClosed Ω] [CharZero Ω]

omit [CharZero Ω] in
theorem kill_of_reduced {B : SmallScheme₄} {ι : B ⟶ X.A} [IsReduced B] [IsFinite (ι ≫ X.f)]
    (H : AddSubgroup (X.P Ω)) (hH : ∀ x : X.P Ω, x ∈ H ↔ ∃ e : Sp Ω ⟶ B, e ≫ ι = x.1) {g'' : ℕ} {Y : AbS Ω g''}
    (χ : Hom X Y) (hχ : ∀ x ∈ H, Hom.app χ (spm (algebraMap Ω Ω)) x = 0) {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : X.Pt t)
    (e : T ⟶ B) (he : e ≫ ι = x.1) : Hom.app χ t x = 0 := by
  have := Y.bundle.proper
  have hJ : ι ≫ Hom.m χ = (ι ≫ X.f) ≫ Cl.e0 Y := by
    have h := SchemeHomOver.ext_of_forall_point_of_isReduced_of_isAlgClosed Ω (gX := ι ≫ X.f) (gY := Y.f)
      ⟨ι ≫ Hom.m χ, by rw [Category.assoc, Hom.over χ]⟩
      ⟨(ι ≫ X.f) ≫ Cl.e0 Y, by rw [Category.assoc, Cl.e0_f, Category.comp_id]⟩ fun y => ?_
    · exact congrArg Subtype.val h
    · have hy : y.1 ≫ ι ≫ X.f = spm (algebraMap Ω Ω) := by rw [y.2, RosatiCalculusLemmas.specMap_algebraMap_eq_id₂]
      have h1 := hχ ⟨y.1 ≫ ι, by rw [Category.assoc]; exact hy⟩ ((hH _).2 ⟨y.1, rfl⟩)
      have h2 : (y.1 ≫ ι) ≫ Hom.m χ = spm (algebraMap Ω Ω) ≫ Cl.e0 Y :=
        (congrArg Subtype.val h1).trans (Cl.zero_val Y _)
      rw [RosatiCalculusLemmas.specMap_algebraMap_eq_id₂, Category.id_comp] at h2
      show y.1 ≫ ι ≫ Hom.m χ = y.1 ≫ (ι ≫ X.f) ≫ Cl.e0 Y
      rw [← Category.assoc y.1 (ι ≫ X.f), y.2, Category.id_comp, ← Category.assoc]
      exact h2
  apply Subtype.ext
  rw [Cl.zero_val]
  show x.1 ≫ Hom.m χ = _
  rw [← he, Category.assoc, hJ, ← Category.assoc, ← Category.assoc, he, x.2]

theorem quot_core (H : AddSubgroup (X.P Ω)) (N : ℕ) (hN : 0 < N) (hH : ∀ x ∈ H, N • x = 0) :
    ∃ (X' : AbS Ω g) (φ : Hom X X'), IsIsog φ ∧ Function.Surjective (Hom.app φ (spm (algebraMap Ω Ω))) ∧
      (∀ x : X.P Ω, Hom.app φ (spm (algebraMap Ω Ω)) x = 0 ↔ x ∈ H) ∧
      ∀ {g'' : ℕ} (Y : AbS Ω g'') (χ : Hom X Y), (∀ x ∈ H, Hom.app χ (spm (algebraMap Ω Ω)) x = 0) →
        ∀ (T : Type) [CommRing T] [Algebra Ω T] (x : X.P T), Hom.app φ _ x = 0 → Hom.app χ _ x = 0 := by
  obtain ⟨B, gB, ι, hred, hfin, hcl, hι, hH', h0, hadd, hneg⟩ := sub_scheme H N hN hH
  subst hι
  have := X.bundle.proper
  have : LocallyOfFinitePresentation (ι ≫ X.f) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  obtain ⟨P, gP, LP, p, hg, w, hb, hc, hpf, hpfl, hplf, hps, hm, hk, -, -⟩ :=
    X.L.exists_quotient_abelianSchemePropertyBundle_of_finiteFlat_subgroup X.bundle (fun t x y => X.comm t x y)
      (X.L.forall_finset_exists_isAffineOpen_of_isAlgClosed X.bundle) ι (fun t => h0 t)
      (fun t x y a b => hadd t x y a b) (fun t x a => hneg t x a)
  let X' : AbS Ω g := ⟨P, gP, LP, fun t x y => hc t x y, hb, fun s =>
    (topologicalKrullDim_preimage_eq_of_isFinite_of_surjective X.f gP p hg s).trans (X.dim s)⟩
  let φ : Hom X X' := ⟨⟨p, hg⟩, fun t x y => hm t x y⟩
  have hk' : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (x : X.Pt t), Hom.app φ t x = 0 ↔ ∃ e : T ⟶ B, e ≫ ι = x.1 :=
    fun t x => hk t x
  refine ⟨X', φ, ⟨hpf, hpfl, hps⟩, fun y => ?_, fun x => (hk' _ x).trans (hH' x).symm, ?_⟩
  · obtain ⟨x0, hx⟩ := exists_comp_eq_of_surjective_of_locallyOfFiniteType_of_isAlgClosed p y.1
    exact ⟨⟨x0, by rw [← hg, ← Category.assoc, hx]; exact y.2⟩, Subtype.ext hx⟩
  · intro g'' Y χ hχ T _ _ x hx
    obtain ⟨e, he⟩ := (hk' _ x).1 hx
    exact kill_of_reduced H hH' χ hχ _ x e he

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.RiemannForm
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS RelativeGroupLaw Cl Lvc
open FermatProofs.S_AlgebraicGeometry_RiemannForm_isLevelPairingValue_of_isLevelPairingValue_pushPt_of_iso_pullback
variable {R : Type} [CommRing R] {g : ℕ}

def idP (X : AbS R g) : X.Pt X.f := ⟨𝟙 _, Category.id_comp _⟩
def cst (X : AbS R g) (x : X.Pt (𝟙 (Sp R))) : X.Pt X.f := Pt.res X X.f (Category.comp_id _) x
def tau (X : AbS R g) (x : X.Pt (𝟙 (Sp R))) : X.A ⟶ X.A := (idP X + cst X x).1
theorem tau_over (X : AbS R g) (x : X.Pt (𝟙 (Sp R))) : tau X x ≫ X.f = X.f := (idP X + cst X x).2
theorem smul_val (X : AbS R g) (m : ℕ) : (m • idP X).1 = X.L.schemeNsmul m := rfl
theorem res_identityPoint (X : AbS R g) {T : SmallScheme₄} {t : T ⟶ Sp R} (p : X.Pt t) :
    Pt.res X p.1 (by rw [p.2]) (idP X) = p := Subtype.ext (Category.comp_id _)
theorem tau_comp_nsmul (X : AbS R g) {x : X.Pt (𝟙 (Sp R))} {m : ℕ} (hx : m • x = 0) :
    tau X x ≫ X.L.schemeNsmul m = X.L.schemeNsmul m := by
  have h1 : tau X x ≫ X.L.schemeNsmul m = (Pt.res X (idP X + cst X x).1 (idP X + cst X x).2 (m • idP X)).1 := rfl
  rw [h1, map_nsmul, res_identityPoint, nsmul_add, ← smul_val]
  have : m • cst X x = 0 := by rw [cst, ← map_nsmul, hx, map_zero]
  rw [this, add_zero]

theorem pic_local [IsLocalRing R] (d : Pic (Sp R)) : d = 0 := by
  induction d using cl_ind with
  | h M hM =>
  obtain ⟨U, hU, ⟨e⟩⟩ := hM.exists_trivialization (IsLocalRing.closedPoint R)
  have hUt : U = ⊤ :=
    eq_top_iff.2 fun x _ => (IsLocalRing.specializes_closedPoint (R := R) x).mem_open U.2 hU
  subst hUt
  have h0 : pbc (⊤ : (Sp R).Opens).ι (cl M hM) = 0 := (cl_eq_zero (h := invertible_pullback _ hM)).2 ⟨e⟩
  have h1 := picPullback_comp (Scheme.topIso (Sp R)).inv (⊤ : (Sp R).Opens).ι (cl M hM)
  have h2 : (Scheme.topIso (Sp R)).inv ≫ (⊤ : (Sp R).Opens).ι = 𝟙 _ := (Scheme.topIso (Sp R)).inv_hom_id
  rwa [h0, map_zero, h2, picPullback_id, eq_comm] at h1

theorem nsmul_comp_tau (X : AbS R g) (m : ℕ) (y : X.Pt (𝟙 (Sp R))) :
    X.L.schemeNsmul m ≫ tau X y = (m • idP X + cst X y).1 := by
  have h1 : X.L.schemeNsmul m ≫ tau X y =
      (Pt.res X (m • idP X).1 (m • idP X).2 (idP X + cst X y)).1 := rfl
  have h2 : Pt.res X (m • idP X).1 (m • idP X).2 (cst X y) = cst X y := Subtype.ext (by
    show (m • idP X).1 ≫ X.f ≫ y.1 = X.f ≫ y.1
    rw [← Category.assoc, (m • idP X).2])
  rw [h1, map_add, res_identityPoint, h2]

theorem exists_beta [IsLocalRing R] (X : AbS R g) {M : X.A.Modules} (hM : Inv M) {m : ℕ}
    {y : X.Pt (𝟙 (Sp R))} (hy : m • y = 0) :
    Nonempty (pb (X.L.schemeNsmul m) (pb (tau X y) M) ≅ pb (X.L.schemeNsmul m) M) := by
  refine (cl_eq (h := invertible_pullback _ (invertible_pullback _ hM)) (h' := invertible_pullback _ hM)).1 ?_
  rw [cl_pullback₂ _ (invertible_pullback _ hM), cl_pullback₂ _ hM, cl_pullback₂ _ hM, picPullback_comp, nsmul_comp_tau]
  set c := cl M hM
  have hb : bil c (m • idP X) (cst X y) = 0 := by
    rw [bil_nsmul_left, ← bil_nsmul_right]
    have : m • cst X y = 0 := by rw [cst, ← map_nsmul, hy, map_zero]
    rw [this, bil_zero_right]
  have h1 : pbc (cst X y).1 c = 0 := by
    have : (cst X y).1 = X.f ≫ y.1 := rfl
    rw [this, ← picPullback_comp, pic_local (pbc y.1 c), map_zero]
  have h2 : pbc (0 : X.Pt X.f).1 c = 0 := by
    rw [zero_val, ← picPullback_comp, pic_local (pbc (e0 X) c), map_zero]
  unfold bil at hb
  rw [h1, h2, sub_zero, add_zero, sub_eq_zero] at hb
  rw [hb, ← smul_val]

section BC
variable {Ω : Type} [Field Ω] {φ : R →+* Ω} {X : AbS R g} {X' : AbS Ω g} {gA : X'.A ⟶ X.A}
theorem nsmul_square (hb : IsBC φ X X' gA) (m : ℕ) :
    X'.L.schemeNsmul m ≫ gA = gA ≫ X.L.schemeNsmul m := by
  have h0 : gA ≫ X.f = X'.f ≫ spm φ := hb.pb.w
  have h1 : push hb X'.f (idP X') = Pt.res X gA h0 (idP X) :=
    Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h2 : push hb X'.f (m • idP X') = Pt.res X gA h0 (m • idP X) := by rw [map_nsmul, map_nsmul, h1]
  exact congrArg Subtype.val h2

theorem translation_square (hb : IsBC φ X X' gA) (x : X.Pt (𝟙 (Sp R))) (x' : X'.P Ω)
    (h : x'.1 ≫ gA = spm φ ≫ x.1) :
    translation X'.f X'.L x' ≫ gA = gA ≫ tau X x := by
  have h0 : gA ≫ X.f = X'.f ≫ spm φ := hb.pb.w
  have h1 : push hb X'.f (idP X') = Pt.res X gA h0 (idP X) :=
    Subtype.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  let cx : X'.Pt X'.f := ⟨X'.f ≫ x'.1, by
    rw [Category.assoc, x'.2]; exact (Category.comp_id _).trans
      ((congrArg (X'.f ≫ ·) (specMap_algebraMap_self)).trans (Category.comp_id _)).symm ▸ rfl⟩
  have h2 : push hb X'.f cx = Pt.res X gA h0 (cst X x) := Subtype.ext (by
    show (X'.f ≫ x'.1) ≫ gA = gA ≫ X.f ≫ x.1
    rw [Category.assoc, h, ← Category.assoc gA, h0, Category.assoc])
  have h3 : translation X'.f X'.L x' = (idP X' + cx).1 := rfl
  have h4 : gA ≫ tau X x = (Pt.res X gA h0 (idP X + cst X x)).1 := rfl
  rw [h3, h4, map_add, ← h1, ← h2, ← map_add]
  rfl
end BC
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry.RiemannForm
open scoped MonoidalCategory
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS RelativeGroupLaw Cl Lvc
open FermatProofs.S_AlgebraicGeometry_RiemannForm_isLevelPairingValue_of_isLevelPairingValue_pushPt_of_iso_pullback
open FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isConstScalar
variable {R : Type} [CommRing R] {g : ℕ}

theorem alg_self (Ω : Type) [Field Ω] : spm (algebraMap Ω Ω) = 𝟙 _ := specMap_algebraMap_self

theorem exists_sig_scalar [IsLocalRing R] (X : AbS R g) {M : X.A.Modules} (hM : Inv M) {m : ℕ}
    {x y : X.Pt (𝟙 (Sp R))} (hx : m • x = 0) (hy : m • y = 0) :
    ∃ (β : pb (X.L.schemeNsmul m) (pb (tau X y) M) ≅ pb (X.L.schemeNsmul m) M) (r : Γ(X.A, ⊤)),
      (LevelAdjoint29.sig (tau_comp_nsmul X hx) β).hom = ConstPullback.homothety _ r := by
  obtain ⟨β⟩ := exists_beta X hM hy
  obtain ⟨r, hr⟩ := ConstScalarEndomorphism.exists_forall_app_eq_smul _ (invertible_pullback (X.L.schemeNsmul m) hM)
    (LevelAdjoint29.sig (tau_comp_nsmul X hx) β).hom
  exact ⟨β, r, Scheme.Modules.hom_ext _ _ fun U => by ext s; exact hr U s⟩

def cOf (X : AbS R g) (r : Γ(X.A, ⊤)) : R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((e0 X).appTop r)

section BC
variable {Ω : Type} [Field Ω] {φ : R →+* Ω} {X : AbS R g} {X' : AbS Ω g} {gA : X'.A ⟶ X.A}

theorem zeroSection_baseChange (hb : IsBC φ X X' gA) : e0 X' ≫ gA = spm φ ≫ e0 X := by
  have h := congrArg Subtype.val (map_zero (push hb (𝟙 _)))
  rw [push_val, zero_val, zero_val] at h
  simpa only [Category.id_comp] using h

theorem appTop_eq_const_of_baseChange (hb : IsBC φ X X' gA) (r : Γ(X.A, ⊤)) :
    gA.appTop r = X'.f.appTop ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv (φ (cOf X r))) := by
  set r' := gA.appTop r with hr'
  obtain ⟨c', hc', -⟩ := existsUnique_isConstScalar Ω X'.f X'.bundle _ (inv_unit X'.A)
    (ConstPullback.homothety (𝟙_ X'.A.Modules) r')
  have h1 := hc' ⊤ (ConstScalarEndomorphism.toU ⊤ 1)
  have hres : ∀ b : Γ(X'.A, ⊤), X'.A.presheaf.map (homOfLE (le_top (a := (⊤ : X'.A.Opens)))).op b = b := fun b => by
    have : (homOfLE (le_top (a := (⊤ : X'.A.Opens)))).op = 𝟙 _ := rfl
    rw [this]; simp
  have h2 : r' = X'.f.appTop ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv c') := by
    rw [ConstPullback.homothety_app] at h1
    have h1' := congrArg (ConstScalarEndomorphism.ofU ⊤) h1
    change ConstPullback.res' r' ⊤ * 1 = X'.A.presheaf.map (homOfLE (le_top (a := (⊤ : X'.A.Opens)))).op
      (X'.f.appTop ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv c')) * 1 at h1'
    rw [_root_.mul_one, _root_.mul_one, hres, ConstPullback.res', hres] at h1'
    exact h1'
  have h3 : (e0 X').appTop r' = (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv c' := by
    rw [h2]
    change (X'.f.appTop ≫ (e0 X').appTop) _ = _
    rw [← Scheme.Hom.comp_appTop, e0_f]
    simp
  have h4 : (e0 X').appTop r' = (Scheme.ΓSpecIso (CommRingCat.of Ω)).inv (φ (cOf X r)) := by
    change (gA.appTop ≫ (e0 X').appTop) r = _
    rw [← Scheme.Hom.comp_appTop, zeroSection_baseChange hb, Scheme.Hom.comp_appTop]
    have e1 : (e0 X).appTop r = (Scheme.ΓSpecIso (CommRingCat.of R)).inv (cOf X r) := by simp [cOf]
    have e2 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) (cOf X r)
    change (spm φ).appTop ((e0 X).appTop r) = _
    rw [e1]
    exact e2.symm
  have h5 : c' = φ (cOf X r) := by
    have := congrArg (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom (h3.symm.trans h4)
    simpa using this
  rw [← h5]; exact h2

theorem nsmul_eq_zero_of_baseChange₃ (hb : IsBC φ X X' gA) {x : X.Pt (𝟙 (Sp R))} {x' : X'.P Ω}
    (h : x'.1 ≫ gA = spm φ ≫ x.1) {m : ℕ} (hx : m • x = 0) : m • x' = 0 := by
  have e : push hb _ x' = Pt.res X (spm (algebraMap Ω Ω) ≫ spm φ) (Category.comp_id _) x :=
    Subtype.ext (by
      show x'.1 ≫ gA = (spm (algebraMap Ω Ω) ≫ spm φ) ≫ x.1
      rw [h, alg_self, Category.id_comp])
  have e2 : push hb _ (m • x') = push hb _ (0 : X'.P Ω) := by
    rw [map_nsmul, e, ← map_nsmul, hx, map_zero, map_zero]
  exact Subtype.ext (hb.pb.hom_ext (congrArg Subtype.val e2) ((m • x').2.trans (0 : X'.P Ω).2.symm))
end BC

theorem weil_unit [IsLocalRing R] (X : AbS R g) {M : X.A.Modules} (hM : Inv M) {m : ℕ}
    {x y : X.Pt (𝟙 (Sp R))} (hx : m • x = 0) (hy : m • y = 0) :
    ∃ c : R, ∀ (Ω : Type) [Field Ω] (φ : R →+* Ω) (X' : AbS Ω g) (gA : X'.A ⟶ X.A),
      IsBC φ X X' gA → ∀ (M' : X'.A.Modules), Nonempty (pb gA M ≅ M') → ∀ x' y' : X'.P Ω,
      x'.1 ≫ gA = spm φ ≫ x.1 → y'.1 ≫ gA = spm φ ≫ y.1 → W X' M' m x' y' (φ c) := by
  obtain ⟨β, r, hσ⟩ := exists_sig_scalar X hM hx hy
  refine ⟨cOf X r, fun Ω _ φ X' gA hb M' ⟨e⟩ x' y' h1 h2 => ?_⟩
  have hx' := nsmul_eq_zero_of_baseChange₃ hb h1 hx
  have hxP : translation X'.f X'.L x' ≫ X'.L.schemeNsmul m = X'.L.schemeNsmul m :=
    LevelPairingFunctoriality.Geom.hxA X'.L X'.comm m _ (tors hx')
  have sN := nsmul_square hb m
  have sP := translation_square hb x x' h1
  have sQ := translation_square hb y y' h2
  have h3 := LevelAdjoint29.sig_pullback_hom gA hxP (tau_comp_nsmul X hx) sN sP β
  have h4 : IsConstScalar X'.f ((Scheme.Modules.pullback gA).map (LevelAdjoint29.sig (tau_comp_nsmul X hx) β).hom)
      (φ (cOf X r)) := by
    rw [hσ, ConstPullback.pullback_map_homothety]
    intro U s
    rw [ConstPullback.homothety_app, appTop_eq_const_of_baseChange hb r]
    rfl
  have h5 := LevelPairingFunctoriality.Mod.isConstScalar_conj X'.f ((LevelPairingFunctoriality.Mod.sq sN).app M) h4
  have h6 : W X' (pb gA M) m x' y' (φ (cOf X r)) :=
    ⟨hxP, _, LevelAdjoint29.isConstScalar_sig_conj X'.f hxP _ ((LevelPairingFunctoriality.Mod.sq sQ).app M) (Iso.refl _)
      (h3 ▸ h5)⟩
  exact W.iso e.symm h6

theorem geom_pts (X : AbS R g) {M : X.A.Modules} (x y : X.Pt (𝟙 (Sp R))) {Ω : Type} [Field Ω] (φ : R →+* Ω) :
    ∃ (X' : AbS Ω g) (gA : X'.A ⟶ X.A) (x' y' : X'.P Ω), IsBC φ X X' gA ∧ Nonempty (pb gA M ≅ pb gA M) ∧
      x'.1 ≫ gA = spm φ ≫ x.1 ∧ y'.1 ≫ gA = spm φ ≫ y.1 := by
  obtain ⟨X', gA, hb⟩ := bcEx_holds R Ω φ g X
  have e : ∀ a : X.Pt (𝟙 (Sp R)), ∃ a' : X'.P Ω, a'.1 ≫ gA = spm φ ≫ a.1 := fun a => by
    obtain ⟨a', h⟩ := push_surj hb (spm (algebraMap Ω Ω))
      (Pt.res X (spm (algebraMap Ω Ω) ≫ spm φ) (Category.comp_id _) a)
    refine ⟨a', ?_⟩
    have := congrArg Subtype.val h
    rw [push_val] at this
    rw [this]
    show (spm (algebraMap Ω Ω) ≫ spm φ) ≫ a.1 = _
    rw [alg_self, Category.id_comp]
  obtain ⟨x', hx'⟩ := e x
  obtain ⟨y', hy'⟩ := e y
  exact ⟨X', gA, x', y', hb, ⟨Iso.refl _⟩, hx', hy'⟩

theorem weil_unit' [IsLocalRing R] (X : AbS R g) {M : X.A.Modules} (hM : Inv M) {m : ℕ}
    (hm : IsUnit (m : R)) {x y : X.Pt (𝟙 (Sp R))} (hx : m • x = 0) (hy : m • y = 0) :
    ∃ c : R, IsUnit c ∧ IsNilpotent (c ^ m - 1) ∧ ∀ (Ω : Type) [Field Ω] (φ : R →+* Ω) (X' : AbS Ω g)
      (gA : X'.A ⟶ X.A), IsBC φ X X' gA → ∀ (M' : X'.A.Modules), Nonempty (pb gA M ≅ M') → ∀ x' y' : X'.P Ω,
      x'.1 ≫ gA = spm φ ≫ x.1 → y'.1 ≫ gA = spm φ ≫ y.1 → W X' M' m x' y' (φ c) := by
  obtain ⟨c, hc⟩ := weil_unit X hM hx hy
  have hn : IsNilpotent (c ^ m - 1) := by
    refine mem_nilradical.1 ?_
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    haveI : p.IsPrime := hp
    let φ : R →+* AlgebraicClosure p.ResidueField :=
      (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)).comp (algebraMap R p.ResidueField)
    obtain ⟨X', gA, x', y', hb, he, h1, h2⟩ := geom_pts X (M := M) x y φ
    have hW := hc _ φ X' gA hb _ he x' y' h1 h2
    have hx' := nsmul_eq_zero_of_baseChange₃ hb h1 hx
    have hy' := nsmul_eq_zero_of_baseChange₃ hb h2 hy
    have hm' : (m : AlgebraicClosure p.ResidueField) ≠ 0 := by
      have := (hm.map φ).ne_zero
      simpa using this
    have hp1 := pow_eq_one_of_isLevelPairingValue _ X'.f X'.L X'.comm X'.bundle _ (invertible_pullback gA hM) m hm'
      (AlgPoints.ofPoint x') (AlgPoints.ofPoint y') (tors hx') (tors hy') _ hW
    have h0 : φ (c ^ m - 1) = 0 := by rw [map_sub, map_pow, hp1, map_one, sub_self]
    have h00 : algebraMap R p.ResidueField (c ^ m - 1) = 0 :=
      (algebraMap p.ResidueField (AlgebraicClosure p.ResidueField)).injective (by
        rw [map_zero]; exact h0)
    exact Ideal.algebraMap_residueField_eq_zero.1 h00
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hu : IsUnit c := by
    have : IsUnit (c ^ m) := by
      have := hn.isUnit_add_one
      simpa using this
    exact (isUnit_pow_iff hm0).1 this
  exact ⟨c, hu, hn, hc⟩
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
open scoped MonoidalCategory
open AlgebraicGeometry.RiemannForm
noncomputable section
namespace UnitaryShimuraModels.ShimuraModelAssembly
open AbS RelativeGroupLaw Cl Lvc
open FermatProofs.S_AlgebraicGeometry_RiemannForm_isLevelPairingValue_of_isLevelPairingValue_pushPt_of_iso_pullback
variable {k k' : Type} [Field k] [Field k'] {σ : k →+* k'} {g : ℕ} {X : AbS k g} {X' : AbS k' g} {gA : X'.A ⟶ X.A}

theorem isConstScalar_baseChange {A B : Scheme.{0}} (f : A ⟶ Sp k') (h : B ⟶ Sp k) (φ : A ⟶ B) (hφ : φ ≫ h = f ≫ spm σ)
    {M : B.Modules} {s : M ⟶ M} {c : k} (hs : IsConstScalar h s c) :
    IsConstScalar f ((Scheme.Modules.pullback φ).map s) (σ c) := by
  set r : Γ(B, ⊤) := h.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) with hr
  have hseq : s = ConstPullback.homothety M r := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext x
    exact hs U x
  have hgr : φ.appTop r = f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k')).inv (σ c)) := by
    change (h.appTop ≫ φ.appTop) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) = _
    rw [← Scheme.Hom.comp_appTop, hφ, Scheme.Hom.comp_appTop]
    have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom σ)) c)
    exact congrArg f.appTop this.symm
  rw [hseq, ConstPullback.pullback_map_homothety, hgr]
  intro U x
  exact ConstPullback.homothety_app _ _ U x

abbrev idP (X : AbS k g) : X.Pt X.f := (Hom.id X).1
theorem schemeNsmul_baseChange (hb : IsBC σ X X' gA) (n : ℕ) : X'.L.schemeNsmul n ≫ gA = gA ≫ X.L.schemeNsmul n := by
  have h2 : push hb X'.f (idP X') = Pt.res X gA hb.pb.w (idP X) := Subtype.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h1 : push hb X'.f (n • idP X') = Pt.res X gA hb.pb.w (n • idP X) := by
    rw [map_nsmul, map_nsmul, h2]
  exact congrArg Subtype.val h1
theorem translation_baseChange (hb : IsBC σ X X' gA) (x : X.P k) (x' : X'.P k') (hx : x'.1 ≫ gA = spm σ ≫ x.1) :
    translation X'.f X'.L x' ≫ gA = gA ≫ translation X.f X.L x := by
  let c' : X'.Pt X'.f := constPt X'.f x'
  let c : X.Pt X.f := constPt X.f x
  have h2 : push hb X'.f (idP X') = Pt.res X gA hb.pb.w (idP X) := Subtype.ext
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h3 : push hb X'.f c' = Pt.res X gA hb.pb.w c := Subtype.ext (by
    change (X'.f ≫ x'.1) ≫ gA = gA ≫ X.f ≫ x.1
    rw [Category.assoc, hx, ← Category.assoc gA, hb.pb.w, Category.assoc])
  have h1 : push hb X'.f (idP X' + c') = Pt.res X gA hb.pb.w (idP X + c) := by
    rw [map_add, map_add, h2, h3]
  exact congrArg Subtype.val h1
theorem W.bc (hb : IsBC σ X X' gA) {M : X.A.Modules} {n : ℕ} {x y : X.P k} {x' y' : X'.P k'}
    (hx : x'.1 ≫ gA = spm σ ≫ x.1) (hy : y'.1 ≫ gA = spm σ ≫ y.1) (hn : n • x' = 0) {c : k}
    (h : W X M n x y c) : W X' (pb gA M) n x' y' (σ c) := by
  have hxP : translation X'.f X'.L x' ≫ X'.L.schemeNsmul n = X'.L.schemeNsmul n :=
    LevelPairingFunctoriality.Geom.hxA X'.L X'.comm n _ (tors hn)
  have sN := schemeNsmul_baseChange hb n
  have sP := translation_baseChange hb x x' hx
  have sQ := translation_baseChange hb y y' hy
  obtain ⟨hB, β, h⟩ := h
  have h1 := LevelPairingFunctoriality.Mod.isConstScalar_conj X'.f ((LevelPairingFunctoriality.Mod.sq sN).app M)
    (isConstScalar_baseChange (σ := σ) X'.f X.f gA hb.pb.w (s := (LevelAdjoint29.sig hB β).hom) h)
  have h2 := LevelAdjoint29.sig_pullback_hom gA hxP hB sN sP β
  exact ⟨hxP, _, LevelAdjoint29.isConstScalar_sig_conj X'.f hxP _ ((LevelPairingFunctoriality.Mod.sq sQ).app M) (Iso.refl _)
    (h2 ▸ h1)⟩
end UnitaryShimuraModels.ShimuraModelAssembly
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.HeckeRelationCalculus
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem rel_K (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    (i : Lev D) (a : D.G) (p : InfiniteLevelPoint₂ D s) (haK : a ∈ i.K) (h : Rel a p p) : a = 1 := by
  obtain ⟨μ, hμ⟩ := Lvc.exists_twist p haK.1
  let p₁ : InfiniteLevelPoint₂ D s := { p with μ := μ }
  have h1 : Rel 1 p₁ p := by
    obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
    exact ⟨m, c, c', φ, hm, hc, hc', hφ, hL, fun y => by
      show Hom.app φ _ (μ.η (1 • y)) = _
      rw [one_smul, hμ]; exact hη y⟩
  obtain ⟨θ, ⟨hiso, -, hli⟩, hθ⟩ := rel_one_iso rig ic isog fac cc rc h1
  have hθ' : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y) := fun y => by
    have := hθ (a⁻¹ • y)
    rwa [show p₁.μ.η (a⁻¹ • y) = p.μ.η (a • a⁻¹ • y) from hμ _, smul_inv_smul] at this
  have hid := aut_id rc i a haK p θ hiso hli hθ'
  refine D.G_faith a fun y => ?_
  rw [← p.μ.ker, map_sub, sub_eq_zero]
  have e := hθ y
  rw [show p₁.μ.η y = p.μ.η (a • y) from hμ _] at e
  rw [← e]
  exact (Subtype.ext (by rw [Hom.app_val, hid, Category.comp_id]) : Hom.app θ _ (p.μ.η (a • y)) = _).symm

end UnitaryShimuraModels.HeckeRelationCalculus
namespace UnitaryShimuraModels
open HeckeRelationCalculus
theorem RelCalc_of (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) (ic : IsogCrit) :
    RelCalc := by
  intro k _ _ D Ω _ _ _ s
  exact ⟨rel_refl, fun δ δ' p p' p'' h1 h2 => rel_trans h1 h2, fun δ p p' h => rel_inv rig ic isog fac h,
    fun p p' h => rel_one_iso rig ic isog fac cc rc h,
    fun δ p p' m h hm hΛ => rel_rescale rig ic isog fac cc simConst_holds δ p p' m h hm hΛ,
    fun i a p ha h => rel_K rig ic isog fac cc rc i a p ha h⟩
theorem relCalc_holds (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) : RelCalc :=
  RelCalc_of rig isog fac cc rc isogCrit_holds
end UnitaryShimuraModels
end
end
