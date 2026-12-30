import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0 (Arith)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers (GaloisSemidirectProduct Pre0 SplitWeightOneHoms GaloisTheoryStatement closedSurfaceTowers_Gal closedSurfaceTowers_Pnt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers (Spn DimensionStatement closedSurfaceTowers_Dim)
open AbsoluteGrothendieck.ClosedSurfaceTowers (gV Ind)
open AbsoluteGrothendieck.CrossedProductTowers (LogFormPullbackAt)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.N (RamifiedPretower Pts1 DifferentialOfCharacter)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers.GA (towerAction_eq_act_of_inl_mem₂ splitGeometricRingAut_apply splitGeometricRingAut)
open AbsoluteGrothendieck.ClosedSurfaceTowers.RatioFieldCharacters (fxI le_of_independent_combinations additiveOn_pow le_of_index_le)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.ClassExtension₂ (invariant_class_extends_to_zpowers_sup)
open AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.TowerRegularForms (weightOne_mem_congr differential_of_eqOn)
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : Arith X}

theorem pt_a0 (T : Pre0 A) {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0.a, dif_pos h]

section
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
variable {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) K] [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K]
  [IsScalarTower (Qb p) M K]

variable (M) in
structure pt_H (ac : X.F →* RingAut K) (r : A.G1 →* RingAut K) : Prop where
  comm : ∀ (σ : A.G1) (d : X.F), ac (A.ρ1 σ d) * r σ = r σ * ac d
  inj : Function.Injective ac
  opn : ∀ z : K, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ ∀ d ∈ N, ac d z = z
  fixedIffMemRange₂ : ∀ z : K, (∀ d : X.F, ac d z = z) ↔ ∃ m : M, algebraMap M K m = z
  semi : ∀ (σ : A.G1) (c : Qb p), r σ (algebraMap (Qb p) K c) = algebraMap (Qb p) K ((σ : padicAbsGaloisGroup p) c)
  cont : ∀ z : K, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → r σ z = z

variable {ac : X.F →* RingAut K} {r : A.G1 →* RingAut K}

theorem towerAction_algebraMap (h : pt_H M ac r) (d : X.F) (c : Qb p) : ac d (algebraMap (Qb p) K c) = algebraMap (Qb p) K c :=
  (h.fixedIffMemRange₂ _).2 ⟨_, (IsScalarTower.algebraMap_apply (Qb p) M K c).symm⟩ d

def pt_act (h : pt_H M ac r) : (⊤ : Subgroup (GaloisSemidirectProduct A)) →* RingAut K :=
  MonoidHom.mk' (fun e => ac (e : GaloisSemidirectProduct A).left * r (e : GaloisSemidirectProduct A).right) fun e e' => by
    rw [Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul, mul_assoc,
      ← mul_assoc (ac (A.ρ1 _ _)), h.comm]
    simp only [mul_assoc]

theorem pt_ap (h : pt_H M ac r) (e : (⊤ : Subgroup (GaloisSemidirectProduct A))) (z : K) :
    pt_act h e z = ac (e : GaloisSemidirectProduct A).left (r (e : GaloisSemidirectProduct A).right z) := rfl

theorem towerAction_apply_of_right_eq_one (h : pt_H M ac r) (e : (⊤ : Subgroup (GaloisSemidirectProduct A))) (he : (e : GaloisSemidirectProduct A).right = 1) (z : K) :
    pt_act h e z = ac (e : GaloisSemidirectProduct A).left z := by
  rw [pt_ap, he, map_one]
  rfl

def pt_T (h : pt_H M ac r) : Pre0 A where
  KK := K
  E := ⊤
  act := pt_act h
  faith := (injective_iff_map_eq_one _).2 fun e he => by
    have h1 : (e : GaloisSemidirectProduct A).right = 1 := Subtype.ext (AlgEquiv.ext fun c => (algebraMap (Qb p) K).injective (by
      have := pt_ap h e (algebraMap (Qb p) K c)
      rw [he, h.semi, towerAction_algebraMap h] at this
      exact this.symm))
    have h2 : (e : GaloisSemidirectProduct A).left = 1 := h.inj (RingEquiv.ext fun z => by
      rw [← towerAction_apply_of_right_eq_one h e h1, he, map_one])
    exact Subtype.ext (SemidirectProduct.ext h2 h1)
  semi := fun e c => by rw [pt_ap, h.semi, towerAction_algebraMap h]
  cont := fun z => by
    obtain ⟨N, h1, h2⟩ := h.opn z
    obtain ⟨U, h3, h4⟩ := h.cont z
    exact ⟨N, U, h1, h3, fun e h5 h6 => by rw [pt_ap, h4 _ h6, h2 _ h5]⟩
  img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ => ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e he q => by
    rw [towerAction_apply_of_right_eq_one h e he]
    exact (h.fixedIffMemRange₂ _).2 ⟨_, (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M K q).symm⟩ _
  fin := by
    classical
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := M)
    refine ⟨B.image (algebraMap M K), fun z hz => ?_⟩
    obtain ⟨m, rfl⟩ := (h.fixedIffMemRange₂ z).1 fun d =>
      (towerAction_apply_of_right_eq_one h ⟨SemidirectProduct.inl d, trivial⟩ rfl z).symm.trans (hz _ rfl)
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom (RatFunc (Qb p)) M K).toLinearMap
      (by rw [hB]; trivial)

theorem pt_a (h : pt_H M ac r) (d : X.F) (z : K) : (pt_T h).a d z = ac d z :=
  (pt_a0 (pt_T h) (d := d) trivial z).trans (towerAction_apply_of_right_eq_one h ⟨SemidirectProduct.inl d, trivial⟩ rfl z)

end

theorem tow_main : TOW p := by
  intro X A T r h
  obtain ⟨n, i1, i2, i3, -⟩ := T.curveCondition
  let : Algebra (RatFunc (Qb p)) T.KK :=
    ((algebraMap (fx (Qb p) T.af ⊤) T.KK).comp (algebraMap (RatFunc (Qb p)) (fx (Qb p) T.af ⊤))).toAlgebra
  have : IsScalarTower (RatFunc (Qb p)) (fx (Qb p) T.af ⊤) T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Qb p) (RatFunc (Qb p)) T.KK := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) (fx (Qb p) T.af ⊤) T.KK,
      IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (fx (Qb p) T.af ⊤)]
    rfl
  have hf := (ga_holds₂ (Qb p) X.F T).1 ⊤
  have H : pt_H (fx (Qb p) T.af ⊤) T.af r := ⟨fun σ d => RingEquiv.ext fun z => ((h.1 σ).2.1 d z).symm, T.inj,
    fun z => ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z, fun _ h => h⟩,
    fun z => ⟨fun h => ⟨⟨z, (hf z).2 fun d _ => h d⟩, rfl⟩, fun ⟨m, e⟩ d => e ▸ (hf m).1 m.2 d trivial⟩,
    fun σ => (h.1 σ).1, h.2⟩
  obtain ⟨S, hS⟩ := T.ram
  refine ⟨⟨pt_T H, S, fun O e he h1 hz => ?_⟩, AlgEquiv.refl, eq_top_iff.2 fun _ _ => trivial, fun d z => pt_a H d z⟩
  obtain ⟨O0, a1, f, a2⟩ := hS O (e : GaloisSemidirectProduct A).left (fun e0 => h1 (Subtype.ext (SemidirectProduct.ext e0 he)))
    fun z => by rw [← towerAction_apply_of_right_eq_one H e he]; exact hz z
  refine ⟨O0, a1, ⟨SemidirectProduct.inl f, trivial⟩, rfl, fun z => (a2 z).trans ?_⟩
  exact Iff.of_eq (congrArg (· ∈ O.1) (towerAction_apply_of_right_eq_one H ⟨SemidirectProduct.inl f, trivial⟩ rfl z).symm)
end ProPGrothendieck
