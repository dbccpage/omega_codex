import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.CurveTower.TowerFromActions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Defs

namespace AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers (ArithSemidirectProductAtEveryPrime Pre0AtEveryPrime PreAtEveryPrime)
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem tower_a_eq_act_atEveryPrime (T : Pre0AtEveryPrime A) {d : X.F} (h : SemidirectProduct.inl d ∈ T.E) (z : T.KK) :
    T.a d z = T.act ⟨_, h⟩ z := by
  simp only [Pre0AtEveryPrime.a, dif_pos h]

theorem genus_fixedField_eq_atEveryPrime (T : Pre0AtEveryPrime A) (f : M →ₐ[RatFunc (Qb p)] T.KK) (h : ∀ z : T.KK, z ∈ T.M ⊤ ↔ ∃ m : M, f m = z) :
    ∃ _ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤), FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) = FunctionFieldAdelesRiemannRoch.gen (Qb p) M := by
  let f1 : M →ₐ[RatFunc (Qb p)] T.M ⊤ := f.codRestrict (T.M ⊤).toSubalgebra fun m => (h _).2 ⟨m, rfl⟩
  let e : M ≃ₐ[RatFunc (Qb p)] T.M ⊤ := AlgEquiv.ofBijective f1 ⟨f1.toRingHom.injective, fun z => by
    obtain ⟨m, hm⟩ := (h z).1 z.2
    exact ⟨m, Subtype.ext hm⟩⟩
  have : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := e.toLinearEquiv.finiteDimensional
  exact ⟨this, le_antisymm (ProPCurveIsomorphisms.CurveTower.genus_le_of_algHom e.symm.toAlgHom) (ProPCurveIsomorphisms.CurveTower.genus_le_of_algHom e.toAlgHom)⟩
variable {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) K] [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K]
  [IsScalarTower (Qb p) M K]

variable (M) in
structure CompatibleFieldActionsAtEveryPrime (ac : X.F →* RingAut K) (r : A.G1 →* RingAut K) : Prop where
  comm : ∀ (σ : A.G1) (d : X.F), ac (A.ρ1 σ d) * r σ = r σ * ac d
  inj : Function.Injective ac
  opn : ∀ z : K, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N.Normal ∧ ∀ d ∈ N, ac d z = z
  invariantIffMemRange : ∀ z : K, (∀ d : X.F, ac d z = z) ↔ ∃ m : M, algebraMap M K m = z
  semi : ∀ (σ : A.G1) (c : Qb p), r σ (algebraMap (Qb p) K c) = algebraMap (Qb p) K ((σ : padicAbsGaloisGroup p) c)
  cont : ∀ z : K, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → r σ z = z
variable {ac : X.F →* RingAut K} {r : A.G1 →* RingAut K}

theorem action_algebraMap_const_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) (d : X.F) (c : Qb p) : ac d (algebraMap (Qb p) K c) = algebraMap (Qb p) K c :=
  (h.invariantIffMemRange _).2 ⟨_, (IsScalarTower.algebraMap_apply (Qb p) M K c).symm⟩ d

def semidirectAction₄AtEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) : (⊤ : Subgroup (ArithSemidirectProductAtEveryPrime A)) →* RingAut K :=
  MonoidHom.mk' (fun e => ac (e : ArithSemidirectProductAtEveryPrime A).left * r (e : ArithSemidirectProductAtEveryPrime A).right) fun e e' => by
    rw [Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul, mul_assoc,
      ← mul_assoc (ac (A.ρ1 _ _)), h.comm]
    simp only [mul_assoc]

theorem semidirectAction_apply₂_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) (e : (⊤ : Subgroup (ArithSemidirectProductAtEveryPrime A))) (z : K) :
    semidirectAction₄AtEveryPrime h e z = ac (e : ArithSemidirectProductAtEveryPrime A).left (r (e : ArithSemidirectProductAtEveryPrime A).right z) := rfl

theorem semidirectAction_apply_of_right_eq_one_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) (e : (⊤ : Subgroup (ArithSemidirectProductAtEveryPrime A))) (he : (e : ArithSemidirectProductAtEveryPrime A).right = 1) (z : K) :
    semidirectAction₄AtEveryPrime h e z = ac (e : ArithSemidirectProductAtEveryPrime A).left z := by
  rw [semidirectAction_apply₂_atEveryPrime, he, map_one]
  rfl

def cusp_eigen_or_tower_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) : Pre0AtEveryPrime A where
  KK := K
  E := ⊤
  act := semidirectAction₄AtEveryPrime h
  faith := (injective_iff_map_eq_one _).2 fun e he => by
    have h1 : (e : ArithSemidirectProductAtEveryPrime A).right = 1 := Subtype.ext (AlgEquiv.ext fun c => (algebraMap (Qb p) K).injective (by
      have := semidirectAction_apply₂_atEveryPrime h e (algebraMap (Qb p) K c)
      rw [he, h.semi, action_algebraMap_const_atEveryPrime h] at this
      exact this.symm))
    have h2 : (e : ArithSemidirectProductAtEveryPrime A).left = 1 := h.inj (RingEquiv.ext fun z => by
      rw [← semidirectAction_apply_of_right_eq_one_atEveryPrime h e h1, he, map_one])
    exact Subtype.ext (SemidirectProduct.ext h2 h1)
  semi := fun e c => by rw [semidirectAction_apply₂_atEveryPrime, h.semi, action_algebraMap_const_atEveryPrime h]
  cont := fun z => by
    obtain ⟨N, h1, -, h2⟩ := h.opn z
    obtain ⟨U, h3, h4⟩ := h.cont z
    exact ⟨N, U, h1, h3, fun e h5 h6 => by rw [semidirectAction_apply₂_atEveryPrime, h4 _ h6, h2 _ h5]⟩
  img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ => ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e he q => by
    rw [semidirectAction_apply_of_right_eq_one_atEveryPrime h e he]
    exact (h.invariantIffMemRange _).2 ⟨_, (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M K q).symm⟩ _
  fin := by
    classical
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := M)
    refine ⟨B.image (algebraMap M K), fun z hz => ?_⟩
    obtain ⟨m, rfl⟩ := (h.invariantIffMemRange z).1 fun d =>
      (semidirectAction_apply_of_right_eq_one_atEveryPrime h ⟨SemidirectProduct.inl d, trivial⟩ rfl z).symm.trans (hz _ rfl)
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom (RatFunc (Qb p)) M K).toLinearMap
      (by rw [hB]; trivial)

theorem towerOfActions_a_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) (d : X.F) (z : K) : (cusp_eigen_or_tower_atEveryPrime h).a d z = ac d z :=
  (tower_a_eq_act_atEveryPrime (cusp_eigen_or_tower_atEveryPrime h) (d := d) trivial z).trans (semidirectAction_apply_of_right_eq_one_atEveryPrime h ⟨SemidirectProduct.inl d, trivial⟩ rfl z)

theorem mem_towerOfActions_M_top_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r) (z : K) : z ∈ (cusp_eigen_or_tower_atEveryPrime h).M ⊤ ↔ ∃ m : M, algebraMap M K m = z :=
  Iff.trans (forall_congr' fun d => by
    rw [towerOfActions_a_atEveryPrime h]
    exact ⟨fun e => e ⟨trivial, trivial⟩, fun e _ => e⟩) (h.invariantIffMemRange z)

theorem eq_one_of_semidirectAction_fixes_place_atEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r)
    (hP : ∀ (O : Place (Qb p) K) (d : X.F), (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) → d = 1)
    (O : Place (Qb p) K) (e : (⊤ : Subgroup (ArithSemidirectProductAtEveryPrime A))) (he : (e : ArithSemidirectProductAtEveryPrime A).right = 1)
    (hz : ∀ z : K, z ∈ O.1 ↔ semidirectAction₄AtEveryPrime h e z ∈ O.1) : e = 1 :=
  Subtype.ext (SemidirectProduct.ext (hP O _ fun z => by rw [← semidirectAction_apply_of_right_eq_one_atEveryPrime h e he]; exact hz z) he)

def unramifiedTowerOfActionsAtEveryPrime (h : CompatibleFieldActionsAtEveryPrime M ac r)
    (hP : ∀ (O : Place (Qb p) K) (d : X.F), (∀ z : K, z ∈ O.1 ↔ ac d z ∈ O.1) → d = 1) : PreAtEveryPrime A where
  toPre0AtEveryPrime := cusp_eigen_or_tower_atEveryPrime h
  ram := ⟨∅, fun O e he h1 hz => (h1 (eq_one_of_semidirectAction_fixes_place_atEveryPrime h hP O e he hz)).elim⟩
  cusp := fun O e he hz => eq_one_of_semidirectAction_fixes_place_atEveryPrime h hP O e he hz

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.CurveTowerFromActions
