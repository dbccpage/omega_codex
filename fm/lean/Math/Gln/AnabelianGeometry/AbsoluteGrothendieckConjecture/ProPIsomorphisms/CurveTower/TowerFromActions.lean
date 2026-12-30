import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.TowerComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]

theorem genus_le_of_algHom {L : Type} [Field L] [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (f : M →ₐ[RatFunc (Qb p)] L) :
    FunctionFieldAdelesRiemannRoch.gen (Qb p) M ≤ FunctionFieldAdelesRiemannRoch.gen (Qb p) L := by
  let _ : Algebra M L := f.toRingHom.toAlgebra
  have : IsScalarTower (RatFunc (Qb p)) M L := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower (Qb p) M L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) L, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M,
      ← IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M L]
  have : FiniteDimensional M L := Module.Finite.of_restrictScalars_finite (RatFunc (Qb p)) M L
  exact (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ (Qb p) M L).1

theorem exists_finiteDimensional_genus_eq (T : Pre0 A) (f : M →ₐ[RatFunc (Qb p)] T.KK) (h : ∀ z : T.KK, z ∈ T.M ⊤ ↔ ∃ m : M, f m = z) :
    ∃ _ : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤), FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) = FunctionFieldAdelesRiemannRoch.gen (Qb p) M := by
  let f1 : M →ₐ[RatFunc (Qb p)] T.M ⊤ := f.codRestrict (T.M ⊤).toSubalgebra fun m => (h _).2 ⟨m, rfl⟩
  let e : M ≃ₐ[RatFunc (Qb p)] T.M ⊤ := AlgEquiv.ofBijective f1 ⟨f1.toRingHom.injective, fun z => by
    obtain ⟨m, hm⟩ := (h z).1 z.2
    exact ⟨m, Subtype.ext hm⟩⟩
  have : FiniteDimensional (RatFunc (Qb p)) (T.M ⊤) := e.toLinearEquiv.finiteDimensional
  exact ⟨this, le_antisymm (genus_le_of_algHom e.symm.toAlgHom) (genus_le_of_algHom e.toAlgHom)⟩

variable {K : Type} [Field K] [Algebra (RatFunc (Qb p)) K] [Algebra (Qb p) K]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) K] [Algebra M K] [IsScalarTower (RatFunc (Qb p)) M K]
  [IsScalarTower (Qb p) M K]

variable (M) in
structure compatibleActions (ac : X.F →* RingAut K) (r : A.G1 →* RingAut K) : Prop where
  comm : ∀ (σ : A.G1) (d : X.F), ac (A.ρ1 σ d) * r σ = r σ * ac d
  inj : Function.Injective ac
  opn : ∀ z : K, ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ N.Normal ∧ ∀ d ∈ N, ac d z = z
  fixedIff : ∀ z : K, (∀ d : X.F, ac d z = z) ↔ ∃ m : M, algebraMap M K m = z
  semi : ∀ (σ : A.G1) (c : Qb p), r σ (algebraMap (Qb p) K c) = algebraMap (Qb p) K ((σ : padicAbsGaloisGroup p) c)
  cont : ∀ z : K, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → r σ z = z

variable {ac : X.F →* RingAut K} {r : A.G1 →* RingAut K}

theorem compatibleActions_apply_algebraMap (h : compatibleActions M ac r) (d : X.F) (c : Qb p) : ac d (algebraMap (Qb p) K c) = algebraMap (Qb p) K c :=
  (h.fixedIff _).2 ⟨_, (IsScalarTower.algebraMap_apply (Qb p) M K c).symm⟩ d

def compatibleSemidirectAction (h : compatibleActions M ac r) : (⊤ : Subgroup (ArithSemidirectProduct₂ A)) →* RingAut K :=
  MonoidHom.mk' (fun e => ac (e : ArithSemidirectProduct₂ A).left * r (e : ArithSemidirectProduct₂ A).right) fun e e' => by
    rw [Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, map_mul, mul_assoc,
      ← mul_assoc (ac (A.ρ1 _ _)), h.comm]
    simp only [mul_assoc]

theorem compatibleSemidirectAction_apply (h : compatibleActions M ac r) (e : (⊤ : Subgroup (ArithSemidirectProduct₂ A))) (z : K) :
    compatibleSemidirectAction h e z = ac (e : ArithSemidirectProduct₂ A).left (r (e : ArithSemidirectProduct₂ A).right z) := rfl

theorem compatibleSemidirectAction_apply_of_right_eq_one (h : compatibleActions M ac r) (e : (⊤ : Subgroup (ArithSemidirectProduct₂ A))) (he : (e : ArithSemidirectProduct₂ A).right = 1) (z : K) :
    compatibleSemidirectAction h e z = ac (e : ArithSemidirectProduct₂ A).left z := by
  rw [compatibleSemidirectAction_apply, he, map_one]
  rfl

def compatibleActionsTower (h : compatibleActions M ac r) : Pre0 A where
  KK := K
  E := ⊤
  act := compatibleSemidirectAction h
  faith := (injective_iff_map_eq_one _).2 fun e he => by
    have h1 : (e : ArithSemidirectProduct₂ A).right = 1 := Subtype.ext (AlgEquiv.ext fun c => (algebraMap (Qb p) K).injective (by
      have := compatibleSemidirectAction_apply h e (algebraMap (Qb p) K c)
      rw [he, h.semi, compatibleActions_apply_algebraMap h] at this
      exact this.symm))
    have h2 : (e : ArithSemidirectProduct₂ A).left = 1 := h.inj (RingEquiv.ext fun z => by
      rw [← compatibleSemidirectAction_apply_of_right_eq_one h e h1, he, map_one])
    exact Subtype.ext (SemidirectProduct.ext h2 h1)
  semi := fun e c => by rw [compatibleSemidirectAction_apply, h.semi, compatibleActions_apply_algebraMap h]
  cont := fun z => by
    obtain ⟨N, h1, -, h2⟩ := h.opn z
    obtain ⟨U, h3, h4⟩ := h.cont z
    exact ⟨N, U, h1, h3, fun e h5 h6 => by rw [compatibleSemidirectAction_apply, h4 _ h6, h2 _ h5]⟩
  img := fun N _ => ⟨A.G1, A.G1_open, fun σ hσ => ⟨⟨SemidirectProduct.inr ⟨σ, hσ⟩, trivial⟩, N.one_mem, rfl⟩⟩
  D_closed := isClosed_univ
  fixX := fun e he q => by
    rw [compatibleSemidirectAction_apply_of_right_eq_one h e he]
    exact (h.fixedIff _).2 ⟨_, (IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M K q).symm⟩ _
  fin := by
    classical
    obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := M)
    refine ⟨B.image (algebraMap M K), fun z hz => ?_⟩
    obtain ⟨m, rfl⟩ := (h.fixedIff z).1 fun d =>
      (compatibleSemidirectAction_apply_of_right_eq_one h ⟨SemidirectProduct.inl d, trivial⟩ rfl z).symm.trans (hz _ rfl)
    rw [Finset.coe_image]
    exact Submodule.apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom (RatFunc (Qb p)) M K).toLinearMap
      (by rw [hB]; trivial)

theorem compatibleActionsTower_action (h : compatibleActions M ac r) (d : X.F) (z : K) : (compatibleActionsTower h).a d z = ac d z :=
  (ProPIsomorphismAssembly.tower_action_eq_act_inl (compatibleActionsTower h) (d := d) trivial z).trans (compatibleSemidirectAction_apply_of_right_eq_one h ⟨SemidirectProduct.inl d, trivial⟩ rfl z)

theorem compatibleActionsTower_moves_iff (h : compatibleActions M ac r) (d : X.F) (O O' : Place (Qb p) K) :
    (compatibleActionsTower h).MapsPlaceTo₃ d O O' ↔ ∀ z : K, z ∈ O.1 ↔ ac d z ∈ O'.1 :=
  (and_iff_right trivial).trans (forall_congr' fun z =>
    iff_of_eq (congrArg (fun w : K => (z ∈ O.1 ↔ w ∈ O'.1)) (compatibleActionsTower_action h d z)))

theorem mem_compatibleActionsTower_base_iff (h : compatibleActions M ac r) (z : K) : z ∈ (compatibleActionsTower h).M ⊤ ↔ ∃ m : M, algebraMap M K m = z :=
  Iff.trans (forall_congr' fun d => by
    rw [compatibleActionsTower_action h]
    exact ⟨fun e => e ⟨trivial, trivial⟩, fun e _ => e⟩) (h.fixedIff z)

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
