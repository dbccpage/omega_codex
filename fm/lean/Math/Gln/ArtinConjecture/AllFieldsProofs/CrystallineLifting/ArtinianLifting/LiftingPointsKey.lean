import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.Main
set_option autoImplicit false
noncomputable section
open IsLocalRing PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped TensorProduct

namespace ArtinAllFieldsProofs.ArtinianPointLifting
attribute [local instance] BreuilKisin.PointClosedness.padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem kisin_square_zero_lifting_holds : BreuilKisin.T.RectangularToSquare p := BreuilKisin.sq (BreuilKisin.rg p) (BreuilKisin.fn p)
theorem kiLoc : BreuilKisin.T.Loc p :=
  BreuilKisin.loc (BreuilKisin.rg p) (BreuilKisin.fn p) (BreuilKisin.tat p) (BreuilKisin.fPt p) (BreuilKisin.art (BreuilKisin.fn p) (BreuilKisin.iv' p))

theorem exists_artinian_lift_ringHom {E : LocalLiftingRing.Cf p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {ρb : Rep n (kl p)} {k : Fld}
    {P : Ideal Zb} {h : LocalLiftingRing.HodgeTateWeightFamily p} (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (L : LocalLiftingRing.Large E k P) (u : LocalLiftingRing.IsUniv E (AutomorphyLiftingStatement.loc k P) ρb R ρ)
    {B C : Type} [CommRing B] [Algebra E B] [IsLocalRing B] [IsArtinianRing B] [Module.Finite E B]
    [CommRing C] [Algebra E C] [IsLocalRing C] [IsArtinianRing C]
    (φ : B →ₐ[E] C) (hφ : Function.Surjective φ) (g₀ : R.R →+* C)
    (hg : ∀ o : LocalLiftingRing.OE E, g₀ (algebraMap _ R.R o) = algebraMap E C (LocalLiftingRing.A.oe E o))
    (hI : BreuilKisin.CrystallineQuotientIdeal R ρ k k P h ≤ RingHom.ker g₀) :
    ∃ f' : R.R →+* B, (∀ o : LocalLiftingRing.OE E, f' (algebraMap _ R.R o) = algebraMap E B (LocalLiftingRing.A.oe E o)) ∧
      (φ : B →+* C).comp f' = g₀ ∧ BreuilKisin.CrystallineQuotientIdeal R ρ k k P h ≤ RingHom.ker f' := by
  have nB : IsNilpotent (maximalIdeal B) := (isArtinianRing_iff_isNilpotent_maximalIdeal B).1 inferInstance
  have nC : IsNilpotent (maximalIdeal C) := (isArtinianRing_iff_isNilpotent_maximalIdeal C).1 inferInstance
  have : Module.Finite E (ResidueField B) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom E B (ResidueField B)).toLinearMap residue_surjective
  have : Algebra.IsAlgebraic E (ResidueField B) := Algebra.IsAlgebraic.of_finite E (ResidueField B)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have : Algebra.FormallyEtale E (ResidueField B) := Algebra.FormallyEtale.of_isSeparable E (ResidueField B)
  have : Algebra.FormallySmooth E (B ⧸ maximalIdeal B) :=
    (inferInstance : Algebra.FormallySmooth E (ResidueField B))
  let s : ResidueField B →ₐ[E] B :=
    Algebra.FormallySmooth.lift (maximalIdeal B) nB (AlgHom.id E (B ⧸ maximalIdeal B))
  have hs : ∀ a, residue B (s a) = a := fun a =>
    Algebra.FormallySmooth.mk_lift (maximalIdeal B) nB (AlgHom.id E (B ⧸ maximalIdeal B)) a
  let τ : ResidueField B →ₐ[E] Ql p := IsAlgClosed.lift
  let F : LocalLiftingRing.Cf p := IntermediateField.restrictScalars ℚ_[p] τ.fieldRange
  have le : E ≤ F := fun a ha => ⟨algebraMap E (ResidueField B) ⟨a, ha⟩, τ.commutes ⟨a, ha⟩⟩
  have fdF : FiniteDimensional ℚ_[p] F := by
    have h1 : Module.Finite E τ.fieldRange :=
      Module.Finite.equiv (AlgEquiv.ofInjectiveField τ).toLinearEquiv
    exact Module.Finite.trans (R := ℚ_[p]) E τ.fieldRange
  let e : ResidueField B ≃+* F := RingEquiv.ofBijective (τ.toRingHom.codRestrict F fun a => ⟨a, rfl⟩)
    ⟨fun a b hab => τ.injective (congrArg Subtype.val hab),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩
  have kφ : RingHom.ker (φ : B →+* C) ≤ RingHom.ker (residue B) := by
    rw [IsLocalRing.ker_residue]
    exact le_maximalIdeal (RingHom.ker_ne_top _)
  let πC : C →+* ResidueField B := RingHom.liftOfSurjective (φ : B →+* C) hφ ⟨residue B, kφ⟩
  have hπ : ∀ b, πC (φ b) = residue B b := fun b =>
    RingHom.liftOfRightInverse_comp_apply (φ : B →+* C) _ _ ⟨residue B, kφ⟩ b
  let χ : C →+* Ql p := τ.toRingHom.comp πC
  have χE : ∀ a : E, χ (algebraMap E C a) = (a : Ql p) := fun a => by
    change τ (πC (algebraMap E C a)) = _
    rw [← φ.commutes, hπ]
    exact τ.commutes a
  let x : R.R →ₐ[LocalLiftingRing.OE E] Ql p := ⟨χ.comp g₀, fun o => (congrArg χ (hg o)).trans (χE _)⟩
  let z : BreuilKisin.PointClosedness.FiniteExtensionPoint R := ⟨F, le, fdF,
    ⟨x.toRingHom.codRestrict (PadicHodge.OE F) fun r => ⟨⟨_, rfl⟩, LocalLiftingRing.pt_le R x r⟩,
      fun a => Subtype.ext (x.commutes _)⟩,
    AlgHom.ext fun a => Subtype.ext (x.commutes _)⟩
  let toF : PadicHodge.OE F →+* F :=
    { toFun := fun a => ⟨a.1, a.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let oB : PadicHodge.OE F →+* B := s.toRingHom.comp (e.symm.toRingHom.comp toF)
  have χo : ∀ a, χ (φ (oB a)) = (a : Ql p) := fun a => by
    change τ (πC (φ (s (e.symm (toF a))))) = _
    rw [hπ, hs]
    exact congrArg Subtype.val (e.apply_symm_apply (toF a))
  have oBE : ∀ a : PadicHodge.OE E, oB (PadicHodge.inc le a) = algebraMap E B ⟨a.1, a.2.1⟩ := fun a => by
    change s (e.symm (toF (PadicHodge.inc le a))) = _
    rw [← s.commutes]
    refine congrArg s (e.injective ?_)
    rw [e.apply_symm_apply]
    exact Subtype.ext (τ.commutes ⟨a.1, a.2.1⟩).symm
  letI : Algebra (PadicHodge.OE E) R.R := (BreuilKisin.PointClosedness.oR R).toRingHom.toAlgebra
  letI : Algebra (PadicHodge.OE E) (PadicHodge.OE F) := (PadicHodge.inc le).toRingHom.toAlgebra
  letI : Algebra (PadicHodge.OE E) C := ((φ : B →+* C).comp (oB.comp (PadicHodge.inc le).toRingHom)).toAlgebra
  have : IsScalarTower ℤ_[p] (PadicHodge.OE E) R.R :=
    .of_algebraMap_eq fun a => ((BreuilKisin.PointClosedness.oR R).commutes a).symm
  have : IsScalarTower ℤ_[p] (PadicHodge.OE E) (PadicHodge.OE F) :=
    .of_algebraMap_eq fun a => ((PadicHodge.inc le).commutes a).symm
  have : Module.Finite ℤ_[p] (PadicHodge.OE F) := (BreuilKisin.PointClosedness.ffO fdF).1
  have : Module.Finite (PadicHodge.OE E) (PadicHodge.OE F) := .of_restrictScalars_finite ℤ_[p] _ _
  let y : R.R ⊗[PadicHodge.OE E] PadicHodge.OE F →ₐ[PadicHodge.OE E] PadicHodge.OE F :=
    Algebra.TensorProduct.productMap ⟨z.x.toRingHom, fun a => DFunLike.congr_fun z.comp a⟩ (AlgHom.id _ _)
  let g : R.R ⊗[PadicHodge.OE E] PadicHodge.OE F →ₐ[PadicHodge.OE E] C :=
    Algebra.TensorProduct.productMap
      ⟨g₀, fun a => ((hg (BreuilKisin.PointClosedness.eO E a)).trans ((congrArg φ (oBE a)).trans (φ.commutes _)).symm : _)⟩
      ⟨(φ : B →+* C).comp oB, fun _ => rfl⟩
  have y1 : ∀ r, y (r ⊗ₜ 1) = z.x r := fun r => by simp [y]
  have y2 : ∀ a, y (1 ⊗ₜ a) = a := fun a => by simp [y]
  have g1 : ∀ r, g (r ⊗ₜ 1) = g₀ r := fun r => by simp [g]; rfl
  have g2 : ∀ a, g (1 ⊗ₜ a) = φ (oB a) := fun a => by simp [g]
  have key : ∀ a, χ (g a) = (y a : Ql p) := fun a => by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul r o =>
      have eq : r ⊗ₜ[PadicHodge.OE E] o = (r ⊗ₜ 1) * (1 ⊗ₜ o) := by simp
      rw [eq, map_mul, map_mul, map_mul, g1, g2, y1, y2, χo]
      rfl
    | add a b ha hb => simp [ha, hb]
  obtain ⟨N, hN⟩ := nC
  have : IsNoetherianRing (R.R ⊗[PadicHodge.OE E] PadicHodge.OE F) := .of_finite R.R _
  obtain ⟨f', ha, hb, hc⟩ := BreuilKisin.PointClosedness.key2 (A := R.R ⊗[PadicHodge.OE E] PadicHodge.OE F) PerfectRingCohomology.CrystallineLiftingDimension.cl' kisin_square_zero_lifting_holds kiLoc t fd L u le_rfl
    t.1 le_rfl t.1 z (Algebra.TensorProduct.includeRight.restrictScalars ℤ_[p]) (y.restrictScalars ℤ_[p])
    (IsScalarTower.toAlgHom ℤ_[p] R.R _) y2 (fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a) y1
    (fun r hr => Subtype.ext (show χ (g₀ r) = 0 by rw [RingHom.mem_ker.1 (hI hr), map_zero]))
    (φ : B →+* C) oB g.toRingHom (N := N)
    (by
      have h1 : RingHom.ker (y.restrictScalars ℤ_[p]).toRingHom ≤ (maximalIdeal C).comap g.toRingHom := fun a ha => by
        intro hu
        exact (hu.map χ).ne_zero (by
          change χ (g a) = 0
          rw [key]
          exact congrArg Subtype.val (show y a = 0 from ha))
      refine (Ideal.pow_right_mono h1 N).trans ((Ideal.le_comap_pow _ N).trans ?_)
      rw [hN, Ideal.zero_eq_bot, ← RingHom.ker_eq_comap_bot])
    (fun a ha => Subtype.ext (by
      change ((y a : PadicHodge.OE F) : Ql p) = 0
      rw [← key, show g a = 0 from ha, map_zero]))
    (fun r hr => (g1 r).trans (hI hr))
    (by simpa using (IsUnit.mk0 (p : E) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map (algebraMap E B))
    hφ
    (fun b hb => by
      obtain ⟨M, hM⟩ := nB
      refine ⟨M, ?_⟩
      have := Ideal.pow_mem_pow (le_maximalIdeal (RingHom.ker_ne_top (φ : B →+* C)) hb) M
      rwa [hM] at this)
    (fun a => (g2 a).symm)
  refine ⟨f', fun o => ?_, RingHom.ext fun r => (ha r).trans (g1 r), hc⟩
  exact (hb ((BreuilKisin.PointClosedness.eO E).symm o)).trans (oBE _)

end ArtinAllFieldsProofs.ArtinianPointLifting
