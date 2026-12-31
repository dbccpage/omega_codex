import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.Character
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.LevelPart
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.Main
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.TwistedAction
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.GlobalConjugation
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedActionLargeLevel
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

theorem eps_hom {lam : RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {O : Subring (Ql B.p)} (Lt : Submodule O (AmbientWeightTensorSpace W)) {U : Type} [Monoid U]
    (act : U → PadicGeneralLinearProduct D) (ε : U → (Ql B.p)ˣ) (H : TwIsAct Lt (Ql B.p) act ε) (ha1 : act 1 = 1)
    (ham : ∀ u v, act (u * v) = act u * act v) {x : AmbientWeightTensorSpace W} (hx : x ∈ Lt) (hx0 : x ≠ 0) :
    ε 1 = 1 ∧ ∀ u v, ε (u * v) = ε u * ε v := by
  obtain ⟨hp, h1, hm⟩ := H
  let μ : TensorProduct O (Ql B.p) Lt →ₗ[Ql B.p] AmbientWeightTensorSpace W := Lt.subtype.liftBaseChange (Ql B.p)
  have key : ∀ u (a : Ql B.p) (y : Lt),
      μ (twAct Lt (Ql B.p) act ε u (a ⊗ₜ[O] y)) = ((ε u : Ql B.p) * a) • WeylModulePadicRepresentation W (act u) (y : AmbientWeightTensorSpace W) := fun u a y => by
    unfold twAct
    rw [dif_pos (hp u)]
    simp [μ, mul_smul]
    rfl
  refine ⟨Units.ext (smul_left_injective (Ql B.p) hx0 ?_), fun u v => Units.ext ?_⟩
  · have := key 1 1 ⟨x, hx⟩
    rw [h1, ha1, map_one] at this
    simpa [μ] using this.symm
  · have e1 := key (u * v) 1 ⟨x, hx⟩
    have hne : WeylModulePadicRepresentation W (act (u * v)) x ≠ 0 := fun h => hx0 (by
      have := congrArg (fun z => WeylModulePadicRepresentation W (act (u * v))⁻¹ z) h
      simpa [← Module.End.mul_apply, ← map_mul] using this)
    refine smul_left_injective (Ql B.p) hne ?_
    have e2 : μ (twAct Lt (Ql B.p) act ε (u * v) (1 ⊗ₜ[O] ⟨x, hx⟩)) =
        ((ε u : Ql B.p) * (ε v : Ql B.p)) • WeylModulePadicRepresentation W (act (u * v)) x := by
      rw [hm, Module.End.mul_apply]
      conv_lhs => arg 2; arg 2; unfold twAct; rw [dif_pos (hp v)]
      simp only [LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
      rw [key]
      simp [ham, map_mul, Module.End.mul_apply]
      rfl
    simpa using (e1.symm.trans e2)

theorem norm_p (B : Base) : ‖((B.p : ℕ) : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]

theorem levelSubgroup_anti₂ (n : ℕ) {a b : ℕ} (h : a ≤ b) : LevelSubgroup D n b ≤ LevelSubgroup D n a :=
  antitone_nat_of_succ_le (f := fun k => LevelSubgroup D n k) (fun k => ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n k) h

theorem act_lam {c : Coef B} {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) {A : Subring (Ql B.p)} {ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ}
    {εA : FiniteAdelicGL₁₁ D → Aˣ} {cc c' : ℕ} (hc : cc ≤ c')
    (H : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1))
    (hval : ∀ u, ((εA u : A) : Ql B.p) = (ε u : Ql B.p))
    (R : Type) [CommRing R] [Algebra c.O R] (φR : A →+* R) :
    TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 c' => pPart D u.1) (fun u => Units.map φR.toMonoidHom (εA u.1)) := by
  have hp : ∀ u : LevelSubgroup D 0 c', ∀ x ∈ WeylModuleLattice (CoeffIntegerSubring c) W, WeylModulePadicRepresentation W (pPart D u.1) x ∈ WeylModuleLattice (CoeffIntegerSubring c) W :=
    fun u => H.1 ⟨u.1, levelSubgroup_anti₂ 0 hc u.2⟩
  by_cases hne : ∃ x ∈ WeylModuleLattice (CoeffIntegerSubring c) W, x ≠ 0
  · obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨h1, hm⟩ := eps_hom (WeylModuleLattice (CoeffIntegerSubring c) W) _ _ H (funext fun w => by simp [pPart])
      (fun u v => funext fun w => by simp [pPart]) hx hx0
    have g1 : εA 1 = 1 := Units.ext (Subtype.ext (by rw [hval]; simpa using congrArg Units.val h1))
    refine ArtinGaloisProofs.TwistedLevelAction.twIsAct_of _ _ _ _ hp (funext fun w => by simp [pPart])
      (fun u v => funext fun w => by simp [pPart]) ?_ fun u v => ?_
    · simp [g1]
    · have g2 : εA (u.1 * v.1) = εA u.1 * εA v.1 := Units.ext (Subtype.ext (by
        simp only [Units.val_mul, Subring.coe_mul, hval]
        exact congrArg Units.val (hm ⟨u.1, levelSubgroup_anti₂ 0 hc u.2⟩ ⟨v.1, levelSubgroup_anti₂ 0 hc v.2⟩)))
      simp [g2]
  · push Not at hne
    have : Subsingleton (WeylModuleLattice (CoeffIntegerSubring c) W) :=
      ⟨fun a b => Subtype.ext ((hne a a.2).trans (hne b b.2).symm)⟩
    have hs : ∀ f g : TensorProduct c.O R (WeylModuleLattice (CoeffIntegerSubring c) W) →ₗ[R] TensorProduct c.O R (WeylModuleLattice (CoeffIntegerSubring c) W), f = g :=
      fun f g => TensorProduct.AlgebraTensorModule.ext fun r y => by
        rw [Subsingleton.elim y 0, TensorProduct.tmul_zero, map_zero, map_zero]
    exact ⟨hp, hs _ _, fun u v => hs _ _⟩

theorem open_ker {c : Coef B} (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (hev : EvS χ 0 f0)
    {I : ℕ → Ideal f0.range}
    (hI : ∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    {m : ℕ} {R : Type} [CommRing R] [Algebra c.O R] {φR : f0.range →+* R} (hφ : IsQuotientAsCoefficientAlgebra f0 I m φR) :
    OpenId (RingHom.ker (φR.comp f0.rangeRestrict)) := by
  have hmem : ∀ x, ‖f0 x‖ ≤ ((B.p : ℝ)⁻¹) ^ m → x ∈ RingHom.ker (φR.comp f0.rangeRestrict) := fun x hx => by
    rw [RingHom.mem_ker, RingHom.comp_apply, hφ.2.2, hI, RingHom.coe_rangeRestrict, norm_p]
    exact hx
  obtain ⟨U, hU⟩ := hev.1.2.2 m
  refine ⟨m, U, hmem _ ?_, fun x hx => hmem _ (hU x hx)⟩
  rw [map_pow, map_natCast, norm_pow, norm_p]

theorem act_bas (c : Coef B) (W0 : BasicWeightData D) (χ : Arith D) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (hev : EvS χ 0 f0)
    {I : ℕ → Ideal f0.range}
    (hI : ∀ (m : ℕ) (a : f0.range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m)
    {m : ℕ} {R : Type} [CommRing R] [Algebra c.O R] {φR : f0.range →+* R} (hφ : IsQuotientAsCoefficientAlgebra f0 I m φR) :
    ∃ c0, ∀ c', c0 ≤ c' → TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D 0 c' => pPart D u.1)
      (fun u => Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u.1))) := by
  have hN : InverseNebentypusIsHomomorphism := nebentypusHomOfNormDetLogDet_holds (normDetHomOfLocalNorm_holds locNorm_holds levelSubgroupOpenCompactAllBases_holds) logDetIsHomomorphism_holds
  obtain ⟨c0, hc0⟩ := hN B D c 0 _ (open_ker χ f0 hev hI hφ)
  have e : ∀ u : FiniteAdelicGL₁₁ D, Units.map φR.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u)) =
      Units.map (RingHom.kerLift (φR.comp f0.rangeRestrict)).toMonoidHom
        (inverseNebentypus D c 0 (RingHom.ker (φR.comp f0.rangeRestrict)) u) := fun u => Units.ext rfl
  refine ⟨max c0 1, fun c' hc' => ?_⟩
  obtain ⟨h1, hm⟩ := hc0 c' (le_of_max_le_left hc')
  refine ArtinGaloisProofs.TwistedLevelAction.twIsAct_of _ _ _ _
    (fun u x hx => descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds (le_of_max_le_right hc') u.2) x hx)
    (funext fun w => by simp [pPart]) (fun u v => funext fun w => by simp [pPart]) ?_ fun u v => ?_
  · rw [e]
    simp [h1]
  · simp only [e]
    rw [← map_mul]
    exact congrArg _ (hm u.1 u.2 v.1 v.2)

end ArtinGaloisProofs.TwistedActionLargeLevel

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.twistedAction_large_level : ArtinGalois.Fam.TwistedFormulasAreActions := by
  unfold ArtinGalois.Fam.TwistedFormulasAreActions
  intro _ _ _ _ B D c W0 C _ _ χ f0 _ _ hev _ _ I hI _ _ W ε εA cc U Uw hD _ m R _ _ φR hφ
  obtain ⟨htw, -, -, -, hval, -⟩ := hD
  obtain ⟨c0, hc0⟩ := ArtinGaloisProofs.TwistedActionLargeLevel.act_bas c W0 χ f0 hev hI hφ
  exact ⟨max cc c0, le_max_left _ _, fun c' hc' =>
    ⟨ArtinGaloisProofs.TwistedActionLargeLevel.act_lam W (le_of_max_le_left hc') htw hval R φR, hc0 c' (le_of_max_le_right hc')⟩⟩
