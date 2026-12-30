import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.Fibre
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.ChangeOfWeight.ChangeOfCoefficients
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Descent.LatticeTwistedModules
import Gln.ArtinConjecture.GaloisFields.Families.TwistedAction.LargeLevel
import Gln.ArtinConjecture.GaloisFields.Families.OrdinaryOperators.VanishingWeights
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.Orientation
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.ChangeOfWeight₂
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.OperatorSupportExpansion Filter NumberField CategoryTheory
open DworkFamily.St (Ql)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {lam : ArtinGalois.Fam.RegularWeightTuple D} {R : Type} [CommRing R] [Algebra c.O R]

open Classical in
variable (R) in
def normalizedLocalOperator {W : LowestWeightDataChoice D lam} (Lt : Submodule c.O (AmbientWeightTensorSpace W)) (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K) : Module.End R (MaW D c Lt R) :=
  if h : (B.p : 𝓞 D.K) ∈ w.asIdeal then scAct D Lt R (lowestWeightEigenvalue lam ⟨w, h⟩ π)⁻¹ (Classical.epsilon (IsUniformiserDiagonalElement ⟨w, h⟩ π)) else 0

theorem rep_eq {W : LowestWeightDataChoice D lam} {cc} {ε : FiniteAdelicGL₁₁ D → Rˣ} (h : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1) (ε ·.1)) (u) :
    twistedWeightModuleRep D c (WeylModuleLattice (CoeffIntegerSubring c) W) R 0 cc ε u = (ε u).1 • rd c R (WeylModulePadicRepresentation W (pPart D u)) := by
  rw [twistedWeightModuleRep, twRep, dif_pos h.2, rd, red_eq (h.1 u)]; exact dif_pos (h.1 u)

def Passes {lam' : ArtinGalois.Fam.RegularWeightTuple D} {W : LowestWeightDataChoice D lam} {W' : LowestWeightDataChoice D lam'} (π : ∀ w : PP D, w.1.adicCompletion D.K) (cc : ℕ) (A : Submodule c.O (AmbientWeightTensorSpace W)) (ε : FiniteAdelicGL₁₁ D → Rˣ)
    (A' : Submodule c.O (AmbientWeightTensorSpace W')) (ε' : FiniteAdelicGL₁₁ D → Rˣ) : Prop :=
  let ρ := twistedWeightModuleRep D c A R 0 cc ε; let σ := twistedWeightModuleRep D c A' R 0 cc ε'
  ∀ (T : PlaceOutsideLevel D 0 → Fin D.N → (FuR D _ ρ ⟶ FuR D _ ρ)) (U : PP D → (FuR D _ ρ ⟶ FuR D _ ρ))
    (T' : PlaceOutsideLevel D 0 → Fin D.N → (FuR D _ σ ⟶ FuR D _ σ)) (U' : PP D → (FuR D _ σ ⟶ FuR D _ σ)),
    (∀ w i, ArtinGalois.Fam.IsTop D _ ρ w.1 (i.1 + 1) (T w i)) → (∀ w, IsUpOperator D _ ρ w.1 (π w) (normalizedLocalOperator R A w.1 (π w)) (U w)) →
    (∀ w i, ArtinGalois.Fam.IsTop D _ σ w.1 (i.1 + 1) (T' w i)) → (∀ w, IsUpOperator D _ σ w.1 (π w) (normalizedLocalOperator R A' w.1 (π w)) (U' w)) → ∀ P op,
    (Matches P (LevelCochainComplex₃ D _ ρ) (PP D) Empty (fun w => cochainMapOfHom D (U w)) (·.elim) (PlaceOutsideLevel D 0 × Fin D.N) op fun t => cochainMapOfHom D (T t.1 t.2)) →
    Matches P (LevelCochainComplex₃ D _ σ) (PP D) Empty (fun w => cochainMapOfHom D (U' w)) (·.elim) (PlaceOutsideLevel D 0 × Fin D.N) op fun t => cochainMapOfHom D (T' t.1 t.2)

variable (hE : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {π : ∀ w : PP D, w.1.adicCompletion D.K} (un : ∀ w, IsUnif (π w))

theorem norm_tv_lt_one {w : PlP D} {π : w.1.adicCompletion D.K} (un : IsUnif π) (i : Fac D) (e : i.1 = w) : ‖tv w π i‖ < 1 := by
  obtain ⟨v, σ⟩ := i
  obtain rfl : v = w := e
  rw [tv_apply_self]
  exact norm_map_lt σ.1 σ.2 (by rw [un, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide)

include hE
variable (R) in
theorem z_at [Fintype (Fac D)] (w : PlP D) (π : w.1.adicCompletion D.K) (un : IsUnif π) : ∃ (g : PadicGeneralLinearProduct D) (t : Fac D → CoeffIntegerSubring c), Diag g t ∧ IsSupportedOnPPlaces (· = w.1) g ∧
    (∀ i : Fac D, i.1.1 = w.1 → ‖(t i).1‖ < 1) ∧ ∀ {lam}, Same lam → ∀ W : LowestWeightDataChoice D lam, normalizedLocalOperator R (WeylModuleLattice (CoeffIntegerSubring c) W) w.1 π = rd c R (normalizedWeylAction W g t) := by
  have z := Classical.epsilon_spec (p := IsUniformiserDiagonalElement w π) ⟨_, ArtinGaloisProofs.UOperatorCommutation.isZ_pPart w.2 (isLocAt_diagonal_loc _ _ (ArtinGaloisProofs.LevelInclusion.zd_ne' un))⟩
  have m (i) : tv w π i ∈ c.Ep := by
    unfold tv; split_ifs
    exacts [ArtinGaloisProofs.LowestWeightNebentypus.completion_embedding_mem_coefficientField hE _ i.2.2 _, one_mem _]
  obtain ⟨t, e⟩ : ∃ t : Fac D → CoeffIntegerSubring c, ∀ i, (t i).1 = tv w π i := ⟨fun i => ⟨tv w π i, m i, tv_mem_Zbp_of_isUnif un i⟩, fun _ => rfl⟩
  refine ⟨Classical.epsilon (IsUniformiserDiagonalElement w π), t, fun i => ?_, fun v n => z.1 v fun e => n (congrArg Subtype.val e), fun i o => ?_, fun {lam} h W => ?_⟩
  · rw [e]; exact ⟨uniformizerFactorValue_ne_zero un i, factorComponent_val_eq_diagonal un z i⟩
  · rw [e]; exact norm_tv_lt_one un i (Subtype.ext o)
  have : lowestWeightEigenvalue lam w π = lowestWeightEigenvalue (basic D) w π := by unfold lowestWeightEigenvalue; exact finprod_congr fun i => by rw [h, same_basic]
  have sc (r g) : rd c R (r • WeylModulePadicRepresentation W g) = scAct D (WeylModuleLattice (CoeffIntegerSubring c) W) R r g := rfl
  rw [normalizedLocalOperator, dif_pos w.2, normalizedWeylAction, sc]
  simp only [e, Finset.prod_inv_distrib, ← lowestWeightEigenvalue_eq, ← this]

include un

section
variable [Fintype (Fac D)]
variable (R) in
theorem z_eq (w : PP D) : ∃ (g : PadicGeneralLinearProduct D) (t : Fac D → CoeffIntegerSubring c), Diag g t ∧ IsSupportedOnPPlaces (· = w.1) g ∧ (∀ i : Fac D, i.1.1 = w.1 → ‖(t i).1‖ < 1) ∧
    ∀ {lam}, Same lam → ∀ W : LowestWeightDataChoice D lam, normalizedLocalOperator R (WeylModuleLattice (CoeffIntegerSubring c) W) w.1 (π w) = rd c R (normalizedWeylAction W g t) := by
  exact z_at R hE ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ (π w) (un w)

variable (R) in
theorem operatorProduct_eq (l : List (PP D)) : ∃ (g : PadicGeneralLinearProduct D) (t : Fac D → CoeffIntegerSubring c), Diag g t ∧ (∀ w ∈ l, ∀ i : Fac D, i.1.1 = w.1 → ‖(t i).1‖ < 1) ∧
    ∀ {lam}, Same lam → ∀ W : LowestWeightDataChoice D lam, zs (fun w : PP D => normalizedLocalOperator R (WeylModuleLattice (CoeffIntegerSubring c) W) w.1 (π w)) l = rd c R (normalizedWeylAction W g t) := by
  induction l with
  | nil =>
    refine ⟨1, 1, fun i => by simp [DiagonalWithOneAt], nofun, fun _ W => ?_⟩
    rw [normalizedWeylAction, Fintype.prod_eq_one _ (by simp)]; exact (scAct_one _ R).symm
  | cons w l ih =>
    obtain ⟨g, t, d, lt, e⟩ := ih
    obtain ⟨g', t', d', -, lt', e'⟩ := z_eq R hE un w
    refine ⟨g * g', t * t', fun i => ⟨mul_ne_zero (d i).1 (d' i).1, ?_⟩, fun v m i o => (norm_mul (t i).1 (t' i).1).trans_lt ?_, fun h W => ?_⟩
    · rw [map_mul, Units.val_mul, (d i).2, (d' i).2, DiagonalWithOneAt, DiagonalWithOneAt, DiagonalWithOneAt, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; split_ifs <;> simp
    · obtain rfl | m := List.mem_cons.1 m
      exacts [mul_lt_one_of_nonneg_of_lt_one_right (t i).2.2 (norm_nonneg _) (lt' i o), mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (lt v m i o) (t' i).2.2]
    refine ((congrArg₂ (· * ·) (e h W) (e' h W)).trans (red_comp (d.mem h W) (d'.mem h W))).trans (congrArg _ ?_)
    rw [normalizedWeylAction, normalizedWeylAction, normalizedWeylAction, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Finset.prod_mul_distrib, map_mul]
    simp only [← mul_inv, ← mul_zpow]; rfl

theorem sys (s : Same lam) {W : LowestWeightDataChoice D lam} {cc} {ε : FiniteAdelicGL₁₁ D → Rˣ} (h : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1) (ε ·.1))
    {T : PlaceOutsideLevel D 0 → Fin D.N → _} {U : PP D → _} (top : ∀ w i, ArtinGalois.Fam.IsTop D _ (twistedWeightModuleRep D c (WeylModuleLattice (CoeffIntegerSubring c) W) R 0 cc ε) w.1 (i.1 + 1) (T w i))
    (uw : ∀ w, IsUpOperator D _ (twistedWeightModuleRep D c (WeylModuleLattice (CoeffIntegerSubring c) W) R 0 cc ε) w.1 (π w) (normalizedLocalOperator R _ w.1 (π w)) (U w)) :
    Sys π (twistedWeightModuleRep D c (WeylModuleLattice (CoeffIntegerSubring c) W) R 0 cc ε) (fun w => normalizedLocalOperator R _ w.1 (π w)) T U := by
  choose g t _ sup _ e using z_eq R hE un
  refine ⟨top, uw, fun w u one => ?_, fun v w => ?_⟩
  · rw [e w s W, rep_eq h, ← one_smul (Ql B.p) (WeylModulePadicRepresentation W _)]
    exact Commute.smul_right (scAct_comm _ R _ 1 _ (pPart D u) (mul_comm_of_isSupportedOnPPlaces_disjoint (C' := (· ≠ w.1)) (fun _ a b => b a) (sup w)
      (isSupportedOnPPlaces_pPart fun v n => by obtain rfl := of_not_not n; exact one))) _
  obtain rfl | ne := eq_or_ne v w
  · rfl
  rw [e v s W, e w s W]
  exact scAct_comm _ R _ _ _ _ (mul_comm_of_isSupportedOnPPlaces_disjoint (fun _ a b => ne (Subtype.ext (a.symm.trans b))) (sup v) (sup w))
end

theorem weight_of [Finite R] {χ : Arith D} {W0 W} (pin : IsBuiltFromBasicWeight W0 χ W) (nil : IsNilpotent (B.p : R)) (ε ε' : FiniteAdelicGL₁₁ D → Rˣ) : ∀ᶠ cc in atTop,
    TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) R (fun u : LevelSubgroup D 0 cc => pPart D u.1) (ε ·.1) → TwIsAct (DescendedBasicLattice c W0) R (fun u : LevelSubgroup D 0 cc => pPart D u.1) (ε' ·.1) →
    (∀ u ∈ LevelSubgroup D 0 cc, ∀ a : CoeffIntegerSubring c, a = algebraicNebentypusPart χ u → ε u * algebraMap _ R a = ε' u) → Passes π cc (DescendedBasicLattice c W0) ε' (WeylModuleLattice (CoeffIntegerSubring c) W) ε := by
  have := ArtinGaloisProofs.LatticeIntegralStability.finite_Fac (D := D)
  have := Fintype.ofFinite (Fac D)
  have : Fintype (PP D) := (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).fintype
  have : IsNoetherianRing c.O := LocalLiftingRing.noethO c.fin
  have fin {lam} (W : LowestWeightDataChoice D lam) : Finite (MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R) := have := coefficientModule_finite (c := c) W; Module.finite_of_finite R
  obtain ⟨α, eq, ez⟩ := fibre hE pin nil
  rw [← ArtinGaloisProofs.LatticeProjectionDescent.Vlam_eq_descendedBasicLattice W0 hE]
  generalize WFb W0 = V at α
  filter_upwards [eq, eventually_ge_atTop 1] with cc eq pos h h' tw T' U' T U top' uw' top uw P op
  obtain ⟨g, t, d, lt, e⟩ := operatorProduct_eq R hE un Finset.univ.toList
  obtain ⟨s, β, nil, ⟨E, a⟩, E', b⟩ := (ez g t d).2 fun i P => lt ⟨_, P⟩ (Finset.mem_toList.2 (Finset.mem_univ _)) i rfl
  refine (sys hE un same_lam h top uw).change pos (sys hE un same_basic h' top' uw') α (fun u x => ?_) (fun w x => ?_) (Finset.nodup_toList _) nil
    ((e same_lam W).trans a) ((e same_basic V).trans b)
  · obtain ⟨a, ea, e⟩ := eq u u.2 (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds pos u.2)
    rw [rep_eq h, rep_eq h', ← tw u u.2 a ea, LinearMap.smul_apply, LinearMap.smul_apply, α.map_smul, mul_smul]
    exact congrArg _ (LinearMap.congr_fun e x)
  obtain ⟨g, t, d, -, -, e⟩ := z_eq R hE un w
  rw [e same_lam W, e same_basic V]; exact LinearMap.congr_fun (ez g t d).1 x

theorem weight {χ : Arith D} {W0 W} (pin : IsBuiltFromBasicWeight W0 χ W) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (ev : EvS χ 0 f0) (δ : χ.δ = 1) {I : ℕ → Ideal f0.range}
    (hI : ∀ m a, a ∈ I m ↔ ‖a.1‖ ≤ ‖(B.p : Ql B.p)‖ ^ m) {ε εA cc U Uw} (d : IsNebentypusData f0 χ W ε εA cc U Uw) {m} (fin : Finite (f0.range ⧸ I m))
    {φ : f0.range →+* R} (h : IsQuotientAsCoefficientAlgebra f0 I m φ) : ∀ᶠ c' in atTop,
    Passes π c' (DescendedBasicLattice c W0) (fun u => Units.map φ.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u)))
      (WeylModuleLattice (CoeffIntegerSubring c) W) fun u => Units.map φ.toMonoidHom (εA u) := by
  have : Finite R := .of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective (I m) (fun a => (h.2.2 a).2) h.2.1)
  obtain ⟨tw, lev, le, one, val, s, hs, e⟩ := d
  have nil : IsNilpotent (B.p : R) := ⟨m, by rw [← map_natCast φ, ← map_pow, h.2.2, hI]; exact (norm_pow (B.p : Ql B.p) m).le⟩
  refine (weight_of hE un pin nil (fun u => Units.map φ.toMonoidHom (εA u)) fun u => Units.map φ.toMonoidHom (Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u))).mp ?_
  filter_upwards [eventually_atTop.2 (ArtinGaloisProofs.TwistedActionLargeLevel.act_bas c W0 χ f0 ev hI h), eventually_ge_atTop cc] with c' b big k
  refine k (ArtinGaloisProofs.TwistedActionLargeLevel.act_lam W big tw val R φ) b fun u mu a ea => ?_
  rw [← h.1]
  refine (map_mul φ (εA u).1 _).symm.trans (congrArg φ (Subtype.ext (.trans ?_ (e u (ArtinGaloisProofs.TwistedActionLargeLevel.levelSubgroup_anti₂ 0 big mu)))))
  refine congrArg₂ (· * ·) (val u) ((ev.1.1 a).trans (ea.trans ?_))
  obtain rfl | rfl := hs
  · rw [zpow_one]
  · rw [ArtinGaloisProofs.VanishingOrdinaryWeights.algebraicWeight_eq_one ev δ lev le one e, one_zpow]
end ArtinSoluble.X.ChangeOfWeight₂
