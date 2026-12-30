import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.SpecialisationIsomorphisms
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.Trait
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.LatticeAndSubstitutions
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation
variable {M : ℕ}

def kcH : Qb →+* DworkFamily.Kb := (algebraMap (Polynomial Qb) DworkFamily.Kb).comp Polynomial.C
theorem kcH_apply (x : Qb) : kcH x = DworkFamily.kc x := rfl
theorem kcH_injective : Function.Injective kcH := kcH.injective
abbrev xK (hM : 1 ≤ M) : Scheme.{0} := dwX hM (1 : DworkFamily.Kb) DworkFamily.tt
abbrev iK (hM : 1 ≤ M) : xK hM ⟶ Proj (HomogeneousGrading₂ DworkFamily.Kb M) := dwI hM (1 : DworkFamily.Kb) DworkFamily.tt
theorem hK (hM : 1 ≤ M) : Hyp M (dwF M (1 : DworkFamily.Kb) DworkFamily.tt) (iK hM) := dwH hM _ _
abbrev aK (hM : 1 ≤ M) : Act M (xK hM) := hAct (iK hM) kcH

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
def thO : Qb →+* p.O := kcH.codRestrict p.O.toSubring fun x => (p.pol (Polynomial.C x)).1
def tO : p.O := ⟨DworkFamily.tt, (p.pol Polynomial.X).1⟩
instance trO : EtaleCohomologyTheory.Trait p.O DworkFamily.Kb := (DworkFamily.G.trait t0 p).1
def eO : IsLocalRing.ResidueField p.O ≃+* Qb := (DworkFamily.G.trait t0 p).2.choose
theorem eO_residue (z : p.O) : eO p (IsLocalRing.residue p.O z) = p.π z := (DworkFamily.G.trait t0 p).2.choose_spec z
def piO : p.O →+* Qb := (eO p : IsLocalRing.ResidueField p.O →+* Qb).comp (IsLocalRing.residue p.O)
theorem piO_apply (z : p.O) : piO p z = p.π z := eO_residue p z
theorem piO_thO (x : Qb) : piO p (thO p x) = x := by
  rw [piO_apply]
  exact (p.pol (Polynomial.C x)).2.trans (by simp)
theorem piO_tO : piO p (tO p) = t0 := by
  rw [piO_apply]
  exact (p.pol Polynomial.X).2.trans (by simp)
theorem unit_of (z : p.O) (h : piO p z ≠ 0) : IsUnit z := by
  by_contra hz
  exact h (by
    have : IsLocalRing.residue p.O z = 0 := (IsLocalRing.residue_eq_zero_iff z).2 ((IsLocalRing.mem_maximalIdeal z).2 hz)
    simp [piO, this])
theorem nat_unit (m : ℕ) (h : m ≠ 0) : IsUnit ((m : ℕ) : p.O) :=
  unit_of p _ (by rw [map_natCast]; exact Nat.cast_ne_zero.2 h)

variable (hM : 1 ≤ M)
abbrev xO : Scheme.{0} := dwX hM (1 : p.O) (tO p)
abbrev iO : xO p hM ⟶ Proj (HomogeneousGrading₂ p.O M) := dwI hM (1 : p.O) (tO p)
theorem hO : Hyp M (dwF M (1 : p.O) (tO p)) (iO p hM) := dwH hM _ _

theorem smoothProper_dwork_valuationRing_model (ht : t0 ^ (M + 1) ≠ 1) : UnitarySimilitudeShimura.SP (M - 1) (iO p hM ≫ ProjSpace.π p.O M) := by
  have h1 := ((dworkFormJacobianCriterion_holds p.O M hM).1 1 (tO p)).2 (nat_unit p _ (Nat.succ_ne_zero M)) isUnit_one (unit_of p _ (by
    rw [map_sub, map_pow, piO_tO, map_one]; exact sub_ne_zero.2 ht))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds p.O M (M + 1) _ _ (iO p hM) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds p.O M hM).1 1 (tO p)).1 (hO p hM) h1
  exact ⟨a, b⟩

variable (l : ℕ) [Fact l.Prime]
theorem gen_map (ht : t0 ^ (M + 1) ≠ 1) : ∃ ι : xK hM ⟶ xO p hM,
    ScalesAndPermutesCoordinates (iK hM) (iO p hM) (algebraMap p.O DworkFamily.Kb) (up (1 : DworkFamily.Kb)) 1 ι ∧
      ∀ n r, Function.Bijective (ConstantSheafCohomology.pull ι (Zn l n) r) := by
  have hl : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  obtain ⟨a, ha, hE, -⟩ := lvl (hO p hM) (algebraMap p.O DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM) (1 : DworkFamily.Kbˣ) (by simp)
    (by simp [tO])
  refine ⟨a ≫ pullback.fst _ _, hE, fun n r => ?_⟩
  rw [ConstantSheafCohomology.pull_comp]
  have b1 := lev_gen (l := l) (K := DworkFamily.Kb) hl (smoothProper_dwork_valuationRing_model p hM ht) (IsPullback.of_hasPullback _ _) n r
  have b2 := iso_lev (l := l) a n r
  exact b2.comp b1

theorem exists_map_to_model_bijective_pull (ht : t0 ^ (M + 1) ≠ 1) {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)}
    (hY : Hyp M (dwF M c τ) iY) (w : Qbˣ) (h1 : c = (w : Qb) ^ (M + 1)) (h2 : τ = t0 * w) :
    ∃ ι : Y ⟶ xO p hM, ScalesAndPermutesCoordinates iY (iO p hM) (piO p) (up (w : Qb)) 1 ι ∧
      ∀ n r, Function.Bijective (ConstantSheafCohomology.pull ι (Zn l n) r) := by
  have hl : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  obtain ⟨a, ha, hE, -⟩ := lvl (hO p hM) (IsLocalRing.residue p.O) (eO p) hY w h1 (by
    have : eO p (IsLocalRing.residue p.O (tO p)) = piO p (tO p) := rfl
    rw [this, piO_tO, h2])
  refine ⟨a ≫ pullback.fst _ _, hE, fun n r => ?_⟩
  rw [ConstantSheafCohomology.pull_comp]
  have b1 := bijective_pull_specialFibre (l := l) (K := DworkFamily.Kb) hl (smoothProper_dwork_valuationRing_model p hM ht) (IsPullback.of_hasPullback _ _) n r
  have b2 := iso_lev (l := l) a n r
  exact b2.comp b1
end plc

section comm
variable {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {X₁ X₂ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ R₁ M)}
  {i₂ : X₂ ⟶ Proj (HomogeneousGrading₂ R₂ M)} {c₁ τ₁ : R₁} {c₂ τ₂ : R₂} {ρ : R₁ →+* R₂} {w : R₂} {ι : X₂ ⟶ X₁}
  {θ₁ : Qb →+* R₁} {θ₂ : Qb →+* R₂}

theorem comm_h (H₁ : Hyp M (dwF M c₁ τ₁) i₁) (H₂ : Hyp M (dwF M c₂ τ₂) i₂) (E : ScalesAndPermutesCoordinates i₂ i₁ ρ (up w) 1 ι)
    (hθ : ρ.comp θ₁ = θ₂) (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalProductOneGroup M) :
    ι ≫ (hAct i₁ θ₁).h ξ = (hAct i₂ θ₂).h ξ ≫ ι := by
  have := H₁.1
  refine sq_comm E (isSub_iff.1 (isSub_diagonal_action_ring H₁ θ₁ ξ hξ)).2 (isSub_iff.1 (isSub_diagonal_action_ring H₂ θ₂ ξ hξ)).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  subst hθ
  simp [mul_comm]

theorem comm_p (H₁ : Hyp M (dwF M c₁ τ₁) i₁) (H₂ : Hyp M (dwF M c₂ τ₂) i₂) (E : ScalesAndPermutesCoordinates i₂ i₁ ρ (up w) 1 ι)
    (b : ZMod (M + 1)) : ι ≫ (hAct i₁ θ₁).p b = (hAct i₂ θ₂).p b ≫ ι := by
  have := H₁.1
  refine sq_comm E (isSub_iff.1 (isSub_perm_action_ring H₁ θ₁ b)).2 (isSub_iff.1 (isSub_perm_action_ring H₂ θ₂ b)).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  have e : pm M b k = 0 ↔ k = 0 :=
    ⟨fun h => (pm M b).injective (h.trans (mulPerm_zero b).symm), fun h => by rw [h]; exact mulPerm_zero b⟩
  by_cases h : k = 0
  · subst h; simp [mulPerm_zero]
  · simp [up_ne _ h, up_ne _ (mt e.1 h)]
end comm
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality
variable {M : ℕ} (l : ℕ) [Fact l.Prime]

theorem bc2 {T T' : Type} [AddCommGroup T] [AddCommGroup T'] [Module ℤ_[l] T] [Module ℤ_[l] T'] (a : T →ₗ[ℤ_[l]] T')
    (b : T' →ₗ[ℤ_[l]] T) (h : a ∘ₗ b = LinearMap.id) :
    a.baseChange ℚ_[l] ∘ₗ b.baseChange ℚ_[l] = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h]; exact LinearMap.baseChange_id
theorem baseChange_comp_eq_id {T T' : Type} [AddCommGroup T] [AddCommGroup T'] [Module ℚ_[l] T] [Module ℚ_[l] T'] (a : T →ₗ[ℚ_[l]] T')
    (b : T' →ₗ[ℚ_[l]] T) (h : a ∘ₗ b = LinearMap.id) :
    a.baseChange (Ql l) ∘ₗ b.baseChange (Ql l) = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h]; exact LinearMap.baseChange_id

set_option maxHeartbeats 1000000 in
theorem pbE {X Y : Scheme.{0}} (f : X ⟶ Y) (r : ℕ) (hf : Function.Bijective (adicPullback (l := l) f r)) :
    ∃ e : V l Y r ≃ₗ[Ql l] V l X r, (∀ v, e v = pb l f r v) ∧ ∀ v, e v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  let t : IntegralAdicCohomology l X r ≃ₗ[ℤ_[l]] IntegralAdicCohomology l Y r := (LinearEquiv.ofBijective (adicPullback (l := l) f r) hf).symm
  let B : (W l).H X r →ₗ[ℚ_[l]] (W l).H Y r := (t.toLinearMap).baseChange ℚ_[l]
  let A : (W l).H Y r →ₗ[ℚ_[l]] (W l).H X r := (W l).pull f r
  have e1 : A ∘ₗ B = LinearMap.id := bc2 l (adicPullback (l := l) f r) t.toLinearMap (LinearMap.ext fun x =>
    (LinearEquiv.ofBijective (adicPullback (l := l) f r) hf).apply_symm_apply x)
  have e2 : B ∘ₗ A = LinearMap.id := bc2 l t.toLinearMap (adicPullback (l := l) f r) (LinearMap.ext fun x =>
    (LinearEquiv.ofBijective (adicPullback (l := l) f r) hf).symm_apply_apply x)
  let u : V l X r →ₗ[Ql l] V l Y r := B.baseChange (Ql l)
  have f1 : pb l f r ∘ₗ u = LinearMap.id := baseChange_comp_eq_id l A B e1
  have f2 : u ∘ₗ pb l f r = LinearMap.id := baseChange_comp_eq_id l B A e2
  have hu : ∀ v ∈ Lat l X r, u v ∈ Lat l Y r := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s, rfl⟩ := h
      exact Submodule.subset_span ⟨t s, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      have : u (a • x) = a • u x := by
        have e : a • x = (algebraMap (Ol l) (Ql l) a) • x := (algebraMap_smul (Ql l) a x).symm
        rw [e, map_smul]
        exact algebraMap_smul (Ql l) a _
      rw [this]; exact Submodule.smul_mem _ a hx
  refine ⟨LinearEquiv.ofLinear (pb l f r) u f1 f2, fun _ => rfl, fun v => ⟨fun h => ?_, fun h => pullback_mem_lattice l f r v h⟩⟩
  have := hu _ h
  have e : u (pb l f r v) = v := LinearMap.congr_fun f2 v
  rwa [LinearEquiv.ofLinear_apply, e] at this

variable {R : Type} [CommRing R]
theorem sAut {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {t : R} (h : Hyp M (dwF M 1 t) i) (θ : R →+* R) (w : Rˣ)
    (h1 : (w : R) ^ (M + 1) = 1) (h2 : θ t * w = t) : ∃ α : X ⟶ X, ScalesAndPermutesCoordinates i i θ (up (w : R)) 1 α :=
  exists_substitution_map_coord_scaling θ h h w fun B _ φ a hz => by
    have := eval_up (φ.comp θ) φ 1 t 1 t (φ w) a (by simp [← map_pow, h1])
      (by simp only [RingHom.comp_apply, ← map_mul, h2])
    rw [this, hz]

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
def thG (g : DworkFamily.GK) (h : ∀ z, g z ∈ p.O ↔ z ∈ p.O) : p.O ≃+* p.O where
  toFun z := ⟨g z, (h z).2 z.2⟩
  invFun z := ⟨g.symm z, (h _).1 (by simpa using z.2)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem piO_eq_zero_iff {z : p.O} : piO p z = 0 ↔ ¬ IsUnit z := by
  constructor
  · intro h hu
    have := hu.map (piO p)
    rw [h] at this
    exact not_isUnit_zero this
  · intro h
    have : IsLocalRing.residue p.O z = 0 :=
      (IsLocalRing.residue_eq_zero_iff z).2 ((IsLocalRing.mem_maximalIdeal z).2 h)
    simp [piO, this]

theorem dec_pi {g : DworkFamily.GK} {σ : G} (hd : MoretBaillyTheory.DecOn p g Set.univ σ) :
    (piO p).comp (thG p g hd.1 : p.O →+* p.O) = (σ : Qb →+* Qb).comp (piO p) := by
  ext z
  have hc : ∀ x : Qb, thG p g hd.1 (thO p x) = thO p (σ x) := fun x =>
    Subtype.ext (hd.2 x (Set.mem_univ x))
  set x := piO p z with hx
  have hm : piO p (z - thO p x) = 0 := by rw [map_sub, piO_thO, ← hx, sub_self]
  have hm' : piO p (thG p g hd.1 (z - thO p x)) = 0 := by
    rw [piO_eq_zero_iff] at hm ⊢
    exact fun hu => hm (by simpa using hu.map (thG p g hd.1).symm)
  rw [map_sub, map_sub, hc, piO_thO, sub_eq_zero] at hm'
  exact hm'

variable (hM : 1 ≤ M) (ht : t0 ^ (M + 1) ≠ 1) {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)}
  (hY : Hyp M (dwF M c τ) iY) (w : Qbˣ) (h1 : c = (w : Qb) ^ (M + 1)) (h2 : τ = t0 * w) (r : ℕ)
include ht hY h1 h2

theorem link : ∃ e : V l Y r ≃ₗ[Ql l] V l (xK hM) r, (∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l Y r) ∧
    (∀ ξ ∈ DiagonalProductOneGroup M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l ((hAct iY (RingHom.id Qb)).h ξ) r v)) ∧
    (∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l ((hAct iY (RingHom.id Qb)).p b) r v)) ∧
    ∀ (g : DworkFamily.GK) (σ : G) (z wγ : Qb) (γ : Y ⟶ Y) (α : xK hM ⟶ xK hM), MoretBaillyTheory.DecOn p g Set.univ σ → z ^ (M + 1) = 1 →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α →
      ScalesAndPermutesCoordinates iY iY (σ : Qb →+* Qb) (up wγ) 1 γ → w * z⁻¹ = wγ * σ w → ∀ v, pb l α r (e v) = e (pb l γ r v) := by
  obtain ⟨ιK, EK, bK⟩ := gen_map p hM l ht
  obtain ⟨ιY, EY, bY⟩ := exists_map_to_model_bijective_pull p hM l ht hY w h1 h2
  obtain ⟨eK, k1, k2⟩ := pbE l ιK r (bijective_adicPullback_of_levelwise ιK r fun n => bK n r)
  obtain ⟨eY, y1, y2⟩ := pbE l ιY r (bijective_adicPullback_of_levelwise ιY r fun n => bY n r)
  have := (hO p hM).1
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  have ρY : (piO p).comp (thO p) = RingHom.id Qb := RingHom.ext fun x => piO_thO p x
  have tr : ∀ (a : V l (xO p hM) r →ₗ[Ql l] V l (xO p hM) r) (b : V l (xK hM) r →ₗ[Ql l] V l (xK hM) r)
      (c' : V l Y r →ₗ[Ql l] V l Y r), pb l ιK r ∘ₗ a = b ∘ₗ pb l ιK r → pb l ιY r ∘ₗ a = c' ∘ₗ pb l ιY r →
      ∀ v, b ((eY.symm.trans eK) v) = (eY.symm.trans eK) (c' v) := fun a b c' e1 e2 v => by
    obtain ⟨x, rfl⟩ := eY.surjective v
    have f1 := LinearMap.congr_fun e1 x
    have f2 := LinearMap.congr_fun e2 x
    simp only [LinearMap.comp_apply, ← k1, ← y1] at f1 f2
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [← f1, ← f2, LinearEquiv.symm_apply_apply]
  refine ⟨eY.symm.trans eK, fun v => ?_, fun ξ hξ v => ?_, fun b v => ?_, fun g σ z wγ γ α hd hz hg Eα Eγ hw v => ?_⟩
  · rw [LinearEquiv.trans_apply, k2, ← y2, LinearEquiv.apply_symm_apply]
  · refine tr (pb l ((hAct (iO p hM) (thO p)).h ξ) r) _ _ ?_ ?_ v
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, comm_h (hO p hM) (hK hM) EK ρK ξ hξ]
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, comm_h (hO p hM) hY EY ρY ξ hξ]
  · refine tr (pb l ((hAct (iO p hM) (thO p)).p b) r) _ _ ?_ ?_ v
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, comm_p (hO p hM) (hK hM) EK b]
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp, comm_p (hO p hM) hY EY b]
  · have hz0 : z ≠ 0 := fun e => by
      rw [e, zero_pow (Nat.succ_ne_zero M)] at hz; exact zero_ne_one hz
    obtain ⟨αO, EO⟩ := sAut (hO p hM) (thG p g hd.1 : p.O →+* p.O) (Units.map (thO p : Qb →* p.O) (Units.mk0 z⁻¹ (inv_ne_zero hz0)))
      (by
        change (thO p z⁻¹) ^ (M + 1) = 1
        rw [← map_pow, inv_pow, hz, inv_one, map_one])
      (Subtype.ext (by
        change g DworkFamily.tt * DworkFamily.kc z⁻¹ = DworkFamily.tt
        rw [hg, mul_comm (DworkFamily.kc z), mul_assoc, ← kcH_apply, ← kcH_apply, ← map_mul, mul_inv_cancel₀ hz0, map_one, mul_one]))
    have wO : ((Units.map (thO p : Qb →* p.O) (Units.mk0 z⁻¹ (inv_ne_zero hz0)) : p.Oˣ) : p.O) = thO p z⁻¹ := rfl
    rw [wO] at EO
    refine tr (pb l αO r) _ _ ?_ ?_ v
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      refine congrArg (pb l · r) (sq_comm EK EO Eα (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp))
      simp only [Equiv.Perm.one_apply, map_up, map_one]
      by_cases h : k = 0
      · subst h; simp [up_zero]; rfl
      · simp [up_ne _ h]
    · rw [← cohomology_pullback_comp, ← cohomology_pullback_comp]
      refine congrArg (pb l · r) (sq_comm EY EO Eγ (dec_pi p hd) (fun k => ?_) (by simp))
      simp only [Equiv.Perm.one_apply, map_up]
      by_cases h : k = 0
      · subst h; simp [up_zero, piO_thO, hw]
      · simp [up_ne _ h]
end plc
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation DworkPullbackFunctoriality
variable {M : ℕ} (hM : 1 ≤ M)

theorem nonempty_place₆ (a : Qb) : Nonempty (MoretBaillyTheory.PlaceOverPoint₂ a) := (MoretBaillyTheory.placeExtension_holds Qb).1 a

include hM in
theorem smoothProper_dwork_hypersurface {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)} (hY : Hyp M (dwF M c τ) iY) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : UnitarySimilitudeShimura.SP (M - 1) (iY ≫ ProjSpace.π Qb M) := by
  have h1 := ((dworkFormJacobianCriterion_holds Qb M hM).1 c τ).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) hc.isUnit
    (Ne.isUnit (sub_ne_zero.2 ht))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds Qb M (M + 1) _ _ iY hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds Qb M hM).1 c τ).1 hY h1
  exact ⟨a, b⟩

variable (l : ℕ) [Fact l.Prime]
theorem allFin_K : AllFin l (xK hM) := by
  obtain ⟨p⟩ := nonempty_place₆ 0
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨ιK, -, bK⟩ := gen_map p hM l h0
  have hY := dwH hM (1 : Qb) 0
  obtain ⟨ιY, -, bY⟩ := exists_map_to_model_bijective_pull p hM l h0 hY 1 (by simp) (by simp)
  have hF : AllFin l (dwX hM (1 : Qb) 0) := allFin_of_smoothProper (smoothProper_dwork_hypersurface hM hY one_ne_zero (by
    rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one))
  intro n r
  have := hF n r
  have h1 : Finite (TorsionEtaleCohomology l (xO p hM) n r) := Finite.of_injective _ (bY n r).1
  exact Finite.of_surjective _ (bK n r).2

instance tlK_fin (r : ℕ) : Module.Finite ℤ_[l] (IntegralAdicCohomology l (xK hM) r) := (allFin_K hM l).fg r
instance instFiniteAuxiliary (r : ℕ) : FiniteDimensional ℚ_[l] ((W l).H (xK hM) r) :=
  Module.Finite.base_change ℤ_[l] ℚ_[l] (IntegralAdicCohomology l (xK hM) r)

variable {n u : ℕ}
theorem symmetrySystem_genericFibre (hp : DworkFamily.Par (M + 1) n u) (hl : ¬ l ∣ M + 1) (r : ℕ) :
    Sys l n u (Lat l (xK hM) r) (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r) :=
  DworkFamily.G.dwork_cohomology_system_field l kcH 1 DworkFamily.tt (iK hM) hM hp hl (hK hM) r inferInstance inferInstance

theorem tt_ne : DworkFamily.tt ≠ 0 := fun e =>
  Polynomial.X_ne_zero (PlaceValuationTrait.alg_inj (K := Qb) (e.trans (map_zero _).symm))

theorem kc_inv_pow_eq_one {z : Qb} (hz : z ^ (M + 1) = 1) : (DworkFamily.kc z⁻¹) ^ (M + 1) = 1 := by
  rw [← kcH_apply, ← map_pow, inv_pow, hz, inv_one, map_one]

theorem z_ne {z : Qb} (hz : z ^ (M + 1) = 1) : z ≠ 0 := fun e => by
  rw [e, zero_pow (Nat.succ_ne_zero M)] at hz; exact zero_ne_one hz

theorem exists_genericFibre_aut (g : DworkFamily.GK) {z : Qb} (hz : z ^ (M + 1) = 1) (hg : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    ∃ α : xK hM ⟶ xK hM, ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α := by
  have hz0 := z_ne hz
  obtain ⟨α, hα⟩ := sAut (hK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (Units.map (kcH : Qb →* DworkFamily.Kb) (Units.mk0 z⁻¹ (inv_ne_zero hz0)))
    (kc_inv_pow_eq_one hz) (by
      change g DworkFamily.tt * DworkFamily.kc z⁻¹ = DworkFamily.tt
      rw [hg, mul_comm (DworkFamily.kc z), mul_assoc, ← kcH_apply, ← kcH_apply, ← map_mul, mul_inv_cancel₀ hz0, map_one, mul_one])
  exact ⟨α, hα⟩

open Classical in
def aG (g : DworkFamily.GK) : xK hM ⟶ xK hM :=
  if h : ∃ (z : Qb) (α : xK hM ⟶ xK hM), z ^ (M + 1) = 1 ∧ g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt ∧
    ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α then h.choose_spec.choose else 𝟙 _

theorem effP_genericFibre_aut (g : DworkFamily.GK) {z : Qb} (hz : z ^ (M + 1) = 1) (hg : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 (aG hM g) := by
  have hx : ∃ (z : Qb) (α : xK hM ⟶ xK hM), z ^ (M + 1) = 1 ∧ g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt ∧
      ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α := by
    obtain ⟨α, hα⟩ := exists_genericFibre_aut hM g hz hg
    exact ⟨z, α, hz, hg, hα⟩
  unfold aG
  rw [dif_pos hx]
  obtain ⟨-, h2, h3⟩ := hx.choose_spec.choose_spec
  have : hx.choose = z := kcH_injective (mul_right_cancel₀ tt_ne (h2.symm.trans hg))
  generalize hx.choose_spec.choose = α at h3 ⊢
  rwa [this] at h3

structure GenericGroupElementData (n u : ℕ) (g : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (z : Qb) : Prop where
  ov : DworkFamily.Over g σ
  ia : DworkFamily.MemPowersMod (M + 1) n u a
  om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a
  zz : z ^ (M + 1) = 1
  gt : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt

theorem effP_genericFibre_aut_of_data {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : GenericGroupElementData (M := M) n u g σ a z) :
    ScalesAndPermutesCoordinates (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 (aG hM g) := effP_genericFibre_aut hM g h.zz h.gt

theorem genericFibre_aut_mul {n' u' : ℕ} {g g' : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb} (h : GenericGroupElementData (M := M) n u g σ a z)
    (h' : GenericGroupElementData (M := M) n' u' g' σ' a' z') : aG hM (g * g') = aG hM g ≫ aG hM g' := by
  have hz0 := z_ne h.zz
  have hz0' := z_ne h'.zz
  have e1 : (g * g') DworkFamily.tt = DworkFamily.kc (z * σ z') * DworkFamily.tt := by
    change g (g' DworkFamily.tt) = _
    rw [h'.gt, map_mul, h.gt, h.ov z', ← kcH_apply, ← kcH_apply, ← kcH_apply, map_mul]
    ring
  have e2 : (z * σ z') ^ (M + 1) = 1 := by
    rw [mul_pow, h.zz, one_mul, ← map_pow, h'.zz, map_one]
  have := (iK hM)
  have hm := (hK hM).1
  have c := (effP_genericFibre_aut_of_data hM h).comp (effP_genericFibre_aut_of_data hM h')
  have t := effP_genericFibre_aut hM (g * g') e2 e1
  have s1 : (g : DworkFamily.Kb →+* DworkFamily.Kb).comp (g' : DworkFamily.Kb →+* DworkFamily.Kb) = ((g * g' : DworkFamily.GK) : DworkFamily.Kb →+* DworkFamily.Kb) := rfl
  have s2 : (fun k : Fin (M + 1) => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
      (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z'⁻¹) k)) = up (DworkFamily.kc (z * σ z')⁻¹) := by
    funext k
    rw [map_up]
    by_cases hk : k = 0
    · subst hk
      simp only [Equiv.Perm.one_apply, up_zero, RingHom.coe_coe, mul_inv, ← kcH_apply, map_mul, map_inv₀]
      rw [show g (kcH z') = kcH (σ z') from h.ov z']
    · simp [up_ne _ hk]
  rw [s1, s2, mul_one] at c
  exact t.uniq c
end DworkFamily.G.DworkGenericSpecialisation
end
end
