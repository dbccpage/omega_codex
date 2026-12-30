import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback
variable {M : ℕ} (l : ℕ) [Fact l.Prime]

theorem bc2 {T T' : Type} [AddCommGroup T] [AddCommGroup T'] [Module ℤ_[l] T] [Module ℤ_[l] T'] (a : T →ₗ[ℤ_[l]] T')
    (b : T' →ₗ[ℤ_[l]] T) (h : a ∘ₗ b = LinearMap.id) :
    a.baseChange ℚ_[l] ∘ₗ b.baseChange ℚ_[l] = LinearMap.id := by
  rw [← LinearMap.baseChange_comp, h]; exact LinearMap.baseChange_id
theorem baseChange_comp_eq_id₂ {T T' : Type} [AddCommGroup T] [AddCommGroup T'] [Module ℚ_[l] T] [Module ℚ_[l] T'] (a : T →ₗ[ℚ_[l]] T')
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
  have f1 : pb l f r ∘ₗ u = LinearMap.id := baseChange_comp_eq_id₂ l A B e1
  have f2 : u ∘ₗ pb l f r = LinearMap.id := baseChange_comp_eq_id₂ l B A e2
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
  refine ⟨LinearEquiv.ofLinear (pb l f r) u f1 f2, fun _ => rfl, fun v => ⟨fun h => ?_, fun h => pullback_mem_lattice₂ l f r v h⟩⟩
  have := hu _ h
  have e : u (pb l f r v) = v := LinearMap.congr_fun f2 v
  rwa [LinearEquiv.ofLinear_apply, e] at this

variable {R : Type} [CommRing R]
theorem sAut {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {t : R} (h : Hyp M (dwF M 1 t) i) (θ : R →+* R) (w : Rˣ)
    (h1 : (w : R) ^ (M + 1) = 1) (h2 : θ t * w = t) : ∃ α : X ⟶ X, ActsByPermSubstitution i i θ (up (w : R)) 1 α :=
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

theorem residueMap_eq_zero_iff₄ {z : p.O} : piO p z = 0 ↔ ¬ IsUnit z := by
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
  have hm : piO p (z - thO p x) = 0 := by rw [map_sub, residueMap_constant, ← hx, sub_self]
  have hm' : piO p (thG p g hd.1 (z - thO p x)) = 0 := by
    rw [residueMap_eq_zero_iff₄] at hm ⊢
    exact fun hu => hm (by simpa using hu.map (thG p g hd.1).symm)
  rw [map_sub, map_sub, hc, residueMap_constant, sub_eq_zero] at hm'
  exact hm'

variable (hM : 1 ≤ M) (ht : t0 ^ (M + 1) ≠ 1) {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)}
  (hY : Hyp M (dwF M c τ) iY) (w : Qbˣ) (h1 : c = (w : Qb) ^ (M + 1)) (h2 : τ = t0 * w) (r : ℕ)
include ht hY h1 h2

theorem link : ∃ e : V l Y r ≃ₗ[Ql l] V l (xK hM) r, (∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l Y r) ∧
    (∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l ((hAct iY (RingHom.id Qb)).h ξ) r v)) ∧
    (∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l ((hAct iY (RingHom.id Qb)).p b) r v)) ∧
    ∀ (g : DworkFamily.GK) (σ : G) (z wγ : Qb) (γ : Y ⟶ Y) (α : xK hM ⟶ xK hM), MoretBaillyTheory.DecOn p g Set.univ σ → z ^ (M + 1) = 1 →
      g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α →
      ActsByPermSubstitution iY iY (σ : Qb →+* Qb) (up wγ) 1 γ → w * z⁻¹ = wγ * σ w → ∀ v, pb l α r (e v) = e (pb l γ r v) := by
  obtain ⟨ιK, EK, bK⟩ := gen_map p hM l ht
  obtain ⟨ιY, EY, bY⟩ := exists_specialFibre_map_pull_bijective p hM l ht hY w h1 h2
  obtain ⟨eK, k1, k2⟩ := pbE l ιK r (adicPullback_bijective ιK r fun n => bK n r)
  obtain ⟨eY, y1, y2⟩ := pbE l ιY r (adicPullback_bijective ιY r fun n => bY n r)
  have := (hO p hM).1
  have ρK : (algebraMap p.O DworkFamily.Kb).comp (thO p) = kcH := RingHom.ext fun _ => rfl
  have ρY : (piO p).comp (thO p) = RingHom.id Qb := RingHom.ext fun x => residueMap_constant p x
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
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, comm_h (hO p hM) (hK hM) EK ρK ξ hξ]
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, comm_h (hO p hM) hY EY ρY ξ hξ]
  · refine tr (pb l ((hAct (iO p hM) (thO p)).p b) r) _ _ ?_ ?_ v
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, comm_p (hO p hM) (hK hM) EK b]
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, comm_p (hO p hM) hY EY b]
  · have hz0 : z ≠ 0 := fun e => by
      rw [e, zero_pow (Nat.succ_ne_zero M)] at hz; exact zero_ne_one hz
    obtain ⟨αO, EO⟩ := sAut (hO p hM) (thG p g hd.1 : p.O →+* p.O) (Units.map (thO p : Qb →* p.O) (Units.mk0 z⁻¹ (inv_ne_zero hz0)))
      (by
        change (thO p z⁻¹) ^ (M + 1) = 1
        rw [← map_pow, inv_pow, hz, inv_one, map_one])
      (Subtype.ext (by
        change g DworkFamily.tt * DworkFamily.kc z⁻¹ = DworkFamily.tt
        rw [hg, mul_comm (DworkFamily.kc z), mul_assoc, ← constantHom_apply, ← constantHom_apply, ← map_mul, mul_inv_cancel₀ hz0, map_one, mul_one]))
    have wO : ((Units.map (thO p : Qb →* p.O) (Units.mk0 z⁻¹ (inv_ne_zero hz0)) : p.Oˣ) : p.O) = thO p z⁻¹ := rfl
    rw [wO] at EO
    refine tr (pb l αO r) _ _ ?_ ?_ v
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂]
      refine congrArg (pb l · r) (sq_comm EK EO Eα (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp))
      simp only [Equiv.Perm.one_apply, map_up, map_one]
      by_cases h : k = 0
      · subst h; simp [up_zero]; rfl
      · simp [up_ne _ h]
    · rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂]
      refine congrArg (pb l · r) (sq_comm EY EO Eγ (dec_pi p hd) (fun k => ?_) (by simp))
      simp only [Equiv.Perm.one_apply, map_up]
      by_cases h : k = 0
      · subst h; simp [up_zero, residueMap_constant, hw]
      · simp [up_ne _ h]
end plc
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback
variable {M : ℕ} (hM : 1 ≤ M)

theorem nonempty_place₇ (a : Qb) : Nonempty (MoretBaillyTheory.PlaceOverPoint₂ a) := (MoretBaillyTheory.placeExtension_holds Qb).1 a

include hM in
theorem smoothProper_dworkHypersurface {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)} (hY : Hyp M (dwF M c τ) iY) (hc : c ≠ 0)
    (ht : τ ^ (M + 1) ≠ c) : UnitarySimilitudeShimura.SP (M - 1) (iY ≫ ProjSpace.π Qb M) := by
  have h1 := ((dworkFormJacobianCriterion_holds₂ Qb M hM).1 c τ).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) hc.isUnit
    (Ne.isUnit (sub_ne_zero.2 ht))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds₂ Qb M (M + 1) _ _ iY hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds₂ Qb M hM).1 c τ).1 hY h1
  exact ⟨a, b⟩

variable (l : ℕ) [Fact l.Prime]
theorem allFin_K : AllFin l (xK hM) := by
  obtain ⟨p⟩ := nonempty_place₇ 0
  have h0 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨ιK, -, bK⟩ := gen_map p hM l h0
  have hY := dwH hM (1 : Qb) 0
  obtain ⟨ιY, -, bY⟩ := exists_specialFibre_map_pull_bijective p hM l h0 hY 1 (by simp) (by simp)
  have hF : AllFin l (dwX hM (1 : Qb) 0) := allFin_of_smoothProper (smoothProper_dworkHypersurface hM hY one_ne_zero (by
    rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one))
  intro n r
  have := hF n r
  have h1 : Finite (TorsionEtaleCohomology l (xO p hM) n r) := Finite.of_injective _ (bY n r).1
  exact Finite.of_surjective _ (bK n r).2

instance tlK_fin (r : ℕ) : Module.Finite ℤ_[l] (IntegralAdicCohomology l (xK hM) r) := (allFin_K hM l).fg r
instance instFiniteAuxiliary (r : ℕ) : FiniteDimensional ℚ_[l] ((W l).H (xK hM) r) :=
  Module.Finite.base_change ℤ_[l] ℚ_[l] (IntegralAdicCohomology l (xK hM) r)

variable {n u : ℕ}
theorem symmetrySystem_genericFibre₂ (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (r : ℕ) :
    Sys l n u (Lat l (xK hM) r) (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r) :=
  DworkFamily.DworkGeometryAllRanks.dwork_cohomology_system_field l kcH 1 DworkFamily.tt (iK hM) hM hp hl (hK hM) r inferInstance inferInstance

theorem tt_ne : DworkFamily.tt ≠ 0 := fun e =>
  Polynomial.X_ne_zero (PlaceValuationTraitAnyRank.alg_inj (K := Qb) (e.trans (map_zero _).symm))

theorem constant_inv_pow_eq_one {z : Qb} (hz : z ^ (M + 1) = 1) : (DworkFamily.kc z⁻¹) ^ (M + 1) = 1 := by
  rw [← constantHom_apply, ← map_pow, inv_pow, hz, inv_one, map_one]

theorem z_ne {z : Qb} (hz : z ^ (M + 1) = 1) : z ≠ 0 := fun e => by
  rw [e, zero_pow (Nat.succ_ne_zero M)] at hz; exact zero_ne_one hz

theorem exists_genericFibre_automorphism (g : DworkFamily.GK) {z : Qb} (hz : z ^ (M + 1) = 1) (hg : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    ∃ α : xK hM ⟶ xK hM, ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α := by
  have hz0 := z_ne hz
  obtain ⟨α, hα⟩ := sAut (hK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (Units.map (kcH : Qb →* DworkFamily.Kb) (Units.mk0 z⁻¹ (inv_ne_zero hz0)))
    (constant_inv_pow_eq_one hz) (by
      change g DworkFamily.tt * DworkFamily.kc z⁻¹ = DworkFamily.tt
      rw [hg, mul_comm (DworkFamily.kc z), mul_assoc, ← constantHom_apply, ← constantHom_apply, ← map_mul, mul_inv_cancel₀ hz0, map_one, mul_one])
  exact ⟨α, hα⟩

open Classical in
def aG (g : DworkFamily.GK) : xK hM ⟶ xK hM :=
  if h : ∃ (z : Qb) (α : xK hM ⟶ xK hM), z ^ (M + 1) = 1 ∧ g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt ∧
    ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α then h.choose_spec.choose else 𝟙 _

theorem genericAut_actsByPermSubstitution (g : DworkFamily.GK) {z : Qb} (hz : z ^ (M + 1) = 1) (hg : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 (aG hM g) := by
  have hx : ∃ (z : Qb) (α : xK hM ⟶ xK hM), z ^ (M + 1) = 1 ∧ g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt ∧
      ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 α := by
    obtain ⟨α, hα⟩ := exists_genericFibre_automorphism hM g hz hg
    exact ⟨z, α, hz, hg, hα⟩
  unfold aG
  rw [dif_pos hx]
  obtain ⟨-, h2, h3⟩ := hx.choose_spec.choose_spec
  have : hx.choose = z := constantHom_injective (mul_right_cancel₀ tt_ne (h2.symm.trans hg))
  generalize hx.choose_spec.choose = α at h3 ⊢
  rwa [this] at h3

structure MonodromyElementData (n u : ℕ) (g : DworkFamily.GK) (σ : G) (a : ZMod (M + 1)) (z : Qb) : Prop where
  ov : DworkFamily.Over g σ
  ia : DworkFamily.MemPowersMod (M + 1) n u a
  om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a
  zz : z ^ (M + 1) = 1
  gt : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt

theorem genericAut_actsByPermSubstitution_of_data {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) :
    ActsByPermSubstitution (iK hM) (iK hM) (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z⁻¹)) 1 (aG hM g) := genericAut_actsByPermSubstitution hM g h.zz h.gt

theorem genericAut_mul {n' u' : ℕ} {g g' : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb} (h : MonodromyElementData (M := M) n u g σ a z)
    (h' : MonodromyElementData (M := M) n' u' g' σ' a' z') : aG hM (g * g') = aG hM g ≫ aG hM g' := by
  have hz0 := z_ne h.zz
  have hz0' := z_ne h'.zz
  have e1 : (g * g') DworkFamily.tt = DworkFamily.kc (z * σ z') * DworkFamily.tt := by
    change g (g' DworkFamily.tt) = _
    rw [h'.gt, map_mul, h.gt, h.ov z', ← constantHom_apply, ← constantHom_apply, ← constantHom_apply, map_mul]
    ring
  have e2 : (z * σ z') ^ (M + 1) = 1 := by
    rw [mul_pow, h.zz, one_mul, ← map_pow, h'.zz, map_one]
  have := (iK hM)
  have hm := (hK hM).1
  have c := (genericAut_actsByPermSubstitution_of_data hM h).comp (genericAut_actsByPermSubstitution_of_data hM h')
  have t := genericAut_actsByPermSubstitution hM (g * g') e2 e1
  have s1 : (g : DworkFamily.Kb →+* DworkFamily.Kb).comp (g' : DworkFamily.Kb →+* DworkFamily.Kb) = ((g * g' : DworkFamily.GK) : DworkFamily.Kb →+* DworkFamily.Kb) := rfl
  have s2 : (fun k : Fin (M + 1) => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
      (g : DworkFamily.Kb →+* DworkFamily.Kb) (up (DworkFamily.kc z'⁻¹) k)) = up (DworkFamily.kc (z * σ z')⁻¹) := by
    funext k
    rw [map_up]
    by_cases hk : k = 0
    · subst hk
      simp only [Equiv.Perm.one_apply, up_zero, RingHom.coe_coe, mul_inv, ← constantHom_apply, map_mul, map_inv₀]
      rw [show g (kcH z') = kcH (σ z') from h.ov z']
    · simp [up_ne _ hk]
  rw [s1, s2, mul_one] at c
  exact t.uniq c
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}

theorem up_mulPerm_eq {R : Type} [CommRing R] (w : R) (b : ZMod (M + 1)) (k : Fin (M + 1)) : up w (pm M b k) = up w k := by
  have e : pm M b k = 0 ↔ k = 0 :=
    ⟨fun h => (pm M b).injective (h.trans (mulPerm_apply_zero b).symm), fun h => by rw [h]; exact mulPerm_apply_zero b⟩
  by_cases h : k = 0
  · subst h; rw [mulPerm_apply_zero]
  · rw [up_ne _ h, up_ne _ (mt e.1 h)]

theorem genericAut_comm_permAction {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) (b : ZMod (M + 1)) :
    aG hM g ≫ (aK hM).p b = (aK hM).p b ≫ aG hM g := by
  have := (hK hM).1
  refine sq_comm (genericAut_actsByPermSubstitution_of_data hM h) (isSub_iff.1 (isSub_dwork_permAction (hK hM) kcH b)).2 (isSub_iff.1 (isSub_dwork_permAction (hK hM) kcH b)).2
    (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  rw [up_mulPerm_eq, map_one, mul_one, one_mul]
  rfl

theorem genericAut_comm_diagonalAction {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) {ξ : Fin (M + 1) → Qb}
    (hξ : ξ ∈ DiagonalRootsProdOne M) : aG hM g ≫ (aK hM).h ξ = (aK hM).h (fun k => ξ k ^ a.val) ≫ aG hM g := by
  have := (hK hM).1
  refine sq_comm (genericAut_actsByPermSubstitution_of_data hM h) (isSub_iff.1 (isSub_dwork_diagonalAction (hK hM) kcH ξ hξ)).2
    (isSub_iff.1 (isSub_dwork_diagonalAction (hK hM) kcH _ (hg_pow hξ a.val))).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  have e : (g : DworkFamily.Kb →+* DworkFamily.Kb) (kcH (ξ k)) = kcH (ξ k ^ a.val) := by
    rw [← h.om (ξ k) (hξ.1 k)]
    exact h.ov (ξ k)
  rw [e]
  simp [mul_comm]

variable (l : ℕ) [Fact l.Prime]
theorem genericAut_normalises {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb} (h : MonodromyElementData (M := M) n u g σ a z) (r : ℕ) :
    Nrm l n u (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r) a (pb l (aG hM g) r) :=
  ⟨fun b _ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_permAction hM h], fun ξ hξ => by rw [← cohomologyPullback_comp₂, ← cohomologyPullback_comp₂, genericAut_comm_diagonalAction hM h hξ]⟩

theorem genericAut_one : aG hM 1 = 𝟙 _ := by
  have := (hK hM).1
  have e : (1 : DworkFamily.GK) DworkFamily.tt = DworkFamily.kc 1 * DworkFamily.tt := by
    rw [← constantHom_apply, map_one, one_mul]; rfl
  have c := genericAut_actsByPermSubstitution hM 1 (one_pow _) e
  have s : up (M := M) (DworkFamily.kc (1 : Qb)⁻¹) = fun _ => 1 := by
    funext k
    by_cases hk : k = 0
    · subst hk; rw [up_zero, inv_one, ← constantHom_apply, map_one]
    · rw [up_ne _ hk]
  rw [s] at c
  exact c.uniq ActsByPermSubstitution.id'

theorem g0_inv (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : MonodromyElementData (M := M) n u g σ a z) : ∃ a' : ZMod (M + 1), a * a' = 1 ∧ MonodromyElementData (M := M) n u g⁻¹ σ⁻¹ a' (σ⁻¹ z⁻¹) := by
  obtain ⟨i, hi, e⟩ := h.ia
  have h1 : a * (u : ZMod (M + 1)) ^ (n - i) = 1 := by
    rw [e, ← pow_add, Nat.add_sub_cancel' hi.le, ← hp.ord, pow_orderOf_eq_one]
  have hov : DworkFamily.Over g⁻¹ σ⁻¹ := fun x => by
    apply g.injective
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, h.ov]
    congr 1
    exact ((σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply x).symm
  refine ⟨_, h1, hov, memPowersMod_of_mul_eq_one₂ hp h.ia h1, fun ζ hζ => ?_, ?_, ?_⟩
  · apply σ.injective
    change σ (σ⁻¹ ζ) = σ _
    have s1 : σ (σ⁻¹ ζ) = ζ := (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply ζ
    rw [s1, map_pow, h.om ζ hζ, ← pow_mul]
    set a' := (u : ZMod (M + 1)) ^ (n - i)
    have h2 : a.val * a'.val ≡ 1 [MOD M + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa using h1
    have h3 := pow_eq_pow_mod (a.val * a'.val) hζ
    rw [h3, h2, ← pow_eq_pow_mod 1 hζ, pow_one]
  · rw [← map_pow, inv_pow, h.zz, inv_one, map_one]
  · apply g.injective
    change _ = g (DworkFamily.kc _ * DworkFamily.tt)
    change g (g.symm _) = _
    rw [RingEquiv.apply_symm_apply, map_mul, h.gt]
    have s2 : g (DworkFamily.kc (σ⁻¹ z⁻¹)) = DworkFamily.kc z⁻¹ := by
      rw [h.ov]
      congr 1
      exact (σ : Qb ≃ₐ[ℚ] Qb).apply_symm_apply _
    rw [s2, ← mul_assoc, ← constantHom_apply, ← constantHom_apply, ← map_mul, inv_mul_cancel₀ (z_ne h.zz), map_one, one_mul]

theorem genericAut_inv (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {g : DworkFamily.GK} {σ : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (h : MonodromyElementData (M := M) n u g σ a z) (h' : MonodromyElementData (M := M) n u g⁻¹ σ⁻¹ a' z') :
    aG hM g ≫ aG hM g⁻¹ = 𝟙 _ ∧ aG hM g⁻¹ ≫ aG hM g = 𝟙 _ := by
  rw [← genericAut_mul hM h h', ← genericAut_mul hM h' h, mul_inv_cancel, inv_mul_cancel]
  exact ⟨genericAut_one hM, genericAut_one hM⟩

variable (j : Qb →+* Ql l)
abbrev GenericFibreLatticeAllRanks (r : ℕ) : Submodule (Ol l) (V l (xK hM) r) :=
  SymmetrisedEigenlattice₂ l j n u (Lat l (xK hM) r) (fun ξ => pb l ((aK hM).h ξ) r) (fun b => pb l ((aK hM).p b) r)

theorem lin3G (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) {g : DworkFamily.GK} {σ : G} {a : ZMod (M + 1)} {z : Qb}
    (h : MonodromyElementData (M := M) n u g σ a z) (r : ℕ) :
    Stab l (GenericFibreLatticeAllRanks hM l j (n := n) (u := u) r) (pb l (aG hM g) r) ∧ ∃ a', a * a' = 1 ∧ DworkFamily.MemPowersMod (M + 1) n u a' ∧
    ∀ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (GenericFibreLatticeAllRanks hM l j (n := n) (u := u) r)),
    ((mxB l b (pb l (aG hM g) r)).val.map (algebraMap (Ol l) (Ql l))).trace =
      LinearMap.trace (Ql l) (V l (xK hM) r) ((pb l ((aK hM).p a') r) ∘ₗ pb l (aG hM g) r ∘ₗ
        CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (fun ξ => pb l ((aK hM).h ξ) r)) := by
  obtain ⟨a', e, h'⟩ := g0_inv hp h
  obtain ⟨i1, i2⟩ := genericAut_inv hM hp h h'
  have t := symmetrisedLatticeAutTrace_of_free₂ eigenProjectorBasicFacts_holds₂ symmetrisedLatticeFree_holds₂ l j a a' (pb l (aG hM g) r) (pb l (aG hM g⁻¹) r) (symmetrySystem_genericFibre₂ hM l hp hl r) h.ia e
    (genericAut_normalises hM l h r) (genericAut_normalises hM l h' r) (by rw [← cohomologyPullback_comp₂, i1]; exact cohomologyPullback_id₂ l _ r)
    (by rw [← cohomologyPullback_comp₂, i2]; exact cohomologyPullback_id₂ l _ r) (fun v hv => pullback_mem_lattice₂ l _ r v hv) (fun v hv => pullback_mem_lattice₂ l _ r v hv)
  exact ⟨t.1, a', e, h'.ia, fun b => t.2 b⟩
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser EigenProjectorConjugation
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)

theorem finrank_symmetrised_generic_eq_fibre (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {Y : Scheme.{0}} {A : Act M Y} {r : ℕ}
    (e : V l Y r ≃ₗ[Ql l] V l (xK hM) r) (hL : ∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l Y r)
    (hD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l (A.h ξ) r v))
    (hP : ∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l (A.p b) r v)) :
    Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) =
      Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l A j (DworkFamily.labelNat (M + 1) n u) n u r) := by
  have h9 := (symmetrySystemTransport_holds₂ l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).1
  have : (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = (SymmetrisedEigenspaceAllRanks l A j (DworkFamily.labelNat (M + 1) n u) n u r).map e.toLinearMap := by
    ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    constructor
    · intro h
      exact ⟨v, (h9 v).1 h, rfl⟩
    · rintro ⟨v', h', e'⟩
      have : v' = v := e.injective e'
      subst this
      exact (h9 _).2 h'
  rw [this]
  exact LinearEquiv.finrank_map_eq e _

theorem link_E {Y : Scheme.{0}} {A : Act M Y} {r : ℕ} (e : V l Y r ≃ₗ[Ql l] V l (xK hM) r)
    (hD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l (A.h ξ) r v)) :
    Ech l (aK hM) j (DworkFamily.labelNat (M + 1) n u) r = 0 ↔ Ech l A j (DworkFamily.labelNat (M + 1) n u) r = 0 := by
  have h := conj_eigenProjector₂ l j (DworkFamily.labelNat (M + 1) n u) e hD
  change CharacterProjector₂ l j _ _ = 0 ↔ CharacterProjector₂ l j _ _ = 0
  rw [← h]
  constructor
  · intro h0
    exact (LinearEquiv.conj e).injective (by rw [h0, map_zero])
  · intro h0
    rw [h0, map_zero]

theorem exists_unit_pow_succ_eq₂ (c : Qb) (hc : c ≠ 0) : ∃ w : Qbˣ, c = (w : Qb) ^ (M + 1) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos M)
  have : w ≠ 0 := fun e => hc (by rw [← hw, e, zero_pow (Nat.succ_ne_zero M)])
  exact ⟨Units.mk0 w this, hw.symm⟩

theorem link_f (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (c τ : Qb) (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (r : ℕ) :
    ∃ e : V l (geometricDworkFibreAllRanks hM n u c τ) r ≃ₗ[Ql l] V l (xK hM) r, (∀ v, e v ∈ Lat l (xK hM) r ↔ v ∈ Lat l _ r) ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, pb l ((aK hM).h ξ) r (e v) = e (pb l ((fA hM n u c τ).h ξ) r v)) ∧
      (∀ b v, pb l ((aK hM).p b) r (e v) = e (pb l ((fA hM n u c τ).p b) r v)) := by
  obtain ⟨w, hw⟩ := exists_unit_pow_succ_eq₂ (M := M) c hc
  have hw0 : (w : Qb) ≠ 0 := w.ne_zero
  have h1 : (τ / w) ^ (M + 1) ≠ 1 := fun e => ht (by
    rw [div_pow, ← hw] at e
    exact (div_eq_one_iff_eq hc).1 e)
  obtain ⟨p⟩ := nonempty_place₇ (τ / w)
  obtain ⟨e, a, b, d, -⟩ := link l p hM h1 (iqH hM n u c τ) w hw (by field_simp) r
  exact ⟨e, a, b, d⟩

variable {l j}
theorem dwork_rank_vanishing_of_fermat_allRanks (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) : T.DworkFibreRankHyp l hM n u j := by
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  intro c τ hc ht
  have K1 : ∀ r, ∃ e : V l (geometricDworkFibreAllRanks hM n u 1 0) r ≃ₗ[Ql l] V l (xK hM) r, _ := fun r => link_f hM l hp 1 0 one_ne_zero h00 r
  refine ⟨?_, fun r hr => ?_⟩
  · obtain ⟨e, a, b, d⟩ := K1 (M - 1)
    obtain ⟨e', a', b', d'⟩ := link_f hM l hp c τ hc ht (M - 1)
    rw [← finrank_symmetrised_generic_eq_fibre hM l j hp e' a' b' d', finrank_symmetrised_generic_eq_fibre hM l j hp e a b d]
    exact h0.1
  · obtain ⟨e, a, b, d⟩ := K1 r
    obtain ⟨e', a', b', d'⟩ := link_f hM l hp c τ hc ht r
    exact (link_E hM l j e' b').1 ((link_E hM l j e b).2 (h0.2 r hr))
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback SymmetrisedLatticeStabiliser EigenProjectorConjugation
variable {M : ℕ} (hM : 1 ≤ M) {n u : ℕ}

theorem pow_congr {ζ : Qb} (hζ : ζ ^ (M + 1) = 1) {x y : ℕ} (h : (x : ZMod (M + 1)) = y) : ζ ^ x = ζ ^ y := by
  rw [pow_eq_pow_mod x hζ, pow_eq_pow_mod y hζ, (ZMod.natCast_eq_natCast_iff' _ _ _).1 h]

theorem mem_gal_K0_succ_of_actsOnRootsOfUnityByPow (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {σ : G} {a : ZMod (M + 1)} (ia : DworkFamily.MemPowersMod (M + 1) n u a)
    (om : DworkFamily.ActsOnRootsOfUnityByPow (M + 1) σ a) : σ ∈ Gal (DworkFamily.K0 (M + 1) n u) := by
  refine mem_Gal.2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨ζ, hζ, rfl⟩ := hx
    obtain ⟨i, hi, rfl⟩ := ia
    have hu : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hp.ord, pow_orderOf_eq_one]
    have s := sum_shift (n := n) (fun m => ζ ^ (u ^ m)) (fun m => pow_congr hζ (by
      push_cast
      rw [pow_add, hu, mul_one])) i
    rw [map_sum, ← s]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_pow, om ζ hζ, ← pow_mul]
    refine pow_congr hζ ?_
    simp [pow_add, mul_comm]
  | algebraMap x => exact σ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem mem_k0 {σ : G} (h : σ ∈ Gal (DworkFamily.K0 (M + 1) n u)) {c τ : Qb} (hc : σ c = c) (ht : σ τ = τ) :
    σ ∈ Gal (k0 (M := M) n u c τ) := by
  refine mem_Gal.2 fun x hx => ?_
  have hle : k0 (M := M) n u c τ ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    refine sup_le (fun y hy => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · rintro ⟨f, hf⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have e : σ y = y := mem_Gal.1 h y hy
      have : ∀ k : ℤ, (σ ^ k) y = y := fun k => by
        have : (σ ^ k) ∈ Gal (DworkFamily.K0 (M + 1) n u) := zpow_mem h k
        exact mem_Gal.1 this y hy
      exact this k
    · intro y hy
      have e : σ y = y := by
        rcases hy with rfl | rfl
        · exact hc
        · exact ht
      rintro ⟨f, hf⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hs : σ ∈ MulAction.stabilizer G y := e
      exact (zpow_mem hs k : σ ^ k ∈ MulAction.stabilizer G y)
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ (Subgroup.mem_zpowers σ)

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
theorem dec_t {g : DworkFamily.GK} {σ : G} {z : Qb} (hd : MoretBaillyTheory.DecOn p g Set.univ σ) (h : g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt) :
    σ t0 = z * t0 := by
  have e := RingHom.congr_fun (dec_pi p hd) (tO p)
  have e2 : thG p g hd.1 (tO p) = thO p z * tO p := Subtype.ext h
  simp only [RingHom.comp_apply, RingHom.coe_coe, residueMap_parameter] at e
  rw [e2, map_mul, residueMap_constant, residueMap_parameter] at e
  exact e.symm

theorem g0_of {g : DworkFamily.GK} {σ : G} (hd : MoretBaillyTheory.DecOn p g Set.univ σ) (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) :
    ∃ a z, MonodromyElementData (M := M) n u g σ a z := by
  obtain ⟨σ', a, z, ho, ia, om, hz, ht⟩ := hg
  have e : σ' = σ := AlgEquiv.ext fun x => constantHom_injective ((ho x).symm.trans (hd.2 x (Set.mem_univ x)))
  subst e
  exact ⟨a, z, ho, ia, om, hz, ht⟩
end plc

theorem chosenBasis_eq_some_of_nonempty (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} (A : Act M X) (j : Qb →+* Ql l) (a : Fin (M + 1) → ℕ) (r : ℕ)
    (h : Nonempty (Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l A j a n u r))) : ∃ b, bs l A j a n u r = some b := by
  unfold bs
  split_ifs
  exact ⟨_, rfl⟩
  exact ⟨_, rfl⟩

variable (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l)

theorem chosenBasis_eq_some_of_finrank {X : Scheme.{0}} {A : Act M X} {r : ℕ}
    (s : Sys l n u (Lat l X r) (fun ξ => pb l (A.h ξ) r) (fun b => pb l (A.p b) r))
    (hn : Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l A j (DworkFamily.labelNat (M + 1) n u) n u r) = n) :
    ∃ b, bs l A j (DworkFamily.labelNat (M + 1) n u) n u r = some b := by
  refine chosenBasis_eq_some_of_nonempty l A j _ r ?_
  obtain ⟨b⟩ := (symmetrisedLatticeFree_holds₂ l j s).1
  exact ⟨b.reindex (finCongr hn)⟩

theorem stab_pull {W W' : Type} [AddCommGroup W] [Module (Ql l) W] [AddCommGroup W'] [Module (Ql l) W']
    {L : Submodule (Ol l) W} {L' : Submodule (Ol l) W'} {T : W →ₗ[Ql l] W} {T' : W' →ₗ[Ql l] W'} (e : W ≃ₗ[Ql l] W')
    (he : ∀ v, e v ∈ L' ↔ v ∈ L) (hT : ∀ v, T' (e v) = e (T v)) (h : Stab l L' T') : Stab l L T := by
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩, fun v => ?_⟩
  · apply e.injective
    apply h.1.1
    rw [hT, hT, hxy]
  · obtain ⟨x, hx⟩ := h.1.2 (e y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, e.injective (by rw [← hT, hx])⟩
  · rw [← he, ← hT, h.2, he]

def integralMonodromy₂ (n u : ℕ) (g : DworkFamily.GK) : GL (Fin n) (Ol l) :=
  mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) (pb l (aG hM g) (M - 1))
def residualMonodromy₂ (n u : ℕ) (g : DworkFamily.GK) : GL (Fin n) (kl l) := DworkFamily.rd (integralMonodromy₂ hM l j n u g)

variable {l j}
variable (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j)
include hp hl h0

theorem finrank_symmetrised_genericFibre₂ (r : ℕ) (hr : r = M - 1) :
    Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u r) = n := by
  subst hr
  have h00 : (0 : Qb) ^ (M + 1) ≠ 1 := by rw [zero_pow (Nat.succ_ne_zero M)]; exact zero_ne_one
  obtain ⟨e, a, b, d⟩ := link_f hM l hp 1 0 one_ne_zero h00 (M - 1)
  rw [finrank_symmetrised_generic_eq_fibre hM l j hp e a b d]
  exact h0.1

theorem bsK : ∃ b, bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b :=
  chosenBasis_eq_some_of_finrank l j (symmetrySystem_genericFibre₂ hM l hp hl _) (finrank_symmetrised_genericFibre₂ hM hp hl h0 _ rfl)

theorem mat_eq {b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlatticeAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1))}
    (hb : bs l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) = some b) (T : V l (xK hM) (M - 1) →ₗ[Ql l] _) :
    mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T = mxB l b T := by
  unfold mat mxO
  rw [hb]
  rfl

theorem mul_O {g g' : DworkFamily.GK} (hg : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g) (hg' : DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g') :
    integralMonodromy₂ hM l j n u (g * g') = integralMonodromy₂ hM l j n u g * integralMonodromy₂ hM l j n u g' := by
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hg'
  have d : MonodromyElementData (M := M) n u g σ a z := ⟨ho, ia, om, hz, ht⟩
  have d' : MonodromyElementData (M := M) n u g' σ' a' z' := ⟨ho', ia', om', hz', ht'⟩
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  unfold integralMonodromy₂
  rw [mat_eq hM hp hl h0 hb, mat_eq hM hp hl h0 hb, mat_eq hM hp hl h0 hb, genericAut_mul hM d d', cohomologyPullback_comp₂]
  exact (latticeMatrixMultiplicativity_holds₂ l b b).1 _ _ (lin3G hM l j hp hl d _).1 (lin3G hM l j hp hl d' _).1

theorem genericFibre_matrix_conj_fibre {c τ : Qb} (hc : c ≠ 0) (ht : τ ^ (M + 1) ≠ c) (hd : T.DworkFibreRankHyp l hM n u j)
    (e : V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) ≃ₗ[Ql l] V l (xK hM) (M - 1))
    (hL : ∀ v, e v ∈ Lat l (xK hM) (M - 1) ↔ v ∈ Lat l _ (M - 1))
    (hD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, pb l ((aK hM).h ξ) (M - 1) (e v) = e (pb l ((fA hM n u c τ).h ξ) (M - 1) v))
    (hP : ∀ b v, pb l ((aK hM).p b) (M - 1) (e v) = e (pb l ((fA hM n u c τ).p b) (M - 1) v)) :
    ∃ X : GL (Fin n) (Ol l), ∀ (T : V l (geometricDworkFibreAllRanks hM n u c τ) (M - 1) →ₗ[Ql l] _) (T' : V l (xK hM) (M - 1) →ₗ[Ql l] _),
      Stab l (GenericFibreLatticeAllRanks hM l j (n := n) (u := u) (M - 1)) T' → (∀ v, T' (e v) = e (T v)) →
      mat l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) T' =
        X * fm l hM n u j c τ T * X⁻¹ := by
  obtain ⟨bK, hbK⟩ := bsK hM hp hl h0
  have hF : AllFin l (geometricDworkFibreAllRanks hM n u c τ) := allFin_of_smoothProper (smoothProper_dworkHypersurface hM (iqH hM n u c τ) hc ht)
  have s := fun (_ : Unit) => DworkFamily.DworkGeometryAllRanks.dwork_cohomology_system_field l (RingHom.id Qb) c τ (iq hM n u c τ) hM hp hl (iqH hM n u c τ) (M - 1)
    (hF.fg _) (by
      have := hF.fg (M - 1)
      exact Module.Finite.base_change ℤ_[l] ℚ_[l] (IntegralAdicCohomology l (geometricDworkFibreAllRanks hM n u c τ) (M - 1)))
  obtain ⟨bY, hbY⟩ := chosenBasis_eq_some_of_finrank l j (A := fA hM n u c τ) (s ()) (hd c τ hc ht).1
  have h9 := (symmetrySystemTransport_holds₂ l (n := n) (u := u) j e hL hD (fun b _ v => hP b v)).2
  obtain ⟨X, hX⟩ := ((latticeMatrixMultiplicativity_holds₂ l bY bK).2.2.2 e h9)
  refine ⟨X, fun T T' hs hT => ?_⟩
  rw [mat_eq hM hp hl h0 hbK]
  have : fm l hM n u j c τ T = mxB l bY T := by
    unfold fm mat mxO
    rw [hbY]
    rfl
  rw [this]
  exact hX T T' (stab_pull l e h9 hT hs) hT
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.DworkGenericFibre DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice

def ReductionRankSubOneLe : Prop := ∀ (l : ℕ) [Fact l.Prime] (n : ℕ) (A : GL (Fin n) (Ol l)),
  ((DworkFamily.rd A).val - 1).rank ≤ ((DworkFamily.gn A).val - 1).rank

def PicardLefschetzEllAdic : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt → ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1).rank ≤ 1

def PointwiseFixedSubspaceExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ∃ W : Submodule (Ql l) (V l (xK hM) (M - 1)), (∀ w ∈ W, pb l (aG hM g) (M - 1) w = w) ∧
      Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) ≤
        Module.finrank (Ql l) ↥(W ⊓ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) + 1

def PicardLefschetzEllAdicOfCore : Prop := PointwiseFixedSubspaceExists → PicardLefschetzEllAdic
def FamilyPicardLefschetzOfEllAdic : Prop := ReductionRankSubOneLe → PicardLefschetzEllAdic → DworkFamilyPicardLefschetz

def PicardLefschetzUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1).rank ≤ 1 ∧ ((DworkFamily.gn (integralMonodromy₂ hM l j n u g)).val - 1) ^ 2 = 0

def VanishingSubspaceUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (M : ℕ) (hM : 1 ≤ M) (n u : ℕ), DworkFamily.IsDworkParameterAnyRank (M + 1) n u →
  ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) (g : DworkFamily.GK), t0 ^ (M + 1) = 1 →
    MoretBaillyTheory.DecOn p g Set.univ id → g DworkFamily.tt = DworkFamily.tt →
    ∃ W : Submodule (Ql l) (V l (xK hM) (M - 1)), (∀ w ∈ W, pb l (aG hM g) (M - 1) w = w) ∧
      Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) ≤
        Module.finrank (Ql l) ↥(W ⊓ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) + 1 ∧
      ∀ v ∈ SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1), pb l (aG hM g) (M - 1) v - v ∈ W

def PicardLefschetzOfVanishingSubspace : Prop := VanishingSubspaceUnipotent → PicardLefschetzUnipotent
def UnipotentFamilyOfPicardLefschetz : Prop := ReductionRankSubOneLe → PicardLefschetzUnipotent → DworkFamilyPicardLefschetzUnipotent

end DworkFamily.DworkPicardLefschetz
end
end
section
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace T
open DworkGenericFibre AutomorphyLiftingStatement CharactersWithLocalConditions
def ResidualActionContinuity (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  DworkFamily.IsDworkParameterAnyRank (M + 1) n u → ¬ l ∣ M + 1 → T.FermatFibreRankVanishing l hM n u j → ∃ S : Finset DworkFamily.Kb, ∀ g h, DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u g →
    DworkFamily.ScalesParameterByRootOfUnity (M + 1) n u h → (∀ y ∈ S, g y = h y) → residualMonodromy₂ hM l j n u g = residualMonodromy₂ hM l j n u h
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Red

theorem exists_scale {K : Type*} [Field K] (V : ValuationSubring K) {ι : Type*} [Finite ι] (c : ι → K)
    (h : ∃ i, c i ≠ 0) : ∃ i0, c i0 ≠ 0 ∧ ∀ i, c i / c i0 ∈ V := by
  obtain ⟨i1, h1⟩ := h
  have : Nonempty ι := ⟨i1⟩
  obtain ⟨i0, h0⟩ := Finite.exists_max (fun i => V.valuation (c i))
  have hne : c i0 ≠ 0 := by
    intro hz
    have := h0 i1
    simp only [hz, map_zero, le_zero_iff, map_eq_zero] at this
    exact h1 this
  refine ⟨i0, hne, fun i => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (h0 i) zero_le

theorem linearIndependent_col_fractionField_of_residue {K : Type*} [Field K] (V : ValuationSubring K) {m n s : Type*} [Fintype m] [Fintype s]
    (B : Matrix m n V) (σ : s → n)
    (h : LinearIndependent (IsLocalRing.ResidueField V)
      (fun i => (B.map (IsLocalRing.residue V)).col (σ i))) :
    LinearIndependent K (fun i => (B.map (algebraMap V K)).col (σ i)) := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, hd⟩ := exists_scale V c hcon
  let d : s → V := fun i => ⟨c i / c i0, hd i⟩
  have hrow : ∀ r, ∑ i, d i * B r (σ i) = 0 := by
    intro r
    apply Subtype.ext
    have := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Matrix.map_apply,
      Pi.zero_apply] at this
    have h2 : ∑ i, (c i / c i0) * (B r (σ i) : K) = (∑ i, c i * (B r (σ i) : K)) / c i0 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i, c i * (B r (σ i) : K) = 0 := this
    rw [AddSubmonoidClass.coe_finsetSum]
    change ∑ i, (c i / c i0) * (B r (σ i) : K) = 0
    rw [h2, h3, zero_div]
  have hz := h (fun i => IsLocalRing.residue V (d i)) (by
    funext r
    have := congrArg (IsLocalRing.residue V) (hrow r)
    simpa [map_sum, Matrix.col_apply] using this)
  have h1 : d i0 = 1 := Subtype.ext (by simp [d, hi0])
  have := hz i0
  rw [h1, map_one] at this
  exact one_ne_zero this

theorem rank_le {K : Type*} [Field K] (V : ValuationSubring K) {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n V) :
    (B.map (IsLocalRing.residue V)).rank ≤ (B.map (algebraMap V K)).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (IsLocalRing.ResidueField V)
    (Set.range (B.map (IsLocalRing.residue V)).col)
  choose σ hσ using hf
  have hfe : f = fun i => (B.map (IsLocalRing.residue V)).col (σ i) := funext fun i => (hσ i).symm
  rw [hfe] at hli
  have hl := linearIndependent_col_fractionField_of_residue (K := K) V B σ hli
  have hc := finrank_span_eq_card hl
  rw [Fintype.card_fin] at hc
  rw [← hc]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨σ i, rfl⟩

end DworkFamily.DworkPicardLefschetz.Red

namespace DworkFamily.DworkPicardLefschetz

theorem red : ReductionRankSubOneLe := by
  intro l _ n A
  have h := Red.rank_le (K := Ql l) (Ol l) (A.val - 1)
  have e1 : (DworkFamily.rd A).val - 1 = (A.val - 1).map (IsLocalRing.residue (Ol l)) := by
    change (IsLocalRing.residue (Ol l)).mapMatrix A.val - 1 = (IsLocalRing.residue (Ol l)).mapMatrix (A.val - 1)
    rw [map_sub, map_one]
  have e2 : (DworkFamily.gn A).val - 1 = (A.val - 1).map (algebraMap (Ol l) (Ql l)) := by
    change (algebraMap (Ol l) (Ql l)).mapMatrix A.val - 1 = (algebraMap (Ol l) (Ql l)).mapMatrix (A.val - 1)
    rw [map_sub, map_one]
  rw [e1, e2]
  exact h

end DworkFamily.DworkPicardLefschetz

end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback DworkGenericFibre
variable {M : ℕ} (hM : 1 ≤ M)

abbrev F0 : IntermediateField ℚ DworkFamily.Kb := IntermediateField.adjoin ℚ ({DworkFamily.tt} : Set DworkFamily.Kb)
def t0 : F0 := ⟨DworkFamily.tt, IntermediateField.subset_adjoin _ _ rfl⟩

theorem tt_pow : DworkFamily.tt ^ (M + 1) ≠ 1 := fun e => by
  have h : algebraMap (Polynomial Qb) DworkFamily.Kb (Polynomial.X ^ (M + 1)) = algebraMap (Polynomial Qb) DworkFamily.Kb 1 := by
    rw [map_pow, map_one]
    exact e
  have h2 := congrArg Polynomial.natDegree (PlaceValuationTraitAnyRank.alg_inj (K := Qb) h)
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  omega

theorem t0_pow : t0 ^ (M + 1) ≠ 1 := fun e => tt_pow (M := M) (by
  have := congrArg (algebraMap F0 DworkFamily.Kb) e
  rwa [map_pow, map_one] at this)

include hM in
theorem sp0 : UnitarySimilitudeShimura.SP (M - 1) (dwI hM (1 : F0) t0 ≫ ProjSpace.π F0 M) := by
  have h1 := ((dworkFormJacobianCriterion_holds₂ F0 M hM).1 1 t0).2 (Ne.isUnit (Nat.cast_ne_zero.2 (Nat.succ_ne_zero M))) isUnit_one
    (Ne.isUnit (sub_ne_zero.2 t0_pow))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds₂ F0 M (M + 1) _ _ (dwI hM (1 : F0) t0) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds₂ F0 M hM).1 1 t0).1
    (dwH hM (1 : F0) t0) h1
  exact ⟨a, b⟩

theorem agree_F0 {g h : DworkFamily.GK} (ht : g DworkFamily.tt = h DworkFamily.tt) {x : DworkFamily.Kb} (hx : x ∈ F0) : g x = h x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
  | algebraMap x => rw [eq_ratCast (algebraMap ℚ DworkFamily.Kb) x, map_ratCast, map_ratCast]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem specMap_comp_specMap₈ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ψ : A →+* B) (φ : B →+* C) :
    UnitarySimilitudeShimura.spectrumMap₂ φ ≫ UnitarySimilitudeShimura.spectrumMap₂ ψ = UnitarySimilitudeShimura.spectrumMap₂ (φ.comp ψ) := by
  simp only [UnitarySimilitudeShimura.spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem fin_gen (E : IntermediateField F0 DworkFamily.Kb) [FiniteDimensional F0 E] : ∃ S : Finset DworkFamily.Kb, ∀ g h : DworkFamily.GK,
    g DworkFamily.tt = h DworkFamily.tt → (∀ y ∈ S, g y = h y) → ∀ e : E, g e = h e := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule F0 E).FG)
  refine ⟨s.image Subtype.val, fun g h ht hy e => ?_⟩
  have he : e ∈ Submodule.span F0 (s : Set E) := hs ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem x hx => exact hy _ (Finset.mem_image_of_mem _ hx)
  | zero => simp
  | add x y _ _ hx hy => simp only [AddMemClass.coe_add, map_add, hx, hy]
  | smul a x _ hx =>
    have e1 : ((a • x : E) : DworkFamily.Kb) = (a : DworkFamily.Kb) * (x : DworkFamily.Kb) := rfl
    rw [e1, map_mul, map_mul, hx, agree_F0 ht a.2]

variable (l : ℕ) [Fact l.Prime]

theorem dsc (hA : T.AlgebraicOverRatFuncFieldAnyRank) (r : ℕ) (x : TorsionEtaleCohomology l (xK hM) 1 r) : ∃ S : Finset DworkFamily.Kb, ∀ (g h : DworkFamily.GK) (z z' : Qb),
    z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt → h DworkFamily.tt = DworkFamily.kc z' * DworkFamily.tt →
    (∀ y ∈ S, g y = h y) → ConstantSheafCohomology.pull (aG hM g) (Zn l 1) r x = ConstantSheafCohomology.pull (aG hM h) (Zn l 1) r x := by
  classical
  haveI : Algebra.IsAlgebraic F0 DworkFamily.Kb := hA
  haveI : IsQuasiCompactSeparated (dwX hM (1 : F0) t0) := qs_of_sp_structureMap (sp0 hM)
  obtain ⟨a, ha, hE, hs⟩ := lvl (dwH hM (1 : F0) t0) (algebraMap F0 DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM)
    (1 : DworkFamily.Kbˣ) (by simp) (by simp; rfl)
  obtain ⟨E, T, π, y, hy, hp⟩ := ConstantSheafCohomology.descend (k := F0) (K := DworkFamily.Kb) (dwI hM (1 : F0) t0 ≫ ProjSpace.π F0 M) (Zn l 1) r
    (ConstantSheafCohomology.pull (inv a) (Zn l 1) r x)
  haveI := E.2
  obtain ⟨S, hS⟩ := fin_gen E.1
  have hx : ConstantSheafCohomology.pull (a ≫ π) (Zn l 1) r y = x := by
    rw [ConstantSheafCohomology.pull_comp, LinearMap.comp_apply, hy, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, IsIso.hom_inv_id, ConstantSheafCohomology.pull_id]
    rfl
  have hm := (dwH hM (1 : F0) t0).1
  have key : ∀ (g : DworkFamily.GK) (z : Qb), z ^ (M + 1) = 1 → g DworkFamily.tt = DworkFamily.kc z * DworkFamily.tt →
      (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
        iK hM ≫ ProjSpace.π DworkFamily.Kb M ≫ UnitarySimilitudeShimura.spectrumMap₂ ((g : DworkFamily.Kb →+* DworkFamily.Kb).comp (algebraMap E.1 DworkFamily.Kb)) := by
    intro g z hz hg
    have e0 : UnitarySimilitudeShimura.spectrumMap₂ ((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb) = 𝟙 _ := specMap_ringHom_id₄
    rw [e0, Category.comp_id] at hs
    rw [Category.assoc, reassoc_of% hs, reassoc_of% (genericAut_actsByPermSubstitution hM g hz hg).1, specMap_comp_specMap₈]
  refine ⟨insert DworkFamily.tt S, fun g h z z' hz hz' hg hh hy => ?_⟩
  have ht : g DworkFamily.tt = h DworkFamily.tt := hy _ (Finset.mem_insert_self _ _)
  have hyS : ∀ y ∈ S, g y = h y := fun y m => hy y (Finset.mem_insert_of_mem m)
  have hzz : z = z' := constantHom_injective (mul_right_cancel₀ tt_ne ((hg.symm.trans ht).trans hh))
  subst hzz
  have h1 : (aG hM g ≫ a) ≫ pullback.fst _ _ = (aG hM h ≫ a) ≫ pullback.fst _ _ := by
    have c1 := (genericAut_actsByPermSubstitution hM g hz hg).comp hE
    have c2 := (genericAut_actsByPermSubstitution hM h hz hh).comp hE
    have e1 : (g : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) = (h : DworkFamily.Kb →+* DworkFamily.Kb).comp (((RingEquiv.refl DworkFamily.Kb : DworkFamily.Kb ≃+* DworkFamily.Kb) : DworkFamily.Kb →+* DworkFamily.Kb).comp
        (algebraMap F0 DworkFamily.Kb)) := RingHom.ext fun x => agree_F0 ht x.2
    have e2 : (fun k : Fin (M + 1) => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (g : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k)) = fun k => up (DworkFamily.kc z⁻¹) ((1 : Equiv.Perm (Fin (M + 1))) k) *
        (h : DworkFamily.Kb →+* DworkFamily.Kb) (up ((1 : DworkFamily.Kbˣ) : DworkFamily.Kb) k) := by
      funext k
      rw [map_up, map_up]
      simp
    rw [e1, e2] at c1
    simpa only [Category.assoc] using c1.uniq c2
  have h2 : (aG hM g ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) =
      (aG hM h ≫ a) ≫ pullback.snd _ _ ≫ UnitarySimilitudeShimura.spectrumMap₂ (algebraMap E.1 DworkFamily.Kb) := by
    rw [key g z hz hg, key h z hz hh]
    congr 3
    exact RingHom.ext fun e => hS g h ht hyS e
  have h3 := hp _ _ h1 h2
  rw [← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ConstantSheafCohomology.pull_comp, ← ConstantSheafCohomology.pull_comp]
  simp only [Category.assoc] at h3 ⊢
  rw [h3]
end DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
end
end
