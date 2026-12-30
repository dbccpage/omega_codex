import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.DimensionCount
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem mem_OE_iff_mem_ints (E : PField p) (x : PadicAlgCl p) : x ∈ LocalLiftingRing.OE E ↔ x ∈ IntegerSubring₂ E := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, ComplementsTheory.TC9.mem_ladicClosureIntegers_iff.mp b⟩
  · rintro ⟨a, b⟩
    exact ⟨a, ComplementsTheory.TC9.mem_ladicClosureIntegers_iff.mpr b⟩

def IntegersRingEquiv (E : PField p) : LocalLiftingRing.OE E ≃+* IntegerSubring₂ E :=
  RingEquiv.subringCongr (Subring.ext (mem_OE_iff_mem_ints E))

@[simp] theorem integersRingEquiv_val (E : PField p) (o : LocalLiftingRing.OE E) : ((IntegersRingEquiv E o : IntegerSubring₂ E) : PadicAlgCl p) = o := rfl

theorem not_isUnit_of_norm_lt_one {E : PField p} (o : IntegerSubring₂ E) (h : ‖(o : PadicAlgCl p)‖ < 1) : ¬ IsUnit o := by
  rintro ⟨u, rfl⟩
  have e := congrArg (fun x : IntegerSubring₂ E => ‖(x : PadicAlgCl p)‖) u.mul_inv
  simp only [Subring.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at e
  have h2 : ‖((u⁻¹ : (IntegerSubring₂ E)ˣ) : PadicAlgCl p)‖ ≤ 1 := (u⁻¹ : (IntegerSubring₂ E)ˣ).val.2.2
  have h3 : 0 ≤ ‖((u : IntegerSubring₂ E) : PadicAlgCl p)‖ := norm_nonneg _
  nlinarith

section
variable {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

@[reducible] def KisinRingAlgebra (kr : KisinCrystallineLiftingRing 𝒦 n m E) : Algebra (LocalLiftingRing.OE E) kr.R :=
  ((algebraMap (IntegerSubring₂ E) kr.R).comp (IntegersRingEquiv E).toRingHom).toAlgebra

theorem res_adjoin (kr : KisinCrystallineLiftingRing 𝒦 n m E) (q : kr.R)
    (hq : q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : kr.R | ∃ s i j, c = kr.ρ s i j}) :
    ∃ o : IntegerSubring₂ E, q - algebraMap (IntegerSubring₂ E) kr.R o ∈ IsLocalRing.maximalIdeal kr.R := by
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, i, j, rfl⟩ := hx
    have r := kr.lift.res s i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    by_cases e : i = j
    · subst e; simpa [Matrix.sub_apply, Matrix.one_apply] using r
    · simpa [Matrix.sub_apply, Matrix.one_apply, e] using r
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add]; convert Ideal.add_mem _ ha hb using 1; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
    refine ⟨a * b, ?_⟩
    rw [map_mul]
    have : x * y - algebraMap (IntegerSubring₂ E) kr.R a * algebraMap (IntegerSubring₂ E) kr.R b =
      (x - algebraMap (IntegerSubring₂ E) kr.R a) * y + algebraMap (IntegerSubring₂ E) kr.R a * (y - algebraMap (IntegerSubring₂ E) kr.R b) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)

def KisinRingCompleteLocal (kr : KisinCrystallineLiftingRing 𝒦 n m E) : LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  letI := KisinRingAlgebra kr
  letI : IsNoetherianRing kr.R := kr.cnl.isNoetherianRing
  letI : IsLocalRing kr.R := kr.cnl.isLocalRing
  @LocalLiftingRing.CompleteNoetherianLocalAlgebra.mk p _ E kr.R _ (KisinRingAlgebra kr) kr.cnl.isNoetherianRing kr.cnl.isLocalRing kr.cnl.isAdicComplete
    (fun o ho => by
      change algebraMap (IntegerSubring₂ E) kr.R (IntegersRingEquiv E o) ∈ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact not_isUnit_of_norm_lt_one _ ho (isUnit_of_map_unit _ _ hu))
    (fun r => by
      obtain ⟨q, hq, hr⟩ := kr.gen r 1
      obtain ⟨o, ho⟩ := res_adjoin kr q hq
      refine ⟨(IntegersRingEquiv E).symm o, ?_⟩
      change r - algebraMap (IntegerSubring₂ E) kr.R (IntegersRingEquiv E ((IntegersRingEquiv E).symm o)) ∈ _
      rw [RingEquiv.apply_symm_apply]
      rw [pow_one] at hr
      convert Ideal.add_mem _ hr ho using 1; ring)
end

section
variable {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem kisinRing_rho_map_residue (kr : KisinCrystallineLiftingRing 𝒦 n m E) (s : 𝒦.fixingSubgroup) :
    (kr.ρ s).map (IsLocalRing.residue kr.R) = 1 := by
  ext i k
  have r := kr.lift.res s i k
  have hm : (kr.ρ s - 1) i k ∈ IsLocalRing.maximalIdeal kr.R := r
  rw [← IsLocalRing.residue_eq_zero_iff] at hm
  simp only [Matrix.sub_apply, map_sub] at hm
  rw [Matrix.map_apply, sub_eq_zero.1 hm, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem kisinRing_isUnit_det_rho (kr : KisinCrystallineLiftingRing 𝒦 n m E) (s : 𝒦.fixingSubgroup) : IsUnit (kr.ρ s).det := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, RingHom.map_det]
  change ((kr.ρ s).map (IsLocalRing.residue kr.R)).det ≠ 0
  rw [kisinRing_rho_map_residue, Matrix.det_one]
  exact one_ne_zero
end

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem exists_res_eq_of_mem_loc (pr : Presents 𝒦 k P j) {g : CharactersWithLocalConditions.G} (hg : g ∈ AutomorphyLiftingStatement.loc k P) :
    ∃ γ : 𝒦.fixingSubgroup, PadicHodge.res j γ.1 = g := by
  have hr := (PadicHodge.trans p).range P j pr.2.1
  obtain ⟨γ, hγ⟩ : g ∈ (PadicHodge.res j).range := hr ▸ hg.1
  refine ⟨⟨γ, ?_⟩, hγ⟩
  rw [← pr.2.2]
  change DworkFamily.St.res j γ ∈ DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal k
  exact hγ ▸ hg

theorem res_mem_loc_of_presents (pr : Presents 𝒦 k P j) (γ : 𝒦.fixingSubgroup) : PadicHodge.res j γ.1 ∈ AutomorphyLiftingStatement.loc k P := by
  have h2 : (γ : DworkFamily.St.Γ p) ∈ DworkFamily.St.localGaloisSubgroup j k P := by
    have e : ((DworkFamily.St.localGaloisSubgroup j k P : Subgroup (DworkFamily.St.Γ p)) : Set (DworkFamily.St.Γ p)) = (𝒦.fixingSubgroup : Set (DworkFamily.St.Γ p)) :=
      congrArg (fun H : Subgroup (DworkFamily.St.Γ p) => (H : Set (DworkFamily.St.Γ p))) pr.2.2
    have : (γ : DworkFamily.St.Γ p) ∈ ((DworkFamily.St.localGaloisSubgroup j k P : Subgroup (DworkFamily.St.Γ p)) : Set (DworkFamily.St.Γ p)) := by
      rw [e]; exact γ.2
    exact this
  exact h2

theorem res_injective_on_fixingSubgroup (_pr : Presents 𝒦 k P j) {γ δ : 𝒦.fixingSubgroup} (e : PadicHodge.res j γ.1 = PadicHodge.res j δ.1) : γ = δ :=
  Subtype.ext (((PadicHodge.trans p).inj j).1 e)

open Classical in
def LocalGaloisLift (pr : Presents 𝒦 k P j) (g : CharactersWithLocalConditions.G) : 𝒦.fixingSubgroup :=
  if hg : g ∈ AutomorphyLiftingStatement.loc k P then (exists_res_eq_of_mem_loc pr hg).choose else 1

theorem localGaloisLift_spec (pr : Presents 𝒦 k P j) {g : CharactersWithLocalConditions.G} (hg : g ∈ AutomorphyLiftingStatement.loc k P) :
    PadicHodge.res j (LocalGaloisLift pr g).1 = g := by
  unfold LocalGaloisLift; rw [dif_pos hg]; exact (exists_res_eq_of_mem_loc pr hg).choose_spec

theorem localGaloisLift_res (pr : Presents 𝒦 k P j) (γ : 𝒦.fixingSubgroup) : LocalGaloisLift pr (PadicHodge.res j γ.1) = γ :=
  res_injective_on_fixingSubgroup pr (localGaloisLift_spec pr (res_mem_loc_of_presents pr γ))

theorem localGaloisLift_mul (pr : Presents 𝒦 k P j) {a b : CharactersWithLocalConditions.G} (ha : a ∈ AutomorphyLiftingStatement.loc k P) (hb : b ∈ AutomorphyLiftingStatement.loc k P) :
    LocalGaloisLift pr (a * b) = LocalGaloisLift pr a * LocalGaloisLift pr b := by
  apply res_injective_on_fixingSubgroup pr
  rw [localGaloisLift_spec pr (Subgroup.mul_mem _ ha hb), Subgroup.coe_mul, map_mul, localGaloisLift_spec pr ha,
    localGaloisLift_spec pr hb]
end

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
  {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

def KisinRepOnDecompositionGroup (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) : AutomorphyLiftingStatement.Rep (n + 1) kr.R := fun g =>
  Matrix.GeneralLinearGroup.mk'' (kr.ρ (LocalGaloisLift pr g)) (kisinRing_isUnit_det_rho kr _)

@[simp] theorem kisinRepOnDecompositionGroup_val (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) (g : CharactersWithLocalConditions.G) :
    ((KisinRepOnDecompositionGroup pr kr g : GL (Fin (n + 1)) kr.R) : Matrix (Fin (n + 1)) (Fin (n + 1)) kr.R) =
      kr.ρ (LocalGaloisLift pr g) := rfl

theorem kisinRepOnDecompositionGroup_hom (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) :
    AutomorphyLiftingStatement.IsHom (AutomorphyLiftingStatement.loc k P) (KisinRepOnDecompositionGroup pr kr) := fun a ha b hb => by
  apply Units.ext
  change kr.ρ (LocalGaloisLift pr (a * b)) = kr.ρ (LocalGaloisLift pr a) * kr.ρ (LocalGaloisLift pr b)
  rw [localGaloisLift_mul pr ha hb, kr.lift.mul]

theorem kisinRepOnDecompositionGroup_red (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) (g : CharactersWithLocalConditions.G) (i i' : Fin (n + 1)) :
    letI := KisinRingAlgebra kr
    ∃ o : LocalLiftingRing.OE E, ((KisinRepOnDecompositionGroup pr kr g : GL (Fin (n + 1)) kr.R) : Matrix _ _ kr.R) i i' - algebraMap (LocalLiftingRing.OE E) kr.R o ∈
      IsLocalRing.maximalIdeal kr.R ∧ LocalLiftingRing.rs E o = ((1 : GL (Fin (n + 1)) (AutomorphyLiftingStatement.kl p)) : Matrix _ _ (AutomorphyLiftingStatement.kl p)) i i' := by
  let _ := KisinRingAlgebra kr
  have r := kr.lift.res (LocalGaloisLift pr g) i i'
  refine ⟨if i = i' then 1 else 0, ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    by_cases e : i = i'
    · subst e
      simpa [Matrix.sub_apply, Matrix.one_apply, RingHom.algebraMap_toAlgebra] using r
    · simpa [Matrix.sub_apply, Matrix.one_apply, e, RingHom.algebraMap_toAlgebra] using r
  · by_cases e : i = i'
    · subst e; simp
    · simp [e]
end

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
  {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem kisinRing_rho_one (kr : KisinCrystallineLiftingRing 𝒦 n m E) : kr.ρ 1 = 1 := by
  have u : IsUnit (kr.ρ 1) := (Matrix.isUnit_iff_isUnit_det _).2 (kisinRing_isUnit_det_rho kr 1)
  have e : kr.ρ 1 * kr.ρ 1 = kr.ρ 1 * 1 := by rw [← kr.lift.mul, mul_one, mul_one]
  exact u.mul_left_cancel e

theorem smul_entries {R : Type} [CommRing R] {d : ℕ} (I : Ideal R)
    (Nm : Submodule R (Matrix (Fin d) (Fin d) R)) {x : Matrix (Fin d) (Fin d) R} (hx : x ∈ I • Nm) (i i' : Fin d) :
    x i i' ∈ I := by
  refine Submodule.smul_induction_on (p := fun x => x i i' ∈ I) hx (fun r hr y _ => ?_) (fun x y hx hy => ?_)
  · change (r • y) i i' ∈ I
    rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr
  · change (x + y) i i' ∈ I
    rw [Matrix.add_apply]; exact I.add_mem hx hy

theorem kisinRepOnDecompositionGroup_cont (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) :
    LocalLiftingRing.Cont (AutomorphyLiftingStatement.loc k P) (IsLocalRing.maximalIdeal kr.R) (KisinRepOnDecompositionGroup pr kr) := by
  intro N
  have fdk : FiniteDimensional ℚ k := pr.1.1
  obtain ⟨Nm, -, -, hc⟩ := kr.lift.cont
  have ev := hc N 1
  rw [Filter.Eventually, mem_nhds_subtype] at ev
  obtain ⟨u, hu, hsub⟩ := ev
  obtain ⟨L, fdL, hL⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) u).1 hu
  obtain ⟨k', -, fdk', hle⟩ := ((PadicHodge.trans p).op P j k pr.2.1 fdk).2.2 L.fixingSubgroup L.fixingSubgroup_isOpen
  have e' := ((PadicHodge.trans p).op P j k' pr.2.1 fdk').2.1
  refine ⟨(CharactersWithLocalConditions.Gal k' : Set CharactersWithLocalConditions.G), (IntermediateField.fixingSubgroup_isOpen k').mem_nhds (one_mem _),
    fun g hg hgl i i' => ?_⟩
  have hγ : PadicHodge.res j (LocalGaloisLift pr g).1 = g := localGaloisLift_spec pr hgl
  have h1 : (LocalGaloisLift pr g).1 ∈ PadicHodge.localGaloisComap j k' P := by
    rw [e', Subgroup.mem_comap, hγ]; exact hg
  have h2 : ((LocalGaloisLift pr g) : PadicHodge.Γ p) ∈ u := hL (hle h1)
  have h3 := hsub (show (LocalGaloisLift pr g) ∈ Subtype.val ⁻¹' u from h2)
  simp only [kisinRing_rho_one] at h3
  have h4 := smul_entries _ _ h3 i i'
  have hJ : Ring.jacobson kr.R ^ N ≤ IsLocalRing.maximalIdeal kr.R ^ N :=
    Ideal.pow_right_mono (Ring.jacobson_le_of_isMaximal (IsLocalRing.maximalIdeal kr.R)) N
  exact hJ h4
end

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
  {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem kisinRepOnDecompositionGroup_lift (pr : Presents 𝒦 k P j) (kr : KisinCrystallineLiftingRing 𝒦 n m E) :
    LocalLiftingRing.IsLift E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) (IsLocalRing.maximalIdeal (KisinRingCompleteLocal kr).R) (KisinRepOnDecompositionGroup pr kr) :=
  ⟨kisinRepOnDecompositionGroup_hom pr kr, kisinRepOnDecompositionGroup_cont pr kr, fun g _ i i' => kisinRepOnDecompositionGroup_red pr kr g i i'⟩
end

theorem map_mem_maximalIdeal_of_finite_residueField {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [Finite (IsLocalRing.ResidueField S)] (φ : R →+* S) {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    φ r ∈ IsLocalRing.maximalIdeal S := by
  let g := (IsLocalRing.residue S).comp φ
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have : Finite (R ⧸ RingHom.ker g) := Finite.of_injective _ (RingHom.kerLift_injective g)
  have hmax : (RingHom.ker g).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isDomain_to_isField (R ⧸ RingHom.ker g))
  have e := IsLocalRing.eq_maximalIdeal hmax
  rw [← e] at hr
  have : g r = 0 := hr
  exact (IsLocalRing.residue_eq_zero_iff _).1 this

theorem surjective_of_dense_image_complete_local {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsAdicComplete (IsLocalRing.maximalIdeal S) S]
    [Finite (IsLocalRing.ResidueField S)] (φ : R →+* S)
    (dense : ∀ (a : S) (k : ℕ), ∃ r : R, a - φ r ∈ IsLocalRing.maximalIdeal S ^ k) : Function.Surjective φ := by
  set mR := IsLocalRing.maximalIdeal R
  set mS := IsLocalRing.maximalIdeal S
  have h1 : mR.map φ ≤ mS := Ideal.map_le_iff_le_comap.2 fun r hr => map_mem_maximalIdeal_of_finite_residueField φ hr
  have h2 : mS ≤ mR.map φ := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := mS) (IsNoetherian.noetherian mS) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · intro e he
      obtain ⟨r, hr⟩ := dense e 2
      have hq : φ r ∈ mS := by
        have : φ r = e - (e - φ r) := by ring
        rw [this]; exact mS.sub_mem he (Ideal.pow_le_self two_ne_zero hr)
      have hr' : r ∈ mR := by
        by_contra hn
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
        exact (IsLocalRing.mem_maximalIdeal _).1 hq (hn.map φ)
      have : e = φ r + (e - φ r) := by ring
      rw [this]
      refine Submodule.add_mem_sup (Ideal.mem_map_of_mem φ hr') ?_
      rw [smul_eq_mul, ← pow_two]; exact hr
  have hJ : mR.map φ = mS := le_antisymm h1 h2
  have : IsHausdorff (mR.map φ) S := by rw [hJ]; infer_instance
  refine surjective_of_mk_map_comp_surjective (I := mR) φ ?_
  intro a'
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a'
  obtain ⟨r, hr⟩ := dense a 1
  refine ⟨r, ?_⟩
  change Ideal.Quotient.mk _ (φ r) = Ideal.Quotient.mk _ a
  rw [Ideal.Quotient.eq, hJ]
  have := mS.neg_mem (pow_one mS ▸ hr)
  simpa using this

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
  {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

def FramedToKisinHom (kr : KisinCrystallineLiftingRing 𝒦 n m E) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R) : R.R →+* kr.R :=
  f.toRingHom

@[simp] theorem framedToKisinHom_apply (kr : KisinCrystallineLiftingRing 𝒦 n m E) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R) (r : R.R) :
    FramedToKisinHom kr f r = f r := rfl

theorem framedToKisinHom_surj (pr : Presents 𝒦 k P j) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R) (kr : KisinCrystallineLiftingRing 𝒦 n m E)
    (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R) (hf : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g) :
    Function.Surjective (FramedToKisinHom kr f) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal R.R) R.R := R.complete
  have : IsLocalRing kr.R := kr.cnl.isLocalRing
  have : IsNoetherianRing kr.R := kr.cnl.isNoetherianRing
  have : IsAdicComplete (IsLocalRing.maximalIdeal kr.R) kr.R := kr.cnl.isAdicComplete
  refine surjective_of_dense_image_complete_local (FramedToKisinHom kr f) fun a i => ?_
  obtain ⟨q, hq, hr⟩ := kr.gen a i
  suffices h : ∀ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : kr.R | ∃ s i j, c = kr.ρ s i j}, q ∈ (FramedToKisinHom kr f).range by
    obtain ⟨r, rfl⟩ := h q hq; exact ⟨r, hr⟩
  intro q hq
  induction hq using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, i, i', rfl⟩ := hx
    have e := hf _ (res_mem_loc_of_presents pr s)
    have e2 := congrArg (fun M : GL (Fin (n + 1)) kr.R => (M : Matrix (Fin (n + 1)) (Fin (n + 1)) kr.R) i i') e
    simp only [LocalLiftingRing.push, kisinRepOnDecompositionGroup_val, localGaloisLift_res] at e2
    exact ⟨_, e2⟩
  | algebraMap a =>
    refine ⟨algebraMap (LocalLiftingRing.OE E) R.R ((IntegersRingEquiv E).symm a), ?_⟩
    have := f.commutes ((IntegersRingEquiv E).symm a)
    change f _ = _
    refine this.trans ?_
    change algebraMap (IntegerSubring₂ E) kr.R (IntegersRingEquiv E ((IntegersRingEquiv E).symm a)) = _
    rw [RingEquiv.apply_symm_apply]
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy
end

theorem hodgeTateSpace_eq_of_eqOn {H : Subgroup (PadicHodge.Γ p)} {N : ℕ} {V V' : PadicHodge.LRep p N} (e : ∀ g ∈ H, V g = V' g)
    (γ : PadicHodge.Γ p) (i : ℤ) : PadicHodge.HodgeTateSpace H V γ i = PadicHodge.HodgeTateSpace H V' γ i := by
  ext x
  change ((∀ g ∈ H, _ = x) ∧ _) ↔ ((∀ g ∈ H, _ = x) ∧ _)
  refine and_congr_left' (forall₂_congr fun g hg => ?_)
  rw [e g hg]

theorem isCrystalline_of_eqOn {𝒦 : PField p} {N : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin N → ℤ} {V V' : PadicHodge.LRep p N}
    (e : ∀ g ∈ 𝒦.fixingSubgroup, V g = V' g) (h : IsCrys 𝒦 m V) : IsCrys 𝒦 m V' := by
  obtain ⟨⟨⟨op, mul, cont⟩, W, hW⟩, ht⟩ := h
  refine ⟨⟨⟨op, fun a ha b hb => ?_, cont.congr fun g hg => ?_⟩, W, fun g hg => ?_⟩, fun γ i => ?_⟩
  · rw [← e _ ha, ← e _ hb, ← e _ (Subgroup.mul_mem _ ha hb)]; exact mul a ha b hb
  · simp only [e g hg]
  · have := hW g hg
    unfold PadicHodge.act at this ⊢
    rw [← e g hg]; exact this
  · rw [← hodgeTateSpace_eq_of_eqOn e]; exact ht γ i

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
  {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p}

theorem kisinRing_rho_eq_map_framedToKisinHom (pr : Presents 𝒦 k P j) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R) (kr : KisinCrystallineLiftingRing 𝒦 n m E)
    (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R)
    (hf : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g) (s : 𝒦.fixingSubgroup) :
    kr.ρ s = (ρ (PadicHodge.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map (FramedToKisinHom kr f) := by
  have e := congrArg (fun M : GL (Fin (n + 1)) kr.R => (M : Matrix (Fin (n + 1)) (Fin (n + 1)) kr.R))
    (hf _ (res_mem_loc_of_presents pr s))
  simp only [kisinRepOnDecompositionGroup_val, localGaloisLift_res] at e
  rw [← e]; rfl

theorem kisinRing_rho_map_eq_map_comp (pr : Presents 𝒦 k P j) {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R) (kr : KisinCrystallineLiftingRing 𝒦 n m E)
    (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R)
    (hf : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g) {B : Type} [CommRing B]
    (y : kr.R →+* B) (s : 𝒦.fixingSubgroup) :
    (kr.ρ s).map y = (ρ (PadicHodge.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map (y.comp (FramedToKisinHom kr f)) := by
  rw [kisinRing_rho_eq_map_framedToKisinHom pr ρ kr f hf s, Matrix.map_map]; rfl
end

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem pts_fwd (C : Const p) (w : ℕ) (h : LocalLiftingRing.HodgeTateWeightFamily p) (pr : Presents 𝒦 k P j)
    (dict : ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
      (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
    {E : PField p} (fdE : FiniteDimensional ℚ_[p] E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep C.N R.R)
    (u : LocalLiftingRing.IsUniv E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) R ρ) (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E)
    (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R)
    (hf : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g)
    (hs : Function.Surjective (FramedToKisinHom kr f))
    (x : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p) (σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p))
    (hx : LocalLiftingRing.IsPt (AutomorphyLiftingStatement.loc k P) ρ (x : R.R →+* AutomorphyLiftingStatement.Ql p) σ)
    (H : RingHom.ker (FramedToKisinHom kr f) ≤ RingHom.ker x) : PadicHodge.D.S k k P h σ := by
  set φ := FramedToKisinHom kr f
  let eq := RingHom.quotientKerEquivOfSurjective hs
  let y : kr.R →+* PadicAlgCl p := (Ideal.Quotient.lift (RingHom.ker φ) (x : R.R →+* PadicAlgCl p) H).comp
    (eq.symm : kr.R →+* R.R ⧸ RingHom.ker φ)
  have hy : ∀ r, y (φ r) = x r := fun r => by
    have : eq.symm (φ r) = Ideal.Quotient.mk _ r := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [y, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      Ideal.Quotient.lift_mk]
    rfl
  have hyc : y.comp φ = (x : R.R →+* PadicAlgCl p) := RingHom.ext hy
  have hcomm : ∀ a : IntegerSubring₂ E, y (algebraMap (IntegerSubring₂ E) kr.R a) = algebraMap (IntegerSubring₂ E) (PadicAlgCl p) a := by
    intro a
    have e1 := f.commutes ((IntegersRingEquiv E).symm a)
    have e2 : algebraMap (IntegerSubring₂ E) kr.R a = φ (algebraMap (LocalLiftingRing.OE E) R.R ((IntegersRingEquiv E).symm a)) := by
      rw [framedToKisinHom_apply]; refine Eq.trans ?_ e1.symm
      change _ = algebraMap (IntegerSubring₂ E) kr.R (IntegersRingEquiv E ((IntegersRingEquiv E).symm a))
      rw [RingEquiv.apply_symm_apply]
    change y (algebraMap (IntegerSubring₂ E) kr.R a) = (a : PadicAlgCl p)
    rw [e2, hy, x.commutes]
    rfl
  let y' : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p := { y with commutes' := hcomm }
  have cr := kr.crys y'
  have hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ :=
    (((LocalLiftingRing.ptInt p E R x fdE).2.2 C.N (AutomorphyLiftingStatement.loc k P) (fun _ => 1) ρ u.1).2 σ hx).1
  refine (dict σ hrep).2 (isCrystalline_of_eqOn (fun g hg => ?_) cr)
  have hdu : IsUnit ((kr.ρ ⟨g, hg⟩).map y').det := by
    have := (kisinRing_isUnit_det_rho kr ⟨g, hg⟩).map (y' : kr.R →+* PadicAlgCl p)
    rw [RingHom.map_det] at this; exact this
  simp only [toL, dif_pos hg, dif_pos hdu]
  apply Units.ext
  change (kr.ρ ⟨g, hg⟩).map y = ((AutomorphyLiftingStatement.gen σ (PadicHodge.res j g)) : Matrix _ _ (AutomorphyLiftingStatement.Ql p))
  rw [kisinRing_rho_map_eq_map_comp pr ρ kr f hf y ⟨g, hg⟩, hyc, ← hx _ (res_mem_loc_of_presents pr ⟨g, hg⟩)]
  rfl
end

theorem isClosed_loc_of_presents {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}
    (fd𝒦 : FiniteDimensional ℚ_[p] 𝒦) (pr : Presents 𝒦 k P j) : IsClosed (AutomorphyLiftingStatement.loc k P : Set CharactersWithLocalConditions.G) := by
  have e : (AutomorphyLiftingStatement.loc k P : Set CharactersWithLocalConditions.G) = PadicHodge.res j '' (𝒦.fixingSubgroup : Set (PadicHodge.Γ p)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨γ, hγ⟩ := exists_res_eq_of_mem_loc pr hg
      exact ⟨γ.1, γ.2, hγ⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact res_mem_loc_of_presents pr ⟨γ, hγ⟩
  rw [e]
  exact ((IntermediateField.fixingSubgroup_isClosed 𝒦).isCompact.image ((PadicHodge.trans p).inj j).2.1).isClosed

theorem norm_lt_one_of_mem_maximalIdeal {z : AutomorphyLiftingStatement.Ol p} (hz : z ∈ IsLocalRing.maximalIdeal (AutomorphyLiftingStatement.Ol p)) : ‖(z : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  by_contra hn
  have h1 : ‖(z : AutomorphyLiftingStatement.Ql p)‖ = 1 := le_antisymm (ComplementsTheory.TC9.mem_ladicClosureIntegers_iff.1 z.2) (not_lt.1 hn)
  have z0 : (z : AutomorphyLiftingStatement.Ql p) ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
  have hi : (z : AutomorphyLiftingStatement.Ql p)⁻¹ ∈ AutomorphyLiftingStatement.Ol p := ComplementsTheory.TC9.mem_ladicClosureIntegers_iff.2 (by rw [norm_inv, h1, inv_one])
  apply (IsLocalRing.mem_maximalIdeal _).1 hz
  exact IsUnit.of_mul_eq_one (b := (⟨_, hi⟩ : AutomorphyLiftingStatement.Ol p)) (Subtype.ext (by simp [z0]))

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem isLift_pullback_generic {n : ℕ} (pr : Presents 𝒦 k P j) {E : PField p} (fdE : FiniteDimensional ℚ_[p] E)
    (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep (n + 1) R.R) (u : LocalLiftingRing.IsUniv E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) R ρ)
    (x : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p) (σ : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p))
    (hx : LocalLiftingRing.IsPt (AutomorphyLiftingStatement.loc k P) ρ (x : R.R →+* AutomorphyLiftingStatement.Ql p) σ) (hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ) :
    IsLiftQ (fun s : 𝒦.fixingSubgroup =>
      ((DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) s.1 : GL (Fin (n + 1)) (PadicAlgCl p)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p))) := by
  have hV : ∀ s : 𝒦.fixingSubgroup, ((DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) s.1 : GL (Fin (n + 1)) (PadicAlgCl p)) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p)) =
      (ρ (PadicHodge.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map (x : R.R →+* AutomorphyLiftingStatement.Ql p) := fun s => by
    have := hx _ (res_mem_loc_of_presents pr s)
    change (AutomorphyLiftingStatement.gen σ (PadicHodge.res j s.1)).1 = _
    rw [← this]; rfl
  obtain ⟨c, c1, hc⟩ := (LocalLiftingRing.ptInt p E R x fdE).2.1
  refine ⟨fun s t => ?_, ?_, fun s i i' => ?_⟩
  · rw [hV, hV, hV, Subgroup.coe_mul, map_mul, u.1.hom _ (res_mem_loc_of_presents pr s) _ (res_mem_loc_of_presents pr t),
      Units.val_mul, Matrix.map_mul]
  · have := hrep.2.comp_continuous (((PadicHodge.trans p).inj j).2.1.comp continuous_subtype_val)
      (fun s => res_mem_loc_of_presents pr s)
    exact this
  · rw [hV]
    obtain ⟨o, ho, hr⟩ := u.1.red _ (res_mem_loc_of_presents pr s) i i'
    set a := ((ρ (PadicHodge.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R)) i i'
    have e1 : ((ρ (PadicHodge.res j s.1) : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map (x : R.R →+* AutomorphyLiftingStatement.Ql p) - 1) i i' =
        x (a - algebraMap (LocalLiftingRing.OE E) R.R o) + ((o : AutomorphyLiftingStatement.Ql p) - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)) i i') := by
      rw [map_sub, x.commutes, Matrix.sub_apply, Matrix.map_apply]
      simp only [a]
      change _ = _ - (o : AutomorphyLiftingStatement.Ql p) + _
      simp only [RingHom.coe_coe]
      ring
    rw [e1]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · have := hc 1 _ (by rw [pow_one]; exact ho)
      rw [pow_one] at this; exact lt_of_le_of_lt this c1
    · let z : AutomorphyLiftingStatement.Ol p := ⟨(o : AutomorphyLiftingStatement.Ql p), o.2.2⟩ - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ol p)) i i'
      have hz : z ∈ IsLocalRing.maximalIdeal (AutomorphyLiftingStatement.Ol p) := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
        have : IsLocalRing.residue (AutomorphyLiftingStatement.Ol p) ⟨(o : AutomorphyLiftingStatement.Ql p), o.2.2⟩ = LocalLiftingRing.rs E o := rfl
        rw [this, hr]
        by_cases e : i = i' <;> simp [e, Matrix.one_apply]
      have := norm_lt_one_of_mem_maximalIdeal hz
      have ez : ((z : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) = (o : AutomorphyLiftingStatement.Ql p) - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)) i i' := by
        by_cases e : i = i' <;> simp [z, e, Matrix.one_apply]
      rw [← ez]; exact this
end

theorem framedRing_hom_ext {n : ℕ} {E : PField p} (fdE : FiniteDimensional ℚ_[p] E) (H : Subgroup CharactersWithLocalConditions.G)
    (hH : IsClosed (H : Set CharactersWithLocalConditions.G)) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep n R.R) (u : LocalLiftingRing.IsUniv E H (fun _ => 1) R ρ)
    (x x' : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p)
    (hg : ∀ g ∈ H, ∀ i i', x ((ρ g : Matrix (Fin n) (Fin n) R.R) i i') = x' ((ρ g : Matrix (Fin n) (Fin n) R.R) i i'))
    (r : R.R) : x r = x' r := by
  obtain ⟨c, c1, hc⟩ := (LocalLiftingRing.ptInt p E R x fdE).2.1
  obtain ⟨c', c1', hc'⟩ := (LocalLiftingRing.ptInt p E R x' fdE).2.1
  have c0 : 0 ≤ c := by simpa using hc 1 0 (zero_mem _)
  have c0' : 0 ≤ c' := by simpa using hc' 1 0 (zero_mem _)
  have adj : ∀ a ∈ Algebra.adjoin (LocalLiftingRing.OE E) {e : R.R | ∃ g ∈ H, ∃ i i', e = (ρ g : Matrix (Fin n) (Fin n) R.R) i i'},
      x a = x' a := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨g, hgH, i, i', rfl⟩ := hy; exact hg g hgH i i'
    | algebraMap o => rw [x.commutes, x'.commutes]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]
  by_contra hne
  have hpos : 0 < ‖x r - x' r‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (max_lt c1 c1')
  obtain ⟨a, ha, hra⟩ := (LocalLiftingRing.A.alg.extendedUniversalProperty₂ p n E H (fun _ => 1) R ρ fdE hH u).1 r N
  have e : x r - x' r = x (r - a) - x' (r - a) := by rw [map_sub, map_sub, adj a ha]; ring
  have h1 : ‖x r - x' r‖ ≤ max c c' ^ N := by
    rw [e, sub_eq_add_neg]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · exact le_trans (hc N _ hra) (pow_le_pow_left₀ c0 (le_max_left _ _) N)
    · rw [norm_neg]; exact le_trans (hc' N _ hra) (pow_le_pow_left₀ c0' (le_max_right _ _) N)
  exact absurd (lt_of_le_of_lt h1 hN) (lt_irrefl _)

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem pts_all (C : Const p) (w : ℕ) (h : LocalLiftingRing.HodgeTateWeightFamily p) (fd𝒦 : FiniteDimensional ℚ_[p] 𝒦) (pr : Presents 𝒦 k P j)
    (dict : ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
      (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
    {E : PField p} (fdE : FiniteDimensional ℚ_[p] E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep C.N R.R)
    (u : LocalLiftingRing.IsUniv E (AutomorphyLiftingStatement.loc k P) (fun _ => 1) R ρ) (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E)
    (f : R.R →ₐ[LocalLiftingRing.OE E] (KisinRingCompleteLocal kr).R)
    (hf : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g)
    (x : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p) (σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p))
    (hx : LocalLiftingRing.IsPt (AutomorphyLiftingStatement.loc k P) ρ (x : R.R →+* AutomorphyLiftingStatement.Ql p) σ) :
    RingHom.ker (FramedToKisinHom kr f) ≤ RingHom.ker x ↔ PadicHodge.D.S k k P h σ := by
  have hs := framedToKisinHom_surj pr R ρ kr f hf
  refine ⟨pts_fwd C w h pr dict fdE R ρ u kr f hf hs x σ hx, fun S => ?_⟩
  have hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ :=
    (((LocalLiftingRing.ptInt p E R x fdE).2.2 C.N (AutomorphyLiftingStatement.loc k P) (fun _ => 1) ρ u.1).2 σ hx).1
  have cry := (dict σ hrep).1 S
  obtain ⟨f', hf'⟩ := kr.ofRep _ cry (isLift_pullback_generic pr fdE R ρ u x σ hx hrep)
  have hcomm : ∀ o : LocalLiftingRing.OE E, ((f' : kr.R →+* PadicAlgCl p).comp (FramedToKisinHom kr f)) (algebraMap (LocalLiftingRing.OE E) R.R o) =
      algebraMap (LocalLiftingRing.OE E) (AutomorphyLiftingStatement.Ql p) o := by
    intro o
    rw [RingHom.comp_apply, framedToKisinHom_apply, f.commutes]
    change f' (algebraMap (IntegerSubring₂ E) kr.R (IntegersRingEquiv E o)) = _
    rw [f'.commutes]; rfl
  let x' : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p := { (f' : kr.R →+* PadicAlgCl p).comp (FramedToKisinHom kr f) with commutes' := hcomm }
  have hgen : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i i', x ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R) i i') =
      x' ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R) i i') := by
    intro g hg i i'
    set s := LocalGaloisLift pr g
    have hs' : PadicHodge.res j s.1 = g := localGaloisLift_spec pr hg
    have e3 : ((AutomorphyLiftingStatement.gen σ g : GL (Fin C.N) (AutomorphyLiftingStatement.Ql p)) : Matrix (Fin C.N) (Fin C.N) (AutomorphyLiftingStatement.Ql p)) =
        (ρ g : Matrix (Fin C.N) (Fin C.N) R.R).map (x : R.R →+* AutomorphyLiftingStatement.Ql p) := by rw [← hx g hg]; rfl
    have e5 : ((DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) s.1 : GL (Fin C.N) (AutomorphyLiftingStatement.Ql p)) : Matrix (Fin C.N) (Fin C.N) (AutomorphyLiftingStatement.Ql p)) =
        ((AutomorphyLiftingStatement.gen σ g : GL (Fin C.N) (AutomorphyLiftingStatement.Ql p)) : Matrix (Fin C.N) (Fin C.N) (AutomorphyLiftingStatement.Ql p)) := by rw [← hs']; rfl
    have e6 := kisinRing_rho_map_eq_map_comp pr ρ kr f hf (f' : kr.R →+* PadicAlgCl p) s
    rw [hs'] at e6
    calc x ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R) i i')
        = ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R).map (x : R.R →+* AutomorphyLiftingStatement.Ql p)) i i' := rfl
      _ = ((DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ) s.1 : GL (Fin C.N) (AutomorphyLiftingStatement.Ql p)) : Matrix (Fin C.N) (Fin C.N) (AutomorphyLiftingStatement.Ql p)) i i' := by
          rw [e5, e3]
      _ = ((kr.ρ s).map f') i i' := by rw [hf' s]
      _ = ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R).map ((f' : kr.R →+* PadicAlgCl p).comp (FramedToKisinHom kr f))) i i' := by
          rw [← e6]; rfl
      _ = x' ((ρ g : Matrix (Fin C.N) (Fin C.N) R.R) i i') := rfl
  have eq : ∀ r, x r = x' r := framedRing_hom_ext fdE _ (isClosed_loc_of_presents fd𝒦 pr) R ρ u x x' hgen
  intro r hr
  rw [RingHom.mem_ker] at hr ⊢
  change x r = 0
  rw [eq r]
  change f' (FramedToKisinHom kr f r) = 0
  rw [hr, map_zero]
end

theorem dim_of_surj {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (hs : Function.Surjective φ)
    (I : Ideal A) (hk : RingHom.ker φ = I) (𝔮 : Ideal B) (h𝔮 : 𝔮 ∈ minimalPrimes B) :
    Ideal.comap φ 𝔮 ∈ I.minimalPrimes ∧ ringKrullDim (B ⧸ 𝔮) = ringKrullDim (A ⧸ Ideal.comap φ 𝔮) := by
  refine ⟨?_, ?_⟩
  · have e := Ideal.comap_minimalPrimes_eq_of_surjective hs (⊥ : Ideal B)
    rw [← RingHom.ker_eq_comap_bot, hk] at e
    rw [e]
    exact ⟨𝔮, h𝔮, rfl⟩
  · let g : A →+* B ⧸ 𝔮 := (Ideal.Quotient.mk 𝔮).comp φ
    have gs : Function.Surjective g := Ideal.Quotient.mk_surjective.comp hs
    have gk : RingHom.ker g = Ideal.comap φ 𝔮 := by
      ext x; simp [g, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    have e : A ⧸ Ideal.comap φ 𝔮 ≃+* B ⧸ 𝔮 :=
      (Ideal.quotEquivOfEq gk.symm).trans (RingHom.quotientKerEquivOfSurjective gs)
    exact (ringKrullDim_eq_of_ringEquiv e).symm

theorem large_mono₃ {E E' : LocalLiftingRing.Cf p} {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (h : LocalLiftingRing.Large E k P) (e : E ≤ E') :
    LocalLiftingRing.Large E' k P := fun j hj a ha => e (h j hj a ha)

theorem le_ringKrullDim_quotient (hD : TotallyRealModularity.H.PotCrystallineLiftingRingDimension) {n : ℕ} {E : LocalLiftingRing.Cf p} {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} {h : LocalLiftingRing.HodgeTateWeightFamily p}
    {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep n R.R} {I : Ideal R.R} (cr : ArtinGalois.Loc.CrysRing E k P h R ρ I) (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    {B : Type} [CommRing B] (φ : R.R →+* B) (hs : Function.Surjective φ) (hk : RingHom.ker φ = I)
    (𝔮 : Ideal B) (h𝔮 : 𝔮 ∈ minimalPrimes B) : ((PerfectRingCohomology.dm n k P h + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (B ⧸ 𝔮) := by
  obtain ⟨m, e⟩ := dim_of_surj φ hs I hk 𝔮 h𝔮
  rw [e]
  exact hD n p k k P E (fun _ => 1) R ρ h I ⟨hA, cr.fd, cr.large, cr.univ⟩ le_rfl hA.1 cr.quot _ m

section
variable {𝒦 : PField p} {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb} {j : DworkFamily.St.Qb →+* PadicAlgCl p}

theorem exists_surjective_kisinRing_ker_eq (C : Const p) (w : ℕ) (h : LocalLiftingRing.HodgeTateWeightFamily p) (fd𝒦 : FiniteDimensional ℚ_[p] 𝒦) (pr : Presents 𝒦 k P j)
    (dict : ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
      (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
    (E : PField p) (fdE : FiniteDimensional ℚ_[p] E) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (ρ : AutomorphyLiftingStatement.Rep C.N R.R) (I : Ideal R.R)
    (cr : ArtinGalois.Loc.CrysRing E k P h R ρ I) (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E) :
    ∃ φ : R.R →+* kr.R, Function.Surjective φ ∧ RingHom.ker φ = I := by
  obtain ⟨f, hf, -⟩ := cr.univ.2 (KisinRingCompleteLocal kr) (KisinRepOnDecompositionGroup pr kr) (kisinRepOnDecompositionGroup_lift pr kr)
  have hf' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, LocalLiftingRing.push (FramedToKisinHom kr f) ρ g = KisinRepOnDecompositionGroup pr kr g := hf
  have hs := framedToKisinHom_surj pr R ρ kr f hf'
  refine ⟨FramedToKisinHom kr f, hs, ?_⟩
  have q : LocalLiftingRing.IsQuot (AutomorphyLiftingStatement.loc k P) R ρ (PadicHodge.D.S k k P h) (RingHom.ker (FramedToKisinHom kr f)) := by
    refine ⟨?_, ?_, fun x σ hx => pts_all C w h fd𝒦 pr dict fdE R ρ cr.univ kr f hf' x σ hx⟩
    · have : IsReduced kr.R := kr.reduced
      exact isReduced_of_injective _ (RingHom.kerLift_injective (FramedToKisinHom kr f))
    · intro r hr
      rw [RingHom.mem_ker] at hr ⊢
      rw [map_mul, map_natCast] at hr
      exact kr.flat _ hr
  exact le_antisymm (PerfectRingCohomology.CrystallineLiftingDimension.quot_le fdE cr.univ cr.quot q fun _ s => s)
    (PerfectRingCohomology.CrystallineLiftingDimension.quot_le fdE cr.univ q cr.quot fun _ s => s)
end

theorem coefficientRingDimension_of_dimP (hD : TotallyRealModularity.H.PotCrystallineLiftingRingDimension) : ST.kisinRingComponentDimLowerBound (p := p) := by
  intro C w 𝒦 k P j h fd𝒦 pr dict hdm
  have hA : ArtinGalois.Loc.IsPadicPlace p k P := pr.1
  obtain ⟨E₀, fd₀, L₀⟩ := LocalLiftingRing.largeEx p k P hA.1
  refine ⟨E₀, fd₀, fun E hE fdE kr 𝔮 h𝔮 => ?_⟩
  have L : LocalLiftingRing.Large E k P := large_mono₃ L₀ hE
  obtain ⟨⟨R, ρ, I, cr⟩, -⟩ := ArtinGalois.Loc.kisinCrystallineLiftingRings_holds p C.N k P h E hA fdE L
  obtain ⟨φ, hs, hk⟩ := exists_surjective_kisinRing_ker_eq C w h fd𝒦 pr dict E fdE R ρ I cr kr
  refine le_trans ?_ (le_ringKrullDim_quotient hD cr hA φ hs hk 𝔮 h𝔮)
  exact_mod_cast Nat.add_le_add_right hdm 1

theorem componentDimension_coefficientRing : ST.kisinRingComponentDimLowerBound (p := p) := coefficientRingDimension_of_dimP TotallyRealModularity.H.dimP

end ArtinAllFieldsProofs.CrystallinePath
