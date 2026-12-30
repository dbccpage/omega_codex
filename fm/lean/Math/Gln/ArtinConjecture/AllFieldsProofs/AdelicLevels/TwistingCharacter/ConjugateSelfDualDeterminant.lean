import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Spherical
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.NonemptyTowersLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.ConjugateSelfDualDeterminant
open ArtinSoluble NumberField Filter
open scoped NumberField Pointwise
variable {p : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem conj_conj (x : Qb) : Qb.conj (Qb.conj x) = x :=
  Qb.toC.injective (by rw [Qb.toComplex_conj, Qb.toComplex_conj, Complex.conj_conj])

theorem conj_sq : Qb.conj * Qb.conj = (1 : GQ) := AlgEquiv.ext conj_conj

theorem conj_coe (x : k) : Qb.conj (x : Qb) = ((IsCMField.complexConj k x : k) : Qb) :=
  Qb.toC.injective ((Qb.toComplex_conj _).trans
    (IsCMField.complexEmbedding_complexConj k ((Qb.toC : Qb →+* ℂ).comp (algebraMap k Qb)) x).symm)

theorem conj_mem {g : GQ} (h : g ∈ DworkFamily.St.Gal k) : Qb.conj * g * Qb.conj ∈ DworkFamily.St.Gal k := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  change Qb.conj (g (Qb.conj x)) = x
  rw [conj_coe ⟨x, hx⟩, (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ (SetLike.coe_mem _), ← conj_coe ⟨x, hx⟩, conj_conj]

variable (k) in
def cO : 𝓞 k ≃+* 𝓞 k := RingOfIntegers.mapRingEquiv (IsCMField.complexConj k).toRingEquiv

theorem conj_smul (x : 𝓞 k) : Qb.conj • algebraMap (𝓞 k) DworkFamily.St.Zb x = algebraMap (𝓞 k) DworkFamily.St.Zb (cO k x) :=
  Subtype.ext (conj_coe (x : k))

theorem smul_smul_conj (x : DworkFamily.St.Zb) : Qb.conj • Qb.conj • x = x := by rw [smul_smul, conj_sq, one_smul]

def cI (P : Ideal DworkFamily.St.Zb) : Ideal DworkFamily.St.Zb := P.comap (MulSemiringAction.toRingHom GQ DworkFamily.St.Zb Qb.conj)

theorem mem_conjIdeal₂ {P : Ideal DworkFamily.St.Zb} {x} : x ∈ cI P ↔ Qb.conj • x ∈ P := Iff.rfl

theorem conjIdeal_isMaximal {P : Ideal DworkFamily.St.Zb} (h : P.IsMaximal) : (cI P).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective _ fun y => ⟨Qb.conj • y, smul_smul_conj y⟩

theorem natCast_mem_conjIdeal {P : Ideal DworkFamily.St.Zb} {n : ℕ} : (n : DworkFamily.St.Zb) ∈ cI P ↔ (n : DworkFamily.St.Zb) ∈ P := by
  rw [mem_conjIdeal₂, show Qb.conj • (n : DworkFamily.St.Zb) = n from map_natCast (MulSemiringAction.toRingHom GQ DworkFamily.St.Zb Qb.conj) n]

theorem mem_under_conjIdeal {P : Ideal DworkFamily.St.Zb} {x : 𝓞 k} : x ∈ (cI P).under (𝓞 k) ↔ cO k x ∈ P.under (𝓞 k) := by
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, mem_conjIdeal₂, conj_smul]

theorem qN_cI_eq (P : Ideal DworkFamily.St.Zb) : DworkFamily.St.qN k (cI P) = DworkFamily.St.qN k P := by
  refine Nat.card_congr (Ideal.quotientEquiv _ _ (cO k) ?_).toEquiv
  refine Ideal.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (cO k).surjective y
  rw [← mem_under_conjIdeal]
  exact ⟨fun h => Ideal.mem_map_of_mem _ h,
    fun h => by obtain ⟨z, hz, e⟩ := (Ideal.mem_map_iff_of_surjective _ (cO k).surjective).1 h
                exact (cO k).injective e ▸ hz⟩

theorem isFrob_conjIdeal {P : Ideal DworkFamily.St.Zb} {φ : GQ} (h : DworkFamily.St.IsFrob k P φ) :
    DworkFamily.St.IsFrob k (cI P) (Qb.conj * φ * Qb.conj) := by
  refine ⟨conj_mem h.1, fun x => ?_⟩
  rw [mem_conjIdeal₂, qN_cI_eq, smul_sub, smul_pow', mul_smul, mul_smul, smul_smul_conj]
  exact h.2 (Qb.conj • x)

theorem prod_roots {F : Type*} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) {a : Multiset F}
    (h : M.charpoly = (a.map fun z => Polynomial.X - Polynomial.C z).prod) : M.det = a.prod := by
  have c : a.card = n := by
    have := congrArg Polynomial.natDegree h
    simpa [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card] using this.symm
  rw [Matrix.det_eq_sign_charpoly_coeff, h, Multiset.prod_X_sub_C_coeff _ (Nat.zero_le _), Fintype.card_fin]
  simp [← c, Multiset.esymm, Multiset.powersetCard_self, ← mul_assoc, ← mul_pow]

variable {f : RamanujanSelberg.Form k} {ι : PadicAlgCl p ≃+* ℂ}

omit [IsCMField k] in
theorem det_frob (B : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility) {ρ : DworkFamily.St.Rep p f.n} (hb : ArtinGalois.Aut.Belongs ι f ρ) {P : Ideal DworkFamily.St.Zb}
    (hP : P.IsMaximal) (off : (p : DworkFamily.St.Zb) ∉ P) {v : RamanujanSelberg.Pl k} (hv : v.asIdeal = P.under (𝓞 k)) {a : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v f.φ a) {φ : GQ} (hφ : DworkFamily.St.IsFrob k P φ) :
    (ρ φ⁻¹).val.det = ι.symm a.prod := by
  have sp : f.φ ∈ ArtinGalois.Aut.SatakeSpan f.φ := Submodule.subset_span ⟨hb.1, f.cusp, .of_forall fun _ _ h => h⟩
  have m := ((B p k ι f ρ P v a hb hP hv ⟨f.φ, sp, f.cusp.ne, ha⟩).1 off).2 φ hφ
  refine (prod_roots _ (a := a.map ι.symm) (m.trans ?_)).trans (map_multiset_prod ι.symm a).symm
  rw [RegularReciprocity.St.heckePoly, sub_self, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp)

theorem det_conjugate_self_dual (B : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility) {ρ : DworkFamily.St.Rep p f.n} (polarization_condition : ArtinGalois.Aut.Polarised f)
    (hb : ArtinGalois.Aut.Belongs ι f ρ) (g : GQ) (hg : g ∈ DworkFamily.St.Gal k) :
    (ρ g).val.det * (ρ (Qb.conj * g * Qb.conj)).val.det = 1 := by
  have cd : ContinuousOn (fun g => (ρ g).val.det) (DworkFamily.St.Gal k) :=
    (continuous_id.matrix_det).comp_continuousOn hb.2.1.2
  have cc : ContinuousOn (fun g : GQ => (ρ (Qb.conj * g * Qb.conj)).val.det) (DworkFamily.St.Gal k) :=
    cd.comp (by fun_prop : Continuous fun g : GQ => Qb.conj * g * Qb.conj).continuousOn fun _ h => conj_mem h
  refine (algebraMap (PadicAlgCl p) ℂ_[p]).injective (Eq.trans ?_ (map_one _).symm)
  refine Z.PadicHeckeCharacter.eq_of_frob (ψ := fun _ => 1) ((algebraMap_isometry (PadicAlgCl p) ℂ_[p]).continuous.comp_continuousOn
    (cd.mul cc)) continuousOn_const ?_ g hg
  filter_upwards [(eventually_ne_atTop p).comap QPlace.char, Z.PadicHeckeCharacter.tendsto_place_cofinite₃.eventually polarization_condition.2.2] with v hne hv φ hφ
  obtain ⟨a, ha, ha'⟩ := hv
  replace hφ := Z.PadicHeckeCharacter.isFrob_iff.1 hφ
  have off : (p : DworkFamily.St.Zb) ∉ v.ideal := fun h => hne ((v.natCast_mem_iff _).1 h |> fun d =>
    ((Nat.prime_dvd_prime_iff_eq v.char_prime (Fact.out : p.Prime)).1 d))
  have hmax := conjIdeal_isMaximal v.isMaximal
  let v' : RamanujanSelberg.Pl k := C.Zeta.pl k ⟨cI v.ideal, hmax⟩
  have hc : UnitaryTraceFormula.IsConjugatePlace (C.Zeta.pl k v) v' := fun x y e => by
    change x ∈ v.ideal.under (𝓞 k) ↔ y ∈ (cI v.ideal).under (𝓞 k)
    rw [mem_under_conjIdeal, show cO k y = x from RingOfIntegers.ext
      ((congrArg (IsCMField.complexConj k) e).trans (IsCMField.complexConj_apply_apply k (x : k)))]
  have d := det_frob B hb v.isMaximal off rfl ha hφ
  have d' := det_frob B hb hmax (mt natCast_mem_conjIdeal.1 off) rfl (ha' v' hc) (isFrob_conjIdeal hφ)
  rw [inv_inv] at d
  rw [show (Qb.conj * φ⁻¹ * Qb.conj)⁻¹ = Qb.conj * φ * Qb.conj by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right conj_sq, mul_assoc]] at d'
  refine (congrArg _ (show _ = (1 : PadicAlgCl p) from ?_)).trans (map_one _)
  change (ρ φ).val.det * (ρ (Qb.conj * φ * Qb.conj)).val.det = 1
  rw [d, d', ← map_mul, Multiset.prod_map_inv, Multiset.map_id', mul_inv_cancel₀, map_one]
  intro z
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (ρ φ).isUnit).ne_zero (d.trans (by rw [z, map_zero]))

theorem belAtt : ArtinGalois.AutomorphyLiftingGlobalData.UnramifiedSatakeCompatibility := ArtinGalois.AutomorphyLiftingGlobalData.satakeCompatibilityOfSphericalCusp_holds X.A12.NeIn.autD (ArtinGalois.AutomorphyLiftingGlobalData.sphericalCuspFormOfToCusp_holds X.A12.NeIn.autD.2.2.2.2)

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.ConjugateSelfDualDeterminant
