import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.PowerSeriesSubstitution.Surjectivity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TriangularIdempotent.Main
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.SplittingExtension
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.DimensionOne
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.DominatingValuationRing
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.ResidueExtension
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.Completion
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open ArtinSoluble IsLocalRing
variable {p h : ℕ} [Fact p.Prime] {ι k A : Type} [Field k] [CommRing A]

theorem exists_idem (ch : (p : k) = 0) (v : ι → Matrix (Fin h) (Fin h) k) (θ : ι → k) (𝒯 : Set ι) : ∃ e, IsIdem p v θ 𝒯 e :=
  ArtinAllFieldsProofs.IdempotentCompression.exists_isIdem ch v θ 𝒯

theorem exists_trait [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime] (f : A →+* k) (lt : 𝔭 < RingHom.ker f) (ch : (p : k) = 0) {Q : Polynomial A} (m : Q.Monic) :
    ∃ (𝔒 : Type) (_ : CommRing 𝔒) (_ : IsDomain 𝔒) (_ : IsDiscreteValuationRing 𝔒) (_ : CA.IsCNL 𝔒) (g : A →+* 𝔒) (j : k →+* ResidueField 𝔒),
      RingHom.ker g = 𝔭 ∧ (∀ a, residue 𝔒 (g a) = j (f a)) ∧ (Q.map g).Splits := by
  classical
  obtain ⟨A', _, _, φ, φi, φint, hs⟩ := ArtinAllFieldsProofs.TraitExistence.exists_splitting A m
  letI : Algebra A A' := φ.toAlgebra
  haveI : Algebra.IsIntegral A A' := ⟨φint⟩
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨𝔭', -, _, e𝔭⟩ := Ideal.exists_ideal_over_prime_of_isIntegral 𝔭 (⊥ : Ideal A') (fun a ha => by
    have : φ a = 0 := (by simpa using ha : algebraMap A A' a = 0)
    rw [show a = 0 from φi (this.trans (map_zero φ).symm)]; exact 𝔭.zero_mem)
  obtain ⟨𝔮', ple, _, e𝔮⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) 𝔭' (by rw [e𝔭]; exact lt.le)
  let K' := AlgebraicClosure k
  let R0 := A ⧸ 𝔮'.comap φ
  let S0 := A' ⧸ 𝔮'
  have eq : 𝔮'.comap φ = RingHom.ker f := e𝔮
  let q0 : R0 →+* S0 := Ideal.quotientMap 𝔮' φ le_rfl
  letI : Algebra R0 S0 := q0.toAlgebra
  let e0 : R0 →+* K' := Ideal.Quotient.lift _ ((algebraMap k K').comp f) (fun a ha => by
    rw [eq] at ha; simp [RingHom.mem_ker.1 ha])
  letI : Algebra R0 K' := e0.toAlgebra
  have e0i : Function.Injective e0 := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, eq, RingHom.mem_ker]
    have hx' : algebraMap k K' (f a) = 0 := hx
    exact (map_eq_zero _).1 hx'
  have q0i : Function.Injective q0 := Ideal.quotientMap_injective' le_rfl
  haveI : Module.IsTorsionFree R0 S0 := Module.isTorsionFree_iff_algebraMap_injective.2 q0i
  haveI : Module.IsTorsionFree R0 K' := Module.isTorsionFree_iff_algebraMap_injective.2 e0i
  haveI : Algebra.IsIntegral R0 S0 := ⟨RingHom.IsIntegral.quotient φ φint⟩
  let ψ : S0 →ₐ[R0] K' := IsAlgClosed.lift
  have ψi : Function.Injective ψ := by
    have : RingHom.ker (ψ : S0 →+* K') = ⊥ := Ideal.eq_bot_of_comap_eq_bot (R := R0) (by
      ext x
      simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot, AlgHom.coe_toRingHom, AlgHom.commutes]
      exact ⟨fun h => e0i (h.trans (map_zero e0).symm), fun h => by rw [h, map_zero]⟩)
    exact (RingHom.injective_iff_ker_eq_bot _).2 this
  let f' : A' →+* K' := (ψ : S0 →+* K').comp (Ideal.Quotient.mk 𝔮')
  have f'φ (a : A) : f' (φ a) = algebraMap k K' (f a) := by
    change ψ (Ideal.Quotient.mk 𝔮' (φ a)) = _
    rw [← Ideal.quotientMap_mk (f := φ) (H := le_rfl)]
    exact (ψ.commutes (Ideal.Quotient.mk _ a)).trans (Ideal.Quotient.lift_mk _ _ _)
  have kerf' (a : A') : f' a = 0 ↔ a ∈ 𝔮' := by
    change ψ (Ideal.Quotient.mk 𝔮' a) = 0 ↔ _
    rw [← map_zero ψ, ψi.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have pne : 𝔭' ≠ 𝔮' := fun e => lt.ne (by rw [← e𝔭, ← e𝔮, e])
  let L := Localization.AtPrime 𝔮'
  let J : Ideal L := 𝔭'.map (algebraMap A' L)
  haveI : J.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime 𝔮' ple
  let B := L ⧸ J
  haveI : IsLocalRing B := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk J) := .of_surjective _ Ideal.Quotient.mk_surjective
  let ιB : A' →+* B := (Ideal.Quotient.mk J).comp (algebraMap A' L)
  have kerι : RingHom.ker ιB = 𝔭' := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]; exact Ideal.under_map_of_isLocalizationAtPrime 𝔮' ple
  have unitι (t : A') : IsUnit (ιB t) ↔ t ∉ 𝔮' :=
    (isUnit_map_iff (Ideal.Quotient.mk J) _).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔮' t)
  have Bnf : ¬ IsField B := by
    obtain ⟨t, ht, ht'⟩ := SetLike.exists_of_lt (lt_of_le_of_ne ple pne)
    intro hB
    have t0 : ιB t ≠ 0 := fun z => ht' (kerι ▸ (RingHom.mem_ker.2 z))
    obtain ⟨u, hu⟩ := hB.mul_inv_cancel t0
    exact (unitι t).1 ⟨⟨_, u, hu, (mul_comm _ _).trans hu⟩, rfl⟩ ht
  let fL : L →+* K' := IsLocalization.lift (M := 𝔮'.primeCompl) (g := f')
    (fun s => isUnit_iff_ne_zero.2 (fun z => s.2 ((kerf' s).1 z)))
  have fLJ : ∀ x ∈ J, fL x = 0 := fun x hx => (Ideal.map_le_iff_le_comap.2 (fun a ha => by
    simp [RingHom.mem_ker, fL, IsLocalization.lift_eq, (kerf' a).2 (ple ha)]) : J ≤ RingHom.ker fL) hx
  let rB : B →+* K' := Ideal.Quotient.lift J fL fLJ
  have rBι (a : A') : rB (ιB a) = f' a := by
    change Ideal.Quotient.lift J fL fLJ (Ideal.Quotient.mk J (algebraMap A' L a)) = _
    rw [Ideal.Quotient.lift_mk]; exact IsLocalization.lift_eq _ a
  haveI : IsLocalHom rB := ⟨fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔮'.primeCompl y
    have h1 : fL (IsLocalization.mk' L a s) ≠ 0 := hx.ne_zero
    rw [IsLocalization.lift_mk'] at h1
    have ha : a ∉ 𝔮' := fun m => h1 (by rw [(kerf' a).2 m, zero_mul])
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff L 𝔮' a s).2 ha).map (Ideal.Quotient.mk J)⟩
  obtain ⟨Dd, _, _, _, _, _, gD, Dnf, gDi, _⟩ := ArtinAllFieldsProofs.TraitExistence.exists_dimOne B Bnf
  obtain ⟨V, _, _, _, gV, gVi, _⟩ := ArtinAllFieldsProofs.TraitExistence.exists_dominating_discreteValuationRing Dd Dnf
  let hB : B →+* V := gV.comp gD
  have hBi : Function.Injective hB := gVi.comp gDi
  letI : Algebra (ResidueField B) (ResidueField V) := (ResidueField.map hB).toAlgebra
  letI : Algebra (ResidueField B) K' := (ResidueField.lift rB).toAlgebra
  let T := TensorProduct (ResidueField B) (ResidueField V) K'
  obtain ⟨𝔐, h𝔐⟩ := Ideal.exists_maximal T
  let M := T ⧸ 𝔐
  letI : Field M := Ideal.Quotient.field 𝔐
  let i : ResidueField V →+* M := (Ideal.Quotient.mk 𝔐).comp
    (Algebra.TensorProduct.includeLeft (R := ResidueField B) (S := ResidueField B) (A := ResidueField V) (B := K')).toRingHom
  let b' : K' →+* M := (Ideal.Quotient.mk 𝔐).comp
    (Algebra.TensorProduct.includeRight (R := ResidueField B) (A := ResidueField V) (B := K')).toRingHom
  have ib (c : ResidueField B) : i (ResidueField.map hB c) = b' (ResidueField.lift rB c) := by
    change Ideal.Quotient.mk 𝔐 (Algebra.TensorProduct.includeLeft (R := ResidueField B) (S := ResidueField B)
      (algebraMap (ResidueField B) (ResidueField V) c)) = Ideal.Quotient.mk 𝔐 (Algebra.TensorProduct.includeRight
      (R := ResidueField B) (A := ResidueField V) (algebraMap (ResidueField B) K' c))
    rw [AlgHom.commutes, AlgHom.commutes]
  obtain ⟨W, _, _, _, gW, _, jW, gWi, hj⟩ := ArtinAllFieldsProofs.TraitExistence.exists_enlarge V M i
  obtain ⟨𝔒, _, _, _, _, g3, g3i, _⟩ := ArtinAllFieldsProofs.TraitExistence.exists_complete W
  have assoc : g3.comp (gW.comp (hB.comp (ιB.comp φ))) = (g3.comp (gW.comp (hB.comp ιB))).comp φ := rfl
  refine ⟨𝔒, inferInstance, inferInstance, inferInstance, inferInstance, g3.comp (gW.comp (hB.comp (ιB.comp φ))),
    (ResidueField.map g3).comp (jW.comp (b'.comp (algebraMap k K'))), ?_, fun a => ?_, ?_⟩
  · rw [RingHom.ker_comp_of_injective _ g3i, RingHom.ker_comp_of_injective _ gWi, RingHom.ker_comp_of_injective _ hBi,
      ← RingHom.comap_ker, kerι]
    exact e𝔭
  · simp only [RingHom.comp_apply]
    rw [← ResidueField.map_residue g3, ← ResidueField.map_residue gW, ← ResidueField.map_residue hB, ← hj, ib,
      ResidueField.lift_residue_apply, rBι, f'φ]
  · rw [assoc, ← Polynomial.map_map]
    exact hs.map _

theorem exists_subst {σ τ : Type} [Finite σ] [Finite τ] {L : ι → MvPowerSeries σ k} (z : ∀ i, (L i).constantCoeff = 0)
    (ind : LinearIndependent k fun i s => (L i).coeff (.single s 1)) {c : ι → MvPowerSeries τ k} (hc : ∀ i, (c i).constantCoeff = 0) :
    ∃ φ : MvPowerSeries σ k →ₐ[k] MvPowerSeries τ k, ∀ i, φ (L i) = c i := by
  obtain ⟨g, g0, hg⟩ := ArtinAllFieldsProofs.PowerSeriesSubstitution.exists_subst_fun z ind hc
  refine ⟨MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero g0), fun i => ?_⟩
  rw [MvPowerSeries.substAlgHom_apply]
  exact hg i

end ArtinAllFields.EF.BlockStep₂
