import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RankTwoUnitaryDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SegmentTwistSupports
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.CuspidalSupport
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace GaloisFromLocalComponents
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {𝒰 : DefiniteUnitaryDatum₂ 2 K} {ι : Ql l ≃+* ℂ} {x : 𝒰.X}
  {R : Rep 2 (Ol l)}

theorem sph (h2 : T.LocalIsotypicFunctionSpaces) (h : LC 𝒰 ι x R) : ∀ w P, Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w 2) 1 ≠ ⊥ → Unram K P R ∧
    ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w 2) 1,
      hkR (tr 𝒰.D w) (Kx w 2) (Kx w 2) 1 (diagonalPowerOnSet ϖ (firstS 2 1)) f = ι (gen R φ⁻¹).val.trace • f ∧
      (Ideal.absNorm w.asIdeal : ℂ) ^ (2 * (2 - 1) / 2) • tr 𝒰.D w (diagonalPowerOnSet ϖ Finset.univ) f =
        ι (gen R φ⁻¹).val.det • f := by
  intro w P hgd hw hl hne
  have hP := hw.1
  obtain rfl := S1.place_eq_of_over hw hP
  obtain ⟨τ, hτg, hiso, -, hfr, -⟩ := h.loc P hP hl hgd
  obtain ⟨-, -, hsp, -, hsat⟩ := h2 K _ 𝒰.Γ (𝒰.D.i _) (tr 𝒰.D _) (𝒰.V x) τ (fun _ _ => rfl) hτg hiso
  have hs := hsp hne
  obtain ⟨hU, hch⟩ := hfr hs
  obtain ⟨hc2, hk⟩ := hsat hs
  refine ⟨hU, fun ϖ φ hϖ hφ f hf => ?_⟩
  obtain ⟨e1, e2⟩ := hk ϖ hϖ f hf
  have hc := hch φ hφ
  obtain ⟨z1, z2, hz⟩ := Multiset.card_eq_two.1 hc2
  have hq : (GaloisComparison.qq K P : ℝ) = (Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal : ℝ) := by exact_mod_cast S1.residueCard_eq_absNorm₁₀ hw
  set M := (gen R φ⁻¹).val
  set c : ℂ := ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ)
  have hcc : c * c = (Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), hq]; simp
  have ht : ι M.trace = c * (AutomorphicTensorProduct.sat τ).sum := S1.trace_hp ι M c _ hc2 two_pos hc
  have hd : ι M.det = c * c * (z1 * z2) := by
    have e : ι M.det = (M.charpoly.map ι.toRingHom).coeff 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff, coeff_map]; simp
    rw [e, hc]; erw [hz]; simp [mul_coeff_zero]; ring
  have hc' : c = ((√(Ideal.absNorm (PolarisedDeformation.pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) := by simp only [c, hq]
  refine ⟨by rw [e1, ht, hc']; rfl, ?_⟩
  rw [e2, smul_smul, hd, hcc]; erw [hz]; simp; rfl
end GaloisFromLocalComponents
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace GaloisFromLocalComponents
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {𝒰 : DefiniteUnitaryDatum₂ 2 K} {ι : Ql l ≃+* ℂ} {x : 𝒰.X}
  {R : Rep 2 (Ol l)}

theorem ps (hg : T.Gen2) (h : LC 𝒰 ι x R) : ∀ w P ϖ (b : Fin 2 → ℕ) (hb : ∀ i, b i < 2) (χ : Fin 2 → Fv w → ℂ)
    (u : ℕ → ℂ), Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P → Unif ϖ → Monotone b → (∀ j, IsTameChar w (χ j)) →
    (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Par w b) (chB w b χ) ≠ ⊥ →
    ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩), f ≠ 0 →
    (∀ j ≤ 2, u j ≠ 0 ∧ hkR (tr 𝒰.D w) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)
      (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩) (diagonalPowerOnSet ϖ (firstS 2 j)) f = u j • f) →
    PSg w P R ϖ (fun i y => ι.symm (χ ⟨b i, hb i⟩ y))
      fun i => ι.symm ((Ideal.absNorm w.asIdeal : ℂ) ^ i.val * u (i + 1) / u i) := by
  intro w P ϖ b hb χ u hgd hw hl hϖ hmono hχ hdist hpar f hf hf0 hu
  have hP := hw.1
  obtain rfl := S1.place_eq_of_over hw hP
  set y₀ := PolarisedDeformation.pt K P hP with hy₀
  obtain ⟨τ, hτg, hiso, ⟨h0, hd1, hne1⟩, -, htr⟩ := h.loc P hP hl hgd
  let ι₀ : ℂ ≃+* ℂ := RingEquiv.refl ℂ
  have hW : 𝒰.V x ≤ Submodule.span ℂ {f | ∃ φ : τ.Y →ₛₗ[ι₀.symm.toRingHom] (𝒰.Γ → ℂ), (∀ y, φ y ∈ 𝒰.V x) ∧
      (∀ h y, φ (τ.π h y) = tr 𝒰.D _ h (φ y)) ∧ ∃ y, f = φ y} := hiso
  obtain ⟨y, hy, hy0, hyu⟩ := S1.eig_vec finIdx (uComm finIdx) ι₀ τ hτg (tr 𝒰.D _) (𝒰.V x)
    hW (fun i => χ ⟨b i, hb i⟩) (fun i => hχ _) ϖ hϖ u hf hf0 (fun j hj => (hu j hj).2)
  obtain ⟨ξ, hξc, hξs, hξu, hξϖ⟩ := jac y₀ 2 τ (fun i t => ι₀ (χ ⟨b i, hb i⟩ t)) ϖ (fun j => ι₀ (u j))
    hτg (fun i => S1.tame_map ι₀ (hχ _)) hϖ y hy hy0 (fun j hj => ⟨(hu j hj).1, hyu j hj⟩)
  have hgp : WeilDeligneTheory.GoodPsi y₀ (AutomorphicTensorProduct.ψv y₀.v) := WeilDeligneTheory.F.psi_good (WeilDeligneTheory.ptV K y₀.v)
  have hgen := (hg y₀ τ (AutomorphicTensorProduct.ψv y₀.v) hgp hτg).resolve_right fun e => hne1 (e h0 hd1)
  have hunl := T.psi y₀ 2 τ (AutomorphicTensorProduct.ψv y₀.v) b hb (fun j t => ι₀ (χ j t)) ξ hgp hτg hgen hmono
    (fun j => S1.tame_map ι₀ (hχ j)) hdist
    (S1.par_ne finIdx ι₀ τ hτg (tr 𝒰.D _) (𝒰.V x) hW b χ hχ hpar) hξc hξs
  obtain ⟨hfin, htr'⟩ := htr ξ hξc hξs hunl
  let ξ' : Fin 2 → (Fv y₀.v)ˣ →* (Ql l)ˣ := fun i =>
    (Units.map ι.symm.toRingHom.toMonoidHom).comp (ξ i * BaseChangeAndInduction.nu y₀ (-1 / 2))
  have hξ'v : ∀ i t, ((ξ' i t : (Ql l)ˣ) : Ql l) =
      ι.symm ((ξ i t : ℂ) * (BaseChangeAndInduction.nu y₀ (-1 / 2) t : ℂ)) := fun i t => by simp [ξ']
  have hps := T.principalSeriesOfTraces_holds l 2 K y₀.v P R ϖ ξ' (fun i y => ι.symm (χ ⟨b i, hb i⟩ y)) hw
    (S1.isRep_mono h.cont inf_le_right) hϖ (fun i => GroupRingTwist.tame_map ι.symm.toRingHom (hχ _)) (fun i t ht => by
      have h1 : (BaseChangeAndInduction.nu y₀ (-1 / 2) t : ℂ) = 1 := by
        rw [show BaseChangeAndInduction.nu y₀ (-1 / 2) t = 1 from WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one _ ht]; simp
      erw [hξ'v, hξu i t ht, h1, mul_one]; rfl)
    hfin (fun g hg t ht => by
      obtain ⟨hW', ht'⟩ := S1.rc_unit hP t ht
      subst ht'
      have h := htr' ⟨g, hW'⟩
      apply ι.injective
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      erw [hξ'v, RingEquiv.apply_symm_apply]
      simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hW']
      simp [MonoidHom.mul_apply]
      rfl)
  convert hps using 1
  funext i
  erw [hξ'v, S1.nu_pi y₀ hϖ]
  have e : (Ideal.absNorm y₀.v.asIdeal : ℂ) ^ (-(-1 / 2 : ℂ)) =
      (Ideal.absNorm y₀.v.asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) := by congr 1; norm_num
  rw [e, hξϖ i]
  rfl
end GaloisFromLocalComponents
end RankTwoModularityLifting
end
end
section

namespace RankTwoModularityLifting
theorem galois_of_localComponents (h2 : T.LocalIsotypicFunctionSpaces) (hg : T.Gen2) : T.GalN := fun _ _ _ _ _ _ _ _ _ h =>
  ⟨h.cont, h.pol, h.inert, GaloisFromLocalComponents.sph h2 h, GaloisFromLocalComponents.ps hg h⟩
end RankTwoModularityLifting
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace IwahoriBorelCharacter₂
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

def χ0 : Fin 0 → Fv v → ℂ := fun i => i.elim0

theorem borelChar_trivial (b : Fin 2 → ℕ) : chB v b (χ0 (v := v)) = 1 := funext fun g => by simp [chB]

theorem borelChar_trivial_refl (b : Fin 2 → ℕ) : (chB v b fun j y => (RingEquiv.refl ℂ) (χ0 (v := v) j y)) = 1 :=
  funext fun g => by simp [chB]

theorem iwahori_two_eq : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 = AutomorphicRepresentationsGL.Iw v 2 := by
  refine le_antisymm TameTaylorWilesSystems.A2.iwahoriSubgroup_le_iwahoriSubgroup ((Subgroup.closure_le _).2 fun g hg => ?_)
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  exact ((TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun i => i.val) 1).2.1 g).2
    ⟨fun i j => ⟨(UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1 i j), (UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.2 i j)⟩,
      fun i j hij => (UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (hg.2 i j hij)⟩

variable {Γ : Type} [Group Γ] {i : Gv v 2 →* Γ} {T : Representation ℂ (Gv v 2) (Γ → ℂ)}
  {W : Submodule ℂ (Γ → ℂ)} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)}

theorem isotypic_eq_span_intertwiner_images (hT : ∀ h f, T h f = SymplecticTransfer.rt (i h) f) (hI : QuaternionJacquetLanglands.IsIsotypic₂ i W ρ) :
    W ≤ Submodule.span ℂ {f | ∃ φ : ρ.Y →ₛₗ[(RingEquiv.refl ℂ).symm.toRingHom] (Γ → ℂ), (∀ y, φ y ∈ W) ∧
      (∀ h y, φ (ρ.π h y) = T h (φ y)) ∧ ∃ y, f = φ y} := by
  refine hI.trans (Submodule.span_mono ?_)
  rintro f ⟨j, h1, h2, y, rfl⟩
  exact ⟨{ toFun := j, map_add' := j.map_add, map_smul' := fun c y => by simp }, h1,
    fun h y => by show j (ρ.π h y) = T h (j y); rw [hT, h2], y, rfl⟩

variable (hρ : ρ.Good) (hW : W ≤ Submodule.span ℂ {f | ∃ φ : ρ.Y →ₛₗ[(RingEquiv.refl ℂ).symm.toRingHom] (Γ → ℂ),
  (∀ y, φ y ∈ W) ∧ (∀ h y, φ (ρ.π h y) = T h (φ y)) ∧ ∃ y, f = φ y})
include hρ hW

theorem sph_of (hne : W ⊓ Iso T (Kx v 2) 1 ≠ ⊥) : ρ.Sph := by
  have h := S1.par_ne TameTaylorWilesSystems.finIdx (RingEquiv.refl ℂ) ρ hρ T W hW (fun _ => 0) χ0 (fun j => j.elim0)
    (by rwa [borelChar_trivial])
  rw [borelChar_trivial_refl] at h
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨y0, y00, fun k hk => by simpa using S1.mem_Iso.1 hy0 k (by rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk; exact hk)⟩

theorem fix_of (hne : W ⊓ Iso T (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 ≠ ⊥) : AutomorphicRepresentationsGL.Fixes ρ (AutomorphicRepresentationsGL.Iw v 2) := by
  have h := S1.par_ne TameTaylorWilesSystems.finIdx (RingEquiv.refl ℂ) ρ hρ T W hW (fun i => i.val) χ0 (fun j => j.elim0)
    (by rwa [borelChar_trivial])
  rw [borelChar_trivial_refl] at h
  obtain ⟨y0, hy0, y00⟩ := (Submodule.ne_bot_iff _).1 h
  exact ⟨y0, y00, fun k hk => by simpa using S1.mem_Iso.1 hy0 k (by rw [← iwahori_two_eq (v := v)] at hk; exact hk)⟩

theorem eig {α : Fin 2 → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM ρ α) {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {j : ℕ} (hj : j ≤ 2)
    {f : Γ → ℂ} (hf : f ∈ W ⊓ Iso T (Kx v 2) 1) :
    hkR T (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ (firstS 2 j)) f = ((SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 j)) : ℂ) *
      ∑ S ∈ Finset.powersetCard j Finset.univ, ∏ i ∈ S, α i) • f := by
  rw [← borelChar_trivial (v := v) (fun _ => 0)] at hf
  obtain ⟨n, φ, y, hφ, hy, rfl⟩ :=
    S1.par_vec TameTaylorWilesSystems.finIdx (RingEquiv.refl ℂ) ρ hρ T W hW (fun _ => 0) χ0 (fun j => j.elim0) hf
  have := (TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS 2 j))).1
  simp only [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := hy k
  rw [borelChar_trivial_refl] at hk
  rw [← S1.map_doubleCoset_hecke (RingEquiv.refl ℂ) ρ.π T (φ k) (hφ k).2 _ _ 1 1 (fun _ => by simp),
    ParahoricBlocks.sph_j TameTaylorWilesSystems.finIdx hα hϖ hj hk, map_smulₛₗ]
  rfl
omit hρ hW

theorem sq2 : (Ideal.absNorm v.asIdeal : ℂ) ^ ((((2 : ℕ) : ℂ) - 1) / 2) =
    ((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  norm_num

theorem delta_two : SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 2)) = 1 := by
  have hq := SymplecticTransfer.residueCard_pos₃ v
  have e : LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 2) = fun _ => 1 := funext fun i => by
    simp [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj]
  rw [e, SymplecticTransfer.δnh, Fin.prod_univ_two, ← Real.rpow_add hq]
  norm_num

theorem cen_comm (ϖ : (Fv v)ˣ) (u : Gv v 2) : diagonalPowerOnSet ϖ Finset.univ * u = u * diagonalPowerOnSet ϖ Finset.univ :=
  Units.ext (Matrix.ext fun a b => by simp [diagonalPowerOnSet, uniformiserDiagonal₂, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm])

theorem hecke_central_eq_action {M : Type} [AddCommGroup M] [Module ℂ M] (T : Representation ℂ (Gv v 2) M) (ϖ : (Fv v)ˣ)
    {f : M} (hf : f ∈ Iso T (Kx v 2) 1) :
    hkR T (Kx v 2) (Kx v 2) 1 (diagonalPowerOnSet ϖ Finset.univ) f = T (diagonalPowerOnSet ϖ Finset.univ) f := by
  haveI : Unique (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) (diagonalPowerOnSet ϖ Finset.univ)) := ⟨⟨QuotientGroup.mk (1 : Kx v 2)⟩, fun c => by
    induction c using QuotientGroup.induction_on with
    | H x =>
      show QuotientGroup.mk x = QuotientGroup.mk (1 : Kx v 2)
      rw [QuotientGroup.eq, IwahoriCharacters.mem_cap, mul_assoc, ← cen_comm, ← mul_assoc, inv_mul_cancel, one_mul]
      exact (x⁻¹ * 1).2⟩
  have hk : ∀ u ∈ Kx v 2, T u f = f := fun u hu => by simpa using S1.mem_Iso.1 hf u hu
  rw [hkR, finsum_unique, LinearMap.smul_apply, Pi.one_apply, one_smul, ← cen_comm, map_mul,
    Module.End.mul_apply]
  exact congrArg _ (hk _ (Subtype.prop _))

theorem first22 : firstS 2 2 = Finset.univ := by decide

theorem pc2 (α : Fin 2 → ℂ) : ∑ S ∈ Finset.powersetCard 2 Finset.univ, ∏ i ∈ S, α i = ∏ i, α i := by
  rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {Finset.univ} by decide, Finset.sum_singleton]
end IwahoriBorelCharacter₂
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace IwahoriBorelCharacter₂
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

abbrev kk (v : HeightOneSpectrum (𝓞 K)) : Type := IsLocalRing.ResidueField (v.adicCompletionIntegers K)

def r (x : Fv v) : kk v := if h : Valued.v x ≤ 1 then IsLocalRing.residue _ ⟨x, h⟩ else 0

theorem r_eq {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y ≤ 1) :
    r x = r y ↔ Valued.v (x - y) < 1 := by
  have hxy : Valued.v (x - y) ≤ 1 := Valuation.map_sub_le _ hx hy
  rw [r, r, dif_pos hx, dif_pos hy, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have : (⟨x, hx⟩ - ⟨y, hy⟩ : v.adicCompletionIntegers K) = ⟨x - y, hxy⟩ := rfl
  rw [this, HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨fun h => lt_of_le_of_ne hxy h, fun h => h.ne⟩

theorem r_surj (t : kk v) : ∃ x : Fv v, Valued.v x ≤ 1 ∧ r x = t := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective t
  exact ⟨a, a.2, dif_pos (show Valued.v (a : Fv v) ≤ 1 from a.2)⟩

def In (x : Gv v 2) : Prop := ∀ i j, Valued.v (x.val i j) ≤ 1 ∧ Valued.v (x⁻¹.val i j) ≤ 1

theorem In.inv {x : Gv v 2} (h : In x) : In x⁻¹ := fun i j => by simpa [and_comm] using h i j

theorem valuation_det_le_one_of_entries {x : Gv v 2} (h : ∀ i j, Valued.v (x.val i j) ≤ 1) : Valued.v x.val.det ≤ 1 := by
  rw [Matrix.det_fin_two]
  exact Valuation.map_sub_le _ (by rw [map_mul]; exact mul_le_one' (h _ _) (h _ _))
    (by rw [map_mul]; exact mul_le_one' (h _ _) (h _ _))

theorem valuation_det_eq_one {x : Gv v 2} (h : In x) : Valued.v x.val.det = 1 := by
  have e : Valued.v x.val.det * Valued.v x⁻¹.val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  exact le_antisymm (valuation_det_le_one_of_entries fun i j => (h i j).1)
    (e ▸ mul_le_of_le_one_right' (valuation_det_le_one_of_entries fun i j => (h i j).2))

theorem inv_e (x : Gv v 2) : x⁻¹.val = (x.val.det)⁻¹ •
    !![x.val 1 1, -x.val 0 1; -x.val 1 0, x.val 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']

theorem inv_apply_zero_one (x : Gv v 2) : x⁻¹.val 0 1 = -(x.val.det)⁻¹ * x.val 0 1 := by
  rw [inv_e]; simp

theorem inv_mul_apply_zero_one (x y : Gv v 2) : (x⁻¹ * y).val 0 1 =
    (x.val.det)⁻¹ * (x.val 1 1 * y.val 0 1 - x.val 0 1 * y.val 1 1) := by
  rw [Units.val_mul, inv_e]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem v01 {x : Gv v 2} (y : Gv v 2) (h : In x) : Valued.v ((x⁻¹ * y).val 0 1) =
    Valued.v (x.val 1 1 * y.val 0 1 - x.val 0 1 * y.val 1 1) := by
  rw [inv_mul_apply_zero_one, map_mul, map_inv₀, valuation_det_eq_one h]; simp

theorem valuation_inv_entry_zero_one {x : Gv v 2} (h : In x) : Valued.v (x⁻¹.val 0 1) = Valued.v (x.val 0 1) := by
  rw [inv_apply_zero_one, map_mul, Valuation.map_neg, map_inv₀, valuation_det_eq_one h]; simp

theorem low_le {x : Fv v} (h : Valued.v x < 1) : Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v x = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx)).symm⟩
  rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h
  rw [hk, WithZero.exp_le_exp]; omega

theorem ev_lt : (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

variable {ϖ : (Fv v)ˣ}

theorem d_val : (diagonalPowerOnSet ϖ (firstS 2 1)).val = Matrix.diagonal ![(ϖ : Fv v), 1] := by
  show Matrix.diagonal _ = _
  congr 1; funext i; fin_cases i <;> simp [firstS]

theorem d_inv : (diagonalPowerOnSet ϖ (firstS 2 1))⁻¹.val = Matrix.diagonal ![(ϖ : Fv v)⁻¹, 1] := by
  show Matrix.diagonal _ = _
  congr 1; funext i; fin_cases i <;> simp [firstS]

theorem conj_g (h : Gv v 2) (i j : Fin 2) : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * h * diagonalPowerOnSet ϖ (firstS 2 1)).val i j =
    ![(ϖ : Fv v)⁻¹, 1] i * h.val i j * ![(ϖ : Fv v), 1] j := by
  rw [Units.val_mul, Units.val_mul, d_val, d_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem c00 (h : Gv v 2) : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * h * diagonalPowerOnSet ϖ (firstS 2 1)).val 0 0 = h.val 0 0 :=
  (conj_g h 0 0).trans ((mul_comm _ _).trans (mul_inv_cancel_left₀ ϖ.ne_zero _))

theorem c01 (h : Gv v 2) : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * h * diagonalPowerOnSet ϖ (firstS 2 1)).val 0 1 =
    (ϖ : Fv v)⁻¹ * h.val 0 1 := (conj_g h 0 1).trans (mul_one _)

theorem c10 (h : Gv v 2) : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * h * diagonalPowerOnSet ϖ (firstS 2 1)).val 1 0 =
    h.val 1 0 * ϖ := (conj_g h 1 0).trans (congrArg (· * (ϖ : Fv v)) (one_mul _))

theorem c11 (h : Gv v 2) : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * h * diagonalPowerOnSet ϖ (firstS 2 1)).val 1 1 = h.val 1 1 :=
  (conj_g h 1 1).trans ((mul_one _).trans (one_mul _))

theorem conj_le (hϖ : Unif ϖ) {x : Gv v 2} (h : ∀ i j, Valued.v (x.val i j) ≤ 1)
    (h1 : Valued.v (x.val 0 1) < 1) :
    ∀ i j, Valued.v (((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * x * diagonalPowerOnSet ϖ (firstS 2 1)).val i j) ≤ 1 := by
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · rw [c00]; exact h _ _
  · rw [c01, map_mul, map_inv₀, hϖ]
    exact inv_mul_le_one_of_le₀ (low_le h1) zero_le'
  · rw [c10, map_mul, hϖ]; exact mul_le_one' (h _ _) ev_lt.le
  · rw [c11]; exact h _ _

theorem cap_iff {b : Fin 2 → ℕ} (hb : b 0 ≤ b 1) (hϖ : Unif ϖ) {x : Gv v 2} (hx : x ∈ Par v b) :
    (diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * x * diagonalPowerOnSet ϖ (firstS 2 1) ∈ Par v b ↔ Valued.v (x.val 0 1) < 1 := by
  have hP := fun y => (TameTaylorWilesSystems.finIdx K v 2 b b 1).2.1 y
  have hi : In x := ((hP x).1 hx).1
  rw [hP]
  constructor
  · rintro ⟨h1, -⟩
    have h2 := (h1 0 1).1
    rw [c01, map_mul, map_inv₀, hϖ] at h2
    exact lt_of_le_of_lt ((inv_mul_le_one₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 h2) ev_lt
  · intro hlt
    have c := conj_le hϖ (fun i j => (hi i j).1) hlt
    have c' := conj_le (x := x⁻¹) hϖ (fun i j => (hi i j).2) (by rwa [valuation_inv_entry_zero_one hi])
    have e : ((diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * x * diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ =
        (diagonalPowerOnSet ϖ (firstS 2 1))⁻¹ * x⁻¹ * diagonalPowerOnSet ϖ (firstS 2 1) := by group
    refine ⟨fun i j => ⟨c i j, e ▸ c' i j⟩, ?_⟩
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _),
      fun h => absurd h (not_lt.2 hb)⟩, Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩⟩
    rw [c10, map_mul, hϖ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (hi 1 0).1) ev_lt

end IwahoriBorelCharacter₂
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting
namespace IwahoriBorelCharacter₂
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem vm1 {x y : Fv v} (hx : Valued.v x ≤ 1) (hy : Valued.v y < 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem vm2 {x y : Fv v} (hx : Valued.v x < 1) (hy : Valued.v y ≤ 1) : Valued.v (x * y) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) hx

theorem valuation_lowerRight_eq_one {x : Gv v 2} (h : In x) (h1 : Valued.v (x.val 1 0) < 1) : Valued.v (x.val 1 1) = 1 := by
  by_contra hd
  have hl := lt_of_le_of_ne (h 1 1).1 hd
  have e := valuation_det_eq_one h
  rw [Matrix.det_fin_two] at e
  exact absurd e (Valuation.map_sub_lt _ (vm1 (h 0 0).1 hl) (vm1 (h 0 1).1 h1)).ne

theorem col_u {x : Gv v 2} (h : In x) (hd : Valued.v (x.val 1 1) < 1) : Valued.v (x.val 0 1) = 1 := by
  by_contra h0
  have hl := lt_of_le_of_ne (h 0 1).1 h0
  have e := valuation_det_eq_one h
  rw [Matrix.det_fin_two] at e
  exact absurd e (Valuation.map_sub_lt _ (vm1 (h 0 0).1 hd) (vm2 hl (h 1 0).1)).ne

def ph (x : Gv v 2) : Option (kk v) :=
  if Valued.v (x.val 1 1) = 1 then some (r (x.val 0 1 / x.val 1 1)) else none

theorem eq_iff_valuation_minor_lt_one {x y : Gv v 2} (hx : In x) (hy : In y) :
    ph x = ph y ↔ Valued.v (x.val 1 1 * y.val 0 1 - x.val 0 1 * y.val 1 1) < 1 := by
  by_cases a : Valued.v (x.val 1 1) = 1 <;> by_cases c : Valued.v (y.val 1 1) = 1
  · have x0 : x.val 1 1 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [a]; exact one_ne_zero)
    have y0 : y.val 1 1 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [c]; exact one_ne_zero)
    have hxd : Valued.v (x.val 0 1 / x.val 1 1) ≤ 1 := by rw [map_div₀, a, div_one]; exact (hx 0 1).1
    have hyd : Valued.v (y.val 0 1 / y.val 1 1) ≤ 1 := by rw [map_div₀, c, div_one]; exact (hy 0 1).1
    have e : x.val 0 1 / x.val 1 1 - y.val 0 1 / y.val 1 1 =
        (x.val 0 1 * y.val 1 1 - x.val 1 1 * y.val 0 1) / (x.val 1 1 * y.val 1 1) := by
      field_simp
    rw [ph, ph, if_pos a, if_pos c, Option.some_inj, r_eq hxd hyd, e, map_div₀, map_mul, a, c, mul_one,
      div_one, Valuation.map_sub_swap]
  · have yl := lt_of_le_of_ne (hy 1 1).1 c
    have h3 : Valued.v (x.val 1 1 * y.val 0 1) = 1 := by rw [map_mul, a, col_u hy yl, one_mul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ph, ph, if_pos a, if_neg c] at h; exact absurd h (by simp)
    · have := Valuation.map_add_lt _ h (vm1 (hx 0 1).1 yl)
      rw [sub_add_cancel] at this
      exact absurd h3 this.ne
  · have xl := lt_of_le_of_ne (hx 1 1).1 a
    have h3 : Valued.v (x.val 0 1 * y.val 1 1) = 1 := by rw [map_mul, c, col_u hx xl, one_mul]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ph, ph, if_neg a, if_pos c] at h; exact absurd h (by simp)
    · have := Valuation.map_sub_lt _ (vm2 xl (hy 0 1).1) h
      rw [sub_sub_cancel] at this
      exact absurd h3 this.ne
  · have xl := lt_of_le_of_ne (hx 1 1).1 a
    have yl := lt_of_le_of_ne (hy 1 1).1 c
    refine ⟨fun _ => Valuation.map_sub_lt _ (vm2 xl (hy 0 1).1) (vm1 (hx 0 1).1 yl), fun _ => ?_⟩
    rw [ph, ph, if_neg a, if_neg c]

theorem card_q {U S : Type} [Group U] (H : Subgroup U) (φ : U → S) (h : ∀ x y, φ x = φ y ↔ x⁻¹ * y ∈ H) :
    Nat.card (U ⧸ H) = Nat.card (Set.range φ) := by
  have e : QuotientGroup.leftRel H = Setoid.ker φ :=
    Setoid.ext fun x y => QuotientGroup.leftRel_apply.trans (h x y).symm
  show Nat.card (Quotient (QuotientGroup.leftRel H)) = _
  rw [e]
  exact Nat.card_congr (Setoid.quotientKerEquivRange φ)

variable {ϖ : (Fv v)ˣ}

theorem card_par {b : Fin 2 → ℕ} (hb : b 0 ≤ b 1) (hϖ : Unif ϖ) :
    Nat.card (Par v b ⧸ cap (Par v b) (Par v b) (diagonalPowerOnSet ϖ (firstS 2 1))) =
      Nat.card (Set.range fun u : Par v b => ph u.val) := by
  refine card_q _ _ fun x y => ?_
  have hP := fun y => (TameTaylorWilesSystems.finIdx K v 2 b b 1).2.1 y
  have hx : In x.val := ((hP _).1 x.2).1
  have hy : In y.val := ((hP _).1 y.2).1
  rw [eq_iff_valuation_minor_lt_one hx hy, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cap, cap_iff hb hϖ (x⁻¹ * y).2]
  show _ ↔ Valued.v (((x.val)⁻¹ * y.val).val 0 1) < 1
  rw [v01 y.val hx]

theorem m_le {a b c d : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) (hc : Valued.v c ≤ 1)
    (hd : Valued.v d ≤ 1) : ∀ i j, Valued.v ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) (Fv v)) i j) ≤ 1 :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨ha, hb⟩, Fin.forall_fin_two.2 ⟨hc, hd⟩⟩

def eb (c : Fv v) : Gv v 2 := ⟨!![1, c; 0, 1], !![1, -c; 0, 1],
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> ring,
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> ring⟩

def swapPermutationMatrix₂ : Gv v 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> ring,
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; congr <;> ring⟩

theorem v1 : Valued.v (1 : Fv v) ≤ 1 := (map_one _).le
theorem v0 : Valued.v (0 : Fv v) ≤ 1 := by rw [map_zero]; exact zero_le'

theorem eb_mem_Par_of_valuation_le_one {b : Fin 2 → ℕ} (hb : b 0 ≤ b 1) {c : Fv v} (hc : Valued.v c ≤ 1) : eb c ∈ Par v b := by
  refine ((TameTaylorWilesSystems.finIdx K v 2 b b 1).2.1 _).2 ⟨fun i j => ⟨m_le v1 hc v0 v1 i j,
    m_le v1 (by rwa [Valuation.map_neg]) v0 v1 i j⟩, ?_⟩
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _),
    fun h => absurd h (not_lt.2 hb)⟩, Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => absurd h (lt_irrefl _)⟩⟩
  show Valued.v (0 : Fv v) < 1
  rw [map_zero]; exact zero_lt_one

theorem swap_mem_maximalCompact : (swapPermutationMatrix₂ : Gv v 2) ∈ Kx v 2 :=
  ((TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) 1).2.1 _).2 ⟨fun i j => ⟨m_le v0 v1 v1 v0 i j, m_le v0 v1 v1 v0 i j⟩,
    fun _ _ h => absurd h (lt_irrefl _)⟩

theorem ph_eb_eq_some (c : Fv v) : ph (eb c) = some (r c) := by
  show (if Valued.v (1 : Fv v) = 1 then some (r (c / 1)) else none) = _
  rw [if_pos (map_one _), div_one]

theorem ph_sw_eq_none : ph (swapPermutationMatrix₂ : Gv v 2) = none := by
  show (if Valued.v (0 : Fv v) = 1 then some (r ((1 : Fv v) / 0)) else none) = _
  rw [if_neg (by rw [map_zero]; exact zero_ne_one)]

theorem fin_k : Finite (kk v) :=
  Nat.finite_of_card_ne_zero (by rw [AutomorphyLiftingStatement.card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)

theorem cnt_k (hϖ : Unif ϖ) : Nat.card (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) =
    Ideal.absNorm v.asIdeal + 1 := by
  rw [card_par (b := fun _ => 0) le_rfl hϖ]
  have e : Set.range (fun u : Kx v 2 => ph u.val) = Set.univ := Set.eq_univ_of_forall fun o => by
    cases o with
    | none => exact ⟨⟨swapPermutationMatrix₂, swap_mem_maximalCompact⟩, ph_sw_eq_none⟩
    | some t =>
      obtain ⟨c, hc, rfl⟩ := r_surj t
      exact ⟨⟨eb c, eb_mem_Par_of_valuation_le_one le_rfl hc⟩, ph_eb_eq_some c⟩
  have := fin_k (v := v)
  have := Fintype.ofFinite (kk v)
  rw [e, Nat.card_congr (Equiv.Set.univ _), Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card, AutomorphyLiftingStatement.card_res]

theorem cnt_i (hϖ : Unif ϖ) : Nat.card (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ⧸ cap (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) =
    Ideal.absNorm v.asIdeal := by
  have hb : (fun i : Fin 2 => i.val) 0 ≤ (fun i : Fin 2 => i.val) 1 := by simp
  rw [card_par hb hϖ]
  have e : Set.range (fun u : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 => ph u.val) = Set.range some := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      have hP := ((TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun i => i.val) 1).2.1 u.val).1 u.2
      exact ⟨_, (if_pos (valuation_lowerRight_eq_one hP.1 (hP.2 1 0 (by simp)))).symm⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨c, hc, rfl⟩ := r_surj t
      exact ⟨⟨eb c, eb_mem_Par_of_valuation_le_one hb hc⟩, ph_eb_eq_some c⟩
  rw [e, Nat.card_range_of_injective (Option.some_injective _), AutomorphyLiftingStatement.card_res]

end IwahoriBorelCharacter₂
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain TameTaylorWilesSystems

noncomputable section
namespace RankTwoModularityLifting

theorem loc2 : T.LocalIsotypicFunctionSpaces := by
  intro K _ v Γ _ i T W ρ hT hρ hI
  have hW := IwahoriBorelCharacter₂.isotypic_eq_span_intertwiner_images hT hI
  refine ⟨IwahoriBorelCharacter₂.iwahori_two_eq, UnitaryFormTowers.maximalCompact_eq_integralGL₃, IwahoriBorelCharacter₂.sph_of hρ hW, IwahoriBorelCharacter₂.fix_of hρ hW, fun s => ?_⟩
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex hρ s
  obtain ⟨β, hβ, e⟩ : ∃ β, AutomorphicRepresentationsGL.HeckeM ρ β ∧ AutomorphicTensorProduct.sat ρ = AutomorphicRepresentationsGL.ms β :=
    Classical.epsilon_spec (p := fun t => ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ t = AutomorphicRepresentationsGL.ms α) ⟨_, α, hα, rfl⟩
  rw [e]
  refine ⟨by simp, fun ϖ hϖ f hf => ⟨?_, ?_⟩⟩
  · rw [IwahoriBorelCharacter₂.eig hρ hW hβ hϖ (by norm_num) hf, ParahoricBlocks.delta_one v (by norm_num), IwahoriBorelCharacter₂.sq2,
      Finset.powersetCard_one, Finset.sum_map]
    congr 2
    simp [Finset.sum]
  · rw [← IwahoriBorelCharacter₂.hecke_central_eq_action T ϖ (Submodule.mem_inf.1 hf).2, ← IwahoriBorelCharacter₂.first22, IwahoriBorelCharacter₂.eig hρ hW hβ hϖ le_rfl hf,
      IwahoriBorelCharacter₂.delta_two, IwahoriBorelCharacter₂.pc2]
    simp [Finset.prod]

theorem cnt : T.Cnt := fun _ _ _ _ _ hϖ => ⟨IwahoriBorelCharacter₂.cnt_k hϖ, IwahoriBorelCharacter₂.cnt_i hϖ⟩
end RankTwoModularityLifting
end
end
section
open scoped NumberField Pointwise
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open AutomorphicRepresentationsGL (Hecke)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace FiniteOrderCharacterChoice
variable {L : Fld} [NumberField L]
theorem fin_range (χ : Hecke L) (h : IsOfFinOrder χ.χ) : Finite χ.χ.range := by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have : NeZero n := ⟨hn.ne'⟩
  refine Set.Finite.subset (Set.finite_coe_iff.1 (inferInstance : Finite (rootsOfUnity n ℂ))) ?_
  rintro _ ⟨a, rfl⟩
  exact (mem_rootsOfUnity _ _).2 (by simpa using DFunLike.congr_fun e a)
theorem ker_open (χ : Hecke L) (h : IsOfFinOrder χ.χ) : IsOpen (χ.χ.ker : Set (WeilDeligneTheory.IdeleGroup₄ L)) := by
  have := fin_range χ h
  have hf : (χ.χ.range : Set ℂˣ).Finite := Set.toFinite _
  have e : (χ.χ.ker : Set (WeilDeligneTheory.IdeleGroup₄ L)) = χ.χ ⁻¹' ((χ.χ.range : Set ℂˣ) \ {1})ᶜ := by
    ext a; simp [MonoidHom.mem_ker]
  rw [e]; exact (hf.sdiff.isClosed).isOpen_compl.preimage χ.cont
theorem gal (χ : Hecke L) (h : IsOfFinOrder χ.χ) : ∃ ψ : Gal L →* χ.χ.range,
    IsOpen (ψ.ker : Set (Gal L)) ∧ ∀ (w : TameTaylorWilesSystems.Pl L) P (o : Ov w P) (g : Gal L) (hw : (g : G) ∈ (ParahoricReciprocityLemmas.pt o).W),
      (ψ g : ℂˣ) = χ.χ (WeilDeligneTheory.F.atI w (WeilDeligneTheory.weilReciprocityMap (ParahoricReciprocityLemmas.pt o) ⟨g, hw⟩)) := by
  have := fin_range χ h
  obtain ⟨ψ, -, -, -, ho, -, h5⟩ := WeilDeligneTheory.exists_gal (WeilDeligneTheory.hecke' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil) χ.χ.rangeRestrict
    (by rw [MonoidHom.ker_rangeRestrict]; exact ker_open χ h) (fun u => Subtype.ext (χ.triv u))
  exact ⟨ψ, ho, fun w P o g hw => congrArg Subtype.val (h5 w P o.1 o.2 ⟨g, hw⟩ g _ rfl (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w _)).symm⟩
theorem unit (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) {A : Subgroup ℂˣ} [Finite A] (r : A) :
    ∃ u : (Ol l)ˣ, ((u : Ol l) : Ql l) = ι.symm ((r : ℂˣ) : ℂ) := by
  obtain ⟨n, hn, hr⟩ := (isOfFinOrder_of_finite r).exists_pow_eq_one
  have h1 : ((r : ℂˣ) : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hr]; rfl
  set x := ι.symm ((r : ℂˣ) : ℂ)
  have hx : x ^ n = 1 := by rw [← map_pow, h1, map_one]
  have key : ∀ y : Ql l, y ^ n = 1 → y ∈ Ol l := fun y hy => (ValuationSubring.mem_or_inv_mem _ y).elim id
    fun hi => by
      have h : y ^ (n - 1) * y = 1 := (pow_sub_one_mul hn.ne' y).trans hy
      rw [show y = y⁻¹ ^ (n - 1) by rw [inv_pow, ← inv_eq_of_mul_eq_one_left h, inv_inv]]
      exact pow_mem hi _
  have x0 : x ≠ 0 := fun e => by rw [e, zero_pow hn.ne'] at hx; exact zero_ne_one hx
  exact ⟨⟨⟨x, key x hx⟩, ⟨x⁻¹, key _ (by rw [inv_pow, hx, inv_one])⟩, Subtype.ext (mul_inv_cancel₀ x0),
    Subtype.ext (inv_mul_cancel₀ x0)⟩, rfl⟩
def th {l : ℕ} [Fact l.Prime] {A : Subgroup ℂˣ} (u : A → (Ol l)ˣ) (ψ : Gal L →* A) (g : G) : (Ol l)ˣ :=
  if h : g ∈ Gal L then u (ψ ⟨g, h⟩) else 1
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {A : Subgroup ℂˣ} {u : A → (Ol l)ˣ} {ψ : Gal L →* A}
theorem th_val (hu : ∀ r, ((u r : Ol l) : Ql l) = ι.symm ((r : ℂˣ) : ℂ)) {g : G} (h : g ∈ Gal L) :
    ((th u ψ g : Ol l) : Ql l) = ι.symm ((ψ ⟨g, h⟩ : ℂˣ) : ℂ) := by simp [th, h, hu]
theorem th_rep [Finite A] (hu : ∀ r, ((u r : Ol l) : Ql l) = ι.symm ((r : ℂˣ) : ℂ))
    (ho : IsOpen (ψ.ker : Set (Gal L))) : IsRep (Gal L) (PolarisedDeformation.c1 (th u ψ)) := by
  refine PolarisedDeformation.hf.c1_rep (fun a ha b hb => Units.ext (Subtype.ext ?_)) ?_
  · have e : (⟨a * b, mul_mem ha hb⟩ : Gal L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    simp only [Units.val_mul, MulMemClass.coe_mul, th_val hu ha, th_val hu hb, th_val hu (mul_mem ha hb), e,
      map_mul, Units.val_mul]
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Gal L : Set G).domRestrict (fun g => ((th u ψ g : Ol l) : Ql l)) =
        (fun r : A => ι.symm ((r : ℂˣ) : ℂ)) ∘ ψ := funext fun g => th_val hu g.2
    rw [e]
    exact (continuous_of_discreteTopology (f := fun r : A => ι.symm ((r : ℂˣ) : ℂ))).comp (continuous_of_continuousAt_one ψ (by
      rw [ContinuousAt, map_one, nhds_discrete A, Filter.tendsto_pure]; exact ho.mem_nhds (one_mem _)))
theorem character_eq_of_reciprocity_eq (χ : Hecke L) {ψ : Gal L →* χ.χ.range} (hψ : ∀ (w : TameTaylorWilesSystems.Pl L) P (o : Ov w P) (g : Gal L)
    (hw : (g : G) ∈ (ParahoricReciprocityLemmas.pt o).W), (ψ g : ℂˣ) = χ.χ (WeilDeligneTheory.F.atI w (WeilDeligneTheory.weilReciprocityMap (ParahoricReciprocityLemmas.pt o) ⟨g, hw⟩)))
    {w : TameTaylorWilesSystems.Pl L} {P : Ideal Zb} (o : Ov w P) {g : G} (hg : g ∈ Gal L) {t : (Fv w)ˣ} (e : rc w P g = t) :
    (ψ ⟨g, hg⟩ : ℂˣ) = χ.χ (WeilDeligneTheory.F.atI w t) := by
  have hW := ParahoricReciprocityLemmas.mem_of_ne o (by rw [e]; exact t.ne_zero)
  rw [hψ w P o ⟨g, hg⟩ hW]
  exact congrArg _ (congrArg _ (Units.ext ((ParahoricReciprocityLemmas.rc_mem o hW).symm.trans e)))
theorem unr (χ : Hecke L) (h : IsOfFinOrder χ.χ) : ∀ᶠ v in Filter.cofinite,
    ∀ t : (WeilDeligneTheory.F.FinitePlaceCompletion v)ˣ, Valued.v (t : WeilDeligneTheory.F.FinitePlaceCompletion v) = 1 → χ.χ (WeilDeligneTheory.F.atI v t) = 1 :=
  (ClassFieldsTheory.A.unr_ae ClassFieldsTheory.openSub ⟨ker_open χ h, χ.triv⟩).mono fun v hv t ht => hv t (WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simpa using ht))
theorem anti_frob [IsCMField L] (C : AdConj L) (χ : Hecke L) (ha : Anti C χ) {w : TameTaylorWilesSystems.Pl L} {ϖ : (Fv w)ˣ}
    {ϖ' : (Fv (conjPlace L w))ˣ} (h1 : Valued.v (ϖ : Fv w) = WithZero.exp (-1 : ℤ))
    (h2 : Valued.v (ϖ' : Fv (conjPlace L w)) = WithZero.exp (-1 : ℤ))
    (hu : ∀ t : (WeilDeligneTheory.F.FinitePlaceCompletion (conjPlace L w))ˣ, Valued.v (t : WeilDeligneTheory.F.FinitePlaceCompletion (conjPlace L w)) = 1 → χ.χ (WeilDeligneTheory.F.atI (conjPlace L w) t) = 1) :
    χ.χ (WeilDeligneTheory.F.atI (conjPlace L w) ϖ') * χ.χ (WeilDeligneTheory.F.atI w ϖ) = 1 := by
  have A := WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w ϖ
  set y := (WeilDeligneTheory.F.atI w ϖ).2
  have ea : WeilDeligneTheory.F.atI w ϖ = (1, y) := Prod.ext A.1 rfl
  have hc : ∀ v, v ≠ conjPlace L w → (C.u y).val v = 1 := fun v hv => by
    have := C.val (y.val - 1) (conjPlace L v)
    rw [cPl_cPl, map_sub, map_one] at this
    have h2 : (y.val - 1) (conjPlace L v) = 0 := sub_eq_zero.2 (A.2.2 _ fun e => hv (by rw [← e, cPl_cPl]))
    rw [h2, map_zero, map_eq_zero] at this
    exact sub_eq_zero.1 this
  have hb : Valued.v ((C.u y).val (conjPlace L w)) = WithZero.exp (-1 : ℤ) := by
    rw [← h1, ← A.2.1]; exact C.val _ _
  have b0 : (C.u y).val (conjPlace L w) ≠ 0 := fun e => by rw [e, map_zero] at hb; exact WithZero.exp_ne_zero hb.symm
  have eb : ((1 : _), C.u y) = WeilDeligneTheory.F.atI (conjPlace L w) (Units.mk0 _ b0) :=
    WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique ⟨rfl, rfl, hc⟩ (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele _ _)
  have e3 : Units.mk0 _ b0 = ϖ' * (ϖ'⁻¹ * Units.mk0 _ b0) := by group
  have hv : Valued.v (((ϖ'⁻¹ * Units.mk0 _ b0 : (Fv (conjPlace L w))ˣ)) : Fv (conjPlace L w)) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, h2, Units.val_mk0, hb, inv_mul_cancel₀]
    exact WithZero.exp_ne_zero
  have := ha.2.2 y
  rw [← ea, eb, e3, map_mul, map_mul, hu _ hv, mul_one] at this
  rwa [mul_comm]
end FiniteOrderCharacterChoice
end RankTwoModularityLifting
end
end
section
open scoped NumberField Pointwise Classical
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
open AutomorphicRepresentationsGL (Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace FiniteOrderCharacterChoice
variable {L : Fld} [NumberField L]
theorem conj_mem {F : Fld} (cm : PolarisedDeformation.CM F L) {s : G} (hs : s ∈ Gal F) (hk : s ∉ Gal L) {g : G} (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  by_contra h
  have hF : g ∈ Gal F := Gal_anti cm.le hg
  have e := cm.two _ (mul_mem (mul_mem hs hF) (inv_mem hs)) s hs h hk
  rw [inv_mul_cancel_right] at e
  exact hk (by simpa using mul_mem e (inv_mem hg))
theorem conj_iff {F : Fld} (cm : PolarisedDeformation.CM F L) {s : G} (hs : s ∈ Gal F) (hk : s ∉ Gal L) (g : G) :
    g ∈ Gal L ↔ s * g * s⁻¹ ∈ Gal L :=
  ⟨conj_mem cm hs hk, fun h => by
    simpa [mul_assoc] using conj_mem cm (inv_mem hs) (fun e => hk (by simpa using inv_mem e)) h⟩
theorem avoid [IsCMField L] (hF : PolarisedDeformation.Fd L) (χ : Hecke L) (h : IsOfFinOrder χ.χ) : ∃ B : Finset ℕ,
    ∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → (∀ p ∈ B, p.Prime → (p : Zb) ∉ P) →
      ∀ t : (WeilDeligneTheory.F.FinitePlaceCompletion w)ˣ, Valued.v (t : WeilDeligneTheory.F.FinitePlaceCompletion w) = 1 → χ.χ (WeilDeligneTheory.F.atI w t) = 1 := by
  have hS := Filter.eventually_cofinite.1 (unr χ h)
  refine ⟨hS.toFinset.image fun v => ringChar (𝓞 L ⧸ v.asIdeal), fun w P o hB => ?_⟩
  by_contra hb
  let _ := Ideal.Quotient.field w.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
  refine hB _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hb)) (CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) _) ?_
  refine ((UnitaryDatumConstruction₂.dict L hF).2.2.2.2.2.1 _ w P o).2 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [map_natCast]; exact ringChar.Nat.cast_ringChar
theorem character_conj_mul_self_eq_one [IsCMField L] (C : AdConj L) (χ : Hecke L) (hF : PolarisedDeformation.Fd L) (ha : Anti C χ)
    {ψ : Gal L →* χ.χ.range} (hψ : ∀ (w : TameTaylorWilesSystems.Pl L) P (o : Ov w P) (g : Gal L)
    (hw : (g : G) ∈ (ParahoricReciprocityLemmas.pt o).W), (ψ g : ℂˣ) = χ.χ (WeilDeligneTheory.F.atI w (WeilDeligneTheory.weilReciprocityMap (ParahoricReciprocityLemmas.pt o) ⟨g, hw⟩)))
    (ho : IsOpen (ψ.ker : Set (Gal L))) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp L)) (hk : s ∉ Gal L) {g : G}
    (hg : g ∈ Gal L) : (ψ ⟨s * g * s⁻¹, conj_mem hF.1 hs hk hg⟩ : ℂˣ) * ψ ⟨g, hg⟩ = 1 := by
  have := fin_range χ ha.1
  have cm := hF.1
  let c : Gal L →* Gal L := { toFun := fun g => ⟨s * g * s⁻¹, conj_mem cm hs hk g.2⟩,
                              map_one' := Subtype.ext (by simp),
                              map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  have hc : Continuous c := Continuous.subtype_mk (by fun_prop) _
  have h0 : Continuous ψ := continuous_of_continuousAt_one ψ (by
    rw [ContinuousAt, map_one, nhds_discrete χ.χ.range, Filter.tendsto_pure]; exact ho.mem_nhds (one_mem _))
  let ψ' : Gal L →* χ.χ.range := ψ.comp c * ψ
  have h1 : Continuous ψ' := (h0.comp hc).mul h0
  have h2 : IsOpen (ψ'.ker : Set (Gal L)) := (isOpen_discrete {1}).preimage h1
  have h3 : IsClosed (ψ'.ker : Set (Gal L)) := Subgroup.isClosed_of_isOpen _ h2
  have hZ : IsClosed (Subtype.val '' (ψ'.ker : Set (Gal L))) :=
    (Subgroup.isClosed_of_isOpen _ (isOpen_Gal L)).isClosedMap_subtype_val _ h3
  obtain ⟨B, hB⟩ := avoid hF χ ha.1
  have fd : FiniteDimensional ℚ L := cm.fd
  obtain ⟨_, hg', e⟩ := TaylorWilesLevels.splitDense (PolarisedDeformation.kp L) L ∅ B _ cm hZ (fun w P φ _ o hP hφ => by
    have o' : Ov (conjPlace L w) (s • P) := UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w ▸ UnitaryDatumConstruction₂.liesOver_conjPlace_smul o hs hk
    have f' := AutomorphicRepresentationsGL.frob_conj AutomorphicRepresentationsGL.GaloisRepresentationBasics.satRes' fd (conj_iff cm hs hk) o.1 hφ
    have v1 := (T.rc L w P o).2.2.2 φ hφ
    have v2 := (T.rc L _ _ o').2.2.2 _ f'
    have n1 : rc w P φ⁻¹ ≠ 0 := fun e => by rw [e, map_zero] at v1; exact WithZero.exp_ne_zero v1.symm
    have n2 : rc (conjPlace L w) (s • P) (s * φ * s⁻¹)⁻¹ ≠ 0 := fun e => by
      rw [e, map_zero] at v2; exact WithZero.exp_ne_zero v2.symm
    have e1 := character_eq_of_reciprocity_eq χ hψ o (inv_mem hφ.1) (t := Units.mk0 _ n1) rfl
    have e2 := character_eq_of_reciprocity_eq χ hψ o' (inv_mem f'.1) (t := Units.mk0 _ n2) rfl
    have e3 := anti_frob C χ ha (ϖ := Units.mk0 _ n1) (ϖ' := Units.mk0 _ n2) v1 v2
      (hB _ _ o' fun p hp pp hm => hP p hp pp (by
        have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hm
        rwa [show s⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) p] at this))
    refine ⟨⟨φ⁻¹, inv_mem hφ.1⟩, Subtype.ext ?_, rfl⟩
    rw [← e1, ← e2] at e3
    have e4 : c ⟨φ⁻¹, inv_mem hφ.1⟩ = ⟨(s * φ * s⁻¹)⁻¹, inv_mem f'.1⟩ := Subtype.ext (by
      change s * φ⁻¹ * s⁻¹ = _; group)
    change ((ψ (c _) * ψ _ : χ.χ.range) : ℂˣ) = 1
    rw [e4]; exact e3) hg
  obtain rfl := e
  exact congrArg Subtype.val hg'
end FiniteOrderCharacterChoice
open FiniteOrderCharacterChoice in
theorem ch : T.Ch := by
  intro l _ ι L _ _ C χ hF ha
  obtain ⟨ψ, ho, hψ⟩ := gal χ ha.1
  have := fin_range χ ha.1
  choose u hu using unit l ι (A := χ.χ.range)
  refine ⟨th u ψ, th_rep hu ho, fun w P o g hg t e => ?_, fun s hs hk g hg => ?_⟩
  · rw [th_val hu hg.2, RingEquiv.apply_symm_apply, character_eq_of_reciprocity_eq χ hψ o hg.2 e, AutomorphicRepresentationsGL.Hecke.loc_apply,
      WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w t) (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion w t)]
  · have hc := conj_mem hF.1 hs hk hg
    refine Units.ext (Subtype.ext ?_)
    have e := character_conj_mul_self_eq_one C χ hF ha hψ ho hs hk hg
    rw [Units.val_mul, MulMemClass.coe_mul, th_val hu hc, th_val hu hg, ← map_mul, ← Units.val_mul, e]
    exact map_one ι.symm
end RankTwoModularityLifting
end
end
