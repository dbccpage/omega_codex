import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.DoubleCosets
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.SupercuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.ConjugateSelfTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ArchimedeanParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.Congruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem cuspidal_localComponentClass_conjugatePlace (I : AutomorphicTensorProduct.In) {π : Cusp k (Fin N)} (h : π.cj (IsCMField.complexConj k).toRingEquiv = π.dual)
    (hN : 0 < N) {w : AutomorphicTensorProduct.Pl k} (hc : Cu (AutomorphicTensorProduct.localComponentClass π w)) : Cu (AutomorphicTensorProduct.localComponentClass π (AutomorphicTensorProduct.cv w)) := by
  obtain ⟨⟨f, hf⟩, hcj⟩ := (I.glob k N π w hN).2.2.2.2.2.2.2.2.1 (IsCMField.complexConj k).toRingEquiv
  have e1 : AutomorphicTensorProduct.localComponentClass (π.cj (IsCMField.complexConj k).toRingEquiv) (AutomorphicTensorProduct.cv w) = BaseChangeAndInduction.pull f.toRingHom (AutomorphicTensorProduct.localComponentClass π w) :=
    hcj _ f hf
  rw [h, BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual] at e1
  have c := BaseChangeAndInduction.cuspidal_pull_class (AutomorphicTensorProduct.isometry_completion_of_automorphism _ (AutomorphicTensorProduct.qv_conjPlace_eq w).symm hf) hc
  have c' : Cu (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (AutomorphicTensorProduct.localComponentClass π (AutomorphicTensorProduct.cv w))) := by rw [e1]; exact c
  have := c'.dualClass_supercuspidal
  rwa [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass] at this

theorem supercuspidal_conjugatePlace (I : AutomorphicTensorProduct.In) {π : Cusp k (Fin N)} (h : π.cj (IsCMField.complexConj k).toRingEquiv = π.dual)
    (hN : 0 < N) {w : AutomorphicTensorProduct.Pl k} (hc : AutomorphicRepresentationsGL.SC (π.loc w)) : AutomorphicRepresentationsGL.SC (π.loc (AutomorphicTensorProduct.cv w)) :=
  SupercuspidalBaseChange.supercuspidal_of_cuspidal_class I.glob hN (cuspidal_localComponentClass_conjugatePlace I h hN (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal hc))

theorem natCast_mem_conjugatePlace_iff (p : ℕ) (w : AutomorphicTensorProduct.Pl k) : (p : 𝓞 k) ∈ (AutomorphicTensorProduct.cv w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap, Ideal.mem_comap, map_natCast]

theorem cPl_eq (w : AutomorphicTensorProduct.Pl k) : conjPlace k w = AutomorphicTensorProduct.cv w := (UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply w).symm

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphyLiftingStatement
section gen
variable {Γ : Type} [Group Γ] {κ : Type} [Fintype κ] [DecidableEq κ] [Unique κ]

def Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] (Γ → Fin 1 → ℂ) where
  toFun f g _ := f g default
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f g _ := f g 0
  left_inv f := by funext g c; rw [Unique.eq_default c]
  right_inv f := by funext g c; rw [Subsingleton.elim c 0]

theorem unitary_act_one_apply (g : Γ) (f : Γ → κ → ℂ) (x : Γ) :
    DefiniteUnitaryGroup.act (1 : Γ →* Matrix κ κ ℂ) g f x = f (x * g) := by
  change (1 : Γ →* Matrix κ κ ℂ) g *ᵥ f (x * g) = _
  simp

theorem Tm_act_one (g : Γ) (f : Γ → κ → ℂ) :
    Tm (DefiniteUnitaryGroup.act (1 : Γ →* Matrix κ κ ℂ) g f) = DefiniteUnitaryGroup.act (tr1 Γ) g (Tm f) := by
  funext x c
  rw [unitary_act_one_apply (κ := Fin 1)]
  simp only [Tm, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, unitary_act_one_apply]

theorem irr_T {π : Submodule ℂ (Γ → κ → ℂ)} (h : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act (1 : Γ →* Matrix κ κ ℂ)) π) :
    DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act (tr1 Γ)) (π.map (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap) := by
  refine ⟨fun e => h.1 ?_, ?_, fun p hp hi => ?_⟩
  · exact (Submodule.eq_bot_iff _).2 fun x hx => Tm.injective
      (((Submodule.eq_bot_iff _).1 e _ ⟨x, hx, rfl⟩).trans (map_zero Tm).symm)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨_, h.2.1 g f hf, Tm_act_one g f⟩
  · have key : ∀ z, (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).symm z ∈ p.map (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).symm.toLinearMap ↔ z ∈ p :=
      fun z => ⟨fun ⟨y, hy, e⟩ => (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).symm.injective e ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
    have h0 := h.2.2 (p.map (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).symm.toLinearMap) (fun y ⟨z, hz, e⟩ => by
      obtain ⟨x, hx, rfl⟩ := hp hz
      rw [← e]; simpa using hx) (fun g y ⟨z, hz, e⟩ => by
        have e2 : DefiniteUnitaryGroup.act (1 : Γ →* Matrix κ κ ℂ) g y = (Tm : (Γ → κ → ℂ) ≃ₗ[ℂ] _).symm (DefiniteUnitaryGroup.act (tr1 Γ) g z) :=
          Tm.injective (by rw [Tm_act_one, ← e]; simp)
        rw [e2]
        exact (key _).2 (hi g z hz))
    rcases h0 with e | e
    · exact .inl ((Submodule.eq_bot_iff _).2 fun z hz => by
        have := (Submodule.eq_bot_iff _).1 e _ ((key z).2 hz)
        simpa using this)
    · refine .inr (le_antisymm hp fun z ⟨x, hx, ex⟩ => ?_)
      rw [SetLike.mem_coe, ← e] at hx
      obtain ⟨z', hz', e'⟩ := hx
      have : z = z' := by rw [← ex, ← e']; simp
      rw [this]; exact hz'

end gen
end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphyLiftingStatement UnitaryBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S} {A : UnitaryTraceComparison.Arch N (E := E) B}
  {κ : Type} [Fintype κ] [DecidableEq κ] [Unique κ]

theorem comp_T {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {w : Pl E} {ψ : DefiniteUnitaryGroup.Spl B N w} {σ}
    (h : DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ σ) :
    DefiniteUnitaryGroup.Comp (tr1 (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) (π.map (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap) ψ σ := by
  obtain ⟨g, φ, φ0, h1, h2⟩ := h
  refine ⟨g, (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ φ, fun e => φ0 ?_, fun y => ⟨_, h1 y, rfl⟩,
    fun a ha y => ?_⟩
  · ext y : 1
    exact Tm.injective ((LinearMap.congr_fun e y).trans (map_zero Tm).symm)
  · simp only [LinearMap.comp_apply, h2 a ha]
    exact Tm_act_one a _

theorem fixed_map_linearEquiv {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {H : Set (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)}
    (h : DefiniteUnitaryGroup.HasNonzeroFixedVector (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π H) :
    DefiniteUnitaryGroup.HasNonzeroFixedVector (tr1 (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C)) (π.map (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap) H := by
  obtain ⟨f, hf, f0, h⟩ := h
  exact ⟨Tm f, ⟨f, hf, rfl⟩, fun e => f0 (Tm.injective (e.trans (map_zero Tm).symm)),
    fun u hu => by rw [← Tm_act_one, h u hu]⟩

theorem localJacquetLanglandsComponent_map_Tm {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {w : Pl E} {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)}
    (h : LocalJacquetLanglandsComponent π w σ) : LocalJacquetLanglandsComponent (π.map (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap) w σ := by
  obtain ⟨s, d, r, i, jl, j, j0, h1, h2⟩ := h
  refine ⟨s, d, r, i, jl, (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ j, fun e => j0 ?_,
    fun y => ⟨_, h1 y, rfl⟩, fun g hg y => ?_⟩
  · exact LinearMap.ext fun y => Tm.injective ((LinearMap.congr_fun e y).trans (map_zero Tm).symm)
  · simp only [LinearMap.comp_apply, h2 g hg]
    exact Tm_act_one g _

theorem isHighestWeight_zero (n : ℕ) : DefiniteUnitaryGroup.IsHighestWeightRep (0 : Fin n → ℤ) (1 : GL (Fin n) ℂ →* WeilDeligneTheory.Mat 1 ℂ) := by
  have hs : IsSimpleOrder (Submodule ℂ (Fin 1 → ℂ)) :=
    is_simple_module_of_finrank_eq_one (Module.finrank_fin_fun ℂ)
  refine ⟨⟨0, fun _ _ => 1, fun g i j => ?_⟩, ⟨one_pos, fun V _ => eq_bot_or_eq_top V⟩, fun _ => 1,
    fun e => one_ne_zero (congrFun e 0), fun b _ => ?_⟩
  · simp [Subsingleton.elim i j]
  · simp

def weightZero₃ (A : UnitaryTraceComparison.Arch N (E := E) B) : HighestWeightDatum A where
  a := 0
  anti := fun _ => antitone_const
  cj := fun _ _ => by simp
  d := fun _ => 1
  ξ := fun _ => 1
  hw := fun _ => isHighestWeight_zero N

instance : Unique (weightZero₃ A).κ := inferInstanceAs (Unique (∀ _ : A.I, Fin 1))

theorem weightZero_rho_mulVec (b : unitary B) (v : (weightZero₃ A).κ → ℂ) : (weightZero₃ A).ρ b *ᵥ v = v := by
  have m : (weightZero₃ A).ρ b = 1 := by
    ext x c
    rw [Subsingleton.elim c x, one_apply_eq]
    simp only [HighestWeightDatum.ρ, DefiniteUnitaryGroup.piHom, weightZero₃]
    change ∏ j : A.I, _ = (1 : ℂ)
    refine Finset.prod_eq_one fun j _ => ?_
    exact Matrix.one_apply_eq (n := Fin 1) (α := ℂ) (x j)
  rw [m, one_mulVec]

theorem const_T (H : DefiniteUnitaryGroup.FrameFacts F) {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → (weightZero₃ A).κ → ℂ)}
    (hA : ConstA (C := C) (weightZero₃ A) π) : DefiniteUnitaryGroup.Const (DefiniteUnitaryGroup.RationalPoints B C) (tr1 (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C))
      (π.map (Tm : (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → (weightZero₃ A).κ → ℂ) ≃ₗ[ℂ] _).toLinearMap) := by
  have hi := irr_T (κ := (weightZero₃ A).κ) (Γ := DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C) (π := π) hA.2
  refine ⟨?_, hi.1, hi.2.1, hi.2.2⟩
  refine Submodule.map_le_iff_le_comap.2 (hA.1.trans (Submodule.span_le.2 ?_))
  rintro f ⟨h1, U, hUo, hU⟩
  have := H.top
  refine Submodule.subset_span ⟨fun γ hγ x => ?_, U ⊓ F.K, hUo.inter H.K_open,
    H.K_cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hUo.inter H.K_open)) Set.inter_subset_right,
    fun u hu => ?_⟩
  · rw [← DefiniteUnitaryGroup.range_jG_eq_rationalPoints] at hγ
    obtain ⟨b, rfl⟩ := hγ
    funext c
    change f (DefiniteUnitaryGroup.jG B C b * x) default = f x default
    rw [h1, weightZero_rho_mulVec]
  · exact (Tm_act_one u f).symm.trans (congrArg Tm (hU u hu.1))

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Matrix Finset Polynomial
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphyLiftingStatement UnitaryBaseChange AutomorphicRepresentationsGL
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B] {N : ℕ}
  {C : AdConj E} {S : Finset (Pl E)} {F : DefiniteUnitaryGroup.Frame N B C S} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem not_spl (hN : 1 < N) (hD : DefiniteUnitaryGroup.Datum B N C S) {w : Pl E} (hw : w ∈ S) (ψ : DefiniteUnitaryGroup.Spl B N w) : False := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, hN⟩
  have hij : j ≠ i := fun e => by simpa [i, j] using congrArg Fin.val e
  let y : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w) := Matrix.single i j 1
  have y0 : y ≠ 0 := fun e => (one_ne_zero : (1 : DefiniteUnitaryGroup.Ew E w) ≠ 0) (by simpa [y] using congrFun (congrFun e i) j)
  have yy : y * y = 0 := Matrix.single_mul_single_of_ne (1 : DefiniteUnitaryGroup.Ew E w) i j i hij 1
  have x0 : ψ.symm y ≠ 0 := fun e => y0 (by simpa using congrArg ψ e)
  obtain ⟨u, hu⟩ := hD.div w hw _ x0
  have xx : ψ.symm y * ψ.symm y = 0 := by rw [← map_mul, yy, map_zero]
  rw [← hu] at xx x0
  exact x0 (u.mul_left_eq_zero.1 xx)

theorem hecke_iso {w : Pl E} {σ σ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)} {α : Fin N → ℂ} (e : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ')
    (h : HeckeM σ α) : HeckeM σ' α := by
  obtain ⟨e, he⟩ := e
  obtain ⟨⟨y, y0, hy⟩, z, ⟨A, hA, inv, T, hT, hT'⟩, hα⟩ := h
  refine ⟨⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩, z, ⟨A, hA, inv,
    e.toLinearMap ∘ₗ T, by rw [Submodule.map_comp, hT, Submodule.map_top, LinearEquiv.range], fun g f hf => ?_⟩, hα⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hT' g f hf, he]

theorem loc_iso {Pi : Cusp E (Fin N)} {w : Pl E} {σ} (h : Pi.IsLoc w σ) : AutomorphicRepresentationsGL.IsIsomorphicRep σ (Pi.loc w) :=
  (LocalCoefficients.locF_holds E N Pi w).2.2.1 σ h

theorem sph_of_fix (H : DefiniteUnitaryGroup.FrameFacts F) {π : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)}
    (hπ : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ)) π)
    {w : Pl E} (hw : conjPlace E w ≠ w) (ψ : DefiniteUnitaryGroup.Spl B N w) {σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)}
    (hσ : DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π ψ σ) {f} (hf : f ∈ π) (f0 : f ≠ 0)
    (hK : ∀ u ∈ Kw C ψ, DefiniteUnitaryGroup.act (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) u f = f) : σ.Sph := by
  have := H.top
  obtain ⟨g, φ, φ0, hφπ, hφ⟩ := hσ
  have hsp := DefiniteUnitaryGroup.transfer hπ (DefiniteUnitaryGroup.LocalUnitarySubgroup₂ B C w) (DefiniteUnitaryGroup.TrivialComponentsSubgroup B C {w, conjPlace E w}) (H.exists_trivialComponents_mul_localUnitary w) (H.cm w) σ g.1 (DefiniteUnitaryGroup.splitPlaceProjection C ψ)
    (H.continuous_splitMatrixComponent ψ) φ φ0 hφπ hφ (KwS C ψ) inf_le_left (isCompact_localIntegralSubgroup H hw ψ) 1 (by simp) hf
    (fun k => by simp [hK k.1 ((mem_localIntegralSubgroup_iff ψ _).1 k.2)])
  obtain ⟨_, ⟨a, -, y, hy, rfl⟩, u0⟩ := DefiniteUnitaryGroup.ex_ne f0 hsp
  refine ⟨y, fun e => u0 (by simp [e]), fun k hk => ?_⟩
  obtain ⟨x, hx, rfl⟩ := DefiniteUnitaryGroup.exists_mem_Gv_iw_eq H hw ψ k
  simpa using hy ⟨x, hx, hk⟩

theorem coeff_mem (M : Subfield ℂ) (q m : ℕ) (α : Fin N → ℂ) (h : ∀ j, (ms α).esymm j ∈ M) (k : ℕ) :
    (univ.val.map fun i => X - Polynomial.C ((q : ℂ) ^ m * α i)).prod.coeff k ∈ M := by
  have hκ : (q : ℂ) ^ m ∈ M := pow_mem (natCast_mem M q) m
  rw [show (univ.val.map fun i => X - Polynomial.C ((q : ℂ) ^ m * α i)) =
      (univ.val.map fun i => (q : ℂ) ^ m * α i).map fun r => X - Polynomial.C r by
    rw [Multiset.map_map]; rfl, Multiset.prod_X_sub_X_eq_sum_esymm, finsetSum_coeff]
  refine sum_mem fun j _ => ?_
  rw [esymm_smul, ← Finset.esymm_map_val, show ((-1 : ℂ[X]) ^ j) = Polynomial.C ((-1 : ℂ) ^ j) by simp,
    ← mul_assoc, ← Polynomial.C_mul, coeff_C_mul_X_pow]
  split_ifs
  · exact mul_mem (pow_mem (neg_mem (one_mem M)) j) (mul_mem (pow_mem hκ j) (h j))
  · exact zero_mem M

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Finset Polynomial
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura.HeckePolynomialTransfer
open AutomorphyLiftingStatement UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem exS (I : AutomorphicTensorProduct.In) {E₀ : Fld} {π : Cusp k (Fin N)} {l : ℕ} (h : Adm k E₀ π l) :
    ∃ S : Finset (Pl k), S.Nonempty ∧ (∀ s, ScAt π l s → s ∈ S) ∧
      ∀ w ∈ S, AutomorphicRepresentationsGL.SC (π.loc w) ∧ (l : 𝓞 k) ∉ w.asIdeal ∧ conjPlace k w ≠ w ∧ conjPlace k w ∈ S := by
  have hN : 0 < N := by have := h.one; omega
  obtain ⟨s0, hs0⟩ := h.sc
  have fin : {s | ScAt π l s}.Finite := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ev⟩ := I.glob k N π s0 hN
    exact (Filter.eventually_cofinite.1 ev).subset fun s hs => SupercuspidalBaseChange.not_sph I.glob h.one (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal hs.2.1)
  have cc : ∀ w : Pl k, conjPlace k (conjPlace k w) = w := fun w => by rw [cPl_eq, cPl_eq]; exact AutomorphicTensorProduct.conjPlace_conjPlace₂ w
  refine ⟨fin.toFinset ∪ fin.toFinset.image (conjPlace k), ⟨s0, Finset.mem_union_left _ (fin.mem_toFinset.2 hs0)⟩,
    fun s hs => Finset.mem_union_left _ (fin.mem_toFinset.2 hs), fun w hw => ?_⟩
  rcases Finset.mem_union.1 hw with hw | hw
  · have hw := fin.mem_toFinset.1 hw
    exact ⟨hw.2.1, hw.2.2, by rw [cPl_eq]; exact hw.1, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 hw))⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have hs := fin.mem_toFinset.1 hs
    refine ⟨by rw [cPl_eq]; exact supercuspidal_conjugatePlace I h.ra.2 hN hs.2.1, by rw [cPl_eq, natCast_mem_conjugatePlace_iff]; exact hs.2.2, ?_,
      by rw [cc]; exact Finset.mem_union_left _ (fin.mem_toFinset.2 hs)⟩
    rw [cc, cPl_eq]
    exact hs.1.symm

theorem far_of {π : Cusp k (Fin N)} {l : ℕ} {S : Finset (Pl k)} (hS : ∀ s, ScAt π l s → s ∈ S) {P : Ideal Zb}
    (hP : P.IsMaximal) (h : ExistsPlaceOverOtherPrime π l P) : Far S (ptP k inferInstance P hP).v := by
  obtain ⟨s, hs, hp⟩ := h
  refine ⟨s, hS s hs, fun p pp hw => hp p pp ?_⟩
  have : algebraMap (𝓞 k) Zb (p : 𝓞 k) ∈ P := hw
  rwa [map_natCast] at this

theorem split_of {E₀ : Fld} {w : Pl k} (h : SplitE E₀ w) : conjPlace k w ≠ w := fun e => by
  obtain ⟨x, h1, -, h2⟩ := h
  rw [e] at h2
  exact h2 h1

variable {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
  {C : AdConj k} {S : Finset (Pl k)} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem point (I : AutomorphicTensorProduct.In) (hN : Odd N) (hN1 : 1 < N) {Pi : Cusp k (Fin N)}
    {π' : Submodule ℂ (DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C → κ → ℂ)} {a} (hBC : IsUnitaryBaseChangeOf S a π' Pi) (hD : DefiniteUnitaryGroup.Datum B N C S) {w : Pl k}
    (hS : w ∉ S) (hw : conjPlace k w ≠ w) (hs : (Pi.loc w).Sph) :
    ∃ (ψ : DefiniteUnitaryGroup.Spl B N w) (σ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) w)) (α : Fin N → ℂ),
      DefiniteUnitaryGroup.Comp (1 : DefiniteUnitaryGroup.FiniteAdelicUnitaryGroup₄ B C →* Matrix κ κ ℂ) π' ψ σ ∧ HeckeM σ α ∧
      ((AutomorphicTensorProduct.sat (Pi.loc w)).map fun a => X - Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ ((N - 1) / 2) * a)).prod =
        hpoly N (qw w) (cT w N α) := by
  obtain ⟨ψ⟩ := hD.split w hS
  obtain ⟨σ, c, il⟩ := hBC.split w hS hw ψ
  obtain ⟨⟨α, hα, es⟩, -⟩ := (I.glob k N Pi w (by omega)).2.2.2.2.2.2.2.2.2.1 hs
  refine ⟨ψ, σ, α, c, hecke_iso (DefiniteUnitaryGroup.repIso_symm₇ (loc_iso il)) hα, ?_⟩
  rw [hpoly_cT_eq_prod w hN, es, ms, Multiset.map_map, residueCard_cast_eq₂]
  rfl

end UnitarySimilitudeShimura.HeckePolynomialTransfer
end
end
section
open NumberField IsDedekindDomain Finset Polynomial
set_option linter.unusedSectionVars false
open scoped Classical DefiniteUnitaryGroup
noncomputable section
namespace UnitarySimilitudeShimura
open AutomorphyLiftingStatement UnitaryBaseChange AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions HeckePolynomialTransfer

theorem stG0 (ga : GaloisRepWeightZeroUnitary) (cg : StCong) (U : UnitaryBaseChangeInputs) (I : AutomorphicTensorProduct.In)
    (hu : ∀ (k : Fld) [NumberField k] [IsCMField k], AutomorphicTensorProduct.IsUnramifiedCMField k → UnitarySimilitudeShimura.Unr k) : GaloisRepAtSplitPlaces₂ := by
  intro k E₀ _ _ N π l _ ι h
  have un : π.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC h.ra
  have hU : UnitarySimilitudeShimura.Unr k := hu k h.unr
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists k
  obtain ⟨S, hne, hmem, hS⟩ := exS I h
  obtain ⟨B, _, _, _, _, _, hD, ⟨A⟩⟩ := U.exB k N C S hU h.odd h.one hne fun w hw => (hS w hw).2.2
  have soft := U.soft k B N C S A hU h.odd h.one hD
  obtain ⟨F, hF⟩ := soft.2.1
  have H : DefiniteUnitaryGroup.FrameFacts F := F.facts
  have inert : ∀ w, conjPlace k w = w → (π.loc w).Sph := fun w hw => (h.sph w).resolve_left fun e => e (by
    rw [← cPl_eq]; exact hw)
  have scS : ∀ w ∈ S, AutomorphicRepresentationsGL.SC (π.loc w) := fun w hw => (hS w hw).1
  have nS : ∀ w, (π.loc w).Sph → w ∉ S := fun w hs hw =>
    SupercuspidalBaseChange.not_sph I.glob h.one (SupercuspidalBaseChange.cuspidal_class_of_supercuspidal (scS w hw)) hs
  by_cases h0 : π.Wt 0
  · obtain ⟨π', c1, c2, c3, c4⟩ := U.down k B N C S A hU h.odd h.one hD (weightZero₃ A) π un h.ra.2 h0 scS inert
    have const := const_T H c1
    have mo := U.mult k B N C S A hU h.odd h.one hD _ const (fun w hw => ⟨_, localJacquetLanglandsComponent_map_Tm (c3 w hw)⟩)
      (fun w hw => ⟨_, hF w hw, fixed_map_linearEquiv (c4 w hw _ (hF w hw))⟩)
    obtain ⟨r, r1, r2, r3, r4⟩ := ga k E₀ B N C S _ l ι h.base hU h.odd h.one hD const mo.1 mo.2
    refine ⟨r, r1, r2, r3, fun P hP ho hsp hs => ?_⟩
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I h.odd h.one c2 hD (nS _ hs) (split_of hsp) hs
    have := r4 _ ⟨P, hP, rfl⟩ ψ _ hsp (far_of hmem hP ho) (hpoly_of_comp H (split_of hsp) ψ (comp_T c) hα)
    exact ⟨fun hl => e ▸ this.1 hl, fun hl _ => this.2 hl⟩
  · obtain ⟨a, ha⟩ := h.ra.1
    obtain ⟨wt, rfl⟩ := soft.1 a (fun τ => (ha τ).1) (fun τ i => weight_conjugate_eq_neg_rev h.ra.2 ha τ i)
    obtain ⟨π', c1, c2, c3, c4⟩ := U.down k B N C S A hU h.odd h.one hD wt π un h.ra.2 ha scS inert
    obtain ⟨s0, hs0⟩ := h.sc
    obtain ⟨M, hMf, hM⟩ := (U.clozel k N π wt.a hU h.odd h.one un h.ra.2 ha
      ⟨s0, by rw [cPl_eq]; exact hs0.1, hs0.2.1⟩ inert).2
    have hl : ∀ w : Pl k, (l : 𝓞 k) ∈ w.asIdeal → conjPlace k w ≠ w ∧ w ∉ S := fun w hw =>
      ⟨by rw [cPl_eq]; exact h.wt.resolve_left h0 w hw, fun e => (hS w e).2.1 hw⟩
    obtain ⟨r, r1, r2, r3, r4⟩ := cg k E₀ B N C S A wt π' l ι M h.base hU h.odd h.one hD c1
      (fun w hw => ⟨_, c3 w hw⟩) c4 hl hMf fun w ψ P hw hP j => by
        have hSw : w ∉ S := fun e => not_spl h.one hD e ψ
        obtain ⟨σ, c, il⟩ := c2.split w hSw hw ψ
        obtain ⟨f, hf, f0, hK, -⟩ := id hP
        obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex c.1 (sph_of_fix H c1.2 hw ψ c hf f0 hK)
        rw [hpoly_uniq H c1.2 hw ψ c hα hP, hpoly_cT_eq_prod w h.odd]
        exact coeff_mem M _ _ α (hM w α (hecke_iso (loc_iso il) hα)) j
    refine ⟨r, r1, r2, r3, fun P hP ho hsp hs => ⟨fun hl' => ?_, fun _ hw => absurd hw h0⟩⟩
    obtain ⟨ψ, σ, α, c, hα, e⟩ := point I h.odd h.one c2 hD (nS _ hs) (split_of hsp) hs
    exact e ▸ r4 _ ⟨P, hP, rfl⟩ ψ _ hsp (far_of hmem hP ho) (hpoly_of_comp H (split_of hsp) ψ c hα) hl'

end UnitarySimilitudeShimura
end
end
