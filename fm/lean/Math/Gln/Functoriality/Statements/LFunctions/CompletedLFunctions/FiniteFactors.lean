import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.ParameterComparison
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.StandardParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace FiniteLocalFactors
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi locR epsPsi)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsSymmetricPowerFamily IsRepresentationOfModelCuspForm ExtendsToCompletion)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels FinPar ptOf)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem core (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (hE : ∀ (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x), LocalCorrespondence.AgE ε M)
    (V : LocalCorrespondence.WD (lf v) n) (φ : WeilDeligneTheory.Par (ptOf σ v)) (F : FinPar σ v V φ) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (D : LocalCorrespondence.Ms (lf v)) (ψ₀ : AddChar (ptOf σ v).K Circle)
    (hψ : ∀ c, ExtendsToCompletion σ v c → ∀ y, D.ψ (c y) = ψ₀ y) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = ParameterLFactorInv φ s ∧ V.eps ε Φ D.ψ s = epsPsi (ptOf σ v) ψ₀ φ s := by
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
  have e := F M h E
  have L := LocalCorrespondence.dic.le (lf v) M n V Φ s hΦ
  have P := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).eps (lf v) M ε D n V Φ s (hE _ M) hΦ
  obtain ⟨pt, c, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  subst e
  refine ⟨L, P.trans ?_⟩
  have : AutomorphicRepresentationsGL.Ld.pψ c D.ψ = ψ₀ := DFunLike.ext _ _ fun y => hψ c ⟨tp, E⟩ y
  rw [this]
  rfl
theorem psi_ne (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : scaledAddChar c v ≠ 1 := by
  intro h
  have a0 : AdelicSymplecticBasics.toV v c.val ≠ 0 := map_ne_zero_iff _ (RingHom.injective _) |>.2 c.ne_zero
  refine (LocalCoefficients.wlf.psi.std (ptV k v)).2.2 (AddChar.ext _ _ fun z => ?_)
  have e : (AdelicSymplecticBasics.toV v c.val) * ((AdelicSymplecticBasics.toV v c.val)⁻¹ * (show AdelicSymplecticBasics.Fv k v from z)) = z := mul_inv_cancel_left₀ a0 _
  have := DFunLike.congr_fun h ((AdelicSymplecticBasics.toV v c.val)⁻¹ * (show AdelicSymplecticBasics.Fv k v from z))
  change psi (ptV k v) ((AdelicSymplecticBasics.toV v c.val) * ((AdelicSymplecticBasics.toV v c.val)⁻¹ * (show AdelicSymplecticBasics.Fv k v from z))) = 1 at this
  rw [e] at this
  exact this
end FiniteLocalFactors
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace FiniteLocalFactors
open AutomorphicRepresentationsGL (restrictRealParameterToComplex RP CP)
open CharactersWithLocalConditions (Fld)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls Diag trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open SymmetricPowerDeduction.Loc (tenP dualP)
open WeilDeligneTheory (locR)
theorem complexCharacter_inv (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) : complexQuasiCharacter l u z⁻¹ = complexQuasiCharacter (-l) (-u) z := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h1 : z⁻¹ / (‖z⁻¹‖ : ℂ) = (z / ‖z‖)⁻¹ := by
    rw [norm_inv, ofReal_inv]; field_simp
  unfold complexQuasiCharacter
  rw [h1, inv_zpow, zpow_neg, norm_inv, ofReal_inv, mul_neg, cpow_neg, inv_cpow]
  rw [arg_ofReal_of_nonneg (norm_nonneg _)]
  exact Real.pi_pos.ne
theorem inv_val {x : ℍˣ} {z : ℂ} (h : x.val = z) : (x⁻¹).val = ((z⁻¹ : ℂ) : ℍ) := by
  have z0 : z ≠ 0 := fun e => x.ne_zero (by rw [h, e]; simp)
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [h, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ z0]
  simp
theorem val_ne {x : ℍˣ} {z : ℂ} (h : x.val = z) : z ≠ 0 := fun e => x.ne_zero (by rw [h, e]; simp)
theorem cls_dual {Γ : Subgroup ℍˣ} {n : ℕ} (ρ : Representation ℂ Γ (Fin n → ℂ)) (c : ℍˣ → ℂ) (h : Cls ρ c) :
    Cls ρ.dual fun x => c x⁻¹ := by
  obtain ⟨⟨ι, f, b, l, u, hb⟩, ht⟩ := h
  refine ⟨⟨ι, f, b.dualBasis, fun a => -l a, fun a => -u a, fun x z a e => ?_⟩, fun x => ?_⟩
  · have z0 : z ≠ 0 := val_ne e
    refine b.ext fun i => ?_
    have e' : (x⁻¹ : Γ).1.val = ((z⁻¹ : ℂ) : ℍ) := inv_val e
    have s : (ρ.dual x (b.dualBasis a)) (b i) = (b.dualBasis a) (ρ x⁻¹ (b i)) := rfl
    rw [s, hb x⁻¹ z⁻¹ i e', map_smul, LinearMap.smul_apply, complexCharacter_inv _ _ z0]
    by_cases q : i = a
    · subst q; rfl
    · simp [q]
  · have : ρ.dual x = Module.Dual.transpose (R := ℂ) (ρ x⁻¹) := rfl
    rw [this, LinearMap.trace_transpose']
    exact ht x⁻¹
theorem inv_mem_complexPart {x : ℍˣ} (h : InC x) : InC x⁻¹ := by
  obtain ⟨z, e⟩ := (inC_iff_exists_eq_coe x).1 h
  exact (inC_iff_exists_eq_coe _).2 ⟨z⁻¹, inv_val e⟩
theorem complexTrace_map_neg (φ : ComplexParameter₄) {x : ℍˣ} (h : InC x) : trC (φ.map fun a => (-a.1, -a.2)) x = trC φ x⁻¹ := by
  obtain ⟨z, e⟩ := (inC_iff_exists_eq_coe x).1 h
  have z0 := val_ne e
  have e1 : (⟨x.val.re, x.val.imI⟩ : ℂ) = z := by rw [e]; apply Complex.ext <;> simp
  have e2 : (⟨(x⁻¹).val.re, (x⁻¹).val.imI⟩ : ℂ) = z⁻¹ := by rw [inv_val e]; apply Complex.ext <;> simp
  unfold trC
  rw [Multiset.map_map, e1, e2]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  exact (complexCharacter_inv _ _ z0).symm
theorem realTrace_dualParameter (φ : RealParameter₃) (x : ℍˣ) : trR (dualP (l := locR) φ) x = trR φ x⁻¹ := by
  by_cases c : InC x
  · unfold trR
    rw [if_pos c, if_pos (inv_mem_complexPart c)]
    exact (congrArg (trC · x) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.res_dual φ)).trans (complexTrace_map_neg _ c)
  · have c' : ¬ InC x⁻¹ := fun h => c (by simpa using inv_mem_complexPart h)
    unfold trR
    rw [if_neg c, if_neg c']
    have r0 : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
    have n1 : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by rw [Units.val_inv_eq_inv_val, norm_inv]
    unfold dualP
    rw [n1]
    refine (congrArg Multiset.sum (Multiset.map_map _ _ _)).trans (congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_))
    obtain ⟨(⟨b, t⟩ | d), s⟩ := a
    · have w : ∀ y : ℂ, (‖x.val‖ : ℂ) ^ (-y) = ((‖x.val‖⁻¹ : ℝ) : ℂ) ^ y := fun y => by
        rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg r0.le]; exact Real.pi_pos.ne), cpow_neg]
      simp only [Function.comp_apply, Sum.elim_inl]
      change (-1 : ℂ) ^ b.toNat * (‖x.val‖ : ℂ) ^ (2 * (((-s : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) = _
      rw [← w]
      congr 2
      push_cast; ring
    · rfl
theorem cls_eq {Γ : Subgroup ℍˣ} {V : Type} [AddCommMonoid V] [Module ℂ V] {ρ : Representation ℂ Γ V} {c c' : ℍˣ → ℂ}
    (h : Cls ρ c) (h' : Cls ρ c') (x : ℍˣ) (hx : x ∈ Γ) : c x = c' x :=
  (h.2 ⟨x, hx⟩).symm.trans (h'.2 ⟨x, hx⟩)
end FiniteLocalFactors
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace FiniteLocalFactors
open AutomorphicRepresentationsGL (restrictRealParameterToComplex RP CP plE)
open CharactersWithLocalConditions (Fld)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open SymmetricPowerDeduction.Loc (tenP dualP)
open WeilDeligneTheory (locR)
open AdmissibleField.In (atEm cjC)
open AutomorphicRepComparison (InfPar FamPar AutomorphicHypotheses)
open WeilDeligneDictionary (FinPar)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open InfinitePlace (mk)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem at_dual (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (dualF φ) t = (atEm φ t).map fun a => (-a.1, -a.2) := by
  simp only [atEm]
  split
  · exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.res_dual _
  · split
    · rfl
    · simp [cjC, dualF, Multiset.map_map]
theorem inf_dual {F : Type} [Field F] (τ : F →+* ℂ) (t : k →+* ℂ) (hr : ComplexEmbedding.IsReal τ ↔ (mk t).IsReal)
    (φ : TotallyRealAndCMFunctoriality.Fam k) {n : ℕ} (a a' : Representation ℂ (W τ) (Fin n → ℂ)) (h : InfPar t a φ)
    (e : Nonempty (a'.Equiv a.dual)) : InfPar t a' (dualF φ) := by
  have w := ArchimedeanWeilGroup.wAll.w4a
  have tr : ∀ c c', Cls a c → (∀ x ∈ W τ, c x⁻¹ = c' x) → Cls a' c' := fun c c' hc hx =>
    (w F τ _ a' _ (((w F τ _ a.dual _ (cls_dual a c hc)).2.2.2.2 _ a').1 ⟨e.some.symm⟩)).1 c' hx
  refine ⟨fun h' => tr _ _ (h.1 h') fun x _ => (realTrace_dualParameter _ x).symm, fun h' => tr _ _ (h.2 h') fun x hx => ?_⟩
  have c := inC_of_not_isRealEmbedding (τ := τ) (fun r => h' (hr.1 r)) ⟨x, hx⟩
  rw [at_dual]
  exact (complexTrace_map_neg _ c).symm
theorem infPar_tenF_of_equiv_tprod {F : Type} [Field F] (τ : F →+* ℂ) (t : k →+* ℂ) (hr : ComplexEmbedding.IsReal τ ↔ (mk t).IsReal)
    (φ ψ : TotallyRealAndCMFunctoriality.Fam k) {n m l : ℕ} (a : Representation ℂ (W τ) (Fin n → ℂ)) (a' : Representation ℂ (W τ) (Fin m → ℂ))
    (b : Representation ℂ (W τ) (Fin l → ℂ)) (h : InfPar t a φ) (h' : InfPar t a' ψ)
    (e : Nonempty (b.Equiv (a.tprod a'))) : InfPar t b (tenF φ ψ) := by
  have w := ArchimedeanWeilGroup.wAll.w4a
  have w5 := ArchimedeanWeilGroup.wAll.w5
  have tr : ∀ c c' d, Cls a c → Cls a' c' → (∀ x ∈ W τ, (c * c') x = d x) → Cls b d := fun c c' d hc hc' hx =>
    (w F τ _ b _ (((w F τ _ (a.tprod a') _ (((w F τ _ a _ hc).2.2.2.2 _ a').2 c' hc')).2.2.2.2 _ b).1 ⟨e.some.symm⟩)).1 d hx
  refine ⟨fun g => tr _ _ _ (h.1 g) (h'.1 g) fun x hx => (w5.1 _ _ x (cases τ ⟨x, hx⟩)).symm,
    fun g => tr _ _ _ (h.2 g) (h'.2 g) fun x hx => ?_⟩
  have c := inC_of_not_isRealEmbedding (τ := τ) (fun r => g (hr.1 r)) ⟨x, hx⟩
  rw [RealGammaFactors.atEm_tenF]
  exact (w5.2.1 _ _ x c).symm
theorem fam_uniq (H : AutomorphicHypotheses) (σ : k ≃+* K) {n : ℕ} (φ : Fam K n) (φ₀ φ₁ : TotallyRealAndCMFunctoriality.Fam k) (F : FamPar σ φ φ₀) (G : FamPar σ φ φ₁) :
    φ₀ = φ₁ := by
  have w5 := ArchimedeanWeilGroup.wAll.w5
  have em : ∀ t : k →+* ℂ, (t.comp σ.symm.toRingHom).comp σ.toRingHom = t := fun t => by
    ext x; simp
  have h1 : φ₀.fin = φ₁.fin := by
    funext u
    obtain ⟨v, rfl⟩ := (plE σ).surjective u
    exact (((H.df.ex k K σ v n).2 (φ.fin v)).2 _ (F.1 v)).2.1 _ (G.1 v)
  have h2 : φ₀.re = φ₁.re := by
    funext w
    have A := F.2 (w.1.embedding.comp σ.symm.toRingHom)
    have B := G.2 (w.1.embedding.comp σ.symm.toRingHom)
    have hτ := (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ (w.1.embedding.comp σ.symm.toRingHom))
    rw [em] at A B hτ
    have hm : (mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
    have c1 := A.1 hm
    have c2 := B.1 hm
    have e : (⟨_, hm⟩ : RP k) = w := Subtype.ext (InfinitePlace.mk_embedding _)
    rw [e] at c1 c2
    exact w5.2.2.2.1 _ _ fun x hx => cls_eq c1 c2 x (hx.elim (mem_weilGroup_of_inC _) (mem_weilGroup_of_inJ _ (hτ.2 hm)))
  have h3 : φ₀.co = φ₁.co := by
    funext w
    have A := F.2 (w.1.embedding.comp σ.symm.toRingHom)
    have B := G.2 (w.1.embedding.comp σ.symm.toRingHom)
    rw [em] at A B
    have hm : ¬ (mk w.1.embedding).IsReal := by
      rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
    have c1 := A.2 hm
    have c2 := B.2 hm
    rw [RealGammaFactors.at_co] at c1 c2
    exact w5.2.2.1 _ _ fun x hx => cls_eq c1 c2 x (mem_weilGroup_of_inC _ hx)
  obtain ⟨f, r, c⟩ := φ₀
  obtain ⟨f', r', c'⟩ := φ₁
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl
theorem fin_dual (H : AutomorphicHypotheses) (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n : ℕ} (V U : LocalCorrespondence.WD (lf v) n) (φ : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v))
    (F : FinPar σ v V φ) (D : V.IsDual U) : FinPar σ v U (dualP φ) := by
  obtain ⟨ψ, hψ⟩ := ((H.df.ex k K σ v n).2 U).1
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
  have a := F M h E
  have b := hψ M h E
  have c := (WeilDeligneDictionary.Fin1.pDual (lf v) M n V U).1 D
  have e : ψ = dualP φ := by
    obtain ⟨pt, c0, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
    cases h
    subst a b
    exact c
  exact e ▸ hψ
theorem finiteParameter_tensor (H : AutomorphicHypotheses) (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n m l : ℕ} (V : LocalCorrespondence.WD (lf v) n) (V' : LocalCorrespondence.WD (lf v) m) (U : LocalCorrespondence.WD (lf v) l)
    (φ φ' : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v)) (F : FinPar σ v V φ) (F' : FinPar σ v V' φ') (T : V.IsTensorProductWD V' U) :
    FinPar σ v U (tenP φ φ') := by
  obtain ⟨ψ, hψ⟩ := ((H.df.ex k K σ v l).2 U).1
  exact (((H.df.lc k K σ v).2.1 n m l V V' U φ φ' ψ F F' hψ).1.2 T) ▸ hψ
end FiniteLocalFactors
open AutomorphicRepComparison (FamPar ExtendsToCompletion)
open WeilDeligneDictionary (ptOf)
theorem dF : FiniteComparisonReduction := fun S P a ε rec hL k _ K _ _ σ A n χ χ₀ F v s => by
  have hE : ∀ (x : LocalCorrespondence.LF) (M : LocalCorrespondence.LocalFieldModel x), LocalCorrespondence.AgE ε M := fun x M => (LocalCorrespondence.mod_iff.1 (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists S) a ε rec hL x M).2.1
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
  obtain ⟨c, hc⟩ := WeilDeligneDictionary.ModelCompletionParameter.exists_c σ v M h E
  have hψ := P k K σ A v
  have ne : A.ψ v ≠ 1 := fun e => FiniteLocalFactors.psi_ne (cOf σ A) (AutomorphicRepresentationsGL.plE σ v) (AddChar.ext _ _ fun y => by
    rw [← hψ c hc y, e]; rfl)
  obtain ⟨D, hD⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds (LocalCorrespondence.lf v)).2 _ (A.cont v) ne
  have R := FiniteLocalFactors.core σ v ε hE (χ.fin v) _ (F.1 v) (A.Φ v) (A.frob v) D (scaledAddChar (cOf σ A) (AutomorphicRepresentationsGL.plE σ v))
    (fun c hc y => by rw [hD]; exact hψ c hc y) s
  rw [hD] at R
  exact R
theorem finiteFactors_statement_holds : DD := fun H k _ K _ _ σ n φ φ₀ F => by
  refine ⟨fun φ' D => ⟨fun v => FiniteLocalFactors.fin_dual H σ v _ _ _ (F.1 v) (D.1 v), fun τ => FiniteLocalFactors.inf_dual τ _ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ) φ₀ _ _ (F.2 τ) (D.2 τ)⟩,
    fun ψ => ⟨fun h => ⟨fun v => ((((H.df.ex k K σ v n).2 (φ.fin v)).2 _ (F.1 v)).2.2 _).2 (h.1 v), fun τ =>
      (((H.di.ex k K τ (τ.comp σ.toRingHom) n φ₀ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ)).2 (φ.inf τ) (F.2 τ)).1 (ψ.inf τ)).2 (h.2 τ)⟩,
      fun h => AutomorphicRepComparison.TransferCuspidality₂.iso_of H σ F h⟩,
    fun φ₁ G => FiniteLocalFactors.fam_uniq H σ φ φ₀ φ₁ F G,
    fun n' φ' φ₀' χ F' T => ⟨fun v => FiniteLocalFactors.finiteParameter_tensor H σ v _ _ _ _ _ (F.1 v) (F'.1 v) (T.1 v),
      fun τ => FiniteLocalFactors.infPar_tenF_of_equiv_tprod τ _ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ) φ₀ φ₀' _ _ _ (F.2 τ) (F'.2 τ) (T.2 τ)⟩⟩
end CompletedLFunctionTheory
end
end
