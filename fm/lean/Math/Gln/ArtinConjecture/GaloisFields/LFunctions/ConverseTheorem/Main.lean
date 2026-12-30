import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalStatements.ConverseSupercuspidal
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CentralCharacterArchimedeanData
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Part01
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.CompletionModels
import Gln.Functoriality.Statements.Assembly.LocalLanglands.Part01
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTheoremSupercuspidal

variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F]


theorem tr_inj {p q : Pt} (h : p = q) (a b : Par p) (e : h ▸ a = h ▸ b) : a = b := by subst h; exact e
theorem cast_tenP {p q : Pt} (h : p = q) (a b : Par p) : h ▸ tenP a b = tenP (h ▸ a) (h ▸ b) := by subst h; rfl
theorem tr_Nz {p q : Pt} (h : p = q) (z : ℂ) : h ▸ NormPowerParameter p z = NormPowerParameter q z := by subst h; rfl
theorem tr_sc {p q : Pt} (h : p = q) (a : Par p) (e : ∃ (b : _) (t : ℝ), h ▸ a = ({((b, 0), t)} : Par q)) :
    ∃ (b : _) (t : ℝ), a = ({((b, 0), t)} : Par p) := by subst h; exact e

theorem parQ_om_eq_Nz (x : Pt) (z : ℂ) : parameterOfQuasicharacter x (WeilDeligneTheory.E.om x z) = NormPowerParameter x z := by
  rw [parameterOfQuasicharacter, ← one_mul (WeilDeligneTheory.E.om x z), WeilDeligneTheory.E.character_mul_normQuasicharacter LocalCoefficients.wlf.rc, Lc.chQ_one_eq_triv, mul_comm]; rfl

theorem typesV (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (σ : k ≃+* F) {n : ℕ} (hn : 0 < n) :
    ∃ (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) n), ArtinGalois.ConverseCentralCharacter.TypeFacts σ n t V := by
  have Z := L2.auxiliaryHypotheses₃.sch
  have hex : ∀ u : AutomorphicTensorProduct.Pl k, ∃ (t : SimpleTraceFormula.SimpleSupercuspidalType u n) (ρ : Rp (GLv (Fin n) u)) (l : ℂ), ρ.Good ∧ t.In ρ l := fun u => by
    obtain ⟨t, ρ, l, g, i, -⟩ := BaseChangeAndInduction.Ai.SimpleSupercuspidalChoice.exists_cuspidal_class_of_simpleSupercuspidalType SimpleTraceFormula.simpleSupercuspidal_types k u hn
    exact ⟨t, ρ, l, g, i⟩
  choose t ρ₁ l₁ g₁ i₁ using hex
  let ρ₀ : ∀ v : RamanujanSelberg.Pl F, Rp (GLv (Fin n) (AutomorphicRepresentationsGL.plE σ v)) := fun v => ρ₁ (AutomorphicRepresentationsGL.plE σ v)
  have g₀ : ∀ v, (ρ₀ v).Good := fun v => g₁ _
  have i₀ : ∀ v, (t (AutomorphicRepresentationsGL.plE σ v)).In (ρ₀ v) (l₁ (AutomorphicRepresentationsGL.plE σ v)) := fun v => i₁ _
  have GE := L2.auxiliaryHypotheses₃.df.ex
  have hV : ∀ v, ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) n, WeilDeligneDictionary.FinPar σ v V (AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v) (Fin n) (ρ₀ v)) := fun v =>
    (GE k F σ v n).1 _ (by have := ((LocalCoefficients.recs Z).1 (WeilDeligneDictionary.ptOf σ v)).dim _ (ρ₀ v) (g₀ v); simpa using this)
  choose V hV using hV
  refine ⟨t, V, fun v => ?_, fun v ρ lam W g i hW => ?_⟩
  ·
    obtain ⟨M, hM, hE⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
    have e := hV v M hM hE
    obtain ⟨-, sc, -⟩ := SolubleTowers.SmallParameters.unramified_twist_of_same_type₂ hn (t _) (g₀ v) (g₀ v) (i₀ v) (i₀ v)
    obtain ⟨a', τ', ea⟩ := (((LocalCoefficients.recs Z).1 (WeilDeligneDictionary.ptOf σ v)).sc _ (ρ₀ v) ⟨⟨0, hn⟩⟩ (g₀ v)).1 sc.2.2
    refine (WeilDeligneDictionary.Fin1.pIrr _ M n (V v)).2 (tr_sc hM _ ⟨a', τ', ?_⟩)
    rw [e, ea]
  ·
    obtain ⟨-, -, Δ, iso, -⟩ := SolubleTowers.SmallParameters.unramified_twist_of_same_type₂ hn (t _) g (g₀ v) i (i₀ v)
    have er : AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v) (Fin n) ρ = tenP (AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v) (Fin n) (ρ₀ v)) (NormPowerParameter (WeilDeligneDictionary.ptOf σ v) Δ) := by
      rw [← rec_twist_eq_tensor_normPowerParameter Z (g₀ v), ← rec_cl Z g, LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso g iso, rec_cl Z (AutomorphicRepresentationsGL.Lc.good_tw (x := WeilDeligneDictionary.ptOf σ v) (g₀ v) Δ)]
    obtain ⟨M, hM, hE⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k F σ v
    have eW := hW M hM hE
    have eV := hV v M hM hE
    have key : M.par W = tenP (M.par (V v)) (parameterOfQuasicharacter M.pt (WeilDeligneTheory.E.om M.pt Δ)) := by
      rw [parQ_om_eq_Nz]
      refine tr_inj hM _ _ ?_
      rw [eW, er, cast_tenP, eV, tr_Nz]
    obtain ⟨X, hN, hρX⟩ := (WeilDeligneDictionary.Fin1.parameterTwistCompat_holds _ M n (V v) W _ (WeilDeligneTheory.E.continuous_normQuasicharacter Δ)).2 key
    refine ⟨Δ, by simp, fun _ => X.val, ?_, fun _ => ⟨hN, fun w => ?_⟩⟩
    · simp only [iSup_unique]
      exact LinearMap.range_eq_top.2 (fun y => ⟨Matrix.mulVec (X⁻¹).val y, by
        simp [Matrix.mulVec_mulVec]⟩)
    · rw [hρX w]
      congr 1
      show ((WeilDeligneTheory.E.om M.pt Δ) ((WeilDeligneTheory.weilReciprocityMap M.pt) (M.θ w)) : ℂ) = LocalCorrespondence.LF.nrm Δ w
      have c1 := congrFun (WeilDeligneTheory.E.character_mul_normQuasicharacter LocalCoefficients.wlf.rc (1 : M.pt.Kˣ →* ℂˣ) Δ) (M.θ w : CharactersWithLocalConditions.G)
      have c2 : WeilDeligneTheory.chQ M.pt (1 * WeilDeligneTheory.E.om M.pt Δ) (M.θ w : CharactersWithLocalConditions.G) = ((WeilDeligneTheory.E.om M.pt Δ) ((WeilDeligneTheory.weilReciprocityMap M.pt) (M.θ w)) : ℂ) := by
        simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (M.θ w).2, MonoidHom.mul_apply, MonoidHom.one_apply, one_mul]
      rw [← c2, c1, Pi.mul_apply, Lc.chQ_one_eq_triv, ← (WeilDeligneDictionary.flat _ M).1 Δ w]
      simp [WeilDeligneTheory.triv]


theorem dep_tr {α β : Type} (e : α ≃ β) (P : β → Type) (p : ∀ a, P (e a)) (a : α) :
    ((e.apply_symm_apply (e a)) ▸ p (e.symm (e a)) : P (e a)) = p a := by
  suffices h : ∀ a' (h : a' = a) (h' : e a' = e a), (h' ▸ p a' : P (e a)) = p a from h _ (e.symm_apply_apply a) _
  intro a' h h'; subst h; rfl

theorem cjC_cjC (P : Multiset (ℤ × ℂ)) : AdmissibleField.In.cjC (AdmissibleField.In.cjC P) = P := by
  simp [AdmissibleField.In.cjC, Multiset.map_map]

theorem comp_symm (σ : k ≃+* F) (τ : F →+* ℂ) : (τ.comp σ.toRingHom).comp σ.symm.toRingHom = τ := by
  ext x; simp

theorem comap_comp_symm (σ : k ≃+* F) (τ : F →+* ℂ) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).comap σ.symm.toRingHom = InfinitePlace.mk τ := by
  rw [InfinitePlace.comap_mk, comp_symm]

theorem isReal_comp (σ : k ≃+* F) (τ : F →+* ℂ) :
    (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal ↔ (InfinitePlace.mk τ).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, InfinitePlace.isReal_mk_iff]
  constructor
  · intro h
    ext x
    have := congrArg (fun f : k →+* ℂ => f (σ.symm x)) h
    simpa [ComplexEmbedding.conjugate_coe_eq] using this
  · intro h
    ext x
    have := congrArg (fun f : F →+* ℂ => f (σ x)) h
    simpa [ComplexEmbedding.conjugate_coe_eq] using this

theorem re_congr' (φ : Fam F) {w w' : InfinitePlace F} (e : w = w') (h : w.IsReal) (h' : w'.IsReal) :
    φ.re w h = φ.re w' h' := by subst e; rfl

theorem co_congr' (φ : Fam F) {w w' : InfinitePlace F} (e : w = w') (h : w.IsComplex) (h' : w'.IsComplex) :
    φ.co w h = φ.co w' h' := by subst e; rfl

theorem conj_ne {K : Type} [Field K] {τ : K →+* ℂ} (h : ¬ ComplexEmbedding.IsReal τ) :
    ComplexEmbedding.conjugate τ ≠ τ := h

theorem exists_family_parFacts (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (brops : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) (σ : k ≃+* F) {n : ℕ} (φ : Fam F) (hφn : φ.n = n + 1)
    (hsm : ArtinGalois.Par.Small φ) : ∃ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀ := by
  obtain ⟨φX, hX⟩ := (brops.1 F).1 φ
  have GE := L2.auxiliaryHypotheses₃.df.ex
  have LC := L2.auxiliaryHypotheses₃.df.lc
  have hp : ∀ v : RamanujanSelberg.Pl F, ∃ p : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k (AutomorphicRepresentationsGL.plE σ v)), WeilDeligneDictionary.FinPar σ v (φ.fin v) p :=
    fun v => ((GE k F σ v φ.n).2 (φ.fin v)).1
  choose p hp using hp
  let fin : ∀ u : AutomorphicTensorProduct.Pl k, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u) := fun u => ((AutomorphicRepresentationsGL.plE σ).apply_symm_apply u) ▸ p ((AutomorphicRepresentationsGL.plE σ).symm u)
  have hfin : ∀ v, fin (AutomorphicRepresentationsGL.plE σ v) = p v := fun v => dep_tr (AutomorphicRepresentationsGL.plE σ) (fun u => WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u)) p v
  let re : RP k → Multiset (SymmetricPowerDeduction.RI × ℝ) := fun w' =>
    if h : (w'.1.comap σ.symm.toRingHom).IsReal then φ.re _ h else 0
  let co : CP k → Multiset (ℤ × ℂ) := fun w' => if h : (w'.1.comap σ.symm.toRingHom).IsComplex then
      (if w'.1.embedding = (w'.1.comap σ.symm.toRingHom).embedding.comp σ.toRingHom then φ.co _ h
        else AdmissibleField.In.cjC (φ.co _ h)) else 0
  have hdim : ∀ v, parameterDim (p v) = n + 1 := fun v => hφn ▸ (((GE k F σ v φ.n).2 (φ.fin v)).2 (p v) (hp v)).1
  have hsm' : ∀ v, LocalLanglandsCorrespondence.SmP (p v) := fun v => by
    obtain ⟨K, d, Vs, ts, hV, hsum, -⟩ := hsm.1 v
    have hφs : ∀ i, ∃ q : WeilDeligneTheory.Par (WeilDeligneDictionary.ptOf σ v), WeilDeligneDictionary.FinPar σ v (Vs i) q := fun i => ((GE k F σ v (d i)).2 (Vs i)).1
    choose q hq using hφs
    have hq1 : ∀ i, ∃ a, q i = {(a, (0 : ℝ))} := fun i => L2.auxiliaryHypotheses₃.gm.2.1 k F σ v (d i) (Vs i) (q i) 0 (hq i) (hV i).1
    choose a ha using hq1
    have hs := ((LC k F σ v).1 (Fin K) d Vs ts q φ.n (φ.fin v) hq).2 hsum
    have e := (((GE k F σ v φ.n).2 (φ.fin v)).2 _ hs).2.1 (p v) (hp v)
    intro b hb
    rw [← e] at hb
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hb
    rw [ha i] at hi
    simp only [SymmetricPowerDeduction.Loc.shift, Multiset.map_singleton, Multiset.mem_singleton] at hi
    rw [hi]; simpa using (hV i).2
  have hunr : ∀ᶠ v in Filter.cofinite, SymmetricPowerDeduction.Loc.Unr (p v) := φ.unr.mono fun v h =>
    ((LC k F σ v).2.2.2 φ.n (φ.fin v) (p v) (hp v)).2.1.1 h
  refine ⟨φX, ⟨fin, re, co⟩, hX, fun v => ?_, fun τ h h' => ?_, fun τ h => ?_, fun u => ?_, ?_⟩
  · show WeilDeligneDictionary.FinPar σ v (φ.fin v) (fin (AutomorphicRepresentationsGL.plE σ v))
    rw [hfin v]; exact hp v
  · show re ⟨_, h'⟩ = _
    simp only [re]
    rw [dif_pos ((comap_comp_symm σ τ).symm ▸ h)]
    exact re_congr' φ (comap_comp_symm σ τ) _ _
  · set t := τ.comp σ.toRingHom with ht
    have hr : ¬ (InfinitePlace.mk t).IsReal := fun h' =>
      InfinitePlace.not_isReal_iff_isComplex.2 h ((isReal_comp σ τ).1 h')
    have hc : (InfinitePlace.mk t).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have ec : (InfinitePlace.mk t).comap σ.symm.toRingHom = InfinitePlace.mk τ := by
      rw [ht]; exact comap_comp_symm σ τ
    have h0 : co ⟨InfinitePlace.mk t, hc⟩ = if (InfinitePlace.mk t).embedding = (InfinitePlace.mk τ).embedding.comp σ.toRingHom
        then φ.co (InfinitePlace.mk τ) h else AdmissibleField.In.cjC (φ.co (InfinitePlace.mk τ) h) := by
      simp only [co]
      rw [dif_pos (ec.symm ▸ h), co_congr' φ ec _ h, ec]
    unfold AdmissibleField.In.atEm
    rw [dif_neg hr]
    show (if t = (InfinitePlace.mk t).embedding then co ⟨InfinitePlace.mk t, hc⟩ else AdmissibleField.In.cjC (co ⟨InfinitePlace.mk t, hc⟩)) = _
    rw [h0]
    have nR : ¬ ComplexEmbedding.IsReal τ := fun r => hr ((isReal_comp σ τ).2 (InfinitePlace.isReal_mk_iff.2 r))
    have nRt : ¬ ComplexEmbedding.IsReal t := fun r => hr (InfinitePlace.isReal_mk_iff.2 r)
    have iσ : ∀ f g : F →+* ℂ, f.comp σ.toRingHom = g.comp σ.toRingHom → f = g := fun f g e => by
      rw [← comp_symm σ f, e, comp_symm]
    have cj : ComplexEmbedding.conjugate t = (ComplexEmbedding.conjugate τ).comp σ.toRingHom := by rw [ht]; rfl
    have n1 : t ≠ ComplexEmbedding.conjugate t := fun e => nRt e.symm
    have n2 : τ ≠ ComplexEmbedding.conjugate τ := fun e => nR e.symm
    have c2 : ComplexEmbedding.conjugate t ≠ τ.comp σ.toRingHom := fun e => n2 (iσ _ _ (cj ▸ e)).symm
    have c3 : t ≠ (ComplexEmbedding.conjugate τ).comp σ.toRingHom := fun e => n2 (iσ _ _ (ht ▸ e))
    have hE := InfinitePlace.embedding_mk_eq τ
    have hE' := InfinitePlace.embedding_mk_eq t
    generalize (InfinitePlace.mk τ).embedding = E at hE ⊢
    generalize (InfinitePlace.mk t).embedding = E' at hE' ⊢
    rcases hE with rfl | rfl <;> rcases hE' with rfl | rfl
    · rw [if_pos rfl, if_pos ht, if_pos rfl]
    · rw [if_neg n1, if_neg c2, if_pos rfl, cjC_cjC]
    · rw [if_pos rfl, if_neg c3, if_neg n2]
    · rw [if_neg n1, if_pos cj, if_neg n2]
  · rw [← (AutomorphicRepresentationsGL.plE σ).apply_symm_apply u]
    show LocalLanglandsCorrespondence.SmP (fin (AutomorphicRepresentationsGL.plE σ _)) ∧ parameterDim (fin (AutomorphicRepresentationsGL.plE σ _)) = n + 1
    rw [hfin]; exact ⟨hsm' _, hdim _⟩
  · have fs : {u : AutomorphicTensorProduct.Pl k | ¬ SymmetricPowerDeduction.Loc.Unr (fin u)} ⊆ (AutomorphicRepresentationsGL.plE σ).symm ⁻¹' {v | ¬ SymmetricPowerDeduction.Loc.Unr (p v)} := fun u hu => by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hu ⊢
      rw [← hfin]; rw [(AutomorphicRepresentationsGL.plE σ).apply_symm_apply]; exact hu
    exact Filter.eventually_cofinite.2 ((Filter.eventually_cofinite.1 hunr).preimage
      ((AutomorphicRepresentationsGL.plE σ).symm.injective.injOn) |>.subset fs)

theorem converse_theorem_rank_ge_two (hAO : ArtinGalois.ConverseCentralCharacter.CentralCharacterArchimedeanData) (hNK : ArtinGalois.ConverseCentralCharacter.TwistedFunctionalEquationModelForm) (hBk : ArtinGalois.ConverseCentralCharacter.Back)
    (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (loc : ArtinGalois.DeligneLocalConstants.Loc) (lent : ArtinGalois.AutomorphicParameterComparison.Lent) (brops : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison)
    (main : ArtinGalois.LocalGlobalCompatibilityInputs.Main) (ops : ArtinGalois.E.Ops) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {n : ℕ} (hn : 2 ≤ n)
    (S : Finset (RamanujanSelberg.Pl F)) (hS : S.Nonempty) :
    ∃ V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) n, (∀ v ∈ S, (V v).Irr) ∧ ∀ (φ : Fam F) (dat : Dat F), φ.n = n + 1 →
      ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → HasDat φ dat →
      (∀ (τ : RamanujanSelberg.Form F) (ψ η : Fam F), τ.n = n → OfForm r τ ψ → (∀ v ∈ S, ArtinGalois.ConverseMainTheoremsReduction.UTw (V v) (ψ.fin v)) → IsTensorFamily₃ φ ψ η →
        Nice ε η ∧ ∀ v ∈ S, (η.fin v).inv = ⊥) →
      ∃ T : RamanujanSelberg.RealIsobaricSum F, (∀ i, ArtinGalois.Aut.Sph (T.f i).φ) ∧ EqAtAlmostAllPlaces dat (isobaricSumDatum T) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := L2.models.1 F
  have hn0 : 0 < n := by omega
  obtain ⟨t, V, hTF⟩ := typesV L2 σ hn0
  refine ⟨V, fun v _ => hTF.1 v, fun φ dat hφn hsm hdet hdat hyp => ?_⟩
  obtain ⟨φX, φ₀, hPF⟩ := exists_family_parFacts L2 brops σ φ hφn hsm
  obtain ⟨ω, e, l, kk, c, hω, hω', hcc, hbk, hpar, hc, hcZ, hre, hco⟩ :=
    hAO L2 loc lent brops main ops a ε r hL k F σ n φ hφn hsm hdet φX φ₀ hPF
  obtain ⟨C0, hC0, hnice⟩ := hNK L2 loc lent brops main ops a ε r hL k F σ n hn0 S t V hTF φ hφn hsm hdet φX φ₀ hPF hyp
  set U := S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding
  have hU : U.Nonempty := hS.map
  obtain ⟨A, D, hrk, hD, hA⟩ := convK L2.auxiliaryHypotheses₃.sch L2.pq L2.cogdellPiatetskiShapiroConverse₃ archimedeanTwistBlockData_holds hn U hU t φ₀ hPF.2.2.2.2.1 hPF.2.2.2.2.2 ω hω hω'
    hcc e l kk c hbk hpar hc hcZ hre hco C0 hC0 hnice
  exact hBk L2 loc lent brops main ops a ε r hL k F σ n S φ dat hφn hsm hdet hdat φX φ₀ hPF A D hrk hD hA

theorem converseTheoremReduction_of (hAO : ArtinGalois.ConverseCentralCharacter.CentralCharacterArchimedeanData) (hNK : ArtinGalois.ConverseCentralCharacter.TwistedFunctionalEquationModelForm) (hBk : ArtinGalois.ConverseCentralCharacter.Back) (hC1 : ArtinGalois.ConverseCentralCharacter.ConverseTheoremRankOne₂) : ArtinGalois.ComparisonReductions.ConverseTheoremReduction := by
  unfold ArtinGalois.ComparisonReductions.ConverseTheoremReduction ArtinGalois.LocalConstantReductions.ConverseTheoremReduction
  intro L2 loc lent brops main ops
  unfold ArtinGalois.ConverseMainTheoremsReduction.ConverseTheoremLocalTwists
  intro a ε r hL F _ _ n S hn hS
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact hC1 L2 loc lent brops main ops a ε r hL F S hS
  · exact converse_theorem_rank_ge_two hAO hNK hBk L2 loc lent brops main ops hL h S hS

end ArtinGaloisProofs.ConverseTheoremSupercuspidal

theorem ArtinGalois.ConditionalReductions.converseTheoremReduction_holds : ArtinGalois.ConditionalReductions.ConverseTheoremReduction := ArtinGaloisProofs.ConverseTheoremSupercuspidal.converseTheoremReduction_of
