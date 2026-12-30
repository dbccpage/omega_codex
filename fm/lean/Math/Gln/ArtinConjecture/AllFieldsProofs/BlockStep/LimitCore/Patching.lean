import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsAtStage
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.StageComparison
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.KroneckerKernel
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.KummerLetterCombination
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.LimitOperator
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassFunctionLimit
open ArtinAllFields CategoryTheory _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 : Rings p W} (f : 𝔯.Λ →+* A) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

set_option maxHeartbeats 800000 in
theorem core_gen (ch : (p : A) = 0) {T : F.Lev} (m : IsDeepModulus C.S T) (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1))
    {χ : F.G →* 𝔯.Λˣ} (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) (κ : ∀ i : StageIndex₂, C.D.X.KroneckerData (𝔯.R i.1))
    (hκ : ∀ i N₁ N₂ s U, ArtinAllFields.Zeta.kernel (κ i) N₁ N₂ s U = algebraMap W _ (ArtinAllFields.Zeta.kernel (C.D.kr C.th i.2) N₁ N₂ s U))
    (Eᵢ : ∀ i : StageIndex₂, CyclicPatchedModules.Cx (𝔯.R i.1)) (Zᵢ : ∀ i : StageIndex₂, ((Af C.D.K)ˣ → 𝔯.R i.1) → (Eᵢ i ⟶ Eᵢ i)) (E' : CyclicPatchedModules.Cx A) (Z' : (ClassGroupModTorsion T → 𝔯.Λ) → End E')
    (eE : E' = (onComplexes (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).F).obj (ArtinAllFields.OperatorCalculus.pi Eᵢ))
    (eZ : ∀ l la, C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la → HEq (Z' l) ((onComplexes (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).F).map (ArtinAllFields.OperatorCalculus.piMap fun i => Zᵢ i (la i))))
    (st : ∀ (i : StageIndex₂) (r q : ℕ) [NeZero q] (u : Fin (r + 1) → C.D.Kˣ) (τ : Fin (r + 1) → ArtinAllFields.Zeta.Chr q C.D.K) (ψ : Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K) (χ : (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ),
      ArtinAllFields.Zeta.IsBasis (C.D.lev T i.2) u 0 τ ψ → IsClassFn (C.D.lev T i.2) χ →
      ∃ (B' W Y : CyclicPatchedModules.Cx (𝔯.R i.1)) (j : B' ⟶ W) (π : W ⟶ Y) (Φ : Maps r ⟨Eᵢ i, _, _, _, j, π⟩) (op : {la : (Af C.D.K)ˣ → 𝔯.R i.1 // IsClassFn (C.D.lev T i.2) la} → _),
        Φ.Core p (.span {(p : 𝔯.R i.1)}) (deg C.D.K * n : ℕ) (Zᵢ i fun a => χ a⁻¹) (fun b => Zᵢ i fun a => (ψ b a).toAdd.val * χ a⁻¹) op .univ ∧
        ∀ ν, (op ν).E = Zᵢ i (ArtinAllFields.Zeta.bdLetter (κ i) (C.D.lev T i.2) χ ν.1))
    (cb : ∀ (i : StageIndex₂) (r : ℕ) (c : Fin (r + 1) → ZMod p) (ψ : Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K), (∀ a, IsClassFn (C.D.lev T i.2) (ψ a)) →
      ∀ χ : (Af C.D.K)ˣ →* (𝔯.R i.1)ˣ, IsClassFn (C.D.lev T i.2) χ → ∃ h : Eᵢ i ⟶ Eᵢ i,
      Zᵢ i (fun z => (((∑ a, c a * (ψ a z).toAdd : ZMod p)).val : 𝔯.R i.1) * (χ z⁻¹ : 𝔯.R i.1)) =
        ∑ a, ((c a).val : 𝔯.R i.1) • Zᵢ i (fun z => (ψ a z).toAdd.val * χ z⁻¹) + (p : 𝔯.R i.1) • h) :
    ∃ (r : ℕ) (B' W X : CyclicPatchedModules.Cx A) (i : B' ⟶ W) (π : W ⟶ X) (Φ : Maps r ⟨E', _, _, _, i, π⟩) (dZ : _) (op : LocallyConstant (ClassGroupModTorsion T) ℤ → _),
      Φ.Core p ⊥ (deg C.D.K * n : ℕ) (Z' (derivativeLetter T χ 1)) dZ op .univ ∧ (∀ l, (op l).E = Z' fun g => (l g : 𝔯.Λ)) ∧
      ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ c : Fin (r + 1) → A, ∑ a, c a • dZ a = Z' (derivativeLetter T χ fun g => (η (toG T g)).toAdd) := by
  classical
  subst eE
  replace eZ := fun l la h => eq_of_heq (eZ l la h)
  obtain ⟨r, q, hq, u, τ, ψs, hba, hglob⟩ := exists_unitBasis_kummerCharacters C m
  obtain ⟨χ', hχcl, hχap1, hχap⟩ := exists_chi C m ψ small hχ
  choose la hlacl hlaap using exists_lifts C m ψ small hχ κ hκ χ' hχcl hχap1
  let good : StageIndex₂ → Prop := fun i => ArtinAllFields.Zeta.IsBasis (C.D.lev T i.2) (u i.2) 0 (τ i.2) (ψs i.2)
  have hgood : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), good i := Pat.eventually_stageUltrafilter_iff.2 (Filter.Eventually.of_forall fun _ => hba)
  let ℓ : Fin (r + 1) → ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1 := fun b i z => ((ψs i.2 b z).toAdd.val : 𝔯.R i.1) * (χ' i z⁻¹ : 𝔯.R i.1)
  have stage : ∀ i : StageIndex₂, ∃ (B' W X : CyclicPatchedModules.Cx (𝔯.R i.1)) (incl : B' ⟶ W) (proj : W ⟶ X) (opi : LocallyConstant (ClassGroupModTorsion T) ℤ → BoundarySequence.SequenceOperator ⟨Eᵢ i, B', W, X, incl, proj⟩),
      CyclicPatchedModules.IsSplit incl proj ∧ (∀ l, (opi l).E = Zᵢ i (ArtinAllFields.Zeta.bdLetter (κ i) (C.D.lev T i.2) (χ' i) (la l i))) ∧
      (good i → ∃ Φ : Maps r ⟨Eᵢ i, B', W, X, incl, proj⟩, Φ.Core p (.span {(p : 𝔯.R i.1)}) (deg C.D.K * n : ℕ) (Zᵢ i fun a => (χ' i a⁻¹ : 𝔯.R i.1))
        (fun b => Zᵢ i (ℓ b i)) opi .univ) := by
    intro i
    by_cases hg : good i
    · obtain ⟨B', W, X, incl, proj, Φ, op, hc, hop⟩ := st i r q _ _ _ _ hg (hχcl i)
      refine ⟨B', W, X, incl, proj, fun l => op ⟨la l i, hlacl l i⟩, hc.split, fun l => hop _, fun _ => ⟨Φ, ?_⟩⟩
      exact { hc with op_aug := fun ν => hc.op_aug _, op_capB := fun ν => hc.op_capB _, op_i₀ := fun ν _ => hc.op_i₀ _ trivial, op_capX := fun ν _ => hc.op_capX _ trivial }
    · open ZeroObject in
      have z : ∀ k, Limits.IsZero ((0 : CyclicPatchedModules.Cx (𝔯.R i.1)).X k) := fun k => (HomologicalComplex.eval _ _ k).map_isZero (Limits.isZero_zero _)
      open ZeroObject in
      refine ⟨0, 0, 0, 0, 0, fun l => ⟨Zᵢ i _, 0, 0, 0, by simp, by simp⟩, ⟨by simp, fun k => ⟨0, 0, (z k).eq_of_src _ _, (z k).eq_of_src _ _, (z k).eq_of_src _ _⟩⟩, fun l => rfl, fun h => absurd h hg⟩
  choose B₁ W₁ X₁ incl proj opi hsp hopE hcore using stage
  let Y : ∀ i : StageIndex₂, BoundarySequence (𝔯.R i.1) := fun i => ⟨Eᵢ i, B₁ i, W₁ i, X₁ i, incl i, proj i⟩
  let c : Unit → ∀ i : StageIndex₂, 𝔯.R i.1 := fun _ i => if good i then (p : 𝔯.R i.1) else 1
  obtain ⟨Φ, hΦ⟩ := core_pi (Y := Y) (c := c) (g := ((deg C.D.K * n : ℕ) : ℤ)) (own := Set.univ) (r := r) (p := p)
      (Z := fun i => Zᵢ i fun a => (χ' i a⁻¹ : 𝔯.R i.1)) (dZ := fun b i => Zᵢ i (ℓ b i))
      (op := fun l i => opi i l) hsp (fun i hc => by
        by_cases hg : good i
        · obtain ⟨Φ, h⟩ := hcore i hg
          have e : Ideal.span (Set.range fun a => c a i) = Ideal.span {(p : 𝔯.R i.1)} := by simp [c, hg]
          exact ⟨Φ, e ▸ h⟩
        · exact absurd (if_neg hg) (hc ()))
  let G := (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).F
  have hx : ∀ a : StageRingProduct 𝔯.R, (∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), a i = 0) → (f.comp 𝔯.x) a = 0 := fun a h => by
    rw [RingHom.comp_apply, isLim_ae 𝔯.lim h, map_zero]
  have hcast : ∀ k : ℕ, (f.comp 𝔯.x) (fun i : StageIndex₂ => (k : 𝔯.R i.1)) = (k : A) := fun k => by
    show (f.comp 𝔯.x) ((k : ℕ) : StageRingProduct 𝔯.R) = _
    exact map_natCast _ _
  have hp : (f.comp 𝔯.x) (fun i : StageIndex₂ => (p : 𝔯.R i.1)) = 0 := (hcast p).trans ch
  have hc0 : f (𝔯.x (c ())) = 0 := by
    have : (f.comp 𝔯.x) (c () - fun i : StageIndex₂ => (p : 𝔯.R i.1)) = 0 := hx _ (hgood.mono fun i hi => by simp [c, hi])
    rw [map_sub, sub_eq_zero, hp] at this
    exact this
  have hle' : Ideal.span (Set.range c) ≤ (⊥ : Ideal A).comap (f.comp 𝔯.x) := by
    rw [Ideal.span_le]; rintro _ ⟨⟨⟩, rfl⟩; simpa using hc0
  have hmap := hΦ.map (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).smul hle'
  rw [← eZ _ _ hχap] at hmap
  refine ⟨r, _, _, _, (onComplexes G).map (BoundarySequence.pi Y).incl, (onComplexes G).map (BoundarySequence.pi Y).proj, Φ.map (f.comp 𝔯.x) G, _, _, hmap,
    fun l => (congrArg (fun u => (onComplexes G).map (ArtinAllFields.OperatorCalculus.piMap u)) (funext (hopE · l))).trans (eZ _ _ (hlaap l)).symm, ?_⟩
  · intro η
    obtain ⟨cη, hcη⟩ := hglob η
    obtain ⟨lη, hlηcl, hlηae, hlηap⟩ := approx_eta C m ψs χ' hχcl hχap η cη hcη (hba.mono fun k h => h.cls)
    refine ⟨fun a => ((cη a).val : A), ?_⟩
    rw [eZ _ _ hlηap]
    have comb : ∀ i : StageIndex₂, ∃ h : Eᵢ i ⟶ Eᵢ i, good i →
        Zᵢ i (fun z => (((∑ a, cη a * (ψs i.2 a z).toAdd : ZMod p)).val : 𝔯.R i.1) * (χ' i z⁻¹ : 𝔯.R i.1)) =
          ∑ a, ((cη a).val : 𝔯.R i.1) • Zᵢ i (ℓ a i) + (p : 𝔯.R i.1) • h := by
      intro i
      by_cases hg : good i
      · obtain ⟨h, hh⟩ := cb i r cη (ψs i.2) hg.cls (χ' i) (hχcl i)
        exact ⟨h, fun _ => hh⟩
      · exact ⟨0, fun h => absurd h hg⟩
    choose H hH using comb
    have ev : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), Zᵢ i (lη i) = ∑ a, ((cη a).val : 𝔯.R i.1) • Zᵢ i (ℓ a i) + (p : 𝔯.R i.1) • H i :=
      (hlηae.and hgood).mono fun i h => by rw [h.1]; exact hH i h.2
    have key : (onComplexes G).map (ArtinAllFields.OperatorCalculus.piMap fun i => Zᵢ i (lη i)) = ∑ a, ((cη a).val : A) • (onComplexes G).map (ArtinAllFields.OperatorCalculus.piMap fun i => Zᵢ i (ℓ a i)) := by
      rw [map_piMap_congr_of_eventually (f.comp 𝔯.x) hx _ _ ev, map_piMap_add, map_piMap_sum, map_piMap_smul (f.comp 𝔯.x) (fun i : StageIndex₂ => (p : 𝔯.R i.1)) H, hp, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_piMap_smul (f.comp 𝔯.x) (fun i : StageIndex₂ => ((cη a).val : 𝔯.R i.1)) (fun i => Zᵢ i (ℓ a i)), hcast]
    exact key.symm

attribute [local irreducible] Ctx.katz Oper.nat Oper.zeta Num.chr Num.lev chains torRel in
theorem exists_core (pos : n ≠ 0) (ch : (p : A) = 0) {y : Datum n (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) {T : F.Lev} (m : IsDeepModulus C.S T) (ψ : ClassGroupModTorsion T →* StageRingProduct 𝔯.R) (small : ∀ g i, ¬ IsUnit (ψ g i - 1))
    {χ : F.G →* 𝔯.Λˣ} (hχ : ∀ g, χ g = 𝔯.x (ψ (toG T g))) {V} (hV : C.IsBasic 𝔫 V) :
    ∃ (r : ℕ) (B' W X : CyclicPatchedModules.Cx A) (i : B' ⟶ W) (π : W ⟶ X) (Φ : Maps r ⟨(C.low f B y.δ).obj V, _, _, _, i, π⟩) (dZ : _) (op : LocallyConstant (ClassGroupModTorsion T) ℤ → _),
      Φ.Core p ⊥ (deg C.D.K * n : ℕ) (C.katzLetterEndomorphism f B y.δ V (derivativeLetter T χ 1)) dZ op .univ ∧ (∀ l, (op l).E = C.katzLetterEndomorphism f B y.δ V fun g => (l g : 𝔯.Λ)) ∧
      ∀ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), ∃ c : Fin (r + 1) → A, ∑ a, c a • dZ a = C.katzLetterEndomorphism f B y.δ V (derivativeLetter T χ fun g => (η (toG T g)).toAdd) := by
  have : NeZero n := ⟨pos⟩
  choose κ hκ using fun i : StageIndex₂ => exists_kroneckerClass_baseChange (p := p) (R := 𝔯.R i.1) (IsSt.nil (p := p)) (C.D.kr C.th i.2)
  have hδ : ∀ i : StageIndex₂, IsChar p (C.D.lev C.S i.2) (C.D.stageCharacter₂ ⟨y.δ, 0, 0⟩ i) := isChar_stageCharacters C ok
  have hle : ∀ k, C.D.lev C.S k ⊆ C.D.lev T k := lev_mono C.D m.le
  exact core_gen C f ch m ψ small hχ κ hκ (fun i => (lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨y.δ, 0, 0⟩ i)).obj (V i))
    (fun i la => ((Oper.zeta C.D.X (C.D.lev C.S i.2) (C.D.lev T i.2) (ArtinAllFields.Zeta.kernel (κ i) n n) la).nat _ _).app (V i)) ((C.low f B y.δ).obj V) (C.katzLetterEndomorphism f B y.δ V) rfl
    (fun _ _ h => heq_of_eq (low_zetaOperator_eq C f B y.δ V m.le κ hκ h)) (fun i _ _ _ _ _ _ _ ba cl => stage_core C.D.X 𝔫 pos (κ i) (C.D.isLev T i.2) (hle i.2) (hδ i) ba cl (hV i))
    fun i _ => zeta_comb C.D.X (C.D.isLev T i.2) (hle i.2) (IsSt.nil (p := p)) (κ i) _ ∅ (V i)

end ArtinAllFieldsProofs.ClassFunctionLimit
