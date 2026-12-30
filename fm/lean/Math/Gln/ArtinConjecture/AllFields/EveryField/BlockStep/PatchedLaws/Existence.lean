import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedLaws.Patching
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsAtStage
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Letters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.StageComparison
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.SplitKernel
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory _root_.ArtinAllFields.Cx Sh ArtinAllFieldsProofs.StageLimitDictionary
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) {𝔯 : Rings p W} (f : 𝔯.Λ →+* A) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)
attribute [local irreducible] Ctx.katz Oper.nat Oper.zeta Num.chr Num.lev chains torRel

theorem low_eq [NeZero n] (δ) {T : F.Lev} (le : C.S ≤ T) {l : ClassGroupModTorsion T → 𝔯.Λ} {la la' : ∀ i : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i.1} (h : C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) la) (e : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, la i = la' i) :
    C.lowOp f B δ (C.D.katz n C.S (C.D.kr C.th) T la') = C.lowOp f B δ (C.katz 𝔯 n l) := by
  rw [(C.same_katz le h).lowOp]
  exact patchedMap_congr ((factorsThroughGerm_of_isLim 𝔯.lim).comp f) (e.mono fun i e => by simp only [Num.katz, e])

set_option maxHeartbeats 800000 in
theorem laws (pos : n ≠ 0) {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1) {χ} (hχ : χ = lastChr (y.map 𝔯.x))
    {𝔟 : Ideal A} (ch : (p : A) ∈ 𝔟) (glob : ∀ a ∈ C.S.U, f (𝔯.x (y.δ (.last n) a)) - 1 ∈ 𝔟) {a} (ha : a ∈ C.S.U₀) (ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ) :
    ∃ (r : ℕ) (u : Fin r → C.S.U) (a₀ : Fin r) (φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (C.patchedBoundarySequence f B y V).B (C.patchedBoundarySequence f B y V).E), u a₀ = a ∧
      (∀ V, IsKos (deg C.D.K * n : ℕ) (fun b => f (𝔯.x (y.δ (.last n) (u b))) - 1) (φ V)) ∧
      (∀ V V' (e : V ⟶ V') J i j v, φ V' J i j ((((C.edge f B y).map e).f i).hom v) = (((C.low f B (Fin.init y.δ)).map e).f j).hom (φ V J i j v)) ∧
      ∀ V, C.IsBasic 𝔫 V → ∃ (Φ : Maps r (C.patchedBoundarySequence f B y V)) (dZ b : _) (op : DeepModulusLetter C.S 𝔯.Λ → _),
        Φ.Laws p 𝔟 (deg C.D.K * n : ℕ) (C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ 1)) dZ op {ν | ν.T = C.S} {ν | ν.Polar χ} b (φ V) ∧
        dZ 0 = C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ F.σ) ∧ dZ a₀.succ = C.katzLetterEndomorphism f B _ V (derivativeLetter C.S χ (C.S.kummerClass a)) ∧
        ∀ ν, (op ν).E = C.katzLetterEndomorphism f B _ V (C.bd 𝔯 χ ν.l) ∧ (op ν).W = (C.highOp f B y _ (C.katz 𝔯 _ ν.l)).app V := by
  subst hχ
  have := NeZero.mk pos
  obtain ⟨q, q₀, r, u, a₀, s, uS, τ, ψ, χ, hu, hs, lim, ⟨_, apZ, evZ⟩, ⟨_, ap₀, ev₀⟩, ⟨_, apa, eva⟩, apT, apP, good⟩ := dict C 𝔫 pos ok tors ha ind
  have := NeZero.mk q₀
  obtain ⟨b, st⟩ := stage_laws (q := q) (r := r) C.D.X 𝔫 pos s
  choose κ hκ using fun i : StageIndex₂ => exists_kroneckerClass_stageRing (X := C.D.X) (R := 𝔯.R i.1) (𝔯.st i.1).nil (C.D.kr C.th i.2)
  replace hκ (i N) : Zeta.kernel (κ i) N N = StageRingComparison.ker N (𝔯.R i.1) (C.D.kr C.th i.2) := funext₂ (hκ i N N)
  have ex (ν : DeepModulusLetter C.S 𝔯.Λ) : ∃ la, C.D.Approx 𝔯.x (ν.l ∘ ClassGroupModTorsion.mk ν.T) la ∧ ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ν.Polar (lastChr (y.map 𝔯.x)) →
      Zeta.RankOneChains.IsPolar p (C.D.lev C.S i.2) fun z => Ideal.Quotient.mk (.span (.range (gens C y uS i))) (la i z * χ i z) := by
    by_cases h : ν.Polar (lastChr (y.map 𝔯.x))
    exacts [(apP ν h).imp fun _ a => ⟨a.1, a.2.mono fun _ a _ => a⟩, (C.D.exists_approx 𝔯.lim (ν.letter.comp (ClassGroupModTorsion.mk ν.T))).imp fun _ a => ⟨a, .of_forall fun _ => h.elim⟩]
  choose la ap po using ex
  have ht (b) : f.comp 𝔯.x (gens C y uS · (some b)) = f (𝔯.x (y.δ (.last n) (u b))) - 1 := by rw [RingHom.comp_apply, lim b, map_sub, map_one]
  have L : Fn.Laws ⟨C.low f B (Fin.init y.δ), _, _, _, C.incl f B y, C.proj f B y⟩ (C.IsBasic 𝔫) p 𝔟 (deg C.D.K * n : ℕ) (fun b => f (𝔯.x (y.δ (.last n) (u b))) - 1)
      (C.lowOp f B _ (C.D.katz n C.S (C.D.kr C.th) C.S fun i z => χ i z⁻¹)) (fun a => C.lowOp f B _ (C.D.katz n C.S (C.D.kr C.th) C.S fun i z => (ψ i a z).toAdd.val * χ i z⁻¹))
      (fun ν : DeepModulusLetter C.S 𝔯.Λ => C.lowOp f B _ (C.D.katz n C.S (C.D.kr C.th) ν.T fun i => Zeta.bdLetter (κ i) (C.D.lev ν.T i.2) (χ i) (la ν i)))
      (fun ν => C.highOp f B y .univ (C.D.katz _ C.S (C.D.kr C.th) ν.T (la ν))) {ν | ν.T = C.S} {ν | ν.Polar (lastChr (y.map 𝔯.x))} b := by
    refine laws_patched (E := fun i : StageIndex₂ => lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨Fin.init y.δ, 0, 0⟩ i)) ((factorsThroughGerm_of_isLim 𝔯.lim).comp f)
      (fun i => kerι (highChainRestriction C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i))) (fun i => highChainRestriction C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)) (fun i => 𝔫.IsBasic (C.D.lev C.S i.2)) p 𝔟 _ (gens C y uS) some _ _ _
      (κ := fun i => StageLetter p (𝔯.R i.1) (C.D.lev C.S i.2))
      (fun i ν => (Oper.zeta C.D.X _ ν.T (StageRingComparison.ker n _ (C.D.kr C.th i.2)) (Zeta.bdLetter (κ i) ν.T (χ i) ν.la)).nat _ _)
      (fun i ν => (Oper.zeta C.D.X _ ν.T (StageRingComparison.ker (n + 1) _ (C.D.kr C.th i.2)) ν.la).nat _ _) (fun i => {ν | ν.T = C.D.lev C.S i.2})
      (fun i => {ν | ν.T = C.D.lev C.S i.2 ∧ Zeta.RankOneChains.IsPolar p (C.D.lev C.S i.2) fun z => Ideal.Quotient.mk (.span (.range (gens C y uS i))) (ν.la z * χ i z)}) _ _ b
      (fun (ν : DeepModulusLetter C.S 𝔯.Λ) i => ⟨C.D.lev ν.T i.2, la ν i, C.D.isLev _ _, C.D.lev_mono _ ν.mdl.le _, (ap ν).cls i⟩)
      (fun i V h => split_stage C.D.X _ 𝔫 _ V h (C.D.isChar ok i)) ?_ ht
      (fun ν => (po ν).mono fun i h => ⟨congrArg (C.D.lev · i.2), fun k => ⟨congrArg (C.D.lev · i.2) k.1, h k⟩⟩) (good.mono fun i h => ?_)
    · rintro (_ | b)
      exacts [(map_natCast (f.comp 𝔯.x) p).symm ▸ ch, ht b ▸ glob _ (u b).2]
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    have := st (𝔯.R i.1) (κ i) (C.D.lev C.S i.2) (C.D.stageCharacter₂ y i) (χ i) (uS i) (τ i) (ψ i) (.span (.range (gens C y uS i))) h₁ (hs i) h₂ h₃ h₄ h₅ h₆ h₇ (Ideal.subset_span ⟨none, rfl⟩) h₈
    rw [hκ, hκ] at this
    exact this
  have := L.out hu a₀ (low_eq C f _ le_rfl apZ evZ) (low_eq C f _ le_rfl ap₀ ev₀) (low_eq C f _ le_rfl apa eva)
    (fun ν => low_eq C f _ ν.mdl.le (C.approx_bd ν.mdl.le ν.letter (ap ν) (apT ν.T ν.mdl).1 (apT ν.T ν.mdl).2.1 κ (hκ · 1)) (.of_forall fun _ => rfl))
    fun ν => ((C.same_katz ν.mdl.le (ap ν)).highOp f B y _).symm
  exact ⟨r, u, a₀, this⟩

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
