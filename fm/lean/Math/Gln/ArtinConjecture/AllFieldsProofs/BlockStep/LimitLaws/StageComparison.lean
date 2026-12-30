import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsAtStage
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.Statement
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.Reciprocity
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitCore.StageComparison
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.UnitBasis
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.StageCharacters
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.PolarLetters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.Cx (part princ IsClassFn IsChar)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]

def gens (C : Ctx F W) {𝔯 : Rings p W} (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) {r : ℕ} (uS : StageIndex₂ → Fin (r + 1) → C.D.Kˣ) (i : StageIndex₂) :
    Option (Fin r) → 𝔯.R i.1
  | none => (p : 𝔯.R i.1)
  | some b => ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) (princ (uS i b.succ))) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) - 1

theorem isTotallyComplex_of_isPrimitiveRoot_odd {K : Type} [Field K] [NumberField K] {ζ : K} {m : ℕ} (odd : Odd m) (ne : m ≠ 1)
    (hζ : IsPrimitiveRoot ζ m) : NumberField.IsTotallyComplex K := by
  refine ⟨fun w => ?_⟩
  rw [← NumberField.InfinitePlace.not_isReal_iff_isComplex]
  intro hw
  have h := hζ.map_of_injective (f := w.embedding_of_isReal hw) (RingHom.injective _)
  have e : (w.embedding_of_isReal hw) ζ = 1 := odd.strictMono_pow.injective (by rw [h.pow_eq_one, one_pow])
  rw [e] at h
  exact ne (h.unique IsPrimitiveRoot.one)

theorem exists_isCocycle_of_isPrimitiveRoot (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) {q : ℕ} (hq : ∃ e, q = p ^ (e + 1)) {σ : C.D.K}
    (hσ : IsPrimitiveRoot σ q) (m : ℕ) (ζ : C.D.K) (hζ : IsPrimitiveRoot ζ p) :
    ∃ k, Meta.IsCocycle (q := q) C.D.X (C.D.lev C.S m) (up B) ζ k := by
  have hp : p.Prime := Fact.out
  have hζ' : IsPrimitiveRoot (ζ : C.D.fld) p := hζ
  have : NumberField.IsTotallyComplex C.D.fld := isTotallyComplex_of_isPrimitiveRoot_odd (hp.odd_of_ne_two C.D.X.odd) hp.one_lt.ne' hζ'
  refine Meta.exists_cocycle (Meta.recip C.D.fld) C.D.X (C.D.isLev C.S m) hq hσ hζ (up B) 𝔫.wild fun v h => ?_
  obtain ⟨-, -, h2⟩ := h
  have := B.le v
  simp only at h2
  omega

theorem span_range_ne_top_of_pow_prime_pow_eq_one {R : Type} [CommRing R] [IsLocalRing R] (hpm : (p : R) ∈ IsLocalRing.maximalIdeal R) {ι : Type}
    (g : Option ι → R) (h0 : g none = p) (hs : ∀ b, ∃ (c : Rˣ) (e : ℕ), c ^ p ^ e = 1 ∧ g (some b) = c - 1) :
    Ideal.span (Set.range g) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.span_le.2 ?_)
  rintro _ ⟨o, rfl⟩
  cases o with
  | none => rw [h0]; exact hpm
  | some b =>
    obtain ⟨c, e, hc, hg⟩ := hs b
    rw [SetLike.mem_coe, hg, ← IsLocalRing.residue_eq_zero_iff]
    have hk : ((p : ℕ) : IsLocalRing.ResidueField R) = 0 := by
      rw [← map_natCast (IsLocalRing.residue R), IsLocalRing.residue_eq_zero_iff]; exact hpm
    have : CharP (IsLocalRing.ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hk
    have : (IsLocalRing.residue R ((c : R) - 1)) ^ p ^ e = 0 := by
      rw [map_sub, map_one, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, hc, Units.val_one, map_one, one_pow, sub_self]
    exact (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 this

theorem sum_pi_single_one_mul {r : ℕ} (j : Fin (r + 1)) (f : Fin (r + 1) → ZMod p) :
    ∑ a, (Pi.single j (1 : ZMod p) : Fin (r + 1) → ZMod p) a * f a = f j := by
  simp [Pi.single_apply]

theorem isDeepModulus_refl (S : F.Lev) : IsDeepModulus S S := ⟨⟨le_rfl, fun _ h h' => (h' h).elim⟩, fun _ h h' => (h' h).elim⟩

theorem dict (C : Ctx F W) {𝔯 : Rings p W} {B : Blk n M C.D.K} (𝔫 : NeatLevel p B) (pos : n ≠ 0)
    {y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S} (ok : y.Ok) (tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1)
    {a : C.S.H} (ha : a ∈ C.S.U₀) (ind : ∀ c : ZMod p, C.S.kummerClass a ≠ c • F.σ) :
    ∃ (q : ℕ) (_ : q ≠ 0) (r : ℕ) (u : Fin r → C.S.U) (a₀ : Fin r) (s : ℕ) (uS : StageIndex₂ → Fin (r + 1) → C.D.Kˣ)
      (τS : StageIndex₂ → Fin (r + 1) → ArtinAllFields.Zeta.Chr q C.D.K) (ψS : StageIndex₂ → Fin (r + 1) → ArtinAllFields.Zeta.Chr p C.D.K)
      (χS : ∀ i : StageIndex₂, (ArtinSoluble.Z.K.Af C.D.K)ˣ →* (𝔯.R i.1)ˣ),
      u a₀ = a ∧
      (∀ i : StageIndex₂, (C.D.lev C.S i.2).ncard ≤ s) ∧
      (∀ b : Fin r, 𝔯.x (fun i => gens C y uS i (some b)) = 𝔯.x (y.δ (.last n) (u b) : StageRingProduct 𝔯.R) - 1) ∧
      (∃ la, C.D.Approx 𝔯.x (derivativeLetter C.S (lastChr (y.map 𝔯.x)) 1 ∘ ClassGroupModTorsion.mk C.S) la ∧
        ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i = fun z => ((χS i z⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) ∧
      (∃ la, C.D.Approx 𝔯.x (derivativeLetter C.S (lastChr (y.map 𝔯.x)) F.σ ∘ ClassGroupModTorsion.mk C.S) la ∧
        ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i = fun z => ((ψS i 0 z).toAdd.val : 𝔯.R i.1) * ((χS i z⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) ∧
      (∃ la, C.D.Approx 𝔯.x (derivativeLetter C.S (lastChr (y.map 𝔯.x)) (C.S.kummerClass a) ∘ ClassGroupModTorsion.mk C.S) la ∧
        ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), la i = fun z => ((ψS i a₀.succ z).toAdd.val : 𝔯.R i.1) * ((χS i z⁻¹ : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) ∧
      (∀ T : F.Lev, IsDeepModulus C.S T →
        IsLetter (fun g : ClassGroupModTorsion T => ((lastChr (y.map 𝔯.x) g.out : 𝔯.Λˣ) : 𝔯.Λ)) ∧
        C.D.Approx 𝔯.x (fun g : T.LevelClassGroup => ((lastChr (y.map 𝔯.x) (ClassGroupModTorsion.mk T g).out : 𝔯.Λˣ) : 𝔯.Λ))
          (fun i z => ((χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1)) ∧
        ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ArtinAllFields.Cx.IsLev p (C.D.lev T i.2) ∧ C.D.lev C.S i.2 ⊆ C.D.lev T i.2) ∧
      (∀ ν : DeepModulusLetter C.S 𝔯.Λ, ν.Polar (lastChr (y.map 𝔯.x)) → ∃ la, C.D.Approx 𝔯.x (ν.l ∘ ClassGroupModTorsion.mk ν.T) la ∧
        ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ArtinAllFields.Zeta.RankOneChains.IsPolar p (C.D.lev C.S i.2) fun z =>
          Ideal.Quotient.mk (Ideal.span (Set.range (gens C y uS i))) (la i z * ((χS i z : (𝔯.R i.1)ˣ) : 𝔯.R i.1))) ∧
      ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂),
        IsChar p (C.D.lev C.S i.2) (C.D.stageCharacter₂ y i) ∧
        ArtinAllFields.Zeta.IsBasis (C.D.lev C.S i.2) (uS i) 0 (τS i) (ψS i) ∧
        IsClassFn (C.D.lev C.S i.2) (χS i) ∧
        (∀ ζ : C.D.K, IsPrimitiveRoot ζ p → ∃ k, Meta.IsCocycle (q := q) C.D.X (C.D.lev C.S i.2) (up B) ζ k) ∧
        (∃ e, C.D.stageCharacter₂ y i (.last n) ^ p ^ e = 1 ∧ χS i ^ p ^ e = 1) ∧
        C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) (princ (uS i 0))) = 1 ∧
        Ideal.span (Set.range (gens C y uS i)) ≠ ⊤ ∧
        ∀ z, ((C.D.stageCharacter₂ y i (.last n) (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) -
          ((χS i (part (C.D.lev C.S i.2) z) : (𝔯.R i.1)ˣ) : 𝔯.R i.1) ∈ Ideal.span (Set.range (gens C y uS i)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨D⟩ := nonempty_stageUnitBasis C pos ok tors ha ind
  obtain ⟨X⟩ := nonempty_stageCharacters C pos ok tors ha D
  have polarization_condition := exists_polar_stage_approximants C pos ok tors ha D X
  have hg : ∀ {r : ℕ} (uS : StageIndex₂ → Fin (r + 1) → C.D.Kˣ), gens C y uS = stageIdealGenerators C y uS := fun uS =>
    funext fun i => funext fun o => by cases o <;> rfl
  have ψcl : ∀ᶠ k in (ArtinSoluble.NatHyperfilter : Filter ℕ), ∀ b, IsClassFn (C.D.lev C.S k) (D.ψs k b) := D.basis.mono fun k h => h.cls
  obtain ⟨laσ, -, evσ, apσ⟩ := ArtinAllFieldsProofs.ClassFunctionLimit.approx_eta C (isDeepModulus_refl C.S) D.ψs X.χS X.cls X.inv D.ησ (Pi.single 0 1)
    (fun b => (D.kummerSigma b).mono fun k h => by rw [sum_pi_single_one_mul]; exact h) ψcl
  obtain ⟨laa, -, eva, apa⟩ := ArtinAllFieldsProofs.ClassFunctionLimit.approx_eta C (isDeepModulus_refl C.S) D.ψs X.χS X.cls X.inv D.ηa (Pi.single D.a₀.succ 1)
    (fun b => (D.kummerSucc b).mono fun k h => by rw [sum_pi_single_one_mul]; exact h) ψcl
  rw [show (fun g => (D.ησ (toG C.S g)).toAdd) = F.σ from funext D.hησ] at apσ
  rw [show (fun g => (D.ηa (toG C.S g)).toAdd) = C.S.kummerClass a from funext D.hηa] at apa
  obtain ⟨k₀, hk₀⟩ := D.basis.exists
  obtain ⟨σ, hσ⟩ := D.root
  have basisUU : ∀ᶠ i in (StageUltrafilter₃ : Filter StageIndex₂), ArtinAllFields.Zeta.IsBasis (C.D.lev C.S i.2) (D.us i.2) 0 (D.τs i.2) (D.ψs i.2) :=
    ArtinAllFields.Pat.eventually_stageUltrafilter_iff.2 (.of_forall fun _ => D.basis)
  refine ⟨D.q, D.q_ne, D.r, D.u, D.a₀, C.S.primes.card, fun i => D.us i.2, fun i => D.τs i.2, fun i => D.ψs i.2, X.χS, D.ua,
    fun i => (Set.ncard_image_le C.S.primes.finite_toSet).trans (Set.ncard_coe_finset _).le,
    fun b => by rw [hg]; exact D.gens b,
    ⟨_, X.inv, .of_forall fun _ => rfl⟩,
    ⟨laσ, apσ, evσ.mono fun i h => h.trans (funext fun z => by rw [sum_pi_single_one_mul])⟩,
    ⟨laa, apa, eva.mono fun i h => h.trans (funext fun z => by rw [sum_pi_single_one_mul])⟩,
    fun T m => ⟨(X.mdl T m).1, (X.mdl T m).2, .of_forall fun i => ⟨C.D.isLev T i.2, C.D.lev_mono C.S m.toDeepLE.le i.2⟩⟩,
    fun ν hν => by rw [hg]; exact polarization_condition ν hν, ?_⟩
  filter_upwards [basisUU, X.ord, D.root1, X.cong] with i hb ho hr hc
  have : IsLocalRing (𝔯.R i.1) := (𝔯.st i.1).isLocal
  refine ⟨C.D.isChar ok i, hb, X.cls i, fun ζ hζ => exists_isCocycle_of_isPrimitiveRoot C 𝔫 hk₀.pow hσ i.2 ζ hζ, ho, hr, ?_, by rw [hg]; exact hc⟩
  obtain ⟨e, he, -⟩ := ho
  rw [hg]
  refine span_range_ne_top_of_pow_prime_pow_eq_one (@ArtinAllFieldsProofs.ClassFunctionLimit.LcChi.p_mem_max p (𝔯.R i.1) _ (𝔯.st i.1)) _ rfl fun b => ⟨_, e, ?_, rfl⟩
  rw [← MonoidHom.pow_apply, he, MonoidHom.one_apply]

end ArtinAllFieldsProofs.StageLimitDictionary
