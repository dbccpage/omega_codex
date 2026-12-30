import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowersAtInfinity
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.SolubleClosureModels
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
namespace SolubleClosureModels
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (ofUnitaryCusp)
def TemperedTensorProductClause (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ π π' : UC K, RamanujanSelberg.IsTemperedAlmostEverywhere₄ π → ∃ S : RamanujanSelberg.IsobaricMultiset K, RamanujanSelberg.rkS S = π.1.1 * π'.1.1 ∧ RamanujanSelberg.IsUnitaryIsobaric S ∧
    (∀ w, RamanujanSelberg.sph π w → RamanujanSelberg.sph π' w → RamanujanSelberg.HasIsobaricSatake S w ((RamanujanSelberg.sat π w).bind fun z => (RamanujanSelberg.sat π' w).map (z * ·))) ∧
    ∀ τ, RamanujanSelberg.isobaricInfChar S τ = (RamanujanSelberg.inf π τ).bind fun z => (RamanujanSelberg.inf π' τ).map (z + ·)
theorem tensorT_of {K : Type} [Field K] [NumberField K] (T : AutomorphicTransferInputs) (H : TemperedTensorProductClause K) : TensorProductWithTemperedFactor K := by
  intro f f' ht
  obtain ⟨π, n1, hs, hi, -, -⟩ := T.dn K f
  obtain ⟨π', n2, hs', hi', -, -⟩ := T.dn K f'
  obtain ⟨S, r0, u1, u2, u3⟩ := H π π' (RamanujanSelberg.TemperedAlmostEverywhereComparison.isTemperedAlmostEverywhere_of_form hs ht)
  obtain ⟨S', r, u, s, i⟩ := T.isobaricSumRealization₂ T.up K S
  refine ⟨S', r.trans (r0.trans (by rw [n1, n2])), u u1, fun w a a' ha ha' => ?_, fun τ l l' hl hl' => ?_⟩
  · obtain ⟨p, e⟩ := hs w a ha
    obtain ⟨p', e'⟩ := hs' w a' ha'
    have := u2 w p p'
    rw [e, e'] at this
    exact s _ _ this
  · have e := u3 τ
    rw [hi τ l hl, hi' τ l' hl'] at e
    rw [← e]; exact i τ
theorem rw_tr {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) (T : AutomorphicTransferInputs) (H : TemperedTensorProductClause k) : TemperedTensorProductClause K := by
  obtain ⟨plK, hK, fw, bw⟩ := RamanujanSelberg.RamificationInertiaTransport.tr2 T.tr σ
  intro π π' ht
  obtain ⟨a, da⟩ := fw π
  obtain ⟨a', da'⟩ := fw π'
  have tae : RamanujanSelberg.IsTemperedAlmostEverywhere₄ a := (plK.symm.injective.tendsto_cofinite.eventually ht).mono fun w hw => by
    obtain ⟨w, rfl⟩ := plK.surjective w
    simp only [Equiv.symm_apply_apply] at hw
    exact ⟨(da.hsph w).2 hw.1, by rw [da.hsat w hw.1]; exact hw.2⟩
  obtain ⟨S, r, u1, u2, u3⟩ := H a a' tae
  choose U hU using bw
  have rkl := T.rkl T.up
  have τ₀ : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hn : ∀ x : UC k, (U x).1.1 = x.1.1 := fun x => by
    rw [← ((rkl K).1 (U x)).1 τ₀, ← (hU x).hinf τ₀, ((rkl k).1 x).1]
  have hn' : ∀ {y : UC K} {x : UC k}, RamanujanSelberg.RamificationInertiaTransport.Dat σ plK y x → x.1.1 = y.1.1 := fun {y x} d => by
    rw [← ((rkl K).1 y).1 τ₀, ← d.hinf τ₀, ((rkl k).1 x).1]
  have sat' : ∀ w (p : RamanujanSelberg.sph π w) (p' : RamanujanSelberg.sph π' w),
      ((RamanujanSelberg.sat a (plK w)).bind fun z => (RamanujanSelberg.sat a' (plK w)).map (z * ·)) =
        (RamanujanSelberg.sat π w).bind fun z => (RamanujanSelberg.sat π' w).map (z * ·) := fun w p p' => by
    rw [da.hsat w p, da'.hsat w p']
  refine ⟨RamanujanSelberg.RamificationInertiaTransport.tS U S, ?_, RamanujanSelberg.RamificationInertiaTransport.isUnitaryIsobaric_transport U u1, fun w p p' => ?_, fun τ => ?_⟩
  · have : RamanujanSelberg.rkS (RamanujanSelberg.RamificationInertiaTransport.tS U S) = RamanujanSelberg.rkS S := by
      simp only [RamanujanSelberg.rkS, RamanujanSelberg.RamificationInertiaTransport.tS, Multiset.map_map, Function.comp_def, hn]
    rw [this, r, hn' da, hn' da']
  · have h3 := u2 (plK w) ((da.hsph w).2 p) ((da'.hsph w).2 p')
    rw [sat' w p p'] at h3
    exact RamanujanSelberg.RamificationInertiaTransport.hasIsobaricSatake_transport σ plK hK U hU h3
  · rw [RamanujanSelberg.RamificationInertiaTransport.isobaricInfChar_transport σ plK U hU, u3, da.hinf, da'.hinf]
section
variable {K : Fld} [NumberField K]
theorem rw_fld (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (hA : TemperedAtSphericalPlaces₂) (hx : WXt) (hi : InfCharTensorAdmissible) (adm : Adm K) (pw : TPw K) : TemperedTensorProductClause K := by
  intro π π' ht
  have uX : AutomorphicTensorProduct.Unit {ofUnitaryCusp π} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π
  have uZ : AutomorphicTensorProduct.Unit {ofUnitaryCusp π'} := TotallyRealFunctoriality.unitary_singleton_unitaryCusp π'
  have tX := E3.temperedAE_ofUnitaryCusp ht
  obtain ⟨B, uB, W⟩ := pw {ofUnitaryCusp π} {ofUnitaryCusp π'} uX uZ tX
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S, rS, hU, hS⟩ := c5 B
  obtain ⟨h1, h2, h3⟩ := E3.tensor_of_tempered_ae I hA hx hi adm uX uZ tX W
  obtain ⟨u1, u2⟩ := hU h1
  have rkl := T.rkl T.up K
  have hrk : RamanujanSelberg.rkS S = π.1.1 * π'.1.1 := by
    have : Infinite (AutomorphicTensorProduct.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨w, s, s'⟩ := (((rkl.1 π).2.2).and (rkl.1 π').2.2).exists
    obtain ⟨b1, b2⟩ := h2 w (isobaric_spherical_singleton_iff.2 s) (isobaric_spherical_singleton_iff.2 s')
    rw [← (rkl.2 S).2 _ _ (hS w b1), b2, E3.card_tens, isobaric_satake_singleton, isobaric_satake_singleton]
    exact congrArg₂ (· * ·) ((rkl.1 π).2.1 w s) ((rkl.1 π').2.1 w s')
  refine ⟨S, hrk, u1, fun w p p' => ?_, fun τ => ?_⟩
  · obtain ⟨b1, b2⟩ := h2 w (isobaric_spherical_singleton_iff.2 p) (isobaric_spherical_singleton_iff.2 p')
    have := hS w b1
    rw [b2, isobaric_satake_singleton, isobaric_satake_singleton] at this
    exact this
  · rw [u2, h3, E3.infChar_singleton_ofUnitaryCusp, E3.infChar_singleton_ofUnitaryCusp]
theorem r4_fld (I : AutomorphicTensorProduct.In) (T : AutomorphicTransferInputs) (hp : PlaceDictionary₃) (h4 : C4g) (core : UnitaryConverseTheorem.SolubleBaseChangeInduction.Core) (hi : InfCharTensorAdmissible) (adm : Adm K) (pw : TPw K) : RamanujanSelberg.R4 K := by
  intro π0 h k
  obtain ⟨⟨n, f⟩, hn, u⟩ := π0
  obtain rfl : n = 2 := h
  have uP : (cf f two_pos).f.Unitary := u
  have hT : ∀ v, (f.loc v).Sph → CMBaseChange.Tp {cf f two_pos} v := fun v s => by
    obtain ⟨F', L, _, tr, le₁, le₂, sol⟩ := adm
    have := tr
    exact AlmostEverywhereTempered.tempered_of_spherical_of_halfIntegral_exponents I uP (isobaric_spherical_singleton_iff.2 s) ((core F' K L le₁ le₂ sol (cf f two_pos) uP (by show 2 ≤ 5; omega)).2 v)
  obtain ⟨S, S0, S1, hS⟩ := h4 K f pw u hT
  obtain ⟨-, -, -, -, c5⟩ := hp K K le_rfl fun _ => rfl
  obtain ⟨S', -, hU', hSat⟩ := c5 (S k)
  obtain ⟨u1, u2⟩ := hU' (hS k).1
  refine ⟨S', u1, fun v α β s e => ?_, fun τ s t e => ?_⟩
  · obtain ⟨b1, b2⟩ := (hS k).2.2 v α β s e
    have := hSat v b1
    rw [b2] at this
    exact this
  · rw [u2, E3.sym_inf I hi (T.rkl) T.up adm pw u hT S S0 S1 hS τ e k]
    rfl
end
end SolubleClosureModels
end SolubleTowers
end
end
section
open NumberField Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem N.nonNormal (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hF : TwF) (hE : N.WeakTransferSolubleClosure) (hR : N.StrongArtinAdmissible) (hW : WXa) (hx : WXt)
    (hA : TemperedAtSphericalPlaces₂) (hi : InfCharTensorAdmissible) (h4 : C4g) (core : UnitaryConverseTheorem.SolubleBaseChangeInduction.Core) (hB : ContragredientTransport) (h0 : ArtinInfinityTypeOfMatching) : NonNormal := by
  intro K _ _ ha
  obtain ⟨k, k', _, _, _, s, σ, hle, inc, hc, -, hAd, -, -⟩ := m K K
  have adm := hAd ha
  have pw : TPw k := (hE k k' hle adm (SolubleClosureModels.solC s σ hle inc hc (SolubleClosureModels.self_closure K))).1
  refine ⟨fun K' _ _ _ H => SolubleClosureModels.c16 T I m hP hE hW ha H, SolubleClosureModels.tensorT_of T (SolubleClosureModels.rw_tr s T (SolubleClosureModels.rw_fld I T hP hA hx hi adm pw)),
    (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.1 ((T.transportAlongFieldIso₂ T.tr k K s).2.2.2 (SolubleClosureModels.r4_fld I T hP h4 core hi adm pw)), ?_⟩
  refine hB K k s (fun n r => Sol r) _ (fun N ρ θ Φ r hΦ hr hs => ?_) (fun n r hf hi' hs => ?_)
  · have : Group.IsSolvable ρ.range := hs
    exact E5.sol_quot r.ker (ρ.rangeRestrict.comp Φ.toMonoidHom) fun g => by
      rw [MonoidHom.mem_ker, E5.ker_iff ρ Φ r hr g]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · obtain ⟨π, hπ⟩ := hR k n r adm hf hi' hs
    exact ⟨π, hπ, h0 k n r _ hf hπ (.inl ⟨adm, hs⟩)⟩
end SolubleTowers
end
end
