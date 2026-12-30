import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.EtaleIsogeny
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.CharacterExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.FromShimuraVariety
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.ShimuraVarietyDatum
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E
def EExtE : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
  (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)), Hyp k E₀ B N C S → Const (RationalPoints B C) (tr1 _) π →
  MultOne C (tr1 _) π → Gen C N (tr1 _) π → ∀ (w₀ : Pl k) (ψ₀ : Spl B N w₀) (H₀ : ℂ[X]), SplitE E₀ w₀ →
  HasHeckePolynomialAt C (tr1 _) π ψ₀ H₀ → ∃ (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (ω : WeilDeligneTheory.IdeleGroup₄ k →* ℂˣ),
    ConstU P ∧ IsExt π P ∧ HasMultiplicityOneRegular P ∧ HasGenericSplitParameters N P ∧ ClassFieldsTheory.IsOpenKernelHeckeCharacter₃ ω ∧ (∃ m, 0 < m ∧ ∀ y, ω y ^ m = 1) ∧
    (∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C)) ∧ GoodAt E₀ K ψ₀ ∧
      P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥) ∧
    ∀ w (ψ : Spl B N w) (K : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) →
      IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K ψ → P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ → ClassFieldsTheory.UnrAt ω w ∧
      ∀ c (b : (w.adicCompletion k)ˣ), IsOppositeCentral E₀ w ((qw w : ℚ)⁻¹) c → WeilDeligneTheory.F.od b = 1 →
        ∀ y ∈ P, rt _ c y = ((ω (WeilDeligneTheory.F.atI w b) : ℂˣ) : ℂ) • y

open UnitarySimilitudeShimura.Ex in
theorem eExtE (hS : StSoft) : EExtE := by
  intro k E₀ _ _ B _ _ _ _ _ N _ C S π hH hc hm hg w₀ ψ₀ H₀ hs hp
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN := hH.odd
  have hB := hH.base
  have hF : ReducedNormProperties N k B := reducedNormStatement_holds N k B hn hH.dat.central hH.dat.dim
  have fdE : FiniteDimensional ℚ E₀ := FiniteDimensional.of_injective
    (IntermediateField.inclusion hB.le).toLinearMap (IntermediateField.inclusion hB.le).injective
  haveI : NumberField E₀ := { to_finiteDimensional := fdE }
  obtain ⟨-, -, hsplit, -, hK⟩ := hS k E₀ B N C S hH
  obtain ⟨a, hI, ha, hcw, hcomm⟩ := hsplit w₀ ψ₀ (HeckeEigenvectors.split_ne hs)
  obtain ⟨lam, hl1, hl2, ⟨V₀, hVo, hVc, hVl⟩, m, hm0, hlm⟩ := exists_lam hc
  obtain ⟨M, hM, hW⟩ := exists_M hVo hVl
  have hKo := lev_open hF hN hVo hM
  have hKc := lev_cpt hF hN hVo hVc hM
  obtain ⟨X, hX⟩ := (hK _ hKo hKc).1
  obtain ⟨χ, h1, h2, h3, h4, m', hm', h5⟩ := exists_chi hF hN hB hl2 hW w₀ hm0 hlm
    (fun b hb => (mem_lev.1 hb).2) hX
  have D : Dat hF hN π χ lam := ⟨hc, hl1, h1, fun u => conj_unit hm0 (hlm u), h2⟩
  obtain ⟨f, hf, f0, hKw, -⟩ := hp
  refine ⟨ExtendedFormSpace hF hN π χ, om hB χ, ConstU_Pm D hM h3, IsExt_Pm D, MultU_Pm D hm hVo hVc, regular_of_isExtension (IsExt_Pm D) hg,
    Hk_om hB hM h3 h2, ⟨m', hm', ideleCharacter_pow_eq_one hB h5⟩, ?_, ?_⟩
  · obtain ⟨K, a1, a2, a3, a4⟩ := good_lev D hM h3 h4 ψ₀ hI ha hcw hcomm hf f0 hKw
    exact ⟨K, a1, a2, a3, a4⟩
  · intro w ψ K hsw _ _ hG hne
    obtain ⟨y₀, ⟨⟨f₁, hf₁, rfl⟩, hfix⟩, y0⟩ := (Submodule.ne_bot_iff _).1 hne
    have hY : ∀ y ∈ OppositeSimilitudeUnits C E₀ w, χ y = 1 := fun y hy => by
      obtain ⟨b, hb, hcomp⟩ := hy
      have hmem : iZ (B := B) y ∈ K := hG.2.2 b _ hb ⟨_, coe_iZ y, hcomp⟩
      have e := Hk.mem_subgroupFixedVectors₂.1 hfix _ hmem
      obtain ⟨x, hx⟩ := Function.ne_iff.1 y0
      have e2 := congrFun e x
      rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₁] at e2
      refine Units.ext (mul_right_cancel₀ hx ?_)
      rw [e2, Units.val_one, one_mul]
    refine ⟨UnrAt_om hB hsw hM h3 hY, fun c b hcz hb y hy => ?_⟩
    obtain ⟨z, hz1, hz2⟩ := hcz
    obtain ⟨y₁, e1, rfl⟩ := exists_adelicCentre_of_val_eq_tmul_one hz1
    obtain ⟨f₂, hf₂, rfl⟩ := hy
    rw [← ideleCharacter_uniformizer hB hsw hM h3 hY (y₀ := y₁) (by rw [e1]; exact hz2) hb]
    funext x
    rw [rightTranslation_apply_eq, Yf_mul_iZ_eq_char_mul D hf₂]
    rfl

theorem galoisRepAtSplitPlaces_of_conjSelfDualOfFrobeniusPoly (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hA : StA) (hD : StD) (hCoh : HasCoh) (hSh : ShVarE)
    (hExt : EExtE) (hHk : EHk) (hEig : SphericalEigenvectorExists) (hSph : SphericalAlmostAllSplitPlaces) (hDual : ConjugatePlaceContragredient) (hGal : GaloisCharacterOfHeckeCharacter) (hSpl : ESplit)
    (hIso : IsoOfChebotarevBrauerNesbitt) (hCsd : ConjSelfDualOfFrobeniusPoly) : GaloisRepAtSplitPlaces := by
  intro k E₀ _ _ B _ _ _ _ _ N C S π l _ ι hb hu hodd h1 hd hc hmo hgen
  have : NeZero N := ⟨by omega⟩
  have hy : Hyp k E₀ B N C S := ⟨hb, hodd, h1, hd, hu⟩
  obtain ⟨I, T, hS1, hfull⟩ := hSh k E₀ B N C S hb hu hodd h1 hd
  have hfull' : T.Full E₀ := hfull
  obtain ⟨W, hW, hWc⟩ := hCoh l
  obtain ⟨Rs, hRs⟩ := hSph k E₀ B N C S π hy hc hmo hgen
  obtain ⟨s₀, hs₀⟩ := hd.ne
  obtain ⟨p₀, hp₀, hp₀s⟩ := ex_prime s₀
  set Rp := (finite_over (k := k) p₀ hp₀).toFinset
  have hRp : ∀ w, w ∉ Rp → (p₀ : 𝓞 k) ∉ w.asIdeal := fun w hw h => hw (by simpa [Rp] using h)
  have step : ∀ w (ψ : Spl B N w) H, SplitE E₀ w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ∃ (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (r : Rep N (Ol l)), T.sm K ∧ GoodAt E₀ K ψ ∧
        Nonempty (Model T E₀ K ψ) ∧ ConstU P ∧ IsExt π P ∧ P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ ∧ TwistedRepLocalProperties T E₀ ι K P r := by
    intro w ψ H hs hH
    obtain ⟨P, ω, cu, ext, mu, gu, hk, hfin, ⟨K₁, o1, c1, g1, f1⟩, hω⟩ :=
      hExt k E₀ B N C S π hy hc hmo hgen w ψ H hs hH
    obtain ⟨χ, art, ⟨m, hm0, hm⟩, ⟨L, fdL, hL⟩, ram⟩ := hGal k ω hk hfin
    obtain ⟨K, hKle, sK, gK, hM⟩ := hS1 w ψ K₁ hs o1 c1 g1
    have hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := fun e =>
      f1 (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti hKle _)))
    have hpk : Nonempty (Pack T E₀ l) := hA k E₀ B N C I T l W hW hWc ⟨K, sK⟩
    obtain ⟨r, gr⟩ := good hSoft hCr hD T ι hy hfull' hpk P cu mu gu ω hω χ art m hm0 hm fdL hL ram K sK hK
    exact ⟨K, P, r, sK, gK, hM, cu, ext, hK, gr⟩
  obtain ⟨w₀, hw₀R, hw₀s, hw₀p⟩ := hSpl k E₀ hb Rs {p₀} (by simpa using hp₀)
  obtain ⟨ψ₀, H₀, hH₀⟩ := hRs w₀ hw₀R hw₀s
  obtain ⟨K₀, P₀, r, sK₀, -, -, cu₀, ext₀, hK₀, gr₀⟩ :=
    step w₀ ψ₀ H₀ hw₀s hH₀
  have main : ∀ w (v : Over k w) (ψ : Spl B N w) H, SplitE E₀ w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ((l : Zb) ∉ v.P → HasFrobeniusCharpoly ι k v.P r H) ∧ ((l : Zb) ∈ v.P → CrisBox (N - 1) k v.P r) := by
    intro w v ψ H hs hH
    obtain ⟨K, P, r', sK, gK, ⟨M⟩, cu, ext, hK, gr⟩ := step w ψ H hs hH
    have iso := cmp hSoft hEig hHk hIso T ι π hy hc hmo hgen hfull' sK sK₀ cu cu₀ ext ext₀ hK hK₀ gr gr₀
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · have hsoft := hSoft k E₀ B N C S hy
      obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
      have oc := T.small_isOpen_isCompact K sK
      obtain ⟨y, α, hy1, hy2, he⟩ := hEig k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 gK hK
      have fr := (gr.2.2 w ψ M v hs gK).2 hl a y α ha hy1 hy2 he
      have hk := hHk k E₀ B N C S π hy hc hmo hgen
      rw [hk.1 w ψ _ _ hs (hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he) hH] at fr
      exact frobeniusCharpoly_of_iso iso fr
    · exact (hCr l k v.P N (N - 1) r' r gr.1 gr₀.1 ((gr.2.2 w ψ M v hs gK).1 hl)).1 gr₀.2.1 (tr_iso iso)
  refine ⟨r, gr₀.1, gr₀.2.1, ?_, main⟩
  refine hCsd k E₀ N l ι r hb gr₀.1 gr₀.2.1 ⟨Rs ∪ Rp, fun w hw hs => ?_⟩
  simp only [Finset.mem_union, not_or] at hw
  obtain ⟨ψ, H, hH⟩ := hRs w hw.1 hs
  have hp := hRp w hw.2
  obtain ⟨ψ', hH'⟩ := hDual k E₀ B N C S π hy hc hmo hgen w ψ H hs hH
  exact ⟨H, fun v hl => (main w v ψ H hs hH).1 hl,
    fun v hl => (main _ v ψ' _ (splitE_c hb.iq hs) hH').1 hl⟩


theorem eExtE' : EExtE := eExtE stSoft

theorem galoisRepAtSplitPlaces_of_shimura (hs : ShVarE) (hc : UnitarySimilitudeShimura.HasCoh) : GaloisRepAtSplitPlaces :=
  galoisRepAtSplitPlaces_of_conjSelfDualOfFrobeniusPoly stSoft crystallineSemisimplificationTwist_holds stA (stD stSoft stC (stB1 stSoft) ordinaryFixedPointsDefiniteComparison_holds parahoricToSphericalLevel' crystallineSemisimplificationTwist_holds) hc hs eExtE' eHk (eEig stSoft) eSph eDual
    eGal E.eSplit E.eIso (conjSelfDualOfFrobeniusPoly_of_EIso E.eIso)
end Crystallinity.ShimuraVarietyDatum
