import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.RamifiedComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SelfDualTwist
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open scoped Classical Matrix UnitaryBaseChange
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)

theorem hy : UnitaryBaseChange.DefiniteUnitaryForms₃.Hy := ⟨UnitaryBaseChange.abstract_ascent, UnitaryBaseChange.abstract_descent, UnitaryBaseChange.inp BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ TotallyRealModularity.ConjugateSelfDualTwist.gl,
  UnitaryBaseChange.hp' BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ TotallyRealModularity.ConjugateSelfDualTwist.gl RankinSelbergTheory.Main.ms RankinSelbergTheory.Main.h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ TotallyRealModularity.ConjugateSelfDualTwist.gl), UnitaryBaseChange.gd', UnitaryBaseChange.ida,
  UnitaryBaseChange.count UnitaryBaseChange.soft, UnitaryBaseChange.landB, UnitaryBaseChange.exf⟩

section main
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {n : ℕ} {S : Finset (AutomorphyLiftingStatement.Pl k)} {A : UnitaryTraceComparison.Arch (2 * n + 1) (E := k) B}

theorem open_iInf {G : Type} [Group G] [TopologicalSpace G] (T : Finset (AutomorphyLiftingStatement.Pl k)) (X : AutomorphyLiftingStatement.Pl k → Subgroup G)
    (h : ∀ u ∈ T, IsOpen (X u : Set G)) : IsOpen ((⨅ u ∈ T, X u : Subgroup G) : Set G) := by
  rw [Subgroup.coe_iInf]
  simp_rw [Subgroup.coe_iInf]
  exact isOpen_biInter_finset h

theorem main (F : Frame (2 * n + 1) B (UnitaryLift.cA k) S) (l : UnitaryBaseChange.HighestWeightDatum A) (hU : UnitaryLift.Unr k) (hn : 1 ≤ n)
    (hD : Datum B (2 * n + 1) (UnitaryLift.cA k) S)
    (hH : ∀ w, AutomorphyLiftingStatement.conjPlace k w = w → Hyp B (2 * n + 1) (UnitaryLift.cA k) w (F.K ⊓ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w))
    {d : ℕ} (Λ : FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) →* WeilDeligneTheory.Mat d ℂ) (hΛ : ∀ g, (∀ w ∈ S, prG (UnitaryLift.cA k) w g = 1) → Λ g = 1)
    (w₁ : AutomorphyLiftingStatement.Pl k) (h₁ : w₁ ∉ S) (m : ℕ) (θ : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ → ℂ)
    (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)) (σ : ∀ w : AutomorphyLiftingStatement.Pl k, Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w))
    (hs₁ : AutomorphyLiftingStatement.conjPlace k w₁ ≠ w₁) (hC : ArtinGalois.UnitaryFormCount.Cst F l π σ) :
    FiniteDimensional ℂ (Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π)) ∧
      Module.finrank ℂ (Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π)) ≤
        d * ((2 * n + 1) * d) ^ S.card * ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) := by
  have H : FrameFacts F := F.facts
  have hc := hC.1
  have hinv : ∀ g, ∀ f ∈ π, act UnitaryBaseChange.t1 g f ∈ π := hc.2.2.1
  have irr : UnitaryBaseChange.IsIrreducibleSubrepresentation (RightTranslationRepresentation₃ π hinv) ⊤ := UnitaryBaseChange.GenEigenspaceDimension.irr_top (M := (M0 l.κ : Rp (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k)))) (N := π) hc.2
  have hR : SymplecticTransfer.Irred (RightTranslationRepresentation₃ π hinv).π := irred_of irr
  have hSs : ∀ w ∈ S, AutomorphyLiftingStatement.conjPlace k w ≠ w := fun w hw => (hD.spl w hw).1
  have hSc : ∀ w ∈ S, AutomorphyLiftingStatement.conjPlace k w ∈ S := fun w hw => (hD.spl w hw).2
  have c1S : AutomorphyLiftingStatement.conjPlace k w₁ ∉ S := fun h => h₁ (by have := hSc _ h; rwa [AutomorphyLiftingStatement.cPl_cPl] at this)
  have Λ1 : ∀ g ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w₁, Λ g = 1 := fun g hg =>
    hΛ g fun w hw => mem_Gv'.1 hg w (fun e => h₁ (e ▸ hw)) (fun e => c1S (e ▸ hw))
  have good : ∀ w (hw : w ∉ S) (h : AutomorphyLiftingStatement.conjPlace k w ≠ w), (σ w).Good := fun w hw h => (hC.2.2.1 w hw h).1
  have adm : ∀ w (hw : w ∉ S) (h : AutomorphyLiftingStatement.conjPlace k w ≠ w), SymplecticTransfer.Admis (σ w).π := fun w hw h =>
    (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 k (2 * n + 1) w (by omega) (σ w) (good w hw h)).1
  have sch : ∀ w, w ∉ S → AutomorphyLiftingStatement.conjPlace k w ≠ w → IsSchurIrreducible (σ w) := fun w hw h =>
    UnitaryBaseChange.GenEigenspaceDimension.schur_of_admissible_irreducible (adm w hw h) (good w hw h).2
  obtain ⟨Eθ, hEθ⟩ : ∃ E : Submodule ℂ (σ w₁).Y,
      E = Submodule.span ℂ {y | ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, (σ w₁).π g y = θ g • y} := ⟨_, rfl⟩
  have hmlt : ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) = Module.finrank ℂ Eθ := by rw [hEθ]; rfl
  have upE : ∀ φ (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) v, (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π hinv).Y) ∈
      up (RightTranslationRepresentation₃ π hinv) ((io H w₁ hs₁).comp (eψ F h₁).toMonoidHom) Eθ := fun φ hφ v => by
    rw [hEθ]
    exact up_E H hinv irr h₁ hs₁ (σ w₁) (hC.2.2.1 w₁ h₁ hs₁) (sch w₁ h₁ hs₁)
      (UnitaryBaseChange.GenEigenspaceDimension.fd_of (adm w₁ h₁ hs₁) SymplecticTransfer.integralGLSubgroup_open) Λ Λ1 m θ hφ v
  have triv0 : ∀ V : Submodule ℂ (RightTranslationRepresentation₃ π hinv).Y, V = ⊥ → (∀ φ (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) v,
      (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π hinv).Y) ∈ V) →
      FiniteDimensional ℂ (Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π)) ∧
        Module.finrank ℂ (Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π)) ≤
          d * ((2 * n + 1) * d) ^ S.card * ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) := fun V hV h => by
    have z : ∀ φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π, φ = 0 := fun φ hφ => LinearMap.ext fun v => by
      have := h φ hφ v
      rw [hV] at this
      exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this)
    have e : Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) = ⊥ := Submodule.span_eq_bot.2 z
    rw [e]
    exact ⟨inferInstance, by simp⟩
  by_cases hE0 : Eθ = ⊥
  · refine triv0 ⊥ rfl fun φ hφ v => ?_
    have h := upE φ hφ v
    rw [hE0] at h
    exact (up_le (X := ⊥) fun _ _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) h
  obtain ⟨y₀, hy₀, y0⟩ := (Submodule.ne_bot_iff _).1 hE0
  have setE : ∀ y ∈ Eθ, ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, (σ w₁).π g y = θ g • y := fun y hy => by
    rw [hEθ] at hy
    refine Submodule.span_induction (p := fun y _ => ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, (σ w₁).π g y = θ g • y)
      (fun x hx => hx) (fun g _ => by simp) (fun a b _ _ ha hb g hg => by rw [map_add, ha g hg, hb g hg, smul_add])
      (fun c a _ ha g hg => by rw [map_smul, ha g hg, smul_comm]) hy
  have θ1 : ∀ g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, (σ w₁).π g y₀ = y₀ → θ g = 1 := fun g hg e => by
    have h := setE y₀ hy₀ g hg
    rw [e] at h
    by_contra hne
    have : (θ g - 1) • y₀ = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    exact y0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
  have θ1' : θ 1 = 1 := θ1 1 (one_mem _) (by simp)
  let Jv₁ : Subgroup (AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁) :=
    SymplecticTransfer.IntegralGLSubgroup w₁ (Fin (2 * n + 1)) ⊓ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m ⊓ vectorStabilizer₃ (σ w₁) y₀
  have oJ : IsOpen (Jv₁ : Set (AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁)) :=
    (SymplecticTransfer.integralGLSubgroup_open.inter ((UnitaryTraceFormula.os0 k w₁ (2 * n + 1)).2.2.2.2.2.1 m).1).inter ((good w₁ h₁ hs₁).1 y₀)
  have hJθ : ∀ g ∈ Jv₁, g ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m ∧ θ g = 1 := fun g hg => ⟨hg.1.2, θ1 g hg.1.2 hg.2⟩
  have hEJ : Eθ ≤ UnitaryBaseChange.fx (σ w₁) Jv₁ := fun y hy => mem_fx_iff₂.2 fun g hg => by
    rw [setE y hy g (hJθ g hg).1, (hJθ g hg).2, one_smul]
  have exS : ∀ w, ∃ (d' : ℕ) (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d' ℂ) (j : (Fin d' → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)),
      (∀ y, j y ∈ π) ∧ (w ∈ S → SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧ j ≠ 0 ∧
        ∀ g ∈ LocalUnitarySubgroup₂ B (UnitaryLift.cA k) w, ∀ y, j (r (prG (UnitaryLift.cA k) w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j y)) := fun w => by
    by_cases hw : w ∈ S
    · obtain ⟨-, d', r, ir, -, j, j0, jπ, jh⟩ := hC.2.2.2 w hw
      exact ⟨d', r, j, jπ, fun _ => ⟨ir, j0, jh⟩⟩
    · exact ⟨0, 1, 0, fun _ => zero_mem _, fun h => (hw h).elim⟩
  choose dS rS jS jSπ hSd using exS
  let Sf : Finset (AutomorphyLiftingStatement.Pl k) := S.filter fun p => rep w₁ p = p
  let T₁ : Finset (AutomorphyLiftingStatement.Pl k) := insert w₁ Sf
  let Q : ∀ u : AutomorphyLiftingStatement.Pl k, Subgroup (LocalAlgebraAt B u)ˣ := fun u =>
    if h : u = w₁ then cast (congrArg (fun u : AutomorphyLiftingStatement.Pl k => Subgroup (LocalAlgebraAt B u)ˣ) h.symm)
      (Jv₁.comap (eψ F h₁).symm.toMonoidHom)
    else if u ∈ S then MaximalOrderUnits₂ F u ⊓ kerS (rS u) else ⊤
  have hQ₁ : Q w₁ = Jv₁.comap (eψ F h₁).symm.toMonoidHom := by
    show (if h : w₁ = w₁ then _ else _) = _
    rw [dif_pos rfl]
    rfl
  have hQS : ∀ w ∈ S, Q w = MaximalOrderUnits₂ F w ⊓ kerS (rS w) := fun w hw => by
    show (if h : w = w₁ then _ else _) = _
    rw [dif_neg (fun e : w = w₁ => h₁ (e ▸ hw)), if_pos hw]
  have hT₁ : ∀ u, u ∈ T₁ ↔ u = w₁ ∨ (u ∈ S ∧ rep w₁ u = u) := fun u => by
    simp only [T₁, Sf, Finset.mem_insert, Finset.mem_filter]
  obtain ⟨F', Z, M, i, MH, I, mm, s, P⟩ := UnitaryBaseChange.DefiniteUnitaryForms₃.pack hy A hU hn hD (UnitaryBaseChange.DefiniteUnitaryForms₃.archWeightOf l hD.central hD.dim)
  have rz := UnitaryBaseChange.DefiniteUnitaryForms₃.isFormRealisation_of_injective P.af.1 P.af.2.2
  have hr : π ≤ LinearMap.range (UnitaryBaseChange.DefiniteUnitaryForms₃.phiOf M i) := (UnitaryBaseChange.DefiniteUnitaryForms₃.algebraicAutomorphicForms_eq_range l P.af) ▸ hc.1
  have irrM := UnitaryBaseChange.DefiniteUnitaryForms₃.irreducible_comap_of_isFormRealisation rz hr hc.2
  have lI := ((UnitaryBaseChange.loc UnitaryBaseChange.soft k n B (UnitaryBaseChange.DefiniteUnitaryForms₃.arcOf A hD.central hD.dim) Z hU hn).1 M _ P.hm irrM).2
  have exI : ∀ w : AutomorphyLiftingStatement.Pl k, ∃ σ' : Rp (UnitaryLift.LocalOddUnitary n (UnitaryLift.orb w)), ∀ hcw : AutomorphyLiftingStatement.conjPlace k w = w,
      UnitaryBaseChange.IsInertLocalComponent Z M (π.comap (UnitaryBaseChange.DefiniteUnitaryForms₃.phiOf M i)) (UnitaryBaseChange.AdelicMatching.orb_inert hcw) σ' ∧ SymplecticTransfer.Admis σ'.π := fun w => by
    by_cases hcw : AutomorphyLiftingStatement.conjPlace k w = w
    · obtain ⟨σ', h1, h2⟩ := (lI (UnitaryLift.orb w) (UnitaryBaseChange.AdelicMatching.orb_inert hcw)).1
      exact ⟨σ', fun _ => ⟨h1, h2⟩⟩
    · exact ⟨⟨ℂ, 1⟩, fun h => (hcw h).elim⟩
  choose σI hσI using exI
  have hz : ∀ w (hcw : AutomorphyLiftingStatement.conjPlace k w = w), Hyp B (2 * n + 1) (UnitaryLift.cA k) w (UnitaryBaseChange.DefiniteUnitaryForms₃.FrameHyperspecialSubgroup Z (UnitaryBaseChange.AdelicMatching.orb_inert hcw)) :=
    fun w hcw => by
      have := UnitaryBaseChange.DefiniteUnitaryForms₃.hyperspecial_frameHyperspecialSubgroup P.fz (UnitaryBaseChange.AdelicMatching.orb_inert hcw)
      rwa [UnitaryBaseChange.DefiniteUnitaryForms₃.chosenPlaceAbove_orbit hcw] at this
  have finI := fun w (hcw : AutomorphyLiftingStatement.conjPlace k w = w) => fin_in Z hcw H hU hn (hH w hcw) (hz w hcw) (σI w)
    (hσI w hcw).1.1 (hσI w hcw).1.2.1 (hσI w hcw).2
  obtain ⟨f₀, hf₀, f0⟩ := (Submodule.ne_bot_iff _).1 hc.2.1
  let D : Dat F l.κ π :=
    { hinv := hinv, w₁ := w₁, h₁ := h₁, hs₁ := hs₁, hSs := hSs, T₁ := T₁, Q := Q, hT₁ := hT₁, σ := σ,
      hσ := hC.2.2.1, schurSplit := sch, fdσ := fun w hw h J hJ => UnitaryBaseChange.GenEigenspaceDimension.fd_of (adm w hw h) hJ, Jv₁ := Jv₁,
      levelLeIntegral := fun g hg => hg.1.1, isOpenLevel := oJ, hQ₁ := hQ₁, dS := dS, rS := rS,
      riS := fun w hw => ((hSd w) hw).1.2, jS := jS, jS0 := fun w hw => ((hSd w) hw).2.1, jSπ := jSπ,
      jSh := fun w hw => ((hSd w) hw).2.2, hQS := hQS, Z := Z, M := M, Φ := UnitaryBaseChange.DefiniteUnitaryForms₃.phiOf M i, rz := rz,
      σI := σI, hlI := fun w hcw => (hσI w hcw).1,
      schurInert := fun w hcw => UnitaryBaseChange.GenEigenspaceDimension.schur_of_admissible_irreducible (hσI w hcw).2 (hσI w hcw).1.2.1, fdI := fun w hcw => (finI w hcw).1,
      v₀ := ⟨f₀, hf₀⟩, h0 := fun e => f0 (congrArg Subtype.val e) }
  have fixJ : ∀ φ (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) v,
      (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π hinv).Y) ∈ UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) := fun φ hφ v =>
    D.apply_mem_fixed_level_of_mem_homU H irr hSc Λ hΛ m θ hJθ hφ v
  have openJ : IsOpen (Jof F T₁ Q : Set (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k))) := by
    refine H.K_open.inter (open_iInf T₁ (fun u => (Q u).comap (prG (UnitaryLift.cA k) u)) fun u hu => ?_)
    rcases (hT₁ u).1 hu with rfl | ⟨huS, -⟩
    · have e : ((Q u).comap (prG (UnitaryLift.cA k) u) : Set (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k))) =
          splitPlaceProjection (UnitaryLift.cA k) (F.ψ u h₁) ⁻¹' (Jv₁ : Set (AutomorphicComparison.GLv (Fin (2 * n + 1)) u)) := by
        ext g
        simp only [Subgroup.coe_comap, Set.mem_preimage, SetLike.mem_coe, hQ₁, Subgroup.mem_comap]
        have : (eψ F h₁).symm.toMonoidHom (prG (UnitaryLift.cA k) u g) = splitPlaceProjection (UnitaryLift.cA k) (F.ψ u h₁) g := by
          ext : 1; simp [eψ, splitPlaceProjection]
        rw [this]
      rw [e]
      exact (H.continuous_splitMatrixComponent (F.ψ u h₁)).isOpen_preimage _ oJ
    · rw [hQS u huS, Subgroup.comap_inf, Subgroup.coe_inf]
      refine IsOpen.inter ?_ ?_
      · have o1 : IsOpen (MaximalOrderUnits₂ F u : Set (LocalAlgebraAt B u)ˣ) :=
          ((F.opn u).preimage Units.continuous_val).inter ((F.opn u).preimage Units.continuous_coe_inv)
        exact o1.preimage (H.projectionContinuous₂ u)
      · exact ((hSd u huS).1.1).preimage (H.projectionContinuous₂ u)
  have posB : 0 < Module.finrank k B := by rw [hD.dim]; positivity
  haveI fdJ : FiniteDimensional ℂ (UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q)) := finiteDimensional_rightTranslation l hc _ openJ posB
  by_cases hJ0 : UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) = ⊥
  · exact triv0 _ hJ0 fixJ
  by_cases hz : ∀ φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π, ∀ v, φ v = 0
  · exact triv0 ⊥ rfl fun φ hφ v => (Submodule.mem_bot ℂ).2 (Subtype.ext (hz φ hφ v))
  push_neg at hz
  obtain ⟨φ₀, hφ₀, v₀, hv₀⟩ := hz
  have cnt := D.countV H hR irr hJ0 Eθ hEJ (fun p hcp => (finI p hcp).2)
  let V : Submodule ℂ (RightTranslationRepresentation₃ π hinv).Y :=
    UnitaryBaseChange.fx (RightTranslationRepresentation₃ π hinv) (Jof F T₁ Q) ⊓ up (RightTranslationRepresentation₃ π hinv) ((io H w₁ hs₁).comp (eψ F h₁).toMonoidHom) Eθ
  have cntV : Module.finrank ℂ V = Module.finrank ℂ Eθ * ∏ p ∈ Sf, dS p := cnt
  have hVm : ∀ φ (hφ : φ ∈ ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) v, (⟨φ v, hφ.1 v⟩ : (RightTranslationRepresentation₃ π hinv).Y) ∈ V :=
    fun φ hφ v => ⟨fixJ φ hφ v, upE φ hφ v⟩
  let V' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ) := V.map π.subtype
  have fV : Module.finrank ℂ V' = Module.finrank ℂ V :=
    (Submodule.equivMapOfInjective π.subtype Subtype.val_injective V).finrank_eq.symm
  haveI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_left : V ≤ _)
  haveI : FiniteDimensional ℂ V' := Module.Finite.map V _
  let Wd : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B (UnitaryLift.cA k) → l.κ → ℂ)) :=
    { carrier := {φ | ∀ v, φ v ∈ V'}
      add_mem' := fun ha hb v => V'.add_mem (ha v) (hb v)
      zero_mem' := fun v => V'.zero_mem
      smul_mem' := fun c _ ha v => V'.smul_mem c (ha v) }
  have hsp : Submodule.span ℂ (ArtinGalois.UnitaryFormCount.LevelEquivariantHom F l Λ h₁ m θ π) ≤ Wd :=
    Submodule.span_le.2 fun φ hφ v => ⟨⟨φ v, hφ.1 v⟩, hVm φ hφ v, rfl⟩
  obtain ⟨fd, fr⟩ := fr_hom d V' _ fun φ h => hsp h
  refine ⟨fd, fr.trans ?_⟩
  rw [fV, cntV, hmlt]
  have Nf := DefiniteUnitaryGroup.reducedNormStatement_holds (2 * n + 1) k B (by omega) hD.central hD.dim
  have dle : ∀ p ∈ Sf, dS p ≤ (2 * n + 1) * d := fun p hp => by
    have hp' := Finset.mem_filter.1 hp
    exact D.ramified_dim_le H irr Nf c1S Λ m θ θ1' hφ₀ hv₀ hp'.1 hp'.2
  have P1 : ∏ p ∈ Sf, dS p ≤ ((2 * n + 1) * d) ^ Sf.card := Finset.prod_le_pow_card _ _ _ dle
  by_cases hd : d = 0
  · subst hd; simp
  have P2 : ((2 * n + 1) * d) ^ Sf.card ≤ ((2 * n + 1) * d) ^ S.card :=
    Nat.pow_le_pow_right (by positivity) (Finset.card_filter_le _ _)
  calc d * (Module.finrank ℂ Eθ * ∏ p ∈ Sf, dS p) ≤ d * (Module.finrank ℂ Eθ * ((2 * n + 1) * d) ^ S.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (P1.trans P2))
    _ = d * ((2 * n + 1) * d) ^ S.card * Module.finrank ℂ Eθ := by ring

end main
end ArtinGaloisProofs.UnitaryFormDimension
