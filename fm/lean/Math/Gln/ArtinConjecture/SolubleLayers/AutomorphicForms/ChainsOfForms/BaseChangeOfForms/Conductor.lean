import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.StepConductor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalComponents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ConductorEpsilon
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LevelConductor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.ArtinConductor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.CollectedStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.Families.Statements.LevelSets
noncomputable section
namespace ArtinSoluble.X.ZV.Fm
open NumberField IsDedekindDomain Filter ArtinGalois.Fam ArtinGaloisProofs.F8T_tower
open DworkFamily.St (Fld)
open LocalCorrespondence (lf WD)
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)
open ArtinGalois.Aut (Loc HasFiniteLocalParameter)
variable {K C : Fld} [NumberField K] [NumberField C] {n : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {φ : RamanujanSelberg.G K n → ℂ}

theorem compF : ArtinGalois.AutomorphicAnalyticInputs.LocalComponentsExistUnique₂ := by
  obtain ⟨l, l₂, -⟩ := ArtinGalois.EJ.jLent_holds
  exact A12.CompF.main A12.InAll_holds.loc.llc l (ArtinGalois.ComparisonReductions.finitePlaceComparisonOfLocalGlobal_holds l₂ l)

theorem mem_KL {x : LocalCorrespondence.LF} {g : x.G n} {I : Set x.K} {t} (m : t ∈ I) (h : ∀ i j, Valued.v ((g.val - 1) i j) < min 1 (Valued.v t)) : g ∈ F8B_lev.PrincipalCongruenceSet₃ n I := by
  simp only [lt_min_iff] at h
  have one (i j : Fin n) : Valued.v ((1 : Matrix _ _ x.K) i j) ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨fun i j => by simpa using Valued.v.map_add_le (h i j).1.le (one i j), fun i j => not_lt.1 fun lt => ?_, fun i j => ⟨t, m, (h i j).2.le⟩⟩
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k, mx⟩ := Finite.exists_max fun i => Valued.v (g⁻¹.val i j)
  replace lt := lt.trans_le (mx i)
  have : Valued.v ((1 - (g.val - 1) * g⁻¹.val) k j) < Valued.v (g⁻¹.val k j) := Valued.v.map_sub_lt ((one k j).trans_lt lt) <|
    Valued.v.map_sum_lt (zero_lt_one.trans lt).ne' fun l _ => (map_mul ..).trans_lt <|
      (mul_le_mul' le_rfl (mx l)).trans_lt (mul_lt_of_lt_one_left (zero_lt_one.trans lt) (h k l).1)
  rw [sub_mul, g.mul_inv, one_mul, sub_sub_cancel] at this
  exact this.false

variable (ε r) in
def ConductorExponentLe₂ (w : RamanujanSelberg.Pl K) (φ : RamanujanSelberg.G K n → ℂ) (c : ℕ) : Prop := ∀ V, HasFiniteLocalParameter r w φ V → weilDeligneArtinConductor ε V ≤ c

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (hn : 0 < n)
include L hn

theorem generic (h : IsAlmostSphericalCuspForm φ) (w) : ∃ σ, Loc w φ σ ∧ σ.Generic := ((compF a ε r L K ⟨n, hn, φ, h.1⟩ h.2).1 w).1

theorem le_of_fixed (hI : AutomorphicInputs) {w : RamanujanSelberg.Pl K} {I : Set (lf w).K} (lv : F8B_lev.LevSet I) : ∃ c, ∀ φ : RamanujanSelberg.G K n → ℂ, IsAlmostSphericalCuspForm φ →
    (∀ σ, Loc w φ σ → ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ F8B_lev.PrincipalCongruenceSet₃ n I, σ.π k y = y) → ConductorExponentLe₂ ε r w φ c := by
  have cs := AutomorphicRepMainTheorems.conductors.2.1
  obtain ⟨c, b⟩ := A12.CLevCond_holds A12.InAll_holds cs (A12.artinConductor_identification cs hI.llc) (by first | exact ArtinGalois.EJ.jLent_holds.1 | exact hI.llc) n
  obtain ⟨t, m, t0⟩ := lv.1
  obtain ⟨l, lt⟩ := WithZero.exists_exp_neg_natCast_lt (lt_min zero_lt_one ((Valuation.pos_iff Valued.v).2 t0)).ne'
  refine ⟨c * (l + 1), fun φ cu h V p => ?_⟩
  obtain ⟨σ, loc, gen⟩ := generic L hn cu w
  rw [A12.CondEps.artinConductor_eq_of_iso (((hI.smo K n φ hn cu).1 a ε r L w).2.1 _ _ p ⟨σ, loc, A12.CompF.iso_refl _⟩)]
  exact b a ε r L _ σ l gen <| (h σ loc).imp fun y h => ⟨h.1, fun g k => h.2 g <| mem_KL m fun i j =>
    ((k i j).trans (WithZero.exp_le_exp.2 (by omega))).trans_lt lt⟩

variable (cp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp)
include cp

theorem exists_fam (h : IsAlmostSphericalCuspForm φ) : ∃ X, ArtinGalois.Par.OfSum r (ArtinGalois.Par.single ⟨n, hn, φ, h.1⟩) X ∧ X.n = n ∧ ∀ w c, ConductorExponentLe₂ ε r w φ c ↔ weilDeligneArtinConductor ε (X.fin w) ≤ c := by
  obtain ⟨-, θ, o, -⟩ := (cp a ε r L K (ArtinGalois.Par.single ⟨n, hn, φ, h.1⟩) fun _ => h.2).1
  obtain ⟨X, o⟩ : ∃ X, ArtinGalois.Par.OfForm r ⟨n, hn, φ, h.1⟩ X := ⟨_, o (0 : Fin 1)⟩
  unfold ArtinGalois.Par.single
  refine ⟨X, ⟨fun _ => X, fun _ => o, fun v => ⟨by simp, fun _ => (1 : Matrix (Fin X.n) (Fin X.n) ℂ), by simp, fun _ => by simp [LocalCorrespondence.LF.nrm]⟩, by simp, by simp⟩, ?_⟩
  obtain ⟨m, _⟩ := X
  obtain ⟨rfl : n = m, e⟩ := (compF a ε r L K ⟨n, hn, φ, h.1⟩ h.2).2.2 _ o
  exact ⟨rfl, fun w c => ⟨fun h => h _ ((e w _).2 (A12.CompF.iso_refl _)), fun h V p => (A12.CondEps.artinConductor_eq_of_iso ((e w V).1 p)).trans_le h⟩⟩

theorem step [IsTotallyComplex K] {l : ℕ} (hl : l.Prime) (hc : ArtinGalois.Data.CycExt l K C) (w : RamanujanSelberg.Pl C) (c) :
    ∃ c', ∀ φ (φ' : RamanujanSelberg.G C n → ℂ), IsCuspidalBaseChange₃ φ φ' → ConductorExponentLe₂ ε r (pu hc.1 w) φ c → ConductorExponentLe₂ ε r w φ' c' := by
  let := alg hc.1
  obtain ⟨-, gal, deg⟩ := step_gal hc
  obtain ⟨b, h⟩ := ConductorStepBounds.StepCond_holds a ε r L K C ‹_› gal (by rwa [deg]) n w
  refine ⟨w.asIdeal.ramificationIdx (𝓞 K) * c + b, fun φ φ' bc le => ?_⟩
  obtain ⟨cu, cu'⟩ := cu_and_cu_of_baseChange bc
  obtain ⟨X, o, rk, e⟩ := exists_fam L hn cp cu
  obtain ⟨Y, o', -, e'⟩ := exists_fam L hn cp cu'
  have := h (ArtinGalois.Par.single ⟨n, hn, φ, cu.1⟩) (ArtinGalois.Par.single ⟨n, hn, φ', cu'.1⟩) X Y ⟨fun _ => rfl, fun _ => cu.2⟩ ⟨fun _ => rfl, fun _ => cu'.2⟩ (by
    filter_upwards [eventually_satake_pow_of_baseChange hc.1 bc, under_ae hc.1 cu.2] with w k ⟨s, h⟩ m _
    have e := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq ⟨n, hn, φ, cu.1⟩ (v := w.under (𝓞 K)) h
    have e' := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq ⟨n, hn, φ', cu'.1⟩ (k s h)
    unfold ArtinGalois.Par.single
    dsimp only at e e'
    simp [ArtinGalois.Pair.res, ArtinGalois.Pair.isobaricSumDatum, dg, ArtinGalois.Pair.cuspFormDatum, e, e', ArtinGalois.Pair.ps, pow_mul]) o o' rk
  have k := Nat.mul_le_mul_left (w.asIdeal.ramificationIdx (𝓞 K)) ((e (w.under (𝓞 K)) c).1 le)
  rw [← Nat.cast_mul] at this
  rw [e']; omega

theorem tower (hI : AutomorphicInputs) [IsTotallyComplex K] {C : Fld} (t : PrimeDegreeTower K C) (c) : ∀ [NumberField C] (w : RamanujanSelberg.Pl C),
    ∃ c', ∀ φ (φ' : RamanujanSelberg.G C n → ℂ), IsCuspidalBaseChange₃ φ φ' → ConductorExponentLe₂ ε r (pu t.le w) φ c → ConductorExponentLe₂ ε r w φ' c' := by
  induction t with
  | refl =>
    refine @fun _ w => ⟨c, fun φ φ' bc h V p => ?_⟩
    rw [(placeUnder_refl_and_residueDegree_refl w).1] at h
    exact h V (localParameter_of_sameSatakeAE ((sameSatakeAE_of_baseChange bc).mono fun _ h a => (h a).symm) bc.2.2.1 p)
  | @tail A C t s ih =>
    intro _ w
    have := numberField_of t.fd
    have := isTotallyComplex_of_le₉ t.le
    obtain ⟨l, hl, hc⟩ := s
    obtain ⟨c₁, h⟩ := ih (pu hc.1 w)
    refine (step L hn cp hl hc w c₁).imp fun c' k φ φ' bc le => ?_
    obtain ⟨ψ, b, b'⟩ := exists_baseChange_factorization hI.iso hI.js hl t hc hn bc
    exact k ψ φ' b' (h φ ψ b (by rwa [(pu_pu_and_dg_mul_dg t.le hc.1 w).1]))

end ArtinSoluble.X.ZV.Fm
