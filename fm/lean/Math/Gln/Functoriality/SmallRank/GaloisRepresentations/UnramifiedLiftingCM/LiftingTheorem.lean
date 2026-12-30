import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LiftingTheorem

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial Module PolarisedDeformation PolarisedDeformation.th1 Filter
open DerivedPatching DerivedPatching.LiftingTheoremHelpers

noncomputable section
namespace DerivedPatching.U.UnramifiedLiftingAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

omit [Fact l.Prime] in
theorem sum_le {T : Finset (Ideal Zb)} (e : T → ℕ) (d : Ideal Zb → ℕ) {m : ℕ}
    (he : ∀ P : T, e P ≤ 4 + if (l : Zb) ∈ P.1 then d P.1 else 0)
    (hc : ∑ P ∈ T.filter (fun P => (l : Zb) ∈ P), d P ≤ m) : ∑ v, e v ≤ 4 * T.card + m := by
  calc ∑ v, e v ≤ ∑ v : T, (4 + if (l : Zb) ∈ v.1 then d v.1 else 0) := Finset.sum_le_sum fun v _ => he v
    _ = ∑ P ∈ T, (4 + if (l : Zb) ∈ P then d P else 0) :=
      Finset.sum_coe_sort T fun P => 4 + if (l : Zb) ∈ P then d P else 0
    _ = 4 * T.card + ∑ P ∈ T.filter (fun P => (l : Zb) ∈ P), d P := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_filter]; simp [mul_comm]
    _ ≤ _ := by omega

section su
variable {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)} {D : Finset (TameTaylorWilesSystems.Pl F)}
  {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ : Ideal Zb → G} {ζ : (OE E)ˣ}
  {cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {a₀ : HeckePolynomialComparisonPlaces l F B U → OE E}

theorem weightZeroSetup_mem_of_prime_notMem (S : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) (hl : (l : Zb) ∉ P) : P ∈ U := by
  by_contra h
  exact ((S.cov P (S.residualCondition.reps.1 P hP)).2 ⟨h, hl⟩) P hP ⟨1, one_mem _, by simp⟩

theorem weightZeroSetup_localCondition (S : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) : LcP F P (τ P) R := by
  have m := S.residualCondition.reps.1 P hP
  unfold LcP; split_ifs with hl
  · exact S.tg.box P m hl
  · exact S.tg.uni P (weightZeroSetup_mem_of_prime_notMem S hP hl) _ (S.gen P hP hl).1

theorem weightZeroSetup_tame_place (S : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) {P : Ideal Zb} (hP : P ∈ T) (hl : (l : Zb) ∉ P) :
    loc F P ≤ Gal (cyc l) ∧ (∀ g ∈ loc F P, red R g = 1) ∧ TameTaylorWilesSystems.GeneratesProLInertia l F P (τ P) ∧ ζ ^ l = 1 ∧ ζ ≠ 1 := by
  have u := weightZeroSetup_mem_of_prime_notMem S hP hl
  exact ⟨(S.lv.q P u).trans (IntermediateField.fixingSubgroup_antitone
    (mk2.cyc_mono (dvd_pow_self l two_ne_zero))), S.tg.triv P u, S.gen P hP hl, S.zeta⟩

theorem c_one (hf : A1f) (S : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) {j : ℕ}
    (hj : 3 * finrank ℚ (kp F) < j) :
    Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j)) = 1 := by
  have := fin_lam S.residualCondition.fd 1
  have h := (hf l F (OE E) D 1 _ ϖ Y₀ (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j Fact.out S.bs
    (largeUnramifiedSplitPrime_mono (by norm_num) S.lrg) inferInstance ⟨1, tors_lam 1⟩).2 hj
  exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨0⟩⟩

end su

theorem _root_.DerivedPatching.U.A.unramifiedLifting_of_levelComparison (hAT : C.TowerPatching₂) (hI : C.IharaCompletedTensor) (hL : G.Loc) (hU : G.Univ) (hA : G.AdEx) (hW : G.GWc)
    (hf : A1f) (hZ : B.Zpt) (hP : A.Pts) (hLev : A.Lev) (hB : A.Bas) : A.Core := by
  obtain ⟨C₀, hC⟩ := hL
  refine ⟨C₀, ?_⟩
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ δ Y₀ u₀ u hLg S h2 hu₀ hO2 hAmp hu
  have residualCondition := S.residualCondition
  have fd := residualCondition.fd
  have hloc := fun P : T => hC l E F P.1 (red R) (τ P.1) ζ R hLg.lt hLg.unr inferInstance fd (residualCondition.reps.1 _ P.2)
    (S.large _ P.2) (over_mono inf_le_right residualCondition.ovr) ⟨rep_mono inf_le_right S.tg.rep, fun _ _ => rfl⟩
    (weightZeroSetup_localCondition S P.2) (weightZeroSetup_tame_place S P.2)
  choose Rv ρv I e hun hkd hirr hvan hia hle hpts hcut using hloc
  have cut : Cut F (red R) τ ζ ρv (fun k P => I P k) := fun P k A B σ j γ t f a b c d e' =>
    hcut P k A B σ j γ t f a b c d e'
  obtain ⟨⟨R₀, r₀, un⟩, -⟩ := hU l E F T (red R) 0 0 emptyPrimeFamily residualCondition (fun i => i.elim0) (fun i => i.elim0)
  obtain ⟨⟨Da⟩, hDa⟩ := hA l E F T (red R) residualCondition
  have gw := hW l (kp F) F Da.k _ _ Da.a Da.a' Da.B T ∅ (fun _ => 0) (hDa Da).1 ⟨by simp, by simp⟩
    (by simp) (by simp) (by simp) (by simp)
  have e0 : (fun P : Ideal Zb => Da.B ((fun _ => (0 : sl2 Da.k)) P)) = fun _ => 0 := by
    funext P; exact map_zero _
  rw [e0] at gw
  obtain ⟨-, gfin, -⟩ := gw
  obtain ⟨q, hq1, hq2⟩ : ∃ q, finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q ∧
    3 * finrank ℚ (kp F) ≤ q := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨g, hg⟩ : ∃ g, q = g + 3 * finrank ℚ (kp F) := ⟨q - 3 * finrank ℚ (kp F), by omega⟩
  obtain ⟨⟨Ri, f, x, cop⟩, -⟩ := PolarisedDeformation.C.cop l E T Rv g fd
  have iha := hI l E T Rv g Ri f x (fun k P => I P k) e fd cop (fun k v => hkd v k) hirr hvan hia
  have hsum := sum_le (l := l) e (PerfectRingCohomology.deg l F) hle S.card
  choose Pw φw hov hfr using fun w : HeckePolynomialComparisonPlaces l F B U => frob_ex (F := F) w.1
  obtain ⟨t, ht⟩ : ∃ t : HeckePolynomialComparisonPlaces l F B U → R₀.R, ∀ w, t w = (r₀ (φw w)⁻¹).val.trace := ⟨_, fun _ => rfl⟩
  obtain ⟨hDn, hJ⟩ := hB l E F B U D T R τ ζ cU ϖ a₀ δ R₀ r₀ Y₀ t S h2 un
    fun w => ⟨Pw w, φw w, hov w, hfr w, ht w⟩
  let 𝔞 : ℕ → ℕ → Set (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (OE E)) :=
    fun j r => Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j
  obtain ⟨j₀, hj₀⟩ := hO2
  obtain ⟨occ, z₀, hz₀⟩ := hZ l E R₀ _ t (δ + 1) j₀ 𝔞 u₀ fd hDn hu₀ (fun r => hJ j₀ r) hj₀
  have hz₀' : (fun w => z₀ (t w)) = u₀ := funext hz₀
  obtain ⟨z, γ, hz⟩ := hP l E F T R R₀ r₀ residualCondition S.tg.rep S.tg.det
    (fun P m o => S.tg.unr P m ((S.cov P m).1 o).1 ((S.cov P m).1 o).2) un
  have hzt : (fun w => z (t w)) = u := funext fun w => by
    rw [ht w]
    exact (th1.tr_pt hz (inv_mem (hfr w).1)).trans (hu w _ _ (hov w) (hfr w)).symm
  have hlev := fun N => hLev l E F B U D T R τ ζ cU ϖ a₀ q N g δ Rv ρv Ri f x R₀ r₀ (fun k P => I P k) Y₀ Da
    S h2 gfin hq1 hg.le hun cut cop un
  choose L Z hLZ using hlev
  have hout : ∀ w, ∀ᶠ N in atTop, w ∉ Z N :=
    ev_out (l := l) (fun w : HeckePolynomialComparisonPlaces l F B U => Ideal.absNorm w.1.asIdeal) (fun w => norm_gt w.1) Z
      fun N => (hLZ N).far
  have res : ∃ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j := by
    refine hAT l E Ri R₀ _ q (4 * T.card) δ (g + ∑ v, e v) (finrank ℚ (kp F)) (finrank ℚ (kp F))
      (3 * finrank ℚ (kp F)) _ _ t 𝔞 L z₀ z fd (by omega) iha hDn (fun j hj => c_one hf S Y₀ hj) ?_ ?_ ?_ ?_
    · intro w
      exact (hout w).mono fun N hN => ((hLZ N).tr w hN _ _ (hov w) (hfr w)).trans (ht w).symm
    · intro y j r
      filter_upwards [ev_supp Z hout y, eventually_ge_atTop r] with N h1 h3
      exact (hLZ N).ann y h1 j r h3
    · rw [hz₀']
      exact ⟨⟨j₀, occ⟩, fun j h => by have := hAmp j h; omega⟩
    · intro N y hy
      obtain ⟨β, -, hβ⟩ := (hLZ N).lc
      refine point_vanishes_on_sum_of_local_ideals f _ (pointThroughLevel (L N).p (L N).a z) (fun P => ?_) y hy
      have hp := pt_loc (inf_le_right : loc F P.1 ≤ Gal F) (ρv := ρv P)
        (y := (pointThroughLevel (L N).p (L N).a z).comp (f P)) (fun g hg i j => congrArg z (hβ P g hg i j)) hz
      exact hpts P _ _ hp (lcP_cj_of_lcP (residualCondition.reps.1 _ P.2) _ (rep_mono inf_le_right S.tg.rep) (weightZeroSetup_localCondition S P.2))
  rw [hzt] at res
  exact res

end DerivedPatching.U.UnramifiedLiftingAssembly
