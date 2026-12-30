import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Temperedness
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.QuadraticBaseChange
import Gln.ArtinConjecture.SolubleLayers.Main.Layers.CyclicBaseChange
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

namespace Down
variable {p : RamanujanSelberg.Pl ℚ}
variable (K p) in
def Splits : Prop := ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 ℚ) = p → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1

variable (K) in
theorem exists_splits : ∃ p, Splits K p := by
  obtain ⟨j, -⟩ := LayerGaloisTheory.exists_ext K (algebraMap ℚ CharactersWithLocalConditions.Qb)
  obtain ⟨p, sp⟩ := (BaseChangeAndInduction.splInf_le (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le (LayerGaloisTheory.im j))).nonempty
  refine ⟨p.under _, Quad.of_ncard (LayerGaloisTheory.toIm j).toRingHom ?_⟩
  simp only [← Quad.und_eq_iff_under_eq]
  exact Eq.trans sp (IntermediateField.relfinrank_bot_left _)

variable (F) in
theorem under_under (w : RamanujanSelberg.Pl K) : (w.under (𝓞 F)).under (𝓞 ℚ) = w.under (𝓞 ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 F) w.asIdeal)

variable (F) in
theorem Splits.down (h : Splits K p) : Splits F p := fun v e => by
  obtain ⟨P, hP, l⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  obtain ⟨a, b⟩ := h ⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩ (by
    rw [← under_under F, ← e]; congr 1; exact IsDedekindDomain.HeightOneSpectrum.ext l.over.symm)
  exact ⟨Nat.dvd_one.1 ((Ideal.ramificationIdx_below_dvd (R := 𝓞 ℚ) v.asIdeal P).trans a.dvd),
    Nat.dvd_one.1 ((Ideal.inertiaDeg_below_dvd (R := 𝓞 ℚ) v.asIdeal P).trans b.dvd)⟩

theorem bdd_of_tr {x n m} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD x m} (e : V.tr = U.tr) (h : Bdd U) : Bdd V := by
  obtain ⟨rfl, g, hg⟩ := (ArtinGaloisProofs.WeilDeligneDecomposition.main x).1 _ _ V U e
  exact ArtinGaloisProofs.e_l1c.bdd_conj g.val g⁻¹.val V.ρ U.ρ (fun w => (Units.eq_mul_inv_iff_mul_eq g).2 (hg w)) h

theorem step (I : In) (S : Step F) (g : IsGalois F K) (d : (Module.finrank F K).Prime) (sp : Splits K p) (h : TemperedOfBoundedAbovePrime K p) : TemperedOfBoundedAbovePrime F p := by
  intro a ε r hL σ φ hφ b
  obtain ⟨ψ, hψ⟩ := ((I.ops.1 a ε r hL F K).1 φ φ).2.2.2.2
  obtain ⟨A, X, u, ⟨θ, hθ, fin, re, co⟩, inf, tr⟩ := S a ε r hL K g d σ φ ψ hφ hψ
  replace b (w : RamanujanSelberg.Pl K) (e : w.under (𝓞 ℚ) = p) : Bdd (X.fin w) := bdd_of_tr
    (tr w (Nat.dvd_one.1 ((Ideal.ramificationIdx_above_dvd (R := 𝓞 ℚ) (w.asIdeal.under (𝓞 F)) w.asIdeal).trans (sp w e).1.dvd))
      (Nat.dvd_one.1 ((Ideal.inertiaDeg_above_dvd (R := 𝓞 ℚ) (w.asIdeal.under (𝓞 F)) w.asIdeal).trans (sp w e).2.dvd)))
    (ArtinGaloisProofs.e_l1c.bdd_res_fam I.main.llc.2.1 hψ w (b _ ((under_under F w).trans e)))
  apply inf
  simp only [IsTemperedAtInfinity, re, co, LayerTemperedness.forall_sum, Multiset.forall_mem_map_iff, u.1 _, Complex.ofReal_zero, add_zero] at fin ⊢
  have t (i) := h a ε r hL _ _ (hθ i) fun v e =>
    ((ArtinGalois.EL.weilRepSecondReduction_holds I.main.llc (ArtinGalois.EL.weilRepFirstReduction_holds I.main.llc) _).2.2.2.2.2.2 _ _ _ _ _ (fin v)).1 (b v e) i
  exact ⟨fun w k i => (t i).1 w k, fun w k i => (t i).2 w k⟩

theorem tower (I : In) (T : SolubleTowers.IsTower F K) (S : ∀ E : IntermediateField F K, Step E) (sp : Splits K p) (h : TemperedOfBoundedAbovePrime K p) : TemperedOfBoundedAbovePrime F p := by
  replace h := h.congr I (IntermediateField.topEquiv (F := F) (E := K)).symm.toRingEquiv
  unfold SolubleTowers.IsTower at T
  generalize (⊤ : IntermediateField F K) = E at T h
  induction T with
  | refl => exact h.congr I (IntermediateField.botEquiv F K).toRingEquiv
  | @tail E E' _ s ih =>
    obtain ⟨le, g, d⟩ := s
    exact ih (step I (S E) g d (sp.down _) (h.congr I ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl⟩))

theorem temperedAtSplitPrimes_of_isLayer (I : In) (H : ∀ (F₀ N : Type) [Field F₀] [NumberField F₀] [Field N] [NumberField N] [Algebra F₀ N] [IsTotallyReal F₀]
    [IsTotallyComplex N] [IsGalois F₀ N], ∀ p, TemperedOfBoundedAbovePrime N p) (h : IsLayer F)
    (S : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], IsLayer E → Step E) : TemperedAtSplitPrimes F := by
  obtain ⟨F₀, N, _, _, _, _, _, _, _, _, _, _, s⟩ := h.exists_complex
  exact ⟨N, _, ‹_›, fun p sp => tower I ((I.base.towers F F N).2 s) (fun E => S E (h.mid E s)) sp (H F₀ N p)⟩
end Down

theorem layers (I : In) (H : ∀ (F₀ N : Type) [Field F₀] [NumberField F₀] [Field N] [NumberField N] [Algebra F₀ N] [IsTotallyReal F₀]
    [IsTotallyComplex N] [IsGalois F₀ N], ∀ p, TemperedOfBoundedAbovePrime N p) (h : IsLayer F) : (∃ p, TemperedOfBoundedAbovePrime F p) ∧ ∀ σ : RamanujanSelberg.Form F, Sph σ.φ → HasTowerBaseChanges σ := by
  have o : CyclicBaseChange.C.ArthurClozelTotallyComplex Layer := by
    rintro k k' _ _ d s σ η C hd l (t | ⟨e, t⟩)
    · exact I.lent2.ac k k' d s σ η C hd IsTotallyComplex.complexEmbedding_not_isReal
    · refine quad I k k' d s σ η C hd trivial e t (Down.temperedAtSplitPrimes_of_isLayer I H ((isLayer_iff (.refl k')).2 (LayerGaloisTheory.cyc l C)) fun E _ _ _ _ => ?_)
      have := isTotallyComplex_of_algebra k' E
      exact step_complex I
  obtain ⟨N, _, _, T⟩ := Down.temperedAtSplitPrimes_of_isLayer I H h fun E _ _ _ l => (cyc I o l).1
  exact ⟨(Down.exists_splits N).imp T, (cyc I o h).2⟩

end ArtinSoluble.Main.Wide
