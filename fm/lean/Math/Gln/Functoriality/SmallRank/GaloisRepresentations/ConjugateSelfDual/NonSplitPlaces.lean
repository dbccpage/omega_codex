import Gln.Functoriality.SmallRank.NumberFields.Landherr.FiniteRingHilbert90
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
section

open scoped NumberField TensorProduct Matrix Classical WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup WithZero
set_option linter.unusedSectionVars false
namespace UnitaryTraceComparison.Loc
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S) (L : Lev E) {w : Pl E} (hw : conjPlace E w = w)

theorem inert (ho : Odd n) :
    (∀ γ : (LocalAlgebraAt B w)ˣ, IsUnit (1 + γ.val) → ∃ d, LocalHermitianConditions (Ew E w) (localDagger C hw) (LocalCongruenceUnits Z L w) γ d) ∧
    (L.M w = 1 → ∀ γ u : (LocalAlgebraAt B w)ˣ, u.val = 1 + γ → u ∈ LocalCongruenceUnits Z L w →
      LocalHermitianConditions (Ew E w) (localDagger C hw) (LocalCongruenceUnits Z L w) γ u) ∧
    ∀ h ∈ LocalCongruenceUnits Z L w, localDagger C hw h.val = h → ∃ j ∈ LocalCongruenceUnits Z L w, h.val = localDagger C hw j.val * j := by
  have hO : ∀ x, x ∈ Z.F.O w ↔ x ∈ ordOf B (Z.F.ψ w (Z.nS hw)) := fun x => by rw [← Z.F.O_spl]; rfl
  obtain ⟨ψ, hψ, hψ'⟩ := (loc_main C hw ho (Z.unr w hw)).2.1 (Z.F.ψ w (Z.nS hw)) fun x hx => by
    have := Z.F.stab w (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra, hO])
    rwa [hw, pr_dagger_eq_localDagger C hw, pr_singleAdelicAlgebra, hO] at this
  rw [← hψ'] at hO
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  obtain ⟨p, -, hp⟩ := Z.unr w hw
  rw [← v_alg, map_natCast] at hp
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hps : star (p : Ew E w) = p := star_natCast p
  have hf : Finite (IsLocalRing.ResidueField (Valued.v : Valuation (Ew E w) _).valuationSubring) :=
    Nat.finite_of_card_ne_zero ((card_res w).trans_ne (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot))
  obtain ⟨a, ha, ha'⟩ := exists_moved C hw
  obtain ⟨b, hb, hb'⟩ := res_ne hv hps hp hf ha ha'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  refine ⟨fun γ h1 => ?_, fun hM γ u hu h => lp_one ψ _ hO _ _ (fun _ => Iff.rfl) hM hu h, fun h hh hs => ?_⟩
  · obtain ⟨r, hr, hM⟩ := ex_red ψ _ hO (L.M w)
    exact loc_lp _ _ _ (fun _ => Iff.rfl) r hM (alg_mem ψ _ hO hb) (alg_mem ψ _ hO ((hv b).trans_le hb))
      (alg_mem ψ _ hO (a := (star b - b)⁻¹) (by simp [hb'])) (inv_mul_cancel₀ hδ) (alg_mem ψ _ hO hβ') hβ γ h1
  · have : CharZero (Ew E w) := charZero_of_injective_algebraMap (algebraMap E _).injective
    exact loc_herm ψ _ hO _ _ (fun _ => Iff.rfl) hψ hv hβ hβ' hN (int_cpt w) (continuous_localConj C hw)
      (Nat.cast_ne_zero.2 (L.pos w).ne') hh hs

omit hw in
theorem half_ex : Nonempty (Half E) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Pl E)
  refine ⟨⟨{w | f w < f (conjPlace E w)}, fun w => ?_, fun w h h' => ?_⟩⟩
  · simp only [Set.mem_ofPred_eq, cPl_cPl]
    rw [← ne_iff_lt_or_gt, hf.ne_iff, ne_comm]
  · simp only [Set.mem_ofPred_eq, cPl_cPl] at h h'; omega

omit hw in
theorem val_finiteProjection (x : FiniteAdelicUnits E B) : (prF w x).val = pr B w x.val := rfl
omit hw in
theorem val_finiteProjection_dagger {u : Pl E} (h : conjPlace E u = w) (x : FiniteAdelicUnits E B) : (prF w (dgF C x)).val = localDagger C h (prF u x).val :=
  pr_dagger_eq_localDagger C h _
omit hw in
theorem mem_finiteAdelicCongruenceUnits₂ {x : FiniteAdelicUnits E B} : x ∈ FiniteAdelicCongruenceUnits Z L ↔ ∀ w, prF w x ∈ LocalCongruenceUnits Z L w := by simp [FiniteAdelicCongruenceUnits, Subgroup.mem_iInf]
omit hw in
theorem cases (hf : Half E) (w : Pl E) : (w ∈ hf.W ∧ conjPlace E w ∉ hf.W ∧ conjPlace E w ≠ w) ∨
    (w ∉ hf.W ∧ conjPlace E w ∈ hf.W ∧ conjPlace E w ≠ w) ∨ (w ∉ hf.W ∧ conjPlace E w = w) := by
  have a := hf.spec w
  have b := hf.disj w
  tauto

end UnitaryTraceComparison.Loc

open UnitaryTraceComparison.Loc in
theorem UnitaryTraceComparison.tLocH : UnitaryTraceComparison.HermitianCongruenceNormsHold := by
  intro n E _ _ _ B _ _ _ _ _ C S Z A hn h2 so L h hh hs
  obtain ⟨hf⟩ := half_ex (E := E)
  rw [mem_finiteAdelicCongruenceUnits₂] at hh
  have hl : ∀ {u w} (e : conjPlace E u = w), localDagger C e (prF u h).val = (prF w h).val := fun e => by
    rw [← val_finiteProjection_dagger e, hs]
  have ex : ∀ w, ∃ j ∈ LocalCongruenceUnits Z L w, (w ∈ hf.W → j = prF w h) ∧ (conjPlace E w ∈ hf.W → j = 1) ∧
      ∀ hw : conjPlace E w = w, (prF w h).val = localDagger C hw j.val * j := fun w => by
    rcases cases hf w with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, c⟩
    · exact ⟨_, hh w, fun _ => rfl, fun x => (b x).elim, fun x => (c x).elim⟩
    · exact ⟨_, one_mem _, fun x => (a x).elim, fun _ => rfl, fun x => (c x).elim⟩
    · obtain ⟨j, h1, h3⟩ := (inert Z L c (hn.odd_of_ne_two h2)).2.2 _ (hh w) (hl c)
      exact ⟨j, h1, fun x => (a x).elim, fun x => (a (c ▸ x)).elim, fun _ => h3⟩
  choose y y1 y2 y3 y4 using ex
  obtain ⟨j, hj⟩ := so.glue L y (by simp [y1])
  refine ⟨j, (mem_finiteAdelicCongruenceUnits₂ Z L).2 fun w => hj w ▸ y1 w, so.extF _ _ fun w => Units.ext ?_⟩
  rw [map_mul, Units.val_mul]
  rcases cases hf w with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, c⟩
  · rw [val_finiteProjection_dagger (cPl_cPl w), hj, hj, y2 w a, y3 _ (by rwa [cPl_cPl]), Units.val_one, localDagger_one, one_mul]
  · rw [val_finiteProjection_dagger (cPl_cPl w), hj, hj, y3 w b, y2 _ b, Units.val_one, mul_one, hl]
  · rw [val_finiteProjection_dagger c, hj, y4 w c]
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula TR
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.AttachedGaloisRepresentation

variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N n : ℕ} {E₀ : Fld}

theorem attached_of_split_congr {S S' : Set (Pl k)} {lam lam' : Pl k → Multiset ℂ} {r : Rep N (Ol p)}
    (h : AtS ι E₀ S lam r) (H : ∀ w, w ∉ S' → UnitarySimilitudeShimura.SplitE E₀ w → w ∉ S ∧ lam' w = lam w) : AtS ι E₀ S' lam' r :=
  ⟨h.1, h.2.1, fun w v hw hs => by
    obtain ⟨a, b⟩ := H w hw hs
    rw [b]; exact h.2.2 w v a hs⟩

theorem split_ne {w : Pl k} (h : UnitarySimilitudeShimura.SplitE E₀ w) : cP w ≠ w := by
  obtain ⟨x, a, -, b⟩ := h
  intro e
  apply b
  rw [show conjPlace k w = w from e]
  exact a

theorem baseFieldCondition_pred (h : IsLargeCMField k (N + 1)) : IsLargeCMField k N := by
  obtain ⟨⟨a, b⟩, c, d⟩ := h
  refine ⟨⟨a, fun w hw => le_trans ?_ (b w hw)⟩, by omega, d⟩
  push_cast
  gcongr
  linarith

theorem finite_placesOver₄ : (ovP k p).Finite := UnitarySimilitudeShimura.E.finite_over _ Fact.out

theorem conjPlace_mem_placesOver₆ {w : Pl k} (h : w ∈ ovP k p) : cP w ∈ ovP k p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h

section in1
variable (I : SpectralInputs)
include I
theorem localOrbitalIntegralBasics_holds : LocalOrbitalIntegralBasics := I.1.2.2.1
theorem heckePreservesSpherical_holds : HeckePreservesSpherical := I.2.1
theorem i_lr : LocalTraceProperties := I.2.2.2.2.2.2.2.1
theorem i_fr : StandardFrameExistence := I.2.2.2.2.2.2.2.2.2.2.1
theorem unitarySpectralExpansion_holds : UnitarySpectralExpansion := I.2.2.2.2.2.2.2.2.2.2.2.1
theorem definiteGroupStatement_holds : DefiniteGroupStatement := I.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem i_mu : SplittingCharacterExists₂ := I.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem strongMultiplicityOneSplit_holds : StrongMultiplicityOneSplit := I.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem i_tw : CuspFormTwists₂ := I.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem i_gl : BaseChangeAndInduction.Glob := I.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem gx {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) (W : UnitaryTraceComparison.Half k) : ∃ (ι' : Type) (c : ι' → ℕ) (Y : ι' → Submodule ℂ D.M.Y)
    (σ : ι' → ∀ w : Pl k, Rp (GLv (Fin (n + 1)) w)), UnitaryTraceExpansion D.q D.M W ι' c Y σ :=
  unitarySpectralExpansion_holds I I.1 (heckePreservesSpherical_holds I) (i_lr I) k (n + 1) (StandardMatrixAlgebra k (n + 1)) (A0 k n) D.q (Nat.succ_pos n) D.M D.tr.1 W

theorem uniq {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y) {w : Pl k} (hw : cP w ≠ w)
    {ρ ρ' : Rp (GLv (Fin (n + 1)) w)} (a : IsSplitLocalComponent D.q D.M Y w ρ) (b : IsSplitLocalComponent D.q D.M Y w ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  obtain ⟨_, _, _, _, g⟩ := gx I D W
  exact (g.uniq Y irr w hw).2 ρ ρ' a b

theorem sat_eq {w : Pl k} {ρ ρ' : Rp (GLv (Fin (n + 1)) w)} (g : ρ.Good) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (s : ρ.Sph) :
    ρ'.Sph ∧ AutomorphicTensorProduct.sat ρ' = AutomorphicTensorProduct.sat ρ := by
  obtain ⟨-, b, c⟩ := (i_lr I (localOrbitalIntegralBasics_holds I) (heckePreservesSpherical_holds I) k (n + 1) w (Nat.succ_pos n) ρ g).2.2.1 ρ' h
  exact ⟨b.2 s, c s⟩

theorem ex_df (l : AlgebraicWeight₂ (A0 k n)) : Nonempty (DefiniteUnitaryForms₂ l) := by
  obtain ⟨-, q, a, -⟩ := (i_fr I).1 k n
  obtain ⟨M, i, h1, h2⟩ := definiteGroupStatement_holds I I.1 k (n + 1) (StandardMatrixAlgebra k (n + 1)) (A0 k n) q (Nat.succ_pos n) (fun _ _ => rfl) l
  exact ⟨⟨q, a, M, i, h1, h2⟩⟩

theorem exists_algebraicWeight_of_antitone (l : Wt k (n + 1)) (h : ∀ i, Antitone (l i)) : ∃ l' : AlgebraicWeight₂ (A0 k n), wt l' = l :=
  (i_fr I).2 k (StandardMatrixAlgebra k (n + 1)) (n + 1) (A0 k n) (Nat.succ_pos n) l h
end in1

theorem loc_conj (hL : ConjugatePlaceComponent) {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} {u w : Pl k} (e : cP u = w) (hu : cP u ≠ u)
    {ρ : Rp (GLv (Fin (n + 1)) u)} (a : IsSplitLocalComponent D.q D.M Y u ρ) : ∃ ρ' : Rp (GLv (Fin (n + 1)) w), IsSplitLocalComponent D.q D.M Y w ρ' ∧
      (AutomorphicRepresentationsGL.SC ρ → AutomorphicRepresentationsGL.SC ρ') ∧ (ρ'.Sph ↔ ρ.Sph) ∧ (ρ.Sph → AutomorphicTensorProduct.sat ρ' = (AutomorphicTensorProduct.sat ρ).map (·⁻¹)) := by
  subst e
  obtain ⟨ρ', b, c, d, f, -⟩ := hL k (n + 1) (StandardMatrixAlgebra k (n + 1)) (A0 k n) D.q (Nat.succ_pos n) D.M Y u ρ hu a
  exact ⟨ρ', b, c, d, f⟩

theorem bad_fin (I : SpectralInputs) (hL : ConjugatePlaceComponent) {l : AlgebraicWeight₂ (A0 k n)} (D : DefiniteUnitaryForms₂ l) {Y : Submodule ℂ D.M.Y} (irr : IsIrreducibleSubrepresentation D.M Y)
    (sph : IsSphericalAtInertPlaces D.q D.M Y) : {w : Pl k | cP w ≠ w ∧ ¬ ∃ ρ, IsSplitLocalComponent D.q D.M Y w ρ ∧ ρ.Sph}.Finite := by
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  obtain ⟨ι', c, Ys, σ, g⟩ := gx I D W
  obtain ⟨i, hi⟩ := g.all Y irr sph
  have ae := g.ok.ae i
  have fa : {w | ¬ (w ∈ W.W → (SpectralExpansionFamily.s (auxiliaryDatum ι' (fun i => (c i : ℂ)) σ) i w).isSome)}.Finite := eventually_cofinite.1 ae
  refine (fa.union (fa.image (conjPlace k))).subset ?_
  rintro w ⟨hs, hb⟩
  have sp : ∀ u ∈ W.W, (σ i u).Sph ∨ ¬ (u ∈ W.W → (SpectralExpansionFamily.s (auxiliaryDatum ι' (fun i => (c i : ℂ)) σ) i u).isSome) := fun u hu => by
    by_cases q : (σ i u).Sph
    · exact .inl q
    · right
      intro h
      have := h hu
      simp [auxiliaryDatum, q] at this
  rcases (W.spec w).1 hs with h | h
  · rcases sp w h with q | q
    · exact absurd ⟨_, hi w h, q⟩ hb
    · exact .inl q
  · rcases sp _ h with q | q
    · have hc : cP (cP w) ≠ cP w := by
        rw [show cP (cP w) = w from AutomorphyLiftingStatement.cPl_cPl w]; exact hs.symm
      obtain ⟨ρ', a, -, b, -⟩ := loc_conj hL D (AutomorphyLiftingStatement.cPl_cPl w) hc (hi _ h)
      exact absurd ⟨ρ', a, b.2 q⟩ hb
    · exact .inr ⟨_, q, AutomorphyLiftingStatement.cPl_cPl w⟩
end UnitaryTraceFormula.AttachedGaloisRepresentation
end
end
