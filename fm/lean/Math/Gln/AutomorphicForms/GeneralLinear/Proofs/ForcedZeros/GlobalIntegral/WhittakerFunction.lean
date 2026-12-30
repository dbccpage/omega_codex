import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.AutomorphicVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.TestFunctions.Whittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalWhittakerFactor
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g

theorem mean_mono {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {X : Ext k k} {S S' : Set (Pl k)} {M : (Ad k)ˣ} {T : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n}
    (h : Mean X S M T) (hS : S ⊆ S') : Mean X S' M T := by
  obtain ⟨J, i, y, c, h1, h2, h3⟩ := h
  exact ⟨J, i, y, c, h1, h2, fun j => ⟨(h3 j).1, fun w hw => (h3 j).2.1 w fun hs => hw (hS hs), (h3 j).2.2⟩⟩

theorem modulus_mono₅ {k : Type} [Field k] [NumberField k] {S S' : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (hS : S ⊆ S') : IsModulus₂ S' M :=
  ⟨h.1, h.2.1, fun v hv => h.2.2 v fun hs => hv (hS hs)⟩

theorem main : NumberFieldPlaces.St_up → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → SmoothVectors₃.AllRightTranslationProperties → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → SmoothVectors₃.LevelEigenspaceClosed → ForcedZeros.FirstFactorSphericalWhittaker := by
  intro _ hB hC hM hCo hR hE hT hSp k _ _ _ m n d c hd hcc
  have hm := hd.pos
  have E := hE k k d.X.toExt m n d.h
  have hvS : ({d.v} : Set (Pl k)) ⊆ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) := fun u hu => by
    simp only [GivenVectorRankinSelbergData.PlacesWithChosenPlace, Finset.coe_insert]; exact Set.mem_insert_iff.2 (Or.inl hu)
  have FT := hT k k n d.X.toExt d.PlacesWithChosenPlace (c.M ^ c.e) c.T (mean_mono hcc.kf.1 places_subset_enlarged_places)
  have hcard : ∀ u ∉ placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)), (d.A u).card = n := fun u hu =>
    ((hd.mem _ hd.phi.1).1.2.2 u (by rwa [UnequalRankTestFamily.placesOver_self_unequalRankLemmas] at hu)).1
  have hIn : ∀ x, In d.η (placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k))) d.A (c.T (c.vv x)) := fun x => by
    have h1 := (hd.mem _ (hcc.ki.mem x).1).1
    exact FT.2.2.2.2.1 d.η d.A (c.vv x) hcard (by rw [UnequalRankTestFamily.placesOver_self_unequalRankLemmas]; exact h1)
  have hτ : ∀ a, d.X.j d.h a * tau m d.t' = tau m d.t' * d.X.j d.h a := fun a => up_tau (hM _ _) d.h _ d.t'
  have hdg : d.X.j d.h (dg d.t) * tau m d.t' = dg d.t' := by
    show up d.h (GeneralLinearGroup.map d.X.ι (dg d.t)) * _ = _
    rw [((hM _ _).map _ d.X.ι).2.2.1 d.t]
    exact blockEmbedding_diagonal_mul_tail_eq_diagonal (hM _ _) d.h _ d.t' fun i => ht hd i
  have hMd : IsModulus₂ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) (c.M ^ c.e * d.Mv) :=
    L_c69.isModulus_mul (modulus_mono₅ (L_c69.isModulus_pow₂ hcc.compatibleChoice.md c.e) places_subset_enlarged_places) (modulus_mono₅ hd.mdv hvS)
  have hbase := base_placesOver hd
  refine ⟨fun y g hy => ?_, fun u hu g hg => ?_⟩
  · have hy1 : glInfiniteComponent y = 1 := by
      have := hy.1
      rw [norm_le_zero_iff, sub_eq_zero] at this
      exact Units.ext this
    have hrow : pinf ∘ lastRow₄ (g * y) = pinf ∘ lastRow₄ g := by
      rw [← lastRow_infiniteComponent (hM _ _), ← lastRow_infiniteComponent (hM _ _), map_mul, hy1, mul_one]
    have hP : c.P (lastRow₄ (g * y)) ↔ c.P (lastRow₄ g) := by
      rcases hcc.cs with ⟨_, _, hP, _⟩ | ⟨_, _, hP⟩
      · rw [hP]; exact cut_lastRow_mul_near_iff (hB k) (hC k m) hM hm hMd hy
      · rw [hP]
    have hOff : Off ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k)) (d.X.j d.h y) := fun w hw => by
      simp only [placesOver₉, Set.mem_setOf_eq] at hw
      rw [E.fin w _ rfl y, hy.2.1 _ (not_not.2 hw), map_one, map_one]
    have hnear : Near ({d.v}ᶜ : Set (Pl k)) 0 d.M₁ (d.X.j d.h y) := by
      have h0 : Near ({d.v}ᶜ : Set (Pl k)) 0 d.M₁ y := by
        refine ⟨hy.1, fun w hw => hy.2.1 w (not_not.2 (hvS (not_not.1 hw))), fun w => ⟨(hy.2.2 w).1, fun a b => ?_⟩⟩
        by_cases hw : w ∈ ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k))
        · rw [hy.2.1 w (not_not.2 hw)]; simp
        · refine ((hy.2.2 w).2 a b).trans ?_
          rw [hd.md.2.2 w fun hs => hw (places_subset_enlarged_places hs)]; simp
      have := E.near _ 0 d.M₁ y h0
      rwa [UnequalRankTestFamily.placesOver_self_unequalRankLemmas, UnequalRankTestFamily.ideleEmbedding_apply_of_id d.X.toExt hd.id] at this
    have hinv : ∀ x z, co d.X.c 0 (c.T (c.vv x)) (z * d.X.j d.h y) = co d.X.c 0 (c.T (c.vv x)) z := fun x z => by
      have hw : RightTranslationOperator₂ (d.X.j d.h y) (c.vv x) = c.vv x := by
        ext z'
        rw [(hR k n).app]
        exact (hd.mem _ (hcc.ki.mem x).1).2.1 _ _ hnear
      have h2 : RightTranslationOperator₂ (d.X.j d.h y) (c.T (c.vv x)) = c.T (c.vv x) := by
        have c0 := congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L (c.vv x)) (FT.2.2.1 _ hOff)
        have c' : c.T (RightTranslationOperator₂ (d.X.j d.h y) (c.vv x)) = RightTranslationOperator₂ (d.X.j d.h y) (c.T (c.vv x)) := c0
        rw [← c', hw]
      rw [← (hCo k n d.X.c).rt 0 (c.T (c.vv x)) (d.X.j d.h y) z]
      congr 1
      funext x'
      rw [← (hR k n).app, h2]
    show cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 (g * y) = cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 g
    unfold cutoffFirstFactor
    rw [hrow]
    by_cases hp : c.P (lastRow₄ g)
    · rw [if_pos hp, if_pos (hP.2 hp), map_mul, mul_assoc, hτ y, ← mul_assoc, hinv]
    · rw [if_neg hp, if_neg fun h' => hp (hP.1 h')]
  · refine ⟨if c.P (lastRow₄ g) then c.T (c.vv (pinf ∘ lastRow₄ g)) else 0, ?_, fun ϖ l hϖ => ?_⟩
    · split_ifs
      · exact hIn _
      · obtain ⟨⟨V', _, hV'⟩, _⟩ := hSp k n d.η (placesOver₉ k ((d.PlacesWithChosenPlace : Finset (Pl k)) : Set (Pl k))) ∅ d.A 1 hcard
        exact ((hV' 0).1 V'.zero_mem).1
    · have hpt : pinf (d.t ⟨m - 1, by omega⟩).val = 1 := (hbase _).1
      have hrow : pinf ∘ lastRow₄ (dg d.t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) = pinf ∘ lastRow₄ g := by
        rw [← lastRow_infiniteComponent (hM _ _), ← lastRow_infiniteComponent (hM _ _)]
        exact row_inf (hC _ _) hM hm d.t hpt _ _ ((hC k m).jF u _).1
      have harg : d.X.j d.h (dg d.t * finitePlaceEmbedding u (dg fun j => ϖ ^ l j) * g) * tau m d.t' =
          dg d.t' * d.X.j d.h (finitePlaceEmbedding u (dg fun j => ϖ ^ l j)) * d.X.j d.h g := by
        rw [map_mul, map_mul, mul_assoc, hτ g, ← hdg]
        simp only [mul_assoc]
        rw [← mul_assoc (d.X.j d.h (finitePlaceEmbedding u _)) (tau m d.t'), hτ, mul_assoc]
      show cutoffFirstFactor d.X d.h c.T c.vv (tau m d.t') c.P 0 _ = _
      unfold cutoffFirstFactor
      rw [hrow, harg]
      rcases hcc.cs with ⟨hmn, _, hP, ht1⟩ | ⟨hmn, _, hP⟩
      · have hc := cut_whittaker (hB k) (hC k m) hM hm hMd hu hg d.t (ht1 _ (by show m - 1 + 1 = m; omega)) hϖ l
        have hlt : ¬ m < n := by omega
        rw [hP]
        by_cases h0 : 0 ≤ lastEntry l <;> by_cases hc' : cut (c.M ^ c.e * d.Mv) (lastRow₄ g)
        · rw [if_pos (hc.2 ⟨h0, hc'⟩), if_pos (Or.inl h0), if_pos hc']
        · rw [if_neg (fun h' => hc' (hc.1 h').2), if_pos (Or.inl h0), if_neg hc', co_zero (hCo k n d.X.c)]; rfl
        · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
        · rw [if_neg (fun h' => h0 (hc.1 h').1), if_neg (by tauto)]
      · rw [hP]
        rw [if_pos trivial, if_pos (Or.inr hmn), if_pos trivial]

end GeneralLinearForms.Proofs₂.SphericalWhittakerFactor
