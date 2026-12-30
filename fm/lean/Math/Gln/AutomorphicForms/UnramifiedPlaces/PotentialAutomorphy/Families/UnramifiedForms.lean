import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.UnramifiedFormsLemmas
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Families.DimensionCompactGroups
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.DirichletMeans

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)

namespace UnramifiedFormsFamily
variable {k : Type} [Field k] [NumberField k]

theorem cuspCondition₂ (U : Main.Unramified k) {S : Finset (Pl k)} {a : Sys k} (h : satakeSystemTheory.Cusp S a) : IsUnimodularCuspidalOff S a := by
  refine ⟨h, fun v hv => ?_⟩
  obtain ⟨f, hf⟩ := h
  exact U f v _ (hf v hv)

theorem isMean {M : (Pl k → ℂ) → ℂ} (L : MeanOverPlacesRules M) : IsMean M := by
  have smul : ∀ (c : ℂ) φ, Bdd φ → M (c • φ) = c * M φ := fun c φ b => by
    have := L.sum Unit {()} (fun _ => c) (fun _ => φ) fun _ _ => b
    rwa [Finset.sum_singleton, Finset.sum_singleton] at this
  refine ⟨L.mn _ _ (Pair.bd_const 1) (Descent.auxiliary_assembly_step_holds k).one, L.add, smul, L.star, fun φ b h => ?_⟩
  have z := smul 0 φ b
  rw [zero_smul, zero_mul] at z
  have := L.le 0 φ (Pair.bd_const 0) b (.of_forall h)
  rwa [z] at this

theorem cusps (U : Main.Unramified k) (pr : ∀ S : Finset (Pl k), ProductsExactOff S) {M : (Pl k → ℂ) → ℂ} (L : MeanOverPlacesRules M) :
    FamCore.Cusps (IsUnimodularCuspidalOff (k := k)) M := by
  have A := s_RankinSelbergIntegrals_satakeTheoryBasicProperties k
  refine ⟨isMean L, L.ae, fun S S' a st h => h.mono st, fun S a b e h => cuspCondition₂ U (A.congr S a b e h.1), fun S => cuspCondition₂ U (A.one S),
    fun S a h => cuspCondition₂ U (A.cj S a h.1), fun S a h => cuspCondition₂ U (A.det S a h.1), fun S a e h h' => cuspCondition₂ U (A.tw S a e h.1 h'.1),
    fun S a h => A.card S a h.1, fun S a h => h.2, fun S a b h h' => ?_, fun S a b h h' => ?_⟩
  · obtain ⟨m, hm, e⟩ := GeneralLinearForms.Proofs₂.ProductsAndWeakLiftsProof.prodOff S (pr S) a b h.1 h'.1
    refine ⟨m.map (·.2), fun y hy => ?_, fun v hv => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact cuspCondition₂ U (hm x hx)
    · rw [Multiset.bind_map]
      exact FamCore.unshift (FamCore.tens_unit (h.2 v hv) (h'.2 v hv)) (m := m) (y := fun x => x.2 v) (w := fun x => q v ^ x.1)
        (fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun x hx => (cuspCondition₂ U (hm x hx)).2 v hv) (e v hv)
  · have := L.mn _ _ (Pair.bounded_mul_conj ((Descent.auxiliary_assembly_step_holds k).tm _ h.tm) ((Descent.auxiliary_assembly_step_holds k).tm _ h'.tm)) (IsUnimodularCuspidalOff.ip (Descent.auxiliary_assembly_step_holds k) h h')
    refine this.trans ?_
    by_cases e : EqOff S a b
    · rw [if_pos e, if_pos (show ∀ v ∉ S, a v = b v from e)]
    · rw [if_neg e, if_neg (show ¬ ∀ v ∉ S, a v = b v from e)]

theorem eventually_card_eq_and_norm_eq_one_of_tempered {α : Sys k} {d : ℕ} (t : Tm α) (r : HasRank₃ d α) : ∀ᶠ v in cofinite, (α v).card = d ∧ ∀ z ∈ α v, ‖z‖ = 1 := by
  obtain ⟨_, t⟩ := t
  exact (Filter.Eventually.and r t).mono fun v hv => ⟨hv.1, hv.2.2⟩

theorem mean_real {R : Sys k → Prop} {ι : Type} {α : ι → Sys k} {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {μ : Measure G} {Fr : Pl k → G} (l : Law R α G μ Fr) (F : C(G, ℝ)) (h : ∀ g h, F (h * g * h⁻¹) = F g) :
    Bd (fun v => (F (Fr v) : ℂ)) ∧ HasDirichletMean₂ (fun v => (F (Fr v) : ℂ)) ((∫ g, F g ∂μ : ℝ) : ℂ) := by
  refine ⟨⟨‖F‖, fun v => (Complex.norm_real _).trans_le (F.norm_coe_le_norm _)⟩, ?_⟩
  have := l.mean ⟨fun g => (F g : ℂ), continuous_ofReal.comp F.continuous⟩ fun g x => congrArg ofReal (h g x)
  rw [← integral_complex_ofReal]
  exact this

end UnramifiedFormsFamily
open UnramifiedFormsFamily

theorem s_fam : St_fam := by
  intro U pr good n hn N h'
  obtain ⟨h, good⟩ := good n hn N h'
  refine ⟨h, fun E _ _ S c α d m hc rc gen tα rα d0 ip le wa ins => ?_⟩
  have : Infinite (Pl E) := (numberFieldPlaces_residueCard_holds E).2.1
  obtain ⟨⟨M, hM⟩, api, -⟩ := Descent.s_lim E
  have L := api M hM
  have H := cusps (U E) (pr E) L
  obtain ⟨S', w, hw, ew⟩ := wa
  have bα := (Descent.auxiliary_assembly_step_holds E).tm α tα
  refine H.core good hc rc gen (D := HasResidueDegreeOne ℚ) (fun φ b z => L.mn _ _ b ((Descent.degs E).small φ b z)) d0 (eventually_card_eq_and_norm_eq_one_of_tempered tα rα) ?_
    (H.Cu_singleton_of_eq_bind (S := S') (e := fun v => (α v).prod) hw ew) ins
  have e : (M fun v => (α v).sum * conj (α v).sum) = m := L.mn _ _ (Pair.bounded_mul_conj bα bα) ip
  rw [e, natCast_re]
  exact_mod_cast le

theorem s_dim : St_dim := by
  intro fam few simple U pr good R la A n hn N ε ε0
  obtain ⟨h₁, few⟩ := few n
  obtain ⟨h₂, simple⟩ := simple n (ε / 2) (half_pos ε0)
  obtain ⟨h, fam⟩ := fam U pr good n hn N (max h₁ h₂)
  refine ⟨h, fun E _ _ S c α d m hc rc gen rα kα d0 ip le wa ins => ?_⟩
  have fr := fam E S c α d m hc rc gen ((A E).tm α rα) kα d0 ip le wa ins
  obtain ⟨G, _, _, _, _, _, _, _, _, μ, _, _, Fr, l⟩ := la E Unit (fun _ => α) fun _ => rα
  obtain ⟨d', ρ, hρ⟩ := l.par ()
  have ev : ∀ᶠ v in cofinite, eig ρ (Fr v) = α v ∧ (c v).card = n ∧ (HasResidueDegreeOne ℚ v → α v ⊆ c v) := hρ.and (Filter.Eventually.and rc ins)
  have card : ∀ g, (eig ρ g).toFinset.card ≤ n := DimCore.card_eigenvalues_le_of_integral_eq_zero μ ρ (by omega) fun F cl z => by
    obtain ⟨b, mn⟩ := mean_real l F cl
    have m0 := (Descent.degs E).small _ b (ev.mono fun v hv p => by
      refine ofReal_eq_zero.2 (z _ ?_)
      rw [hv.1, ← hv.2.1]
      exact (Finset.card_le_card (Multiset.toFinset_subset.2 (hv.2.2 p))).trans (Multiset.toFinset_card_le _))
    exact ofReal_eq_zero.1 (tendsto_nhds_unique mn m0)
  obtain ⟨u, ⟨g, eu⟩, e1, e2, -⟩ := (fr.and_eventually ev).exists
  obtain ⟨σ, hσ, sub⟩ := few G d' ρ (Fr u) (c u) card e2 (DimCore.gen_mono (le_max_left _ _) g) (by rw [e1, eu])
  have sm := simple G μ σ (Fr u) (by rw [hσ]; exact DimCore.gen_mono (le_max_right _ _) g)
  obtain ⟨F, cl, bF, one, iF⟩ := DimCore.majorant μ σ hn (sm.trans_lt (half_lt_self ε0))
  obtain ⟨b, mn⟩ := mean_real l F cl
  have b' : Bd fun v : Pl E => ((if HasResidueDegreeOne ℚ v then 0 else 1 : ℝ) : ℂ) := ⟨1, fun v => by
    by_cases p : HasResidueDegreeOne ℚ v <;> simp [p]⟩
  have mn' := (Descent.degs E).small _ b' (.of_forall fun v p => by simp [p])
  have e : (fun v => ((F (Fr v) + (if HasResidueDegreeOne ℚ v then 0 else 1) : ℝ) : ℂ)) =
      (fun v => (F (Fr v) : ℂ)) + fun v : Pl E => ((if HasResidueDegreeOne ℚ v then 0 else 1 : ℝ) : ℂ) := funext fun v => ofReal_add _ _
  refine ⟨fun v => eig σ (Fr v), l.rep n σ, .of_forall fun v => DimCore.card_eig σ _,
    fun v => F (Fr v) + (if HasResidueDegreeOne ℚ v then 0 else 1), ((∫ g, F g ∂μ : ℝ) : ℂ) + 0, ?_, fun v => ?_, ?_, ?_, ev.mono fun v hv ne => ?_⟩
  · rw [e]
    exact Pair.bd_add b b'
  · have := (bF (Fr v)).1
    show 0 ≤ F (Fr v) + (if HasResidueDegreeOne ℚ v then 0 else 1)
    split_ifs <;> linarith
  · rw [e]
    exact (Descent.auxiliary_assembly_step_holds E).add _ _ _ _ b b' mn mn'
  · rwa [add_zero, ofReal_re]
  · have := (bF (Fr v)).1
    show 1 ≤ F (Fr v) + (if HasResidueDegreeOne ℚ v then 0 else 1)
    split_ifs with p
    · rw [one _ fun nd => ne (DimCore.eq_of_nodup nd (fun z hz => hv.2.2 p (hv.1 ▸ sub _ hz)) ((DimCore.card_eig σ _).trans hv.2.1.symm)), add_zero]
    · linarith

end UnramifiedPlaces.PotentialAutomorphy
