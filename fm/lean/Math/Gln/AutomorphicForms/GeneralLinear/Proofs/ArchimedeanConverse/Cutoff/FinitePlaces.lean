import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.CompactSupport

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

theorem main : ConverseTheoremPreliminaries.St_base → WhittakerRays.St_cut → St_blk → TranslatedWeightAdmissible → CutoffWeightExists := by
  intro B hcut hblk hwq k _ _ m S u u' a sh shT ω a₁ m₀ h₀ hm hUn hu hu' hne hS ha ha1 hm₀ hh₀ hne0
  have C := B.cmp k (m + 1)
  have C' := B.cmp k m
  have hM := B.mat (Ad k) (m + 1)
  have hMm := B.mat (Ad k) m
  obtain ⟨M₀, hM₀, hLev⟩ := exists_level_translateCombination C hS hu hu' hne m₀ h₀
  have hTy := translateCombination_whittakerType hM C hS hu hu' hne m₀ h₀
  obtain ⟨μ, M, U, hMd, hμ, hU, hcov, hact⟩ := hcut k (m + 1) 1 {u, u'} M₀ 0 m one_ne_zero (Nat.zero_le _) m.lt_succ_self ⟨u, by simp⟩ hM₀
  have hA := (hact (TranslateCombination₂ ω m₀ h₀) hLev).2
  have sub : ({u, u'} : Finset (Pl k)) ⊆ insert u (insert u' S) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    tauto
  have hWq : IsWhittakerWeight (insert u (insert u' S)) (aT a₁ ω m₀ h₀) := hwq k m S u u' a sh shT ω a₁ m₀ h₀ hUn hu hu' hne hS ha hm₀ (on_mono sub hh₀)
  have hd : ∀ y : μ.support, ∃ (b : Fin m → Ad k) (n₁ : G k m), Sp u u' b ∧ IsTrivialOffPlaces {u, u'} n₁ ∧ y.1 = RankinSelbergDefinitions.col m b * uh n₁ := fun y => by
    obtain ⟨b, n₁, _, e⟩ := dec_uni hM (hμ y.1 y.2).2
    have := on_dec hM (e ▸ (hμ y.1 y.2).1)
    exact ⟨b, n₁, this.1, this.2, e⟩
  choose bb nn h1 h2 h3 using hd
  let e := μ.support.equivFin
  have formula : ∀ h, a₁ h * act μ (TranslateCombination₂ ω m₀ h₀) (uh h) = ∑ j, μ (e.symm j).1 * mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (nn (e.symm j)) (bb (e.symm j)) h := fun h => by
    rw [Equiv.sum_comp e.symm (fun y : μ.support => μ y.1 * mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (nn y) (bb y) h)]
    have : ∀ y : μ.support, μ y.1 * mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (nn y) (bb y) h = μ y.1 * (a₁ h * TranslateCombination₂ ω m₀ h₀ (uh h * y.1)) := fun y => by
      rw [awt_aT_eq_mul_La hM C hS hu hu' hne hm ha m₀ hh₀ (h2 y) (h1 y) h, ← h3 y]
    rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_coe_sort μ.support (fun y => μ y * (a₁ h * TranslateCombination₂ ω m₀ h₀ (uh h * y)))]
    unfold act
    rw [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hq : ∀ j, IsWhittakerWeight (insert u (insert u' S)) (mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (nn (e.symm j)) (bb (e.symm j))) := fun j =>
    GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates.wq B hWq (on_mono sub (h2 _)) fun i => ⟨(h1 _ i).1, fun v hv => (h1 _ i).2 v (fun e => hv (by simp [e])) (fun e => hv (by simp [e]))⟩
  refine ⟨μ.support.card, fun j => μ (e.symm j).1, fun j => nn (e.symm j), fun j => bb (e.symm j), fun h => a₁ h * act μ (TranslateCombination₂ ω m₀ h₀) (uh h), ⟨?_, ?_, ?_, ?_⟩, ?_, fun j => ⟨h2 _, h1 _⟩, formula⟩
  · intro g h hgh
    show a₁ g * _ = a₁ h * _
    rw [formula, formula]
    exact Finset.sum_congr rfl fun j _ => by rw [(hq j).dep g h hgh]
  · intro y g hy hy'
    show a₁ (y * g) * _ = _ * (a₁ g * _)
    rw [formula, formula, Finset.mul_sum, map_one, one_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [(hq j).typ y g hy hy']; ring
  · obtain ⟨M', hM', hL⟩ := lev_sum (↑(insert u (insert u' S)) : Set (Pl k)) Finset.univ (fun j g => μ (e.symm j).1 * mirabolicTwistedWeight (aT a₁ ω m₀ h₀) (nn (e.symm j)) (bb (e.symm j)) g) fun j _ => by
      obtain ⟨M₁, hM₁, hl⟩ := (hq j).lev
      exact ⟨M₁, hM₁, fun y g hy => by show _ * _ = _ * _; rw [hl y g hy]⟩
    refine ⟨M', hM', ?_⟩
    rwa [← show (fun h => a₁ h * act μ (TranslateCombination₂ ω m₀ h₀) (uh h)) = _ from funext formula] at hL
  · obtain ⟨C₁, hC₁, hc⟩ := ha.cpt
    refine ⟨Q u u' '' C₁ * BoundedEntriesSet₂ 1, (hC₁.image (Q_cont B u u')).mul ((B.om k m).cpt 1), fun g hg => ?_⟩
    obtain ⟨y₁, x₁, hx₁, uy₁, hS₁⟩ := hc g (left_ne_zero_of_mul hg)
    have hne' := right_ne_zero_of_mul hg
    obtain ⟨p1, p2, p3⟩ := part C' hne g
    set g' := finitePlaceEmbedding u (gv u g) * finitePlaceEmbedding u' (gv u' g) with hg'
    have eg : uh g = uh g' * uh (g'⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
    have hO : Ofs {u, u'} (uh (g'⁻¹ * g)) := fun w hw => by
      show GeneralLinearGroup.map (pv w) _ = _
      rw [(hM.map _ (pv w)).2.1]
      have : gv w (g'⁻¹ * g) = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rw [map_mul, map_inv, p2, inv_mul_cancel]
        · rw [map_mul, map_inv, p3, inv_mul_cancel]
      rw [show GeneralLinearGroup.map (pv w) (g'⁻¹ * g) = 1 from this, map_one]
    have quh : IsUnipotentFromRow m (uh g') := ((hM.up m m.le_succ g').2.1 m le_rfl).2 (hMm.z0 g').2.2.2.2.1
    have key := ((hA (uh g') (uh (g'⁻¹ * g)) (supportedOn_adelicBlockEmbed hM p1) quh hO).2 hTy).2
    obtain ⟨b, η, hηU, hb, e'⟩ : ∃ b η, η ∈ U ∧ IsUnipotentFromRow 0 b ∧ uh g' = b * η := by
      by_contra hcon
      push Not at hcon
      exact hne' (by rw [eg]; exact key fun b η hη hb => hcon b η hη hb)
    obtain ⟨b₁, η₁, ub, ob, oη, hη, e2⟩ := supp hblk hM hMm C C' hM₀.2.1 p1 (hU η hηU) hb e'
    exact cpt B hu hu' hne uy₁ hx₁ hS₁ ub ob oη hη (by rw [← p2, e2]) (by rw [← p3, e2])
  · have near1 : Near (↑({u, u'} : Finset (Pl k))) 0 M (1 : G k (m + 1)) :=
      ⟨by simp, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by simp⟩⟩
    obtain ⟨b, η', hη', qb, nb, e1⟩ := hcov 1 near1 (hM.qs m).1
    have val := ((hA 1 1 ⟨map_one _, fun v _ => map_one _⟩ (hM.qs m).1 (fun w _ => map_one _)).2 hTy).1 b η' hη' qb e1
    rw [hTy b 1 ((hM.z0 b).2.1.1 ((hM.z0 b).1.2 qb)) ⟨archComponent_eq_one_of_near₃ nb, nb.2.1⟩, mul_one] at val
    show a₁ 1 * act μ (TranslateCombination₂ ω m₀ h₀) (uh 1) ≠ 0
    rw [map_one, val]
    refine mul_ne_zero ha1 (mul_ne_zero (fun h0 => ?_) ?_)
    · have := (B.psi k).2.1 (algebraMap k (Ad k) 1 * sup 0 b)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    · unfold TranslateCombination₂
      simpa using hne0

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
