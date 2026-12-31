import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.IsobaricSums.Flattening

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hlP
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransferIsobaricSums

theorem alg {ι κ : Type} [Fintype ι] [Fintype κ] (o : ℂ → ℂ → ℂ) (A : ι → Multiset ℂ) (B : κ → Multiset ℂ) (s : ι → ℂ → ℂ) (t : κ → ℂ → ℂ) (u : ι × κ → ℂ → ℂ)
    (h : ∀ i j z w, o (s i z) (t j w) = u (i, j) (o z w)) :
    ((∑ i, (A i).map (s i)).bind fun z => (∑ j, (B j).map (t j)).map (o z)) = ∑ p : ι × κ, ((A p.1).bind fun z => (B p.2).map (o z)).map (u p) := by
  rw [multiset_bind_sum_distrib, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multiset_map_sum_distrib]
  rw [bsum']
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, h]

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → ExactTransfers.IsobaricParameterRules → ExactTransfers.St_hlP := by
  intro sU hl k _ _ hP γ γ' L L' h h'
  obtain ⟨-, c2, c3, -, c5, -⟩ := hl k
  obtain ⟨r, f, b, l, x, a1, a2, a3, rfl⟩ := dec h
  obtain ⟨r', f', b', l', x', b1, b2, b3, rfl⟩ := dec h'
  have : ∀ p : Fin r × Fin r', ∃ M, HasIsobaricInfinitesimalCharacter₂ (ProductsFromTransfers.tn (b p.1) (b' p.2)) M ∧ (InfinitesimalCharactersAdd k → ∀ τ, M τ = (l p.1 τ).bind fun z => (l' p.2 τ).map (z + ·)) := fun ⟨i, j⟩ => by
    obtain ⟨W, hW⟩ := hP (f i) (f' j) ((a1 i).mono fun v h => ⟨_, h⟩) ((b1 j).mono fun v h => ⟨_, h⟩)
    obtain ⟨M, ⟨Y, y1, y2⟩, -⟩ := c3 W (ProductsFromTransfers.tn (b i) (b' j)) ((Filter.Eventually.and hW ((a1 i).and (b1 j))).mono fun v ⟨⟨c, c', h1, h2, h3⟩, h4, h5⟩ => by
      rwa [sU k _ v _ _ h1 h4, sU k _ v _ _ h2 h5] at h3)
    exact ⟨M, ⟨Y, y1, y2⟩, fun hA τ => hA (f i) (f' j) Y τ _ _ _ ((y1.and ((a1 i).and (b1 j))).mono fun v h => ⟨_, _, h.2.1, h.2.2, h.1⟩) (a2 i τ) (b2 j τ) (y2 τ)⟩
  choose M m1 m2 using this
  refine ⟨_, c2 _ _ _ (c5 _ _ M (fun p => x p.1 + x' p.2) m1) ((a3.and b3).mono fun v h => ?_), fun hA τ => ?_⟩
  · unfold ProductsFromTransfers.tn ten
    rw [h.1, h.2]
    refine (alg (· * ·) (fun i => b i v) (fun j => b' j v) (fun i z => z * (q v ^ (-x i) : ℝ)) (fun j z => z * (q v ^ (-x' j) : ℝ))
      (fun p z => z * (q v ^ (-(x p.1 + x' p.2)) : ℝ)) fun i j z w => ?_).symm
    simp only
    rw [neg_add, Real.rpow_add (ShiftedIsobaricSums.q_pos v), Complex.ofReal_mul]
    ring
  · simp only [m2 _ hA]
    refine (alg (· + ·) (fun i => l i τ) (fun j => l' j τ) (fun i z => z + x i) (fun j z => z + x' j) (fun p z => z + (x p.1 + x' p.2 : ℝ)) fun i j z w => ?_).symm
    simp only
    push_cast
    ring

end GeneralLinearForms.Proofs₂.ExactTransfers_hlP
