import Gln.AutomorphicForms.GeneralLinear.WeakTransferTowers.EqualIsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EqualIsobaricSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers

theorem bind_univ {ι α β : Type} [Fintype ι] (f : ι → α) (G : α → Multiset β) :
    ((Finset.univ : Finset ι).val.map f).bind G = ∑ i, G (f i) := by
  rw [Multiset.bind, Multiset.map_map, Multiset.join]; rfl

theorem main : SatakeUniqueness.SatakeParametersUnique₂ → GodementJacquet.St_same → IwahoriForms.RationalZetaIntegralClassInvariance → LocalZetaFunction.OrdersUnique → LocalZetaFunction.EigenformClassNonempty → EqualIsobaricSumsPoleOrders := by
  intro hsU hsame hgsS hguni hclne k _ _ _ _ v ι κ _ _ g x g' x' o o' H ho ho' z hz
  have hfin : {u : Pl k | ¬ ∃ (b : ι → Multiset ℂ) (b' : κ → Multiset ℂ), (∀ i, Sat u (g i).φ (b i)) ∧ (∀ j, Sat u (g' j).φ (b' j)) ∧
    ∑ i, (b i).map (fun z : ℂ => z * (q u ^ (-x i) : ℝ)) = ∑ j, (b' j).map fun z : ℂ => z * (q u ^ (-x' j) : ℝ)}.Finite := H
  let β : ι → Sys k := fun i u => if h : ∃ a, Sat u (g i).φ a then h.choose else 0
  let β' : κ → Sys k := fun j u => if h : ∃ a, Sat u (g' j).φ a then h.choose else 0
  have hβ : ∀ i u a, Sat u (g i).φ a → β i u = a := fun i u a h => by
    have h' : ∃ a, Sat u (g i).φ a := ⟨a, h⟩
    simp only [β, dif_pos h']
    exact hsU k (g i) u _ _ h'.choose_spec h
  have hβ' : ∀ j u a, Sat u (g' j).φ a → β' j u = a := fun j u a h => by
    have h' : ∃ a, Sat u (g' j).φ a := ⟨a, h⟩
    simp only [β', dif_pos h']
    exact hsU k (g' j) u _ _ h'.choose_spec h
  have hR := hsame k ((Finset.univ : Finset ι).val.map fun i => (-x i, g i, β i)) ((Finset.univ : Finset κ).val.map fun j => (-x' j, g' j, β' j)) hfin.toFinset
    (by
      intro p hp u hu
      have hu' := not_not.1 (fun h => hu (hfin.mem_toFinset.2 h))
      obtain ⟨b, b', h1, h2, -⟩ := hu'
      rcases Multiset.mem_add.1 hp with hp | hp
      · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
        simp only
        rw [hβ i u _ (h1 i)]; exact h1 i
      · obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hp
        simp only
        rw [hβ' j u _ (h2 j)]; exact h2 j)
    (by
      filter_upwards [H] with u hu
      obtain ⟨b, b', h1, h2, h3⟩ := hu
      rw [bind_univ, bind_univ]
      simp only
      simp only [fun i => hβ i u _ (h1 i), fun j => hβ' j u _ (h2 j)]
      exact h3)
  rw [Multiset.rel_map] at hR
  have hq : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))
  have hR2 : Multiset.Rel (fun i j => o i (z * (q v ^ x i : ℝ)) = o' j (z * (q v ^ x' j : ℝ))) (Finset.univ : Finset ι).val (Finset.univ : Finset κ).val := by
    refine hR.mono fun i _ j _ h => ?_
    obtain ⟨h1, h2⟩ := h
    have hx : x i = x' j := neg_injective h1
    have hE : Eigen (g' j) := by
      filter_upwards [H] with u hu
      obtain ⟨b, b', -, h2, -⟩ := hu
      exact ⟨_, h2 j⟩
    obtain ⟨φ, hφ⟩ := hclne k (g' j) hE
    rw [hx]
    exact hguni k v (g' j) _ _ φ hφ (hgsS k v _ _ _ h2 (ho i)) (ho' j) _
      (mul_ne_zero hz (by exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'))
  have hR3 := Multiset.rel_eq.1 ((Multiset.rel_map (p := (· = ·)) (f := fun i => o i (z * (q v ^ x i : ℝ))) (g := fun j => o' j (z * (q v ^ x' j : ℝ)))).2 hR2)
  exact congrArg Multiset.sum hR3

end GeneralLinearForms.Proofs₂.EqualIsobaricSums
