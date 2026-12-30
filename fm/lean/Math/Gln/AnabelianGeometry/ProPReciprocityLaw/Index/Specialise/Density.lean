import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Lifts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Specialise
open Filter Topology MvPolynomial

theorem denseRange_comp {n : ℕ} {t : Fin n → ℂ} (ht : AlgebraicIndependent ℚ t) :
    DenseRange fun σ : ℂ ≃+* ℂ => σ ∘ t := fun z => by
  have : Countable (MvPolynomial (Fin n) ℚ) := Cardinal.mk_le_aleph0_iff.1 <|
    cardinalMk_le_max.trans (by simp)
  let line (s : ℂ) (i) := z i + (t i - z i) * s
  have fin (P : {P : MvPolynomial (Fin n) ℚ // P ≠ 0}) : {s | aeval (line s) P.1 = 0}.Finite := by
    let Q : Polynomial ℂ := aeval (fun i => .C (z i) + .C (t i - z i) * .X) P.1
    have e (s) : Q.eval s = aeval (line s) P.1 :=
      (comp_aeval_apply _ ((Polynomial.aeval (R := ℂ) s).restrictScalars ℚ) P.1).trans (by simp [line])
    simp only [← e]
    exact Polynomial.finite_setOfPred_isRoot fun h => P.2 <| ht <| by simpa [h, line] using (e 1).symm
  rw [show z = line 0 by simp [line]]
  refine map_mem_closure (by fun_prop) ((Set.countable_iUnion fun P => (fin P).countable).dense_compl ℂ 0)
    fun s hs => ?_
  obtain ⟨σ, hσ⟩ := Forms.Prym.Embeddings.exists_conj (aeval (R := ℚ) t).toRingHom
    (aeval (line s)).toRingHom ht <| (injective_iff_map_eq_zero _).2 fun P h =>
      by_contra fun k => hs (Set.mem_iUnion.2 ⟨⟨P, k⟩, h⟩)
  exact ⟨σ, funext fun i => by simpa using hσ (X i)⟩

def convergent (U : Ultrafilter (ℂ ≃+* ℂ)) : ValuationSubring ℂ where
  carrier := {c | ∃ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 z)}
  one_mem' := ⟨1, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a * b, by simpa using ha.mul hb⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by simpa using ha.add hb⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨-a, by simpa using ha.neg⟩
  mem_or_inv_mem' c := by
    have H (c : ℂ) (h : ∀ᶠ σ : ℂ ≃+* ℂ in U, σ c ∈ Metric.closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (U.map fun σ : ℂ ≃+* ℂ => σ c) h).imp
        fun _ => And.right
    exact (U.eventually_or.1 (.of_forall fun σ => by
      simpa using (le_total ‖σ c‖ 1).imp_right inv_le_one_of_one_le₀)).imp (H c) (H c⁻¹)

theorem exists_ultrafilter {G : Set ℂ} {ψ : ℂ → ℂ} (hG : G.Finite) (h : IsSpecialisation G ψ) :
    ∃ U : Ultrafilter (ℂ ≃+* ℂ), ∀ c ∈ hull G, Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 (ψ c)) := by
  obtain ⟨n, t, ht, -, e⟩ := exists_algebraicIndependent hG
  have : (comap (fun σ : ℂ ≃+* ℂ => σ ∘ t) (𝓝 (ψ ∘ t))).NeBot :=
    comap_neBot fun _ => (denseRange_comp ht).mem_nhds
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.2 this
  replace hU : ∀ c ∈ Set.range t, Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 (ψ c)) :=
    Set.forall_mem_range.2 (tendsto_pi_nhds.1 (tendsto_iff_comap.2 hU))
  have H (c : hull (Set.range t)) : ∃ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 z) :=
    mem_of_mem_hull c.2 (convergent U) (fun q => ⟨q, by simp⟩) fun c hc => ⟨_, hU c hc⟩
  choose χ hχ using H
  obtain ⟨χ, rfl⟩ := exists_ringHom_of_tendsto (fun σ : ℂ ≃+* ℂ => σ.toRingHom.comp (hull _).subtype) hχ
  obtain ⟨τ, -, hτ⟩ := (isNormal_range ht).exists_conj (Set.finite_range t) χ
    (toRingHom (isSpecialisation_of_le h e.le)) fun c hc => tendsto_nhds_unique (hχ c) (hU c hc)
  refine ⟨U.map (· * τ), fun c hc => ?_⟩
  obtain ⟨k, e⟩ := hτ ⟨c, e.ge hc⟩
  exact tendsto_map' ((hχ ⟨_, k⟩).trans_eq (congrArg 𝓝 e))

end MainClauses.AnabelianReciprocity.ProP.Index.Specialise
