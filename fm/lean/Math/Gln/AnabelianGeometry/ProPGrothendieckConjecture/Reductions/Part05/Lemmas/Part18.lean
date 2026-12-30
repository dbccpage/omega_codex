import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01

noncomputable section
open Matrix
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
theorem ps_sum {Q I : Type} [AddCommGroup Q] {l : ℕ} [Fact l.Prime] [Fintype I] {c : I → (ℕ → Q) → ℂ_[l]} (h : ∀ i, Bd (c i)) : Bd fun x => ∑ i, c i x := by
  choose B hB using h
  exact ⟨∑ i, B i, fun x hx => ⟨norm_sum_le_of_le _ fun i _ => (hB i x hx).1, fun y hy => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => (hB i x hx).2 y hy⟩⟩
theorem ps_tr {E L : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E] [AddCommGroup L] (μ : L →+ Fin 2 → E) (i : Function.Injective μ) (u : L →+ ℤ) :
    ∃ a : Fin 2 → E, ∀ z, Algebra.trace ℚ E (a ⬝ᵥ μ z) = u z := by
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom μ i ((Int.castAddHom ℚ).comp u)
  refine ⟨fun j => ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).symm (φ.toRatLinearMap ∘ₗ LinearMap.single ℚ (fun _ => E) j), fun z => ?_⟩
  rw [dotProduct, map_sum]
  simp only [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.comp_apply]
  rw [← map_sum]
  refine Eq.trans (congrArg φ ?_) (DFunLike.congr_fun hφ z)
  exact Finset.univ_sum_single _
theorem ps_of : LE → LS → LM → PA → PS := by
  intro le ls lm pa V _ _ Λ n B e E O fd hO ι hn hι l hl x hx h
  obtain ⟨f, μ, μ1, -, μ2⟩ := lm V Λ n B e E O fd hO ι hn hι
  obtain ⟨le1, le2⟩ := le V Λ n B e l
  refine (ls V Λ n B e l).2 x hx fun u => ?_
  obtain ⟨a, ha⟩ := ps_tr μ μ1 u
  let r : O →+* E := O.subtype.codRestrict E fun t => ((hO t).1 t.2).1
  choose c c1 c2 using fun J : E →ₐ[ℚ] ℂ_[l] => le1 (.mk' (fun z => J (a ⬝ᵥ μ z)) fun y z => by simp only [map_add, dotProduct_add])
  refine ⟨fun x => ∑ J, c J x, ps_sum c1, fun z => ?_, Finset.sum_eq_zero fun J _ => ?_⟩
  · simp only [c2]
    refine (trace_eq_sum_embeddings (E := ℂ_[l]) (x := a ⬝ᵥ μ z)).symm.trans ?_
    rw [ha, map_intCast]
  · obtain ⟨⟨d, hd⟩, p⟩ := pa V Λ n B e E O fd hO ι hn hι l (J.toRingHom.comp r)
    obtain ⟨D, hD⟩ := c1 J
    obtain ⟨m, hm⟩ := p d (c J) hd (c1 J) fun y hy t => by
      have k : ∀ y ∈ Tk (V ⧸ Λ) l, ι t ∘ y ∈ Tk (V ⧸ Λ) l := fun y hy => ⟨by simp [hy.1], fun n => by simp only [Function.comp_apply, ← map_nsmul, hy.2]⟩
      refine le2 (fun y => c J (ι t ∘ y)) (fun y => J (r t) * c J y) ⟨D, fun y hy => ⟨(hD _ (k y hy)).1, fun w hw => ?_⟩⟩
        ⟨‖J (r t)‖ * D, fun y hy => ⟨(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD y hy).1 (norm_nonneg _)), fun w hw => (congrArg _ ((hD y hy).2 w hw)).trans (mul_add _ _ _)⟩⟩ (fun z hz => ?_) y hy
      · rw [← (hD _ (k y hy)).2 _ (k w hw)]
        exact congrArg _ (funext fun n => map_add (ι t) _ _)
      · have s : ι t ∘ dk Λ l z = dk Λ l (f t ⟨z, hz⟩) := funext fun n => (μ2 t ⟨z, hz⟩).1 _
        have q : μ (f t ⟨z, hz⟩) = r t • μ ⟨z, hz⟩ := funext fun i => Subtype.ext ((μ2 t ⟨z, hz⟩).2 i)
        rw [s, c2, c2 J ⟨z, hz⟩, AddMonoidHom.mk'_apply, q, dotProduct_smul, smul_eq_mul, map_mul]
    rw [hm x hx, h _ d hd, dotProduct_zero]
end ProPGrothendieck.GrothendieckReductions.S
