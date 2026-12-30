import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans
open Pair Uniq

theorem match_tr_sum {k ι : Type} [Field k] [NumberField k] (s : Finset ι) (γ : ι → Sys k) : tr (∑ i ∈ s, γ i) = ∑ i ∈ s, tr (γ i) := by
  funext v
  simp only [tr, Finset.sum_apply]
  exact map_sum Multiset.sumAddMonoidHom _ s

theorem s_match : St_match := by
  intro mn cr wa wp avg uq chi K _ _ _ R hR flQ flK wi S c hc
  have M := mn K
  have W := wa K
  have X := cr K
  obtain ⟨⟨χ, hχ⟩, hres, hcj⟩ := chi K
  obtain ⟨u1, u2, u3⟩ := uq K
  have g1 : ∀ v : Pl K, Hk.gal (1 : Gal(K/ℚ)) v = v := fun v => HeightOneSpectrum.ext (one_smul _ _)
  have c1 : Chr χ := by simpa only [g1] using (hχ 1).1
  have n0 : ∀ v, χ v ≠ 0 := fun v h => by simpa [h] using X.norm χ c1 v
  have wc := (W.cuspCondition₂ S c hc).1
  have ic := u1 flQ wi c wc
  have bt : ∀ γ : Sys K, IsWeaklyAutomorphic γ → Bd (tr γ) := fun γ h => M.tm γ (W.tm γ h)
  set ψ : Gal(K/ℚ) → Pl K → ℂ := fun σ v => χ (Hk.gal σ v) / χ v with hψ
  set b : Gal(K/ℚ) → Sys K := fun σ v => c (Hk.gal σ v) with hb
  have cψ : ∀ σ, Chr (ψ σ) := fun σ => X.mul _ _ (hχ σ).1 (X.inv χ c1)
  have wb : ∀ σ, IsWeaklyAutomorphic (b σ) := fun σ => hcj flK S c σ hc
  have wt : ∀ σ (j : ℕ), IsWeaklyAutomorphic (tw (b σ) (ψ σ ^ j)) := fun σ j => (W.tw S _ _ (X.pow _ j (cψ σ))).1 (wb σ)
  set E : ℕ → Sys K := fun j => ∑ σ ∈ Finset.univ.erase 1, tw (b σ) (ψ σ ^ j) with hE
  have wE : ∀ j, IsWeaklyAutomorphic (E j) := fun j => W.sum _ _ _ fun σ _ => wt σ j
  set s : ℕ → Sys K := fun j => tw (res K (inductionToRat (tw c (χ ^ j)))) (χ ^ j)⁻¹ with hs
  have rs : ∀ j, R (s j) := fun j => hR.tw _ _ (hR.res _ (ic.2 _ (X.pow _ j c1))) (X.inv _ (X.pow _ j c1))
  have es : ∀ j, tr (s j) =ᶠ[cofinite] tr c + tr (E j) := fun j => by
    filter_upwards [hres] with v hv
    have h1 : tr (res K (inductionToRat (tw c (χ ^ j)))) v = ∑ σ : Gal(K/ℚ), tr (tw c (χ ^ j)) (Hk.gal σ v) := by
      unfold tr
      rw [hv]
      exact map_sum Multiset.sumAddMonoidHom _ _
    simp only [hs, hE, match_tr_sum, Pi.add_apply, Finset.sum_apply, tr_tw, h1, Finset.sum_mul, Pi.inv_apply, Pi.pow_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), g1, mul_inv_cancel_right₀ (pow_ne_zero j (n0 v))]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
    rw [mul_assoc, ← div_eq_mul_inv, ← div_pow]
    rfl
  have fin : ∀ γ : Sys K, IsWeaklyAutomorphic γ → {j | ¬ HasMeanInnerProduct (tr γ) (tr (E j)) 0}.Finite := fun γ h => by
    refine ((Finset.univ.erase (1 : Gal(K/ℚ))).finite_toSet.biUnion fun σ hσ =>
      (wp K γ _ h (wb σ)).2.2 _ (cψ σ) ((hχ σ).2 (Finset.ne_of_mem_erase hσ))).subset fun j hj => ?_
    by_contra h'
    refine hj ?_
    have := sum_r M (Finset.univ.erase (1 : Gal(K/ℚ))) (fun σ => tr (tw (b σ) (ψ σ ^ j))) (fun _ => 0) (bt γ h) fun σ hσ => ⟨bt _ (wt σ j), by
      by_contra h''
      exact h' (Set.mem_biUnion hσ h'')⟩
    rwa [Finset.sum_const_zero, ← match_tr_sum] at this
  choose C hC using fun σ => bt _ (wb σ)
  obtain ⟨r, ρ, hρ, hsum⟩ := hR.split _ (rs 0)
  have bρ : ∀ t, Bd (tr (ρ t)) := fun t => M.tm _ (hR.tm _ (hρ t).1)
  obtain ⟨t, ht⟩ := avg K (tr c) (fun j => tr (E j)) r (fun t => tr (ρ t)) (∑ σ ∈ Finset.univ.erase 1, C σ) (bt c wc)
    (fun j => Eventually.of_forall fun v => by
      simp only [hE, match_tr_sum, Finset.sum_apply]
      refine norm_sum_le_of_le _ fun σ _ => ?_
      rw [tr_tw, norm_mul, X.norm _ (X.pow _ j (cψ σ)), mul_one]
      exact hC σ v)
    (W.cuspCondition₂ S c hc).2 (fun j => (wp K _ _ wc (wE j)).1) (fun i j => (wp K _ _ (wE i) (wE j)).1) (fin c wc) (fun i => fin _ (wE i))
    ((es 0).symm.trans hsum) fun t => ⟨bρ t, (hρ t).2, fun j => by
      obtain ⟨n, hn⟩ := (u2 R hR _ (hρ t).1).2 _ (rs j)
      exact ⟨n, congr M (bρ t) (M.tm _ (hR.tm _ (rs j))) EventuallyEq.rfl (es j) hn⟩⟩
  exact hR.congr _ _ (hρ t).1 (u3 _ _ (u2 R hR _ (hρ t).1).1 ic ht)

end GeneralLinearForms.LanglandsGroupStatements
