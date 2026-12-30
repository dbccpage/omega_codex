import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.CoveringPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Defs

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology

namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem not_pole_of_not_Lat_one {v : V} (h : ¬ Lat 1 v) : ¬ Pole v := fun hp => h fun k => by
  obtain ⟨m, hm⟩ := hp k
  fin_cases k
  · exact ⟨2 * m, by simpa using hm⟩
  · refine ⟨2 * m + 1, ?_⟩
    simp at hm ⊢
    linarith

theorem continuous_two_torsion_value {W : ℍ → V → ℂ} (hA : PillowcaseCoordinate W) (k : Fin 3) : Continuous fun τ => W τ (ep k) := by
  have h : Continuous fun τ : ℍ => (⟨(τ, Empty.elim), fun i => i.elim, fun i => i.elim⟩ : X Empty) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact (continuous_apply (Sum.inl k)).comp ((continuous_tup W hA Empty).comp h)

theorem eventually_admissible {K : Type} [Finite K] (x : X K) : ∀ᶠ p : ℍ × (K → V) in 𝓝 x.1, IsAdmissibleTuple p.2 := by
  have c : ∀ i, Tendsto (fun p : ℍ × (K → V) => p.2 i) (𝓝 x.1) (𝓝 (x.1.2 i)) := fun i =>
    ((continuous_apply i).comp continuous_snd).continuousAt
  refine (eventually_all.2 fun i => eventually_not_lat (c i) (x.2.1 i)).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun h => ?_)
  exact (eventually_not_lat ((c i).sub (c j)) (x.2.2 i j h).1).and (eventually_not_lat ((c i).add (c j)) (x.2.2 i j h).2)

theorem isOpenMap_Wc (W : ℍ → V → ℂ) (hA : PillowcaseCoordinate W) (hB : PillowcaseLambda W) (K : Type) [Finite K] :
    IsOpenMap (PillowcaseConfigurationMap W hA K) := by
  intro U hU
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage, isOpen_iff_mem_nhds]
  rintro a ⟨x, hx, e⟩
  obtain ⟨c, d, hc, e⟩ : ∃ c d : ℂ, c ≠ 0 ∧ ∀ i, a.1 i = c * tup W x i + d := Quotient.exact e
  let N : Fin 3 ⊕ K → PlaneConfiguration (Fin 3 ⊕ K) → ℂ := fun i b =>
    (b.1 i - b.1 (.inl 0)) / (b.1 (.inl 1) - b.1 (.inl 0))
  have ne : ∀ b : PlaneConfiguration (Fin 3 ⊕ K), b.1 (.inl 1) - b.1 (.inl 0) ≠ 0 := fun b =>
    sub_ne_zero.2 fun h => by simpa using b.2 h
  have ne' : ∀ y : X K, W y.1.1 (ep 1) - W y.1.1 (ep 0) ≠ 0 := fun y => ne ⟨_, tup_injective W hA y⟩
  have cN : ∀ i, Continuous (N i) := fun i => by
    have q : ∀ i, Continuous fun b : PlaneConfiguration (Fin 3 ⊕ K) => b.1 i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact ((q _).sub (q _)).div ((q _).sub (q _)) ne
  have Na : ∀ i, N i a = (tup W x i - W x.1.1 (ep 0)) / (W x.1.1 (ep 1) - W x.1.1 (ep 0)) := fun i => by
    have h1 := ne' x
    rw [div_eq_div_iff (ne a) h1]
    simp only [e]
    simp only [tup, Sum.elim_inl]
    ring
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have h1 : ∀ᶠ p : ℍ × (K → V) in 𝓝 (x.1.1, x.1.2), IsAdmissibleTuple p.2 ∧ p ∈ U' :=
    (eventually_admissible x).and (hU'.mem_nhds hx)
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨T, hT, S, hS, h1⟩ := h1
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at hS
  obtain ⟨J, -, S', hS', hS⟩ := hS
  have h2 : ∀ᶠ p : ℍ × PlaneConfiguration (Fin 3 ⊕ K) in 𝓝 (x.1.1, a), ∀ i, ∃ u ∈ S' i,
      W p.1 u = W p.1 (ep 0) + N (.inr i) p.2 * (W p.1 (ep 1) - W p.1 (ep 0)) := by
    refine eventually_all.2 fun i => ?_
    have q := fun k => (continuous_two_torsion_value hA k).comp (continuous_fst (Y := PlaneConfiguration (Fin 3 ⊕ K)))
    have t : Tendsto (fun p : ℍ × PlaneConfiguration (Fin 3 ⊕ K) =>
        (p.1, W p.1 (ep 0) + N (.inr i) p.2 * (W p.1 (ep 1) - W p.1 (ep 0)))) (𝓝 (x.1.1, a))
        (𝓝 (x.1.1, W x.1.1 (x.1.2 i))) := by
      refine (continuous_fst.prodMk ((q 0).add (((cN _).comp continuous_snd).mul
        ((q 1).sub (q 0))))).tendsto' _ _ (Prod.ext rfl ?_)
      show W x.1.1 (ep 0) + N (.inr i) a * (W x.1.1 (ep 1) - W x.1.1 (ep 0)) = W x.1.1 (x.1.2 i)
      rw [Na, div_mul_cancel₀ _ (ne' x)]
      simp [tup]
    exact t.eventually (eventually_exists_pillowcase_eq hA _ (not_pole_of_not_Lat_one (x.2.1 i)) (hS' i))
  rw [nhds_prod_eq, eventually_prod_iff] at h2
  obtain ⟨T', hT', O, hO, h2⟩ := h2
  have h3 := hB.lam_open.image_mem_nhds (hT.and hT')
  have h4 : lam W x.1.1 = N (.inl 2) a := (Na (.inl 2)).symm
  rw [h4] at h3
  filter_upwards [hO, (cN _).continuousAt h3] with b hb ⟨τ, hτ, hl⟩
  choose u hu hu' using h2 hτ.2 hb
  obtain ⟨ok, hm⟩ := h1 hτ.1 (hS fun i _ => hu i)
  have n1 : W τ (ep 1) - W τ (ep 0) ≠ 0 := ne' ⟨(τ, u), ok⟩
  have n2 := ne b
  refine ⟨⟨(τ, u), ok⟩, hm, Eq.symm (Quotient.sound ?_)⟩
  have k : ∀ i, tup W (⟨(τ, u), ok⟩ : X K) i = W τ (ep 0) + N i b * (W τ (ep 1) - W τ (ep 0)) := by
    rintro (i | i)
    · fin_cases i
      · simp [tup, N]
      · simp [tup, N, n2]
      · show W τ (ep 2) = _ + N (.inl 2) b * _
        rw [← hl, lam, div_mul_cancel₀ _ n1]
        ring
    · exact hu' i
  refine ⟨(W τ (ep 1) - W τ (ep 0)) / (b.1 (.inl 1) - b.1 (.inl 0)),
    W τ (ep 0) - b.1 (.inl 0) * ((W τ (ep 1) - W τ (ep 0)) / (b.1 (.inl 1) - b.1 (.inl 0))),
    div_ne_zero n1 n2, fun i => (k i).trans ?_⟩
  simp only [N]
  ring

end PadicSections.GrothendieckTeichmullerTheory.R
