import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.DegreeBounds

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
namespace LimitFunctionalEquation
open UniformDegreeBounds
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n m : ℕ} {ι : Type} {U : Ultrafilter ι}

theorem exists_const {X : Type} {f : ι → X} {S : Set X} (hS : S.Finite) (h : ∀ᶠ i in U, f i ∈ S) : ∃ x ∈ S, ∀ᶠ i in U, f i = x := by
  obtain ⟨x, hx, e⟩ := Ultrafilter.eq_pure_of_finite_mem (f := U.map f) hS h
  exact ⟨x, hx, show {x} ∈ U.map f from e ▸ Ultrafilter.mem_pure.2 rfl⟩
theorem exists_limit {f : ι → ℂ} (h : ∀ᶠ i in U, ‖f i‖ ≤ 1) : ∃ x, Tendsto f U (𝓝 x) :=
  ((isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map f) (le_principal_iff.2 (h.mono fun _ => mem_closedBall_zero_iff.2))).imp fun _ h => h.2

theorem roots {N : ℕ} {β : ι → Multiset ℂ} (h : ∀ i, FewRoots v N (β i)) : ∃ (d : ℕ) (z : ι → Fin d → ℂ) (z' : Fin d → ℂ), FewRoots v N (List.ofFn z') ∧ Tendsto z U (𝓝 z') ∧
    ∀ᶠ i in U, β i = List.ofFn (z i) ∧ ∀ j, ‖z i j‖ = ‖z' j‖ := by
  obtain ⟨d, hd, e⟩ := exists_const (U := U) (Set.finite_Iic N) (.of_forall fun i => (h i).1)
  have (i : ι) : ∃ z : Fin d → ℂ, (β i).card = d → β i = List.ofFn z := by
    by_cases c : (β i).toList.length = d
    · subst c; exact ⟨(β i).toList.get, fun _ => by rw [List.ofFn_get, Multiset.coe_toList]⟩
    · exact ⟨0, fun a => (c (by simpa using a)).elim⟩
  choose z hz using this
  have e := e.mono hz
  have mem j : ∀ᶠ i in U, z i j ∈ β i := e.mono fun i a => by simp [a]
  choose z' hz' using fun j => exists_limit ((mem j).mono fun i => (h i).norm_le _)
  choose r hr hr' using fun j => exists_const (f := fun i => ‖z i j‖) ((Set.finite_Iio N).image fun r : ℕ => q v ^ (-(r : ℝ) / 2)) ((mem j).mono fun i a => ((h i).2 _ a).imp fun _ b => ⟨b.1, b.2.symm⟩)
  have nr j : ‖z' j‖ = r j := tendsto_nhds_unique (hz' j).norm (tendsto_const_nhds.congr' ((hr' j).mono fun _ => Eq.symm))
  refine ⟨d, z, z', ⟨by simpa using hd, fun x hx => ?_⟩, tendsto_pi_nhds.2 hz', e.and (eventually_all.2 fun j => nr j ▸ hr' j)⟩
  obtain ⟨j, rfl⟩ : ∃ j, z' j = x := by simpa using hx
  exact (hr j).imp fun _ b => ⟨b.1, (nr j).trans b.2.symm⟩

theorem tendsto_ratio {X : ι → GLv v m → ℂ} {X' : GLv v m → ℂ} (h : ∀ i, Converges L.μ L.ϖ n (X i)) (h' : Converges L.μ L.ϖ n X') (hX : ∀ k, Tendsto (fun i => Zeta.coeff L n (X i) k) U (𝓝 (Zeta.coeff L n X' k)))
    {d : ℕ} {z : ι → Fin d → ℂ} {z' : Fin d → ℂ} (hz : ∀ j, Tendsto (z · j) U (𝓝 (z' j))) {T : Finset ℤ} (hT : ∀ᶠ i in U, ∀ k ∉ T, mulEul (List.ofFn (z i)) (Zeta.coeff L n (X i)) k = 0) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun i => eulerFactorPolynomial (List.ofFn (z i)) (qs v s) * zeta L.μ L.ϖ n (X i) s) U (𝓝 (eulerFactorPolynomial (List.ofFn z') (qs v s) * zeta L.μ L.ϖ n X' s)) := by
  rw [sum_eq h' (T := T) (fun k hk => tendsto_nhds_unique (tendsto_mulEul hX hz k) (tendsto_const_nhds.congr' (hT.mono fun i a => (a k hk).symm))) hs]
  exact (tendsto_finsetSum _ fun k _ => (tendsto_mulEul hX hz k).mul_const _).congr' (hT.mono fun i a => (sum_eq (h i) a hs).symm)

theorem approximate (le : m ≤ n) {A : ι → Space L n} {B : ι → Space L m} {A' : Space L n} {B' : Space L m} (hA : ↑A'.W ⊆ limits U A) (hB : ↑B'.W ⊆ limits U B) {d} (hd : d ∈ A'.pairData B') :
    ∃ (C : ℕ) (x : ι → Datum v n m), (∀ i, x i ∈ (A i).pairData (B i) ∧ ∀ k < -(C : ℤ), Zeta.coeff L n ((x i).left le) k = 0 ∧ Zeta.coeff L n ((x i).right L.μ L.ψ) k = 0) ∧ ∀ k,
      Tendsto (fun i => Zeta.coeff L n ((x i).left le) k) U (𝓝 (Zeta.coeff L n (d.left le) k)) ∧
      Tendsto (fun i => Zeta.coeff L n ((x i).right L.μ L.ψ) k) U (𝓝 (Zeta.coeff L n (d.right L.μ L.ψ) k)) := by
  obtain ⟨e, x, hx, lx⟩ := hA hd.1
  obtain ⟨e', y, hy, ly⟩ := hB hd.2.1
  obtain ⟨t, t0, -, t1, t2⟩ := exists_small e.2.1 e'.2.1
  obtain ⟨C, ν, ν', h0, H⟩ := shells L le B'.pos t0 hd.2.2.1 hd.2.2.2
  replace ly : Tendsto (fun i => star (y i)) U (𝓝 d.W') := by simpa using ly.star
  have a i := smoothOfLevel_mono (hx i).2 t1
  have b i := hasLevel_star (smoothOfLevel_mono (hy i).2 t2)
  have H1 i := H _ _ (Space.left (hx i).1) (a i) (b i)
  have H2 := H _ _ (Space.left hd.1) (hasLevel_of_tendsto a lx) (hasLevel_of_tendsto b ly)
  have lim (ν : GLv v n × GLv v m →₀ ℂ) : Tendsto (fun i => ν.sum fun g c => c * (x i g.1 * star (y i) g.2)) U (𝓝 (ν.sum fun g c => c * (d.W g.1 * d.W' g.2))) :=
    tendsto_finsetSum _ fun g _ => ((tendsto_pi_nhds.1 lx _).mul (tendsto_pi_nhds.1 ly _)).const_mul _
  refine ⟨C, fun i => ⟨x i, star (y i), d.Φ⟩, fun i => ⟨Space.mk_mem (hx i).1 (hy i).1 hd.2.2.1 hd.2.2.2, fun k hk => by simpa only [h0 k hk, Finsupp.sum_zero_index] using H1 i k⟩, fun k => ?_⟩
  simp only [H1, H2, lim, and_self]

end LimitFunctionalEquation
open UniformDegreeBounds LimitFunctionalEquation

theorem s_limitEquation {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_limitEquation L := by
  intro n m le ι U A B β w a A' B' h hA hB
  obtain ⟨N, z, z', hz', lz, hz⟩ := roots (U := U) fun i => (h i).2.1
  obtain ⟨w', lw⟩ := exists_limit (U := U) (.of_forall fun i => (h i).1.le)
  have h' : ∀ᶠ i in U, (A i).Equation (B i) le (List.ofFn (z i)) (w i) (a i) := hz.mono fun i e => e.1 ▸ h i
  have key d (hd : d ∈ A'.pairData B') : ∃ (C : ℕ) (x : ι → Datum v n m), (∀ i, x i ∈ (A i).pairData (B i)) ∧ ∀ s : ℂ, 0 < s.re →
      (∀ᶠ i in U, 2 * C < a i → eulerFactorPolynomial (List.ofFn (z i)) (qs v s) * zeta L.μ L.ϖ n ((x i).left le) s = 0) ∧
      Tendsto (fun i => eulerFactorPolynomial (List.ofFn (z i)) (qs v s) * zeta L.μ L.ϖ n ((x i).left le) s) U (𝓝 (eulerFactorPolynomial (List.ofFn z') (qs v s) * zeta L.μ L.ϖ n (d.left le) s)) ∧
      Tendsto (fun i => eulerFactorPolynomial (List.ofFn (conj ∘ z i)) (qs v s) * zeta L.μ L.ϖ n ((x i).right L.μ L.ψ) s) U (𝓝 (eulerFactorPolynomial (List.ofFn (conj ∘ z')) (qs v s) * zeta L.μ L.ϖ n (d.right L.μ L.ψ) s)) := by
    obtain ⟨C, x, hx, lx⟩ := approximate le hA hB hd
    have D := h'.mono fun i e => degrees e (hx i).1 (hx i).2
    have D' := D.mono fun i e k (hk : k ∉ Finset.Icc (-(C : ℤ)) C) => e k fun h => hk (Finset.Icc_subset_Icc_right (by omega) h)
    refine ⟨C, x, fun i => (hx i).1, fun s hs => ⟨D.mono fun i e c => ?_, tendsto_ratio (fun i => (Space.converges_left le (hx i).1).2) (Space.converges_left le hd).2 (fun k => (lx k).1)
      (tendsto_pi_nhds.1 lz) (D'.mono fun i e k hk => (e k hk).1) hs, tendsto_ratio (fun i => (Space.converges_right le (hx i).1).2) (Space.converges_right le hd).2 (fun k => (lx k).2)
      (fun j => (tendsto_pi_nhds.1 lz j).star) (D'.mono fun i e k hk => List.map_ofFn ▸ (e k hk).2) hs⟩⟩
    rw [sum_eq (Space.converges_left le (hx i).1).2 (fun k hk => (e k hk).1) hs, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  obtain ⟨a', ha⟩ : ∃ a', ∀ᶠ i in U, a i = a' := by
    obtain ⟨d, hd, e⟩ := (A'.monomials B' le 0).1
    obtain ⟨C, x, -, H⟩ := key d hd
    obtain ⟨H, H', -⟩ := H 1 one_pos
    refine (exists_const (Set.finite_Iic (2 * C)) ((H.and (H'.eventually_ne ?_)).mono fun i c => not_lt.1 (mt c.1 c.2))).imp fun _ c => c.2
    rw [e, zpow_zero, mul_one]; exact Zeta.eul_ne_zero hz'.norm_le one_pos
  refine ⟨N, z, z', w', a', (Space.equation_iff le).2 ⟨tendsto_nhds_unique lw.norm (tendsto_const_nhds.congr fun i => (h i).1.symm), hz', fun d hd s s0 s1 => ?_⟩, lz, lw, ha.and hz⟩
  obtain ⟨C, x, hx, H⟩ := key d hd
  rw [Multiset.map_coe, List.map_ofFn]
  refine tendsto_nhds_unique (H _ (by simpa using s1)).2.2 (((lw.mul_const _).mul (H s s0).2.1).congr' ((ha.and h').mono fun i c => ?_))
  have := ((Space.equation_iff le).1 c.2).2.2 _ (hx i) s s0 s1
  rw [Multiset.map_coe, List.map_ofFn, c.1] at this
  exact this.symm

end GeneralLinearForms.LocalBijection
