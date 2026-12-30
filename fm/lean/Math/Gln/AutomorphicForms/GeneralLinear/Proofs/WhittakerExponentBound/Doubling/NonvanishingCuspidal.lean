import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentAgainstIsobaricProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem tensor_add₂ (a x y : Multiset ℂ) : ten a (x + y) = ten a x + ten a y := by
  unfold ten; simp only [Multiset.map_add, Multiset.bind_add]

theorem tensor_zero₂ (a : Multiset ℂ) : ten a 0 = 0 := by
  unfold ten; simp

theorem ten_finset_sum₂ {ι : Type} (s : Finset ι) (a : Multiset ℂ) (b : ι → Multiset ℂ) : ten a (∑ i ∈ s, b i) = ∑ i ∈ s, ten a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [tensor_zero₂]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, tensor_add₂, ih]

theorem euler_sum (api : EulerProductPoles.EulerProductRules k) (S : Finset (Pl k)) {ι : Type} (s : Finset ι) (γ : ι → Sys k) (L : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, IsEuler S (fun w => eulerFactorPolynomial (γ i w)) (L i)) : IsEuler S (fun w => eulerFactorPolynomial (∑ i ∈ s, γ i w)) fun z => ∏ i ∈ s, L i z := by
  induction s using Finset.induction_on with
  | empty =>
    intro z _
    simp only [Finset.sum_empty, Finset.prod_empty, eulerFactorPolynomial, Multiset.map_zero, Multiset.prod_zero, inv_one]
    exact hasProd_one
  | insert i s hi ih =>
    have := api.mul S (γ i) (fun w => ∑ j ∈ s, γ j w) (L i) _ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using this

theorem rays_fin [IsTotallyReal k] [AdeleTopologyProperties k] (hlc : GodementJacquet.AdicCompletionProperMeasure) (h0 : WhittakerRays.St_o0) (h1 : WhittakerRays.St_o1) (v : Pl k) (f : Form k) (hE : Eigen f) : {z | Ray v f z}.Finite := by
  obtain ⟨o, ho⟩ := h0 k v f hE
  obtain ⟨_, ⟨μ, hμ⟩, _⟩ := hlc k v
  obtain ⟨P, Q, _, hQ, hform, _⟩ := @ho μ hμ
  have : {z | Ray v f z} ⊆ (fun x => x⁻¹) '' (Q.roots.toFinset : Set ℂ) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.1
    have hpos := ((h1 k v f o hE ho z hz0).1).2 hz
    rw [hform z hz0] at hpos
    have hr : 0 < Q.rootMultiplicity z⁻¹ := by
      by_contra h
      have h' : Q.rootMultiplicity z⁻¹ = 0 := by omega
      rw [h'] at hpos
      have : (0 : ℤ) ≤ (P.rootMultiplicity z⁻¹ : ℤ) := Int.natCast_nonneg _
      simp only [Nat.cast_zero] at hpos
      omega
    refine ⟨z⁻¹, ?_, inv_inv z⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact (Polynomial.rootMultiplicity_pos hQ).1 hr
  exact (Q.roots.toFinset.finite_toSet.image _).subset this

theorem main : GodementJacquet.AdicCompletionProperMeasure → WhittakerRays.St_o0 → WhittakerRays.St_o1 → NumberFieldPlaces.St_q1 → EulerProductPoles.AllFieldsEulerProductRules → WhittakerRays.St_half → ForcedZeros.St_z2 → WhittakerExponentBound.RankinSelbergPairContinuation → WhittakerExponentBound.ExponentAgainstUnshiftedIsobaric := by
  intro hlc h0 h1 hq hapi hhalf hz2 hpair k _ _ _ _ v c α W T a e R hPa hW hx hR hRay S₁
  have hEW : ∀ i, Eigen (W.f i) := fun i => by
    have : {u | ¬ ∃ x, Sat u (W.f i).φ x} ⊆ (T : Set (Pl k)) := fun u hu => by
      by_contra h
      obtain ⟨b, hb, _⟩ := hW u h
      exact hu ⟨b i, hb i⟩
    exact T.finite_toSet.subset this
  have hF := fun i => rays_fin hlc h0 h1 v (W.f i) (hEW i)
  have eq_zero_of_refineMap_eq_zero_of_cocycle : ∀ i ρ, ∃ S₀ : Finset (Pl k), Ray v (W.f i) ρ → ∀ S ⊇ S₀, ∀ a b, v ∈ S → Par c S a → Par (W.f i) S b →
      ∃ u' : ℝ, ∀ (H : ℂ → ℂ) (u : ℝ), DifferentiableOn ℂ H {s | 0 < s.re} → IsEuler S (fun w => eulerFactorPolynomial (ten (a w) (b w))) (fun s => H s / (s - 1 - u * I)) →
      ∀ s : ℂ, 0 < s.re → s ≠ 1 + u' * I → α * ρ * qs v s = 1 → H s = 0 := by
    intro i ρ
    by_cases h : Ray v (W.f i) ρ
    · obtain ⟨S₀, hS₀⟩ := hz2 k v c (W.f i) α ρ hR h
      exact ⟨S₀, fun _ => hS₀⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose S₀ hS₀ using eq_zero_of_refineMap_eq_zero_of_cocycle
  set S : Finset (Pl k) := S₁ ∪ T ∪ {v} ∪ Finset.univ.biUnion fun i => (hF i).toFinset.biUnion fun ρ => S₀ i ρ with hSdef
  have hS₁ : S₁ ⊆ S := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hTS : T ⊆ S := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hvS : v ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have hS₀S : ∀ i ρ, Ray v (W.f i) ρ → S₀ i ρ ⊆ S := fun i ρ h x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨ρ, (hF i).mem_toFinset.2 h, hx⟩⟩)
  have hexb : ∀ u, ∃ b : Fin W.r → Multiset ℂ, u ∉ T → (∀ i, Sat u (W.f i).φ (b i)) ∧ e u = ∑ i, b i := by
    intro u
    by_cases hu : u ∈ T
    · exact ⟨fun _ => 0, fun h => absurd hu h⟩
    · obtain ⟨b, hb1, hb2⟩ := hW u hu
      refine ⟨b, fun _ => ⟨hb1, ?_⟩⟩
      rw [hb2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx i]; simp
  choose b hb using hexb
  have hPaS : Par c S a := fun u hu => hPa u fun h => hu (hTS h)
  have hPb : ∀ i, Par (W.f i) S fun u => b u i := fun i u hu => (hb u fun h => hu (hTS h)).1 i
  choose Hi ui hdi hEi using fun i => hpair k c (W.f i) S a (fun u => b u i) hPaS (hPb i)
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨S, hS₁, fun s => if 0 < s.re then ∏ i, Hi i s else 0, ∏ i, (Polynomial.X - Polynomial.C (1 + ui i * I)), hTS, ?_, ?_, ?_⟩
  · refine (DifferentiableOn.finset_prod (u := Finset.univ) (f := fun i s => Hi i s) fun i _ => hdi i).congr fun s hs => ?_
    have hs' : 0 < s.re := hs
    rw [if_pos hs']; simp
  · have h3 := euler_sum (hapi k) S Finset.univ (fun i w => ten (a w) (b w i)) (fun i s => Hi i s / (s - 1 - ui i * I)) fun i _ => hEi i
    refine (hapi k).congr S _ _ _ _ (fun w hw => ?_) (fun s hs => ?_) h3
    · rw [(hb w fun h => hw (hTS h)).2, ten_finset_sum₂]
    · beta_reduce
      rw [if_pos (by linarith : 0 < s.re), Finset.prod_div_distrib, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
  · intro s ρ hρ hs
    obtain ⟨i, hi⟩ := hRay ρ hρ
    have hα : α ≠ 0 := hR.1
    have hρ0 : ρ ≠ 0 := hi.1
    have hq2 := (hq k).1 v
    have hq0 : 0 < q v := by linarith
    have hlog : 0 < Real.log (q v) := Real.log_pos (by linarith)
    have hre : s.re = ht v α + ht v ρ := by
      have hn := congrArg norm hs
      have hnq : ‖qs v s‖ = q v ^ (-s.re) := by unfold qs; rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
      rw [norm_mul, norm_mul, hnq, norm_one] at hn
      have hl := congrArg Real.log hn
      rw [Real.log_mul (mul_ne_zero (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hρ0)) (Real.rpow_pos_of_pos hq0 _).ne',
        Real.log_mul (norm_ne_zero_iff.2 hα) (norm_ne_zero_iff.2 hρ0), Real.log_rpow hq0, Real.log_one] at hl
      unfold ht
      field_simp
      linarith
    have hlt : s.re < 1 := by
      have a1 := hhalf k v c α hR
      have a2 := hhalf k v (W.f i) ρ hi
      linarith
    refine ⟨?_, ?_⟩
    · rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun j _ h => ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
      have := congrArg Complex.re h
      simp at this; linarith
    · by_cases hs0 : 0 < s.re
      · beta_reduce
        rw [if_pos hs0]
        obtain ⟨u', hu'⟩ := hS₀ i ρ hi S (hS₀S i ρ hi) a (fun u => b u i) hvS hPaS (hPb i)
        refine Finset.prod_eq_zero (Finset.mem_univ i) (hu' (Hi i) (ui i) (hdi i) (hEi i) s hs0 (fun h => ?_) hs)
        have := congrArg Complex.re h
        simp at this; linarith
      · beta_reduce
        rw [if_neg hs0]

end GeneralLinearForms.Proofs₂.ExponentAgainstIsobaricProof
