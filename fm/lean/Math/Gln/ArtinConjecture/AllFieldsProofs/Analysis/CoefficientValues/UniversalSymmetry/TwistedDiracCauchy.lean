import Gln.ArtinConjecture.AllFieldsProofs.Analysis.CoefficientValues.UniversalSymmetry.DiracDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.DiracSumConvergence
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)

variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

theorem sum_weight {X V W : Type} [Zero W] [AddCommMonoid V] [Module ℂ_[p] V] (d : X →₀ W) (a : X → W → ℂ_[p]) (f : X → V) :
    ((d.sum fun x v => Finsupp.single x (a x v)).sum fun x z => z • f x) = d.sum fun x v => a x v • f x := by
  rw [Finsupp.sum_sum_index (h := fun x z => z • f x) (fun _ => zero_smul _ _) fun _ _ _ => add_smul ..]
  exact Finsupp.sum_congr fun x _ => Finsupp.sum_single_index (zero_smul _ _)

theorem under_mul {X : Type} {𝔅 : Set (X → ℂ_[p])} {c : ℝ} {f : X → ℂ_[p]} (u : Under 𝔅 c f) (w : X → ℂ_[p]) :
    Under ((fun g x => w x * g x) '' 𝔅) c fun x => w x * f x := by
  intro d r r0 H
  have L (g : X → ℂ_[p]) : Finsupp.linearCombination ℂ_[p] g (d.sum fun x a => Finsupp.single x (a * w x)) =
      Finsupp.linearCombination ℂ_[p] (fun x => w x * g x) d := by
    rw [map_finsuppSum, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun x _ => (Finsupp.linearCombination_single ..).trans (mul_assoc ..)
  rw [← L]
  exact u _ r r0 fun g m => (L g).symm ▸ H _ ⟨g, m, rfl⟩

theorem embIn_mem (σ : Emb p K) (z : K) : embIn ℂ_[p] σ z ∈ CritCl.NormalClosureCoefficientField K :=
  ⟨σ z, σ.fieldRange_le_normalClosure ⟨z, rfl⟩, rfl⟩

theorem algHom_mem (m : Emb p K → ℤ) (z : Kˣ) : (algHom m z : ℂ_[p]) ∈ CritCl.NormalClosureCoefficientField K := by
  rw [algHom_apply]
  exact (CritCl.NormalClosureCoefficientField K).prod_mem fun σ _ => zpow_mem (embIn_mem σ _) _

theorem apply_mem_of_mem_doms {s : Bool} {h : ℕ} {g : GL (Fin N) K → ℂ_[p]} (m : g ∈ doms N K s h) (x : GL (Fin N) K) :
    g x ∈ CritCl.NormalClosureCoefficientField K := by
  obtain ⟨a, e, eq⟩ := exists_pow_mul_eq_algebraMap_of_mem_doms g m x
  have ne : (p : ℂ_[p]) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have am : algebraMap (NormalClosureIntegers K) ℂ_[p] a ∈ CritCl.NormalClosureCoefficientField K := ⟨a.1, a.2.1, rfl⟩
  rw [← mul_div_cancel_left₀ (g x) ne, eq]
  exact div_mem am (pow_mem (natCast_mem _ p) e)

def coefficientDominatingSet (N : ℕ) (K : PField p) [FiniteDimensional ℚ_[p] K] (s : Bool) (h : ℕ) (m : Emb p K → ℤ) : Set (GL (Fin N) K → ℂ_[p]) :=
  (fun g x => (Vec.cpt K N).indicator (fun x => (algHom m x.det : ℂ_[p])) x * g x) '' doms N K s h

theorem apply_mem_LK_of_mem_mset {s : Bool} {h : ℕ} {m : Emb p K → ℤ} {g : GL (Fin N) K → ℂ_[p]} (hg : g ∈ coefficientDominatingSet N K s h m) (x : GL (Fin N) K) :
    g x ∈ CritCl.NormalClosureCoefficientField K := by
  obtain ⟨u, hu, rfl⟩ := hg
  refine mul_mem ?_ (apply_mem_of_mem_doms hu x)
  by_cases k : x ∈ Vec.cpt K N
  · rw [Set.indicator_of_mem k]; exact algHom_mem m _
  · rw [Set.indicator_of_notMem k]; exact zero_mem _

theorem exists_norm_le_of_mem_mset (s : Bool) (h : ℕ) (m : Emb p K → ℤ) (x : GL (Fin N) K) : ∃ B, 0 ≤ B ∧ ∀ g ∈ coefficientDominatingSet N K s h m, ‖g x‖ ≤ B := by
  obtain ⟨B, B0, hB⟩ := DistributionRules.exists_bound_norm_doms (N := N) (K := K) h s x
  refine ⟨‖(Vec.cpt K N).indicator (fun x => (algHom m x.det : ℂ_[p])) x‖ * B, by positivity, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB u hu) (norm_nonneg _)

theorem exists_under_twist_of_mem_mset (s : Bool) (h : ℕ) {χ : Kˣ →ₜ* ℂ_[p]ˣ} (alg : IsAlg χ) : ∃ h' c, ∀ g ∈ coefficientDominatingSet N K s h (integerWeights χ),
    Under (doms N K s h') c fun x => (χ x.det : ℂ_[p])⁻¹ • g x := by
  let ψ : Chars Kˣ ℂ_[p] := algHom (integerWeights χ) / χ
  have af : Chars.Affinoid {ψ} := ⟨fun g => ⟨‖(ψ g : ℂ_[p])‖, by simp⟩, fun ε hε =>
    (Metric.tendsto_nhds.1 ((Units.continuous_val.comp (map_continuous ψ)).tendsto 1) ε hε).mono fun g h' => by
      simpa [dist_eq_norm] using h'.le⟩
  have z : ∀ χ' ∈ ({ψ} : Set (Chars Kˣ ℂ_[p])), ∀ σ ∈ cmType K s, wt (⇑χ') σ = 0 := by
    rintro _ rfl σ -
    rw [wt_div, alg, (isAlg_algHom _).1, (isAlg_algHom _).2, sub_self]
  obtain ⟨h', le, k⟩ := ((eventually_ge_atTop h).and (under_char (N := N) af z)).exists
  refine ⟨h', 1 * 1, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine BoundedFunctionSets.of_eq (BoundedFunctionSets.under_doms_smul (k ψ rfl) ((Under.of_mem hu).under_doms_mono le)) fun x => ?_
  by_cases m : x ∈ Vec.cpt K N
  · simp only [Set.indicator_of_mem m, smul_eq_mul, ψ]
    change (algHom (integerWeights χ) x.det / χ x.det).val * _ = _
    rw [Units.val_div_eq_div_val]; ring
  · simp [Set.indicator_of_notMem m]

variable (F : Model 𝔈 K)

def twistedDiracSum (N : ℕ) (s : Bool) (F : Model 𝔈 K) (x : Vec.Pt K) (γ : Pole p (F.Idx N)) (n : ℕ) : GL (Fin N) K →₀ ℂ_[p] :=
  (dirac N F s n).sum fun g v => Finsupp.single g (v (scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) γ) * (x.χ g.det : ℂ_[p])⁻¹)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ_[p] V]

theorem twistedDiracSum_sum (s : Bool) (x : Vec.Pt K) (γ : Pole p (F.Idx N)) (n : ℕ) (f : GL (Fin N) K → V) :
    ((twistedDiracSum N s F x γ n).sum fun g z => z • f g) =
      (dirac N F s n).sum fun g v => v (scalePole (-(2 * ((x.n / 2 : ℕ) : ℤ))) γ) • (x.χ g.det : ℂ_[p])⁻¹ • f g := by
  rw [twistedDiracSum, sum_weight]
  exact Finsupp.sum_congr fun _ _ => mul_smul ..

theorem twistedDiracSum_cauchy [CompleteSpace V] (s : Bool) (x : Vec.Pt K) (γ : Pole p (F.Idx N)) (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ m ≥ k, ∀ n ≥ k, ∀ c (f : GL (Fin N) K → V), Under (doms N K s h) c (fun g => (x.χ g.det : ℂ_[p])⁻¹ • f g) →
      ‖((twistedDiracSum N s F x γ m).sum fun g z => z • f g) - (twistedDiracSum N s F x γ n).sum fun g z => z • f g‖ ≤ c * ε := by
  obtain ⟨k, hk⟩ := DistributionRules.cauchy N h F s V hε
  refine ⟨k, fun m hm n hn c f u => ?_⟩
  rw [twistedDiracSum_sum, twistedDiracSum_sum]
  exact hk m hm n hn c _ u _

end ArtinAllFieldsProofs.AnalyticCoefficientValues.SymU_Core.DiracSumConvergence
