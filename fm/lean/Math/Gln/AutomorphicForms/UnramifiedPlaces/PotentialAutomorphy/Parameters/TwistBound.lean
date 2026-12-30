import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.LFunctionLemmas
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.ConductorBound
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SizeOnLeftLines

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem s_twists : St_twists := by
  intro U one L _ _ Θ hE chars alg n n1 γ S₀ hγ rk
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨X, A, an⟩ := one L Z Θ N hE hA
  obtain ⟨e, he⟩ := Cmp.rat_places
  have hq v := (he v).1
  have size := B.s_size B.s_euler
  obtain ⟨ρ, φ, cφ, eφ, hρ, irr⟩ := ParameterTwists.par hA (alg ℚ).ip hq hγ rk
  obtain ⟨-, t, M, M0, fin⟩ := chars.2 (fun v => (γ v).prod) ((alg ℚ).dt γ hγ)
  have cn (z : Z) : ParameterTwists.Cone n (2 ^ (M * n) + 1) (t / n) (Z.pos z) (φ z) := by
    rw [eφ]; exact ParameterTwists.cone_of N hq ρ hρ n1 M0 fin z
  have cφ' : IsChar n (star φ : C(Z, ℂ)) := cφ.star
  obtain ⟨P₁, g₁⟩ := ParameterTwists.growthQ size an cφ cn hq
  obtain ⟨P₂, g₂⟩ := ParameterTwists.growthQ size an cφ' (fun z => (cn z).conj) hq
  obtain ⟨P, p₁, p₂, p₀⟩ : ∃ P : Finset Nat.Primes, P₁ ⊆ P ∧ P₂ ⊆ P ∧ ∀ v ∈ S₀, e v ∈ P :=
    ⟨P₁ ∪ (P₂ ∪ S₀.image e), Finset.subset_union_left, Finset.subset_union_left.trans Finset.subset_union_right,
      fun v hv => Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl ℚ), ∀ v, v ∈ S ↔ e v ∈ P := ⟨P.map e.symm.toEmbedding, by simp⟩
  choose r hr hr' using fun p => B.growth.list (s_uni _ (ρ (frob N p)))
  simp only [uni_card] at hr
  obtain ⟨a, ha⟩ : ∃ a : ℕ → Pl ℚ → ℂ, ∀ i v, a i v = if e v ∈ P then 0 else r (e v) i := ⟨_, fun _ _ => rfl⟩
  have nm (i v) : ‖a i v‖ = if e v ∈ P then 0 else 1 := by
    rw [ha]; split_ifs
    exacts [norm_zero, hr' _ _]
  have ls (v) (hv : e v ∉ P) : (Multiset.range n).map (a · v) = (ρ (frob N (e v))).val.charpoly.roots := by
    rw [← hr]; exact Multiset.map_congr rfl fun i _ => by rw [ha, if_neg hv]
  have pw (v) (hv : e v ∉ P) (j : ℕ) : ∑ i ∈ Finset.range n, a i v ^ j = φ (frob N (e v) ^ j) := by
    rw [eφ, map_pow, ← uni_pow, ← ls v hv, Multiset.map_map]; rfl
  replace g₁ := g₁ P a p₁ nm pw
  replace g₂ := g₂ P (fun i v => conj (a i v)) p₂ (fun i v => (norm_conj _).trans (nm i v)) fun v hv j =>
    (ParameterTwists.conj_sum (a · v) n j).trans (congrArg conj (pw v hv j))
  refine ⟨S, fun v hv => (hS v).2 (p₀ v hv), a, fun i v => by simp only [nm, hS], ?_, fun m hm => (eventually_ge_atTop 1).mono fun k hk => ?_⟩
  · filter_upwards [hρ, ev_notMem S] with v h hv
    exact (ls v (mt (hS v).2 hv)).trans (h _ (isFrobenius_frob N _))
  obtain ⟨C₁, g₁⟩ := g₁ m k hk
  obtain ⟨C₂, g₂⟩ := g₂ m k hk
  refine ⟨max C₁ C₂, ?_⟩
  rintro f β ef ⟨rfl, rf⟩ ro
  obtain ⟨wa, rfl⟩ := ParameterLFunctionLemmas.hasRoots (s_lr ℚ (U ℚ)) f β ef ro
  obtain ⟨σ, ψ, cψ, eψ, hσ, irr'⟩ := ParameterTwists.par (n := f.n) hA (alg ℚ).ip hq rf (ef.mono fun v hv => (FunctorialLifts₂.HasSatakeParameterAt.sat hv).1)
  have pa : Par f (eventually_cofinite.1 ef).toFinset (FunctorialLifts₂.sat f) := fun v hv => FunctorialLifts₂.HasSatakeParameterAt.sat (by simpa [FunctorialLifts₂.HasSatakeParameterAt] using hv)
  have tψ := irr' ((cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr ℚ).cuspCondition₂ _ _ ⟨⟨f, pa⟩, fun v hv => U ℚ f v _ (pa v hv)⟩).2
  have mψ : B.HasFrobeniusEigenvalues₂ (frob N) ψ (FunctorialLifts₂.sat f) := by
    filter_upwards [e.symm.injective.tendsto_cofinite.eventually hσ] with p h j
    obtain ⟨v, rfl⟩ := e.surjective p
    rw [e.symm_apply_apply] at h
    rw [(he v).2, ← h _ (isFrobenius_frob N _), FunctorialLifts₂.ps, uni_pow, ← map_pow, eψ]
  have ex := ParameterLFunctionLemmas.exact (U ℚ) an cψ wa mψ
  exact ⟨(g₁ ψ _ cψ (fun v => (ro v).1) ex (ParameterTwists.integral_mul_characters_ker_eq_zero cφ cψ (hm.imp (⟨·, tψ⟩) fun h => ⟨h.1, irr h.2⟩))).mono (le_max_left ..),
    (g₂ ψ _ cψ (fun v => (ro v).1) ex (ParameterTwists.integral_mul_characters_ker_eq_zero cφ' cψ (hm.imp (⟨·, tψ⟩) fun h => ⟨h.1, (irr h.2).star⟩))).mono (le_max_right ..)⟩

end UnramifiedPlaces.PotentialAutomorphy
