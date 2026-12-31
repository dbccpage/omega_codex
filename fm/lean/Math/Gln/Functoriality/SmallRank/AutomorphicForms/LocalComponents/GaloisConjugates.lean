import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
open NumberField Filter WithZero IsDedekindDomain
open scoped Classical Topology
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section ex
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {c : K →+* L} {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
theorem le_exp_neg_one {γ : ℤᵐ⁰} (h : γ < 1) : γ ≤ exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← exp_log h0] at h ⊢
    rw [← exp_zero, exp_lt_exp] at h
    rw [exp_le_exp]; omega
theorem liesOver_of_continuous_extension {f : WeilDeligneTheory.F.FinitePlaceCompletion v →+* WeilDeligneTheory.F.FinitePlaceCompletion w} (hf : WeilDeligneTheory.F.Ex c f) : WeilDeligneTheory.F.PlaceLiesOverAlong₂ c v w := by
  have hle : v.asIdeal ≤ w.asIdeal.comap (RingOfIntegers.mapRingHom c) := fun a ha => by
    rw [Ideal.mem_comap, ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w]
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K) v] at ha
    set x : WeilDeligneTheory.F.FinitePlaceCompletion v := algebraMap K _ (algebraMap (𝓞 K) K a)
    have hx : Valued.v x ≤ exp (-1) := le_exp_neg_one (by rw [WeilDeligneTheory.F.val_alg]; exact ha)
    have hU : f ⁻¹' {y | Valued.v y ≤ exp (-1)} ∈ 𝓝 (0 : WeilDeligneTheory.F.FinitePlaceCompletion v) :=
      hf.1.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact (WeilDeligneTheory.F.open_le w (-1)).mem_nhds (by simp))
    obtain ⟨m, hm⟩ := WeilDeligneTheory.F.small v hU
    set N : ℕ := (-m).toNat + 1
    have hN : Valued.v (x ^ N) ≤ exp m := by
      rw [map_pow]
      refine (pow_le_pow_left₀ zero_le hx N).trans ?_
      rw [← WithZero.exp_nsmul, exp_le_exp]; simp [N]; omega
    have h1 := hm _ hN
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_pow] at h1
    have e : f x = algebraMap L (WeilDeligneTheory.F.FinitePlaceCompletion w) (algebraMap (𝓞 L) L (RingOfIntegers.mapRingHom c a)) := hf.2 _
    rw [e, WeilDeligneTheory.F.val_alg] at h1
    by_contra hc
    have := one_le_pow₀ (n := N) (not_lt.1 hc)
    exact absurd (this.trans h1) (by rw [← exp_zero, exp_le_exp]; omega)
  exact ((v.isMaximal.eq_of_le (Ideal.comap_ne_top _ w.isPrime.ne_top) hle)).symm
end ex
def pullR {x y : Pt} (f : y.K →+* x.K) {m : ℕ} (ρ : Rp (GLv (Fin m) x.v)) : Rp (GLv (Fin m) y.v) :=
  ⟨ρ.Y, ρ.π.comp (Matrix.GeneralLinearGroup.map f)⟩
theorem pull_cl {x y : Pt} (f : y.K →+* x.K) {m : ℕ} (ρ : Rp (GLv (Fin m) x.v)) :
    pull f (cl ρ) = cl (pullR f ρ) := by
  obtain ⟨e, E, hE⟩ := LocalHarmonicAnalysis.LinkedSegments.cl_eq.1 (LocalHarmonicAnalysis.LinkedSegments.cl_out (cl ρ))
  refine LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨e, E, fun g y => ?_⟩
  have := hE (Matrix.GeneralLinearGroup.map f g) y
  refine Eq.trans ?_ this
  congr 2
variable {k : Fld} [NumberField k] {n : ℕ}
theorem isConj_galoisConj (π : Cusp k (Fin n)) (σ : k ≃+* k) : IsConj σ (π.cj σ) π := by
  have h := (LocalCoefficients.conj k k σ n).2 π
  unfold Cusp.cj; rw [dif_pos h.exists]; exact h.exists.choose_spec
theorem localComponent_galoisConj (π : Cusp k (Fin n)) (σ : k ≃+* k) (v : AutomorphicTensorProduct.Pl k) :
    (∃ e, IsSplitCompletionIso σ.toRingHom (below σ.toRingHom v) v e) ∧ ∀ u e, IsSplitCompletionIso σ.toRingHom u v e →
      localComponentClass (π.cj σ) u = pull e.toRingHom (localComponentClass π v) := by
  refine ⟨?_, fun u e he => ?_⟩
  · obtain ⟨c, hc, hc', -⟩ := LocalCoefficients.locConj k k σ n (π.cj σ) π (below σ.toRingHom v) v (isConj_galoisConj π σ) fun a => by
      rw [BaseChangeAndInduction.below_spec, Ideal.mem_comap]
    exact ⟨c, hc.continuous, hc'⟩
  · have ho := liesOver_of_continuous_extension he
    obtain ⟨c, hc, hc', hl⟩ := LocalCoefficients.locConj k k σ n (π.cj σ) π u v (isConj_galoisConj π σ) fun a => by
      rw [← Ideal.mem_comap]; exact (congrArg (a ∈ ·) ho).to_iff.symm
    have : c.toRingHom = e.toRingHom := WeilDeligneTheory.F.Ex.uniq (c := σ.toRingHom) (f := c.toRingHom) ⟨hc.continuous, fun a => hc' a⟩ he
    rw [loc_uniq _ u hl]
    rw [this]; exact (pull_cl (x := ptV k v) (y := ptV k u) e.toRingHom (π.loc v)).symm
end BaseChangeAndInduction.CuspFormLocalComponents₂
