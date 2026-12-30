import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.ValueAtForm
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.F8E_7c
open ArtinGalois.Fam ArtinGaloisProofs.F8E_7c
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem exists_lim [CanP] (hLim : LevelPointsIntegralAndLimits) (hFin : HomotopyOperatorsFinite) (hO : CoefficientRingProperties) (hS : WeightRingProperties) {B : Base} (D : Datum B) (c : Coef B)
    {H : Type} (C : Cx D c H) (w : ℕ → RamanujanSelberg.Pl D.K) (n : ℕ) :
    ∃ e : AbstractLevelHeckeAlgebra D c n, ∀ (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ →
      EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) → C.OccursInDegree D.β (f.comp (prT D c n)) →
      Tendsto (fun m => f (aE D c n (w m))) NatHyperfilter₂ (𝓝 (f e)) := by
  obtain ⟨k, g, hg⟩ := hFin hO hS B D c H C n
  choose s hs using fun m => hg (aE D c n (w m))
  choose s0 hs0 using fun j => (hLim hO hS B D c n).2 (fun m => s m j)
  refine ⟨∑ j, algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s0 j) * g j, fun χ f hμ hEv hocc => ?_⟩
  have heq : ∀ m, f (aE D c n (w m)) = ∑ j, f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s m j)) * f (g j) := by
    intro m
    rw [eq_of_occurs_of_chainHomotopic f C D.β hocc _ _ (hs m), map_sum]
    simp only [map_mul]
  simp_rw [heq]
  rw [map_sum]
  simp only [map_mul]
  exact tendsto_finsetSum _ fun j _ => (hs0 j χ (f.comp (algebraMap _ _)) hμ hEv).mul_const _

theorem n_join_holds : N_join := by
  intro hLim hFin hEis _ hO hS _ hE hN B D c H C h0 χ φ y hμ hold hna
  obtain ⟨Hs, hSys, w, α, hnull, hfac, hnt⟩ := hna
  have hUF : (NatHyperfilter₂ : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  obtain ⟨ε, hε, hfreq⟩ : ∃ ε > 0, ∃ᶠ m in atTop, ε ≤ ‖ProperSubsetEulerProduct (α m)‖ := by
    by_contra hc
    apply hnt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have : ¬ ∃ᶠ m in atTop, ε ≤ ‖ProperSubsetEulerProduct (α m)‖ := fun h => hc ⟨ε, hε, h⟩
    rw [not_frequently] at this
    filter_upwards [this] with m hm
    rw [dist_zero_right]; exact lt_of_not_ge hm
  obtain ⟨σ, hσ, hσε⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hσt : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have hnull' : NullSeq (w ∘ σ) :=
    ⟨hnull.1.comp hσ.injective, fun m => hnull.2.1 (σ m), fun L hKL hfd hab => hσt.eventually (hnull.2.2 L hKL hfd hab)⟩
  choose e he using exists_lim hLim hFin hO hS D c C (w ∘ σ)
  let E : bT D c := fun n => e n
  have hEset : ∀ 𝔭 ∈ C.EisensteinPointSet, E ∈ 𝔭.asIdeal := by
    rintro 𝔭 ⟨n, χ', f, -, hμ', -, hEv, hEis', hocc, h𝔭⟩
    rw [h𝔭, RingHom.mem_ker]
    have hocc' : C.OccursInDegree D.β (f.comp (prT D c n)) := hocc
    have hint := norm_le_one_of_occurs_of_integral f C D.β hocc' (fun s => (hLim hO hS B D c n).1 χ' _ hμ' hEv s)
    have h1 := he n χ' f hμ' hEv hocc'
    have h2 := (hEis hO hE hN B D c n f (w ∘ σ) hint hEis' hnull').mono_left hUF
    exact tendsto_nhds_unique h1 h2
  have hclos : closure C.EisensteinPointSet ⊆ PrimeSpectrum.zeroLocus {E} :=
    closure_minimal (fun 𝔭 h𝔭 => by rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]; exact hEset 𝔭 h𝔭)
      (PrimeSpectrum.isClosed_zeroLocus _)
  intro hin
  have hyE : y E = 0 := by
    have := hclos hin
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at this
    exact this
  obtain ⟨-, fP, hev, hlim⟩ := hold
  have hsph : ArtinGalois.Aut.Sph φ := hSys.mono fun w ⟨a, ha, _⟩ => ⟨a, ha⟩
  have hval : ∀ n, IsForm n χ φ ∧ EvF n χ φ (fP n) →
      ε ≤ ‖fP n (e n)‖ ∧ Tendsto (fun m => ProperSubsetEulerProduct (α (σ m))) NatHyperfilter₂ (𝓝 (fP n (e n))) := by
    rintro n ⟨hF, hEv⟩
    have hocc := (h0.form n χ φ (fP n) ((fP n).comp (prT D c n)) hμ hF hsph hEv rfl).2.1
    have h1 := he n χ (fP n) hμ hEv.1 hocc
    have hev2 : ∀ᶠ m in NatHyperfilter₂, fP n (aE D c n ((w ∘ σ) m)) = ProperSubsetEulerProduct (α (σ m)) := by
      apply Filter.Eventually.filter_mono hUF
      have e1 := eventually_natCast_notMem_of_injective D.K (w ∘ σ) hnull'.1 (BadPlacesNormProduct D n) (Mz_ne_zero₂ D n)
      have ht : Tendsto (w ∘ σ) atTop cofinite := by rw [← Nat.cofinite_eq_atTop]; exact hnull'.1.tendsto_cofinite
      have e2 := ht.eventually hSys
      have e3 := hσt.eventually hfac
      filter_upwards [e1, e2, e3] with m h1 h2 h3
      obtain ⟨a, hsat, hHa⟩ := h2
      exact pi_val hO hE χ φ (fP n) hF hEv hsph ((w ∘ σ) m) h1 (hnull'.2.1 m) a hsat (α (σ m)) (hHa.symm.trans h3)
    have h2 : Tendsto (fun m => ProperSubsetEulerProduct (α (σ m))) NatHyperfilter₂ (𝓝 (fP n (e n))) := h1.congr' hev2
    exact ⟨ge_of_tendsto h2.norm (Filter.Eventually.of_forall fun m => hσε m), h2⟩
  obtain ⟨n0, hn0⟩ := hev.exists
  have hconst : ∀ᶠ n in NatHyperfilter₂, fP n0 (e n0) = fP n (e n) :=
    hev.mono fun n hn => tendsto_nhds_unique (hval n0 hn0).2 (hval n hn).2
  have hyE' : y E = fP n0 (e n0) := tendsto_nhds_unique (hlim E) (tendsto_const_nhds.congr' hconst)
  have := (hval n0 hn0).1
  rw [← hyE', hyE, norm_zero] at this
  linarith

end ArtinGalois.Fam.F8E_7c
