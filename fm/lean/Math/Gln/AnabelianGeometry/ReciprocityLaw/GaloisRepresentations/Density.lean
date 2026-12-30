import Gln.AnabelianGeometry.ReciprocityLaw.IntermediateStatements
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.DensityPrimes

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
open NumberField IsDedekindDomain Filter Topology Asymptotics

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace Density

theorem tendsto_div_iff {α : Type} {l : Filter α} {f g u : α → ℝ} (hu : Tendsto u l atTop)
    (h : ∀ᶠ x in l, f x + g x = u x) : Tendsto (fun x => f x / u x) l (𝓝 1) ↔ g =o[l] u := by
  refine (isEquivalent_iff_tendsto_one (hu.eventually_ne_atTop 0)).symm.trans
    (Iff.trans (isLittleO_congr ?_ .rfl) isLittleO_neg_left)
  exact h.mono fun x hx => by simp [← hx]

theorem isLittleO_of_le {α : Type} {l : Filter α} {f g u : α → ℝ} {c d : ℝ} (hu : Tendsto u l atTop)
    (hg : g =o[l] u) (h : ∀ᶠ x in l, |f x| ≤ c * g x + d) : f =o[l] u :=
  (IsBigO.of_norm_eventuallyLE (f := f) (g := fun x => c * g x + d) h).trans_isLittleO
    ((hg.const_mul_left c).add ((isLittleO_const_id_atTop d).comp_tendsto hu))

theorem primeIdealZetaSum_eq (S : Set (Place K)) : S.primeIdealZetaSum = series (placeNorm K) S :=
  funext S.primeIdealZetaSum_def

theorem naturalDensityOne_iff (h : IntegralRep.Main) (S : Set (Place K)) :
    NaturalDensityOne S ↔ count (placeNorm K) Sᶜ =o[atTop] count (placeNorm K) .univ := by
  rw [← tendsto_div_iff (tendsto_count K h) (.of_forall (count_add_count_compl _ S))]
  simp [NaturalDensityOne, count]

theorem hasDirichletDensity_one_iff (h : IntegralRep.Main) (S : Set (Place K)) :
    S.HasDirichletDensity 1 ↔ series (placeNorm K) Sᶜ =o[𝓝[>] 1] series (placeNorm K) .univ := by
  refine tendsto_div_iff (f := series (placeNorm K) S) (tendsto_series K h) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (Summable.tsum_add_tsum_compl (f := fun v => (placeNorm K v : ℝ) ^ (-s))
    ((converges S).summable s hs) ((converges Sᶜ).summable s hs)).trans (tsum_univ _).symm

theorem exists_count_compl_le {S : Set (Place K)} {T : Set (Place L)}
    (hT : ∀ᶠ w in cofinite, w ∈ placesOver L S → w ∈ T) :
    ∃ (n : ℕ) (d : ℝ), ∀ x, count (placeNorm L) Tᶜ x ≤ n * count (placeNorm K) Sᶜ x + d := by
  obtain ⟨d, hd⟩ := exists_count_le_of_cofinite (N := placeNorm L) (S := Tᶜ)
    (S' := (placesOver L S)ᶜ) (hT.mono fun _ => mt)
  refine ⟨Module.finrank (𝓞 K) (𝓞 L), d, fun x => (hd x).trans ?_⟩
  gcongr
  refine count_le_mul_count (fun w : Place L => w.under (𝓞 K)) _ ?_ (fun w => ?_) (fun v t ht => ?_) x
  · exact fun w hw hv => hw ⟨_, hv, ⟨rfl⟩⟩
  · exact (Nat.le_self_pow (w.asIdeal.inertiaDeg_pos (𝓞 K)).ne' _).trans_eq
      (Ideal.absNorm_pow_inertiaDeg (w.asIdeal.under (𝓞 K)) w.asIdeal)
  · exact card_le_finrank (R := 𝓞 K) v t fun w hw => congrArg HeightOneSpectrum.asIdeal (ht w hw)

end Density

open Density

theorem density (h : IntegralRep.Main) : Step.Density where
  natural K L _ _ _ _ _ S T hS hT := by
    rw [naturalDensityOne_iff h] at hS ⊢
    obtain ⟨n, d, hd⟩ := exists_count_compl_le hT
    exact isLittleO_of_le (tendsto_count L h)
      (hS.trans_isBigO ((count_isBigO_primes _).trans (primes_isBigO_count L h)))
      (.of_forall fun x => (abs_count ..).trans_le (hd x))
  dirichlet K L _ _ _ _ _ S T hS hT := by
    rw [hasDirichletDensity_one_iff h] at hS ⊢
    obtain ⟨n, d, hd⟩ := exists_count_compl_le hT
    exact isLittleO_of_le (tendsto_series L h)
      (hS.trans_isBigO ((converges _).isBigO (converges _).pos (tendsto_series L h)
        ((count_isBigO_primes _).trans (primes_isBigO_count L h))))
      (((converges _).series_le (converges _).pos n.cast_nonneg hd).mono
        fun s => (abs_series ..).trans_le)
  dirichlet_of_natural K _ _ S hS := (hasDirichletDensity_one_iff h S).2
    ((converges _).isLittleO (converges _).pos (tendsto_series K h)
      ((naturalDensityOne_iff h S).1 hS))
  univ K _ _ := (naturalDensityOne_iff h _).2 ((isLittleO_zero _ _).congr_left (by simp [count]))

theorem infinite_of_hasDirichletDensity (h : Step.Density) {S : Set (Place K)}
    (hS : S.HasDirichletDensity 1) : S.Infinite := by
  intro hf
  have h1 := h.dirichlet K K S ∅ hS (hf.eventually_cofinite_notMem.mono
    fun w hw ⟨v, hv, ho⟩ => hw (HeightOneSpectrum.ext (x := v) (y := w) ho.over ▸ hv))
  exact one_ne_zero (h1.dirichletDensity_eq.symm.trans NumberField.Set.dirichletDensity_empty)

theorem infinite_of_naturalDensityOne (h : Step.Density) {S : Set (Place K)}
    (hS : NaturalDensityOne S) : S.Infinite :=
  infinite_of_hasDirichletDensity h (h.dirichlet_of_natural K S hS)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois
