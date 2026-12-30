import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.FrameExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.CoefficientEnlargement
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.CompleteNakayama
set_option autoImplicit false
set_option linter.style.haveILetI false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r15_1
open ArtinGalois.ReciprocityTheoremAssembly

theorem eq_of_mem_pow {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x y : R)
    (h : ∀ n : ℕ, x - y ∈ maximalIdeal R ^ n) : x = y :=
  sub_eq_zero.1 (ArtinGaloisProofs.AdicCompletionFacts.eq_zero_of_mem_pow (maximalIdeal R) h)

theorem padic_hom_ext {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsO p O] (f g : ℤ_[p] →+* O) :
    f = g := by
  ext x
  refine eq_of_mem_pow _ _ fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
  have hx : x = (x.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * y := by rw [← hy]; ring
  have e : f x - g x = (p : O) ^ n * (f y - g y) := by
    rw [hx]; simp only [map_add, map_natCast, map_mul, map_pow]; ring
  rw [e]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ArtinGaloisProofs.r14_0.natCast_mem_max p O) n)

variable {p : ℕ} [Fact p.Prime] {O O' : Type} [CommRing O] [IsO p O] [CommRing O'] [IsO p O'] {ι : O →+* O'}

include p

theorem incl_finite (ι : O →+* O') : ι.Finite := by
  refine RingHom.Finite.of_comp_finite (f := algebraMap ℤ_[p] O) ?_
  rw [padic_hom_ext (ι.comp _) (algebraMap ℤ_[p] O'), RingHom.finite_algebraMap]
  exact IsO.fin

theorem incl_local (hι : Function.Injective ι) : IsLocalHom ι :=
  (incl_finite ι).to_isIntegral.isLocalHom hι

theorem map_finite (m : ℕ) (hι : ι.Finite) : (MvPowerSeries.map (σ := Fin m) ι).Finite := by
  letI := ι.toAlgebra
  letI := (MvPowerSeries.map (σ := Fin m) ι).toAlgebra
  have : Module.Finite O O' := hι
  obtain ⟨r, b, hb⟩ := Module.Finite.exists_fin (R := O) (M := O')
  have hc : ∀ x : O', ∃ c : Fin r → O, ∑ j, c j • b j = x := fun x =>
    (Submodule.mem_span_range_iff_exists_fun O).1 (hb ▸ Submodule.mem_top)
  choose c hc using hc
  classical
  refine ⟨⟨Finset.univ.image fun j => MvPowerSeries.C (b j), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Submodule.mem_span_range_iff_exists_fun]
  let g : Fin r → MvPowerSeries (Fin m) O := fun j n => c (MvPowerSeries.coeff n f) j
  refine ⟨g, ?_⟩
  ext n
  conv_rhs => rw [← hc (MvPowerSeries.coeff n f)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show MvPowerSeries.coeff n (MvPowerSeries.map ι (g j) * MvPowerSeries.C (b j)) = ι _ * b j
  rw [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_map]
  rfl

theorem map_local (m : ℕ) (hι : Function.Injective ι) : IsLocalHom (MvPowerSeries.map (σ := Fin m) ι) := by
  have := incl_local hι
  refine ⟨fun f hf => ?_⟩
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at hf ⊢
  rw [MvPowerSeries.constantCoeff_map] at hf
  exact isUnit_of_map_unit ι _ hf

theorem univ_map (d : ℕ) (hι : Function.Injective ι)
    {θ : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ} (hθ : IsUniv θ) :
    IsUniv ((Units.map (MvPowerSeries.map ι).toMonoidHom).comp θ) := by
  have := map_local d hι
  refine ⟨fun i => ?_, fun x n => ?_⟩
  · simp [hθ.1 i]
  · obtain ⟨y, hy, hyn⟩ := hθ.2 x n
    refine ⟨MvPowerSeries.map ι y, by simp [← hy], ?_⟩
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hyn ⊢
    have h := Ideal.mem_map_of_mem (MvPowerSeries.map ι) hyn
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono (((local_hom_TFAE (MvPowerSeries.map ι)).out 1 3).1 this) n h

theorem univ_unique (d : ℕ) {θ θ' : Multiplicative (Fin d → ℤ_[p]) →* (MvPowerSeries (Fin d) O)ˣ}
    (h : IsUniv θ) (h' : IsUniv θ') : θ = θ' := by
  refine MonoidHom.ext fun x => Units.ext (eq_of_mem_pow _ _ fun n => ?_)
  choose y hy using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec n ((Multiplicative.toAdd x) i))
  have hx : x = (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ_[p]) : Fin d → ℤ_[p])) ^
      ((Multiplicative.toAdd x) i).appr n) * (Multiplicative.ofAdd y) ^ p ^ n := by
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_mul, toAdd_prod, toAdd_pow, toAdd_ofAdd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    simp [Pi.single_apply, ← hy i]
  rw [hx]
  simp only [map_mul, map_prod, map_pow, Units.val_mul, Units.coe_prod, Units.val_pow_eq_pow_val, h.1, h'.1]
  rw [← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨a, ha, han⟩ := h.2 (Multiplicative.ofAdd y) n
  obtain ⟨b, hb, hbn⟩ := h'.2 (Multiplicative.ofAdd y) n
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at han hbn
  simp only [map_pow, Units.val_pow_eq_pow_val] at ha hb
  rw [← sub_sub_sub_cancel_right _ _ (1 : MvPowerSeries (Fin d) O), ha, hb]
  exact Ideal.sub_mem _ han hbn

end ArtinGaloisProofs.r15_1
