import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.PadicLogarithm
import Mathlib

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.b1_rank2
open Filter Topology

theorem core {F : Type} [NormedField F] {p : ℕ} [hp : Fact p.Prime] [Module ℚ_[p] F] [ContinuousSMul ℚ_[p] F]
    {ι : Type} [Fintype ι] (U : Subgroup Fˣ) (L : U →* Multiplicative F) (hn1 : ∀ u ∈ U, ‖(u : F)‖ = 1)
    (hL : ∀ u : U, ‖(L u).toAdd‖ = ‖(u.1 : F) - 1‖) (b : Module.Basis ι ℚ_[p] F) (u : ι → U)
    (hb : ∀ j, (L (u j)).toAdd = b j) (f : Fˣ → ℚ_[p]) (hadd : ∀ x y, f (x * y) = f x + f y)
    (hc : Continuous f) (h0 : ∀ j, f (u j) = 0) (x : U) : f x = 0 := by
  let Fm : Fˣ →* Multiplicative ℚ_[p] := MonoidHom.mk' (fun x => Multiplicative.ofAdd (f x)) fun x y => by
    rw [hadd]; rfl
  have fzpow : ∀ (y : Fˣ) (n : ℤ), f (y ^ n) = n * f y := fun y n => by
    have := congrArg Multiplicative.toAdd (map_zpow Fm y n)
    simpa [Fm, zsmul_eq_mul] using this
  have Lzpow : ∀ (y : U) (n : ℤ), (L (y ^ n)).toAdd = (n : ℚ_[p]) • (L y).toAdd := fun y n => by
    rw [map_zpow, toAdd_zpow, Int.cast_smul_eq_zsmul]
  set c := b.repr (L x).toAdd
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ j, ‖c j‖) (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  have ha : ∀ j, ‖(p : ℚ_[p]) ^ N * c j‖ ≤ 1 := fun j => by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos (by exact_mod_cast hp.out.pos) N), mul_one]
    exact ((Finset.single_le_sum (fun j _ => norm_nonneg (c j)) (Finset.mem_univ j)).trans hN.le)
  let a : ι → ℤ_[p] := fun j => ⟨(p : ℚ_[p]) ^ N * c j, ha j⟩
  have hs : ∀ j, ∃ s : ℕ → ℤ, Tendsto (fun t => ((s t : ℤ) : ℤ_[p])) atTop (𝓝 (a j)) := fun j => by
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_seq_limit.1 ((PadicInt.denseRange_intCast (p := p)).closure_eq ▸ Set.mem_univ (a j) :
      a j ∈ closure (Set.range (Int.cast : ℤ → ℤ_[p])))
    choose s' hs' using hs1
    exact ⟨s', by simpa [hs'] using hs2⟩
  choose s hs using hs
  let y : ℕ → U := fun t => ∏ j, u j ^ (s j t)
  let z : U := x ^ (p ^ N)
  have fy : ∀ t, f (y t) = 0 := fun t => by
    have := congrArg Multiplicative.toAdd (map_prod (Fm.comp U.subtype) (fun j => u j ^ (s j t)) Finset.univ)
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at this
    change f ((y t : U) : Fˣ) = 0
    have e1 : Multiplicative.toAdd (Fm ((y t : U) : Fˣ)) = f ((y t : U) : Fˣ) := rfl
    rw [← e1, this, toAdd_prod]
    refine Finset.sum_eq_zero fun j _ => ?_
    show f (((u j ^ s j t : U) : Fˣ)) = 0
    rw [Subgroup.coe_zpow, fzpow, h0, mul_zero]
  have Ly : ∀ t, (L (y t)).toAdd = ∑ j, ((s j t : ℤ) : ℚ_[p]) • b j := fun t => by
    simp only [y, map_prod, toAdd_prod, Lzpow, hb]
  have Lz : (L z).toAdd = ∑ j, ((a j : ℤ_[p]) : ℚ_[p]) • b j := by
    have e : (L z).toAdd = ((p ^ N : ℕ) : ℤ) • (L x).toAdd := by
      rw [show z = x ^ ((p ^ N : ℕ) : ℤ) from (zpow_natCast x (p ^ N)).symm, map_zpow, toAdd_zpow]
    rw [e, ← b.sum_repr (L x).toAdd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ_[p], smul_smul]
    simp [a, c]
  have tL : Tendsto (fun t => (L (y t)).toAdd) atTop (𝓝 (L z).toAdd) := by
    simp only [Ly, Lz]
    refine tendsto_finsetSum _ fun j _ => ?_
    have : Tendsto (fun t => ((s j t : ℤ) : ℚ_[p])) atTop (𝓝 ((a j : ℤ_[p]) : ℚ_[p])) := by
      have hcont : Continuous (fun x : ℤ_[p] => (x : ℚ_[p])) := continuous_subtype_val
      have := (hcont.tendsto _).comp (hs j)
      exact this.congr fun t => by simp
    exact this.smul_const _
  have dist_eq : ∀ t, ‖((y t : Fˣ) : F) - ((z : Fˣ) : F)‖ = ‖(L (y t)).toAdd - (L z).toAdd‖ := fun t => by
    have e1 : (L (y t)).toAdd - (L z).toAdd = (L (y t * z⁻¹)).toAdd := by
      rw [map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
    rw [e1, hL]
    have hz := hn1 _ z.2
    have e2 : (((y t * z⁻¹ : U) : Fˣ) : F) - 1 = (((y t : Fˣ) : F) - ((z : Fˣ) : F)) * ((z : Fˣ) : F)⁻¹ := by
      have : ((z : Fˣ) : F) ≠ 0 := (z : Fˣ).ne_zero
      push_cast; field_simp
    rw [e2, norm_mul, norm_inv, hz, inv_one, mul_one]
  have tF : Tendsto (fun t => ((y t : Fˣ) : F)) atTop (𝓝 ((z : Fˣ) : F)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [dist_eq]
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact tL
  have tU : Tendsto (fun t => ((y t : Fˣ))) atTop (𝓝 (z : Fˣ)) :=
    Units.isEmbedding_val₀.tendsto_nhds_iff.2 tF
  have fz : f (z : Fˣ) = 0 := tendsto_nhds_unique ((hc.tendsto _).comp tU) (by simp [Function.comp_def, fy])
  have : f (z : Fˣ) = ((p ^ N : ℕ) : ℤ) * f x := by
    rw [← fzpow, zpow_natCast]; rfl
  rw [fz] at this
  have hne : (((p ^ N : ℕ) : ℤ) : ℚ_[p]) ≠ 0 := by
    exact_mod_cast pow_ne_zero N hp.out.ne_zero
  exact (mul_eq_zero.1 this.symm).resolve_left hne

end ArtinGaloisProofs.b1_rank2
