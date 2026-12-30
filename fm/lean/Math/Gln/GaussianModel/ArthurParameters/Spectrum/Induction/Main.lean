import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.GlobalParabolic
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.LocalParabolic

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArthurParameters
open NumberField IsDedekindDomain MeasureTheory Matrix Chevalley Cartan
open scoped AdeleRing ENNReal
variable {ι ι' n E : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [Field E] [NumberField E]
  {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C) (v : HeightOneSpectrum (𝓞 E)) {g : ι → ℂˣ} {z : ι → ℤ}

local notation "K" => HeightOneSpectrum.adicCompletion E v

namespace Chevalley
open _root_.ArthurParameters.Spectrum _root_.ArthurParameters.Spectrum.Induce

theorem finite_integral_orbit (x : _ ⧸ G.integral v) : (MulAction.orbit (G.integral v) x).Finite :=
  finite_cosets _ (G.isCompact_integral v) (G.isOpen_integral v) x

variable {G v σ}

theorem InSpectrum.enorm_le (h : G.InSpectrum v g) (ℓ c) (p : IsHecke (G.integral v) ℓ) (le : NormLe (G.integral v) (G.place v) (G.measure E) ℓ c) :
    ‖ℓ (G.planeWave v g)‖ₑ ≤ c := by
  obtain ⟨μ, f, _, _, wave, h⟩ := h
  obtain rfl := G.eq_measure μ
  obtain rfl := wave.eq
  exact enorm_le_of_approx (G.finite_integral_orbit v) (G.planeWave_mul_integral v g) h p le

theorem inSpectrum_of_norm_le
    (h : ∀ ℓ (c : NNReal), IsHecke (G.integral v) ℓ → NormLe (G.integral v) (G.place v) (G.measure E) ℓ c → ‖ℓ (G.planeWave v g)‖ ≤ c) : G.InSpectrum v g := by
  refine inSpectrum_of_lt G v (G.isPlaneWave v g) fun S ε pos => ?_
  obtain ⟨δ, pos, lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 pos
  obtain ⟨φ, p, m, near⟩ := exists_approx (G.finite_integral_orbit v) (G.planeWave_one v g) (fun x => funext (G.hecke_planeWave v g x)) h S
    (pow_pos (show (0 : ℝ) < δ from mod_cast pos) 2)
  refine ⟨φ, p.1, fun e => near.not_ge (.trans (by simp [e]) (Finset.sum_nonneg fun _ _ => sq_nonneg _)), m.eLpNorm_ne_top, p.2, fun x q => ?_⟩
  have := ((isHecke_cosetSum (G.finite_integral_orbit v) x).sub (IsHecke.one.mul (cosetSum (G.integral v) x (G.planeWave v g)))).1.memLp (π := G.place v) m
  rw [← mul_pow] at near
  refine lt_of_eq_of_lt (congrArg (eLpNorm · 2 _) (funext fun ω => ?_)) (((ENNReal.toReal_lt_toReal this.eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top m.eLpNorm_ne_top)).1 ?_).trans_le (mul_le_mul' lt.le le_rfl))
  · simp only [act, inv_one, map_one, one_smul]
    rfl
  · rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (near.trans_le' (le_trans (by rfl) (Finset.single_le_sum (fun _ _ => sq_nonneg _) q)))

theorem InSpectrum.induce (h : (G.levi σ).InSpectrum v (g ∘ σ)) (c : ι' → ℝ) (e : ∀ i, Real.log ‖(g i : ℂ)‖ = ∑ j, c j * C.A (σ j) i) :
    G.InSpectrum v g := by
  obtain ⟨𝒩, mono, weak, orbit⟩ := (isFactor G σ v).exists_norm (τ := ((G.levi σ).place v).comp (toLevi K G σ)) isClosed_horo (isSplit E G σ)
    (fun ρ => Subtype.ext (Units.ext (block_place G σ v ρ).symm)) (mem_of_away G σ v) (G.isCompact_integral v) (G.isOpen_integral v)
    (G.measure E) ((G.levi σ).measure E)
  have central {z} (p : C.IsDominant z ∧ ∀ j, C.A (σ j) ⬝ᵥ z = 0) : IsCentral (G.integral v) (horo K G σ) ((G.levi σ).integral v) (G.planeWave v g)
      ((G.levi σ).planeWave v (g ∘ σ)) (toLevi K G σ) ((G.levi σ).place v) ((G.levi σ).measure E) 𝒩 (G.transl v z) := by
    have le := mem_of_conj G σ v p.1 p.2
    refine ⟨fun ρ m => toLevi_mem G σ v (le ρ ρ.2 m), fun k m => ⟨_, toLevi_ofLevi k, ?_⟩, fun ρ => ?_, G.planeWave_ne_zero v g _, fun F i supp => ?_⟩
    · have : Commute (G.transl v z) (ofLevi G σ k).1 := Subtype.ext (levi_commute p.2 k.2 _).eq
      rw [this.inv_mul_cancel]
      exact ofLevi_mem G σ v m
    · obtain ⟨u, m, -, e⟩ := exists_mul_transl G σ v p.2 ρ
      rw [e, G.planeWave_mul v g z m, planeWave_levi, planeWave.eq_1 G, busemann_transl]
    · rw [orbit _ _ (pow_ne_zero _ (absNorm_ne_zero v)) (card_horo G σ v p.1 p.2) le F i supp, ← mul_assoc, norm_planeWave G σ v p.1 p.2 c e, one_mul]
  refine inSpectrum_of_norm_le fun _ _ p => (isWave G σ v).norm_le_of_parts p fun ℓ c p le μ => ?_
  obtain ⟨κ, z, N, ne, a, b, same⟩ := exists_central G σ v μ
  exact enorm_le_coe.1 ((isWave G σ v).enorm_part_le h.enorm_le ((G.levi σ).planeWave_mul_integral v _) p mono (weak ℓ c p.1 le) ne (central a) (central b) same)

variable (G v) in
theorem inSpectrum_of_tempered (h : ∀ i, ‖(g i : ℂ)‖ = 1) : G.InSpectrum v g := by
  refine InSpectrum.induce (σ := C.inclusion fun _ => False) ?_ 0 (by simp [h])
  exact ⟨Chevalley.measure _ E, fun _ => 1, inferInstance, inferInstance, by simp [IsPlaneWave],
    fun S ε pos => ⟨fun _ => 1, measurable_const, by simp [eLpNorm_const'], by simp, by simp [pos]⟩⟩

end Chevalley
end ArthurParameters
