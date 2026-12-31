import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
import Gln.AnabelianGeometry.Foundations.Curves.KummerCover.PlaceRestriction
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LtL_Kcd_C
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LtL_Kcd_A PadicSections.G.LtL_Kcd_B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem mem_of_near {k L : Type} [Field k] [Field L] [Algebra k L] (R : HPlace k L) {x : L} {a : k}
    (h : R.1.valuation (x - algebraMap k L a) < 1) : x ∈ R.1 := by
  have e : x = (x - algebraMap k L a) + algebraMap k L a := by ring
  rw [e]; exact add_mem ((R.1.valuation_le_one_iff _).1 h.le) (R.2.1 a)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
  {b : ConstantFieldWithResidueMap l Ω κ}

theorem red_zero (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  rw [red_of M i (zero_mem _)]; exact map_zero _

theorem down (M : GaussModel b F) (M' : GaussModel b F') (q : F →ₐ[Ω] F') (ht : M'.t = q M.t) (j : Fin M'.n) :
    ∃ i, M.V i = (M'.V j).comap q.toRingHom := by
  apply (M.ff.2.2.2 _).1
  have hG := gs M' j
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · rw [ValuationSubring.mem_comap]
    change q (algebraMap Ω F c) ∈ M'.V j ↔ _
    rw [q.commutes]; exact hG.1 c
  · have h1 := hG.2 c hc
    have e : q.toRingHom (M.t - algebraMap Ω F c) = M'.t - algebraMap Ω F' c := by
      change q (M.t - algebraMap Ω F c) = _
      rw [map_sub, q.commutes, ht]
    have hne : M.t - algebraMap Ω F c ≠ 0 := by
      intro h0; rw [h0, map_zero] at e; rw [← e] at h1; rw [map_zero] at h1; exact zero_ne_one h1
    rw [cm_one _ _ hne, e]; exact h1

theorem Gs_comap (M' : GaussModel b F') (σ : F' →ₐ[Ω] F') (hσt : σ M'.t = M'.t) (j : Fin M'.n) :
    LiesOverGaussPoint₂ b M'.t ((M'.V j).comap σ.toRingHom) := by
  have hG := gs M' j
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · rw [ValuationSubring.mem_comap]; change σ (algebraMap Ω F' c) ∈ M'.V j ↔ _; rw [σ.commutes]; exact hG.1 c
  · have h1 := hG.2 c hc
    have e : σ.toRingHom (M'.t - algebraMap Ω F' c) = M'.t - algebraMap Ω F' c := by
      change σ (M'.t - algebraMap Ω F' c) = _; rw [map_sub, σ.commutes, hσt]
    have hne : M'.t - algebraMap Ω F' c ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    rw [cm_one _ _ hne, e]; exact h1

theorem zeta (M : GaussModel b F) (M' : GaussModel b F') (q : F →ₐ[Ω] F') (p : ℕ) (hp : p.Prime) (ze : b.O) (hze : IsPrimitiveRoot ze.1 p)
    (f : F) (th : F') (hth : th ^ p = q f) (i : Fin M.n) (j : Fin M'.n) (hij : M.V i = (M'.V j).comap q.toRingHom) (y : F)
    (hy : (M.V i).valuation (y ^ p / f - 1) < 1) :
    ∃ ζ : b.O, ζ ^ p = 1 ∧ (M'.V j).valuation (th / q y - algebraMap Ω F' ζ.1) < 1 := by
  have h1 : (M'.V j).valuation (q (y ^ p / f) - 1) < 1 := by
    rw [hij, cm_lt] at hy; simpa using hy
  have h2 := inv_near _ h1
  have hu : (th / q y) ^ p = (q (y ^ p / f))⁻¹ := by
    rw [div_pow, hth, map_div₀, map_pow, inv_div]
  have hZ : IsPrimitiveRoot (algebraMap Ω F' ze.1) p := hze.map_of_injective (algebraMap Ω F').injective
  have hprod := congrArg (Polynomial.eval (th / q y)) (X_pow_sub_one_eq_prod hp.pos hZ)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod,
    Polynomial.eval_C] at hprod
  rw [← hu, hprod] at h2
  obtain ⟨ξ, hξ, hv⟩ := prod_lt _ _ _ h2
  have hξ1 : ξ ^ p = 1 := (Polynomial.mem_nthRootsFinset hp.pos (1 : F')).1 hξ
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k, -, hk⟩ := hZ.eq_pow_of_pow_eq_one hξ1
  refine ⟨ze ^ k, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul]
    have : ze ^ p = 1 := Subtype.ext (by simpa using hze.pow_eq_one)
    rw [this, one_pow]
  · have : algebraMap Ω F' (ze ^ k).1 = ξ := by rw [← hk]; simp
    rw [this]; exact hv
end
end PadicSections.G.LtL_Kcd_C
