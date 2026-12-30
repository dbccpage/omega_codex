import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusConjugation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FiniteLevel

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem eqv_aux (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) [CharP D.Om p]
    (hR : DensityEvaluationRootConditions p l D) (io : D.Om → Cl K) (hio : IsEquivariantConstantEmbedding p D io) {m b : ℕ} {be : D.Om}
    (hbe : be ∈ LevelCompositumField l D m b) (h0 : be ≠ 0) (s : GK K) (f : GK K → Cl K)
    (hf : IsFiniteOrderGaloisCharacter p l D io m b be f) :
    s • be ∈ LevelCompositumField l D m b ∧ s • be ≠ 0 ∧
      IsFiniteOrderGaloisCharacter p l D io m b (s • be) (fun g => s (f (s⁻¹ * g * s))) := by
  have hO := hR.2.1
  have hconj : ∀ g ∈ GLa l D m b, s⁻¹ * g * s ∈ GLa l D m b := fun g hg =>
    inv_conj_mem_levelGroup hO s hg
  obtain ⟨hmul, ⟨N, ⟨hNle, hNo, hNn⟩, hN1⟩, hpow, hfr⟩ := hf
  refine ⟨smul_mem_levelField hO s hbe, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    rw [← inv_smul_smul s be, h, smul_zero]
  · intro g hg h hh
    have e : s⁻¹ * (g * h) * s = (s⁻¹ * g * s) * (s⁻¹ * h * s) := by group
    simp only
    rw [e, hmul _ (hconj g hg) _ (hconj h hh), map_mul]
  · refine ⟨N.comap (MulAut.conj s⁻¹).toMonoidHom, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Subgroup.mem_comap] at hx
      have hx' : s⁻¹ * x * s ∈ GLa l D m b := by
        have := hNle hx
        simpa using this
      have := conj_mem_levelGroup hO s hx'
      have e : s * (s⁻¹ * x * s) * s⁻¹ = x := by group
      rwa [e] at this
    · rw [Subgroup.coe_comap]
      have hc : Continuous (fun x : GK K => s⁻¹ * x * s⁻¹⁻¹) :=
        (continuous_const.mul continuous_id).mul continuous_const
      exact hNo.preimage hc
    · intro g hg x hx
      rw [Subgroup.mem_comap] at hx ⊢
      change s⁻¹ * x * s⁻¹⁻¹ ∈ N at hx
      change s⁻¹ * (g * x * g⁻¹) * s⁻¹⁻¹ ∈ N
      rw [inv_inv] at hx ⊢
      have := hNn (s⁻¹ * g * s) (hconj g hg) _ hx
      have e : s⁻¹ * (g * x * g⁻¹) * s =
          (s⁻¹ * g * s) * (s⁻¹ * x * s) * (s⁻¹ * g * s)⁻¹ := by group
      rwa [e]
    · intro g hg
      rw [Subgroup.mem_comap] at hg
      change s⁻¹ * g * s⁻¹⁻¹ ∈ N at hg
      rw [inv_inv] at hg
      simp only
      rw [hN1 _ hg, map_one]
  · intro g hg
    simp only
    rw [← map_pow, hpow _ (hconj g hg), map_one]
  · intro i hsbe hFb
    obtain ⟨_, _, hRst, _, hev⟩ := hR.2.2.1
    have hbei : be ∈ D.R i := by
      have := hRst i s⁻¹ _ hsbe
      rwa [inv_smul_smul] at this
    obtain ⟨S0, hS0, hP0⟩ := hfr i hbei hFb
    obtain ⟨S1, hS1, hP1⟩ := hev i
    refine ⟨S0 ∪ S1, hS0.union hS1, ?_⟩
    intro u hu hbu ph hph n hFr z hz hzeq
    have hu' : act s⁻¹ u ∈ D.PL := hR.1.2.1 s⁻¹ u hu
    have hbu' : below (act s⁻¹ u) = below u := below_act₄ s⁻¹ u
    obtain ⟨_, _, _, _, heqv⟩ := hP1 (act s⁻¹ u) hu' (by rw [hbu']; exact fun h => hbu (Or.inr h))
    have hz' : s⁻¹ • z ∈ rootsField D.Om l b := rootsField_smul_mem b s⁻¹ hz
    have hzR : s⁻¹ • z ∈ D.R i := hFb _ hz'
    have e1 : D.ev i u z = s (D.ev i (act s⁻¹ u) (s⁻¹ • z)) := by
      have := heqv s (s⁻¹ • z) hzR
      rwa [act_act_inv₃, smul_inv_smul] at this
    have e2 : D.ev i u (s • be) = s (D.ev i (act s⁻¹ u) be) := by
      have := heqv s be hbei
      rwa [act_act_inv₃] at this
    have e3 : D.ev i (act s⁻¹ u) (s⁻¹ • z) =
        D.ev i (act s⁻¹ u) be ^ ((p ^ n - 1) / (Qb l D b - 1)) := by
      apply s.injective
      rw [← e1, map_pow, ← e2]
      exact hzeq
    have key := hP0 (act s⁻¹ u) hu' (by rw [hbu']; exact fun h => hbu (Or.inl h))
      (s⁻¹ * ph * s) (hconj ph hph) n (frobenius_conj_act_inv s hFr) (s⁻¹ • z) hz' e3
    show s (f (s⁻¹ * ph * s)) = io z
    rw [key, ← hio.2.2.2.2 s (s⁻¹ • z) (rootsField_mem_constants p D l hp hl hpl b _ hz'), smul_inv_smul]

end G
end PadicSections
