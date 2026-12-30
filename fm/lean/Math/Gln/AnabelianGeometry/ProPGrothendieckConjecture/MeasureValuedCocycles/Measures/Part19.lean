import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative

theorem padic_measure_lemma_nineteen_of_lemmas : FreePairExistence → NormalisedAutomorphismSubgroup → MeasureFilteredGroupExists → AutomorphismNormalisation → NormalisedAutomorphismLemma → FX → ProPExtensionFiltrationProperty := by
  intro fm bs gr nm bi fx p _ G P E _ _ _ _ _ _ _ _ _ n χ s M J α hg hα
  obtain ⟨g, hg, hs, hχ⟩ : ∃ g ∈ J, s g = 1 ∧ ¬ IsOfFinOrder (χ g) := by
    obtain ⟨g, hg, hχ⟩ := hg
    refine ⟨g ^ orderOf (s g), J.pow_mem hg _, by rw [map_pow, pow_orderOf_eq_one], fun h => hχ ?_⟩
    rw [map_pow] at h
    exact h.of_pow (orderOf_pos _).ne'
  obtain ⟨A, hx, hy⟩ := fm p P (M.c 0) (M.c 1) M.free
  obtain ⟨⟨B, hB⟩, -, -⟩ := bs p P A
  obtain ⟨Γ, -⟩ := gr p P A B hB
  have uniq : ∀ (b b' : B) (q : P), b'.1.2 = b.1.2 → b'.1.1 = MulAut.conj q * b.1.1 → b' = b := by
    rintro ⟨⟨σ, u⟩, hb⟩ ⟨⟨σ', u'⟩, hb'⟩ q h1 h2
    dsimp only at h1 h2
    subst h1 h2
    obtain ⟨a, ha⟩ := (hB _).1 hb
    obtain ⟨a', ha'⟩ := (hB _).1 hb'
    obtain ⟨rfl, -⟩ := bi p P A σ u' q a a' ha ha'
    simp
  obtain ⟨e, rfl⟩ := M.surj g
  have hc : ∀ (e : E) q, ∃ r, M.j r = e * M.j q * e⁻¹ := fun e q =>
    (M.ex _).1 (by rw [map_mul, map_mul, (M.ex _).2 ⟨q, rfl⟩, map_inv, mul_one, mul_inv_cancel])
  choose c hc using hc
  let σ : MulAut P :=
    { toFun := c e
      invFun := c e⁻¹
      left_inv := fun q => M.inj (by rw [hc, hc]; group)
      right_inv := fun q => M.inj (by rw [hc, hc]; group)
      map_mul' := fun q r => M.inj (by rw [map_mul, hc, hc, hc, map_mul]; group) }
  have hσ : ∀ q, M.j (σ q) = e * M.j q * e⁻¹ := hc e
  have hσc : Continuous σ := by
    rw [(M.j.continuous_toFun.isClosedEmbedding M.inj).isEmbedding.continuous_iff]
    have : (M.j.toFun ∘ σ) = fun q => e * M.j q * e⁻¹ := funext hσ
    rw [this]
    fun_prop
  have hm : ∀ i, IsConj (M.c i (ofAdd (χ (M.π e) : ℤ_[p]))) (σ (M.c i (ofAdd 1))) := fun i => by
    obtain ⟨q, h⟩ := M.mark e i
    rw [← hσ, hs] at h
    exact isConj_iff.2 ⟨q, (M.inj h).symm⟩
  obtain ⟨q1, f, hf⟩ := nm p P A σ (χ (M.π e)) hσc (hx ▸ hm 0) (hy ▸ hm 1)
  obtain ⟨q, a, ha⟩ := nm p P A α.toMulEquiv 1 α.continuous_toFun
    (by have := hα.1 0; rw [← hx] at this; exact this) (by have := hα.1 1; rw [← hy] at this; exact this)
  obtain ⟨e', he', h⟩ := hα.2 e hg
  obtain ⟨q2, hq⟩ := (M.ex (e * e'⁻¹)).1 (by rw [map_mul, map_inv, he', mul_inv_cancel])
  have h1 : ∀ x, σ (α x) = q2 * α (σ x) * q2⁻¹ := fun x => M.inj (by
    rw [hσ, map_mul, map_mul, map_inv, hq, ← h x _ (hσ x).symm]
    group)
  obtain ⟨q0, h0⟩ : ∃ q0, ∀ x, (MulAut.conj q1 * σ) (α x) = q0 * α ((MulAut.conj q1 * σ) x) * q0⁻¹ := by
    refine ⟨q1 * q2 * (α q1)⁻¹, fun x => ?_⟩
    change q1 * σ (α x) * q1⁻¹ = _ * α (q1 * σ x * q1⁻¹) * _
    rw [h1, map_mul α, map_mul α, map_inv α]
    group
  generalize MulAut.conj q1 * σ = ρ at hf h0
  let b : B := ⟨_, (hB _).2 ⟨f, hf⟩⟩
  let a' : B := ⟨_, (hB _).2 ⟨a, ha⟩⟩
  have hb : b = a' * b * a'⁻¹ := by
    refine uniq _ _ (q0 * α (ρ (α.symm q)) * q⁻¹) ?_ ?_
    · simp [a', b]
    · change ρ = _ * (MulAut.conj q * α.toMulEquiv * ρ * (MulAut.conj q * α.toMulEquiv)⁻¹)
      rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
      ext x
      obtain ⟨q, rfl⟩ := α.surjective q
      change ρ (α q * α x * (α q)⁻¹) = (q0 * α (ρ (α.symm (α q))) * (α q)⁻¹) * (α q * α (ρ x) * (α q)⁻¹) *
        (q0 * α (ρ (α.symm (α q))) * (α q)⁻¹)⁻¹
      rw [map_mul, map_mul, map_inv, h0, h0, α.symm_apply_apply]
      group
  have h3 : a' = 1 := Γ.sep _ fun j => Γ.anti j (fx p B _ Γ a' b j rfl hχ (by rw [← hb, mul_inv_cancel]; exact one_mem _))
  refine ⟨q⁻¹, fun r => ?_⟩
  have h4 : q * α r * q⁻¹ = r := congrArg (fun z : B => z.1.1 r) h3
  conv_rhs => rw [← h4]
  group
end ProPGrothendieck.MeasureValuedCocycles
