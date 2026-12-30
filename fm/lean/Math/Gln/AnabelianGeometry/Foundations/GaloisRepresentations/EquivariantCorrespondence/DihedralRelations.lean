import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FromInjectivity
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem commute_aeval_int_of_commute {R : Type} [Ring R] (f g : R) (q : Polynomial ℤ) (h : Commute f g) :
    Commute f (Polynomial.aeval g q) := by
  rw [Polynomial.aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _
theorem pow_mul_mul_pow_eq_of_mul_mul_eq {G : Type} [Group G] (x z : G) (h : z * x * z = x) : ∀ n : ℕ, z ^ n * x * z ^ n = x := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    have e : z ^ (n + 1) * x * z ^ (n + 1) = z ^ n * (z * x * z) * z ^ n := by group
    rw [e, h, ih]
theorem dihedral_commutation_relations (hTM : ArtinSchreierPicard.TM) {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]
    (T : PicardTorsionBasis l Ω F) (a : Pic Ω F →+ Pic Ω F) (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (ζ ζ' : ConstantPreservingAut₃ Ω F) (J : Finset F)
    (hJ : ∀ s : ConstantPreservingAut₃ Ω F, Fx J s → s.σ * ζ.σ = ζ.σ * s.σ)
    (hdi : ∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ * ζ.σ = ζ.σ * (τ σ).σ ∨ ζ.σ * (τ σ).σ * ζ.σ = (τ σ).σ)
    (N : ℕ) (q : Polynomial ℤ) (hz : ζ'.σ = ζ.σ ^ N)
    (ha : (a.toIntLinearMap : Module.End ℤ _) = Polynomial.aeval ((Pic.push ζ).toIntLinearMap : Module.End ℤ _) q) :
    (∀ σ, IsIsometryFixingField k₀ σ → (τ σ).σ * ζ'.σ = ζ'.σ * (τ σ).σ ∨ ζ'.σ * (τ σ).σ * ζ'.σ = (τ σ).σ) ∧
    T.mt a * T.m ζ' = T.m ζ' * T.mt a ∧
    ∀ s : ConstantPreservingAut₃ Ω F, Fx J s → s.σ * ζ'.σ = ζ'.σ * s.σ ∧ T.m s * T.mt a = T.mt a * T.m s := by
  obtain ⟨-, h2, h3, h4⟩ := hTM l Ω F T
  let P : ConstantPreservingAut₃ Ω F → Module.End ℤ (Pic Ω F) := fun s => (Pic.push s).toIntLinearMap
  have hPm : ∀ s s' t : ConstantPreservingAut₃ Ω F, t.σ = s.σ * s'.σ → P t = P s * P s' := by
    intro s s' t h; ext x; simp [P, ((h4 s s' t).2 h).1]
  have hinvσ : ζ.σ * (ConstantPreservingAut₃.inv ζ).σ = 1 := by ext x; simp [ConstantPreservingAut₃.inv]
  obtain ⟨u0, hu0⟩ := h3 ζ (ConstantPreservingAut₃.inv ζ)
  have hu1 : u0.σ = 1 := hu0.trans hinvσ
  have hPu : P u0 = 1 := by ext x; simp [P, ((h4 u0 u0 u0).1 hu1).1]
  have hdep : ∀ s t : ConstantPreservingAut₃ Ω F, t.σ = s.σ → P t = P s := by
    intro s t h
    rw [hPm s u0 t (by rw [hu1, mul_one, h]), hPu, mul_one]
  have hcomm : ∀ s s' : ConstantPreservingAut₃ Ω F, s.σ * s'.σ = s'.σ * s.σ → Commute (P s) (P s') := by
    intro s s' h
    obtain ⟨t, ht⟩ := h3 s s'
    obtain ⟨t', ht'⟩ := h3 s' s
    show P s * P s' = P s' * P s
    rw [← hPm s s' t ht, ← hPm s' s t' ht']
    exact hdep t' t (ht.trans (h.trans ht'.symm))
  have hpow : ∀ n : ℕ, ∃ t : ConstantPreservingAut₃ Ω F, t.σ = ζ.σ ^ n ∧ P t = P ζ ^ n := by
    intro n; induction n with
    | zero => exact ⟨u0, by rw [hu1, pow_zero], by rw [hPu, pow_zero]⟩
    | succ n ih =>
      obtain ⟨t, ht, hPt⟩ := ih
      obtain ⟨t', ht'⟩ := h3 t ζ
      exact ⟨t', by rw [ht', ht, pow_succ], by rw [hPm t ζ t' ht', hPt, pow_succ]⟩
  have hPz : P ζ' = P ζ ^ N := by
    obtain ⟨t, ht, hPt⟩ := hpow N
    rw [← hPt]; exact hdep t ζ' (hz.trans ht.symm)
  have hPa : P ζ = P ζ := rfl
  have hmt : ∀ s : ConstantPreservingAut₃ Ω F, Commute (P s) (a.toIntLinearMap : Module.End ℤ _) → T.mt a * T.m s = T.m s * T.mt a := by
    intro s h
    have e : a.comp (Pic.push s) = (Pic.push s).comp a := by
      apply AddMonoidHom.toIntLinearMap_injective
      have := h.eq.symm
      ext x; exact congrArg (fun f : Module.End ℤ (Pic Ω F) => f x) this
    show T.mt a * T.mt (Pic.push s) = T.mt (Pic.push s) * T.mt a
    rw [← (h2 a (Pic.push s)).2, ← (h2 (Pic.push s) a).2, e]
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    rcases hdi σ hσ with hc | hd
    · left; rw [hz]; exact (Commute.pow_right hc N).eq
    · right; rw [hz]; exact pow_mul_mul_pow_eq_of_mul_mul_eq _ _ hd N
  · apply hmt
    rw [ha, hPz]
    exact (commute_aeval_int_of_commute (P ζ) (P ζ) q (Commute.refl _)).pow_left N
  · intro s hs
    have hsz := hJ s hs
    refine ⟨by rw [hz]; exact (Commute.pow_right hsz N).eq, ?_⟩
    rw [hmt s (by rw [ha]; exact commute_aeval_int_of_commute _ _ q (hcomm s ζ hsz))]
end PadicSections.G.LocalCurveModels
