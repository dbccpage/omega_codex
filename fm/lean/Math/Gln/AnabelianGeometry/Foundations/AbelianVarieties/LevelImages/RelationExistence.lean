import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.HomogeneousPolynomialsInSections

noncomputable section

open Classical

namespace PadicSections.G.RelationExistence

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.EigenspaceMonomials PadicSections.G.ScaledTranslatesNonzero

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

def jj (h : ℕ) : ℕ := (h + 1) ^ 2 + h

theorem not_dvd_pow_of_prime_ne {p e : ℕ} (hp : p.Prime) (he : e.Prime) (hne : e ≠ p) (n : ℕ) : ¬ p ∣ e ^ n := fun hd =>
  ndvd hp he hne (hp.dvd_of_dvd_pow hd)

theorem count (h e : ℕ) (he : 2 ≤ e) :
    (e ^ (jj h + 1)) ^ (2 * h) < (e ^ (2 * jj h - (h + 1))) ^ (h + 1) ∧
      (h + 1) * e ^ (2 * jj h - (h + 1)) ≤ e ^ (2 * jj h) := by
  have hx : 2 * jj h - (h + 1) + (h + 1) = 2 * jj h := by
    have : h + 1 ≤ 2 * jj h := by unfold jj; nlinarith
    omega
  constructor
  · rw [← pow_mul, ← pow_mul]
    apply Nat.pow_lt_pow_right (by omega)
    have hj : jj h = (h + 1) ^ 2 + h := rfl
    nlinarith
  · have h1 : h + 1 ≤ e ^ (h + 1) :=
      (Nat.lt_two_pow_self (n := h + 1)).le.trans (Nat.pow_le_pow_left he _)
    calc (h + 1) * e ^ (2 * jj h - (h + 1)) ≤ e ^ (h + 1) * e ^ (2 * jj h - (h + 1)) :=
          Nat.mul_le_mul_right _ h1
      _ = e ^ (2 * jj h) := by rw [← pow_add, add_comm, hx]

theorem rel_of (hF3 : F3) (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m) {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω}
    (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime)
    (hep : e ≠ p) (hel : e ≠ l) (φ : Fin (h + 2) → T.M → Ω)
    (hφ : ∀ j, φ j ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) e) :
    ∃ G : MvPolynomial (Fin (h + 2)) (k0 K k Ω), G ≠ 0 ∧ G.IsHomogeneous (e ^ (2 * jj h)) ∧
      ∀ X, MvPolynomial.aeval (fun j => φ j X) G = 0 := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν := PadicSections.G.PointSeparation₂.nu_two hl hm
  have hA : T.IsFixedOverSubfield (k0 K k Ω) (l ^ (2 * m) • β) := PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _
  obtain ⟨hc1, hc2⟩ := count h e he.two_le
  set D := e ^ (2 * jj h) with hD
  set q := e ^ (2 * jj h - (h + 1)) with hq
  have hD1 : 1 ≤ D := Nat.one_le_pow _ _ he.pos
  have he' : 2 ≤ e ^ (jj h + 1) := le_trans he.two_le (Nat.le_self_pow (by omega) e)
  have hV := (hF3 p K k Ω hp hU h T hT l m W β f (e ^ (jj h + 1)) (k0 K k Ω) hl hlp hm hSy hMi
    (not_dvd_pow_of_prime_ne hp he hep _) (not_dvd_pow_of_prime_ne hl he hel _) he' hk0).1
  set V := Submodule.span (k0 K k Ω) (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) (e ^ (jj h + 1))) with hVdef
  have hsq : (e ^ (jj h + 1)) ^ 2 = e ^ 2 * D := by rw [hD, ← pow_mul, ← pow_add]; ring_nf
  have hφ' : ∀ j, φ j ∈ PowerEigenvalueSections T (l ^ (2 * m)) W β f (k0 K k Ω) (e ^ 2) := fun j => by
    rw [← eigenSections_eq_degree_sq]; exact hφ j
  have hmono : ∀ s : Fin (h + 2) →₀ ℕ, s.degree = D →
      (fun X => MvPolynomial.aeval (fun j => φ j X) (MvPolynomial.monomial s (1 : k0 K k Ω))) ∈ V := by
    intro s hs
    have := mono_mem hS0a hp hU hT hk0 hMi hν hA (Nat.one_le_pow _ _ he.pos) φ hφ' (D - 1) s
      (by rw [hs]; omega)
    rw [Nat.sub_add_cancel hD1, ← hsq, ← eigenSections_eq_degree_sq] at this
    exact Submodule.subset_span this
  let sv : (Fin (h + 1) → Fin q) → (Fin (h + 2) →₀ ℕ) := fun t =>
    Finsupp.equivFunOnFinite.symm (Fin.cons (D - ∑ i, (t i : ℕ)) fun i => (t i : ℕ))
  have hsum_le : ∀ t : Fin (h + 1) → Fin q, ∑ i, (t i : ℕ) ≤ D := fun t => by
    calc ∑ i, (t i : ℕ) ≤ ∑ _i : Fin (h + 1), q := Finset.sum_le_sum fun i _ => (t i).isLt.le
      _ = (h + 1) * q := by simp
      _ ≤ D := hc2
  have sv_deg : ∀ t, (sv t).degree = D := fun t => by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [sv, Finsupp.coe_equivFunOnFinite_symm, Fin.cons_zero, Fin.cons_succ]
    have := hsum_le t
    omega
  have sv_injective : Function.Injective sv := fun t t' htt => by
    funext i
    apply Fin.ext
    have := congrArg (fun s : Fin (h + 2) →₀ ℕ => s i.succ) htt
    simpa [sv] using this
  let u : (Fin (h + 1) → Fin q) → MvPolynomial (Fin (h + 2)) (k0 K k Ω) := fun t =>
    MvPolynomial.monomial (sv t) 1
  have hu : LinearIndependent (k0 K k Ω) u := by
    have := (MvPolynomial.basisMonomials (Fin (h + 2)) (k0 K k Ω)).linearIndependent.comp sv sv_injective
    simpa [u, Function.comp_def, MvPolynomial.coe_basisMonomials] using this
  let Φ : MvPolynomial (Fin (h + 2)) (k0 K k Ω) →ₗ[k0 K k Ω] (T.M → Ω) :=
    LinearMap.pi fun X => (MvPolynomial.aeval fun j => φ j X).toLinearMap
  have hΦ : ∀ G X, Φ G X = MvPolynomial.aeval (fun j => φ j X) G := fun G X => rfl
  have hΦu : ∀ t, Φ (u t) ∈ V := fun t => by
    have : Φ (u t) = fun X => MvPolynomial.aeval (fun j => φ j X) (MvPolynomial.monomial (sv t) (1 : k0 K k Ω)) := by
      funext X; rfl
    rw [this]; exact hmono _ (sv_deg t)
  let v : (Fin (h + 1) → Fin q) → V := fun t => ⟨Φ (u t), hΦu t⟩
  have : Module.Finite (k0 K k Ω) V := Module.finite_of_finrank_pos (by rw [hV]; positivity)
  have hnot : ¬ LinearIndependent (k0 K k Ω) v := fun hli => by
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hV] at this
    exact absurd this (not_le.2 hc1)
  obtain ⟨s, g, hsum, i, hi, hgi⟩ := not_linearIndependent_iff.1 hnot
  refine ⟨∑ t ∈ s, g t • u t, fun h0 => hgi (linearIndependent_iff'.1 hu s g h0 i hi), ?_, fun X => ?_⟩
  · rw [← MvPolynomial.mem_homogeneousSubmodule]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      ((MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_monomial _ (sv_deg t)))
  · have h1 := congrArg (fun w : V => (w : T.M → Ω) X) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Submodule.coe_zero, Pi.zero_apply, v] at h1
    rw [← hΦ, map_sum, Finset.sum_apply]
    simpa only [map_smul, Pi.smul_apply] using h1

end PadicSections.G.RelationExistence
