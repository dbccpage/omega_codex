import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.SpectralBounds.BoundedPairings

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem wordDerivAlong_nil (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) : wj j [] u = u := by
  funext g; simp [wj, wd]

theorem core [IsFiniteMeasure (mu0 k n)] (j : GL (Fin n) ℝ →* G k n) (u : G k n → ℂ) (c : Fin n → ℝ) (E : ℂ)
    (hb : ∀ w, IsBoundedAutomorphicScalarFixed (wj j w u))
    (h1 : ∀ g, ∑ a, wj j [(a, a)] u g = 0)
    (h2 : ∀ g, ∑ a, ∑ b with a < b, (wj j [(a, a), (b, b)] u g - wj j [(b, a), (a, b)] u g) +
      ∑ a, c a * wj j [(a, a)] u g = E * u g)
    (h3 : ∀ a b, wj j [(a, b)] u = wj j [(b, a)] u)
    (h4 : ∀ p q, ip (wj j [q, p] u) u = -ip (wj j [p] u) (wj j [q] u))
    (h5 : ∀ p, ip (wj j [p] u) u = -ip u (wj j [p] u)) :
    (∑ a, n2 (wj j [(a, a)] u)) / 2 + ∑ a, ∑ b with a < b, n2 (wj j [(a, b)] u) = E.re * n2 u := by
  have hu : IsBoundedAutomorphicScalarFixed u := by have := hb []; rwa [wordDerivAlong_nil] at this
  have e1 : ∀ a b : Fin n, ∫ g, (wj j [(a, a), (b, b)] u g * conj (u g) - wj j [(b, a), (a, b)] u g * conj (u g)) ∂mu0 k n
      = ip (wj j [(a, a), (b, b)] u) u - ip (wj j [(b, a), (a, b)] u) u :=
    fun a b => integral_sub (itg (hb _) hu) (itg (hb _) hu)
  have i1 : ∀ a b : Fin n, Integrable (fun g => wj j [(a, a), (b, b)] u g * conj (u g) -
      wj j [(b, a), (a, b)] u g * conj (u g)) (mu0 k n) := fun a b => (itg (hb _) hu).sub (itg (hb _) hu)
  have e2 : ∀ a : Fin n, ∫ g, ∑ b with a < b, (wj j [(a, a), (b, b)] u g * conj (u g) -
      wj j [(b, a), (a, b)] u g * conj (u g)) ∂mu0 k n
      = ∑ b with a < b, (ip (wj j [(a, a), (b, b)] u) u - ip (wj j [(b, a), (a, b)] u) u) := fun a => by
    rw [integral_finsetSum _ fun b _ => i1 a b]
    exact Finset.sum_congr rfl fun b _ => e1 a b
  have i2 : ∀ a : Fin n, Integrable (fun g => ∑ b with a < b, (wj j [(a, a), (b, b)] u g * conj (u g) -
      wj j [(b, a), (a, b)] u g * conj (u g))) (mu0 k n) := fun a => integrable_finsetSum _ fun b _ => i1 a b
  have i3 : ∀ a : Fin n, Integrable (fun g => (c a : ℂ) * (wj j [(a, a)] u g * conj (u g))) (mu0 k n) :=
    fun a => (itg (hb _) hu).const_mul _
  have I : ∑ a, ∑ b with a < b, (ip (wj j [(a, a), (b, b)] u) u - ip (wj j [(b, a), (a, b)] u) u) +
      ∑ a, (c a : ℂ) * ip (wj j [(a, a)] u) u = E * ip u u := by
    have h : ∫ g, (∑ a, ∑ b with a < b, (wj j [(a, a), (b, b)] u g * conj (u g) -
        wj j [(b, a), (a, b)] u g * conj (u g)) + ∑ a, (c a : ℂ) * (wj j [(a, a)] u g * conj (u g))) ∂mu0 k n =
        ∫ g, E * (u g * conj (u g)) ∂mu0 k n := by
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      show _ = E * (u g * conj (u g))
      rw [← mul_assoc, ← h2 g]
      simp only [Finset.sum_mul, add_mul, sub_mul, mul_assoc]
    rw [integral_add (integrable_finsetSum _ fun a _ => i2 a) (integrable_finsetSum _ fun a _ => i3 a),
      integral_finsetSum _ fun a _ => i2 a, integral_finsetSum _ fun a _ => i3 a, integral_const_mul] at h
    rw [← show (∫ g, u g * conj (u g) ∂mu0 k n) = ip u u from rfl, ← h]
    congr 1
    · exact (Finset.sum_congr rfl fun a _ => e2 a).symm
    · exact Finset.sum_congr rfl fun a _ => (integral_const_mul _ _).symm
  have hB : ∀ a b : Fin n, ip (wj j [(b, a), (a, b)] u) u = -(n2 (wj j [(a, b)] u) : ℂ) := fun a b => by
    rw [h4, h3 b a, pairing_self_eq_normSq]
  have hz : ∀ a : Fin n, (ip (wj j [(a, a)] u) u).re = 0 := fun a => by
    have := congrArg Complex.re (h5 (a, a))
    rw [pairing_conj_symm (wj j [(a, a)] u) u, Complex.neg_re, Complex.conj_re] at this
    linarith
  have hh := half (fun a b : Fin n => (ip (wj j [(b, b)] u) (wj j [(a, a)] u)).re)
    (fun a b => by
      show (ip _ _).re = (ip _ _).re
      rw [pairing_conj_symm (wj j [(a, a)] u) (wj j [(b, b)] u), Complex.conj_re])
    (fun a => by
      show ∑ b, (ip _ _).re = 0
      rw [← Complex.re_sum, sum_pairing_eq_integral _ (fun b : Fin n => wj j [(b, b)] u) _ (fun b => hb _) (hb _)]
      simp [h1])
  simp only [pairing_self_eq_normSq, Complex.ofReal_re] at hh
  simp only [hB] at I
  simp only [h4, pairing_self_eq_normSq] at I
  have I' := congrArg Complex.re I
  simp only [Complex.add_re, Complex.re_sum, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, hz,
    Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at I'
  linarith

theorem main : ConverseTheoremPreliminaries.SliceMeasureIntegration → CasimirEigenvalueFormula → St_so → RealPlaceIntegrationByParts → SphericalEnergyEstimate := by
  intro hslz hcas hso hibp n C hn
  obtain ⟨c, r, hc⟩ := hcas n
  refine ⟨2 * ((n.choose 2 : ℝ) * C ^ 2 + |r|), by positivity, ?_⟩
  intro k _ _ _ _ τ e u l hS hR hI hE p
  have := (hslz k n hn).1
  have hP := pt (infinitePlaceEmbedding _ e) hc hI
  have K := core (infinitePlaceEmbedding _ e) u c (l.esymm 2 - r) hS.2
    (fun g => by rw [(hP g).1, hE.1, zero_mul]) (fun g => (hP g).2) (sym _ hso hS.1 hR)
    (fun p q => by
      have h := (hibp k n τ e u u hn hS).1 p
      rw [← h.2 q]
      exact (hibp k n τ e _ u hn h.1).2 hS q)
    (fun p => (hibp k n τ e u u hn hS).2 hS p)
  have hE2 : (l.esymm 2 - (r : ℂ)).re ≤ (n.choose 2 : ℝ) * C ^ 2 + |r| := by
    have h1 := e2_le hE.2
    rw [hI.1] at h1
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [Complex.re_le_norm (l.esymm 2), neg_abs_le r]
  have hn2 := n2_nonneg u
  have hR' : (l.esymm 2 - (r : ℂ)).re * n2 u ≤ ((n.choose 2 : ℝ) * C ^ 2 + |r|) * n2 u :=
    mul_le_mul_of_nonneg_right hE2 hn2
  have s1 : 0 ≤ ∑ a, n2 (wj (infinitePlaceEmbedding _ e) [(a, a)] u) := Finset.sum_nonneg fun a _ => n2_nonneg _
  have s2 : 0 ≤ ∑ a, ∑ b with a < b, n2 (wj (infinitePlaceEmbedding _ e) [(a, b)] u) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => n2_nonneg _
  have lt : ∀ a b : Fin n, a < b → n2 (wj (infinitePlaceEmbedding _ e) [(a, b)] u) ≤
      ∑ a, ∑ b with a < b, n2 (wj (infinitePlaceEmbedding _ e) [(a, b)] u) := fun a b hab =>
    (Finset.single_le_sum (f := fun b => n2 (wj (infinitePlaceEmbedding _ e) [(a, b)] u)) (fun b _ => n2_nonneg _)
      (Finset.mem_filter.2 ⟨Finset.mem_univ b, hab⟩)).trans
    (Finset.single_le_sum (f := fun a => ∑ b with a < b, n2 (wj (infinitePlaceEmbedding _ e) [(a, b)] u))
      (fun a _ => Finset.sum_nonneg fun b _ => n2_nonneg _) (Finset.mem_univ a))
  obtain ⟨a, b⟩ := p
  rcases lt_trichotomy a b with h | h | h
  · linarith [lt a b h]
  · subst h
    have := Finset.single_le_sum (f := fun a => n2 (wj (infinitePlaceEmbedding _ e) [(a, a)] u)) (fun a _ => n2_nonneg _)
      (Finset.mem_univ a)
    linarith
  · rw [sym _ hso hS.1 hR a b]
    linarith [lt b a h]

end GeneralLinearForms.GodementJacquet.EigenfunctionDerivativeBound
