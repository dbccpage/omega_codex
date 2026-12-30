import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace NormFactorizationKey
variable {n : ℕ}

theorem ev_bar' (t : T n) (f : IntLaurentPolynomialRing n) : ev t (bar f) = conj (ev t f) := by
  have : (ev t).comp bar = (starRingEnd ℂ).comp (ev t) := laurent_ringHom_ext_monomial fun w => by
    simp [ev, laurentMonomial₃, bar, UnitAddTorus.mFourier_neg]
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem lead_unique {f : IntLaurentPolynomialRing n} {M M' : W n} (h : Lead f M) (h' : Lead f M') : M = M' := by
  have a := h'.2 M (by rw [h.1]; exact one_ne_zero)
  have b := h.2 M' (by rw [h'.1]; exact one_ne_zero)
  simpa using le_antisymm a b

theorem repr_sum {R B : Type} [CommRing R] (D : Dat R B) (v : W n → B) (P : IntLaurentPolynomialRing n) (M w0 : W n)
    (hinj : ∀ u, P.coeff u ≠ 0 → v (M + u) = v (M + w0) → u = w0) :
    D.b.repr (P.coeff.sum fun w c => c • D.b (v (M + w))) (v (M + w0)) = P.coeff w0 := by
  simp only [Finsupp.sum, map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single w0]
  · simp
  · intro u hu hne
    rw [if_neg fun h => hne (hinj u (Finsupp.mem_support_iff.1 hu) h), mul_zero]
  · intro h; simp [Finsupp.notMem_support_iff.1 h]

theorem exists_x {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n) (f : R)
    (hy : ∀ l, ∃ y, g.k y = g.k f * ∑ s : g.G, act s (laurentMonomial₃ l)) (Q : IntLaurentPolynomialRing n)
    (hQ : ∀ s ∈ g.G, act s Q = Q) : ∃ x, g.k x = (Nat.card g.G : ℤ) • (g.k f * Q) := by
  choose y hy using hy
  refine ⟨Q.coeff.sum fun l c => c • y l, ?_⟩
  have h1 : ∑ s : g.G, act s Q = (Nat.card g.G : ℤ) • Q := by
    rw [Finset.sum_congr rfl fun s _ => hQ s.1 s.prop]; simp [Nat.card_eq_fintype_card]
  have h2 : ∑ s : g.G, act s Q = ∑ s : g.G, act s (Q.coeff.sum fun w c => c • laurentMonomial₃ w) := by
    rw [← eq_sum_smul_laurentMonomial Q]
  rw [← mul_smul_comm, ← h1, h2]
  simp only [Finsupp.sum, map_sum, map_zsmul, hy, Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
  exact Finset.sum_comm

end NormFactorizationKey
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace NormFactorizationKey
variable {n : ℕ}

section
variable {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n)

def NormCofactor₂ (f : R) : IntLaurentPolynomialRing n := Del n * bar (g.k f * Del n) * (Del n ^ g.m * bar (Del n ^ g.m))

def Ψ (f : R) (c : ℤ) (w0 : W n) (s s' : Perm (Fin n)) : IntLaurentPolynomialRing n :=
  c • (g.k f * bar (g.k f * Del n) * act s g.h * bar (act s' g.h) * laurentMonomial₃ (-(pw s' w0)))

def Pd (f : R) (c : ℤ) (w0 : W n) : IntLaurentPolynomialRing n :=
  c • (g.k f * Del n * bar (g.k f * Del n) * g.h * bar g.h * laurentMonomial₃ (-w0))

theorem laurentMonomial_zero : (laurentMonomial₃ 0 : IntLaurentPolynomialRing n) = 1 := rfl

theorem act_Qf_of_mem (f : R) : ∀ s ∈ g.G, act s (NormCofactor₂ g f) = NormCofactor₂ g f := by
  intro s hs
  simp only [NormCofactor₂, map_mul, map_pow, act_bar, act_Del, g.inv s hs]

theorem expand (f : R) (c : ℤ) (M w0 : W n) :
    c • (g.k f * NormCofactor₂ g f) * g.Φ M * bar (g.Φ (M + w0)) =
      ∑ s : g.G, ∑ s' : g.G, Ψ g f c w0 s s' * Del n * laurentMonomial₃ (pw s M - pw s' M) := by
  have e : c • (g.k f * NormCofactor₂ g f) * g.Φ M * bar (g.Φ (M + w0)) = c • ((g.k f * Del n) *
      bar (g.k f * Del n) * ((Del n ^ g.m * g.Φ M) * bar (Del n ^ g.m * g.Φ (M + w0)))) := by
    simp only [NormCofactor₂, map_mul, zsmul_eq_mul]; ring
  rw [e, g.hΦ, g.hΦ, map_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  simp only [Ψ, map_mul, act_laurentMonomial, bar_laurentMonomial, laurentMonomial_add, sub_eq_add_neg, neg_add, zsmul_eq_mul]
  ring

theorem diag (f : R) (c : ℤ) (M w0 : W n) (s : Perm (Fin n)) (hs : s ∈ g.G) :
    Ψ g f c w0 s s * Del n * laurentMonomial₃ (pw s M - pw s M) = act s (Pd g f c w0) := by
  simp only [Ψ, Pd, sub_self, laurentMonomial_zero, map_zsmul, map_mul, act_bar, act_Del, g.inv s hs, act_laurentMonomial,
    map_neg, zsmul_eq_mul, map_intCast]
  ring

end

end NormFactorizationKey
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace NormFactorizationKey
variable {n : ℕ}

theorem intg (μ : Measure (T n)) [IsFiniteMeasure μ] (P : IntLaurentPolynomialRing n) : Integrable (fun t => ev t P) μ :=
  (continuous_ev P).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bound (S : Finset (W n)) : ∃ Kb : ℕ, ∀ u ∈ S, ∀ l, |u l| ≤ (Kb : ℤ) := by
  refine ⟨∑ u ∈ S, ∑ l, (u l).natAbs, fun u hu l => ?_⟩
  rw [Int.abs_eq_natAbs]; norm_cast
  exact (Finset.single_le_sum (f := fun l => (u l).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun u => ∑ l, (u l).natAbs) (fun _ _ => Nat.zero_le _) hu)

section
variable {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n)

theorem int_act {μ : Measure (T n)} (hμ : g.IsTraceMeasure μ) (P : IntLaurentPolynomialRing n) (s : Perm (Fin n)) (hs : s ∈ g.G) :
    ∫ t, ev t (act s P) ∂μ = ∫ t, ev t P ∂μ := by
  simp only [← ev_perm]
  exact (hμ.2.2 s hs).integral_comp (coordPermMeasurableEquiv s).measurableEmbedding (fun t => ev t P)

theorem at_M (ipb : ∀ x a, D.ip x (D.b a) = D.b.repr x a) {μ : Measure (T n)} (hμ : g.IsTraceMeasure μ)
    (f x : R) (c : ℤ) (hx : g.k x = c • (g.k f * NormCofactor₂ g f)) (M w0 : W n)
    (hmul : x * D.b (g.v M) = (g.k x).coeff.sum fun w c => c • D.b (g.v (M + w)))
    (hinj : ∀ u, (g.k x).coeff u ≠ 0 → g.v (M + u) = g.v (M + w0) → u = w0)
    (hΦ1 : g.k (D.b (g.v M)) = g.Φ M) (hΦ2 : g.k (D.b (g.v (M + w0))) = g.Φ (M + w0)) :
    ((g.k x).coeff w0 : ℂ) =
      ∑ s : g.G, ∑ s' : g.G, ∫ t, ev t (Ψ g f c w0 s s' * Del n * laurentMonomial₃ (pw s M - pw s' M)) ∂μ := by
  haveI := hμ.1
  have h1 : (g.k x).coeff w0 = D.ip (x * D.b (g.v M)) (D.b (g.v (M + w0))) := by
    rw [ipb, hmul, repr_sum D g.v _ M w0 hinj]
  rw [h1, Dat.ip, hμ.2.1, map_mul, map_mul, g.star, hx, hΦ1, hΦ2, expand]
  simp only [map_sum]
  rw [integral_finsetSum _ fun s _ => ?_]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ fun s _ => intg μ _]
  · simpa only [← map_sum] using intg μ _

end

end NormFactorizationKey
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace NormFactorizationKey
variable {n : ℕ}

theorem eq_of_avg (K D0 : ℂ) (O : ∀ r : ℕ, (Fin n → Fin (r + 1)) → ℂ) (h : ∀ r c, K = D0 + O r c)
    (hO : Tendsto (fun r : ℕ => ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c, O r c) atTop (𝓝 0)) : K = D0 := by
  have e : ∀ r : ℕ, ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c, O r c = K - D0 := by
    intro r
    have hc : ∀ c, O r c = K - D0 := fun c => by rw [h r c]; ring
    simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have : ((r : ℂ) + 1) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero r)
    push_cast
    field_simp
  simp only [e] at hO
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds hO)

section
variable {R B : Type} [CommRing R] {D : Dat R B} (g : Gal D n)

def Good (x : R) (M : W n) : Prop := (x * D.b (g.v M) = (g.k x).coeff.sum fun w c => c • D.b (g.v (M + w))) ∧
  Lead (g.k (D.b (g.v M))) M ∧ g.k (D.b (g.v M)) = g.Φ M

theorem core (ipb : ∀ x a, D.ip x (D.b a) = D.b.repr x a) (havg : Avg) {μ : Measure (T n)} (hμ : g.IsTraceMeasure μ)
    (f x : R) (c : ℤ) (hx : g.k x = c • (g.k f * NormCofactor₂ g f)) (w0 : W n) :
    ((g.k x).coeff w0 : ℂ) = ∑ _s : g.G, ∫ t, ev t (Pd g f c w0) ∂μ := by
  haveI := hμ.1
  obtain ⟨Kb, hKb⟩ := bound (insert 0 (insert w0 (g.k x).coeff.support))
  have hp0 : ∀ᶠ M in deep n, Good g x M := (g.mul x).and (g.lead.and g.vΦ)
  obtain ⟨Ms, hMs⟩ := deep_seq (p := fun _ M => Good g x M) fun _ => hp0
  have good : ∀ (r : ℕ) (c' : Fin n → Fin (r + 1)) u, u ∈ insert 0 (insert w0 (g.k x).coeff.support) →
      Good g x (Ms (r + Kb) + (fun i => (c' i : ℤ)) + u) := by
    intro r c' u hu
    rw [add_assoc]
    refine hMs (r + Kb) 0 (Nat.zero_le _) _ fun l => ?_
    have h1 := hKb u hu l
    have h2 : |((c' l : ℕ) : ℤ)| ≤ r := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast Fin.is_le _
    show |((c' l : ℕ) : ℤ) + u l| ≤ _
    calc |((c' l : ℕ) : ℤ) + u l| ≤ |((c' l : ℕ) : ℤ)| + |u l| := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith
  have hM : ∀ (r : ℕ) (c' : Fin n → Fin (r + 1)), ((g.k x).coeff w0 : ℂ) = ∑ s : g.G, ∑ s' : g.G,
      ∫ t, ev t (Ψ g f c w0 s s' * Del n * laurentMonomial₃ (pw s (Ms (r + Kb) + fun i => (c' i : ℤ)) -
        pw s' (Ms (r + Kb) + fun i => (c' i : ℤ)))) ∂μ := by
    intro r c'
    have g0 := good r c' 0 (by simp)
    have gw := good r c' w0 (by simp)
    rw [add_zero] at g0
    refine at_M g ipb hμ f x c hx _ w0 g0.1 (fun u hu he => ?_) g0.2.2 gw.2.2
    have a := (good r c' u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finsupp.mem_support_iff.2 hu)))).2.1
    rw [he] at a
    exact add_left_cancel (lead_unique a gw.2.1)
  refine eq_of_avg _ _ (fun r c' => ∑ s : g.G, ∑ s' ∈ Finset.univ.erase s, ∫ t, ev t (Ψ g f c w0 s s') *
      ev t (Del n) * ev t (laurentMonomial₃ (pw s (Ms (r + Kb) + fun i => (c' i : ℤ)) -
        pw s' (Ms (r + Kb) + fun i => (c' i : ℤ)))) ∂μ) (fun r c' => ?_) ?_
  · rw [hM r c', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), diag g f c _ w0 s s.prop, int_act g hμ _ s s.prop]
    simp only [map_mul]
  · have e : ∀ r : ℕ, ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c' : Fin n → Fin (r + 1), ∑ s : g.G, ∑ s' ∈ Finset.univ.erase s,
        ∫ t, ev t (Ψ g f c w0 s s') * ev t (Del n) * ev t (laurentMonomial₃ (pw s (Ms (r + Kb) + fun i => (c' i : ℤ)) -
          pw s' (Ms (r + Kb) + fun i => (c' i : ℤ)))) ∂μ = ∑ s : g.G, ∑ s' ∈ Finset.univ.erase s,
        ((r + 1 : ℂ) ^ n)⁻¹ * ∑ c' : Fin n → Fin (r + 1), ∫ t, ev t (Ψ g f c w0 s s') * ev t (Del n) *
          ev t (laurentMonomial₃ (pw s (Ms (r + Kb) + fun i => (c' i : ℤ)) - pw s' (Ms (r + Kb) + fun i => (c' i : ℤ)))) ∂μ := by
      intro r
      simp only [Finset.mul_sum]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => Finset.sum_comm)
    simp only [e]
    simpa using tendsto_finset_sum (Finset.univ : Finset g.G) fun s _ =>
      tendsto_finset_sum (Finset.univ.erase s) fun s' hs' =>
      havg n μ (fun t => ev t (Ψ g f c w0 s s')) s.1 s'.1 (fun r => Ms (r + Kb)) (continuous_ev _)
        (Subtype.val_injective.ne (Finset.ne_of_mem_erase hs' : s' ≠ s)).symm

end

end NormFactorizationKey
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace NormFactorizationKey
variable {n : ℕ}

theorem sq_ev (t : T n) (P : IntLaurentPolynomialRing n) : ((‖ev t P‖ ^ 2 : ℝ) : ℂ) = ev t (P * bar P) := by
  rw [map_mul, ev_bar', Complex.mul_conj']; push_cast; ring

theorem rhs (E : IntLaurentPolynomialRing n) (w : W n) :
    ∫ t, ((‖ev t E‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂dz n = ((E * bar E).coeff (-w) : ℂ) := by
  simp only [sq_ev, ← map_mul]
  rw [integral_ev, coeff_mul_laurent_monomial, zero_sub]

end NormFactorizationKey

theorem keyT : KeyT := by
  intro hIp havg R B _ D n g _ μ hμ
  obtain ⟨f, hf0, hy⟩ := g.cond
  have ipb := (hIp R B D).2.1
  obtain ⟨x, hx⟩ := NormFactorizationKey.exists_x g f hy (NormFactorizationKey.NormCofactor₂ g f) (NormFactorizationKey.act_Qf_of_mem g f)
  refine ⟨g.k f * Del n, mul_ne_zero hf0 Del_ne_zero, fun s hs => ?_, fun w => ?_⟩
  · rw [map_mul, g.inv s hs, act_Del]
  have hc := NormFactorizationKey.core g ipb havg hμ f x _ hx (-w)
  have e1 : g.k f * NormFactorizationKey.NormCofactor₂ g f = (g.k f * Del n * Del n ^ g.m) * bar (g.k f * Del n * Del n ^ g.m) := by
    simp only [NormFactorizationKey.NormCofactor₂, map_mul]; ring
  have e2 : NormFactorizationKey.Pd g f (Nat.card g.G : ℤ) (-w) =
      (Nat.card g.G : ℤ) • ((g.k f * Del n * g.h) * bar (g.k f * Del n * g.h) * laurentMonomial₃ w) := by
    simp only [NormFactorizationKey.Pd, map_mul, neg_neg, zsmul_eq_mul]; ring
  rw [hx, e1, e2] at hc
  have hs : ∀ (c : ℤ) (P : IntLaurentPolynomialRing n) w, (c • P).coeff w = c * P.coeff w := fun c P w => by
    rw [AddMonoidAlgebra.coeff_smul]; rfl
  simp only [hs, map_zsmul] at hc
  simp only [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, integral_const_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hc
  rw [NormFactorizationKey.rhs]
  have hY : ∫ t, ((‖ev t (g.k f * Del n * g.h)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂μ =
      ∫ t, ev t (g.k f * Del n * g.h * bar (g.k f * Del n * g.h) * laurentMonomial₃ w) ∂μ := by
    simp only [NormFactorizationKey.sq_ev, ← map_mul]
  rw [hY]
  have hcard : (Nat.card g.G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  push_cast at hc
  rw [← Nat.card_eq_fintype_card] at hc
  apply mul_left_cancel₀ hcard
  linear_combination -hc

end SchurFunctorLifts

end
end
