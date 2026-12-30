import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.FormsOfHomomorphisms.DerivationUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.LimitHomomorphism

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.SimpleZeroDifferenceQuotients
open Filter Topology Polynomial
noncomputable section
variable {M Ω : Type} [Field M] [NormedField Ω] (l : Filter ℕ) (φ φ' : ℕ → (M →+* Ω)) (φ0 : M →+* Ω) (x a : M)

def hasDifferenceQuotients (b u v : M) : Prop := ∃ Q Q' : ℕ → Ω, Tendsto Q l (𝓝 (φ0 u)) ∧ Tendsto Q' l (𝓝 (φ0 v)) ∧
  ∀ᶠ N in l, φ N b - φ' N b = Q N * (φ N x - φ' N x) + Q' N * (φ N a - φ' N a)

variable {l φ φ' φ0 x a}

theorem hasDifferenceQuotients_add {b u v b' u' v' : M} (h : hasDifferenceQuotients l φ φ' φ0 x a b u v) (h' : hasDifferenceQuotients l φ φ' φ0 x a b' u' v') :
    hasDifferenceQuotients l φ φ' φ0 x a (b + b') (u + u') (v + v') := by
  obtain ⟨Q, Q', h1, h2, h3⟩ := h
  obtain ⟨S, S', k1, k2, k3⟩ := h'
  refine ⟨fun N => Q N + S N, fun N => Q' N + S' N, by rw [map_add]; exact h1.add k1,
    by rw [map_add]; exact h2.add k2, (h3.and k3).mono fun N hN => ?_⟩
  simp only [map_add]
  linear_combination hN.1 + hN.2

theorem hasDifferenceQuotients_mul (hl : ∀ b : M, Tendsto (fun N : ℕ => φ N b) l (𝓝 (φ0 b)) ∧ Tendsto (fun N : ℕ => φ' N b) l (𝓝 (φ0 b)))
    {b u v b' u' v' : M} (h : hasDifferenceQuotients l φ φ' φ0 x a b u v) (h' : hasDifferenceQuotients l φ φ' φ0 x a b' u' v') :
    hasDifferenceQuotients l φ φ' φ0 x a (b * b') (b * u' + b' * u) (b * v' + b' * v) := by
  obtain ⟨Q, Q', h1, h2, h3⟩ := h
  obtain ⟨S, S', k1, k2, k3⟩ := h'
  refine ⟨fun N => φ N b * S N + φ' N b' * Q N, fun N => φ N b * S' N + φ' N b' * Q' N, ?_, ?_,
    (h3.and k3).mono fun N hN => ?_⟩
  · simp only [map_add, map_mul]
    exact ((hl b).1.mul k1).add ((hl b').2.mul h1)
  · simp only [map_add, map_mul]
    exact ((hl b).1.mul k2).add ((hl b').2.mul h2)
  · simp only [map_mul]
    linear_combination φ N b * hN.2 + φ' N b' * hN.1

theorem hasDifferenceQuotients_neg_div {u v : M} (hv : v ≠ 0) (h : hasDifferenceQuotients l φ φ' φ0 x a 0 u v) (c : M) :
    hasDifferenceQuotients l φ φ' φ0 x c a (-u / v) 0 := by
  obtain ⟨Q, Q', h1, h2, h3⟩ := h
  have h0 : φ0 v ≠ 0 := (map_ne_zero φ0).mpr hv
  refine ⟨fun N => -Q N / Q' N, fun _ => 0, by rw [map_div₀, map_neg]; exact h1.neg.div h2 h0,
    by rw [map_zero]; exact tendsto_const_nhds, (h3.and (h2.eventually_ne h0)).mono fun N hN => ?_⟩
  have h4 := hN.1
  have h5 := hN.2
  simp only [map_zero, sub_self] at h4
  field_simp
  linear_combination -h4

theorem hasDifferenceQuotients_change_of_eq_zero {b u : M} (h : hasDifferenceQuotients l φ φ' φ0 x a b u 0) (h0 : a = 0) (c : M) : hasDifferenceQuotients l φ φ' φ0 x c b u 0 := by
  obtain ⟨Q, Q', h1, -, h3⟩ := h
  refine ⟨Q, fun _ => 0, h1, by rw [map_zero]; exact tendsto_const_nhds, h3.mono fun N hN => ?_⟩
  rw [hN, h0]
  simp

theorem hasDifferenceQuotients_of_eventually_eq {b : M} (h : ∀ᶠ N in l, φ N b = φ' N b) : hasDifferenceQuotients l φ φ' φ0 x a b 0 0 :=
  ⟨fun _ => 0, fun _ => 0, by rw [map_zero]; exact tendsto_const_nhds, by rw [map_zero]; exact tendsto_const_nhds,
    h.mono fun N hN => by rw [hN]; simp⟩

theorem hasDifferenceQuotients_fst : hasDifferenceQuotients l φ φ' φ0 x a x 1 0 :=
  ⟨fun _ => 1, fun _ => 0, by rw [map_one]; exact tendsto_const_nhds, by rw [map_zero]; exact tendsto_const_nhds,
    Eventually.of_forall fun N => by simp⟩

theorem hasDifferenceQuotients_snd : hasDifferenceQuotients l φ φ' φ0 x a a 0 1 :=
  ⟨fun _ => 0, fun _ => 1, by rw [map_zero]; exact tendsto_const_nhds, by rw [map_one]; exact tendsto_const_nhds,
    Eventually.of_forall fun N => by simp⟩

theorem hasDifferenceQuotients_of_separable {k K : Type} [Field k] [Field K] [Algebra k M] [Algebra K M] (D : Derivation k M M)
    (hl : ∀ b : M, Tendsto (fun N : ℕ => φ N b) l (𝓝 (φ0 b)) ∧ Tendsto (fun N : ℕ => φ' N b) l (𝓝 (φ0 b)))
    (P : K[X]) (hP : ∀ n, hasDifferenceQuotients l φ φ' φ0 x 0 (algebraMap K M (P.coeff n)) (D (algebraMap K M (P.coeff n))) 0)
    (h0 : aeval a P = 0) (h1 : aeval a (derivative P) ≠ 0) : hasDifferenceQuotients l φ φ' φ0 x 0 a (D a) 0 := by
  have hp : ∀ n : ℕ, hasDifferenceQuotients l φ φ' φ0 x a (a ^ n) 0 (n * a ^ (n - 1)) := fun n => by
    induction n with
    | zero => simpa using hasDifferenceQuotients_of_eventually_eq (Eventually.of_forall fun N => by simp)
    | succ n ih =>
      have := hasDifferenceQuotients_mul hl ih (hasDifferenceQuotients_snd (x := x))
      rw [pow_succ]
      convert this using 1
      · simp
      · rcases n with _ | n
        · simp
        · simp only [Nat.add_sub_cancel]
          push_cast
          ring
  have hs : ∀ s : Finset ℕ, hasDifferenceQuotients l φ φ' φ0 x a (∑ n ∈ s, algebraMap K M (P.coeff n) * a ^ n)
      (∑ n ∈ s, a ^ n * D (algebraMap K M (P.coeff n)))
      (∑ n ∈ s, algebraMap K M (P.coeff n) * (n * a ^ (n - 1))) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hasDifferenceQuotients_of_eventually_eq (Eventually.of_forall fun N => by simp)
    | insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      refine hasDifferenceQuotients_add ?_ ih
      simpa using hasDifferenceQuotients_mul hl (hasDifferenceQuotients_change_of_eq_zero (hP n) rfl a) (hp n)
  have e0 : ∑ n ∈ P.support, algebraMap K M (P.coeff n) * a ^ n = 0 := by
    rw [← h0, aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have e1 : ∑ n ∈ P.support, algebraMap K M (P.coeff n) * (n * a ^ (n - 1)) = aeval a (derivative P) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    exact Finset.sum_congr rfl fun n _ => by simp [mul_assoc]
  have h2 := hs P.support
  rw [e0, e1] at h2
  convert hasDifferenceQuotients_neg_div h1 h2 0 using 1
  have h3 := congrArg D e0
  rw [map_zero, map_sum] at h3
  rw [eq_div_iff h1, ← e1, Finset.mul_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib, ← h3]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.SimpleZeroDifferenceQuotients
