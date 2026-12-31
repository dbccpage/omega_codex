import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Polynomial
variable {R : Type} [CommRing R]
theorem gm_pol (S P : AddSubgroup R) (n : ℕ) (f : R[X]) (d : f.natDegree ≤ n) (h : ∀ x ∈ S, f.eval x ∈ P) (η : Fin n → R) (m : ∀ i, η i ∈ S) : n.factorial * (∏ i, η i) * f.coeff n ∈ P := by
  induction n generalizing f with
  | zero => simpa [coeff_zero_eq_eval_zero] using h 0 S.zero_mem
  | succ n ih =>
    have c : ∀ k, n ≤ k → (taylor (η 0) f - f).coeff k = (k + 1) * f.coeff (k + 1) * η 0 := fun k l => by
      rw [coeff_sub, taylor_coeff, eq_X_add_C_of_natDegree_le_one (p := hasseDeriv k f) ((natDegree_hasseDeriv_le f k).trans (by omega))]
      simp [hasseDeriv_coeff, add_comm 1 k]
    convert ih (taylor (η 0) f - f) (natDegree_le_iff_coeff_eq_zero.2 fun k l => by rw [c k l.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, zero_mul])
      (fun x a => by rw [eval_sub, taylor_eval]; exact sub_mem (h _ (add_mem a (m 0))) (h x a)) (fun i => η i.succ) fun i => m _ using 1
    rw [c n le_rfl, Fin.prod_univ_succ, Nat.factorial_succ]
    push_cast
    ring
theorem gm_ring {p : ℕ} (hp : p.Prime) (z : (p : R) = 0) (S : AddSubgroup R) (g : ∀ x ∈ S, ∀ y ∈ S, ∃ μ ∈ S, μ ^ p = x ^ (p - 1) * y) (a : ℕ) (ξ : Fin (p ^ a) → R) (m : ∀ i, ξ i ∈ S) :
    ∃ μ ∈ S, μ ^ p ^ a = ∏ i, ξ i := by
  let φ : R →+ R := .mk' (· ^ p) fun x y => by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq hp x y
    simp [e, z]
  have k : ∀ η : Fin p → R, (∀ i, η i ∈ S) → ∃ μ ∈ S, μ ^ p = ∏ i, η i := fun η m => by
    have := Fact.mk hp
    have w := congrArg (ZMod.castHom (ringChar.dvd z) R) (ZMod.wilsons_lemma p)
    rw [map_natCast, map_neg, map_one] at w
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hp.pos
    have := gm_pol S (S.map φ) n (monomial n (η 0)) (natDegree_monomial_le _) (fun x a => by rw [eval_monomial, mul_comm]; exact g x a _ (m 0)) (fun i => η i.succ) fun i => m _
    rw [show (n.factorial : R) = -1 from w, coeff_monomial_same, neg_one_mul, neg_mul, neg_mem_iff, mul_comm, ← Fin.prod_univ_succ] at this
    exact this
  induction a with
  | zero => exact ⟨ξ ⟨0, by simp⟩, m _, (pow_one _).trans (Fin.prod_univ_one (f := ξ)).symm⟩
  | succ a ih =>
    choose μ b c using fun j : Fin (p ^ a) => k (fun i => ξ (finProdFinEquiv (j, i))) fun _ => m _
    obtain ⟨ν, e, f⟩ := ih μ b
    refine ⟨ν, e, (pow_mul ν (p ^ a) p).trans ?_⟩
    rw [f, ← Finset.prod_pow, Finset.prod_congr rfl fun j _ => c j]
    exact (Fintype.prod_prod_type fun j : Fin (p ^ a) × Fin p => ξ (finProdFinEquiv j)).symm.trans (Equiv.prod_comp finProdFinEquiv ξ)
theorem gm_val {F : Type} [Field F] {p : ℕ} (hp : p.Prime) (v : AbsoluteValue F ℝ) (n : IsNonarchimedean v) (z : v p < 1) (S : Set F) (b : ∀ x ∈ S, v x ≤ 1) (s0 : 0 ∈ S) (s1 : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S)
    (g : ∀ x ∈ S, ∀ y ∈ S, ∃ μ ∈ S, v (μ ^ p - x ^ (p - 1) * y) < 1) (a : ℕ) (ξ : Fin (p ^ a) → F) (m : ∀ i, ξ i ∈ S) : ∃ μ ∈ S, v (μ ^ p ^ a - ∏ i, ξ i) < 1 := by
  let O : Subring F :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {x y} h k => (v.map_mul x y).trans_le (mul_le_one₀ h (v.nonneg y) k)
      one_mem' := v.map_one.le
      add_mem' := fun h k => (n _ _).trans (max_le h k)
      zero_mem' := v.map_zero.trans_le zero_le_one
      neg_mem' := fun h => (v.map_neg _).trans_le h }
  let I : Ideal O :=
    { carrier := {x | v x < 1}
      add_mem' := fun h k => (n _ _).trans_lt (max_lt h k)
      zero_mem' := v.map_zero.trans_lt zero_lt_one
      smul_mem' := fun c x h => (v.map_mul c x).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c.2 (v.nonneg x) h) }
  obtain ⟨_, ⟨μ, e, rfl⟩, f⟩ := gm_ring hp (Ideal.Quotient.eq_zero_iff_mem.2 (show (p : O) ∈ I from z))
    (((AddSubgroup.ofSub S ⟨0, s0⟩ fun x h y k => sub_eq_add_neg x y ▸ s1 x h y k).comap O.subtype.toAddMonoidHom).map (Ideal.Quotient.mk I).toAddMonoidHom) (by
      rintro _ ⟨x, h, rfl⟩ _ ⟨y, k, rfl⟩
      obtain ⟨μ, e, f⟩ := g x h y k
      exact ⟨_, ⟨⟨μ, b μ e⟩, e, rfl⟩, Ideal.Quotient.eq.2 (show (⟨μ, b μ e⟩ : O) ^ p - x ^ (p - 1) * y ∈ I from f)⟩) a (fun i => Ideal.Quotient.mk I ⟨ξ i, b _ (m i)⟩) fun i => ⟨_, m i, rfl⟩
  rw [← map_prod] at f
  have : v (O.subtype (μ ^ p ^ a - _)) < 1 := Ideal.Quotient.eq.1 f
  rw [map_sub, map_prod] at this
  exact ⟨μ, e, this⟩
theorem gm_of (xa : LeadingTermsFormGroup₂) (g2 : G2) : GeometricMeansOfLeads := by
  intro p _ Y T v D ζ t x h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨a, b⟩ := xa p Y T v D ζ t x h1 h2 h3 h4 h5 h6 h7 h8
  refine gm_val Fact.out v h1 ?_ _ (fun _ m => m.1) a (fun y m => (b y m).2) (g2 p Y T v D ζ t x h1 h2 h3 h4 h5 h6 h7 h8)
  rw [← map_natCast (algebraMap (AbsoluteGrothendieck.L0.Qb p) T.KK), h2, ← map_natCast (algebraMap ℚ_[p] (AbsoluteGrothendieck.L0.Qb p)), norm_algebraMap']
  exact Padic.norm_p_lt_one
end ProPGrothendieck.CurveTowers.F
