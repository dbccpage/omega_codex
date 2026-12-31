import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.UniformPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble
variable {R : Type} [CommRing R]

theorem lvl_anti (J : Ideal R) {N N' : ℕ} (h : N ≤ N') : lvl J N' ≤ lvl J N :=
  sup_le_sup_left (Ideal.pow_le_pow_right h) _

theorem jac_eq [CA.IsCNL R] : Ring.jacobson R = IsLocalRing.maximalIdeal R := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

theorem mem_of_forall_lvl [CA.IsCNL R] {J : Ideal R} {x : R} (h : ∀ N, x ∈ lvl J N) : x ∈ J := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  have : IsNoetherianRing R := CA.IsCNL.isNoetherianRing
  have key := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  have hx : (Ideal.Quotient.mk J x) ∈ (⨅ i, IsLocalRing.maximalIdeal R ^ i • (⊤ : Submodule R (R ⧸ J))) := by
    refine Submodule.mem_iInf _ |>.2 fun i => ?_
    obtain ⟨j, hj, m, hm, rfl⟩ := Submodule.mem_sup.1 (h i)
    rw [jac_eq] at hm
    have : Ideal.Quotient.mk J (j + m) = m • Ideal.Quotient.mk J 1 := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hj, zero_add, Algebra.smul_def, map_one, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem_smul hm trivial
  rw [key, Submodule.mem_bot] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.1 hx

theorem finite_lvl [CA.IsCNL R] [Finite (IsLocalRing.ResidueField R)] (J : Ideal R) (N : ℕ) : Finite (R ⧸ lvl J N) := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  have : IsNoetherianRing R := CA.IsCNL.isNoetherianRing
  have h1 : Finite (R ⧸ IsLocalRing.maximalIdeal R) := ‹Finite (IsLocalRing.ResidueField R)›
  have h2 := Ideal.finite_quotient_pow (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)) N
  have le : IsLocalRing.maximalIdeal R ^ N ≤ lvl J N := by rw [lvl, jac_eq]; exact le_sup_right
  exact .of_surjective _ (Ideal.Quotient.factor_surjective le)

theorem exists_lim [CA.IsCNL R] {𝔟 J : Ideal R} (hJ : J ≤ 𝔟) (b : ℕ → R) (hb : ∀ N, b N ∈ 𝔟)
    (hc : ∀ N, b (N + 1) - b N ∈ lvl J N) : ∃ x ∈ 𝔟, ∀ N, x - b N ∈ lvl J N := by
  have : IsLocalRing R := CA.IsCNL.isLocalRing
  have hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R := CA.IsCNL.isAdicComplete
  have hc' : ∀ N, ∃ j ∈ J, ∃ m ∈ IsLocalRing.maximalIdeal R ^ N, b (N + 1) - b N = j + m := fun N => by
    obtain ⟨j, hj, m, hm, e⟩ := Submodule.mem_sup.1 (hc N)
    rw [jac_eq] at hm
    exact ⟨j, hj, m, hm, e.symm⟩
  choose j hj m hm e using hc'
  have hmb : ∀ N, m N ∈ 𝔟 := fun N => by
    have : m N = (b (N + 1) - b N) - j N := by rw [e]; ring
    rw [this]; exact sub_mem (sub_mem (hb _) (hb _)) (hJ (hj N))
  let c : ℕ → R := fun N => ∑ i ∈ Finset.range N, m i
  have cd : ∀ a d, c (a + d) - c a ∈ IsLocalRing.maximalIdeal R ^ a := fun a d => by
    induction d with
    | zero => simp
    | succ d ih =>
      have : c (a + (d + 1)) - c a = (c (a + d) - c a) + m (a + d) := by
        simp only [c, ← add_assoc, Finset.sum_range_succ]; ring
      rw [this]
      exact add_mem ih (Ideal.pow_le_pow_right (Nat.le_add_right a d) (hm _))
  obtain ⟨L, hL⟩ := hcomp.toIsPrecomplete.prec (f := c) fun {a n} h => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := neg_mem (cd a d)
    rwa [neg_sub] at this
  have hL' : ∀ N, c N - L ∈ IsLocalRing.maximalIdeal R ^ N := fun N => by
    have := hL N
    rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
  have Lb : L ∈ 𝔟 := mem_of_forall_lvl fun N => by
    rw [lvl, jac_eq]
    have : L = c N - (c N - L) := by ring
    rw [this]
    exact sub_mem (Submodule.mem_sup_left (Ideal.sum_mem _ fun i _ => hmb i)) (Submodule.mem_sup_right (hL' N))
  have tel : ∀ N, b N = b 0 + c N + ∑ i ∈ Finset.range N, j i := fun N => by
    induction N with
    | zero => simp [c]
    | succ N ih =>
      simp only [c, Finset.sum_range_succ] at ih ⊢
      have := e N
      linear_combination ih + this
  refine ⟨b 0 + L, add_mem (hb 0) Lb, fun N => ?_⟩
  have : b 0 + L - b N = -(c N - L) - ∑ i ∈ Finset.range N, j i := by rw [tel N]; ring
  rw [this, lvl, jac_eq]
  exact sub_mem (neg_mem (Submodule.mem_sup_right (hL' N))) (Submodule.mem_sup_left (Ideal.sum_mem _ fun i _ => hj i))

theorem exists_lift [CA.IsCNL R] {𝔟 J : Ideal R} (hJ : J ≤ 𝔟) (x : ∀ N, R ⧸ lvl J N)
    (hx : ∀ N, x N ∈ 𝔟.map (Ideal.Quotient.mk (lvl J N)))
    (hc : ∀ N, Ideal.Quotient.factor (lvl_anti J N.le_succ) (x (N + 1)) = x N) :
    ∃ b ∈ 𝔟, ∀ N, Ideal.Quotient.mk (lvl J N) b = x N := by
  choose b hb e using fun N => (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (hx N)
  obtain ⟨y, hy, hyb⟩ := exists_lim hJ b hb fun N => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e N, ← hc N, ← e (N + 1)]
    simp
  exact ⟨y, hy, fun N => by rw [← e N]; exact (Ideal.Quotient.eq.2 (hyb N))⟩

theorem exists_sections {X : ℕ → Type} [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] (π : ∀ N, X (N + 1) → X N) :
    ∃ s : ∀ N, X N, ∀ N, π N (s (N + 1)) = s N := by
  let F := CategoryTheory.Functor.ofOpSequence (C := Type) (X := X) fun N => TypeCat.ofHom (π N)
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => ‹∀ N, Finite (X N)› j.unop
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => ‹∀ N, Nonempty (X N)› j.unop
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun N => s (Opposite.op N), fun N => ?_⟩
  have := hs (CategoryTheory.homOfLE (Nat.le_succ N)).op
  rw [CategoryTheory.Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

end ArtinAllFieldsProofs.NewtonLifting
