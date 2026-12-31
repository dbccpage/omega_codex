import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.ConjugateForm

open Abc.ComplexTorus Abc.Galois
namespace Abc.ThetaFunction.Conjugate

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : AlgNumberField}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (RealVector (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g))}
section
variable {j : RealVector (Fin g) →+ A} {φ : pointwiseFixer (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : RealVector (Fin g)} {n : ℕ}

variable (j φ) in
def MovesPoint (σ : RingAut ℂ) (a a' : RealVector (Fin g)) : Prop :=
  ∃ h : σ ∈ pointwiseFixer (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem mem_fixer_of_forall_apply_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ pointwiseFixer (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem action_apply_action_inv_apply (s : pointwiseFixer (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem action_apply_injective (s : pointwiseFixer (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem exists_movesPoint_left_right (h : IsGaloisTorus Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : RealVector (Fin g)) :
    (∃ a', MovesPoint j φ σ a a') ∧ ∃ a', MovesPoint j φ σ a' a :=
  ⟨(h.mem ⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ : pointwiseFixer _)⁻¹ a).imp fun _ k =>
      ⟨mem_fixer_of_forall_apply_eq hσ, (congrArg _ k).trans (action_apply_action_inv_apply _ _)⟩⟩

theorem nsmul_eq_zero_iff_of_movesPoint (_ : ∀ z ∈ M, σ (e z) = e z) (k : MovesPoint j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (action_apply_injective _)]

theorem movesPoint_mul_of_movesPoint (h : MovesPoint j φ σ a a') (k : MovesPoint j φ τ a' a'') :
    MovesPoint j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem movesPoint_one_self (a : RealVector (Fin g)) : MovesPoint j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem sub_mem_ker_of_movesPoint (h : MovesPoint j φ σ a a') (k : MovesPoint j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem exists_finset_movesPoint_congr (h : IsGaloisTorus Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset AlgNumbers,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', MovesPoint j φ σ a a' → MovesPoint j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨mem_fixer_of_forall_apply_eq hτ, ?_⟩⟩
  have := hS ((⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ : pointwiseFixer _)⁻¹ * ⟨τ,
    mem_fixer_of_forall_apply_eq hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← action_apply_action_inv_apply ⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem exists_form_section_conjugate (h : IsGaloisTorus Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (RealVector (Fin g))) (F : RealVector (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * realSymplectic a b) → IsHolomorphicSection Ω 1 F ∧ ∀ l ∈ j.ker,
        levelTranslate 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        MovesPoint j φ σ a (U a) ∧ σ (realTheta Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (expPiI (16 * realSymplectic a b)) = expPiI (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.exists_continuousLinearEquiv_periodMap
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : IsFullLattice Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := exists_eq_lattice_of_mem (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (latticeVector l) = 0 ↔ ‖P.symm (P (latticeVector l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (realBasis g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (realBasis g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (standardBasis_mem_integralLattice i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × RealVector (Fin g)) :=
    ((φ ⟨σ, mem_fixer_of_forall_apply_eq hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have mn {z a} : (z, a) ∈ G ↔ φ ⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : IsConjugateGraph Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (exists_movesPoint_left_right h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (exists_movesPoint_left_right h hσ a).1.elim fun a' k => ⟨P a', mn.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [mn, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [mn, map_zero, map_zero, map_eq_zero_iff _ (action_apply_injective _)]; rfl,
    fun x => (h.hol ⟨σ, mem_fixer_of_forall_apply_eq hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, tf, q1, q2, q3⟩ := cg.exists_normalised_theta
  let η : RealVector (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * hermitianForm H (P a) (P a))
  have td := differentiable_pi.1 tf.diff
  let A : LinearMap.BilinForm ℝ (RealVector (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (hermitianForm H (P a) (P b)).im)
    (fun _ _ _ => by simp [hermitianForm, mulVec_add]) (fun _ _ _ => by
      simp [hermitianForm, mulVec_smul])
    (fun _ _ _ => by simp [hermitianForm]) fun _ _ _ => by simp [hermitianForm]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = expPiI (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, q1 (P l) ⟨l, hl, rfl⟩, smul_smul, expPiI]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, hermitianForm_add_add,
        hermitianForm_conj tf.herm (P a) (P l)]
      congr 1
      have := Complex.sub_conj (hermitianForm H (P a) (P l))
      push_cast at this
      change _ = _ * ((hermitianForm H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := q2 0 0 G.zero_mem
    exact (additionLaw_thetaVector_four h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (IsNormalisedTheta.posSemidef tf lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      exists_differentiable_hermitianForm_period h.sg tf.herm fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((td 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • periodPoint Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, expPiI, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [hermitianForm, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [levelTranslate, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← expPiI_add, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      realSymplectic_smul_fst, realSymplectic_smul_fst, realSymplectic_smul_snd,
        realSymplectic_eq_neg_swap l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, expPiI_zero, one_mul]
  · obtain ⟨U, d, hU⟩ := q3 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, u2, u3⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨mem_fixer_of_forall_apply_eq hσ, u1⟩, ?_, fun b hb => (u3 b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : RealVector (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun u2 0).trans (mul_assoc _ _ _))
    have : realCharacteristic (0 : LevelIndex (Fin g) 4) = 0 := by ext <;> simp [realCharacteristic]
    rw [thetaCoordinate, this, levelTranslate_one_zero, Nat.cast_smul_eq_nsmul]

variable (j) in
def IsIntegralForm (B : LinearMap.BilinForm ℝ (RealVector (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def ActsOnPairing (B : LinearMap.BilinForm ℝ (RealVector (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → MovesPoint j φ σ a a' →
    MovesPoint j φ σ b b' →
    σ (expPiI (16 * realSymplectic a b) ^ (2 * n)) = expPiI (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (RealVector (Fin g))}

theorem actsOnPairing_of_forall_level (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : IsIntegralForm j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g), ∀ a, j (n • a) = 0 →
      MovesPoint j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (expPiI (16 * realSymplectic a b)) = expPiI (B (U a) (U b))) :
        ActsOnPairing j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (sub_mem_ker_of_movesPoint m (hU a ha).1) _
    ((nsmul_eq_zero_iff_of_movesPoint hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((nsmul_eq_zero_iff_of_movesPoint hσ (hU a ha).1 n).1 ha) _ (sub_mem_ker_of_movesPoint m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← exponential_nat_mul, ← exponential_nat_mul]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (expPiI_congr (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem form_unique_of_actsOnPairing (h : IsGaloisTorus Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : ActsOnPairing j φ B σ)
    (k' : ActsOnPairing j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine bilinForm_ext_of_nsmul_basis m0 fun i i' => ?_
  have h1 := hm _ (standardBasis_mem_integralLattice i)
  have h2 := hm _ (standardBasis_mem_integralLattice i')
  generalize m • realBasis g i = x at h1
  generalize m • realBasis g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : RealVector (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (exists_movesPoint_left_right h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (exists_movesPoint_left_right h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (nsmul_eq_zero_iff_of_movesPoint hσ ha n).2 (by rwa [c])
  have b1 := (nsmul_eq_zero_iff_of_movesPoint hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 b1 ha hb).symm.trans (k' n a b _ _ n0 a1 b1 ha hb)
  rw [← exponential_nat_mul, ← exponential_nat_mul] at q
  obtain ⟨z, hz⟩ :=
    exists_int_of_expPi_two_mul_eq_one (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (expPiI_ne_zero ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← expPiI_add, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem exists_eq_pairing_pow (h : IsGaloisTorus Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = expPiI (16 * realSymplectic a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := mem_integralLattice_iff.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := mem_integralLattice_iff.1 (h.ker.1 hb)
  have := realSymplectic_latticeVector_eq_intCast l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, realSymplectic_smul_fst,
    realSymplectic_smul_snd] at this
  refine mem_range_of_isAlgebraic e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← exponential_nat_mul, expPiI_congr (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), expPiI_zero]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem countable_integral_forms (h : IsGaloisTorus Ω j φ) :
    {B | IsIntegralForm j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (RealVector (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • realBasis g i.1) (m • realBasis g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => bilinForm_ext_of_nsmul_basis m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (standardBasis_mem_integralLattice i.1)) _
    (hm _ (standardBasis_mem_integralLattice i.2))
  exact ⟨z, hz.symm⟩

theorem exists_finset_actsOnPairing_symplectic (h : IsGaloisTorus Ω j φ) :
    ∃ S : Finset AlgNumbers, ∀ γ : AbsGalois M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → ActsOnPairing j φ (sixteenSymplectic g) σ := by
  have fm : ∀ {γ : AbsGalois M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (countable_integral_forms h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset AlgNumbers,
      ∀ (γ γ' : AbsGalois M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', MovesPoint j φ σ a a' → MovesPoint j φ σ' a a') ∧ (∀ b', MovesPoint j φ σ b b' →
        MovesPoint j φ σ' b b') ∧
        σ (expPiI (16 * realSymplectic a b) ^ (2 * n)) = σ'
          (expPiI (16 * realSymplectic a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := exists_finset_movesPoint_congr h n0 ha
    obtain ⟨S', hS'⟩ := exists_finset_movesPoint_congr h n0 hb
    obtain ⟨z, hz⟩ := exists_eq_pairing_pow h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (fm h₃) (fm h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (fm h₃) (fm h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    exists_open_subset_of_countable_cover (M := M) (ι := {B | IsIntegralForm j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → ActsOnPairing j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := exists_ringAut_complex_over e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := exists_form_section_conjugate h (fm h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, u₂, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (actsOnPairing_of_forall_level (fm h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (u₂ _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, ActsOnPairing, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := exists_ringAut_complex_over e γ'.1
      obtain ⟨u₁, u₂, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (u₂ _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := exists_ringAut_complex_over e γ₀.1
  obtain ⟨a'', q⟩ := (exists_movesPoint_left_right h (fm h₀) a').1
  obtain ⟨b'', q'⟩ := (exists_movesPoint_left_right h (fm h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((nsmul_eq_zero_iff_of_movesPoint (fm hσ) m n).1 ha)
    ((nsmul_eq_zero_iff_of_movesPoint (fm hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (movesPoint_mul_of_movesPoint m q) (movesPoint_mul_of_movesPoint m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [sixteenSymplectic]

end

theorem IsGaloisTorus.exists_finset_theta_law [NumberField M] {j : RealVector (Fin g) →+ A}
    {φ : pointwiseFixer (e '' M) →* Module.End ℤ A}
    (h : IsGaloisTorus Ω j φ) :
    ∃ S : Finset AlgNumbers, ∀ σ : pointwiseFixer (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : RealVector (Fin g) →ₗ[ℝ] RealVector (Fin g)) (d : ℂ), (∀ l ∈ realLattice g,
        U l ∈ realLattice g) ∧ ∀ a, n • a ∈ realLattice g →
        φ σ (j a) = j (U a) ∧ σ.1 (realTheta Ω a) = d * realTheta Ω (U a) ∧
          ∀ b, n • b ∈ realLattice g →
            σ.1 (expPiI (realSymplectic a b)) = expPiI (realSymplectic (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := exists_finset_actsOnPairing_symplectic h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : RealVector (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => exists_finset_movesPoint_congr h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • realBasis g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (standardBasis_mem_integralLattice i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := exists_absGalois_restrict e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have fm : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := exists_form_section_conjugate h fm
  obtain rfl :=
    form_unique_of_actsOnPairing h fm (actsOnPairing_of_forall_level fm a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (RealVector (Fin g)) :=
    (realLattice g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : RealVector (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have l2 : ∀ a ∈ Λ, MovesPoint j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have l3 : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ realLattice g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ realLattice g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (realBasis g i) - realBasis g i) ∈ realLattice g :=
    fun i => by
    have := h.ker.1 (sub_mem_ker_of_movesPoint
      (l2 _ (l3 _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ standardBasis_mem_integralLattice i)))
      (hS i 1 σ (fun _ _ => rfl) fm (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (movesPoint_one_self _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (latticeVector l) = latticeVector l + ((2 * c : ℕ) : ℝ) • latticeVector l' := fun l => by
    obtain ⟨l', e⟩ :=
      mem_integralLattice_iff.1 (integralLattice_le_of_standardBasis (G := (realLattice g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (mem_integralLattice_iff.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have w3 : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (expPiI (realSymplectic a b)) = expPiI (realSymplectic (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [sixteenSymplectic, LinearMap.mk₂_apply] at this
    simp only [map_smul, realSymplectic_smul_fst, realSymplectic_smul_snd] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    exists_conj_theta_eq_of_conj_section (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.isHolomorphicSection_realTheta f1
    h.sg.realTheta_ne_zero (fun l => by
      rw [← Int.cast_natCast, ← latticeVector_zsmul, h.sg.levelTranslate_latticeVector_realTheta,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (mem_integralLattice_iff.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, latticeVector_add, latticeVector_zsmul, latticeVector_zsmul, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [latticeVector_add, latticeVector_zsmul, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) w3
    (fun l => l3 _ (one_dvd _) (by simpa using mem_integralLattice_iff.2 ⟨l, rfl⟩))
    fun b => l3 (k := c) _ ⟨n * 2, by ring⟩ ((exists_smul_realCharacteristic_eq b).elim fun l e =>
      mem_integralLattice_iff.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have l4 : ∀ a, n • a ∈ realLattice g → a ∈ Λ := fun a => l3 a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(l2 a (l4 a ha)).2, hd a (l4 a ha),
    fun b hb => w3 a (l4 a ha) b (l4 b hb)⟩⟩
  obtain ⟨l, rfl⟩ := mem_integralLattice_iff.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (mem_integralLattice_iff.2 ⟨l', rfl⟩) _)

end Abc.ThetaFunction.Conjugate
