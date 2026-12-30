import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Subgroup IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem ringAut_pow_apply_of_fixed {F : Type} [Field F] {Φ : RingAut F} {a : F} (h : Φ a = a) (n : ℕ) : (Φ ^ n) a = a := by
  induction n with
  | zero => rfl
  | succ n i => rw [pow_succ, RingAut.mul_apply, h, i]
theorem exists_finiteDimensional_lfH (st : ST) {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK} {c : MulAut X.P} (ph : IsTameInertialTrivialOnProP X N Φ c) (H : OpenSubgroup X.P) (hH : ∀ d ∈ H, c d ∈ H) (tu : ∀ n ≠ 0, ¬ p ∣ n → ∃ b, RotatesByRootOfOrder X Φ b n) :
    ∃ (B : IntermediateField ℚ_[p] (Qb p)) (o J : ℕ) (b : Qb p), FiniteDimensional ℚ_[p] B ∧ lfH X N Φ c (ProPQuotientKernel p H.toSubgroup.normalCore) B o J b := by
  obtain ⟨md, ac, te, -⟩ := ph
  have := H.toSubgroup.quotient_finite_of_isOpen H.isOpen
  have : H.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  let C : OpenSubgroup X.P := ⟨H.toSubgroup.normalCore, isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ H.isClosed)⟩
  have nC : C.toSubgroup.Normal := normalCore_normal _
  have hC : ∀ d ∈ C, c d ∈ C := fun d m u => by simpa using hH _ (m (c.symm u))
  have n0 : ∀ {n}, ¬ p ∣ n → n ≠ 0 := fun o e => o (e ▸ dvd_zero p)
  obtain ⟨o, po, ho⟩ := exists_coprime_pow_mem_proPQuotientKernel st ac C hC
  obtain ⟨b, hb⟩ := tu o (n0 po) po
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b)
  obtain ⟨S, hS⟩ := essFiniteType_iff.1 (inferInstance : Algebra.EssFiniteType ℚ_[p] (normalClosure ℚ_[p] ℚ_[p]⟮b⟯ (Qb p)))
  choose m pm hm using ac.2.2.2
  obtain ⟨⟨s⟩, -, z3⟩ := st p X C
  have cm : ∀ (n : ℕ) d, Φ ^ n * X.T.af d = X.T.af ((c ^ n) d) * Φ ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n i => exact fun d => by rw [pow_succ, mul_assoc, ac.2.2.1, ← mul_assoc, i, mul_assoc, pow_succ c]; rfl
  refine ⟨_, o, o * ∏ a ∈ S, m (algebraMap _ _ a), b, inferInstance, md, ac, te, kn_normal₂ _, map_mem_kn_of_continuous c.toMonoidHom ac.2.1 hC, ?_, po, ho, fun d h => z3 d nC fun u _ => h u, normalClosure.normal ℚ_[p] ℚ_[p]⟮b⟯ (Qb p),
    le_normalClosure _ (mem_adjoin_simple_self _ b), hb, mul_ne_zero (n0 po) (Finset.prod_ne_zero_iff.2 fun a _ => n0 (pm _)), fun a h => ringAut_pow_apply_of_fixed (ac.1 a h) _, fun a => Or.rec (fun h => ?_) fun h => ringAut_pow_apply_of_fixed (te a h) _,
    fun d => ⟨_, ho _ d, by rw [mul_inv_cancel_left, cm]⟩⟩
  · exact s.ok.2.2.1 ▸ C.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage s.ok.1)
  rw [SetLike.mem_coe, ← hS] at h
  induction h using adjoin_induction with
  | mem x h => obtain ⟨k, e⟩ := (Finset.dvd_prod_of_mem (fun a => m (algebraMap _ _ a)) h).mul_left o; rw [e, pow_mul]; exact ringAut_pow_apply_of_fixed (hm _) _
  | algebraMap x => exact ringAut_pow_apply_of_fixed (ac.1 _ (md.2.1.elim fun _ e => e.ge (Subfield.subset_closure (.inr ⟨x, rfl⟩)))) _
  | add x y _ _ i j => rw [map_add, map_add, i, j]
  | inv x _ i => rw [map_inv₀, map_inv₀, i]
  | mul x y _ _ i j => rw [map_mul, map_mul, i, j]
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
