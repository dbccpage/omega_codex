import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part20

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Subgroup IntermediateField
open ProPGrothendieck.CurveTowers.R (PadicElementCondition)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois (actionToAlgEquiv continuous_actionToAlgEquiv actionToAlgEquiv_apply)
open scoped Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {A P : Type} [Group A] [Group P] (φ : P →* A) (Z : Subgroup A) (f : A) (S : Subgroup P) (J : ℕ)
def lfW : Set A := {γ | ∃ s ∈ S, ∃ σ ∈ Z, ∃ j < J, γ = φ s * σ * f ^ j}
variable {φ Z f S J}
theorem closure_subset_normal_form {c : P → P} {K : Subgroup P} (KS : K ≤ S) (cS : ∀ s ∈ S, c s ∈ S) (r1 : ∀ σ ∈ Z, ∀ d, ∃ k ∈ K, σ * φ d = φ (d * k) * σ) (r2 : ∀ d, f * φ d = φ (c d) * f)
    (r3 : ∀ σ ∈ Z, f * σ * f⁻¹ ∈ Z) (J0 : J ≠ 0) (r4 : f ^ J ∈ Z) : (closure (φ '' S ∪ Z ∪ {f}) : Set A) ⊆ lfW φ Z f S J := by
  have L1 : ∀ γ ∈ lfW φ Z f S J, ∀ s' ∈ S, φ s' * γ ∈ lfW φ Z f S J := by
    rintro _ ⟨s, hs, σ, hσ, j, hj, rfl⟩ s' hs'
    exact ⟨s' * s, S.mul_mem hs' hs, σ, hσ, j, hj, by rw [map_mul]; group⟩
  have L2 : ∀ γ ∈ lfW φ Z f S J, ∀ σ' ∈ Z, σ' * γ ∈ lfW φ Z f S J := by
    rintro _ ⟨s, hs, σ, hσ, j, hj, rfl⟩ σ' hσ'
    obtain ⟨k, hk, e⟩ := r1 σ' hσ' s
    exact ⟨s * k, S.mul_mem hs (KS hk), σ' * σ, Z.mul_mem hσ' hσ, j, hj, by rw [← mul_assoc, ← mul_assoc, e]; group⟩
  have L3 : ∀ γ ∈ lfW φ Z f S J, f * γ ∈ lfW φ Z f S J := by
    rintro _ ⟨s, hs, σ, hσ, j, hj, rfl⟩
    have e : f * (φ s * σ * f ^ j) = φ (c s) * (f * σ * f⁻¹) * f ^ (j + 1) := by
      rw [← mul_assoc, ← mul_assoc, r2]; group
    by_cases h : j + 1 < J
    · exact ⟨c s, cS s hs, _, r3 σ hσ, j + 1, h, e⟩
    · exact ⟨c s, cS s hs, f * σ * f⁻¹ * f ^ J, Z.mul_mem (r3 σ hσ) r4, 0, Nat.pos_of_ne_zero J0, by
        rw [e, show j + 1 = J by omega, pow_zero, mul_one, mul_assoc]⟩
  have L4 : ∀ n : ℕ, ∀ γ ∈ lfW φ Z f S J, f ^ n * γ ∈ lfW φ Z f S J := fun n => by
    induction n with
    | zero => exact fun γ h => by rwa [pow_zero, one_mul]
    | succ n ih => exact fun γ h => by rw [pow_succ', mul_assoc]; exact L3 _ (ih γ h)
  intro γ hγ
  induction hγ using closure_induction_left with
  | one => exact ⟨1, S.one_mem, 1, Z.one_mem, 0, Nat.pos_of_ne_zero J0, by simp⟩
  | mul_left x hx y _ ih =>
    rcases hx with (⟨s', hs', rfl⟩ | hx) | rfl
    · exact L1 y ih s' hs'
    · exact L2 y ih x hx
    · exact L3 y ih
  | inv_mul_cancel x hx y _ ih =>
    rcases hx with (⟨s', hs', rfl⟩ | hx) | rfl
    · rw [← map_inv]; exact L1 y ih _ (S.inv_mem hs')
    · exact L2 y ih _ (Z.inv_mem hx)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero J0
      have := L4 i _ (L2 y ih _ (Z.inv_mem r4))
      rwa [show x ^ i * ((x ^ i.succ)⁻¹ * y) = x⁻¹ * y by rw [Nat.succ_eq_add_one]; group] at this
variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace P]
theorem isClosed_normal_form (cφ : Continuous φ) (cS : IsCompact (S : Set P)) (cZ : IsClosed (Z : Set A)) : IsClosed (lfW φ Z f S J) := by
  have : lfW φ Z f S J = ⋃ j ∈ Finset.range J, (fun γ => γ * (f ^ j)⁻¹) ⁻¹' ((φ '' S) * (Z : Set A)) := by
    ext γ
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨s, hs, σ, hσ, j, hj, rfl⟩
      exact ⟨j, hj, by rw [mul_inv_cancel_right]; exact Set.mul_mem_mul (Set.mem_image_of_mem φ hs) hσ⟩
    · rintro ⟨j, hj, _, ⟨s, hs, rfl⟩, σ, hσ, e⟩
      exact ⟨s, hs, σ, hσ, j, hj, by rw [show φ s * σ = γ * (f ^ j)⁻¹ from e, inv_mul_cancel_right]⟩
  rw [this]
  exact isClosed_biUnion_finset fun j _ => (cZ.mul_left_of_isCompact (cS.image cφ)).preimage (continuous_mul_const _)
end
theorem isClosed_algEquiv_stabilizer {k E : Type} [Field k] [Field E] [Algebra k E] [Algebra.IsIntegral k E] (x : E) : IsClosed {σ : E ≃ₐ[k] E | σ x = x} := by
  have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  convert IntermediateField.fixingSubgroup_isClosed k⟮x⟯ using 1
  ext σ
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h y hy => ?_, fun h => h x (mem_adjoin_simple_self k x)⟩
  induction hy using adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact h
  | algebraMap y => exact σ.commutes y
  | add y z _ _ a b => rw [map_add, a, b]
  | inv y _ a => rw [map_inv₀, a]
  | mul y z _ _ a b => rw [map_mul, a, b]
structure lfH (X : Fr p) (N : Subfield X.T.KK) (Φ : RingAut X.T.KK) (c : MulAut X.P) (K : Subgroup X.P) (B : IntermediateField ℚ_[p] (Qb p)) (o J : ℕ) (b : Qb p) : Prop where
  md : X.IsModelOverPadicField N
  ac : X.ActsWithOrderPrimeToP N Φ c
  te : ∀ a : Qb p, PadicElementCondition a → Φ (algebraMap _ _ a) = algebraMap _ _ a
  nK : K.Normal
  cK : ∀ k ∈ K, c k ∈ K
  clK : IsClosed (K : Set X.P)
  po : ¬ p ∣ o
  ho : ∀ n d, d⁻¹ * (c ^ (o * n)) d ∈ K
  z3 : ∀ d, (∀ u, d * u * d⁻¹ * u⁻¹ ∈ K) → d ∈ K
  nB : Normal ℚ_[p] B
  bB : b ∈ B
  tu : RotatesByRootOfOrder X Φ b o
  J0 : J ≠ 0
  hJ : Φ ^ J ∈ InertialCentralizingMaps X N K B
section
variable {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK} {c : MulAut X.P} {K : Subgroup X.P} {B : IntermediateField ℚ_[p] (Qb p)} {o J : ℕ} {b : Qb p}
theorem ringAut_fixes_padic_numbers (md : X.IsModelOverPadicField N) {θ : RingAut X.T.KK} (h : ∀ a ∈ N, θ a = a) (x : ℚ_[p]) : θ (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x) := by
  obtain ⟨S, hS⟩ := md.2.1
  exact h _ (hS ▸ Subfield.subset_closure (Or.inr ⟨x, rfl⟩))
theorem pow_mul_action_eq_action_pow_mul (ac : X.ActsWithOrderPrimeToP N Φ c) (n : ℕ) : ∀ d, Φ ^ n * X.T.af d = X.T.af ((c ^ n) d) * Φ ^ n :=
  n.rec (by simp) fun n b d => by rw [pow_succ, mul_assoc, ac.2.2.1, ← mul_assoc, b, mul_assoc, pow_succ]; rfl
variable (h : lfH X N Φ c K B o J b)
include h
theorem conj_mem_zc {σ : RingAut X.T.KK} (hσ : σ ∈ InertialCentralizingMaps X N K B) : Φ * σ * Φ⁻¹ ∈ InertialCentralizingMaps X N K B := by
  have i1 : ∀ a ∈ N, Φ⁻¹ a = a := fun a m => Φ.symm_apply_eq.2 (h.ac.1 a m).symm
  obtain ⟨g, hg⟩ := exists_algHom_on_constants Φ⁻¹ (ringAut_fixes_padic_numbers h.md i1)
  have := h.nB
  refine ⟨fun a m => ?_, fun a m => ?_, fun d => ?_⟩
  · rw [RingAut.mul_apply, RingAut.mul_apply, i1 a m, hσ.1 a m, h.ac.1 a m]
  · rw [RingAut.mul_apply, RingAut.mul_apply, hg, hσ.2.1 (g a) (m.imp (algHom_mem_of_normal_constants g B) fun ⟨n, n0, e⟩ => ⟨n, n0, by rw [← map_pow, e]⟩), ← hg]
    exact Φ.apply_symm_apply _
  · obtain ⟨k, hk, h2⟩ := hσ.2.2 (c⁻¹ d)
    have h1 : Φ * X.T.af (c⁻¹ d) = X.T.af d * Φ := by rw [h.ac.2.2.1, MulAut.apply_inv_self]
    have h3 : Φ * X.T.af (c⁻¹ d * k) = X.T.af (d * c k) * Φ := by rw [h.ac.2.2.1, map_mul, MulAut.apply_inv_self]
    refine ⟨c k, h.cK k hk, ?_⟩
    calc Φ * σ * Φ⁻¹ * X.T.af d = Φ * σ * (Φ⁻¹ * (X.T.af d * Φ)) * Φ⁻¹ := by group
      _ = Φ * (σ * X.T.af (c⁻¹ d)) * Φ⁻¹ := by rw [← h1]; group
      _ = Φ * X.T.af (c⁻¹ d * k) * σ * Φ⁻¹ := by rw [h2]; group
      _ = X.T.af (d * c k) * (Φ * σ * Φ⁻¹) := by rw [h3]; group
theorem mem_of_fixes_common_fixed_elements_via_galois (S : Subgroup X.P) (clS : IsClosed (S : Set X.P)) (KS : K ≤ S) (cS : ∀ s ∈ S, c s ∈ S) (u : X.P)
    (hu : ∀ a : X.T.KK, (∀ s ∈ S, X.T.af s a = a) → (∀ σ ∈ InertialCentralizingMaps X N K B, σ a = a) → Φ a = a → X.T.af u a = a) : u ∈ S := by
  have := h.md.2.2.2
  have : CharZero X.T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) X.T.KK).injective
  have : CharZero N := (algebraMap N X.T.KK).charZero
  have : IsGalois N X.T.KK := {}
  let R : (X.T.KK ≃ₐ[N] X.T.KK) →* RingAut X.T.KK := MonoidHom.mk' AlgEquiv.toRingEquiv fun _ _ => rfl
  have Ri : Function.Injective R := fun x y e => AlgEquiv.ext fun z => DFunLike.congr_fun e z
  have hM : ∀ (f : X.P) (m : N), X.T.af f (algebraMap N X.T.KK m) = algebraMap N X.T.KK m := fun f m =>
    (tower_mem_fixedField_top_iff X.T _).1 (h.md.2.2.1 ▸ subset_adjoin _ _ m.2) f
  let φ := actionToAlgEquiv hM
  have cφ : Continuous φ := continuous_actionToAlgEquiv X.T.lin.2 hM
  have Rφ : ∀ d, R (φ d) = X.T.af d := fun d => RingEquiv.ext fun _ => rfl
  let up (θ : RingAut X.T.KK) (hθ : ∀ a ∈ N, θ a = a) : X.T.KK ≃ₐ[N] X.T.KK := AlgEquiv.ofRingEquiv (f := θ) fun m => hθ m.1 m.2
  have Ru : ∀ θ hθ, R (up θ hθ) = θ := fun θ hθ => RingEquiv.ext fun _ => rfl
  let Z : Subgroup (X.T.KK ≃ₐ[N] X.T.KK) := (zcSubgroup h.md K B).comap R
  have mZ : ∀ σ, σ ∈ Z ↔ R σ ∈ InertialCentralizingMaps X N K B := fun _ => Iff.rfl
  have r1 : ∀ σ ∈ Z, ∀ d, ∃ k ∈ K, σ * φ d = φ (d * k) * σ := fun σ hσ d => by
    obtain ⟨k, hk, e⟩ := ((mZ σ).1 hσ).2.2 d
    exact ⟨k, hk, Ri (by rw [map_mul, map_mul, Rφ, Rφ, e])⟩
  have r2 : ∀ d, up Φ h.ac.1 * φ d = φ (c d) * up Φ h.ac.1 := fun d => Ri (by rw [map_mul, map_mul, Rφ, Rφ, Ru, h.ac.2.2.1])
  have r3 : ∀ σ ∈ Z, up Φ h.ac.1 * σ * (up Φ h.ac.1)⁻¹ ∈ Z := fun σ hσ => (mZ _).2 (by rw [map_mul, map_mul, map_inv, Ru]; exact conj_mem_zc h hσ)
  have r4 : up Φ h.ac.1 ^ J ∈ Z := (mZ _).2 (by rw [map_pow, Ru]; exact h.hJ)
  have cZ : IsClosed (Z : Set (X.T.KK ≃ₐ[N] X.T.KK)) := by
    have e : (Z : Set (X.T.KK ≃ₐ[N] X.T.KK)) = (⋂ a ∈ {a : Qb p | a ∈ B ∨ PadicElementCondition a}, {σ | σ (algebraMap _ _ a) = algebraMap _ _ a}) ∩
        ⋂ d : X.P, (fun σ => (φ d)⁻¹ * σ * φ d * σ⁻¹) ⁻¹' (φ '' K) := by
      ext σ
      simp only [SetLike.mem_coe, mZ, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨-, a, b⟩
        refine ⟨fun x hx => a x hx, fun d => ?_⟩
        obtain ⟨k, hk, e⟩ := r1 σ ((mZ σ).2 ⟨fun x hx => σ.commutes ⟨x, hx⟩, a, b⟩) d
        exact ⟨k, hk, by rw [mul_assoc (φ d)⁻¹, e, map_mul]; group⟩
      · rintro ⟨a, b⟩
        refine ⟨fun x hx => σ.commutes ⟨x, hx⟩, fun x hx => a x hx, fun d => ?_⟩
        obtain ⟨k, hk, e⟩ := b d
        refine ⟨k, hk, ?_⟩
        rw [← Rφ, ← Rφ, ← map_mul, ← map_mul, map_mul φ, e]
        congr 1
        group
    rw [e]
    exact (isClosed_biInter fun a _ => isClosed_algEquiv_stabilizer _).inter (isClosed_iInter fun d => ((h.clK.isCompact.image cφ).isClosed).preimage (by fun_prop))
  have sub := closure_subset_normal_form KS cS r1 r2 r3 h.J0 r4
  have mem : φ u ∈ (Subgroup.closure (φ '' S ∪ Z ∪ {up Φ h.ac.1})).topologicalClosure := by
    have key := InfiniteGalois.fixingSubgroup_fixedField (⟨(Subgroup.closure (φ '' S ∪ Z ∪ {up Φ h.ac.1})).topologicalClosure, isClosed_topologicalClosure _⟩ : ClosedSubgroup (X.T.KK ≃ₐ[N] X.T.KK))
    refine key.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => ?_)
    have g : ∀ γ ∈ φ '' S ∪ Z ∪ {up Φ h.ac.1}, γ a = a := fun γ hγ => (IntermediateField.mem_fixedField_iff _ _).1 ha γ (le_topologicalClosure _ (Subgroup.subset_closure hγ))
    exact hu a (fun s hs => g _ (Or.inl (Or.inl ⟨s, hs, rfl⟩))) (fun σ hσ => g (up σ hσ.1) (Or.inl (Or.inr ((mZ _).2 (by rw [Ru]; exact hσ))))) (g _ (Or.inr rfl))
  obtain ⟨s, hs, σ, hσ, j, -, e⟩ := closure_minimal sub (isClosed_normal_form cφ clS.isCompact cZ) (by rw [← topologicalClosure_coe]; exact mem)
  have hσ' := (mZ σ).1 hσ
  have e1 : X.T.af (s⁻¹ * u) = R σ * Φ ^ j := by
    have := congrArg R e
    rw [map_mul, map_mul, map_pow, Rφ, Rφ, Ru] at this
    rw [map_mul, this, map_inv]; group
  have fN : ∀ a ∈ N, (Φ ^ j) a = a := fun a m => by
    clear e1 e
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, RingAut.mul_apply, h.ac.1 a m, ih]
  obtain ⟨g, hg⟩ := exists_algHom_on_constants (Φ ^ j) (ringAut_fixes_padic_numbers h.md fN)
  have := h.nB
  have fb : (Φ ^ j) (algebraMap _ _ b) = algebraMap _ _ b := by
    have := DFunLike.congr_fun e1 (algebraMap _ _ b)
    rw [X.T.lin.1, RingAut.mul_apply, hg, hσ'.2.1 _ (Or.inl (algHom_mem_of_normal_constants g B h.bB))] at this
    rw [hg, ← this]
  obtain ⟨n, rfl⟩ := dvd_of_pow_fixes_constant (ringAut_fixes_padic_numbers h.md h.ac.1) h.te h.po h.tu j fb
  have := h.nK
  have k1 : s⁻¹ * u ∈ K := h.z3 _ fun d => by
    obtain ⟨k', hk', e2⟩ := hσ'.2.2 (d * (d⁻¹ * (c ^ (o * n)) d))
    have e3 : X.T.af (s⁻¹ * u * d) = X.T.af (d * (d⁻¹ * (c ^ (o * n)) d) * k' * (s⁻¹ * u)) := by
      rw [map_mul, e1, mul_assoc, pow_mul_action_eq_action_pow_mul h.ac, ← mul_assoc, ← mul_inv_cancel_left d ((c ^ (o * n)) d), e2, map_mul _ _ (s⁻¹ * u), e1, mul_inv_cancel_left]
      group
    rw [X.T.inj e3]
    have := Normal.conj_mem inferInstance _ (K.mul_mem (h.ho n d) hk') d
    convert this using 1
    group
  have := S.mul_mem hs (KS k1)
  rwa [mul_inv_cancel_left] at this
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
