import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.DivisibilityTorsionPairing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FrobeniusFixedClasses.InvariantDivisorCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PicardTorsionPairing.FrobeniusFixedClasses.ClassAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusPlaces.FixedPeriodicPlaces

namespace AbsoluteGrothendieck.PicTorsionPairing
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
noncomputable section

structure isFrobeniusOnPlaces {p : ℕ} [Fact p.Prime] (X : Cv (Fb p)) (n : ℕ) (σ : X.F ≃+* X.F)
    (τ : Equiv.Perm (Place (Fb p) X.F)) : Prop where
  pos : 1 ≤ n
  cst : ∀ c : Fb p, σ (algebraMap (Fb p) X.F c) = algebraMap (Fb p) X.F (c ^ p ^ n)
  per : ∀ y : X.F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y
  ord : ∀ (V : Place (Fb p) X.F) (y : X.F), ord (τ V) (σ y) = ord V y
  fin : ∀ m : ℕ, 1 ≤ m → {V : Place (Fb p) X.F | (τ ^ m) V = V}.Finite
  places_periodic : ∀ V : Place (Fb p) X.F, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) V = V

variable {p : ℕ} [Fact p.Prime] {X : Cv (Fb p)}

theorem isFrobeniusOnPlaces_pow {n : ℕ} {σ : X.F ≃+* X.F} {τ : Equiv.Perm (Place (Fb p) X.F)} (h : isFrobeniusOnPlaces X n σ τ) {s : ℕ}
    (hs : 1 ≤ s) : isFrobeniusOnPlaces X (n * s) (σ ^ s) (τ ^ s) where
  pos := Nat.mul_pos h.pos hs
  cst c := by rw [pow_apply_algebraMap_const h.cst, pow_mul]
  per y := by
    obtain ⟨m, hm, e⟩ := h.per y
    exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul]; exact ringEquiv_pow_apply_of_fixed₂ e s⟩
  ord := ord_pow_apply_pow_apply_eq h.ord s
  fin m hm := by rw [← pow_mul]; exact h.fin _ (Nat.mul_pos hs hm)
  places_periodic V := by
    obtain ⟨m, hm, e⟩ := h.places_periodic V
    exact ⟨m, hm, by
      rw [← pow_mul, mul_comm, pow_mul]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self e s⟩

theorem Fr_exists (K : Dv (Fb p) X.F) (P : Place (Fb p) X.F) :
    ∃ (n : ℕ) (σ : X.F ≃+* X.F) (τ : Equiv.Perm (Place (Fb p) X.F)), isFrobeniusOnPlaces X n σ τ ∧ τ P = P ∧ Inv τ K := by
  classical
  obtain ⟨n, σ, hn, hσ, hx, -, hper⟩ := fr p X.F ∅
  obtain ⟨τ, hτ⟩ := exists_perm_place_ord_eq (k := Fb p) σ (fun c => ⟨_, hσ c⟩) fun c => by
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos n)
    exact ⟨d, by rw [← hσ, RingEquiv.symm_apply_apply]⟩
  have h : isFrobeniusOnPlaces X n σ τ := ⟨hn, hσ, hper, hτ, finite_places_fixed_by_pow p n hn σ hσ hx τ hτ, exists_pow_fixes_place p n σ hσ hx τ hτ⟩
  obtain ⟨M, hM, h1⟩ := exists_perm_pow_fixes_finset h.places_periodic (insert P K.support)
  exact ⟨_, _, _, isFrobeniusOnPlaces_pow h hM, h1 P (Finset.mem_insert_self _ _),
    invariant_of_perm_fixes_support fun x hx => h1 x (Finset.mem_insert_of_mem hx)⟩

theorem deg_canonical_and_dm_of_deg_eq_canonical {k : Type} [Field k] [IsAlgClosed k] {X : Cv k} {g : ℕ} {K : Dv k X.F}
    (h : ∀ D : Dv k X.F, (dm k (LL D) : ℤ) - dm k (LL (K - D)) = deg D + 1 - g) :
    deg K = 2 * (g : ℤ) - 2 ∧ ∀ E : Dv k X.F, deg E = 2 * (g : ℤ) - 2 →
      (E - K ∈ PrincipalDivisors₂ X → dm k (LL E) = g) ∧ (E - K ∉ PrincipalDivisors₂ X → dm k (LL E) = g - 1) := by
  have h0 := h 0
  have h1 := h K
  rw [sub_zero, C.riemannRochDim_zero, C.deg_zero] at h0
  rw [sub_self, C.riemannRochDim_zero] at h1
  have hK : deg K = 2 * (g : ℤ) - 2 := by omega
  refine ⟨hK, fun E hE => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · obtain ⟨f, hf, e⟩ := (mem_Pr_iff_exists_eq_dv _).1 hp
    rw [show E = K + C.dv k f by rw [← e, add_sub_cancel], C.riemannRochDim_add_principalDivisor K hf]
    omega
  · have h2 : dm k (LL (K - E)) = 0 := by
      by_contra hne
      obtain ⟨f, hf, e⟩ := (C.riemannRochDim_pos_iff _).1 (Nat.pos_of_ne_zero hne)
      refine hp ((mem_Pr_iff_exists_eq_dv _).2 ⟨f, hf, C.eq_of_le_of_deg (fun V => ?_) ?_⟩)
      · have := e V
        rw [Finsupp.sub_apply] at this
        rw [Finsupp.sub_apply, C.principalDivisor_apply₂]
        omega
      · rw [C.deg_principal_divisor_eq_zero₃, C.deg_sub]; omega
    have h3 := h E
    omega

theorem frobeniusFixedClassNumber_holds : FrobeniusFixedClassCount := by
  intro hRR hZ p _ X g Ω _ _ _ hg
  obtain ⟨K, hK⟩ := hRR (Fb p) X.F g hg
  obtain ⟨hdK, hE⟩ := deg_canonical_and_dm_of_deg_eq_canonical hK
  obtain ⟨P⟩ := C.exists_place (k := Fb p) (F := X.F)
  obtain ⟨n, σ, τ, h, hP, hI⟩ := Fr_exists K P
  obtain ⟨s, h1, h2, h3, h4⟩ := hZ _ τ P (PrincipalDivisors₂ X) (p ^ n) g K Ω
    (Nat.one_lt_pow (Nat.ne_of_gt h.pos) (Fact.out : p.Prime).one_lt) hP
    (fun E hE => (mem_Dz_iff_deg_eq_zero E).1 (principal_le_degreeZero hE)) h.fin (fun r hr => by
      have h' := isFrobeniusOnPlaces_pow h hr
      rw [← pow_mul]
      exact pt_cnt p _ h'.pos _ h'.cst h'.per _ h'.ord g hg _ mem_Pr_iff_exists_eq_dv) hI hdK fun E _ hi hd => by
      have hc := ncard_effective_invariant_divisors_mul_eq p n h.pos σ h.cst h.per τ h.ord _ mem_Pr_iff_exists_eq_dv E hi
      exact ⟨fun e => by rw [hc, (hE E hd).1 e], fun e => by rw [hc, (hE E hd).2 e]⟩
  obtain ⟨φ, hφ⟩ := exists_end_rep_of_place_perm h.ord
  have hper : ∀ x : J X, ∃ r : ℕ, 1 ≤ r ∧ (φ ^ r) x = x := fun x => by
    obtain ⟨D, hD⟩ := exists_divisorClass_rep x
    obtain ⟨M, hM, e⟩ := exists_invariant_perm_pow h.places_periodic D
    exact ⟨M, hM, divisorClass_eq_of_rep_of_rep (rep_end_pow_of_place_perm_pow hφ M x D D hD e) hD⟩
  refine ⟨n * g, φ, s, (injective_iff_map_eq_zero φ).2 fun x hx => ?_, h1, by rw [h2, pow_mul, Nat.cast_pow (p ^ n)],
    h3, hper, fun r hr => ?_⟩
  · obtain ⟨r, hr, e⟩ := hper x
    obtain ⟨r, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
    rw [← e, pow_succ]
    change (φ ^ r) (φ x) = 0
    rw [hx, map_zero]
  · have h' := isFrobeniusOnPlaces_pow h hr
    obtain ⟨a, b⟩ := fixed_classes_finite_and_ncard_eq (ψ := ⇑(φ ^ r)) (rep_end_pow_of_place_perm_pow hφ r)
      (fun D f hf e => exists_invariant_add_principal_divisor p h'.pos h'.cst h'.ord h'.places_periodic D hf e) (h4 r hr).1
    exact ⟨a, by rw [b, (h4 r hr).2]⟩

end
end AbsoluteGrothendieck.PicTorsionPairing
