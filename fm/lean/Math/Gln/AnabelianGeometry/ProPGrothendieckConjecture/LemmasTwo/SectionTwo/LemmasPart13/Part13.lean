import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Filter Topology
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_pow_action_on_roots_of_unity {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (τ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (m : ℕ) : ∃ c : ℕ, ∀ x, x ^ p ^ m = 1 → τ x = x ^ c := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, ← hc, ← pow_mul, ← pow_mul, mul_comm]
theorem exists_inertia_fixed_root_bounded_pow (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {n : ℕ} {ξ : PadicAlgCl p} {τ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p} (hξ : ξ ^ p ^ n = 1) (hτ : τ ∈ AbsoluteGenusZero.InertiaFixingSet L ∅) (hne : τ ξ ≠ ξ)
    {m : ℕ} (hm : n ≤ m) {s A : PadicAlgCl p} (hA : s ^ p ^ m = A) (hA0 : A ≠ 0) (hAf : ∀ σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, σ A = A)
    (hs : ∀ σ ∈ AbsoluteGenusZero.InertiaFixingSet L {x | ∃ k, x ^ p ^ k = 1}, σ s = s) : ∃ y, (∀ σ ∈ AbsoluteGenusZero.InertiaFixingSet L ∅, σ y = y) ∧ y ^ p ^ m = A ^ p ^ n := by
  have hp : p.Prime := Fact.out
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hA0 (by rw [← hA, zero_pow (pow_ne_zero _ hp.ne_zero)])
  obtain ⟨c, hτc⟩ := exists_pow_action_on_roots_of_unity τ m
  have hτ0 : τ s ≠ 0 := by simpa using hs0
  have hy : ∀ σ ∈ AbsoluteGenusZero.InertiaFixingSet L ∅, σ (s ^ c / τ s) = s ^ c / τ s := fun σ hσ => by
    have h1 := hs _ (AbsoluteGenusZero.commutator_mem_inertia_fixing (A := {x | ∃ k, x ^ p ^ k = 1}) (σ := σ) hτ fun x ⟨k, hx⟩ => by
      obtain ⟨d, hd⟩ := exists_pow_action_on_roots_of_unity τ k
      rw [hd x hx, hd (σ x) (by rw [← map_pow, hx, map_one]), map_pow])
    have h2 : σ (τ s) = τ (σ s) := by
      conv_lhs => rw [← h1, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
      rfl
    have h3 := hτc (σ s / s) (by rw [div_pow, ← map_pow, hA, hAf, div_self hA0])
    have h4 : σ s ≠ 0 := by simpa using hs0
    rw [map_div₀, div_eq_iff hτ0] at h3
    rw [map_div₀, h2, h3, map_pow, div_pow]
    field_simp
  have hyp : (s ^ c / τ s) ^ p ^ m = A ^ ((c : ℤ) - 1) := by
    rw [div_pow, ← map_pow, hA, hAf, ← pow_mul, mul_comm, pow_mul, hA, zpow_sub₀ hA0]; simp
  generalize s ^ c / τ s = y at hy hyp
  have hg : Int.gcd ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ) ∣ p ^ n := by
    have h1 : Int.gcd ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ) ∣ p ^ m :=
      Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h1
    rw [hj]
    refine pow_dvd_pow _ (not_lt.1 fun hlt => hne ?_)
    have h2 : ((p ^ n : ℕ) : ℤ) ∣ (c : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.2 (hj ▸ pow_dvd_pow p hlt.le)).trans (Int.gcd_dvd_left _ _)
    obtain ⟨u, hu⟩ := h2
    obtain ⟨v, hv⟩ := pow_dvd_pow p hm
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    rw [hτc ξ (by rw [hv, pow_mul, hξ, one_pow]), ← zpow_natCast, sub_eq_iff_eq_add.1 hu,
      zpow_add₀ hξ0, zpow_mul, zpow_natCast, hξ]
    simp
  obtain ⟨h, hh⟩ := hg
  have hb := Int.gcd_eq_gcd_ab ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ)
  generalize Int.gcdA _ _ = u at hb
  generalize Int.gcdB _ _ = v at hb
  refine ⟨(y ^ u * A ^ v) ^ h, fun σ hσ => by
    rw [map_pow, map_mul, map_zpow₀, map_zpow₀, hy σ hσ, hAf], ?_⟩
  rw [hh, ← pow_mul, mul_comm h, pow_mul, pow_mul]
  congr 1
  rw [← zpow_natCast A, hb, zpow_add₀ hA0, zpow_mul, ← hyp, mul_pow, ← zpow_natCast,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm u, mul_comm v]
theorem isClosed_setOf_apply_padicAbsGaloisGroup (a : PadicAlgCl p) (P : PadicAlgCl p → Prop) : IsClosed {σ : padicAbsGaloisGroup p | P (σ a)} := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro σ₀ h
  filter_upwards [padicAbsGalois_eventually_apply_eq a σ₀] with σ e
  show ¬ P (σ a)
  rw [e]
  exact h
variable {U : OpenSubgroup (padicAbsGaloisGroup p)} {I : Subgroup (padicAbsGaloisGroup p)}
theorem isClosed_inertia_fixing_roots_of_unity (hI : ∀ σ, σ ∈ I ↔ σ ∈ U ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ ∀ m w, w ^ p ^ m = 1 → σ w = w) : IsClosed (I : Set (padicAbsGaloisGroup p)) := by
  have : (I : Set (padicAbsGaloisGroup p)) = (U : Set (padicAbsGaloisGroup p)) ∩ ((⋂ c, {σ | ‖c‖ ≤ 1 → ‖σ c - c‖ < 1}) ∩ ⋂ w, {σ | (∃ m, w ^ p ^ m = 1) → σ w = w}) := by
    ext σ
    simp only [SetLike.mem_coe, hI, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h w ⟨m, e⟩ => h m w e, fun h m w e => h w ⟨m, e⟩⟩
  rw [this]
  exact U.isClosed.inter ((isClosed_iInter fun c => isClosed_setOf_apply_padicAbsGaloisGroup c fun x => ‖c‖ ≤ 1 → ‖x - c‖ < 1).inter (isClosed_iInter fun w => isClosed_setOf_apply_padicAbsGaloisGroup w fun x => (∃ m, w ^ p ^ m = 1) → x = w))
theorem restrictScalars_mem_inertia_fixing_roots (hI : ∀ σ, σ ∈ I ↔ σ ∈ U ∧ (∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1) ∧ ∀ m w, w ^ p ^ m = 1 → σ w = w) {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
    (hL : (L.fixingSubgroup : Set (padicAbsGaloisGroup p)) ⊆ U) (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (hσ : σ ∈ AbsoluteGenusZero.InertiaFixingSet L {x | ∃ k, x ^ p ^ k = 1}) : σ.restrictScalars ℚ_[p] ∈ I :=
  (hI _).2 ⟨hL ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩), fun c hc => hσ.2 c hc, fun m w e => hσ.1 w ⟨m, e⟩⟩
variable {t : I →* Multiplicative ℤ_[p]}
theorem exists_toAdd_eq_padicInt_mul (cl : IsClosed (I : Set (padicAbsGaloisGroup p))) (ct : Continuous t) (σ : I) (μ : ℤ_[p]) : ∃ ρ : I, (t ρ).toAdd = μ * (t σ).toAdd := by
  have := compactSpace_padicAbsGalois_subgroup_of_isClosed I cl
  have c : IsClosed (Set.range fun ρ : I => (t ρ).toAdd) := (isCompact_range (continuous_toAdd.comp ct)).isClosed
  have c' : IsClosed {μ : ℤ_[p] | μ * (t σ).toAdd ∈ Set.range fun ρ : I => (t ρ).toAdd} := c.preimage (continuous_id.mul continuous_const)
  refine c'.closure_subset_iff.2 ?_ (PadicInt.denseRange_natCast μ)
  rintro _ ⟨n, rfl⟩
  exact ⟨σ ^ n, by simp [map_pow, toAdd_pow]⟩
theorem exists_mul_inv_pow_mem_ker_of_dvd (cl : IsClosed (I : Set (padicAbsGaloisGroup p))) (ct : Continuous t) (σ σ' : I) (m : ℕ) (d : (t σ).toAdd ∣ (t σ').toAdd) : ∃ (n : ℕ) (ρ : I), σ' * (σ ^ n * ρ ^ p ^ m)⁻¹ ∈ t.ker := by
  obtain ⟨l, hl⟩ := d
  obtain ⟨μ, hμ⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m l)
  obtain ⟨ρ, hρ⟩ := exists_toAdd_eq_padicInt_mul cl ct σ μ
  refine ⟨l.appr m, ρ, ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, map_mul, map_pow, map_pow]
  apply toAdd.injective
  rw [toAdd_mul, toAdd_pow, toAdd_pow, hρ, hl, nsmul_eq_mul, nsmul_eq_mul]
  have e : l = l.appr m + (p : ℤ_[p]) ^ m * μ := by rw [← hμ]; ring
  push_cast
  conv_lhs => rw [e]
  ring
end ProPGrothendieck.MotivicMarkedExtensions.G
