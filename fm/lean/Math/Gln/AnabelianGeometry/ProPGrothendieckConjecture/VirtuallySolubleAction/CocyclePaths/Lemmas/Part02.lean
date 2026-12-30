import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module
theorem submodule_le_of_eigenvectors_mem {C Γ V : Type} [Field C] [IsAlgClosed C] [CharZero C] [CommGroup Γ] [Finite Γ] [AddCommGroup V] [Module C V] (τ : Γ →* End C V) (n : ℕ) {W W' : Submodule C V} (s : ∀ g, ∀ x ∈ W, τ (g ^ n) x ∈ W)
    (h : ∀ ζ : Γ →* C, ∀ x ∈ W, (∀ g, τ (g ^ n) x = ζ (g ^ n) • x) → x ∈ W') : W ≤ W' := fun x m => by
  classical
  have := Fintype.ofFinite Γ
  have : NeZero (Monoid.exponent Γ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := Fintype.ofFinite (Γ →* Cˣ)
  have k := W'.sum_mem (t := Finset.univ) fun (ζ : Γ →* Cˣ) _ => h ((Units.coeHom C).comp ζ) (∑ g, (ζ (g ^ n)⁻¹ : C) • τ (g ^ n) x) (W.sum_mem fun g _ => W.smul_mem _ (s g x m)) fun a => by
    rw [map_sum, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g => ?_
    simp [mul_pow, smul_smul, mul_comm]
  rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun g => (if g ^ n = 1 then (Fintype.card (Γ →* Cˣ) : C) else 0) • x) fun g _ => ?_, ← Finset.sum_smul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at k
  · exact (W'.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)) (Nat.cast_ne_zero.2 Fintype.card_ne_zero))).1 k
  rw [← Finset.sum_smul]
  split_ifs with e
  · simp [e]
  obtain ⟨φ, o⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Γ C (inv_ne_one.2 e)
  rw [show ∑ ζ : Γ →* Cˣ, (ζ (g ^ n)⁻¹ : C) = 0 from sum_hom_units_eq_zero ((Units.coeHom C).comp (MonoidHom.eval (g ^ n)⁻¹)) fun q => o (Units.ext (DFunLike.congr_fun q φ)), zero_smul, zero_smul]
theorem x8_of (gs : SimpleOfSimpleForPthPowerGrading) : X8 := by
  intro p _ C Γ K V I _ _ _ _ _ _ _ _ _ _ A _ _ M nM τ ρ α ψ D v pg h1 h2 W₀ n0 n1 h3
  choose ker gen co pr dj using h2
  have a1 : ∀ i, ∀ m ∈ M, ∀ a, α i m a = a := fun i m o a => by rw [show α i m = 1 from ker i o]; rfl
  have iv : ∀ k, ρ k * ρ k⁻¹ = 1 := fun k => by rw [← map_mul, mul_inv_cancel, map_one]
  have sp : ∀ {P : Submodule C (End C V)}, (∀ m ∈ M, ρ m ∈ P) → ∀ k, ρ k ∈ P := fun o k => Submodule.span_le.2 (Set.image_subset_iff.2 o) (h1 k).2
  have r0 : ∀ k, ∀ x ∈ W₀, ρ k x ∈ W₀ := sp (P := W₀.compatibleMaps W₀) fun m o x q => (h3 x q).1 m o
  let R : (M →₀ C) →ₗ[C] End C V := Finsupp.linearCombination C fun m => ρ m
  let B : ∀ i, A i → (M →₀ C) →ₗ[C] End C V := fun i a => Finsupp.linearCombination C fun m => D i m a
  have Bl : ∀ i b, ∃ L : A i →ₗ[C] End C V, ∀ a, L a = B i a b := fun i b => ⟨b.sum fun m c => c • D i m, fun a => by simp [B, Finsupp.linearCombination_apply, Finsupp.sum]⟩
  have mv : ∀ (k k' : K) (f : M → M), (∀ m, f m = k * m * k') → ∀ b, R (b.mapDomain f) = ρ k * R b * ρ k' ∧ ∀ i a, B i a (b.mapDomain f) = ρ k * (R b * D i k' a + B i (α i k' a) b * ρ k') + D i k (α i k' a) * (R b * ρ k') := fun k k' f e b => by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [Finsupp.mapDomain_add, map_add, x, y, mul_add, add_mul, true_and]; intros; abel
    | single m c => simp [R, B, e, mul_assoc, (co _ _ _).1, a1 _ _ m.2, mul_add]
  have d1 : ∀ i a, D i 1 a = 0 := fun i a => by simpa using (co i 1 a).1 1
  have dg : ∀ i a b g, τ g * B i a b = ψ i g • B i a b * τ g := fun i a b g => by
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add _ _ x y => simp only [map_add, x, y, mul_add, add_mul, smul_add]
    | single m c => simp [B, (co _ _ _).2, smul_comm c]
  have s0 : ∀ b, R b = 0 → ∀ i a, ∀ x ∈ W₀, B i a b x ∈ W₀ := fun b o i a x q => by
    have t : ∀ k, ∑ j, B j (α j k (v j)) b x ∈ W₀ := fun k => by
      obtain ⟨e1, e2⟩ := mv k⁻¹ k (fun m => ⟨_, nM.conj_mem' _ m.2 k⟩) (fun _ => rfl) b
      have := r0 k _ ((h3 _ (r0 k⁻¹ x q)).2 _ (e1.trans (by rw [o, mul_zero, zero_mul])))
      convert this using 1
      rw [show ∀ (b : M →₀ C) y, (b.sum fun k c => c • ∑ i, D i k (v i) y) = ∑ i, B i (v i) b y from fun b y => by
        simp [B, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, Finset.sum_comm (s := b.support)], map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [e2, o, ← End.mul_apply, ← End.mul_apply]
      simp [← mul_assoc, iv, mul_assoc _ (ρ k) (ρ k⁻¹), -End.mul_apply]
    choose L hL using fun j => Bl j b
    obtain ⟨e, -, e2⟩ := pr i
    rw [← hL]
    refine Submodule.span_le (p := W₀.comap ((L i).flip x)) |>.2 ?_ ((gen i).ge trivial)
    rintro _ ⟨k, rfl⟩
    have := W₀.sum_mem (t := e.support) fun k' _ => W₀.smul_mem (e k') (t (k' * k))
    simp only [Finset.smul_sum, ← hL, map_mul, End.mul_apply] at this
    rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun j => L j ((e.sum fun k c => c • α j k) (α j k (v j))) x) fun j _ => by simp [Finsupp.sum], Finset.sum_eq_single i (fun j _ n => by simp [e2, n]) (by simp)] at this
    simpa [e2] using this
  have ti : ∀ g, τ g * τ g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  let 𝔅 : Subalgebra C (End C V) := ⟨⟨⟨⟨{a | ∀ g, ∀ x ∈ W₀, (τ g * a * τ g⁻¹) x ∈ W₀}, fun {a b} s t g x q => by
    simpa only [← End.mul_apply, ← mul_assoc, mul_assoc _ (τ g⁻¹) (τ g), ← map_mul, inv_mul_cancel, map_one, mul_one] using s g _ (t g x q)⟩, fun g x q => by rwa [mul_one, ti]⟩,
    fun s t g x q => by rw [mul_add, add_mul]; exact add_mem (s g x q) (t g x q), fun g x q => by simp⟩, fun c g x q => by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, ti]; exact W₀.smul_mem c q⟩
  obtain ⟨W, w1, w2, w3⟩ : ∃ W : Submodule C V, (∀ x ∈ W, (∀ a ∈ 𝔅, a x ∈ W) ∧ ∀ g, τ (g ^ p) x ∈ W) ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
    by_contra! n
    have := gs p C Γ V τ 𝔅 pg (fun g a s g' x q => by simpa only [map_mul, mul_inv_rev, mul_assoc] using s (g' * g) x q) fun W s => or_iff_not_imp_left.2 (n W s)
    obtain ⟨x, q, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n0
    obtain ⟨f, e⟩ := Module.Projective.exists_dual_eq_one C x0
    exact n1 (eq_top_iff.2 fun y _ => by simpa [e] using this.ge (Algebra.mem_top (x := f.smulRight y)) 1 x q)
  have r1 : ∀ k, ∀ x ∈ W, ρ k x ∈ W := fun k x q => (w1 x q).1 _ fun g y o => by rw [((h1 k).1 g).eq, mul_assoc, ti, mul_one]; exact r0 k y o
  have s1 : ∀ b, R b = 0 → ∀ i a, ∀ x ∈ W, B i a b x ∈ W := fun b o i a x q => (w1 x q).1 _ fun g y u => by rw [dg, mul_assoc, ti, mul_one]; exact W₀.smul_mem _ (s0 b o i a y u)
  refine ⟨W, w2, w3, fun x q => ⟨fun k => r1 k x q, (w1 x q).2⟩, fun i => ?_⟩
  choose β hβ using sp (P := LinearMap.range R) fun m o => ⟨.single ⟨m, o⟩ 1, by simp [R]⟩
  choose L hL using Bl i
  obtain ⟨e, e1, e2⟩ := pr i
  replace e2 := (e2 i).trans (if_pos rfl)
  obtain ⟨G, hG⟩ : ∃ G : K → A i →ₗ[C] End C V, ∀ k a, G k a = ρ k * B i a (β k⁻¹) + D i k a * ρ k⁻¹ :=
    ⟨fun k => LinearMap.mulLeft C (ρ k) ∘ₗ L (β k⁻¹) + LinearMap.mulRight C (ρ k⁻¹) ∘ₗ D i k, fun k a => by simp [hL]⟩
  obtain ⟨S, hS⟩ : ∃ S : A i →ₗ[C] End C V, ∀ a, S a = ∑ k ∈ e.support, e k • G k a := ⟨∑ k ∈ e.support, e k • G k, fun a => by simp⟩
  have sd : ∀ a g, τ g * S a = ψ i g • S a * τ g := fun a g => by
    rw [hS, Finset.mul_sum, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, mul_smul_comm, mul_add, ← mul_assoc, ((h1 k).1 g).eq, mul_assoc, dg, ← mul_assoc (τ g), (co i k a).2, mul_assoc _ (τ g), ((h1 k⁻¹).1 g).eq]
    simp only [smul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_comm (e k)]
  obtain ⟨E, hE⟩ : ∃ E : K → A i → End C V, ∀ k a, E k a = D i k a + ρ k * S a - S (α i k a) * ρ k := ⟨_, fun _ _ => rfl⟩
  have ec : ∀ k k' a, E (k * k') a = ρ k * E k' a + E k (α i k' a) * ρ k' := fun k k' a => by simp only [hE, (co i k a).1, map_mul, End.mul_apply]; noncomm_ring
  have cj : ∀ m k : K, m * k = k * (k⁻¹ * m * k) := fun m k => by group
  have em : ∀ m ∈ M, ∀ a, E m a ∈ W.compatibleMaps W := fun m o a => by
    have : E m a = ∑ k ∈ e.support, e k • (D i m (α i k a) + ρ m * G k a - G k a * ρ m - D i m a) := by
      have := congrArg (fun f => D i m (f a)) e2
      simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, End.one_apply] at this e1
      simp only [hE, a1 i m o, hS, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, this, ← Finset.sum_smul, e1, zero_smul, sub_zero, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine this ▸ Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ fun x q => ?_
    have o' := nM.conj_mem' _ o k
    obtain ⟨u1, u2⟩ := mv 1 m (· * ⟨m, o⟩) (fun _ => by simp) (β k⁻¹)
    obtain ⟨u3, u4⟩ := mv (k⁻¹ * m * k) 1 (⟨_, o'⟩ * ·) (fun _ => by simp) (β k⁻¹)
    have t := r1 k _ (s1 ((β k⁻¹).mapDomain (⟨_, o'⟩ * ·) - (β k⁻¹).mapDomain (· * ⟨m, o⟩)) (by rw [map_sub, u3, u1, hβ]; simp only [← map_mul]; group) i a x q)
    have c := ((co i m a).1 k).symm.trans ((congrArg (D i · a) (cj m k)).trans ((co i k a).1 _))
    replace c := congrArg (· * ρ k⁻¹) c
    rw [map_sub, u4, u2, ← End.mul_apply] at t
    refine Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (LinearMap.congr_fun ?_ x) t)
    rw [a1 i _ o'] at c
    simp only [a1 i _ o, map_mul, map_one, hβ, d1, hG, add_mul, mul_add, mul_sub, mul_assoc, iv, mul_one, one_mul, End.one_apply, mul_zero, zero_mul, zero_add, add_zero, ← mul_assoc (ρ k) (ρ k⁻¹)] at c ⊢
    linear_combination (norm := noncomm_ring) c
  refine ⟨S, fun a => ⟨fun g => sd a _, fun k x q => ?_⟩⟩
  have cm := sp (P := (W.compatibleMaps W).comap (LinearMap.mulRight C (E k a * ρ k⁻¹) - LinearMap.mulLeft C (E k a * ρ k⁻¹))) fun m o x q => by
    have o' := nM.conj_mem' _ o k
    have c := congrArg (· * ρ k⁻¹) ((ec m k a).symm.trans ((congrArg (E · a) (cj m k)).trans (ec _ _ a)))
    rw [a1 i _ o'] at c
    simp only [map_mul, add_mul, mul_assoc, iv, mul_one] at c
    have : ρ m * (E k a * ρ k⁻¹) - E k a * ρ k⁻¹ * ρ m = ρ k * (E (k⁻¹ * (m * k)) a * ρ k⁻¹) - E m (α i k a) := by linear_combination (norm := noncomm_ring) c
    exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (LinearMap.congr_fun this x) (W.sub_mem (r1 k _ (em _ (mul_assoc k⁻¹ m k ▸ o') a (r1 _ x q))) (em m o _ q)))
  have := submodule_le_of_eigenvectors_mem τ p (W' := W.comap (E k a * ρ k⁻¹)) (fun g x q => (w1 x q).2 g) (fun ζ x q z => by
    obtain ⟨b, b1, b2⟩ := dj i ζ
    have t : b ((E k a * ρ k⁻¹) x) - (E k a * ρ k⁻¹) (b x) ∈ W := Submodule.span_le.2 (Set.range_subset_iff.2 cm) b1 q
    rwa [(b2 x).1 z, (b2 _).2 fun g => ?_, zero_sub, neg_mem_iff] at t
    rw [← End.mul_apply, show τ (g ^ p) * (E k a * ρ k⁻¹) = ψ i (g ^ p) • (E k a * ρ k⁻¹ * τ (g ^ p)) by
      rw [hE, ← mul_assoc, mul_sub, mul_add, (co i k a).2, ← mul_assoc, ← mul_assoc, sd, ((h1 k).1 _).eq, mul_assoc (ρ k), sd, mul_assoc _ (τ _) (ρ k), ((h1 k).1 _).eq, mul_assoc _ (ρ k⁻¹), ← ((h1 k⁻¹).1 _).eq]
      simp only [smul_add, smul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc], LinearMap.smul_apply, End.mul_apply _ (τ _), z, map_smul, smul_smul]
    rfl) (r1 k x q)
  rw [Submodule.mem_comap, ← End.mul_apply, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, hE] at this
  exact this
end ProPGrothendieck.VirtuallySolubleAction
