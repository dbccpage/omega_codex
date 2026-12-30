import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.FlatBaseChange

open TensorProduct Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
section
variable {L Λ N N' : Type} [CommRing L] [CommRing Λ] [CommRing N] [CommRing N'] [Algebra L Λ] [Algebra L N] [Algebra L N']

def tm (Λ : Type) [CommRing Λ] [Algebra L Λ] (f : N →ₐ[L] N') : Λ ⊗[L] N →+* Λ ⊗[L] N' :=
  (Algebra.TensorProduct.map (AlgHom.id L Λ) f).toRingHom
theorem tensorMap_includeLeft (f : N →ₐ[L] N') (a : Λ) : tm Λ f (il L Λ N a) = il L Λ N' a := by simp [tm, il]
theorem tensorMap_includeRight (f : N →ₐ[L] N') (a : N) : tm Λ f (ir L Λ N a) = ir L Λ N' (f a) := by simp [tm, ir]

theorem t_ind {P : Λ ⊗[L] N → Prop} (h : ∀ a p, P (il L Λ N a * ir L Λ N p)) (ha : ∀ x y, P x → P y → P (x + y)) (t) : P t := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using h 0 0
  | tmul a p => rw [← includeLeft_mul_includeRight]; exact h a p
  | add x y hx hy => exact ha x y hx hy

theorem t_up {M : Type} [CommRing M] (f : N →+* M) (f' : Λ →+* M) (h : ∀ x : L, f (algebraMap L N x) = f' (algebraMap L Λ x)) :
    ∃ F : Λ ⊗[L] N →+* M, (∀ x, F (ir L Λ N x) = f x) ∧ ∀ x, F (il L Λ N x) = f' x := by
  letI : Algebra L M := (f'.comp (algebraMap L Λ)).toAlgebra
  let a : Λ →ₐ[L] M := { f' with commutes' := fun _ => rfl }
  let b : N →ₐ[L] M := { f with commutes' := h }
  refine ⟨(Algebra.TensorProduct.lift a b fun _ _ => Commute.all _ _).toRingHom, fun x => ?_, fun x => ?_⟩
  · change a 1 * b x = _
    rw [map_one, one_mul]; rfl
  · change a x * b 1 = _
    rw [map_one, mul_one]; rfl

variable [Module.Flat L Λ]
theorem t_ker (q : ℕ) (f : N →ₐ[L] N') (h : ∀ x, f x = 0 → (q : N) ∣ x) (t : Λ ⊗[L] N) (ht : tm Λ f t = 0) : (q : Λ ⊗[L] N) ∣ t := by
  refine ml (fun _ : Unit => f.toLinearMap) (fun _ => ⊥) t (fun _ => ?_) (Q := fun t => (q : Λ ⊗[L] N) ∣ t) (dvd_zero _)
    (fun _ _ => dvd_add) fun a p hp => ?_
  · rw [show f.toLinearMap.lTensor Λ t = 0 from ht, map_zero]
  · obtain ⟨y, rfl⟩ := h p (hp ())
    rw [← includeLeft_mul_includeRight, map_mul, map_natCast, mul_left_comm]
    exact dvd_mul_right _ _

theorem tensor_eq_zero_of_natCast_mul_eq_zero (q : ℕ) (h : ∀ x : N, q * x = 0 → x = 0) (t : Λ ⊗[L] N) (ht : q * t = 0) : t = 0 := by
  refine ml (fun _ : Unit => q • (LinearMap.id : N →ₗ[L] N)) (fun _ => ⊥) t (fun _ => ?_) (Q := fun t => t = 0) rfl
    (fun _ _ hx hy => by rw [hx, hy, add_zero]) fun a p hp => ?_
  · have : (q • (LinearMap.id : N →ₗ[L] N)).lTensor Λ t = q • t := by
      rw [← LinearMap.coe_lTensorHom, map_nsmul, LinearMap.coe_lTensorHom, LinearMap.lTensor_id]; rfl
    rw [this, nsmul_eq_mul, ht, map_zero]
  · have : q • p = 0 := hp ()
    rw [h p (by rwa [← nsmul_eq_mul]), tmul_zero]
end

section
variable {A N : Type} [CommRing A] [CommRing N] [Algebra A N] (H : A) [IsLocalization.Away H N] (q : ℕ)
theorem n_div (h : ∀ x, (q : A) ∣ H * x → (q : A) ∣ x) (x : A) (hx : (q : N) ∣ algebraMap A N x) : (q : A) ∣ x := by
  have h1 : ∀ m x, (q : A) ∣ H ^ m * x → (q : A) ∣ x := fun m => by
    induction m with
    | zero => simp
    | succ m ih => exact fun x hx => h x (ih _ (by rwa [pow_succ, mul_assoc] at hx))
  obtain ⟨z, hz⟩ := hx
  obtain ⟨⟨y, _, k, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers H) z
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers H) (S := N) (x := H ^ k * x) (y := q * y) (by
    rw [map_mul, map_mul, hz, map_natCast, ← hy]; ring)
  exact h1 k _ (h1 m _ ⟨H ^ m * y, hm.trans (mul_left_comm _ _ _)⟩)

include H in
theorem eq_zero_of_prime_mul_eq_zero (h : ∀ x : A, q * x = 0 → x = 0) (z : N) (hz : q * z = 0) : z = 0 := by
  obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj (Submonoid.powers H) z
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers H) N (q * y)).1 (by
    rw [map_mul, map_natCast, ← hy, ← mul_assoc, hz, zero_mul])
  rw [(IsLocalization.map_eq_zero_iff (Submonoid.powers H) N y).2 ⟨m, h _ (by rw [← hm]; ring)⟩] at hy
  exact (IsLocalization.map_units N s).mul_left_eq_zero.1 hy
end

variable {n g : ℕ} {κ A Λ : Type} [CommRing A] [CommRing Λ]
structure Pre (q : ℕ) (X : Dat A n g κ) (H : A) (ρ : X.L →+* Λ) {R : Type} [CommRing R] (π : A →+* R) (j : Λ →+* R) (v : R) : Prop where
  agr : ∀ x : X.L, π x = j (ρ x)
  inv : v * π H = 1
  gen : ∀ S : Subring R, (∀ x, π x ∈ S) → (∀ x, j x ∈ S) → v ∈ S → ∀ x, x ∈ S
  up : ∀ (M : Type) [CommRing M] (f : A →+* M) (f' : Λ →+* M), (∀ x : X.L, f x = f' (ρ x)) → IsUnit (f H) →
    ∃ F : R →+* M, (∀ x, F (π x) = f x) ∧ ∀ x, F (j x) = f' x
  tf : ∀ x : R, q * x = 0 → x = 0
  sub : ∀ S : Subring A, X.L ≤ S → (∀ x : A, q * x ∈ S → x ∈ S) → ∃ (T : Type) (_ : CommRing T) (τ : T →+* R) (a : S →+* T) (b : Λ →+* T),
    (∀ x, τ (a x) = π x) ∧ (∀ x, τ (b x) = j x) ∧ τ.range = S.map π ⊔ j.range ∧ (∀ t, (q : R) ∣ τ t → (q : T) ∣ t) ∧
    ∀ (M : Type) [CommRing M] (f : S →+* M) (f' : Λ →+* M), (∀ (x : X.L) h, f ⟨x, h⟩ = f' (ρ x)) →
      ∃ F : T →+* M, (∀ x, F (a x) = f x) ∧ ∀ x, F (b x) = f' x
  coh : ∃ (R' : Type) (_ : CommRing R') (p : R →+* R'), Function.Surjective p ∧ (∀ x, p x = 0 ↔ (q : R) ∣ x) ∧
    Coh (j.range.map p) (fun s => ((X.B s).map π ⊔ j.range).map p) fun i k => p (π (X.ph i k))

theorem exists_pre [Fintype κ] (q : ℕ) (X : Dat A n g κ) (H : A) (ρ : X.L →+* Λ) (i₀ : κ) (hB : ∀ s, X.L ≤ X.B s) (hT : X.Tf q)
    (hH : ∀ x, (q : A) ∣ H * x → (q : A) ∣ x) (hρ : ρ.Flat) :
    ∃ (R : Type) (_ : CommRing R) (π : A →+* R) (j : Λ →+* R) (v : R), Pre q X H ρ π j v := by
  letI : Algebra X.L Λ := ρ.toAlgebra
  haveI : Module.Flat X.L Λ := hρ
  let N := Localization.Away H
  let I : Ideal N := Ideal.span {(q : N)}
  let k : N →ₐ[X.L] N ⧸ I := Ideal.Quotient.mkₐ X.L I
  have hk : ∀ x, k x = 0 ↔ (q : N) ∣ x := fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hp : ∀ x, tm Λ k x = 0 ↔ (q : Λ ⊗[X.L] N) ∣ x := fun x => ⟨t_ker q k (fun x => (hk x).1) x, by
    rintro ⟨y, rfl⟩
    rw [map_mul, ← map_natCast (ir X.L Λ N), tensorMap_includeRight, (hk _).2 dvd_rfl, map_zero, zero_mul]⟩
  have ha : ∀ x : X.L, algebraMap X.L N x = algebraMap A N x := fun x => IsScalarTower.algebraMap_apply X.L A N x
  refine ⟨Λ ⊗[X.L] N, inferInstance, (ir _ _ _).comp (algebraMap A N), il _ _ _, ir _ _ _ (IsLocalization.Away.invSelf H),
    fun x => ?_, ?_, fun S h1 h2 h3 => ?_, fun M _ f f' h1 h2 => ?_, tensor_eq_zero_of_natCast_mul_eq_zero q (eq_zero_of_prime_mul_eq_zero H q hT.1), fun S h1 h2 => ?_, ?_⟩
  · rw [RingHom.comp_apply, ← ha, includeRight_algebraMap₂]; rfl
  · rw [RingHom.comp_apply, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
  · refine t_ind (fun a z => mul_mem (h2 a) ?_) fun _ _ => add_mem
    obtain ⟨⟨y, _, m, rfl⟩, hy⟩ := IsLocalization.surj (Submonoid.powers H) z
    have : z = algebraMap A N y * IsLocalization.Away.invSelf H ^ m := by
      rw [← hy, map_pow, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    rw [this, map_mul, map_pow]
    exact mul_mem (h1 y) (pow_mem h3 m)
  · obtain ⟨F, h3, h4⟩ := t_up (L := X.L) (IsLocalization.Away.lift (S := N) H h2) f' fun x => by
      rw [ha, IsLocalization.Away.lift_eq]; exact h1 x
    exact ⟨F, fun x => (h3 _).trans (IsLocalization.Away.lift_eq _ _ _), h4⟩
  · letI : Algebra X.L S := (Subring.inclusion h1).toAlgebra
    let t : S →ₐ[X.L] N := { (algebraMap A N).comp S.subtype with commutes' := fun x => (ha x).symm }
    refine ⟨Λ ⊗[X.L] S, inferInstance, tm Λ t, ir _ _ _, il _ _ _, fun x => tensorMap_includeRight t x, tensorMap_includeLeft t, le_antisymm ?_ (sup_le ?_ ?_), fun x hx => ?_,
      fun M _ f f' h3 => t_up f f' fun x => h3 x _⟩
    · rintro _ ⟨x, rfl⟩
      induction x using t_ind with
      | h a p =>
        rw [map_mul, tensorMap_includeLeft, tensorMap_includeRight]
        exact mul_mem ((le_sup_right : (il X.L Λ N).range ≤ _) ⟨a, rfl⟩) ((le_sup_left : S.map _ ≤ _) ⟨p, p.2, rfl⟩)
      | ha x y hx hy => rw [map_add]; exact add_mem hx hy
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, tensorMap_includeRight t ⟨x, hx⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, tensorMap_includeLeft t x⟩
    · refine t_ker q (k.comp t) (fun y hy => ?_) x ?_
      · obtain ⟨z, hz⟩ := n_div H q hH y ((hk _).1 hy)
        exact ⟨⟨z, h2 z (hz ▸ y.2)⟩, Subtype.ext (by simpa using hz)⟩
      · rw [← (hp _).2 hx]
        clear hx
        induction x using t_ind with
        | h a p => simp only [map_mul, tensorMap_includeLeft, tensorMap_includeRight, AlgHom.comp_apply]
        | ha x y hx hy => simp only [map_add, hx, hy]
  · refine ⟨Λ ⊗[X.L] (N ⧸ I), inferInstance, tm Λ k, fun x => ?_, hp, ?_⟩
    · induction x using t_ind with
      | h a p =>
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective X.L I p
        exact ⟨il _ _ _ a * ir _ _ _ y, by rw [map_mul, tensorMap_includeLeft, tensorMap_includeRight]⟩
      | ha x y hx hy =>
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨y, rfl⟩ := hy
        exact ⟨_, map_add _ _ _⟩
    · let c : A →+* N ⧸ I := k.toRingHom.comp (algebraMap A N)
      let f : A ⧸ Ideal.span {(q : A)} →+* N ⧸ I := Ideal.Quotient.lift _ c fun x hx => (hk _).2 (by
        simpa using map_dvd (algebraMap A N) (Ideal.mem_span_singleton.1 hx))
      have hf : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal _ _ fun x hx =>
        Ideal.mem_span_singleton.2 (n_div H q hH x ((hk _).1 hx))
      have h1 := coh_inj f hf i₀ _ _ _ hT.2.2.2
      have h2 : f.comp (Ideal.Quotient.mk _) = c := rfl
      have h3 : X.L.map c = (algebraMap X.L (N ⧸ I)).range := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, by rw [← k.commutes, ha]; rfl⟩
        · rintro ⟨y, rfl⟩
          exact ⟨y, y.2, by rw [← k.commutes, ha]; rfl⟩
      simp only [Subring.map_map, h2, h3] at h1
      have h4 := cohomology_flat_base_change (Λ := Λ) _ _ (fun s => h3 ▸ Subring.map_le_iff_le_comap.2 fun x hx => ⟨x, hB s hx, rfl⟩) h1
      have h5 : (tm Λ k).comp (il X.L Λ N) = il _ _ _ := RingHom.ext (tensorMap_includeLeft k)
      have h6 : (tm Λ k).comp ((ir X.L Λ N).comp (algebraMap A N)) = (ir _ _ _).comp c := RingHom.ext fun x => tensorMap_includeRight k _
      simp only [Subring.map_sup, Subring.map_map, RingHom.map_range, h5, h6, RingHom.comp_apply, tensorMap_includeRight] at h4 ⊢
      exact h4

end MumfordTateTateForms.LG.LevelRing.M
