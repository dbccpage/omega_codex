import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas
import Mathlib.Topology.Algebra.ClopenNhdofOne

open Filter Topology Matrix MeasureTheory Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.GenericP

theorem isCh_of_unitary_monoidHom {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℂ) (c : Continuous χ) (u : ∀ g, star (χ g) = χ g⁻¹) : IsUnitaryRepCharacter χ := by
  have := isUnitaryCharacter_trace (n := Unit) ((scalar Unit : ℂ →+* _).toMonoidHom.comp χ)
    (continuous_matrix fun _ _ => by simpa using c) fun g => by ext; simpa using u g
  convert this using 2; simp [trace]

theorem exists_on {Γ : Cpt} [TotallyDisconnectedSpace Γ] {O : Set Γ} (h : O ∈ 𝓝 1) : ∃ V : Subgroup Γ, IsOpenNormal V ∧ (V : Set Γ) ⊆ O := by
  obtain ⟨H, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Γ) isOpen_interior (mem_interior_iff_mem_nhds.2 h)
  exact ⟨H.toSubgroup, ⟨H.isNormal', H.isOpen'⟩, k.trans interior_subset⟩

theorem on_inf {Γ : Type} [Group Γ] [TopologicalSpace Γ] {V B : Subgroup Γ} (h : IsOpenNormal V) (k : IsOpenNormal B) : IsOpenNormal (V ⊓ B) :=
  ⟨have := h.1; have := k.1; inferInstance, h.2.inter k.2⟩

section
variable {Γ Q : Type} [Group Γ] [Group Q] {m : ℕ} {π : Γ →* Q} {c : Γ → Q → ZMod m}
  (hc : ∀ σ τ x, c (σ * τ) x = c σ x + c τ ((π σ)⁻¹ * x))
include hc
theorem c_one (x) : c 1 x = 0 := by simpa using hc 1 1 x
theorem c_ker {v} (h : π v = 1) (τ x) : c (v * τ) x = c v x + c τ x := by simp [hc, h]
theorem c_conj {v} (h : π v = 1) (y x) : c (y * v * y⁻¹) x = c v ((π y)⁻¹ * x) := by
  have := hc y y⁻¹ x
  rw [mul_inv_cancel, c_one hc] at this
  rw [mul_assoc, hc, c_ker hc h]; linear_combination -this
def ker : Subgroup Γ where
  carrier := {v | π v = 1 ∧ c v = 0}
  one_mem' := ⟨map_one π, funext (c_one hc)⟩
  mul_mem' := fun {a b} h k => ⟨by simp [h.1, k.1], funext fun x => by simp [c_ker hc h.1, h.2, k.2]⟩
  inv_mem' := fun {a} h => ⟨by simp [h.1], funext fun x => by
    have := c_ker hc h.1 a⁻¹ x
    rw [mul_inv_cancel, c_one hc, h.2] at this
    simpa using this.symm⟩
theorem ker_normal : (ker hc).Normal := ⟨fun a h y => ⟨by simp [h.1], funext fun x => by rw [c_conj hc h.1, h.2]; rfl⟩⟩

variable [Fintype Q] (T : Subgroup Q)
omit hc in
theorem shift (w : Q → ZMod m) {a : Q} (h : a ∈ T) : ∑ x : T, w (a⁻¹ * x) = ∑ x : T, w x :=
  Equiv.sum_comp (Equiv.mulLeft (⟨a, h⟩⁻¹ : T)) fun x : T => w x
theorem s_mul {σ} (h : π σ ∈ T) (τ) : ∑ x : T, c (σ * τ) x = ∑ x : T, c σ x + ∑ x : T, c τ x := by
  simp only [hc, Finset.sum_add_distrib, shift T _ h]
omit hc in
theorem s_single [DecidableEq Q] : ∑ x : T, (Pi.single 1 1 : Q → ZMod m) x = 1 := by
  rw [Finset.sum_eq_single 1] <;> simp +contextual

theorem mem_zpowers_of_commutator_mem_ker [DecidableEq Q] {τ y} {k : ℕ} (h : c τ = Pi.single 1 1) (hk : (k : ZMod m) ≠ 0) (a : y * τ ^ k * y⁻¹ * (τ ^ k)⁻¹ ∈ ker hc) : π y ∈ Subgroup.zpowers (π τ) := by
  by_contra n
  set T := Subgroup.zpowers (π τ)
  have t : π τ ∈ T := Subgroup.mem_zpowers _
  have s (k : ℕ) : ∑ x : T, c (τ ^ k) x = k := by
    induction k with
    | zero => simp [c_one hc]
    | succ k ih => rw [pow_succ', s_mul hc T t, ih, h, s_single]; push_cast; ring
  have z (k : ℕ) : ∀ x ∉ T, c (τ ^ k) x = 0 := by
    induction k with
    | zero => simp [c_one hc]
    | succ k ih =>
      intro x hx
      rw [pow_succ', hc, ih _ fun e => hx ((T.mul_mem_cancel_left (T.inv_mem t)).1 e), h, Pi.single_eq_of_ne fun e : x = 1 => hx (e ▸ T.one_mem), add_zero]
  have e (x : T) : c (τ ^ k * y) x = c y x := by
    have := c_ker hc a.1 (τ ^ k * y) x
    rw [a.2, show y * τ ^ k * y⁻¹ * (τ ^ k)⁻¹ * (τ ^ k * y) = y * τ ^ k by group, hc y,
      z k _ fun e => n (by simpa using (T.mul_mem_cancel_right x.2).1 e)] at this
    simpa using this.symm
  have := s_mul hc T (σ := τ ^ k) (by rw [map_pow]; exact T.pow_mem t k) y
  simp only [e, s] at this
  exact hk (by linear_combination -this)
end

theorem commutatorMemImpZpowersSup_mul {Γ : Type} [Group Γ] {V A : Subgroup Γ} [A.Normal] (l : A ≤ V) {k τ a} (h : CommutatorMemImpZpowersSup V A k τ) (ha : a ∈ A) : CommutatorMemImpZpowersSup V A k (τ * a) := by
  intro y hy
  have : (QuotientGroup.mk' A) a = 1 := (QuotientGroup.eq_one_iff a).2 ha
  have := h y (by
    rw [← QuotientGroup.ker_mk' A, MonoidHom.mem_ker] at hy ⊢
    simpa only [map_mul, map_pow, map_inv, this, mul_one] using hy)
  refine (sup_le (Subgroup.zpowers_le.2 ?_) le_sup_right : _ ≤ Subgroup.zpowers (τ * a) ⊔ V) this
  simpa using Subgroup.mul_mem_sup (Subgroup.mem_zpowers (τ * a)) (V.inv_mem (l ha))

variable {Γ : Cpt} (W : Wreath Γ)
include W
theorem wreath {V B : Subgroup Γ} [V.Normal] {m : ℕ} (v : IsOpenNormal V) (b : IsOpenNormal B) (l : B ≤ V) (p : m.Prime) : ∃ c : Γ → Γ ⧸ V → ZMod m,
    IsLocallyConstant c ∧ (∀ σ τ x, c (σ * τ) x = c σ x + c τ ((QuotientGroup.mk' V σ)⁻¹ * x)) ∧ ∀ w, ∃ b ∈ B, c b = w := by
  obtain ⟨c, h, k, s⟩ := W V B m v b l p
  refine ⟨c, h, fun σ τ x => ?_, s⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  exact k σ τ x

theorem lone' (V B : Subgroup Γ) (σ) (k : ℕ) (v : IsOpenNormal V) (b : IsOpenNormal B) (l : B ≤ V) (hk : 0 < k) : ∃ A τ, IsOpenNormal A ∧ A ⊔ B = V ∧ σ⁻¹ * τ ∈ V ∧ CommutatorMemImpZpowersSup V A k τ := by
  have := v.1
  have := V.quotient_finite_of_isOpen v.2
  have := Fintype.ofFinite (Γ ⧸ V)
  obtain ⟨m, km, p⟩ := Nat.exists_infinite_primes (k + 1)
  obtain ⟨c, lc, hc, s⟩ := wreath W v b l p
  have o {x} : QuotientGroup.mk' V x = 1 ↔ x ∈ V := QuotientGroup.eq_one_iff x
  obtain ⟨u, ub, hu⟩ := s (Pi.single 1 1 - c σ)
  refine ⟨ker hc, u * σ, ⟨ker_normal hc, ?_⟩, le_antisymm (sup_le (fun x h => o.1 h.1) l) fun x h => ?_, ?_, fun y hy => ?_⟩
  · convert v.2.inter (lc {0}) using 1
    ext x; exact and_congr_left' o
  · obtain ⟨w, wb, hw⟩ := s (-c x)
    have : x * w ∈ ker hc := ⟨o.2 (V.mul_mem h (l wb)), funext fun z => by simp [c_ker hc (o.2 h), hw]⟩
    simpa using Subgroup.mul_mem_sup this (B.inv_mem wb)
  · simpa [mul_assoc] using v.1.conj_mem' u (l ub) σ
  · obtain ⟨n, hn⟩ := mem_zpowers_of_commutator_mem_ker hc (funext fun z => by simp [c_ker hc (o.2 (l ub)), hu]) (fun e => by
      have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k m).1 e); omega) hy
    have : ((u * σ) ^ n)⁻¹ * y ∈ V := o.1 (by rw [map_mul, map_inv, map_zpow, ← hn, inv_mul_cancel])
    simpa using Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (u * σ) n) this

theorem dense [TotallyDisconnectedSpace Γ] : Dense (ProcyclicCentralizerElements Γ) := by
  obtain ⟨O, hO⟩ := (𝓝 (1 : Γ)).exists_antitone_basis
  choose V v vo using fun n => exists_on (hO.mem n)
  refine (dense_iInter_of_isOpen (f := fun p : ℕ × ℕ => {τ | ∃ A, IsOpenNormal A ∧ A ≤ V p.1 ∧ CommutatorMemImpZpowersSup (V p.1) A (p.2 + 1) τ}) (fun p => ?_) fun p => ?_).mono ?_
  · refine isOpen_iff_mem_nhds.2 fun τ ⟨A, a, l, h⟩ => ?_
    have := a.1
    filter_upwards [(a.2.preimage (continuous_const_mul τ⁻¹)).mem_nhds (x := τ) (by simp)] with x hx
    exact ⟨A, a, l, by simpa using commutatorMemImpZpowersSup_mul l h hx⟩
  · refine dense_iff_inter_open.2 fun U u ⟨σ, hσ⟩ => ?_
    obtain ⟨B, b, bu⟩ := exists_on ((u.preimage (continuous_const_mul σ)).mem_nhds (x := 1) (by simpa))
    obtain ⟨A, τ, a, e, t, h⟩ := lone' W _ _ σ (p.2 + 1) (v p.1) (on_inf (v p.1) b) inf_le_left (by omega)
    have := a.1
    have l : A ≤ V p.1 := le_sup_left.trans e.le
    rw [← e, sup_comm] at t
    obtain ⟨y, hy, z, hz, yz⟩ := Subgroup.mem_sup_of_normal_right.1 t
    refine ⟨σ * y, bu hy.2, A, a, l, ?_⟩
    convert commutatorMemImpZpowersSup_mul l h (A.inv_mem hz) using 1
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, yz]; simp
  · intro τ h k y hk c
    refine mem_closure_iff_nhds_one.2 fun U u => ?_
    obtain ⟨n, hn⟩ := hO.mem_iff.1 u
    obtain ⟨A, a, l, h⟩ := Set.mem_iInter.1 h (n, k - 1)
    have := (v n).1
    obtain ⟨z, hz, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 (h y (by
      rw [show k - 1 + 1 = k by omega, c.eq]; simp))
    exact ⟨z, hz, hn (vo n (by simpa [div_eq_mul_inv, mul_assoc] using this.conj_mem _ ((V n).inv_mem hw) z))⟩

theorem char (V U : Subgroup Γ) (v : IsOpenNormal V) (l : V ≤ U) : ∃ ψ : Γ → ℂ, IsCharacterOn₂ U ψ ∧ ψ 1 = 1 ∧ ∃ v ∈ V, ψ v = -1 ∧ ∀ y ∉ U, ψ (y⁻¹ * v * y) = 1 := by
  have := v.1
  have := V.quotient_finite_of_isOpen v.2
  have := Fintype.ofFinite (Γ ⧸ V)
  obtain ⟨c, lc, hc, s⟩ := wreath W v v le_rfl Nat.prime_two
  have o {x} : QuotientGroup.mk' V x = 1 ↔ x ∈ V := QuotientGroup.eq_one_iff x
  set T := U.map (QuotientGroup.mk' V)
  let e : ZMod 2 → ℂ := fun z => if z = 0 then 1 else -1
  have z2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have em (a b) : e (a + b) = e a * e b := by
    rcases z2 a with rfl | rfl <;> rcases z2 b with rfl | rfl <;> simp [e, h11]
  have e1 : e (∑ x : T, c 1 x) = 1 := by simp [e, c_one hc]
  let χ : U →* ℂ := ⟨⟨fun u => e (∑ x : T, c u x), e1⟩, fun a b => by
    simp only [Subgroup.coe_mul]; rw [s_mul hc T (Subgroup.mem_map_of_mem _ a.2), em]⟩
  obtain ⟨u, uv, hu⟩ := s (Pi.single 1 1)
  refine ⟨fun τ => e (∑ x : T, c τ x), isCh_of_unitary_monoidHom χ ((lc.comp fun w => e (∑ x : T, w x)).continuous.comp continuous_subtype_val) fun g => ?_, e1, u, uv, ?_, fun y hy => ?_⟩
  · rw [map_inv]
    show star (e _) = (e _)⁻¹
    simp only [e]; split_ifs <;> simp
  · simp only [hu, s_single]; simp [e]
  · have (x : T) : c (y⁻¹ * u * y) x = 0 := by
      have := c_conj hc (o.2 uv) y⁻¹ x
      rw [inv_inv] at this
      rw [this, hu, Pi.single_eq_of_ne]
      obtain ⟨_, w, hw, rfl⟩ := x
      intro h
      rw [← map_inv, inv_inv, ← map_mul] at h
      exact hy ((U.mul_mem_cancel_right hw).1 (l (o.1 h)))
    simp [e, this]

end GenericP
open GenericP
theorem s_generic : St_generic := fun _ _ W => ⟨inferInstance, lone' W, dense W, char W⟩
end GeneralLinearForms.Unique
