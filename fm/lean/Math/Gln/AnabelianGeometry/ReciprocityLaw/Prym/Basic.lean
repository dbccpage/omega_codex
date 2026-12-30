import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Words

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open Filter Topology

namespace Extension
variable {K : Type} [Field K] {X : Extension K} {O S : Subgroup X.E}

theorem isCover_inf_Δ (R : OpenSubgroup X.E) : X.IsCover (R.toSubgroup ⊓ X.Δ) := ⟨R, rfl⟩

theorem isCover_Δ (X : Extension K) : X.IsCover X.Δ := ⟨⊤, (top_inf_eq _).symm⟩

theorem IsCover.le_Δ (h : X.IsCover O) : O ≤ X.Δ := h.elim fun _ h => h ▸ inf_le_right

theorem IsCover.eventually_mem (h : X.IsCover O) : ∀ᶠ x in 𝓝 1, x ∈ X.Δ → x ∈ O := by
  obtain ⟨R, rfl⟩ := h
  exact mem_of_superset R.mem_nhds_one fun _ h₁ h₂ => ⟨h₁, h₂⟩

theorem exists_openNormal_of_eventually {P : X.E → Prop} (h : ∀ᶠ e in 𝓝 1, P e) :
    ∃ N : OpenNormalSubgroup X.E, ∀ e ∈ N, P e := by
  obtain ⟨U, hP, hU, h₁⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h₁
  exact ⟨N, fun e he => hP e (hN he)⟩

theorem isCover_of_eventually (hle : O ≤ X.Δ) (h : ∀ᶠ x in 𝓝 1, x ∈ X.Δ → x ∈ O) : X.IsCover O := by
  obtain ⟨N, hN⟩ := exists_openNormal_of_eventually h
  refine ⟨⟨O ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩,
    le_antisymm (le_inf le_sup_left hle) ?_⟩
  rintro x ⟨hx, hΔ⟩
  obtain ⟨y, hy, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
  exact O.mul_mem hy (hN n hn ((X.Δ.mul_mem_cancel_left (hle hy)).1 hΔ))

theorem isCover_iff : X.IsCover O ↔ O ≤ X.Δ ∧ IsOpen (O.subgroupOf X.Δ : Set X.Δ) := by
  refine ⟨fun h => ⟨h.le_Δ, ?_⟩, fun h => isCover_of_eventually h.1 ?_⟩
  · obtain ⟨R, rfl⟩ := h
    rw [Subgroup.inf_subgroupOf_right]
    exact R.isOpen.preimage continuous_subtype_val
  · obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 h.2
    exact mem_of_superset (hU.mem_nhds (hUO.ge (O.subgroupOf X.Δ).one_mem))
      fun x hx hΔ => hUO.le (show (⟨x, hΔ⟩ : X.Δ) ∈ Subtype.val ⁻¹' U from hx)

namespace IsCover

theorem isClosed (h : X.IsCover O) : IsClosed (O : Set X.E) := by
  obtain ⟨R, rfl⟩ := h
  exact R.isClosed.inter (isClosed_singleton.preimage X.continuous)

theorem isCompact (h : X.IsCover O) : IsCompact (O : Set X.E) := h.isClosed.isCompact

theorem inf (hO : X.IsCover O) (hS : X.IsCover S) : X.IsCover (O ⊓ S) :=
  isCover_of_eventually (inf_le_left.trans hO.le_Δ) <|
    (hO.eventually_mem.and hS.eventually_mem).mono fun _ h hx => ⟨h.1 hx, h.2 hx⟩

theorem relIndex_ne_zero (h : X.IsCover O) : O.relIndex X.Δ ≠ 0 := by
  obtain ⟨R, rfl⟩ := h
  rw [Subgroup.inf_relIndex_right]
  exact mt Subgroup.index_eq_zero_of_relIndex_eq_zero Subgroup.index_ne_zero_of_finite

theorem exists_normal (h : X.IsCover O) : ∃ S ≤ O, X.IsCover S ∧ S.Normal := by
  obtain ⟨N, hN⟩ := exists_openNormal_of_eventually h.eventually_mem
  exact ⟨N.toSubgroup ⊓ X.Δ, fun x hx => hN x hx.1 hx.2, isCover_inf_Δ _, inferInstance⟩

theorem exists_pow_mem (h : X.IsCover O) : ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ X.Δ, x ^ n ∈ O := by
  obtain ⟨S, hle, hS, _⟩ := h.exists_normal
  exact ⟨_, hS.relIndex_ne_zero, fun x hx => hle (S.pow_relIndex_mem hx)⟩

theorem eventually_commutator_mem (h : X.IsCover O) :
    ∀ᶠ e in 𝓝 1, ∀ x ∈ X.Δ, x⁻¹ * (e * x * e⁻¹) ∈ O := by
  obtain ⟨N, hN⟩ := exists_openNormal_of_eventually h.eventually_mem
  filter_upwards [N.mem_nhds_one] with e he x hx
  refine hN _ ?_ (mul_mem (inv_mem hx) (Subgroup.Normal.conj_mem inferInstance x hx e))
  simp only [← mul_assoc]
  exact N.toSubgroup.mul_mem (N.isNormal'.conj_mem' e he x) (N.toSubgroup.inv_mem he)

theorem eventually_conj_mem_iff (h : X.IsCover O) : ∀ᶠ e in 𝓝 1, ∀ x, e * x * e⁻¹ ∈ O ↔ x ∈ O := by
  obtain ⟨R, rfl⟩ := h
  filter_upwards [R.mem_nhds_one] with e (he : e ∈ R.toSubgroup) x
  simp only [Subgroup.mem_inf, R.toSubgroup.mul_mem_cancel_right (inv_mem he),
    R.toSubgroup.mul_mem_cancel_left he]
  simp

end IsCover
end Extension

namespace Prym
variable {G C D : Type} [Group G] [Field C] [Field D] {O S : Subgroup G} {x y d e : G}

theorem conj_mul (e : G) (θ θ' : G → C) : conj e (θ * θ') = conj e θ * conj e θ' := rfl

theorem conj_comp (e : G) (i : C → D) (θ : G → C) : conj e (i ∘ θ) = i ∘ conj e θ := rfl

theorem conj_eq_self_iff {θ : G → C} : conj e θ = θ ↔ ∀ x, θ (e * x * e⁻¹) = θ x := by
  rw [funext_iff, (MulAut.conj e).surjective.forall]
  simp [mul_assoc, eq_comm]

section power
variable {p : ℕ} [Fact p.Prime] {μ : G → ℤ_[p]} {m : ℕ} {ζ : C}

theorem power_of_mem (hx : x ∈ O) : power O μ m ζ x = ζ ^ (μ x).appr m := Set.indicator_of_mem hx _

theorem power_of_notMem (hx : x ∉ O) : power O μ m ζ x = 0 := Set.indicator_of_notMem hx _

theorem power_pow_eq_one (hζ : ζ ^ p ^ m = 1) (hx : x ∈ O) : power O μ m ζ x ^ p ^ m = 1 := by
  rw [power_of_mem hx, pow_right_comm, hζ, one_pow]

theorem comp_power (i : C →+* D) : i ∘ power O μ m ζ = power O μ m (i ζ) := by
  ext x
  by_cases hx : x ∈ O <;> simp [power_of_mem, power_of_notMem, hx]

theorem pow_dvd_appr_iff (a : ℤ_[p]) : p ^ m ∣ a.appr m ↔ (p : ℤ_[p]) ^ m ∣ a := by
  rw [← ZMod.natCast_eq_zero_iff, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  rfl

theorem pow_appr_add (hζ : ζ ^ p ^ m = 1) (a b : ℤ_[p]) :
    ζ ^ (a + b).appr m = ζ ^ a.appr m * ζ ^ b.appr m := by
  rw [← pow_add]
  refine pow_eq_pow_of_modEq ?_ hζ
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
  exact (PadicInt.toZModPow m).map_add a b

theorem power_eq_one_iff (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    power O μ m ζ x = 1 ↔ x ∈ O ∧ (p : ℤ_[p]) ^ m ∣ μ x := by
  by_cases hx : x ∈ O
  · simp [power_of_mem, hx, hζ.pow_eq_one_iff_dvd, pow_dvd_appr_iff]
  · simp [power_of_notMem, hx]

theorem conj_power (he : ∀ x, e * x * e⁻¹ ∈ O ↔ x ∈ O) :
    conj e (power O μ m ζ) = power O (fun x => μ (e⁻¹ * x * e)) m ζ := by
  ext x
  have : e⁻¹ * x * e ∈ O ↔ x ∈ O := by rw [← he]; simp [mul_assoc]
  by_cases hx : x ∈ O <;> simp [power_of_mem, power_of_notMem, hx, this]

end power

variable [TopologicalSpace G]

namespace IsAdditiveOn
variable {R : Type} [AddCommGroup R] [TopologicalSpace R] {l l' : G → R} {A B : Set G}

theorem mono (h : IsAdditiveOn A l) (hle : B ⊆ A) : IsAdditiveOn B l :=
  ⟨h.continuousOn.mono hle, fun x hx y hy => h.map_mul x (hle hx) y (hle hy)⟩

theorem add [ContinuousAdd R] (h : IsAdditiveOn A l) (h' : IsAdditiveOn A l') :
    IsAdditiveOn A (l + l') :=
  ⟨h.continuousOn.add h'.continuousOn, fun x hx y hy => by
    simp [h.map_mul x hx y hy, h'.map_mul x hx y hy, add_add_add_comm]⟩

theorem smul {M : Type} [DistribSMul M R] [ContinuousConstSMul M R] (h : IsAdditiveOn A l) (c : M) :
    IsAdditiveOn A (c • l) :=
  ⟨h.continuousOn.const_smul c, fun x hx y hy => by simp [h.map_mul x hx y hy]⟩

theorem comp {R' : Type} [AddCommGroup R'] [TopologicalSpace R'] (h : IsAdditiveOn A l)
    (f : R →+ R') (hf : Continuous f) : IsAdditiveOn A (f ∘ l) :=
  ⟨hf.comp_continuousOn h.continuousOn, fun x hx y hy => by simp [h.map_mul x hx y hy]⟩

theorem comp_conj [ContinuousMul G] (h : IsAdditiveOn A l) (he : ∀ x ∈ B, e * x * e⁻¹ ∈ A) :
    IsAdditiveOn B fun x => l (e * x * e⁻¹) :=
  ⟨h.continuousOn.comp (by fun_prop) he, fun x hx y hy => by
    rw [← h.map_mul _ (he x hx) _ (he y hy), _root_.conj_mul]⟩

theorem map_one (h : IsAdditiveOn O l) : l 1 = 0 := by
  simpa using h.map_mul 1 O.one_mem 1 O.one_mem

theorem map_inv (h : IsAdditiveOn O l) (hx : x ∈ O) : l x⁻¹ = -l x := by
  rw [eq_neg_iff_add_eq_zero, ← h.map_mul _ (O.inv_mem hx) x hx, inv_mul_cancel, h.map_one]

theorem map_pow (h : IsAdditiveOn O l) (hx : x ∈ O) (n : ℕ) : l (x ^ n) = n • l x := by
  induction n with
  | zero => simpa using h.map_one
  | succ n ih => rw [pow_succ, h.map_mul _ (O.pow_mem hx n) x hx, ih, succ_nsmul]

theorem map_conj (h : IsAdditiveOn O l) (hd : d ∈ O) (hx : x ∈ O) : l (d * x * d⁻¹) = l x := by
  rw [h.map_mul _ (O.mul_mem hd hx) _ (O.inv_mem hd), h.map_mul d hd x hx, h.map_inv hd]
  abel

theorem eventually_pow_dvd {p : ℕ} [Fact p.Prime] {μ : G → ℤ_[p]} (h : IsAdditiveOn O μ) (m : ℕ) :
    ∀ᶠ x in 𝓝 1, x ∈ O → (p : ℤ_[p]) ^ m ∣ μ x := by
  simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  refine eventually_nhdsWithin_iff.1 ((h.continuousOn 1 O.one_mem).norm.eventually_le_const ?_)
  simpa [h.map_one] using pow_pos (Nat.cast_pos (α := ℝ).2 (Fact.out : p.Prime).pos) m

theorem isCharacter_power {p m : ℕ} [Fact p.Prime] {μ : G → ℤ_[p]} {ζ : C} (h : IsAdditiveOn O μ)
    (hζ : ζ ^ p ^ m = 1) : IsCharacter O (power O μ m ζ) where
  ne_zero_iff x := ⟨not_imp_comm.1 power_of_notMem, fun hx =>
    (IsUnit.of_pow_eq_one (power_pow_eq_one hζ hx) (NeZero.ne _)).ne_zero⟩
  map_mul x hx y hy := by
    simp only [power_of_mem, hx, hy, O.mul_mem hx hy, h.map_mul x hx y hy, pow_appr_add hζ]
  eventually_eq_one := (h.eventually_pow_dvd m).mono fun x h hx => by
    obtain ⟨k, hk⟩ := (pow_dvd_appr_iff _).2 (h hx)
    rw [power_of_mem hx, hk, pow_mul, hζ, one_pow]

end IsAdditiveOn

namespace IsCharacter
variable {θ θ' : G → C}

theorem ne_zero (h : IsCharacter O θ) (hx : x ∈ O) : θ x ≠ 0 := (h.ne_zero_iff x).2 hx

theorem eq_zero (h : IsCharacter O θ) (hx : x ∉ O) : θ x = 0 :=
  not_imp_comm.1 (h.ne_zero_iff x).1 hx

theorem mem_of_eq_one (h : IsCharacter O θ) (hx : θ x = 1) : x ∈ O :=
  (h.ne_zero_iff x).1 (hx ▸ one_ne_zero)

theorem map_one (h : IsCharacter O θ) : θ 1 = 1 := h.eventually_eq_one.self_of_nhds O.one_mem

theorem map_mul_left (h : IsCharacter O θ) (hx : x ∈ O) (y : G) : θ (x * y) = θ x * θ y := by
  by_cases hy : y ∈ O
  · exact h.map_mul x hx y hy
  · rw [h.eq_zero hy, mul_zero, h.eq_zero (mt (O.mul_mem_cancel_left hx).1 hy)]

theorem map_mul_right (h : IsCharacter O θ) (x : G) (hy : y ∈ O) : θ (x * y) = θ x * θ y := by
  by_cases hx : x ∈ O
  · exact h.map_mul x hx y hy
  · rw [h.eq_zero hx, zero_mul, h.eq_zero (mt (O.mul_mem_cancel_right hy).1 hx)]

theorem map_inv (h : IsCharacter O θ) (x : G) : θ x⁻¹ = (θ x)⁻¹ := by
  by_cases hx : x ∈ O
  · exact eq_inv_of_mul_eq_one_left (by rw [← h.map_mul_right _ hx, inv_mul_cancel, h.map_one])
  · rw [h.eq_zero hx, inv_zero, h.eq_zero (mt O.inv_mem_iff.1 hx)]

theorem map_pow (h : IsCharacter O θ) (hx : x ∈ O) (n : ℕ) : θ (x ^ n) = θ x ^ n := by
  induction n with
  | zero => simpa using h.map_one
  | succ n ih => rw [pow_succ, h.map_mul_right _ hx, ih, pow_succ]

theorem map_conj (h : IsCharacter O θ) (hd : d ∈ O) (x : G) : θ (d * x * d⁻¹) = θ x := by
  rw [h.map_mul_right _ (O.inv_mem hd), h.map_mul_left hd, h.map_inv, mul_right_comm,
    mul_inv_cancel₀ (h.ne_zero hd), one_mul]

@[simps] def toMonoidHom (h : IsCharacter O θ) : O →* C where
  toFun x := θ x
  map_one' := h.map_one
  map_mul' x y := h.map_mul x x.2 y y.2

def ker (h : IsCharacter O θ) : Subgroup G where
  carrier := {x | θ x = 1}
  one_mem' := h.map_one
  mul_mem' {x y} (hx : θ x = 1) (hy : θ y = 1) := by
    simp [h.map_mul_left (h.mem_of_eq_one hx), hx, hy]
  inv_mem' := by simp [h.map_inv]

@[simp] theorem mem_ker (h : IsCharacter O θ) : x ∈ h.ker ↔ θ x = 1 := .rfl

theorem ker_le (h : IsCharacter O θ) : h.ker ≤ O := fun _ => h.mem_of_eq_one

theorem mul (h : IsCharacter S θ) (h' : IsCharacter O θ') : IsCharacter (S ⊓ O) (θ * θ') where
  ne_zero_iff x := mul_ne_zero_iff.trans (and_congr (h.ne_zero_iff x) (h'.ne_zero_iff x))
  map_mul x hx y _ := by simp [h.map_mul_left hx.1, h'.map_mul_left hx.2, mul_mul_mul_comm]
  eventually_eq_one := (h.eventually_eq_one.and h'.eventually_eq_one).mono fun x h hx => by
    simp [h.1 hx.1, h.2 hx.2]

theorem mul_of_le (h : IsCharacter S θ) (h' : IsCharacter O θ') (hle : O ≤ S) :
    IsCharacter O (θ * θ') := inf_eq_right.2 hle ▸ h.mul h'

theorem comp {F : Type} [FunLike F C D] [MonoidWithZeroHomClass F C D] (h : IsCharacter O θ)
    (i : F) : IsCharacter O (i ∘ θ) where
  ne_zero_iff x := (map_ne_zero i).trans (h.ne_zero_iff x)
  map_mul x hx y hy := by simp [h.map_mul x hx y hy]
  eventually_eq_one := h.eventually_eq_one.mono fun x h hx => by simp [h hx]

theorem pow (h : IsCharacter O θ) {n : ℕ} (hn : n ≠ 0) : IsCharacter O (θ ^ n) :=
  h.comp (powMonoidWithZeroHom hn : C →*₀ C)

protected theorem conj [ContinuousMul G] (h : IsCharacter O θ)
    (he : ∀ x, e * x * e⁻¹ ∈ S ↔ x ∈ O) : IsCharacter S (conj e θ) := by
  replace he (x) : e⁻¹ * x * e ∈ O ↔ x ∈ S := by rw [← he]; simp [mul_assoc]
  have hc : Tendsto (fun x => e⁻¹ * x * e) (𝓝 1) (𝓝 1) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨fun x => (h.ne_zero_iff _).trans (he x), fun x hx y _ => ?_,
    (hc.eventually h.eventually_eq_one).mono fun x h hx => h ((he x).2 hx)⟩
  simp only [conj_apply, ← h.map_mul_left ((he x).2 hx)]
  simp [mul_assoc]

section cover
variable {K : Type} [Field K] {X : Extension K} {O : Subgroup X.E} {θ : X.E → C}

theorem isCover_ker (h : IsCharacter O θ) (hO : X.IsCover O) : X.IsCover h.ker :=
  Extension.isCover_of_eventually (h.ker_le.trans hO.le_Δ) <|
    (h.eventually_eq_one.and hO.eventually_mem).mono fun _ h => h.1 ∘ h.2

theorem exists_pow_eq_one (h : IsCharacter O θ) (hO : X.IsCover O) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ O, θ x ^ n = 1 :=
  (h.isCover_ker hO).exists_pow_mem.imp fun n hn =>
    ⟨hn.1, fun x hx => (h.map_pow hx n).symm.trans (hn.2 x (hO.le_Δ hx))⟩

theorem eventually_conj_eq (h : IsCharacter O θ) (hO : X.IsCover O) :
    ∀ᶠ e in 𝓝 1, conj e θ = θ := by
  filter_upwards [(h.isCover_ker hO).eventually_commutator_mem, hO.eventually_conj_mem_iff]
    with e h₁ h₂
  refine conj_eq_self_iff.2 fun x => ?_
  by_cases hx : x ∈ O
  · rw [← mul_inv_cancel_left x (e * x * e⁻¹), h.map_mul_left hx,
      h.mem_ker.1 (h₁ x (hO.le_Δ hx)), mul_one]
  · rw [h.eq_zero hx, h.eq_zero (mt (h₂ x).1 hx)]

end cover
end IsCharacter

variable [TopologicalSpace C] [IsTopologicalRing C] {θ l : G → C}

theorem mem_part : l ∈ part θ ↔ (∀ x, θ x ≠ 1 → l x = 0) ∧ IsAdditiveOn {x | θ x = 1} l ∧
    ∀ d x, θ d ≠ 0 → l (d * x * d⁻¹) = θ d * l x := .rfl

variable [ContinuousMul G]

theorem conj_mem_part_conj (e : G) (hl : l ∈ part θ) : conj e l ∈ part (conj e θ) := by
  refine ⟨fun x => hl.1 _, ?_, fun d x hd => ?_⟩
  · have := hl.2.1.comp_conj (e := e⁻¹) (B := {x | conj e θ x = 1}) (by simp)
    rwa [inv_inv] at this
  · simp only [conj_apply, ← hl.2.2 _ _ hd]
    simp [mul_assoc]

theorem conj_mem_part (he : conj e θ = θ) : ∀ l ∈ part θ, conj e l ∈ part θ := fun _ hl =>
  he ▸ conj_mem_part_conj e hl

theorem trace_eq (he : conj e θ = θ) :
    trace θ e = LinearMap.trace C (part θ) ((conj e).restrict (conj_mem_part he)) := by
  unfold trace
  split
  exacts [rfl, absurd (conj_mem_part he) ‹_›]

end Prym
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
