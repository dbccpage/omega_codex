import Gln.AnabelianGeometry.PadicSection.Covers.HeisenbergStatement

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers

open Function

section Lifts

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {𝓕 : Filter G}

theorem exists_mem_center_orderOf_eq [Finite G] (hG : IsPGroup p G) (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : ∃ z ∈ N, z ∈ Subgroup.center G ∧ orderOf z = p := by
  have dvd (K : Subgroup G) (hK : K ≠ ⊥) : p ∣ Nat.card K :=
    (hG.to_subgroup K).card_eq_or_dvd.resolve_left fun h => hK (Subgroup.card_eq_one.1 h)
  obtain ⟨y, hy, hy1⟩ :=
    (hG.of_equiv ConjAct.toConjAct).exists_fixed_point_of_prime_dvd_card_of_fixed_point N
      (dvd N hN) (a := 1) fun g => smul_one g
  have hc : (y : G) ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g =>
    mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (hy (ConjAct.toConjAct g)))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p <| dvd (N ⊓ Subgroup.center G) fun h =>
    hy1 (Subtype.ext ((Subgroup.eq_bot_iff_forall _).1 h y ⟨y.2, hc⟩).symm)
  exact ⟨z, z.2.1, z.2.2, by simpa using hz⟩

theorem HasCentralLifts.exists_lift (h : HasCentralLifts p 𝓕) {E Q : Type} [Group E] [Group Q]
    [Finite E] (hE : IsPGroup p E) (π : E →* Q) (hπ : Surjective π) (ρ : G →* Q)
    (hρ : ∀ᶠ σ in 𝓕, ρ σ = 1) : ∃ ρ' : G →* E, π.comp ρ' = ρ ∧ ∀ᶠ σ in 𝓕, ρ' σ = 1 := by
  induction hm : Nat.card E using Nat.strong_induction_on generalizing E with | _ m ih =>
  by_cases hker : π.ker = ⊥
  · let e := MulEquiv.ofBijective π ⟨π.ker_eq_bot_iff.1 hker, hπ⟩
    exact ⟨e.symm.toMonoidHom.comp ρ, MonoidHom.ext fun σ => e.apply_symm_apply _,
      hρ.mono fun σ hσ => by simp [hσ]⟩
  obtain ⟨z, hz, hzc, hzp⟩ := exists_mem_center_orderOf_eq hE π.ker hker
  let Z := Subgroup.zpowers z
  have hZ : Z ≤ Subgroup.center E := Subgroup.zpowers_le.2 hzc
  have hcard : Nat.card Z = p := (Nat.card_zpowers z).trans hzp
  have : Z.Normal := ⟨fun x hx g => by simpa [Subgroup.mem_center_iff.1 (hZ hx) g] using hx⟩
  have hlt : Nat.card (E ⧸ Z) < m := by
    rw [← hm, Z.card_eq_card_quotient_mul_card_subgroup, hcard]
    exact lt_mul_of_one_lt_right Nat.card_pos (Fact.out : p.Prime).one_lt
  obtain ⟨ρ₁, rfl, h₁⟩ := ih _ hlt (hE.to_quotient Z)
    (QuotientGroup.lift Z π (Subgroup.zpowers_le.2 hz))
    (QuotientGroup.lift_surjective_of_surjective _ _ hπ _) rfl
  obtain ⟨ρ₂, rfl, h₂⟩ := h E _ (QuotientGroup.mk' Z) ρ₁ (QuotientGroup.mk'_surjective Z)
    (by rwa [QuotientGroup.ker_mk']) (by rwa [QuotientGroup.ker_mk']) h₁
  exact ⟨ρ₂, rfl, h₂⟩

structure FixesCharacters (p : ℕ) (𝓕 : Filter G) (φ : MulAut G) : Prop where
  tendsto : Filter.Tendsto φ 𝓕 𝓕
  fixes : ∀ χ : G →* Multiplicative (ZMod p), (∀ᶠ σ in 𝓕, χ σ = 1) → ∀ σ, χ (φ σ) = χ σ

namespace FixesCharacters

variable {φ : MulAut G}

omit [Fact p.Prime] in
theorem pow (h : FixesCharacters p 𝓕 φ) (k : ℕ) : FixesCharacters p 𝓕 (φ ^ k) := by
  induction k with
  | zero => exact ⟨Filter.tendsto_id, fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [pow_succ]
    exact ⟨ih.tendsto.comp h.tendsto, fun χ hχ σ => (ih.fixes χ hχ _).trans (h.fixes χ hχ σ)⟩

theorem apply_eq (h : FixesCharacters p 𝓕 φ) {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    (γ : G →* Multiplicative A) (hγ : ∀ᶠ σ in 𝓕, γ σ = 1) (σ : G) : γ (φ σ) = γ σ :=
  Multiplicative.toAdd.injective <| Module.eval_apply_injective (ZMod p) <| LinearMap.ext fun f =>
    h.fixes (f.toAddMonoidHom.toMultiplicative.comp γ)
      (hγ.mono fun σ hσ => by rw [MonoidHom.comp_apply, hσ, map_one]) σ

theorem apply_pow_eq (h : FixesCharacters p 𝓕 φ) {Q : Type} [Group Q] (ρ : G →* Q)
    (hρ : ∀ᶠ σ in 𝓕, ρ σ = 1) (Z : Subgroup Q) (hZ : Z ≤ Subgroup.center Q)
    (hp : ∀ z ∈ Z, z ^ p = 1) (hφ : ∀ σ, (ρ σ)⁻¹ * ρ (φ σ) ∈ Z) (σ : G) :
    ρ ((φ ^ p) σ) = ρ σ := by
  have comm (g : Q) {z : Q} (hz : z ∈ Z) : g * z = z * g := Subgroup.mem_center_iff.1 (hZ hz) g
  let γ : G →* Z := MonoidHom.mk' (fun σ => ⟨_, hφ σ⟩) fun σ τ => Subtype.ext <| by
    change _ = (ρ σ)⁻¹ * ρ (φ σ) * ((ρ τ)⁻¹ * ρ (φ τ))
    rw [← mul_assoc, ← comm _ (hφ σ)]
    simp [mul_assoc]
  have hγ (σ : G) : γ (φ σ) = γ σ := by
    let _ : CommGroup Z := { mul_comm := fun x y => Subtype.ext (comm x y.2) }
    let _ : Module (ZMod p) (Additive Z) :=
      AddCommGroup.zmodModule fun z => Subtype.ext (hp _ z.toMul.2)
    refine h.apply_eq (A := Additive Z) γ ?_ σ
    filter_upwards [hρ, h.tendsto.eventually hρ] with σ h₁ h₂
    exact Subtype.ext (inv_mul_eq_one.2 (h₁.trans h₂.symm))
  have key (k : ℕ) : ρ ((φ ^ k) σ) = ρ σ * (γ σ : Q) ^ k := by
    induction k generalizing σ with
    | zero => simp
    | succ k ih => rw [pow_succ, MulAut.mul_apply, ih, hγ]; simp [γ, pow_succ', mul_assoc]
  rw [key, hp _ (γ σ).2, mul_one]

theorem inv_mul_apply_pow_mem (h : FixesCharacters p 𝓕 φ) {H : Type} [Group H] (ρ : G →* H)
    (hρ : ∀ᶠ σ in 𝓕, ρ σ = 1) (N : ℕ → Subgroup H) [∀ i, (N i).Normal]
    (hc : ∀ i, ∀ x ∈ N i, ∀ y, (y * x)⁻¹ * (x * y) ∈ N (i + 1))
    (hp : ∀ i, ∀ x ∈ N i, x ^ p ∈ N (i + 1)) (hφ : ∀ σ, (ρ σ)⁻¹ * ρ (φ σ) ∈ N 0) (i : ℕ) (σ : G) :
    (ρ σ)⁻¹ * ρ ((φ ^ p ^ i) σ) ∈ N i := by
  induction i generalizing σ with
  | zero => simpa using hφ σ
  | succ i ih =>
    let π := QuotientGroup.mk' (N (i + 1))
    rw [pow_succ, pow_mul, ← QuotientGroup.eq]
    refine ((h.pow (p ^ i)).apply_pow_eq (π.comp ρ) (hρ.mono fun σ hσ => by simp [hσ])
      ((N i).map π) ?_ ?_ (fun σ => ⟨_, ih σ, rfl⟩) σ).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mem_center_iff.2 fun y =>
        QuotientGroup.induction_on y fun y => QuotientGroup.eq.2 (hc i x hx y)
    · rintro _ ⟨x, hx, rfl⟩
      exact (QuotientGroup.eq_one_iff _).2 (hp i x hx)

end FixesCharacters

end Lifts

section Dimension

variable {E V B : Type} [Field E] [AddCommGroup V] [Module E V] [Group B] [Fintype B]

def meanOperator (r : B →* Module.End E V) : Module.End E V := (Fintype.card B : E)⁻¹ • ∑ b, r b

theorem mul_meanOperator (r : B →* Module.End E V) (b : B) :
    r b * meanOperator r = meanOperator r := by
  rw [meanOperator, mul_smul_comm, Finset.mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft b) _ _ fun _ => (map_mul r _ _).symm)

theorem commute_meanOperator {r : B →* Module.End E V} {f : Module.End E V}
    (h : ∀ b, Commute f (r b)) : Commute f (meanOperator r) :=
  (Commute.sum_right _ _ _ fun b _ => h b).smul_right _

theorem trace_meanOperator_mul (r : B →* Module.End E V) (f : Module.End E V) :
    LinearMap.trace E V (meanOperator r * f) =
      (Fintype.card B : E)⁻¹ * ∑ b, LinearMap.trace E V (r b * f) := by
  simp [meanOperator, Finset.sum_mul]

variable [CharZero E]

theorem isIdempotentElem_meanOperator (r : B →* Module.End E V) :
    IsIdempotentElem (meanOperator r) := by
  rw [IsIdempotentElem]
  nth_rw 1 [meanOperator]
  simp only [smul_mul_assoc, Finset.sum_mul, mul_meanOperator, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul E]
  exact inv_smul_smul₀ (by simp) _

theorem card_le_finrank_of_isConj [FiniteDimensional E V] {H : Type} [Group H] [Finite H]
    (r : H →* Module.End E V) (ι : B →* H) (Z : Subgroup H) (hZ : Z ≤ Subgroup.center H)
    (hconj : ∀ b ≠ 1, ∀ z ∈ Z, IsConj (ι b) (z * ι b)) {c : H} (hcZ : c ∈ Z) (hc : r c ≠ 1) :
    Fintype.card B ≤ Module.finrank E V := by
  have := Fintype.ofFinite Z
  let P := 1 - meanOperator (r.comp Z.subtype)
  let Q := meanOperator (r.comp ι)
  have comm (g : H) : Commute (r g) P := (Commute.one_right _).sub_right <|
    commute_meanOperator fun z => Commute.map (Subgroup.mem_center_iff.1 (hZ z.2) g) r
  have hP : IsIdempotentElem P := (isIdempotentElem_meanOperator _).one_sub
  have hQP : IsIdempotentElem (Q * P) :=
    (isIdempotentElem_meanOperator _).mul_of_commute
      (commute_meanOperator fun b => (comm (ι b)).symm).symm hP
  have hP0 : P ≠ 0 := fun h => hc <| by
    simpa [← sub_eq_zero.1 h] using mul_meanOperator (r.comp Z.subtype) ⟨c, hcZ⟩
  have vanish (b : B) (hb : b ≠ 1) : LinearMap.trace E V (r.comp ι b * P) = 0 := by
    have (z : Z) : LinearMap.trace E V (r z * r (ι b)) = LinearMap.trace E V (r (ι b)) := by
      obtain ⟨g, hg⟩ := isConj_iff.1 (hconj b hb z z.2)
      rw [← map_mul, ← hg, map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
    rw [LinearMap.trace_mul_comm]
    simp [P, sub_mul, trace_meanOperator_mul, this]
  have key := trace_meanOperator_mul (r.comp ι) P
  rw [Fintype.sum_eq_single 1 vanish, map_one, one_mul,
    (LinearMap.IsIdempotentElem.isProj_range _ hP).trace,
    (LinearMap.IsIdempotentElem.isProj_range _ hQP).trace, eq_inv_mul_iff_mul_eq₀ (by simp)] at key
  have dvd : Fintype.card B ∣ Module.finrank E (LinearMap.range P) :=
    ⟨Module.finrank E (LinearMap.range (Q * P)), by exact_mod_cast key.symm⟩
  refine (Nat.le_of_dvd (Nat.pos_of_ne_zero ?_) dvd).trans (Submodule.finrank_le _)
  rwa [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

end Dimension

@[ext] structure Heisenberg (R : Type) where
  v : Fin 4 → R
  c : R

namespace Heisenberg

section Ring

variable {R : Type}

def equivProd : Heisenberg R ≃ (Fin 4 → R) × R :=
  ⟨fun x => (x.v, x.c), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instFinite [Finite R] : Finite (Heisenberg R) := .of_equiv _ equivProd.symm

theorem card_eq : Nat.card (Heisenberg R) = Nat.card R ^ 5 := by
  simp [Nat.card_congr equivProd, Nat.card_fun, ← pow_succ]

variable [CommRing R]

def cocycle (v w : Fin 4 → R) : R := v 0 * w 2 + v 1 * w 3

theorem dvd_cocycle_left {t : R} {v : Fin 4 → R} (h : ∀ j, t ∣ v j) (w : Fin 4 → R) :
    t ∣ cocycle v w := ((h 0).mul_right _).add ((h 1).mul_right _)

theorem dvd_cocycle_right {t : R} {v : Fin 4 → R} (h : ∀ j, t ∣ v j) (w : Fin 4 → R) :
    t ∣ cocycle w v := ((h 2).mul_left _).add ((h 3).mul_left _)

instance instOne : One (Heisenberg R) := ⟨⟨0, 0⟩⟩
instance instMul : Mul (Heisenberg R) := ⟨fun x y => ⟨x.v + y.v, x.c + y.c + cocycle x.v y.v⟩⟩
instance instInv : Inv (Heisenberg R) := ⟨fun x => ⟨-x.v, cocycle x.v x.v - x.c⟩⟩

@[simp] theorem one_v : (1 : Heisenberg R).v = 0 := rfl
@[simp] theorem one_c : (1 : Heisenberg R).c = 0 := rfl
@[simp] theorem mul_v (x y : Heisenberg R) : (x * y).v = x.v + y.v := rfl
@[simp] theorem mul_c (x y : Heisenberg R) : (x * y).c = x.c + y.c + cocycle x.v y.v := rfl
@[simp] theorem inv_v (x : Heisenberg R) : x⁻¹.v = -x.v := rfl
@[simp] theorem inv_c (x : Heisenberg R) : x⁻¹.c = cocycle x.v x.v - x.c := rfl

instance instGroup : Group (Heisenberg R) := .ofLeftAxioms
  (fun x y z => by ext <;> simp [cocycle] <;> ring)
  (fun x => by ext <;> simp [cocycle])
  (fun x => by ext <;> simp [cocycle]; ring)

theorem pow_eq (x : Heisenberg R) (k : ℕ) :
    x ^ k = ⟨(k : R) • x.v, k * x.c + k.choose 2 * cocycle x.v x.v⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih => rw [pow_succ, ih]; ext <;> simp [cocycle, Nat.choose_succ_succ'] <;> ring

theorem conj_eq (x y : Heisenberg R) :
    y * x * y⁻¹ = ⟨x.v, x.c + (cocycle y.v x.v - cocycle x.v y.v)⟩ := by
  ext <;> simp [cocycle]; ring

theorem commutator_eq (x y : Heisenberg R) :
    (y * x)⁻¹ * (x * y) = ⟨0, cocycle x.v y.v - cocycle y.v x.v⟩ := by
  ext <;> simp [cocycle] <;> ring

def central : Multiplicative R →* Heisenberg R :=
  .mk' (fun t => ⟨0, t.toAdd⟩) fun _ _ => by ext <;> simp [cocycle]

theorem central_injective : Injective (central (R := R)) := fun _ _ h => congrArg c h

def lagrangian : Multiplicative (R × R) →* Heisenberg R :=
  .mk' (fun b => ⟨![0, 0, b.toAdd.1, b.toAdd.2], 0⟩) fun _ _ => by ext1 <;> simp [cocycle]

def reduction {S : Type} [CommRing S] (f : R →+* S) : Heisenberg R →* Multiplicative (Fin 4 → S) :=
  .mk' (fun x => .ofAdd (f ∘ x.v)) fun _ _ => funext fun _ => map_add f _ _

def level (t : R) (i : ℕ) : Subgroup (Heisenberg R) where
  carrier := {x | (∀ j, t ^ (i + 1) ∣ x.v j) ∧ t ^ i ∣ x.c}
  one_mem' := ⟨fun _ => dvd_zero _, dvd_zero _⟩
  mul_mem' hx hy := ⟨fun j => (hx.1 j).add (hy.1 j),
    (hx.2.add hy.2).add ((pow_dvd_pow t i.le_succ).trans (dvd_cocycle_left hx.1 _))⟩
  inv_mem' hx := ⟨fun j => (hx.1 j).neg_right,
    ((pow_dvd_pow t i.le_succ).trans (dvd_cocycle_left hx.1 _)).sub hx.2⟩

instance instNormalLevel (t : R) (i : ℕ) : (level t i).Normal where
  conj_mem x hx y := conj_eq x y ▸ ⟨hx.1, hx.2.add <| (pow_dvd_pow t i.le_succ).trans <|
    (dvd_cocycle_right hx.1 _).sub (dvd_cocycle_left hx.1 _)⟩

theorem commutator_mem_level (t : R) (i : ℕ) (x : Heisenberg R) (hx : x ∈ level t i)
    (y : Heisenberg R) : (y * x)⁻¹ * (x * y) ∈ level t (i + 1) :=
  commutator_eq x y ▸ ⟨fun _ => dvd_zero _, (dvd_cocycle_left hx.1 _).sub (dvd_cocycle_right hx.1 _)⟩

theorem pow_mem_level (p i : ℕ) (x : Heisenberg R) (hx : x ∈ level (p : R) i) :
    x ^ p ∈ level (p : R) (i + 1) := by
  rw [pow_eq]
  refine ⟨fun j => ?_, dvd_add ?_ ((dvd_cocycle_left hx.1 _).mul_left _)⟩ <;> rw [pow_succ']
  exacts [mul_dvd_mul_left _ (hx.1 j), mul_dvd_mul_left _ hx.2]

theorem eq_one_of_mem_level {t : R} {n : ℕ} (ht : t ^ n = 0) {x : Heisenberg R}
    (hx : x ∈ level t n) : x = 1 := by
  ext j
  · simpa [pow_succ, ht] using hx.1 j
  · simpa [ht] using hx.2

theorem eq_top_of_forall_exists_dvd {p n : ℕ} (hp : (p : R) ^ n = 0) (K : Subgroup (Heisenberg R))
    (hK : ∀ v : Fin 4 → R, ∃ x ∈ K, ∀ j, (p : R) ∣ v j - x.v j) : K = ⊤ := by
  have approx (i : ℕ) (v : Fin 4 → R) : ∃ x ∈ K, ∀ j, (p : R) ^ i ∣ v j - x.v j := by
    induction i with
    | zero => exact ⟨1, K.one_mem, by simp⟩
    | succ i ih =>
      obtain ⟨x, hx, h⟩ := ih
      choose w hw using h
      obtain ⟨y, hy, h⟩ := hK w
      refine ⟨x * y ^ p ^ i, K.mul_mem hx (K.pow_mem hy _), fun j => ?_⟩
      simpa [pow_eq, ← sub_sub, hw, pow_succ, mul_sub] using mul_dvd_mul_left ((p : R) ^ i) (h j)
  have onto (v : Fin 4 → R) : ∃ x ∈ K, x.v = v := by
    obtain ⟨x, hx, h⟩ := approx n v
    exact ⟨x, hx, funext fun j => (sub_eq_zero.1 (zero_dvd_iff.1 (hp ▸ h j))).symm⟩
  refine K.eq_top_iff'.2 fun g => ?_
  obtain ⟨z, hzK, hz⟩ := onto g.v
  obtain ⟨x, hxK, hx⟩ := onto ![1, 0, 0, 0]
  obtain ⟨y, hyK, hy⟩ := onto ![0, 0, g.c - z.c, 0]
  have : g = z * ((y * x)⁻¹ * (x * y)) := by
    rw [commutator_eq]
    ext <;> simp [cocycle, hx, hy, hz]
  exact this ▸ K.mul_mem hzK (K.mul_mem (K.inv_mem (K.mul_mem hyK hxK)) (K.mul_mem hxK hyK))

theorem card_sq_le_finrank [Fintype R] {t : R} (ht : ∀ b ≠ 0, b ∣ t) {E V : Type} [Field E]
    [CharZero E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (r : Representation E (Heisenberg R) V) (hr : r (central (.ofAdd t)) ≠ 1) :
    Fintype.card R ^ 2 ≤ Module.finrank E V := by
  refine le_trans (by simp [sq]) <| card_le_finrank_of_isConj r lagrangian _
    (Subgroup.zpowers_le.2 (Subgroup.mem_center_iff.2 fun g => ?_)) ?_ (Subgroup.mem_zpowers _) hr
  · ext <;> simp [central, cocycle, add_comm]
  rintro b hb _ ⟨k, rfl⟩
  obtain ⟨a₁, a₂, ha⟩ : ∃ a₁ a₂, t = b.toAdd.1 * a₁ + b.toAdd.2 * a₂ := by
    by_cases h : b.toAdd.1 = 0
    · obtain ⟨a, ha⟩ := ht b.toAdd.2 fun h' => hb (Prod.ext h h')
      exact ⟨0, a, by simpa using ha⟩
    · obtain ⟨a, ha⟩ := ht _ h
      exact ⟨a, 0, by simpa using ha⟩
  refine isConj_iff.2 ⟨⟨![k * a₁, k * a₂, 0, 0], 0⟩, ?_⟩
  simp only [conj_eq, ← map_zpow]
  ext1 <;> simp [central, lagrangian, cocycle, ha]
  ring

end Ring

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem dvd_of_map_eq_zero (f : ZMod n →+* ZMod p) {x : ZMod n} (hx : f x = 0) :
    (p : ZMod n) ∣ x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  simpa using map_dvd (Int.castRingHom (ZMod n)) hx

theorem dvd_pow_of_ne_zero (b : ZMod (p ^ (n + 1))) (hb : b ≠ 0) : b ∣ (p ^ n : ℕ) := by
  obtain ⟨d, hd, u, hu, rfl⟩ := ZMod.eq_unit_mul_divisor b
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Fact.out).1 hd
  have : k ≠ n + 1 := fun h => hb (by rw [h, ZMod.natCast_self, mul_zero])
  exact hu.mul_left_dvd.2 (Nat.cast_dvd_cast (pow_dvd_pow p (by omega)))

theorem orderOf_central : orderOf (central (.ofAdd ((p ^ n : ℕ) : ZMod (p ^ (n + 1))))) = p := by
  rw [orderOf_injective _ central_injective, orderOf_ofAdd_eq_addOrderOf,
    ZMod.addOrderOf_coe _ (NeZero.ne _), Nat.gcd_eq_right (pow_dvd_pow p n.le_succ), pow_succ,
    Nat.mul_div_cancel_left _ (NeZero.pos _)]

end Heisenberg

open Heisenberg in
theorem heisenbergQuotientStep : HeisenbergQuotientStep := by
  rintro p _ G _ 𝓕 n - hn hlift ⟨χ, hχ, hχ1⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  let f : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') _
  have hp : (p : ZMod (p ^ (n + 1))) ^ (n + 1) = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hcard : Nat.card (Heisenberg (ZMod (p ^ (n + 1)))) = p ^ (5 * (n + 1)) := by
    rw [card_eq, Nat.card_zmod, pow_mul']
  have hπ : Surjective (reduction f) := fun w =>
    let ⟨v, hv⟩ := (ZMod.ringHom_surjective f).comp_left w.toAdd
    ⟨⟨v, 0⟩, hv⟩
  have dvd {x y} (h : reduction f x = reduction f y) (j : Fin 4) :
      (p : ZMod (p ^ (n + 1))) ∣ x.v j - y.v j :=
    dvd_of_map_eq_zero f ((map_sub f _ _).trans (sub_eq_zero.2 (congrFun h j)))
  obtain ⟨ρ, rfl, hρ⟩ := hlift.exists_lift (.of_card hcard) (reduction f) hπ χ hχ1
  refine ⟨_, _, ρ, _, hcard, orderOf_central, ?_, hρ, fun φ h₁ h₂ σ => ?_,
    fun E V _ _ _ _ _ r hr => ?_⟩
  · refine MonoidHom.range_eq_top.1 (eq_top_of_forall_exists_dvd hp _ fun v => ?_)
    obtain ⟨σ, hσ⟩ := hχ (reduction f ⟨v, 0⟩)
    exact ⟨ρ σ, ⟨σ, rfl⟩, dvd hσ.symm⟩
  · have hφ : FixesCharacters p 𝓕 φ := ⟨h₁, h₂⟩
    refine (inv_mul_eq_one.1 <| eq_one_of_mem_level hp <| hφ.inv_mul_apply_pow_mem ρ hρ (level _)
      (commutator_mem_level _) (pow_mem_level p) (fun τ => ⟨fun j => ?_, by simp⟩) _ σ).symm
    simpa [neg_add_eq_sub] using dvd (hφ.apply_eq _ hχ1 τ) j
  · simpa [pow_mul'] using card_sq_le_finrank dvd_pow_of_ne_zero r hr

end MainClauses.AnabelianReciprocity.PadicSection.Covers
