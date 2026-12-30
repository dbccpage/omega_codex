import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.ThreeIdentities

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {L B κ : Type} [CommRing L] [CommRing B] [Algebra L B] [Fintype κ] {g : ℕ} {u : κ → B} {d : Fin g → B →+ B} {δ : B →+ B}

variable (L) in
def IsHorizontalDerivation (δ : B →+ B) : Prop := SatisfiesLeibniz id δ ∧ ∃ δ' : L →+ L, SatisfiesLeibniz id δ' ∧ ∀ l, δ (algebraMap L B l) = algebraMap L B (δ' l)
theorem IsVerticalDerivation.hz (h : IsVerticalDerivation L δ) : IsHorizontalDerivation L δ := ⟨h.1, 0, fun _ _ => by simp, fun l => by simp [h.2]⟩
theorem SatisfiesLeibniz.mul {R : Type} [CommRing R] {δ : R →+ R} (h : SatisfiesLeibniz id δ) (x y) : δ (x * y) = x * δ y + y * δ x := h x y
theorem SatisfiesLeibniz.one {R : Type} [CommRing R] {δ : R →+ R} (h : SatisfiesLeibniz id δ) : δ 1 = 0 := by simpa using h.mul 1 1

theorem IsHorizontalDerivation.lift (hu : Function.Surjective (aeval (R := L) u)) (h : IsHorizontalDerivation L δ) : ∃ (Δ : MvPolynomial κ L →+ MvPolynomial κ L) (q : κ → κ → B),
    SatisfiesLeibniz id Δ ∧ (∀ p, aeval u (Δ p) = δ (aeval u p)) ∧ ∀ p j, gr u (Δ p) j = δ (gr u p j) + ∑ k, gr u p k * q k j := by
  classical
  obtain ⟨h1, δ', h2, h3⟩ := h
  choose q hq using fun k => hu (δ (u k))
  let c : L →+* TrivSqZeroExt (MvPolynomial κ L) (MvPolynomial κ L) :=
    { toFun := fun l => (C l, C (δ' l))
      map_one' := TrivSqZeroExt.ext rfl (by simp [h2.one])
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul C x y) (by
        change C (δ' (x * y)) = C x * C (δ' y) + C (δ' x) * C y
        simp [h2.mul, mul_comm])
      map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
      map_add' := fun x y => TrivSqZeroExt.ext (map_add C x y) ((congrArg C (map_add δ' x y)).trans (map_add C _ _)) }
  let ψ := eval₂Hom c fun k => ((X k, q k) : TrivSqZeroExt (MvPolynomial κ L) (MvPolynomial κ L))
  have e1 : ∀ l, ψ (C l) = c l := fun l => eval₂Hom_C _ _ _
  have e2 : ∀ k, ψ (X k) = (X k, q k) := fun l => eval₂Hom_X' _ _ _
  have e3 : ∀ p, (ψ p).fst = p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C l => rw [e1]; rfl
    | add p r a b => rw [map_add, TrivSqZeroExt.fst_add, a, b]
    | mul_X p i a => rw [map_mul, TrivSqZeroExt.fst_mul, a, e2]; rfl
  let Δ : MvPolynomial κ L →+ MvPolynomial κ L := AddMonoidHom.mk' (fun p => (ψ p).snd) fun x y => by rw [map_add, TrivSqZeroExt.snd_add]
  have l1 : SatisfiesLeibniz id Δ := fun x y => by
    change (ψ (x * y)).snd = x * (ψ y).snd + y * (ψ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, e3, e3]
    simp [mul_comm]
  have l2 : ∀ l, Δ (C l) = C (δ' l) := fun l => congrArg TrivSqZeroExt.snd (e1 l)
  have l3 : ∀ k, Δ (X k) = q k := fun l => congrArg TrivSqZeroExt.snd (e2 l)
  have l4 : ∀ p, aeval u (Δ p) = δ (aeval u p) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C l => rw [l2, aeval_C, aeval_C, h3]
    | add p r a b => simp only [map_add, a, b]
    | mul_X p i a => simp only [l1.mul, map_add, map_mul, h1.mul, a, l3, hq, aeval_X]
  refine ⟨Δ, fun k => gr u (q k), l1, l4, fun p j => ?_⟩
  have gx : ∀ i k, gr u (X i : MvPolynomial κ L) k = if i = k then 1 else 0 := fun i k => by
    by_cases h : i = k
    · subst h; simp [gr]
    · simp [gr, pderiv_X_of_ne h, h]
  have ga : ∀ p r : MvPolynomial κ L, gr u (p + r) = gr u p + gr u r := fun p r => funext fun j => by simp [gr]
  induction p using MvPolynomial.induction_on with
  | C l => simp [l2, gr]
  | add p r a b =>
    simp only [map_add, ga, Pi.add_apply, a, b, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p i a =>
    have z : δ (if i = j then 1 else 0) = 0 := by split_ifs <;> simp [h1.one]
    have w : ∑ k, aeval u p * ((if i = k then 1 else 0) * gr u (q k) j) = aeval u p * gr u (q i) j := by simp
    simp only [l1.mul, ga, gr_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, l3, l4, hq, aeval_X, gx, map_add, h1.mul, z, add_mul,
      Finset.sum_add_distrib, mul_assoc, w, ← Finset.mul_sum _ _ (u i)]
    ring

def J1 (a : Fin g → κ → B) : Ideal B where
  carrier := {s | S1 a s}
  add_mem' := fun ⟨b, h⟩ ⟨b', h'⟩ => ⟨b + b', fun k l => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h, h']; split_ifs <;> simp⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c _ ⟨b, h⟩ => ⟨c • b, fun k l => by simp [mul_assoc, ← Finset.mul_sum, h]⟩

def dI (hu : Function.Surjective (aeval (R := L) u)) : Submodule B (κ → B) where
  carrier := {c | ∃ f ∈ GeneratorRelationIdeal L u, gr u f = c}
  add_mem' := fun ⟨f, a, h⟩ ⟨f', a', h'⟩ => ⟨f + f', add_mem a a', by rw [← h, ← h']; ext; simp [gr]⟩
  zero_mem' := ⟨0, zero_mem _, by ext; simp [gr]⟩
  smul_mem' := fun c _ ⟨f, a, h⟩ => by
    obtain ⟨p, rfl⟩ := hu c
    exact ⟨p * f, Ideal.mul_mem_left _ _ a, by rw [gr_mul, show aeval u f = 0 from a, zero_smul, add_zero, h]⟩

def J2 (hu : Function.Surjective (aeval (R := L) u)) (a : Fin g → κ → B) : Ideal B where
  carrier := {s | S2 L u a s}
  add_mem' := fun h h' c hc => by
    rw [add_smul]
    exact (dI hu).add_mem (h c hc) (h' c hc)
  zero_mem' := fun c _ => by
    rw [zero_smul]
    exact (dI hu).zero_mem
  smul_mem' := fun r s h c hc => by
    rw [smul_assoc]
    exact (dI hu).smul_mem r (h c hc)

variable (L) in
def J3 (u : κ → B) : Ideal (MvPolynomial κ L) where
  carrier := {s | S3 u s}
  add_mem' := fun h h' f a b => add_mul _ _ f ▸ add_mem (h f a b) (h' f a b)
  zero_mem' := fun f _ _ => by simp
  smul_mem' := fun r s h f a b => by
    rw [smul_eq_mul, mul_assoc]
    exact Ideal.mul_mem_left _ _ (h f a b)

theorem J1_st (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (h : SatisfiesLeibniz id δ) (γ : Fin g → Fin g → B)
    (hγ : ∀ k x, d k (δ x) = δ (d k x) + ∑ m, γ k m * d m x) {s} (hs : s ∈ J1 fun k j => d k (u j)) : δ s ∈ J1 fun k j => d k (u j) := by
  obtain ⟨b, hb⟩ := hs
  choose q hq using fun k => hu (δ (u k))
  refine ⟨fun l j => δ (b l j) + ∑ i, b l i * gr u (q i) j - ∑ m, γ m l * b m j, fun k l => ?_⟩
  have e1 : ∑ j, (∑ i, b l i * gr u (q i) j) * d k (u j) = ∑ i, b l i * δ (d k (u i)) + γ k l * s := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hd k).gr, hq, hγ, mul_add, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, mul_left_comm (b l _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hb]
  have e2 : ∑ j, (∑ m, γ m l * b m j) * d k (u j) = γ k l * s := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hb]
  have e3 := congrArg δ (hb k l)
  simp only [map_sum, h.mul, Finset.sum_add_distrib, apply_ite δ, map_zero] at e3
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2, ← e3]
  simp only [mul_comm (d k _)]
  ring

theorem J2_st [IsDomain B] (hu : Function.Surjective (aeval (R := L) u)) (hd : ∀ k, IsVerticalDerivation L (d k)) (h : IsHorizontalDerivation L δ)
    {s} (hs : s ∈ J2 hu fun k j => d k (u j)) : δ s ∈ J2 hu fun k j => d k (u j) := by
  by_cases s0 : s = 0
  · simp [s0]
  obtain ⟨Δ, q, -, h2, h3⟩ := h.lift hu
  intro c hc
  obtain ⟨f, hf, e⟩ := hs c hc
  have hf' : aeval u (Δ f) = 0 := by rw [h2, show aeval u f = 0 from hf, map_zero]
  have e1 : gr u (Δ f) = δ s • c + s • fun j => δ (c j) + ∑ k, c k * q k j := funext fun j => by
    simp only [h3, e, Pi.smul_apply, Pi.add_apply, smul_eq_mul, h.1.mul, mul_add, Finset.mul_sum, mul_assoc]
    ring
  rw [eq_sub_of_add_eq e1.symm]
  refine (dI hu).sub_mem ⟨_, hf', rfl⟩ (hs _ fun k => (mul_eq_zero.1 ?_).resolve_left s0)
  have e2 := (hd k).gr (u := u) (Δ f)
  simp only [e1, hf', map_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul (δ s * _), Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum, hc k, mul_zero, zero_add] at e2
  exact e2

theorem J3_st (hu : Function.Surjective (aeval (R := L) u)) (h : IsHorizontalDerivation L δ)
    {s} (hs : s ∈ (J3 L u).map (aeval (R := L) u)) : δ s ∈ (J3 L u).map (aeval (R := L) u) := by
  obtain ⟨Δ, q, h1, h2, h3⟩ := h.lift hu
  obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hu).1 hs
  rw [← h2]
  refine Ideal.mem_map_of_mem _ fun f hf e => ?_
  have k1 : ∀ f ∈ GeneratorRelationIdeal L u, Δ f ∈ GeneratorRelationIdeal L u := fun f hf => (h2 f).trans (by rw [show aeval u f = 0 from hf, map_zero])
  have k2 : ∀ f ∈ GeneratorRelationIdeal L u ^ 2, Δ f ∈ GeneratorRelationIdeal L u ^ 2 := fun f hf => by
    rw [pow_two] at hf ⊢
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [h1.mul]
    exact add_mem (Ideal.mul_mem_mul ha (k1 b hb)) (Ideal.mul_mem_mul hb (k1 a ha))
  have := sub_mem (k2 _ (hp f hf e)) (hp _ (k1 f hf) (funext fun j => by simp [h3, e]))
  rwa [h1.mul, add_sub_cancel_left, mul_comm] at this

omit [Fintype κ] in
theorem J3_mem (hu : Function.Surjective (aeval (R := L) u)) {p : MvPolynomial κ L} (hs : aeval u p ∈ (J3 L u).map (aeval (R := L) u)) : S3 u p := by
  obtain ⟨r, hr, e⟩ := (Ideal.mem_map_iff_of_surjective _ hu).1 hs
  intro f hf h
  have := add_mem (hr f hf h) (pow_two (GeneratorRelationIdeal L u) ▸ Ideal.mul_mem_mul (r := p - r) ((map_sub _ _ _).trans (sub_eq_zero.2 e.symm)) hf)
  rwa [← add_mul, add_sub_cancel] at this

end MumfordTateTateForms.LG.LevelRing.E
