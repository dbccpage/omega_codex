import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
open Matrix Module PadicInt ProP.Count

variable {l n a b c N : ℕ} [Fact l.Prime] {x y : Mat n ℤ_[l]} {X Y : Mat n (ZMod l)}

theorem map_eq_iff_of_ker {R : Type} [CommRing R] {f : ℤ_[l] →+* R} {q : ℤ_[l]} (h : RingHom.ker f = .span {q}) :
    x.map f = y.map f ↔ ∃ Z, x = y + q • Z := by
  simp only [← Matrix.ext_iff, map_apply, ← RingHom.sub_mem_ker_iff, h, Ideal.mem_span_singleton, Dvd.dvd,
    sub_eq_iff_eq_add', Classical.skolem]
  rfl

theorem map_toZModPow_eq_iff : x.map (toZModPow N) = y.map (toZModPow N) ↔ ∃ Z, x = y + (l : ℤ_[l]) ^ N • Z :=
  map_eq_iff_of_ker (ker_toZModPow N)

def residue : Mat n ℤ_[l] →+* Mat n (ZMod l) := (toZMod (p := l)).mapMatrix

theorem residue_eq_iff : residue x = residue y ↔ ∃ Z, x = y + (l : ℤ_[l]) • Z :=
  map_eq_iff_of_ker (ker_toZMod.trans maximalIdeal_eq_span_p)

@[simp] theorem residue_smul (q : ℤ_[l]) : residue (q • x) = toZMod q • residue x := by
  ext; simp [residue]

def HasLeadingDigit (c : ℕ) (x : Mat n ℤ_[l]) (X : Mat n (ZMod l)) : Prop :=
  ∃ Z, x = 1 + (l : ℤ_[l]) ^ c • Z ∧ residue Z = X

theorem exists_hasLeadingDigit : (∃ X, HasLeadingDigit c x X) ↔ x.map (toZModPow c) = 1 := by
  rw [← Matrix.map_one (toZModPow (p := l) c) (map_zero _) (map_one _), map_toZModPow_eq_iff]
  exact ⟨fun ⟨_, Z, h, _⟩ => ⟨Z, h⟩, fun ⟨Z, h⟩ => ⟨_, Z, h, rfl⟩⟩

theorem map_eq_one_of_le (h : x.map (toZModPow N) = 1) (le : c ≤ N) : x.map (toZModPow c) = 1 := by
  obtain ⟨_, Z, rfl, -⟩ := exists_hasLeadingDigit.2 h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact exists_hasLeadingDigit.1 ⟨_, _, by rw [pow_add, mul_smul], rfl⟩

theorem hasLeadingDigit_zero_iff_exists_succ : HasLeadingDigit c x 0 ↔ ∃ X, HasLeadingDigit (c + 1) x X := by
  refine ⟨fun ⟨Z, e, h⟩ => ?_, fun ⟨_, Z, e, _⟩ => ⟨(l : ℤ_[l]) • Z, by rwa [smul_smul, ← pow_succ], by simp⟩⟩
  obtain ⟨W, rfl⟩ := residue_eq_iff.1 (h.trans (map_zero residue).symm)
  exact ⟨_, W, by rwa [zero_add, smul_smul, ← pow_succ] at e, rfl⟩

namespace HasLeadingDigit

protected theorem one : HasLeadingDigit c (1 : Mat n ℤ_[l]) 0 := ⟨0, by simp⟩

theorem residue_eq (h : HasLeadingDigit c x X) (hc : c ≠ 0) : residue x = 1 := by
  obtain ⟨Z, rfl, -⟩ := h
  simp [hc]

protected theorem mul (h : HasLeadingDigit c x X) (k : HasLeadingDigit c y Y) (hc : c ≠ 0) :
    HasLeadingDigit c (x * y) (X + Y) := by
  have one := h.residue_eq hc
  obtain ⟨Z, e, rfl⟩ := h
  obtain ⟨W, rfl, rfl⟩ := k
  exact ⟨Z + x * W, by rw [smul_add, ← add_assoc, ← e, mul_add, mul_one, Matrix.mul_smul], by simp [one]⟩

protected theorem pow (h : HasLeadingDigit c x X) (hc : c ≠ 0) (k : ℕ) : HasLeadingDigit c (x ^ k) (k • X) := by
  induction k with
  | zero => simpa using HasLeadingDigit.one
  | succ k ih => simpa only [pow_succ, succ_nsmul] using ih.mul h hc

theorem pow_prime (h : HasLeadingDigit c x X) (hc : 2 ≤ c) : HasLeadingDigit (c + 1) (x ^ l) X := by
  obtain ⟨Z, rfl, rfl⟩ := h
  have binomial (q : ℤ_[l]) (k : ℕ) : ∃ W, (1 + q • Z) ^ k = 1 + (k * q) • Z + q ^ 2 • W := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨W, e⟩ := ih
      refine ⟨W + (k : ℤ_[l]) • (Z * Z) + q • (W * Z), ?_⟩
      rw [pow_succ, e]
      simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
      module
  obtain ⟨W, e⟩ := binomial (l ^ c) l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  exact ⟨Z + (l : ℤ_[l]) ^ (k + 1) • W, by rw [e]; module, by simp⟩

theorem pow_prime_pow (h : HasLeadingDigit c x X) (hc : 2 ≤ c) (k : ℕ) :
    HasLeadingDigit (c + k) (x ^ l ^ k) X := by
  induction k with
  | zero => simpa
  | succ k ih => simpa only [pow_succ l, pow_mul, add_assoc] using ih.pow_prime (by omega)

theorem commutator {z} (h : HasLeadingDigit a x X) (k : HasLeadingDigit b y Y) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : y * x * z = 1) : HasLeadingDigit (a + b) (x * y * z) (X * Y - Y * X) := by
  have one : residue z = 1 := by simpa [h.residue_eq ha, k.residue_eq hb] using congrArg residue e
  obtain ⟨Z, rfl, rfl⟩ := h
  obtain ⟨W, rfl, rfl⟩ := k
  refine ⟨(Z * W - W * Z) * z, ?_, by simp [one]⟩
  conv_rhs => rw [← e, ← Matrix.smul_mul, ← Matrix.add_mul]
  congr 1
  simp only [Matrix.mul_add, Matrix.add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

end HasLeadingDigit

variable {Γ I J : Type} [Group Γ] (ρ : Γ →* I → Mat n ℤ_[l]) (π : Γ →* J → Mat n ℤ_[l])

abbrev level (N : ℕ) : Subgroup Γ :=
  (((toZModPow (p := l) N).mapMatrix.toMonoidHom.compLeft J).comp π).ker

theorem mem_level {σ : Γ} : σ ∈ level π N ↔ ∀ k, (π σ k).map (toZModPow N) = 1 := funext_iff

theorem level_antitone : Antitone (level π) := fun _ _ le _ h =>
  (mem_level π).2 fun k => map_eq_one_of_le ((mem_level π).1 h k) le

def leadingTerms (H : Subgroup Γ) (c : ℕ) [NeZero c] : Submodule (ZMod l) (I → Mat n (ZMod l)) where
  carrier := {X | ∃ σ ∈ H, ∀ i, HasLeadingDigit c (ρ σ i) (X i)}
  zero_mem' := ⟨1, one_mem _, fun _ => map_one ρ ▸ .one⟩
  add_mem' := fun ⟨σ, hσ, h⟩ ⟨τ, hτ, k⟩ =>
    ⟨σ * τ, mul_mem hσ hτ, fun i => map_mul ρ σ τ ▸ (h i).mul (k i) NeZero.out⟩
  smul_mem' := fun q X ⟨σ, hσ, h⟩ => ⟨σ ^ q.val, pow_mem hσ _, fun i => by
    simpa [← Nat.cast_smul_eq_nsmul (ZMod l), -nsmul_eq_mul] using (h i).pow NeZero.out q.val⟩

theorem leadingTerms_mono {H H' : Subgroup Γ} [NeZero a] [NeZero b] (hH : H ≤ H') (ha : 2 ≤ a) (le : a ≤ b) :
    leadingTerms ρ H a ≤ leadingTerms ρ H' b := fun X ⟨σ, hσ, h⟩ => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨σ ^ l ^ k, pow_mem (hH hσ) _, fun i => map_pow ρ σ _ ▸ (h i).pow_prime_pow ha k⟩

variable {ρ} in
theorem bracket_mem {H : Subgroup Γ} [H.Normal] [NeZero a] [NeZero b] {X Y} (hX : X ∈ leadingTerms ρ ⊤ a)
    (hY : Y ∈ leadingTerms ρ H b) : X * Y - Y * X ∈ leadingTerms ρ H (a + b) := by
  obtain ⟨σ, -, h⟩ := hX
  obtain ⟨τ, hτ, k⟩ := hY
  refine ⟨σ * τ * (τ * σ)⁻¹, ?_, fun i => ?_⟩
  · simpa [mul_assoc] using mul_mem (Subgroup.Normal.conj_mem ‹_› τ hτ σ) (inv_mem hτ)
  rw [map_mul, map_mul]
  refine (h i).commutator (k i) NeZero.out NeZero.out ?_
  simp only [← Pi.mul_apply, ← map_mul, mul_inv_cancel, map_one, Pi.one_apply]

section dimension
variable {U W : Type} [AddCommGroup U] [Module (ZMod l) U] [Module.Finite (ZMod l) U] [AddCommGroup W]
  [Module (ZMod l) W] [Module.Finite (ZMod l) W]

theorem finrank_relation (P : Submodule (ZMod l) (U × W)) : finrank (ZMod l) P =
    finrank (ZMod l) (P.map (.snd _ U W)) + finrank (ZMod l) (P.comap (.inl _ U W)) := by
  rw [← ((LinearMap.snd _ U W).domRestrict P).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq, ((P.comap _).equivMapOfInjective (.inl _ U W)
    LinearMap.inl_injective).finrank_eq, Submodule.map_comap_eq, LinearMap.ker_domRestrict,
    Submodule.map_comap_subtype, LinearMap.range_inl, inf_comm]

theorem finrank_le_of_relation {P Q : Submodule (ZMod l) (U × W)} (h : ∀ u, (u, 0) ∈ P → ∃ w, (u, w) ∈ Q)
    (k : ∀ z ∈ P, (0, z.2) ∈ Q) : finrank (ZMod l) P ≤ finrank (ZMod l) Q := by
  rw [← (LinearEquiv.prodComm _ U W).finrank_map_eq Q, finrank_relation, finrank_relation, add_comm]
  refine add_le_add (Submodule.finrank_mono fun u hu => ?_) (Submodule.finrank_mono ?_)
  · exact (h u hu).elim fun w hw => ⟨_, ⟨_, hw, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, k z hz, rfl⟩

def jointTerms (f : U →ₗ[ZMod l] I → Mat n (ZMod l)) (c a : ℕ) [NeZero c] [NeZero a] :
    Submodule (ZMod l) (U × (J → Mat n (ZMod l))) where
  carrier := {z | ∃ σ, (∀ i, HasLeadingDigit c (ρ σ i) (f z.1 i)) ∧ ∀ k, HasLeadingDigit a (π σ k) (z.2 k)}
  zero_mem' := ⟨1, by simp [HasLeadingDigit.one]⟩
  add_mem' := fun ⟨σ, h, h'⟩ ⟨τ, k, k'⟩ => ⟨σ * τ, fun i => by simpa using (h i).mul (k i) NeZero.out,
    fun i => by simpa using (h' i).mul (k' i) NeZero.out⟩
  smul_mem' := fun q X ⟨σ, h, h'⟩ => ⟨σ ^ q.val,
    fun i => by simpa [← Nat.cast_smul_eq_nsmul (ZMod l), -nsmul_eq_mul] using (h i).pow NeZero.out q.val,
    fun i => by simpa [← Nat.cast_smul_eq_nsmul (ZMod l), -nsmul_eq_mul] using (h' i).pow NeZero.out q.val⟩

theorem finrank_le_of_disjoint [Finite J] [NeZero c] (hπ : ∀ σ, σ ∈ level π 2) (hc : 2 ≤ c)
    (f : U →ₗ[ZMod l] I → Mat n (ZMod l)) (hf : ∀ u, f u ∈ leadingTerms ρ ⊤ c)
    (disjoint : ∀ u, f u ∈ leadingTerms ρ (level π N) c → u = 0) : finrank (ZMod l) U ≤ Nat.card J * n ^ 2 := by
  have := Fintype.ofFinite J
  have le (a) : finrank (ZMod l) U ≤ finrank (ZMod l) (jointTerms ρ π f c (a + 2)) := by
    induction a with
    | zero =>
      refine LinearMap.finrank_le_finrank_of_surjective (f := (LinearMap.fst _ _ _).domRestrict _) fun u => ?_
      obtain ⟨σ, -, h⟩ := hf u
      choose w hw using fun k => exists_hasLeadingDigit.2 ((mem_level π).1 (hπ σ) k)
      exact ⟨⟨(u, w), σ, h, hw⟩, rfl⟩
    | succ a ih =>
      refine ih.trans (finrank_le_of_relation (fun u ⟨σ, h, h'⟩ => ?_) fun z ⟨σ, h, h'⟩ => ?_)
      · choose w hw using fun k => hasLeadingDigit_zero_iff_exists_succ.1 (h' k)
        exact ⟨w, σ, h, hw⟩
      · exact ⟨σ ^ l, fun i => by simpa using hasLeadingDigit_zero_iff_exists_succ.2 ⟨_, (h i).pow_prime hc⟩,
          fun k => by simpa using (h' k).pow_prime (by omega)⟩
  have bot : (jointTerms ρ π f c (N + 2)).comap (.inl _ _ _) = ⊥ :=
    eq_bot_iff.2 fun u ⟨σ, h, h'⟩ => disjoint u ⟨σ, level_antitone π (N.le_add_right 2)
      ((mem_level π).2 fun k => exists_hasLeadingDigit.1 ⟨_, h' k⟩), h⟩
  refine (le N).trans ?_
  rw [finrank_relation, bot, finrank_bot, add_zero]
  exact (Submodule.finrank_le _).trans (by simp [finrank_pi_fintype, finrank_matrix, sq])

end dimension

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Partners
