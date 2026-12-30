import Gln.ArtinConjecture.GaloisFields.Statements.InducedRepresentation.FieldAndCharacters
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.DihedralCharacterConstruction


lemma mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _

lemma Gal_sup (k k' : Fld) : Gal (k ⊔ k') = Gal k ⊓ Gal k' := IntermediateField.fixingSubgroup_sup

lemma mem_Gal_sqrtF {a : ℚ} {g : AbsGaloisRat} : g ∈ Gal (ArtinGalois.Data.sqrtF a) ↔ g (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
  constructor
  · intro h; exact mem_Gal.1 h _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  · intro h
    refine mem_Gal.2 fun x hx => ?_
    have hx' : x ∈ IntermediateField.adjoin ℚ {ArtinGalois.Data.sq a} := hx
    refine IntermediateField.adjoin_induction (F := ℚ) (s := {ArtinGalois.Data.sq a}) (p := fun x _ => g x = x)
      ?_ ?_ ?_ ?_ ?_ hx'
    · rintro y rfl; exact h
    · intro r; exact g.commutes r
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx]
    · intro x y _ _ hx hy; simp [hx, hy]

lemma sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

lemma cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {a : ℚ} :
    (0 < a → c (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a) ∧ (a < 0 → c (ArtinGalois.Data.sq a) = - ArtinGalois.Data.sq a) := by
  obtain ⟨φ, hφ⟩ := hc
  have h2 : φ (ArtinGalois.Data.sq a) ^ 2 = (a : ℂ) := by rw [← map_pow, sq_sq]; simp
  have hre : (φ (ArtinGalois.Data.sq a)).re * (φ (ArtinGalois.Data.sq a)).re - (φ (ArtinGalois.Data.sq a)).im * (φ (ArtinGalois.Data.sq a)).im = a := by
    have := congrArg Complex.re h2; simpa [pow_two] using this
  have him : (φ (ArtinGalois.Data.sq a)).re * (φ (ArtinGalois.Data.sq a)).im + (φ (ArtinGalois.Data.sq a)).im * (φ (ArtinGalois.Data.sq a)).re = 0 := by
    have := congrArg Complex.im h2; simpa [pow_two] using this
  have hxy : (φ (ArtinGalois.Data.sq a)).re = 0 ∨ (φ (ArtinGalois.Data.sq a)).im = 0 := by
    have : (φ (ArtinGalois.Data.sq a)).re * (φ (ArtinGalois.Data.sq a)).im = 0 := by linarith
    exact mul_eq_zero.1 this
  constructor
  · intro hpos
    apply φ.injective
    rw [hφ]
    rcases hxy with h | h
    · exfalso; rw [h] at hre; have : (0:ℝ) < a := by exact_mod_cast hpos
      nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq a)).im]
    · apply Complex.ext <;> simp [h]
  · intro hneg
    apply φ.injective
    rw [hφ, map_neg]
    rcases hxy with h | h
    · apply Complex.ext <;> simp [h]
    · exfalso; rw [h] at hre; have : (a:ℝ) < 0 := by exact_mod_cast hneg
      nlinarith [mul_self_nonneg (φ (ArtinGalois.Data.sq a)).re]

lemma cc_sq_cc {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  show φ (c (c z)) = φ z
  rw [hφ, hφ]; simp


section
variable {d1 : ArtinGalois.Data.I1} (d2 : ArtinGalois.Data.I2 d1)

lemma pos_q (d2 : ArtinGalois.Data.I2 d1) : (0 : ℚ) < d2.q1 ∧ (0 : ℚ) < d2.q2 ∧ (0 : ℚ) < d2.l1 ∧ (0 : ℚ) < d2.l2 := by
  obtain ⟨a, b, c, d⟩ := d2.prime
  exact ⟨by exact_mod_cast a.pos, by exact_mod_cast b.pos, by exact_mod_cast c.pos, by exact_mod_cast d.pos⟩

lemma complexConj_mem_gal_kp {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal d2.kp := by
  obtain ⟨a, b, e, f⟩ := pos_q d2
  unfold ArtinGalois.Data.I2.kp
  rw [Gal_sup, Subgroup.mem_inf, mem_Gal_sqrtF, mem_Gal_sqrtF]
  exact ⟨(cc_sq hc).1 (by positivity), (cc_sq hc).1 (by positivity)⟩

lemma cc_l1 {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) :=
  (cc_sq hc).1 (pos_q d2).2.2.1

lemma cc_omega {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : d2.ω c = 1 := by
  unfold ArtinGalois.Data.I2.ω ArtinGalois.Data.quad; rw [if_pos (cc_l1 d2 hc)]

lemma omega_one : d2.ω 1 = 1 := by
  unfold ArtinGalois.Data.I2.ω ArtinGalois.Data.quad; rw [if_pos (by rfl)]

lemma cc_mul_k {c c' : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hc' : RegularReciprocity.St.IsComplexConjugationElement c') : c' * c ∈ Gal d2.k := by
  obtain ⟨a, b, e, f⟩ := pos_q d2
  unfold ArtinGalois.Data.I2.k ArtinGalois.Data.I2.E
  rw [Gal_sup, Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, mem_Gal_sqrtF, mem_Gal_sqrtF, mem_Gal_sqrtF]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show c' (c _) = _
    rw [(cc_sq hc).2 (by linarith), map_neg, (cc_sq hc').2 (by linarith), neg_neg]
  · show c' (c _) = _
    rw [(cc_sq hc).2 (by linarith), map_neg, (cc_sq hc').2 (by linarith), neg_neg]
  · show c' (c _) = _
    rw [(cc_sq hc).1 (by positivity), (cc_sq hc').1 (by positivity)]

lemma cc_conj_k {c g : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (hg : g ∈ Gal d2.k) : c * g * c ∈ Gal d2.k := by
  obtain ⟨a, b, e, f⟩ := pos_q d2
  unfold ArtinGalois.Data.I2.k ArtinGalois.Data.I2.E at hg ⊢
  rw [Gal_sup, Gal_sup, Subgroup.mem_inf, Subgroup.mem_inf, mem_Gal_sqrtF, mem_Gal_sqrtF, mem_Gal_sqrtF] at hg ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show c (g (c _)) = _
    rw [(cc_sq hc).2 (by linarith), map_neg, h1, map_neg, (cc_sq hc).2 (by linarith), neg_neg]
  · show c (g (c _)) = _
    rw [(cc_sq hc).2 (by linarith), map_neg, h2, map_neg, (cc_sq hc).2 (by linarith), neg_neg]
  · show c (g (c _)) = _
    rw [(cc_sq hc).1 (by positivity), h3, (cc_sq hc).1 (by positivity)]

variable {p : ℕ} [Fact p.Prime] {cy : AbsGaloisRat → ZMod p}

lemma twistedCocycle_one₂ (hco : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, cy (a * b) = cy a + (d2.ω a : ZMod p) * cy b) :
    cy 1 = 0 := by
  have := hco 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, omega_one] at this
  simpa using this

lemma twistedCocycle_complexConj (hp : p ≠ 2)
    (hco : ∀ a ∈ Gal d2.kp, ∀ b ∈ Gal d2.kp, cy (a * b) = cy a + (d2.ω a : ZMod p) * cy b)
    {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : cy c = 0 := by
  have h := hco c (complexConj_mem_gal_kp d2 hc) c (complexConj_mem_gal_kp d2 hc)
  rw [cc_sq_cc hc, twistedCocycle_one₂ d2 hco, cc_omega d2 hc] at h
  have h2 : (2 : ZMod p) * cy c = 0 := by rw [h]; push_cast; ring
  have : (2 : ZMod p) ≠ 0 := by
    intro e
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast e
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
  exact (mul_eq_zero.1 h2).resolve_left this
end

end ArtinGaloisProofs.DihedralCharacterConstruction
