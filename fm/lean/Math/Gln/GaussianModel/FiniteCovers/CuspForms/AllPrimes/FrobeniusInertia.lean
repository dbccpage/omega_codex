import Gln.GaussianModel.Foundations.Hecke.Frobenius
import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace FiniteCoverTheory.Forms.AllPrimesCuspForms
open NumberField Finset Module
open scoped Classical Pointwise

variable {F E L : Type} [Field F] [Field E] [Field L] [Algebra F L] {Q : Ideal (𝓞 L)} {m n : ℕ} {g h : Gal(L/F)}

def IsFrob (Q : Ideal (𝓞 L)) (n : ℕ) (g : Gal(L/F)) : Prop := ∀ x, g • x - x ^ n ∈ Q

theorem isFrob_one : IsFrob Q 1 (1 : Gal(L/F)) := by simp [IsFrob]

theorem IsFrob.mul_iff (k : IsFrob Q n h) : IsFrob Q (m * n) (g * h) ↔ IsFrob Q m g := by
  simp only [IsFrob, ← Ideal.Quotient.eq, map_pow] at k ⊢
  exact ((MulAction.surjective h).forall.trans (by simp only [k, mul_smul, pow_mul'])).symm

theorem IsFrob.pow (h : IsFrob Q n g) : ∀ k, IsFrob Q (n ^ k) (g ^ k)
  | 0 => isFrob_one
  | k + 1 => by rw [pow_succ, pow_succ, h.mul_iff]; exact h.pow k

theorem isFrob_conj : IsFrob (h • Q) n (h * g * h⁻¹) ↔ IsFrob Q n g := (MulAction.surjective h).forall.trans <| by
  simp only [IsFrob, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, mul_smul, inv_smul_smul, smul_pow']

theorem restrict_smul [Algebra F E] [Algebra E L] [IsScalarTower F E L] [Normal F E] (x : 𝓞 E) :
    algebraMap _ (𝓞 L) (AlgEquiv.restrictNormalHom E g • x) = g • algebraMap _ _ x := RingOfIntegers.ext (g.restrictNormal_commutes E x)

theorem IsFrob.restrict (E : Type) [Field E] [Algebra F E] [Algebra E L] [IsScalarTower F E L] [Normal F E] (h : IsFrob Q n g) :
    IsFrob (Q.under (𝓞 E)) n (AlgEquiv.restrictNormalHom E g) := fun x => by simpa [restrict_smul] using h (algebraMap _ _ x)

theorem IsFrob.dvd {q f k : ℕ} [NumberField F] (p : Ideal (𝓞 F)) [p.IsMaximal] [Q.LiesOver p] (l : 1 < q) (c : q ^ f = p.absNorm) (h : IsFrob Q (q ^ k) g) : f ∣ k := by
  have e : ∀ x : 𝓞 F ⧸ p, x = x ^ q ^ k := Ideal.Quotient.mk_surjective.forall.2 fun x => by
    rw [← map_pow, Ideal.Quotient.eq, Q.mem_of_liesOver p]
    simpa [show g • algebraMap _ (𝓞 L) x = algebraMap _ _ x from RingOfIntegers.ext (g.commutes x)] using h (algebraMap _ _ x)
  let := Ideal.Quotient.field p
  let := Fintype.ofFinite (𝓞 F ⧸ p)
  have d := (FiniteField.forall_pow_eq_one_iff (𝓞 F ⧸ p) (q ^ k - 1)).1 fun x =>
    mul_eq_right.1 ((pow_sub_one_mul (pow_pos l.pos k).ne' x).trans (Units.ext (e x).symm))
  rw [← Nat.card_eq_fintype_card, show Nat.card (𝓞 F ⧸ p) = _ from c.symm, ← Nat.gcd_eq_left_iff_dvd, Nat.pow_sub_one_gcd_pow_sub_one] at d
  exact Nat.gcd_eq_left_iff_dvd.1 (Nat.pow_right_injective l (Nat.sub_one_cancel (pow_pos l.pos _) (pow_pos l.pos _) d))

variable [NumberField F] [NumberField E] [NumberField L] (p : Ideal (𝓞 F)) [p.IsMaximal]

variable (F) in
def frobeniusPowerElements (Q : Ideal (𝓞 L)) (n : ℕ) : Finset Gal(L/F) := {g | IsFrob Q n g}

@[simp] theorem mem_frobs : g ∈ frobeniusPowerElements F Q n ↔ IsFrob Q n g := by simp [frobeniusPowerElements]

theorem IsFrob.sum {M : Type} [AddCommMonoid M] (k : IsFrob Q n h) (m) (φ : Gal(L/F) → M) : ∑ g ∈ frobeniusPowerElements F Q m, φ (g * h) = ∑ g ∈ frobeniusPowerElements F Q (m * n), φ g :=
  sum_equiv (.mulRight h) (by simp [k.mul_iff]) fun _ _ => rfl

theorem IsFrob.card (k : IsFrob Q n h) : #(frobeniusPowerElements F Q n) = #(frobeniusPowerElements F Q 1) := by simpa only [one_mul, card_eq_sum_ones] using (k.sum 1 fun _ => 1).symm

section
variable [IsGalois F L] (Q) [Q.IsPrime] [Q.LiesOver p]

theorem exists_frob : ∃ g : Gal(L/F), IsFrob Q p.absNorm g := have := Ideal.IsMaximal.of_liesOver_isMaximal Q p; Q.over_def p ▸ GaussianFoundations.HeckeCharacters₂.exists_frob F Q

theorem card_frobeniusPowerElements (k) : #(frobeniusPowerElements F Q (p.absNorm ^ k)) = Q.ramificationIdx (𝓞 F) := by
  obtain ⟨g, h⟩ := exists_frob Q p
  have := Ideal.IsMaximal.of_liesOver_isMaximal Q p
  rw [(h.pow k).card, ← h.card, ← GaussianFoundations.HeckeCharacters₂.card_frob, Q.over_def p]; rfl

theorem sum_card_frobeniusPowerElements (k) : ∑ Q : p.primesOver (𝓞 L), Q.1.inertiaDeg (𝓞 F) * #(frobeniusPowerElements F Q.1 (p.absNorm ^ k)) = Nat.card Gal(L/F) := by
  rw [← Ideal.sum_ramification_inertia_eq_card p (𝓞 L)]; exact sum_congr rfl fun Q _ => by rw [card_frobeniusPowerElements, mul_comm]

omit [p.IsMaximal] in
include p in
theorem sum_frobeniusPowerElements_eq (R : Ideal (𝓞 L)) [R.IsPrime] [R.LiesOver p] {φ : Gal(L/F) → ℂ} (c : ∀ g h, φ (h * g * h⁻¹) = φ g) :
    ∑ g ∈ frobeniusPowerElements F Q n, φ g = ∑ g ∈ frobeniusPowerElements F R n, φ g := by
  obtain ⟨h, rfl⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p Q R Gal(L/F)
  exact sum_equiv (MulAut.conj h).toEquiv (by simp [isFrob_conj]) fun g _ => (c g h).symm

end

theorem sum_card_tower [Algebra F E] [Algebra E L] [IsScalarTower F E L] [IsGalois E L] (k) :
    ∑ Q : p.primesOver (𝓞 L), Q.1.inertiaDeg (𝓞 F) * #(frobeniusPowerElements E Q.1 (p.absNorm ^ k)) =
      (∑ u : p.primesOver (𝓞 E) with u.1.inertiaDeg (𝓞 F) ∣ k, u.1.inertiaDeg (𝓞 F)) * Nat.card Gal(L/E) := by
  rw [sum_mul, sum_filter, ← sum_fiberwise univ fun Q : p.primesOver (𝓞 L) => Ideal.primesOver.mk p (Q.1.under (𝓞 E))]
  refine sum_congr rfl fun u _ => ?_
  trans ∑ Q : u.1.primesOver (𝓞 L), u.1.inertiaDeg (𝓞 F) * (Q.1.inertiaDeg (𝓞 E) * #(frobeniusPowerElements E Q.1 (p.absNorm ^ k)))
  · symm
    exact sum_bij (fun Q _ => ⟨Q.1, Q.2.1, .trans _ u.1 _⟩) (fun Q _ => mem_filter.2 ⟨mem_univ _, Subtype.ext Q.2.2.1.symm⟩) (fun _ _ _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun Q m => ⟨⟨Q.1, Q.2.1, ⟨congr($((mem_filter.1 m).2.symm).1)⟩⟩, mem_univ _, rfl⟩) fun Q _ => by rw [← mul_assoc, ← Ideal.inertiaDeg_tower]
  have e := Ideal.absNorm_pow_inertiaDeg p u.1
  split_ifs with d
  · obtain ⟨j, rfl⟩ := d; rw [← mul_sum, pow_mul, e, sum_card_frobeniusPowerElements]
  refine sum_eq_zero fun Q _ => ?_
  rw [eq_empty_of_forall_notMem fun g m => d ((mem_frobs.1 m).dvd (Q := Q.1) u.1 (GaussianFoundations.HeckeCharacters₂.isPrimePow_absNorm ⟨p, inferInstance, NeZero.ne p⟩).one_lt e)]; rfl

omit [NumberField E] in
theorem card_frobeniusPowerElements_fixed (H : Subgroup Gal(L/F)) : #(frobeniusPowerElements (IntermediateField.fixedField H) Q n) = #{g ∈ frobeniusPowerElements F Q n | g ∈ H} :=
  card_bij (fun g _ => g.restrictScalars F) (fun g m => mem_filter.2 ⟨mem_frobs.2 (mem_frobs.1 m :), (IntermediateField.fixingSubgroup_fixedField H).le g.commutes⟩)
    (fun _ _ _ _ e => AlgEquiv.restrictScalars_injective F e)
    fun g m => ⟨⟨g.toEquiv, map_mul g, map_add g, fun x => x.2 ⟨g, (mem_filter.1 m).2⟩⟩, mem_frobs.2 (mem_frobs.1 (mem_filter.1 m).1 :), rfl⟩

end FiniteCoverTheory.Forms.AllPrimesCuspForms
