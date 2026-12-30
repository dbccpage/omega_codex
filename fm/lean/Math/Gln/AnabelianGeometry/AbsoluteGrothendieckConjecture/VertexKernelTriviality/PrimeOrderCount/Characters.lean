import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.PrimeOrderCount.Orbits

namespace AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {p : ℕ} [Fact p.Prime]

def charactersTrivialOn₂ (p : ℕ) (O V : Subgroup F) : Subgroup (V →* Multiplicative (ZMod p)) where
  carrier := {χ | IsLocallyConstant χ ∧ ∀ d : V, (d : F) ∈ O → χ d = 1}
  one_mem' := ⟨IsLocallyConstant.const 1, fun _ _ => rfl⟩
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, fun d hd => by
    rw [MonoidHom.mul_apply, ha.2 d hd, hb.2 d hd, one_mul]⟩
  inv_mem' := fun ha => ⟨ha.1.inv, fun d hd => by rw [MonoidHom.inv_apply, ha.2 d hd, inv_one]⟩

theorem rank_iff_card_charactersTrivialOn {O V : Subgroup F} {m : ℕ} : HasCharacterRank p O V m ↔ Nat.card (charactersTrivialOn₂ p O V) = p ^ m := Iff.rfl

theorem pow_prime_inj_multiplicative_zmod {l : ℕ} (hl : l.Prime) (hp : l ≠ p) {x y : Multiplicative (ZMod p)} (h : x ^ l = y ^ l) : x = y :=
  (Nat.Coprime.pow_left_bijective (G := Multiplicative (ZMod p)) (n := l) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact (Nat.coprime_primes Fact.out hl).2 hp.symm)).1 h

theorem exists_injective_charactersTrivialOn {l : ℕ} (hl : l.Prime) (hp : l ≠ p) {O V W : Subgroup F} (h : V ≤ W) (hw : ∀ w ∈ W, w ^ l ∈ V) :
    ∃ f : charactersTrivialOn₂ p O W → charactersTrivialOn₂ p O V, Function.Injective f := by
  refine ⟨fun χ => ⟨χ.1.comp (Subgroup.inclusion h), χ.2.1.comp_continuous (continuous_inclusion h),
    fun d hd => χ.2.2 (Subgroup.inclusion h d) hd⟩, fun χ ψ e => Subtype.ext (MonoidHom.ext fun w => ?_)⟩
  refine pow_prime_inj_multiplicative_zmod hl hp ?_
  rw [← map_pow, ← map_pow]
  exact DFunLike.congr_fun (congrArg Subtype.val e) ⟨w ^ l, hw w w.2⟩

theorem finite_charactersTrivialOn_of_rank {O V : Subgroup F} {m : ℕ} (h : HasCharacterRank p O V m) : Finite (charactersTrivialOn₂ p O V) :=
  Nat.finite_of_card_ne_zero (by rw [rank_iff_card_charactersTrivialOn.1 h]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem exists_rank_of_pow_mem {l : ℕ} (hl : l.Prime) (hp : l ≠ p) {O V W : Subgroup F} (h : V ≤ W) (hw : ∀ w ∈ W, w ^ l ∈ V)
    {m : ℕ} (hV : HasCharacterRank p O V m) : ∃ k : ℕ, HasCharacterRank p O W k := by
  obtain ⟨f, hf⟩ := exists_injective_charactersTrivialOn (O := O) hl hp h hw
  have := finite_charactersTrivialOn_of_rank hV
  have : Finite (charactersTrivialOn₂ p O W) := Finite.of_injective f hf
  refine (IsPGroup.iff_card (G := charactersTrivialOn₂ p O W)).1 fun χ => ⟨1, Subtype.ext (MonoidHom.ext fun w => ?_)⟩
  show χ.1 w ^ p ^ 1 = 1
  rw [pow_one]
  have := pow_card_eq_one' (x := χ.1 w)
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this

theorem rank_of_central_mod_extension {l : ℕ} (hl : l.Prime) (hp : l ≠ p) {O V W Z : Subgroup F} (h : V ≤ W) (hw : ∀ w ∈ W, w ^ l ∈ V)
    (hO : O ≤ V) (hZ : ∀ k ∈ Z, k ^ l ∈ O ∧ ∀ d ∈ V, k * d * k⁻¹ * d⁻¹ ∈ O) (hW : ∀ w ∈ W, ∃ k ∈ Z, w * k⁻¹ ∈ V)
    {m : ℕ} (hV : HasCharacterRank p O V m) : HasCharacterRank p O W m := by
  obtain ⟨f, hf⟩ := exists_injective_charactersTrivialOn (O := O) hl hp h hw
  have := finite_charactersTrivialOn_of_rank hV
  have : Finite (charactersTrivialOn₂ p O W) := Finite.of_injective f hf
  let t : W → V := fun w => ⟨w ^ l, hw w w.2⟩
  have tc : Continuous t := Continuous.subtype_mk (continuous_subtype_val.pow l) _
  have sw : ∀ χ : charactersTrivialOn₂ p O V, ∀ k ∈ Z, ∀ x : V, ∃ y : V, k * x = y * k ∧ χ.1 y = χ.1 x := fun χ k hk x => by
    have ho := (hZ k hk).2 x x.2
    refine ⟨⟨_, hO ho⟩ * x, by simp, ?_⟩
    rw [map_mul, χ.2.2 _ ho, one_mul]
  have pw : ∀ χ : charactersTrivialOn₂ p O V, ∀ k ∈ Z, ∀ (v : V) (n : ℕ), ∃ x : V, ((v : F) * k) ^ n = x * k ^ n ∧
      χ.1 x = χ.1 v ^ n := fun χ k hk v n => by
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨x, e1, e2⟩ := ih
      obtain ⟨y, e3, e4⟩ := sw χ k hk x
      refine ⟨v * y, ?_, by rw [map_mul, e4, e2, pow_succ']⟩
      rw [pow_succ', e1, pow_succ', Subgroup.coe_mul, mul_assoc, ← mul_assoc k, e3]
      simp only [mul_assoc]
  have key : ∀ χ : charactersTrivialOn₂ p O V, ∀ k ∈ Z, ∀ (v : V) (w : W), (w : F) = v * k → χ.1 (t w) = χ.1 v ^ l :=
    fun χ k hk v w e => by
      obtain ⟨x, e1, e2⟩ := pw χ k hk v l
      have e3 : t w = x * ⟨k ^ l, hO (hZ k hk).1⟩ := Subtype.ext (by
        show (w : F) ^ l = x * k ^ l
        rw [e, e1])
      rw [e3, map_mul, χ.2.2 ⟨k ^ l, hO (hZ k hk).1⟩ (hZ k hk).1, mul_one, e2]
  have hmul : ∀ (χ : charactersTrivialOn₂ p O V) (w w' : W), χ.1 (t (w * w')) = χ.1 (t w) * χ.1 (t w') := fun χ w w' => by
    obtain ⟨k, hk, a⟩ := hW w w.2
    obtain ⟨k', hk', a'⟩ := hW w' w'.2
    obtain ⟨y, e3, e4⟩ := sw χ k hk ⟨_, a'⟩
    rw [key χ k hk ⟨_, a⟩ w (by simp), key χ k' hk' ⟨_, a'⟩ w' (by simp),
      key χ (k * k') (Z.mul_mem hk hk') (⟨_, a⟩ * y) (w * w') (by
        have e5 : (y : F) = k * (w' * k'⁻¹) * k⁻¹ := by rw [eq_mul_inv_iff_mul_eq]; exact e3.symm
        simp only [Subgroup.coe_mul, e5]
        group), map_mul, e4, mul_pow]
  let G : charactersTrivialOn₂ p O V → charactersTrivialOn₂ p O W := fun χ => ⟨MonoidHom.mk' (fun w => χ.1 (t w)) (hmul χ),
    χ.2.1.comp_continuous tc, fun d hd => χ.2.2 (t d) (O.pow_mem hd l)⟩
  have hG : Function.Injective G := fun χ ψ e => Subtype.ext (MonoidHom.ext fun v => by
    refine pow_prime_inj_multiplicative_zmod hl hp ?_
    rw [← map_pow, ← map_pow]
    exact DFunLike.congr_fun (congrArg Subtype.val e) ⟨v, h v.2⟩)
  rw [rank_iff_card_charactersTrivialOn, ← rank_iff_card_charactersTrivialOn.1 hV]
  exact le_antisymm (Nat.card_le_card_of_injective f hf) (Nat.card_le_card_of_injective G hG)

theorem character_rank_unique {O V : Subgroup F} {m k : ℕ} (h : HasCharacterRank p O V m) (h' : HasCharacterRank p O V k) : m = k :=
  Nat.pow_right_injective (Fact.out : p.Prime).two_le ((rank_iff_card_charactersTrivialOn.1 h).symm.trans (rank_iff_card_charactersTrivialOn.1 h'))

theorem exists_conj_representatives_of_le {S : Set (Subgroup F)} {M U : Subgroup F} (h : M ≤ U) {J : Set (Subgroup F)} (hJ : J.Finite)
    (hc : ∀ W ∈ S, ∃ X ∈ J, X ∈ S ∧ ∃ u ∈ M, W = cj u X) : ∃ (a : ℕ) (V : Fin a → Subgroup F), IsConjugacyRepresentatives S U V := by
  have : Finite (J ∩ S : Set _) := (hJ.inter_of_left _).to_subtype
  have : Finite (Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S)) := by
    refine Finite.of_surjective (fun t : (J ∩ S : Set _) => (Quotient.mk _ ⟨t.1, t.2.2⟩ :
      Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S))) fun q => ?_
    induction q using Quotient.inductionOn with
    | h W =>
      obtain ⟨X, t1, t2, u, hu, e⟩ := hc W.1 W.2
      exact ⟨⟨X, t1, t2⟩, Quotient.sound ⟨u, h hu, e⟩⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S))
  refine ⟨a, fun i => (e.symm i).out.1, fun i => (e.symm i).out.2, fun W hW => ⟨e (Quotient.mk _ ⟨W, hW⟩), ?_,
    fun j hj => ?_⟩⟩
  · show (ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S).r (e.symm _).out ⟨W, hW⟩
    rw [e.symm_apply_apply]
    exact Quotient.mk_out (s := ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S) ⟨W, hW⟩
  · rw [← Quotient.sound (s := ClS cj cj_one_eq_self cj_mul_eq_cj_cj U S) (a := (e.symm j).out) (b := ⟨W, hW⟩) hj,
      Quotient.out_eq, e.apply_symm_apply]

end
end AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
