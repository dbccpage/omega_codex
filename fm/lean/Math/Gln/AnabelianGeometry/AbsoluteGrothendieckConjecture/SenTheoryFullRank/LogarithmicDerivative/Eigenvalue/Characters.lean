import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FreeDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.Main

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def latticeQuotientRep (m M : ℕ) (κ : Fin S.h → Fin (p ^ M)) : padicRationalSpace p S.h :=
  ((p : ℚ_[p]) ^ (m + M))⁻¹ • latticeModPowRep S.h M κ

theorem latticeQuotientRep_mem (m M : ℕ) (κ : Fin S.h → Fin (p ^ M)) :
    latticeQuotientRep S m M κ ∈ S.lat (m + M) :=
  lat_inv_smul S (natCast_vector_mem_lat_zero (S := S) _)

theorem latticeQuotientRep_surj (m M : ℕ) {c : padicRationalSpace p S.h} (hc : c ∈ S.lat (m + M)) :
    ∃ κ : Fin S.h → Fin (p ^ M), c - latticeQuotientRep S m M κ ∈ S.lat m := by
  obtain ⟨κ, d, hd, heq⟩ := exists_digits_latticeModPowRep_add_smul S M _ (lat_smul_pow S hc)
  refine ⟨κ, ?_⟩
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc' : c = latticeQuotientRep S m M κ + ((p : ℚ_[p]) ^ m)⁻¹ • d := by
    funext k
    have h1 := congrFun heq k
    simp only [latticeQuotientRep, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 ⊢
    have hpn : ((p : ℚ_[p]) ^ (m + M)) ≠ 0 := pow_ne_zero _ hp
    have hpn' : ((p : ℚ_[p]) ^ m) ≠ 0 := pow_ne_zero _ hp
    apply mul_left_cancel₀ hpn
    rw [h1, mul_add, ← mul_assoc, mul_inv_cancel₀ hpn, one_mul, ← mul_assoc, pow_add,
      mul_comm ((p : ℚ_[p]) ^ m) _, mul_inv_cancel_right₀ hpn']
  rw [hc', add_sub_cancel_left]
  exact lat_inv_smul S hd

abbrev latticeQuotientGroup (m M : ℕ) : Type :=
  S.lat (m + M) ⧸ (S.lat m).addSubgroupOf (S.lat (m + M))

theorem latticeQuotientRep_bij (m M : ℕ) :
    Function.Bijective (fun κ : Fin S.h → Fin (p ^ M) =>
      (QuotientAddGroup.mk ⟨latticeQuotientRep S m M κ, latticeQuotientRep_mem S m M κ⟩ : latticeQuotientGroup S m M)) := by
  constructor
  · intro κ κ' h
    simp only at h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
    apply latticeModPowRep_inj S m M
    have e : ((p : ℚ_[p]) ^ (m + M))⁻¹ • latticeModPowRep S.h M κ - ((p : ℚ_[p]) ^ (m + M))⁻¹ •
        latticeModPowRep S.h M κ' = -(((-⟨latticeQuotientRep S m M κ, latticeQuotientRep_mem S m M κ⟩ +
          ⟨latticeQuotientRep S m M κ', latticeQuotientRep_mem S m M κ'⟩ : S.lat (m + M))) : padicRationalSpace p S.h) := by
      simp only [latticeQuotientRep, AddSubgroup.coe_add, AddSubgroup.coe_neg]
      abel
    rw [e]
    exact neg_mem h
  · intro q
    obtain ⟨⟨c, hc⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨κ, hκ⟩ := latticeQuotientRep_surj S m M hc
    refine ⟨κ, ?_⟩
    simp only
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simpa [neg_add_eq_sub] using hκ

theorem card_latticeQuotientGroup (m M : ℕ) : Nat.card (latticeQuotientGroup S m M) = p ^ (S.h * M) := by
  rw [← Nat.card_eq_of_bijective _ (latticeQuotientRep_bij S m M), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

theorem finite_latticeQuotientGroup (m M : ℕ) : Finite (latticeQuotientGroup S m M) :=
  Finite.of_surjective _ (latticeQuotientRep_bij S m M).2

open Classical in
theorem exists_characters_latticeQuotientGroup (m M : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (ζ : ι → padicRationalSpace p S.h →+ Additive Cpˣ) (i0 : ι)
      (mul : ι → ι → ι),
      Fintype.card ι = p ^ (S.h * M) ∧
      (∀ i, ∀ w ∈ S.lat m, ζ i w = 0) ∧
      (∀ i v, ∃ k : ℕ, 0 < k ∧ additiveCharValue (ζ i) v ^ k = 1) ∧
      (∀ c ∈ S.lat (m + M), ∑ i, additiveCharValue (ζ i) c =
        if c ∈ S.lat m then (Fintype.card ι : Cp) else 0) ∧
      (∀ c ∈ S.lat (m + M), ζ i0 c = 0) ∧
      (∀ j, Function.Bijective (mul j)) ∧
      (∀ j i, ∀ c ∈ S.lat (m + M), ζ (mul j i) c = ζ j c + ζ i c) := by
  classical
  let Q := Multiplicative (latticeQuotientGroup S m M)
  have : Finite Q := finite_latticeQuotientGroup S m M
  haveI : Fintype Q := Fintype.ofFinite Q
  haveI : NeZero ((Monoid.exponent Q : ℕ) : Cp) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have hcardQ : Nat.card (Q →* Cpˣ) = Nat.card Q :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q Cp
  haveI : Finite (Q →* Cpˣ) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcardQ]
    exact Nat.card_pos.ne'
  haveI : Fintype (Q →* Cpˣ) := Fintype.ofFinite _
  let L := S.lat (m + M)
  let q : L → Q := fun a => Multiplicative.ofAdd (QuotientAddGroup.mk a)
  have hq0 : q 0 = 1 := by simp [q]
  have hqadd : ∀ a b, q (a + b) = q a * q b := by intro a b; simp [q]
  let g : (Q →* Cpˣ) → (L →+ Additive Cpˣ) := fun φ =>
    { toFun := fun a => Additive.ofMul (φ (q a))
      map_zero' := by rw [hq0, map_one, ofMul_one]
      map_add' := fun a b => by rw [hqadd, map_mul, ofMul_mul] }
  have hext : ∀ φ : Q →* Cpˣ, ∃ e : padicRationalSpace p S.h →+ Additive Cpˣ, e.comp L.subtype = g φ := by
    intro φ
    let _ := (unitsDivisibleByInt : DivisibleBy (Additive Cpˣ) ℤ)
    exact (Module.Baer.of_divisible (Additive Cpˣ)).extension_property_addMonoidHom L.subtype
      Subtype.val_injective (g φ)
  choose ζ hζ using hext
  have hζL : ∀ φ (a : L), ζ φ a = Additive.ofMul (φ (q a)) := by
    intro φ a
    have := congrArg (fun e => e a) (hζ φ)
    simpa [g] using this
  have hqW : ∀ a : L, q a = 1 ↔ (a : padicRationalSpace p S.h) ∈ S.lat m := by
    intro a
    show Multiplicative.ofAdd (QuotientAddGroup.mk a : latticeQuotientGroup S m M) = 1 ↔ _
    rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  have hWL : S.lat m ≤ L := S.lat_mono (Nat.le_add_right m M)
  have hcard : Fintype.card (Q →* Cpˣ) = p ^ (S.h * M) := by
    rw [Fintype.card_eq_nat_card, hcardQ]
    exact card_latticeQuotientGroup S m M
  refine ⟨Q →* Cpˣ, inferInstance, ζ, 1, fun j i => j * i, hcard, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ w hw
    have := hζL φ ⟨w, hWL hw⟩
    rw [(hqW ⟨w, hWL hw⟩).2 hw, map_one, ofMul_one] at this
    exact this
  · intro φ v
    obtain ⟨k, hk, hkv⟩ := torsion_exists_pos_nsmul_mem_lat S (m + M) v
    refine ⟨k * Fintype.card Q, Nat.mul_pos hk Fintype.card_pos, ?_⟩
    have h1 : ζ φ (k • v) = Additive.ofMul (φ (q ⟨k • v, hkv⟩)) := hζL φ ⟨k • v, hkv⟩
    rw [map_nsmul] at h1
    have h2 : (Additive.toMul (ζ φ v)) ^ k = φ (q ⟨k • v, hkv⟩) := by
      rw [← toMul_nsmul, h1, toMul_ofMul]
    simp only [additiveCharValue]
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h2, ← map_pow,
      pow_card_eq_one, map_one, Units.val_one]
  · intro c hc
    have hval : ∀ φ : Q →* Cpˣ, additiveCharValue (ζ φ) c = (φ (q ⟨c, hc⟩) : Cp) := by
      intro φ
      have h : ζ φ c = Additive.ofMul (φ (q ⟨c, hc⟩)) := hζL φ ⟨c, hc⟩
      simp only [additiveCharValue]
      rw [h, toMul_ofMul]
    simp only [hval]
    split_ifs with hcW
    · rw [(hqW ⟨c, hc⟩).2 hcW]
      simp
    · have hne : q ⟨c, hc⟩ ≠ 1 := fun h => hcW ((hqW ⟨c, hc⟩).1 h)
      obtain ⟨φ₀, hφ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q Cp hne
      set T := ∑ φ : Q →* Cpˣ, (φ (q ⟨c, hc⟩) : Cp) with hT
      have hshift : T = (φ₀ (q ⟨c, hc⟩) : Cp) * T := by
        rw [hT, Finset.mul_sum]
        rw [← Equiv.sum_comp (Equiv.mulLeft φ₀)]
        refine Finset.sum_congr rfl fun φ _ => ?_
        simp [MonoidHom.mul_apply, Units.val_mul]
      have hne' : (φ₀ (q ⟨c, hc⟩) : Cp) ≠ 1 := fun h => hφ₀ (Units.ext (by simpa using h))
      have : (1 - (φ₀ (q ⟨c, hc⟩) : Cp)) * T = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h).symm hne'
      · exact h
  · intro c hc
    rw [hζL 1 ⟨c, hc⟩, MonoidHom.one_apply, ofMul_one]
  · intro j
    exact (Equiv.mulLeft j).bijective
  · intro j i c hc
    rw [hζL _ ⟨c, hc⟩, hζL _ ⟨c, hc⟩, hζL _ ⟨c, hc⟩, MonoidHom.mul_apply, ofMul_mul]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.ApproxLogDerivative.EigenvalueCharacters
