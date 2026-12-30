import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InfinitelyManyPrimes
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InertiaOnGenerators
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.DataBelowTower

set_option autoImplicit false

open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.b1_i9onto
open ArtinGalois.Data
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine cyc)

lemma sq_spec (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

lemma sq_mem_cyc {q : ℕ} (hq : q.Prime) {a : ℤ} (ha : a = q ∨ a = -q) (h4 : (4 : ℤ) ∣ a - 1) :
    ArtinGalois.Data.sq (a : ℚ) ∈ cyc q := by
  have : Fact q.Prime := ⟨hq⟩
  have q2 : q ≠ 2 := by
    rintro rfl
    rcases ha with rfl | rfl <;> norm_num at h4
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Qb, IsPrimitiveRoot ζ q := HasEnoughRootsOfUnity.exists_primitiveRoot Qb q
  let χ : MulChar (ZMod q) Qb := (quadraticChar (ZMod q)).ringHomComp (Int.castRingHom Qb)
  let ψ := AddChar.zmodChar q hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root q hζ
  have hc : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact q2
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).2 (quadraticChar_ne_one hc)
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod q)).comp _
  have e := gaussSum_sq hχ1 hχ2 hψ
  have key : (ZMod.χ₄ (q : ZMod 4) : ℤ) * q = a := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    rcases ha with rfl | rfl <;> split_ifs <;> omega
  have hneg : χ (-1) * (Fintype.card (ZMod q) : Qb) = (a : Qb) := by
    simp only [χ, MulChar.ringHomComp_apply, quadraticChar_neg_one hc, ZMod.card, eq_intCast]
    rw [← key]
    push_cast
    rfl
  have gmem : gaussSum χ ψ ∈ cyc q := by
    unfold gaussSum
    refine sum_mem fun x _ => mul_mem ?_ ?_
    · simp only [χ, MulChar.ringHomComp_apply, eq_intCast]
      exact intCast_mem _ _
    · have hζc : ζ ∈ cyc q := IntermediateField.subset_adjoin ℚ {z : Qb | z ^ q = 1} hζ.pow_eq_one
      rw [AddChar.zmodChar_apply]
      exact pow_mem hζc _
  have h2 : ArtinGalois.Data.sq (a : ℚ) ^ 2 = gaussSum χ ψ ^ 2 := by
    rw [sq_spec, e, hneg]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h <;> rw [h]
  · exact gmem
  · exact neg_mem gmem

lemma exists_inertia_map_sqrt_ne {q : ℕ} (hq : q.Prime) {a : ℤ} (ha : a = q ∨ a = -q) (h4 : (4 : ℤ) ∣ a - 1)
    {P : Ideal Zb} (hP : P.IsMaximal) (hqP : (q : Zb) ∈ P) :
    ∃ g ∈ Ine P, g (ArtinGalois.Data.sq (a : ℚ)) ≠ ArtinGalois.Data.sq (a : ℚ) := by
  have ns : ¬ IsSquare (a : ℚ) := by
    rw [Rat.isSquare_intCast_iff]
    rintro ⟨r, hr⟩
    rcases ha with rfl | rfl
    · have : IsSquare (q * 1) := by
        rw [mul_one, ← Int.isSquare_natCast_iff]; exact ⟨r, hr⟩
      exact ArtinGaloisProofs.b1_i3inf.not_sq_prime_mul hq hq.not_dvd_one this
    · have := hq.pos
      nlinarith [mul_self_nonneg r]
  obtain ⟨g0, hg0⟩ : ∃ g0 : AbsGaloisRat, g0 (ArtinGalois.Data.sq (a : ℚ)) ≠ ArtinGalois.Data.sq (a : ℚ) := by
    by_contra h
    push Not at h
    exact ns (ArtinGaloisProofs.b1_i3inf.isSquare_of_fixed h (sq_spec _))
  obtain ⟨h, hI, hc⟩ := PolarisedDeformation.ha.cycTot q hq P hP hqP g0
  refine ⟨h, hI, fun e => hg0 ?_⟩
  have e2 : (h⁻¹ * g0) (ArtinGalois.Data.sq (a : ℚ)) = ArtinGalois.Data.sq (a : ℚ) :=
    CharactersWithLocalConditions.mem_Gal.1 hc _ (by exact sq_mem_cyc hq ha h4)
  have e3 := congrArg h e2
  rw [e, ← AlgEquiv.mul_apply, ← mul_assoc, mul_inv_cancel, one_mul] at e3
  exact e3

lemma adj {h t f : AbsGaloisRat} {b : Qb} (hh : h b = b ∨ h b = -b) (ht : t b = b ∨ t b = -b)
    (hf : f b = -b) : ∃ h' : AbsGaloisRat, h' b = t b ∧ ∀ x, f x = x → h' x = h x := by
  by_cases e : h b = t b
  · exact ⟨h, e, fun _ _ => rfl⟩
  · refine ⟨h * f, ?_, fun x hx => by rw [AlgEquiv.mul_apply, hx]⟩
    rw [AlgEquiv.mul_apply, hf, map_neg]
    rcases hh with e1 | e1 <;> rcases ht with e2 | e2
    · exact absurd (e1.trans e2.symm) e
    · rw [e1, e2]
    · rw [e1, e2, neg_neg]
    · exact absurd (e1.trans e2.symm) e

lemma lift {p : ℕ} {T T' : Finset ℕ} {Fs F F' : Fld} (hs : Step p T T' Fs F F') {h : AbsGaloisRat}
    (hh : h ∈ Gal F) : ∃ h' ∈ Gal F', ∀ x ∈ Fs ⊔ cyc p, h' x = h x := by
  unfold Step CycStep New at hs
  obtain ⟨⟨hle, fd, -, -, ⟨r, hr, hdeg⟩, hstab, σ, hσ, hgen⟩, -, l, ⟨-, -, -, hunr⟩, P, hP, g, ⟨hgI, hgF⟩,
    y, hy, hgy⟩ := hs
  have fdF : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap (RingHom.injective _)
  have gfix : g ∈ CharactersWithLocalConditions.Gal (Fs ⊔ cyc p) :=
    CharactersWithLocalConditions.mem_Gal.2 fun x hx => by simpa using hunr P hP.1 hP.2 g hgI 1 x hx
  have gen' : ∀ k ∈ CharactersWithLocalConditions.Gal F, ∃ m : ℕ, (σ ^ m)⁻¹ * k ∈ CharactersWithLocalConditions.Gal F' := fun k hk => by
    obtain ⟨m, hm⟩ := hgen k hk
    refine ⟨m, CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_⟩
    rw [AlgEquiv.mul_apply, hm x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hri : (CharactersWithLocalConditions.Gal F').relIndex (CharactersWithLocalConditions.Gal F) = r := ArtinGaloisProofs.RelativeIndexOrder.relIndex_eq fdF hle hdeg
  have hσr : σ ^ r ∈ CharactersWithLocalConditions.Gal F' := by
    have := (ArtinGaloisProofs.RelativeIndexOrder.order_mod (K := CharactersWithLocalConditions.Gal F) hσ (by rw [hri]; exact hr.ne_zero) gen').1
    rwa [hri] at this
  have hσm : ∀ n : ℕ, r ∣ n → ∀ x ∈ F', (σ ^ n) x = x := by
    rintro n ⟨t, rfl⟩ x hx
    rw [pow_mul]
    exact CharactersWithLocalConditions.mem_Gal.1 (pow_mem hσr t) x hx
  obtain ⟨a, ha⟩ := hgen g hgF
  obtain ⟨b, hb⟩ := hgen h hh
  have hra : ¬ r ∣ a := fun hd => hgy (by rw [ha y hy]; exact hσm a hd y hy)
  have stab : ∀ n : ℕ, ∀ x ∈ F', (σ ^ n) x ∈ F' := fun n x hx => hstab _ (pow_mem hσ n) x hx
  have gpow : ∀ j : ℕ, ∀ x ∈ F', (g ^ j) x = (σ ^ (a * j)) x := by
    intro j
    induction j with
    | zero => intro x _; simp
    | succ j ih =>
      intro x hx
      rw [pow_succ, AlgEquiv.mul_apply, ha x hx, ih _ (stab a x hx), ← AlgEquiv.mul_apply, ← pow_add]
      congr 2
  have : Fact r.Prime := ⟨hr⟩
  have ha0 : (a : ZMod r) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r ∣ b + a * j := ⟨((-(b : ZMod r)) * (a : ZMod r)⁻¹).val, by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_comm (-(b : ZMod r)), ← mul_assoc, mul_inv_cancel₀ ha0]
    ring⟩
  refine ⟨h * g ^ j, CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_, fun x hx => ?_⟩
  · rw [AlgEquiv.mul_apply, gpow j x hx, hb _ (stab _ x hx), ← AlgEquiv.mul_apply, ← pow_add]
    exact hσm _ hj x hx
  · rw [AlgEquiv.mul_apply, CharactersWithLocalConditions.mem_Gal.1 (pow_mem gfix j) x hx]

end ArtinGaloisProofs.b1_i9onto
