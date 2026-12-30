import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.Logarithm

set_option autoImplicit false

noncomputable section
open DworkFamily.St (Fld AbsGaloisRat Gal Qb)

namespace ArtinGaloisProofs.CyclotomicCharacterInvariantHom

variable (p : ℕ) [Fact p.Prime]

def padicCyclotomicCharacter₅ : AbsGaloisRat →* ℤ_[p]ˣ := (cyclotomicCharacter Qb p).comp (MulSemiringAction.toRingAut AbsGaloisRat Qb)

theorem continuous_padicCyclotomicCharacter : Continuous (padicCyclotomicCharacter₅ p) := cyclotomicCharacter.continuous p ℚ Qb

def chi : AbsGaloisRat →* ℚ_[p]ˣ := (Units.map (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom).comp (padicCyclotomicCharacter₅ p)

theorem chi_cont : Continuous (chi p) :=
  (Units.continuous_map (f := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom) continuous_subtype_val).comp
    (continuous_padicCyclotomicCharacter p)

theorem cast_eq_of_pow {n a b : ℕ} [NeZero n] {z : Qb} (hz : IsPrimitiveRoot z n)
    (h : z ^ a = z ^ b) : (a : ZMod n) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  have := (hz.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.1 h
  rwa [← hz.eq_orderOf] at this

theorem toZModPow_padicCyclotomicCharacter₂ {g : AbsGaloisRat} {n a : ℕ} {z : Qb} (hz : IsPrimitiveRoot z (p ^ n)) (h : g z = z ^ a) :
    PadicInt.toZModPow n (padicCyclotomicCharacter₅ p g : ℤ_[p]) = a := by
  have := cyclotomicCharacter.spec p (MulSemiringAction.toRingAut AbsGaloisRat Qb g) z hz.pow_eq_one
  rw [← cast_eq_of_pow hz (this.symm.trans h), ZMod.natCast_zmod_val]; rfl

theorem padicCyclotomicCharacter_surjective₂ : Function.Surjective (padicCyclotomicCharacter₅ p) := fun a => by
  suffices (a : ℤ_[p]) ∈ Set.range fun g => (padicCyclotomicCharacter₅ p g : ℤ_[p]) from this.imp fun _ => Units.ext
  rw [← (isCompact_range (f := fun g => (padicCyclotomicCharacter₅ p g : ℤ_[p]))
    (Units.continuous_val.comp (continuous_padicCyclotomicCharacter p))).isClosed.closure_eq, Metric.mem_closure_range_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ n)
  have hz' := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow n).toMonoidHom a))
  have h0 := pow_pos (Fact.out : p.Prime).pos n
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb)
    ((Polynomial.cyclotomic_eq_minpoly_rat hz' h0).symm.trans (Polynomial.cyclotomic_eq_minpoly_rat hz h0))
  refine ⟨g, lt_of_le_of_lt ?_ hn⟩
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, toZModPow_padicCyclotomicCharacter₂ p hz hg]
  simp

theorem sq_mem_gal (a : ℚ) (g : AbsGaloisRat) : g ^ 2 ∈ Gal (ArtinGalois.Data.sqrtF a) := by
  have hs : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
    Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)
  have h2 : (g (ArtinGalois.Data.sq a)) ^ 2 = (ArtinGalois.Data.sq a) ^ 2 := by rw [← map_pow, hs, AlgEquiv.commutes]
  have hg : (g ^ 2) (ArtinGalois.Data.sq a) = ArtinGalois.Data.sq a := by
    rw [pow_two, AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  have hst : g ^ 2 ∈ MulAction.stabilizer AbsGaloisRat (ArtinGalois.Data.sq a) := hg
  have hle : Subgroup.zpowers (g ^ 2) ≤ Gal (ArtinGalois.Data.sqrtF a) := by
    rw [Gal, ← IntermediateField.le_iff_le, ArtinGalois.Data.sqrtF, IntermediateField.adjoin_simple_le_iff,
      IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le.2 hst hf : f • ArtinGalois.Data.sq a = ArtinGalois.Data.sq a)
  exact hle (Subgroup.mem_zpowers _)

theorem main (a : ℚ) : ∃ κ : AbsGaloisRat → ℚ_[p], (∀ x y, κ (x * y) = κ x + κ y) ∧ Continuous κ ∧
    (∃ h ∈ Gal (ArtinGalois.Data.sqrtF a), κ h ≠ 0) ∧ ∀ c h, κ (c * h * c⁻¹) = κ h := by
  obtain ⟨U, L, hUo, hLc, hUn, hd⟩ := ArtinSoluble.CFT.exists_log (F := ℚ_[p]) (p := p)
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero) Padic.norm_p_lt_one
  let H : Subgroup AbsGaloisRat := U.comap (chi p)
  have hHo : IsOpen (H : Set AbsGaloisRat) := hUo.preimage (chi_cont p)
  have : Finite (AbsGaloisRat ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have : H.Normal := Subgroup.Normal.comap inferInstance _
  have hn : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have mem : ∀ g, ((powMonoidHom H.index).comp (chi p)) g ∈ U := fun g => by
    have := H.pow_index_mem g
    simpa [H, map_pow] using this
  let ψ : AbsGaloisRat →* U := ((powMonoidHom H.index).comp (chi p)).codRestrict U mem
  have hψ : Continuous ψ := ((chi_cont p).pow H.index).subtype_mk mem
  refine ⟨fun g => (L (ψ g)).toAdd, fun x y => by simp [map_mul], continuous_toAdd.comp (hLc.comp hψ), ?_,
    fun c h => by
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      abel⟩
  by_contra hne
  push Not at hne
  have hL : ∀ u : U, (L u).toAdd = 0 := fun u => by
    obtain ⟨g, hg⟩ := padicCyclotomicCharacter_surjective₂ p (PadicInt.mkUnits (hUn u u.2))
    have h0 := hne _ (sq_mem_gal a g)
    have e : ψ (g ^ 2) = u ^ (2 * H.index) := by
      apply Subtype.ext; apply Units.ext
      simp [ψ, chi, hg, pow_mul]
      rfl
    rw [e, map_pow, toAdd_pow] at h0
    exact (smul_eq_zero.1 h0).resolve_left (by positivity)
  have hsub : {y : ℚ_[p] | ∃ (u : U) (k : ℕ), (L u).toAdd = (p : ℚ_[p]) ^ k * y} ⊆ {0} := by
    rintro y ⟨u, k, e⟩
    rw [hL] at e
    have hp0 : ((p : ℚ_[p]) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact (mul_eq_zero.1 e.symm).resolve_left hp0
  have h1 := (hd.mono hsub).closure_eq
  rw [closure_singleton] at h1
  have : (1 : ℚ_[p]) ∈ ({0} : Set ℚ_[p]) := h1 ▸ Set.mem_univ _
  exact one_ne_zero this

end ArtinGaloisProofs.CyclotomicCharacterInvariantHom
