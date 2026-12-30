import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SmallExtensionLift.ComplexConjugation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.ConjugateDual
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements ArtinGalois.Data
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.QuadraticCharacterAdjoint

lemma nfOf {K : Fld} (h : FiniteDimensional ℚ K) : NumberField K := { to_finiteDimensional := h }

lemma krull_J {p : ℕ} {A : Type} [CommRing A] (hc : IsCompleteNoetherianLocal₅ p A) (J : Ideal A) (hfin : Finite J) :
    ∃ j : ℕ, ∀ x ∈ J, x ∈ Ring.jacobson A ^ j → x = 0 := by
  have := hc.noeth; have := hc.loc; haveI := Fintype.ofFinite J
  have hb := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ring.jacobson A) (by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact Ideal.IsPrime.ne_top')
  have ex : ∀ y : J, (y : A) ≠ 0 → ∃ m, (y : A) ∉ Ring.jacobson A ^ m := fun y hy => by
    by_contra h; push Not at h
    exact hy ((Ideal.mem_bot).1 (hb ▸ Ideal.mem_iInf.2 h))
  let N : J → ℕ := fun y => if h : (y : A) = 0 then 0 else (ex y h).choose
  refine ⟨Finset.univ.sup N, fun x hx hj => ?_⟩
  by_contra h0
  have := (ex ⟨x, hx⟩ h0).choose_spec
  apply this
  have le : N ⟨x, hx⟩ ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
  simp only [N, dif_neg h0] at le
  exact Ideal.pow_le_pow_right le hj

lemma unr_ae {A : Type} [CommRing A] {J : Ideal A} {j n : ℕ} (hJ0 : ∀ x ∈ J, x ∈ Ring.jacobson A ^ j → x = 0)
    {F : Fld} {r' : Rep n A} (hc : Cont (Gal F) (Ring.jacobson A) r') :
    ∃ m : ℕ, ∀ P : Ideal Zb, P.IsMaximal → ∀ l : ℕ, l.Prime → m < l → (l : Zb) ∈ P →
      ∀ g ∈ Ine P ⊓ Gal F, push (Ideal.Quotient.mk J) r' g = 1 → r' g = 1 := by
  obtain ⟨U, hU, hU'⟩ := hc j
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 hU
  obtain ⟨m, hm⟩ := ram_bound fE
  refine ⟨m, fun P hP l hl hml hlP g hg h1 => Units.ext ?_⟩
  have hgE : g ∈ U := hE (hm l hl hml P hP hlP hg.1)
  ext a b
  have e1 := hU' g hgE hg.2 a b
  have e2 : (r' g).val a b - (1 : Matrix (Fin n) (Fin n) A) a b ∈ J := by
    rw [← Ideal.Quotient.eq]
    have := congrArg (fun X : GL (Fin n) (A ⧸ J) => X.val a b) h1
    simp only [push, Matrix.GeneralLinearGroup.map] at this
    simpa [Matrix.one_apply, apply_ite] using this
  have := hJ0 _ e2 e1
  exact sub_eq_zero.1 this

section kummer
variable {p : ℕ} [hp : Fact p.Prime]

lemma exists_zeta : ∃ ζ : Qb, IsPrimitiveRoot ζ p := by
  have : NeZero (p : Qb) := ⟨by exact_mod_cast hp.out.ne_zero⟩
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Qb)
    (by rw [Polynomial.degree_cyclotomic]; simp [hp.out.ne_zero])
  exact ⟨x, Polynomial.isRoot_cyclotomic_iff.1 hx⟩

def kl (ζ y : Qb) (h : G) : ZMod p := if hh : ∃ i : ZMod p, h y / y = ζ ^ i.val then hh.choose else 0

lemma kl_spec {ζ y : Qb} (hζ : IsPrimitiveRoot ζ p) {K : Fld} (hy : y ^ p ∈ K) (y0 : y ≠ 0) {h : G}
    (hh : h ∈ Gal K) : h y / y = ζ ^ (kl (p := p) ζ y h).val := by
  have : ∃ i : ZMod p, h y / y = ζ ^ i.val := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have e : (h y / y) ^ p = 1 := by
      rw [div_pow, ← map_pow, mem_Gal.1 hh _ hy, div_self (pow_ne_zero _ y0)]
    obtain ⟨i, hi, e'⟩ := hζ.eq_pow_of_pow_eq_one e
    exact ⟨i, by rw [ZMod.val_cast_of_lt hi, e']⟩
  unfold kl; rw [dif_pos this]; exact this.choose_spec

lemma kl_unique {ζ : Qb} (hζ : IsPrimitiveRoot ζ p) {a b : ZMod p} (h : ζ ^ a.val = ζ ^ b.val) : a = b := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)

lemma kl_mul {ζ y : Qb} (hζ : IsPrimitiveRoot ζ p) {K : Fld} (hζK : ζ ∈ K) (hy : y ^ p ∈ K) (y0 : y ≠ 0)
    {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) : kl (p := p) ζ y (a * b) = kl ζ y a + kl ζ y b := by
  apply kl_unique hζ
  rw [← kl_spec hζ hy y0 (mul_mem ha hb)]
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have e : ∀ x : ℕ, ζ ^ (x % p) = ζ ^ x := fun x => by
    conv_lhs => rw [hζ.eq_orderOf]
    exact pow_mod_orderOf ζ x
  have hb' : b y = ζ ^ (kl (p := p) ζ y b).val * y := by rw [← kl_spec hζ hy y0 hb, div_mul_cancel₀ _ y0]
  rw [ZMod.val_add, e, pow_add, ← kl_spec hζ hy y0 ha, ← kl_spec hζ hy y0 hb]
  rw [AlgEquiv.mul_apply, hb', map_mul, map_pow, mem_Gal.1 ha ζ hζK]
  field_simp


lemma kl_one {ζ y : Qb} (hζ : IsPrimitiveRoot ζ p) {K : Fld} (hy : y ^ p ∈ K) (y0 : y ≠ 0) :
    kl (p := p) ζ y 1 = 0 := by
  apply kl_unique hζ
  rw [← kl_spec hζ hy y0 (one_mem _)]; simp [y0]

lemma kl_pow {ζ y : Qb} (hζ : IsPrimitiveRoot ζ p) {K : Fld} (hζK : ζ ∈ K) (hy : y ^ p ∈ K) (y0 : y ≠ 0)
    {g : G} (hg : g ∈ Gal K) (k : ℕ) : kl (p := p) ζ y (g ^ k) = (k : ZMod p) * kl ζ y g := by
  induction k with
  | zero => simp [kl_one hζ hy y0]
  | succ k ih => rw [pow_succ, kl_mul hζ hζK hy y0 (pow_mem hg k) hg, ih]; push_cast; ring

lemma aux_place (hC : Chebotarev) {F K : Fld} (fF : FiniteDimensional ℚ F) (fK : FiniteDimensional ℚ K)
    (hFK : F ≤ K) (hμ : cyc p ≤ K) (B : Finset ℕ) (hB : ∀ l ∈ B, l.Prime) (hpB : p ∈ B) :
    ∃ Q : Ideal Zb, Q.IsMaximal ∧ (∀ l ∈ B, (l : Zb) ∉ Q) ∧ loc F Q ≤ Gal K ∧ ∃ ψ : G → ZMod p,
      (∀ a ∈ loc F Q, ∀ b ∈ loc F Q, ψ (a * b) = ψ a + ψ b) ∧ IsLocallyConstantOnSubgroup (loc F Q) ψ ∧ ∃ τ ∈ Ine Q ⊓ Gal F, ψ τ = 1 := by
  have := fK
  obtain ⟨N, fN, hKN, hN⟩ := exists_normal K
  have gN : GalOver F N := ⟨hFK.trans hKN, fun g _ h hh => hN g h hh⟩
  obtain ⟨Q, hQ, hQB, hI, φ, hφ, hφN⟩ := hC F N fN gN 1 (one_mem _) B hB
  have := nfOf fF
  have := hQ
  have hφ' : φ ∈ Gal N := by simpa using hφN
  have hD : loc F Q ≤ Gal N := fun g hg => by
    obtain ⟨j, i, hi, n', hn', rfl⟩ := CharactersWithLocalConditions.cyc N (hFK.trans hKN) hφ hg.2 hg.1
    exact mul_mem (mul_mem (pow_mem hφ' j) (hI hi)) hn'
  have hDK : loc F Q ≤ Gal K := hD.trans (Gal_anti hKN)
  obtain ⟨q, hq, hqQ⟩ := exists_prime_under Q
  have hqp : p ≠ q := fun e => hQB p hpB (e ▸ hqQ)
  have := nfOf fK
  obtain ⟨c, c0, hc⟩ := DworkFamily.PolarisedTypeConjugation.ex_pow (k := K) {Q} (by simp [hQ]) (by simp) (fun _ => 1)
  have hc1 := hc Q (by simp)
  let u : (↥K)ˣ := Units.mk0 (c : K) (fun h => c0 (NumberField.RingOfIntegers.ext (by simpa using h)))
  have hord : ord (placeUnderMaximalIdeal₃ K Q) u = ((1 : ℕ) : ℤ) :=
    DworkFamily.PolarisedTypeConjugation.ord_eq (P := Q) (k := K) (c := c) (a := 1) u rfl (by simpa using hc1.1) (by simpa using hc1.2)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ((u : K) : Qb) hp.out.pos
  obtain ⟨g, hg, hgy⟩ := DworkFamily.PolarisedTypeConjugation.exists_inertia_moves_kummer_root hQ hq hqQ hp.out ((Nat.coprime_primes hp.out hq).2 hqp) u
    (by rw [hord]; exact_mod_cast hp.out.not_dvd_one) hy
  have y0 : y ≠ 0 := fun e => by
    rw [e, zero_pow hp.out.ne_zero] at hy
    exact u.ne_zero (Subtype.ext (by simpa using hy.symm))
  obtain ⟨ζ, hζ⟩ := exists_zeta (p := p)
  have hζK : ζ ∈ K := hμ (IntermediateField.subset_adjoin _ _ (show ζ ^ p = 1 from hζ.pow_eq_one))
  have hyK : y ^ p ∈ K := by rw [hy]; exact (u : K).2
  have g0 : kl (p := p) ζ y g ≠ 0 := fun e => by
    have := kl_spec hζ hyK y0 hg.2
    rw [e, ZMod.val_zero, pow_zero, div_eq_one_iff_eq y0] at this
    exact hgy this
  refine ⟨Q, hQ, hQB, hDK, kl ζ y, fun a ha b hb => kl_mul hζ hζK hyK y0 (hDK ha) (hDK hb),
    ⟨IntermediateField.adjoin ℚ {y}, fd_adjoin y, fun a _ v hv => by
      simp only [kl, AlgEquiv.mul_apply, mem_Gal_adjoin.1 hv.2]⟩,
    g ^ ((kl (p := p) ζ y g)⁻¹).val, pow_mem (Subgroup.mem_inf.2 ⟨hg.1, Gal_anti hFK hg.2⟩) _, ?_⟩
  rw [kl_pow hζ hζK hyK y0 hg.2, ZMod.natCast_zmod_val, inv_mul_cancel₀ g0]
end kummer
end ArtinGaloisProofs.QuadraticCharacterAdjoint
