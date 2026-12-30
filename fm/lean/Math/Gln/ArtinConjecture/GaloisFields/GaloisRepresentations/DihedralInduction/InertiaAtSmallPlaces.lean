import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.DivisibilityByNorm
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_8b
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Data (LieOverSamePlace Over)

lemma gal_sup {A B : Fld} {g : AbsGaloisRat} : g ∈ Gal (A ⊔ B) ↔ g ∈ Gal A ∧ g ∈ Gal B := by
  rw [Gal, Gal, Gal, IntermediateField.fixingSubgroup_sup, Subgroup.mem_inf]

lemma samePl_mono {F F' : Fld} (h : F ≤ F') {P Q : Ideal Zb} (e : LieOverSamePlace F' P Q) : LieOverSamePlace F P Q := by
  refine Ideal.ext fun a => ?_
  have hi : IsIntegral ℤ (IntermediateField.inclusion h (a : F)) :=
    (RingOfIntegers.isIntegral_coe a).map ((IntermediateField.inclusion h).restrictScalars ℤ)
  have ha : algebraMap (𝓞 F') Zb ⟨_, hi⟩ = algebraMap (𝓞 F) Zb a := RingOfIntegers.ext rfl
  rw [Ideal.mem_comap, Ideal.mem_comap, ← ha]
  exact SetLike.ext_iff.1 e ⟨_, hi⟩

lemma samePl_smul {F : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal F) (P : Ideal Zb) : LieOverSamePlace F (g • P) P := by
  refine Ideal.ext fun a => ?_
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show g⁻¹ • algebraMap (𝓞 F) Zb a = algebraMap (𝓞 F) Zb a from
      RingOfIntegers.ext (CharactersWithLocalConditions.mem_Gal.1 (inv_mem hg) _ (a : F).2)]

lemma over_smul {l : ℕ} {P : Ideal Zb} (h : Over l P) (g : AbsGaloisRat) : Over l (g • P) := by
  refine ⟨?_, ?_⟩
  · have := h.1
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv AbsGaloisRat Zb g).symm.surjective
  · rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rw [show g⁻¹ • (l : Zb) = (l : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) l]
    exact h.2

lemma under_bot {p : ℕ} (hp : p.Prime) {P Q : Ideal Zb} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hpP : (p : Zb) ∈ P) (hpQ : (p : Zb) ∈ Q) : LieOverSamePlace ⊥ P Q := by
  have key : ∀ (I : Ideal Zb), I.IsPrime → (p : Zb) ∈ I → ∀ n : ℤ, (n : Zb) ∈ I ↔ (p : ℤ) ∣ n := by
    intro I hI hpI n
    refine ⟨fun h => ?_, fun ⟨k, hk⟩ => ?_⟩
    · by_contra hn
      obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hn
      refine hI.ne_top (I.eq_top_iff_one.2 ?_)
      have e : ((a * (p : ℤ) + b * n : ℤ) : Zb) = 1 := by rw [hab, Int.cast_one]
      rw [← e]
      push_cast
      exact add_mem (I.mul_mem_left _ hpI) (I.mul_mem_left _ h)
    · rw [hk]
      push_cast
      exact I.mul_mem_right _ hpI
  refine Ideal.ext fun x => ?_
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (x.1 : (⊥ : Fld)).2
  have hi : IsIntegral ℤ ((x.1 : (⊥ : Fld)) : Qb) :=
    (RingOfIntegers.isIntegral_coe x).map ((⊥ : Fld).val.restrictScalars ℤ)
  rw [← hq] at hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ Qb).injective).1 hi)
  have ex : algebraMap (𝓞 (⊥ : Fld)) Zb x = (n : Zb) := by
    apply RingOfIntegers.ext
    show ((x.1 : (⊥ : Fld)) : Qb) = algebraMap Zb Qb (n : Zb)
    rw [map_intCast, ← hq, ← hn, eq_intCast, map_intCast]
  rw [Ideal.mem_comap, Ideal.mem_comap, ex, key P hP hpP, key Q hQ hpQ]

variable {B : Base}

lemma cc_E {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∉ Gal B.E ∧ ∀ g : AbsGaloisRat, g ∈ Gal B.E ∨ c⁻¹ * g ∈ Gal B.E := by
  have hcE : c ∉ Gal B.E := by
    intro h
    obtain ⟨φ, hφ⟩ := hc
    have h1 := NumberField.InfinitePlace.isComplex_mk_iff.1
      (IsTotallyComplex.isComplex (InfinitePlace.mk (φ.comp (algebraMap B.E Qb))))
    refine h1 (RingHom.ext fun x => ?_)
    have := hφ (x : Qb)
    rw [CharactersWithLocalConditions.mem_Gal.1 h (x : Qb) x.2] at this
    exact this.symm
  refine ⟨hcE, fun g => ?_⟩
  by_contra hn
  rw [not_or] at hn
  obtain ⟨hg, hgc⟩ := hn
  let r : AbsGaloisRat → (B.E →ₐ[ℚ] Qb) := fun s => (s : Qb →ₐ[ℚ] Qb).comp B.E.val
  have hr : ∀ s t : AbsGaloisRat, r s = r t → t⁻¹ * s ∈ Gal B.E := fun s t e =>
    CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      have : s x = t x := DFunLike.congr_fun e ⟨x, hx⟩
      rw [AlgEquiv.mul_apply, this]
      exact t.symm_apply_apply x
  have card : Fintype.card (B.E →ₐ[ℚ] Qb) = 2 := (AlgHom.card ℚ B.E Qb).trans B.dE
  have h3 : ({r 1, r c, r g} : Finset (B.E →ₐ[ℚ] Qb)).card ≤ 2 := card ▸ Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at h3
  · omega
  · simp only [Finset.mem_singleton]
    exact fun e => hgc (hr g c e.symm)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hcE (by simpa using hr c 1 e.symm), fun e => hg (by simpa using hr g 1 e.symm)⟩

lemma exists_over {A : Fld} [NumberField A] (v : RamanujanSelberg.Pl A) : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 A) = v.asIdeal := by
  have hi : Function.Injective (algebraMap (𝓞 A) Zb) := fun a b h =>
    RingOfIntegers.ext (Subtype.ext (congrArg (fun z : Zb => (z : Qb)) h))
  haveI := v.isMaximal
  exact Ideal.exists_ideal_over_maximal_of_isIntegral v.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hi]; exact bot_le)

lemma not_conj {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {P : Ideal Zb} (hP : Over B.p P) :
    ¬ LieOverSamePlace B.E P (c • P) := by
  intro h
  have all : ∀ Q, Over B.p Q → LieOverSamePlace B.E P Q := by
    intro Q hQ
    haveI := hP.1.isPrime
    haveI := hQ.1.isPrime
    obtain ⟨g, -, rfl⟩ := CharactersWithLocalConditions.trans_primes ⊥ P Q (under_bot B.fp.out hP.1.isPrime hQ.1.isPrime hP.2 hQ.2)
    rcases (cc_E hc).2 g with hg | hg
    · exact (samePl_smul hg P).symm
    · obtain ⟨h0, hh0, rfl⟩ : ∃ h0 ∈ Gal B.E, g = c * h0 := ⟨_, hg, by group⟩
      have hn : c * h0 * c⁻¹ ∈ Gal B.E := by
        rcases (cc_E (B := B) hc).2 (c * h0 * c⁻¹) with x | x
        · exact x
        · exfalso
          refine (cc_E (B := B) hc).1 ?_
          have := mul_mem (inv_mem x) hh0
          rw [show (c⁻¹ * (c * h0 * c⁻¹))⁻¹ * h0 = c by group] at this
          exact this
      rw [show c * h0 = (c * h0 * c⁻¹) * c by group, mul_smul]
      exact h.trans (samePl_smul hn _).symm
  obtain ⟨v, v', hne, hv, hv'⟩ := B.spl
  have mk : ∀ w : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ w.asIdeal → ∃ Q, Over B.p Q ∧ Q.under (𝓞 B.E) = w.asIdeal := by
    intro w hw
    obtain ⟨Q, hQ, e⟩ := exists_over w
    rw [← e, Ideal.mem_comap, map_natCast] at hw
    exact ⟨Q, ⟨hQ, hw⟩, e⟩
  obtain ⟨Q, hQ, e⟩ := mk v hv
  obtain ⟨Q', hQ', e'⟩ := mk v' hv'
  exact hne (HeightOneSpectrum.ext (e.symm.trans ((all Q hQ).symm.trans ((all Q' hQ').trans e'))))

variable {D : Datum B} (A : F0 D)

lemma mem_galoisGroup_dihedralCompositum_iff {g : AbsGaloisRat} : g ∈ Gal (D.kF ⊔ A.M) ↔ g ∈ Gal D.kF ∧ A.cc g = 0 := by
  rw [gal_sup, A.hM]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, CharactersWithLocalConditions.Gal_anti le_sup_right h.1, h.2⟩⟩

lemma mem_galoisGroup_iff_cosetClass_omega {g : AbsGaloisRat} : g ∈ Gal A.TildeCompositumField ↔ g ∈ Gal D.K ∧ A.cc g = 0 ∧ A.ω g = 1 := by
  rw [F0.TildeCompositumField, gal_sup, A.hMt]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, CharactersWithLocalConditions.Gal_anti D.hFK h.1, h.2⟩⟩

lemma K_kF {g : AbsGaloisRat} (h : g ∈ Gal D.K) : g ∈ Gal D.kF := CharactersWithLocalConditions.Gal_anti (sup_le D.hEK D.hFK) h
lemma kF_F {g : AbsGaloisRat} (h : g ∈ Gal D.kF) : g ∈ Gal D.F := CharactersWithLocalConditions.Gal_anti le_sup_right h
lemma mem_gal_kF_sup_M_of_mem_gal_Kt {g : AbsGaloisRat} (h : g ∈ Gal A.TildeCompositumField) : g ∈ Gal (D.kF ⊔ A.M) :=
  (mem_galoisGroup_dihedralCompositum_iff A).2 ⟨K_kF ((mem_galoisGroup_iff_cosetClass_omega A).1 h).1, ((mem_galoisGroup_iff_cosetClass_omega A).1 h).2.1⟩

lemma cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  have w : A.ω 1 = 1 := by
    have := A.ωmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    rcases A.ωpm 1 with e | e <;> rw [e] at this ⊢ <;> norm_num at this
  rw [mul_one, w, Int.cast_one, one_mul] at h
  exact left_eq_add.1 h

lemma conj_mem_gal_Kt {s g : AbsGaloisRat} (hs : s ∈ Gal D.K) (hg : g ∈ Gal A.TildeCompositumField) : s⁻¹ * g * s ∈ Gal A.TildeCompositumField := by
  obtain ⟨h1, h2, h3⟩ := (mem_galoisGroup_iff_cosetClass_omega A).1 hg
  have f : ∀ {x : AbsGaloisRat}, x ∈ Gal D.K → x ∈ Gal D.F := fun h => CharactersWithLocalConditions.Gal_anti D.hFK h
  refine (mem_galoisGroup_iff_cosetClass_omega A).2 ⟨mul_mem (mul_mem (inv_mem hs) h1) hs, ?_, ?_⟩
  · rw [mul_assoc, A.cocyc _ (f (inv_mem hs)) _ (f (mul_mem h1 hs)), A.cocyc _ (f h1) _ (f hs), h2, h3,
      Int.cast_one, one_mul, zero_add, ← A.cocyc _ (f (inv_mem hs)) _ (f hs), inv_mul_cancel, cc_one A]
  · rw [mul_assoc, A.ωmul _ (f (inv_mem hs)) _ (f (mul_mem h1 hs)), A.ωmul _ (f h1) _ (f hs), h3, one_mul,
      ← A.ωmul _ (f (inv_mem hs)) _ (f hs), inv_mul_cancel]
    have := A.ωmul 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    rcases A.ωpm 1 with e | e <;> rw [e] at this ⊢ <;> norm_num at this

lemma E_le_Gv₂ : B.E ≤ A.Gv := A.hE.trans A.hGv.1

lemma over_residuePrime_of_lies {P : Ideal Zb} (h : Lies P D.vv) : Over B.p P := by
  refine ⟨h.1, ?_⟩
  have := D.hvv
  rw [← h.2, Ideal.mem_comap, map_natCast] at this
  exact this

lemma xj_conj_inertia_eq_zero_of_ne {P : Ideal Zb} (hP : P.IsMaximal) (hs : LieOverSamePlace A.Gv P A.Pv) {g : AbsGaloisRat} (hg : g ∈ Ine P ⊓ Gal D.F)
    {j k : Fin B.p} (hjk : k ≠ j) : A.xj k (A.t j * g * (A.t j)⁻¹) = 0 := by
  have hLP : Lies P D.vv := ⟨hP, (samePl_mono A.hGv.1 hs).trans A.hPv.2⟩
  have hO := over_residuePrime_of_lies hLP
  have hK : g ∈ Gal A.TildeCompositumField := A.unr P hP hg
  set s := (A.t j)⁻¹ * A.t k with hs0
  have hsK : s ∈ Gal D.K := mul_mem (inv_mem (A.cos.1 j)) (A.cos.1 k)
  have hc := conj_mem_gal_Kt A hsK hK
  show A.a ((A.t k)⁻¹ * (A.t j * g * (A.t j)⁻¹) * A.t k) = 0
  rw [show (A.t k)⁻¹ * (A.t j * g * (A.t j)⁻¹) * A.t k = s⁻¹ * g * s by rw [hs0]; group]
  have hO' := over_smul hO s⁻¹
  have hsP : LieOverSamePlace D.kF (s⁻¹ • P) P := samePl_smul (inv_mem (K_kF hsK)) P
  refine A.isW.ram _ hO'.1 ?_ ?_ _ ⟨?_, mem_gal_kF_sup_M_of_mem_gal_Kt A hc⟩
  · intro hsm
    obtain ⟨P1, hP1, -, -, huniq⟩ := A.small P hLP
    have e1 := huniq P hP rfl hs
    have e2 := huniq _ hO'.1 hsP.symm hsm
    haveI := hP.isPrime
    haveI := hO'.1.isPrime
    obtain ⟨h, hh, he⟩ := CharactersWithLocalConditions.trans_primes _ P (s⁻¹ • P) (e1.symm.trans e2)
    have hsh : s * h ∈ DecompositionGroupAt P := by
      show (s * h) • P = P
      rw [mul_smul, ← he, smul_inv_smul]
    have hKh := gal_sup.1 (A.spl P hO ⟨hsh, mul_mem (CharactersWithLocalConditions.Gal_anti D.hFK hsK) (kF_F (gal_sup.1 hh).1)⟩)
    have c0 := ((A.hMt _).1 hKh.2).2.1
    rw [A.cocyc _ (CharactersWithLocalConditions.Gal_anti D.hFK hsK) _ (kF_F (gal_sup.1 hh).1), ((mem_galoisGroup_dihedralCompositum_iff A).1 hh).2, mul_zero,
      add_zero] at c0
    refine hjk (A.cos.2.1 j k (gal_sup.2 ⟨hsK, (A.hM _).2 ⟨CharactersWithLocalConditions.Gal_anti D.hFK hsK, c0⟩⟩)).symm
  · intro hco
    exact not_conj A.hc0 (over_residuePrime_of_lies A.hPv) ((samePl_mono (E_le_Gv₂ A) hs).symm.trans
      ((samePl_mono (le_sup_left : B.E ≤ D.kF) hsP).symm.trans (samePl_mono (E_le_Gv₂ A) hco)))
  · intro z
    have h := Ideal.mem_pointwise_smul_iff_inv_smul_mem (a := s⁻¹) (S := P) (x := (s⁻¹ * g * s) • z - z)
    show (s⁻¹ * g * s) • z - z ∈ s⁻¹ • P
    rw [h, inv_inv, smul_sub, ← mul_smul, show s * (s⁻¹ * g * s) = g * s by group, mul_smul]
    exact hg.1 (s • z)

end ArtinGaloisProofs.F8E_8b
