import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.InfinitelyManyPrimes
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.CharacterLocalData
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.StatementComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CompatibleSystems
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data
open scoped NumberField Pointwise
noncomputable section
namespace ArtinGaloisProofs.DihedralAutomorphy

theorem mem_sup' {k l : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ l) ↔ g ∈ Gal k ∧ g ∈ Gal l := by
  show g ∈ (k ⊔ l).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]; exact Iff.rfl

theorem under_mono' {k l : Fld} (h : k ≤ l) {P Q : Ideal Zb} (e : LieOverSamePlace l P Q) : LieOverSamePlace k P Q := by
  unfold LieOverSamePlace at e ⊢
  ext a
  exact SetLike.ext_iff.1 e (⟨⟨(a : Qb), h (a : k).2⟩,
    (IsIntegral.map (IntermediateField.inclusion h).toRingHom.toIntAlgHom a.2)⟩ : 𝓞 l)

theorem normal_field_sup {A B : Fld} (hA : AutomorphyLiftingStatement.IsGaloisOverRat₂ A) (hB : AutomorphyLiftingStatement.IsGaloisOverRat₂ B) : AutomorphyLiftingStatement.IsGaloisOverRat₂ (A ⊔ B) := fun g h hh =>
  mem_sup'.2 ⟨hA g h (mem_sup'.1 hh).1, hB g h (mem_sup'.1 hh).2⟩

theorem normal_kPrime {d1 : I1} (d2 : I2 d1) : AutomorphyLiftingStatement.IsGaloisOverRat₂ d2.k' := by
  have hE : AutomorphyLiftingStatement.IsGaloisOverRat₂ d2.E := ArtinGaloisProofs.b1_i3inf.normal_sqrtField _
  have h2 : AutomorphyLiftingStatement.IsGaloisOverRat₂ (d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) := normal_field_sup hE (ArtinGaloisProofs.b1_i3inf.normal_sqrtField _)
  have hk : AutomorphyLiftingStatement.IsGaloisOverRat₂ d2.k := normal_field_sup h2 (ArtinGaloisProofs.b1_i3inf.normal_sqrtField _)
  exact normal_field_sup hk (ArtinGaloisProofs.b1_i3inf.normal_sqrtField _)

def realF (ψ : Qb →+* ℂ) : IntermediateField ℚ Qb where
  carrier := {x | star (ψ x) = ψ x}
  mul_mem' {a b} ha hb := by
    have ha' : star (ψ a) = ψ a := ha
    have hb' : star (ψ b) = ψ b := hb
    show star (ψ (a * b)) = ψ (a * b)
    rw [map_mul, star_mul', ha', hb']
  one_mem' := by show star (ψ 1) = ψ 1; simp
  add_mem' {a b} ha hb := by
    have ha' : star (ψ a) = ψ a := ha
    have hb' : star (ψ b) = ψ b := hb
    show star (ψ (a + b)) = ψ (a + b)
    rw [map_add, star_add, ha', hb']
  zero_mem' := by show star (ψ 0) = ψ 0; simp
  algebraMap_mem' q := by
    show star (ψ (algebraMap ℚ Qb q)) = ψ (algebraMap ℚ Qb q)
    simp
  inv_mem' x hx := by
    have hx' : star (ψ x) = ψ x := hx
    show star (ψ x⁻¹) = ψ x⁻¹
    rw [map_inv₀, star_inv₀, hx']

theorem star_eq_of_sq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z ^ 2 = (r : ℂ)) : star z = z := by
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at h1 h2
  have him : z.im = 0 := by
    have e1 : z.re * z.im = 0 := by linarith
    have e2 : z.im * z.im * (z.im * z.im) = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_self_nonneg (z.re * z.im)]
    have e3 : z.im * z.im = 0 := mul_self_eq_zero.1 e2
    exact mul_self_eq_zero.1 e3
  exact Complex.conj_eq_iff_im.2 him

theorem sq_mem_real (ψ : Qb →+* ℂ) (a : ℚ) (ha : 0 ≤ a) : sq a ∈ realF ψ := by
  show star (ψ (sq a)) = ψ (sq a)
  apply star_eq_of_sq (r := (a : ℝ)) (by exact_mod_cast ha)
  rw [← map_pow, ArtinGaloisProofs.b1_i3inf.sq_sq]
  simp

theorem kp_le_realF {d1 : I1} (d2 : I2 d1) (ψ : Qb →+* ℂ) : d2.kp ≤ realF ψ := by
  unfold I2.kp
  refine sup_le ?_ ?_ <;>
  · rw [sqrtF, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact sq_mem_real ψ _ (by positivity)

theorem totallyReal_kp {d1 : I1} (d2 : I2 d1) : TotReal d2.kp := fun c ⟨φ, hφ⟩ x hx =>
  φ.injective (by rw [hφ]; exact kp_le_realF d2 φ hx)

theorem conj_fix {d1 : I1} (d2 : I2 d1) [NumberField.IsCMField d2.k] (x : d2.k) (hx : (x : Qb) ∈ d2.kp) :
    NumberField.IsCMField.complexConj d2.k x = x := by
  let ψ : Qb →+* ℂ := (IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom
  let φ : d2.k →+* ℂ := ψ.comp d2.k.val.toRingHom
  apply φ.injective
  rw [NumberField.IsCMField.complexEmbedding_complexConj]
  exact kp_le_realF d2 ψ hx

theorem nat_mem_under {F : Fld} (P : Ideal Zb) (n : ℕ) : (n : 𝓞 F) ∈ P.under (𝓞 F) ↔ (n : Zb) ∈ P := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

def SfS (k kp : Fld) [NumberField k] (B : Finset (Ideal Zb)) : Set (RamanujanSelberg.Pl k) :=
  {w | ∃ P : Ideal Zb, P.IsMaximal ∧ w.asIdeal = P.under (𝓞 k) ∧ ∃ P₀ ∈ B, LieOverSamePlace kp P P₀}

variable {k kp : Fld} [NumberField k] {B : Finset (Ideal Zb)}

theorem sfS_finite (hB : ∀ P ∈ B, P.IsMaximal) : (SfS k kp B).Finite := by
  have hl : ∀ P₀ ∈ B, ∃ ℓ : ℕ, ℓ ≠ 0 ∧ (ℓ : Zb) ∈ P₀ := fun P₀ h => by
    have := hB P₀ h
    obtain ⟨ℓ, hℓ, hm⟩ := CharactersWithLocalConditions.exists_prime_under P₀
    exact ⟨ℓ, hℓ.ne_zero, hm⟩
  choose! ℓ hℓ0 hℓ using hl
  refine Set.Finite.subset (Set.Finite.biUnion B.finite_toSet
    (fun P₀ _ => TotallyRealModularity.StableLatticeIwasawa.fin_over (F := k) (ℓ P₀) (hℓ0 P₀ ‹_›))) ?_
  rintro w ⟨P, -, hw, P₀, hP₀, hs⟩
  refine Set.mem_biUnion (x := P₀) hP₀ ?_
  show ((ℓ P₀ : ℕ) : 𝓞 k) ∈ w.asIdeal
  have h1 : ((ℓ P₀ : ℕ) : 𝓞 kp) ∈ P₀.under (𝓞 kp) := (nat_mem_under _ _).2 (hℓ P₀ hP₀)
  rw [← hs, nat_mem_under] at h1
  rw [hw, nat_mem_under]
  exact h1


theorem exists_samePl_of_mem_sfS (hle : kp ≤ k) {w : RamanujanSelberg.Pl k} (hw : w ∈ SfS k kp B) {Q : Ideal Zb}
    (hQ : Q.under (𝓞 k) = w.asIdeal) : ∃ P₀ ∈ B, LieOverSamePlace kp Q P₀ := by
  obtain ⟨P, -, hP, P₀, hP₀, hs⟩ := hw
  have e : LieOverSamePlace k Q P := hQ.trans hP
  exact ⟨P₀, hP₀, (under_mono' hle e).trans hs⟩

theorem not_samePl_of_not_mem_sfS {w : RamanujanSelberg.Pl k} (hw : w ∉ SfS k kp B) {Q : Ideal Zb} (hQm : Q.IsMaximal)
    (hQ : Q.under (𝓞 k) = w.asIdeal) : ∀ P₀ ∈ B, ¬ LieOverSamePlace kp Q P₀ :=
  fun P₀ hP₀ hs => hw ⟨Q, hQm, hQ.symm, P₀, hP₀, hs⟩

theorem natCast_not_mem_of_mem_sfS {p : ℕ} (hB : ∀ P₀ ∈ B, (p : Zb) ∉ P₀) {w : RamanujanSelberg.Pl k} (hw : w ∈ SfS k kp B) :
    (p : 𝓞 k) ∉ w.asIdeal := by
  obtain ⟨P, -, hP, P₀, hP₀, hs⟩ := hw
  intro h
  rw [hP, nat_mem_under, ← nat_mem_under (F := kp), hs, nat_mem_under] at h
  exact hB P₀ hP₀ h

theorem sfS_nonempty [NumberField kp] (hB : ∀ P ∈ B, P.IsMaximal) (hne : B.Nonempty) : (SfS k kp B).Nonempty := by
  obtain ⟨P₀, hP₀⟩ := hne
  have hm := hB P₀ hP₀
  obtain ⟨ℓ, hℓ, hmem⟩ := CharactersWithLocalConditions.exists_prime_under P₀
  have hpr : (P₀.under (𝓞 k)).IsPrime := Ideal.IsPrime.under _ _
  have hne0 : P₀.under (𝓞 k) ≠ ⊥ := by
    intro h
    have h1 : (ℓ : 𝓞 k) ∈ P₀.under (𝓞 k) := (nat_mem_under _ _).2 hmem
    rw [h, Ideal.mem_bot] at h1
    exact hℓ.ne_zero (by exact_mod_cast h1)
  exact ⟨⟨P₀.under (𝓞 k), hpr, hne0⟩, P₀, hm, rfl, P₀, hP₀, rfl⟩

theorem decomposition_inf_gal_le_of_mem_sfS [NumberField kp] (hle : kp ≤ k) {k' : Fld} (hn : AutomorphyLiftingStatement.IsGaloisOverRat₂ k')
    (hB : ∀ P₀ ∈ B, P₀.IsMaximal ∧ DecompositionGroupAt P₀ ⊓ Gal kp ≤ Gal k') {w : RamanujanSelberg.Pl k} (hw : w ∈ SfS k kp B)
    (Q : Ideal Zb) (hQm : Q.IsMaximal) (hQ : w.asIdeal = Q.under (𝓞 k)) : DecompositionGroupAt Q ⊓ Gal kp ≤ Gal k' := by
  obtain ⟨P₀, hP₀, hs⟩ := exists_samePl_of_mem_sfS hle hw hQ.symm
  have := (hB P₀ hP₀).1.isPrime
  have := hQm.isPrime
  obtain ⟨g, hg, hgQ⟩ := CharactersWithLocalConditions.trans_primes kp P₀ Q hs.symm
  intro x hx
  obtain ⟨hxD, hxk⟩ := Subgroup.mem_inf.1 hx
  have hy : g⁻¹ * x * g ∈ DecompositionGroupAt P₀ ⊓ Gal kp := by
    refine Subgroup.mem_inf.2 ⟨?_, (Gal kp).mul_mem ((Gal kp).mul_mem ((Gal kp).inv_mem hg) hxk) hg⟩
    show (g⁻¹ * x * g) • P₀ = P₀
    have hx' : x • Q = Q := hxD
    rw [mul_smul, mul_smul, ← hgQ, hx', hgQ, inv_smul_smul]
  have h1 := hn g _ ((hB P₀ hP₀).2 hy)
  have h2 : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
  rw [h2] at h1
  exact h1

theorem same_of {K L : Fld} (h : K ≤ L) {P Q : Ideal Zb}
    (H : ∀ a : 𝓞 L, (a : Qb) ∈ K → (a ∈ P.under (𝓞 L) ↔ a ∈ Q.under (𝓞 L))) : LieOverSamePlace K P Q := by
  unfold LieOverSamePlace
  ext a
  exact H ⟨⟨(a : Qb), h (a : K).2⟩,
    (IsIntegral.map (IntermediateField.inclusion h).toRingHom.toIntAlgHom a.2)⟩ (a : K).2

theorem conjugatePlace_mem_sfS {d1 : I1} {d2 : I2 d1} [NumberField.IsCMField d2.k] {B : Finset (Ideal Zb)}
    {w : RamanujanSelberg.Pl d2.k} (hw : w ∈ SfS d2.k d2.kp B) (w' : RamanujanSelberg.Pl d2.k) (hc : UnitaryTraceFormula.IsConjugatePlace w w') :
    w' ∈ SfS d2.k d2.kp B := by
  obtain ⟨P, hPm, hP, P₀, hP₀, hs⟩ := hw
  obtain ⟨Q, hQm, hQ⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.ex_over w'
  refine ⟨Q, hQm, hQ.symm, P₀, hP₀, Eq.trans (same_of (ArtinGaloisProofs.DihedralCharacterConstruction.kPlus_le_k_cocycle d2) fun a ha => ?_) hs⟩
  rw [hQ, ← hP]
  exact (hc a a (conj_fix d2 (a : d2.k) ha).symm).symm

end ArtinGaloisProofs.DihedralAutomorphy
