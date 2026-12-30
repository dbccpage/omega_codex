import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.AuxiliaryPlaces
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.CrystallineLefschetz
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields
namespace LastExtensionPlaces
variable {F₁ E₀ K F : Fld} {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime]

def PrescribedPlaces₂ (F₁ L E₀ : Fld) (W A : WeierstrassCurve Qb) (l l' : ℕ) (S : Set (Ideal Zb)) : Set (Ideal Zb) :=
  {P | P.IsMaximal ∧ P ∉ S ∧ (l : Zb) ∉ P ∧ (l' : Zb) ∉ P ∧ ¬ (Ine P ⊓ Gal F₁ ≤ Gal E₀ ∧
    ∀ g ∈ Gal F₁, (∃ a, GoodAt L W (g • P) a) ∧ ∃ a, GoodAt L A (g • P) a)}

lemma off_smul {B : Finset ℕ} {P : Ideal Zb} {g : G} (o : Off B P) : Off B (g • P) := fun p hp pp h =>
  o p hp pp (Same.nat (k := ⊥) ⟨g⁻¹, Gal_bot _, by simp [smul_smul]⟩ h)

lemma prescribedPlaces_galois_invariant {L : Fld} {W A : WeierstrassCurve Qb} {l l' : ℕ} {S : Set (Ideal Zb)} (im : ImaginaryQuadratic E₀)
    (inv : ∀ P ∈ S, ∀ g ∈ Gal F₁, g • P ∈ S) :
    ∀ P ∈ PrescribedPlaces₂ F₁ L E₀ W A l l' S, ∀ g ∈ Gal F₁, g • P ∈ PrescribedPlaces₂ F₁ L E₀ W A l l' S := by
  rintro P ⟨hP, hS, hl, hl', hb⟩ g hg
  have sm : Same F₁ (g • P) P := ⟨g⁻¹, inv_mem hg, by simp [smul_smul]⟩
  refine ⟨max_smul hP g, fun h => hS (by simpa [smul_smul] using inv _ h g⁻¹ (inv_mem hg)),
    fun h => hl (sm.nat h), fun h => hl' (sm.nat h), fun ⟨c, b⟩ => hb ⟨fun x hx => ?_, fun g' hg' => ?_⟩⟩
  · have : g * x * g⁻¹ ∈ Ine (g • P) ⊓ Gal F₁ :=
      Subgroup.mem_inf.2 ⟨mem_Ine_smul.2 (by simpa [mul_assoc] using hx.1), mul_mem (mul_mem hg hx.2) (inv_mem hg)⟩
    simpa [mul_assoc] using im.conj g (c this)
  · simpa [smul_smul] using b (g' * g⁻¹) (mul_mem hg' (inv_mem hg))

lemma prescribedPlaces_over_finite_set {L : Fld} {W A : WeierstrassCurve Qb} {l l' : ℕ} {S : Set (Ideal Zb)} (hB : T.GoodReductionBasics) (oW : IsEllipticCurveOver L W)
    (oA : IsEllipticCurveOver L A) {d : ℕ} {δ : Qb} (d0 : 0 < d) (hδ : δ ^ 2 = -(d : Qb)) (hE : E₀ = IntermediateField.adjoin ℚ {δ}) :
    ∃ B : Finset ℕ, ∀ P ∈ PrescribedPlaces₂ F₁ L E₀ W A l l' S, ¬ Off B P := by
  obtain ⟨B₁, h₁⟩ := (hB L W oW).1
  obtain ⟨B₂, h₂⟩ := (hB L A oA).1
  refine ⟨B₁ ∪ B₂ ∪ (4 * d).primeFactors, fun P ⟨hP, _, _, _, hb⟩ o => hb ⟨fun x hx => ?_, fun g _ =>
    ⟨h₁ _ (max_smul hP g) (off_smul fun p hp => o p (by simp [hp])),
      h₂ _ (max_smul hP g) (off_smul fun p hp => o p (by simp [hp]))⟩⟩⟩
  rw [hE]
  exact inertia_le_gal_adjoin_sqrt_neg d0 hδ hP (fun p hp => o p (by simp [hp])) hx.1

theorem cm_of (hK : TR K) {d : ℕ} {δ : Qb} (d0 : 0 < d) (hδ : δ ^ 2 = -(d : Qb))
    (e : E₀ = IntermediateField.adjoin ℚ {δ}) (hu : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal E₀) :
    PolarisedDeformation.CM K (K ⊔ E₀) := by
  have fE : FiniteDimensional ℚ E₀ := e ▸ IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have δ0 : δ ≠ 0 := fun z => by
    rw [z] at hδ
    have : (d : Qb) = 0 := by simpa using hδ.symm
    exact d0.ne' (by exact_mod_cast this)
  refine ⟨hK, le_sup_left, fd_sup hK.1 fE, fun g hg h hh g' h' => ?_, fun c hc z => ?_,
    fun P hP g hg => mem_Gal_sup.2 ⟨hg.2, hu P hP hg⟩⟩
  · refine mem_Gal_sup.2 ⟨mul_mem hg hh, ?_⟩
    rw [e]
    exact gal_two hδ (fun w => g' (mem_Gal_sup.2 ⟨hg, e ▸ w⟩)) fun w => h' (mem_Gal_sup.2 ⟨hh, e ▸ w⟩)
  · have a := (mem_Gal_sup.1 z).2
    rw [e, mem_Gal_adjoin, PolarisedDeformation.mh1.conj_neg d0 hδ hc] at a
    exact δ0 (self_eq_neg.1 a.symm)

theorem baseField_sup_of_split {m : ℕ} {x : Qb} {d : ℕ} {δ : Qb} (hK : TR K) (cm : PolarisedDeformation.CM K (K ⊔ E₀)) (ek : kp (K ⊔ E₀) = K)
    (nm : ¬ IsSquare m) (hx : x ∈ K ⊔ E₀) (hx2 : x ^ 2 = m) (im : ImaginaryQuadratic E₀) (h7 : d % 8 = 7) (hδ : δ ^ 2 = -(d : Qb))
    (e : E₀ = IntermediateField.adjoin ℚ {δ}) (six : SplC 2 E₀ ∧ SplC 3 E₀) (deg : 4 ≤ Module.finrank ℚ F₁)
    (FK : F₁ ≤ K) : IsAdmissibleCMField (K ⊔ E₀) := by
  have := hK.1
  refine ⟨⟨ek.symm ▸ cm, ⟨E₀, im, le_sup_right, d, δ, h7, e ▸ IntermediateField.subset_adjoin _ _ rfl, hδ⟩,
    m, x, nm, hx, hx2⟩, fun P hP h6 y hy => ?_, ?_⟩
  · rw [ek] at hy
    have h23 : (2 : Zb) ∈ P ∨ (3 : Zb) ∈ P := hP.isPrime.mem_or_mem (by norm_num; exact h6)
    refine mem_Gal_sup.2 ⟨hy.2, ?_⟩
    rcases h23 with h | h
    · exact six.1 P hP (by exact_mod_cast h) hy.1
    · exact six.2 P hP (by exact_mod_cast h) hy.1
  · rw [ek]
    exact deg.trans (IntermediateField.finrank_le_of_le_right FK)

open Polynomial in
theorem cmp_at {A : WeierstrassCurve Qb} {e' e₁ : ℕ → Fin 2 → Pt A} {ρ : Rep 2 ℤ_[l]}
    {ρ' : Rep 2 ℤ_[l']} {ρ₁ : Rep 2 ℤ_[l]} (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hDU : T.DualReductionDictionary) (o : IsEllipticCurveOver K A)
    (t' : Tate K A e' ρ') (t₁ : Tate K A e₁ ρ₁) (iso : Iso (Gal K) (AutomorphyLiftingStatement.red (du ρ₁)) (AutomorphyLiftingStatement.red (du ρ)))
    {P : Ideal Zb} (hP : P.IsMaximal) {a : ℤ} (ga : GoodAt K A P a) (nl : (l : Zb) ∉ P) (nl' : (l' : Zb) ∉ P)
    {φ : G} (hφ : IsFrob K P φ) : ∃ H : ℤ[X], (du ρ' φ⁻¹).val.charpoly = H.map (Int.castRingHom _) ∧
      (AutomorphyLiftingStatement.red (du ρ) φ⁻¹).val.charpoly = H.map (Int.castRingHom _) := by
  obtain ⟨-, f'⟩ := hT l' K A e' ρ' P a o t' hP ga nl'
  obtain ⟨-, f₁⟩ := hT l K A e₁ ρ₁ P a o t₁ hP ga nl
  have h' := cp hDU (((hX K A o).2.2.2.2 l').2 e' ρ' t').1 hφ.1 (f' φ hφ).1 (by exact_mod_cast (f' φ hφ).2.1)
  have h₁ := cp hDU (((hX K A o).2.2.2.2 l).2 e₁ ρ₁ t₁).1 hφ.1 (f₁ φ hφ).1 (by exact_mod_cast (f₁ φ hφ).2.1)
  exact ⟨_, h', (charpoly_eq_of_iso iso (inv_mem hφ.1)).trans (charpoly_red _ h₁)⟩

theorem has_of {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]} (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics)
    (hT : T.TateModuleGoodReduction) (hDU : T.DualReductionDictionary) (o : IsEllipticCurveOver K W) (t : Tate K W e ρ) : Has K (du ρ) := by
  obtain ⟨B, hB'⟩ := (hB K W o).1
  have hom := (((hX K W o).2.2.2.2 l).2 e ρ t).1
  refine ⟨B ∪ {l}, fun P hP off φ hφ => ?_⟩
  obtain ⟨a, ga⟩ := hB' P hP fun p hp => off p (Finset.mem_union_left _ hp)
  have nl : (l : Zb) ∉ P := off l (by simp) Fact.out
  have f := ((hT l K W e ρ P a o t hP ga nl).2 φ hφ).1
  have inv : (ρ φ⁻¹)⁻¹ = ρ φ := by
    have h1 : ρ 1 = 1 := by simpa using hom 1 (one_mem _) 1 (one_mem _)
    have h2 := hom φ hφ.1 φ⁻¹ (inv_mem hφ.1)
    rw [mul_inv_cancel, h1] at h2
    exact inv_eq_of_mul_eq_one_left h2.symm
  refine ⟨a, ?_, ((hB K W o).2 P a hP ga).2.2.1⟩
  rw [((hDU l ⊤ ρ).1 φ).1, inv, f]
  simp
end LastExtensionPlaces
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule EllipticTateModule.SolubleExtensionBadPlaces ModularityOverCMFields.LastExtensionPlaces
open PolarisedDeformation (kp Spl)
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.M

theorem finOf (hc : UnitarySimilitudeShimura.HasCoh) : FinalFieldExtensionImplication := by
  intro hGen hIm _ hSeed hR p₀ p0
  have hX := L.existenceProperty
  have hB := L.goodReductionBasics₂
  have hT := L.tateModuleGoodReduction₂
  have hD := L.tateDeterminantCyclotomic_holds
  have hU : T.ResiduallyTrivialInertiaUnipotent := uni'
  have hC : T.GoodReductionCrystalline := crys hc L.cheb weierstrassProjectiveModel_holds L.pm L.existenceProperty L.goodReductionBasics₂ L.tateModuleGoodReduction₂ L.tateDeterminantCyclotomic_holds L.n2
  have hDU : T.DualReductionDictionary := du'
  obtain ⟨C₁, hC₁⟩ := monomialImageBigPersists_of ine
  obtain ⟨C₂, hC₂⟩ := hGen p₀ p0
  obtain ⟨C₃, hC₃⟩ := fullImagePersists_of hX hD ine dck adequate₂
  refine ⟨C₁ + C₂ + C₃ + 51, fun C l l' _ _ F₁ E₀ M W A ρ ρ' θ S h1 h2 h3 h4 pre => ?_⟩
  have hl : l ≠ 2 := by omega
  have hl' : l' ≠ 2 := by omega
  obtain ⟨⟨e, t⟩, ⟨e', t'⟩⟩ := pre.tate
  obtain ⟨oW, oA⟩ := pre.ovr
  obtain ⟨d, δ, h7, hδ, hE⟩ := pre.im
  obtain ⟨M₀, imM, hM⟩ := pre.gal
  have d0 : 0 < d := by omega
  have im : ImaginaryQuadratic E₀ := ⟨d, δ, d0, hδ, hE⟩
  have fE := im.fd
  let L : Fld := F₁ ⊔ E₀
  let U := PrescribedPlaces₂ F₁ L E₀ W A l l' S
  have invU : ∀ P ∈ U, ∀ g ∈ Gal F₁, g • P ∈ U := prescribedPlaces_galois_invariant im pre.inv
  obtain ⟨B₁, hB₁⟩ : ∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P := prescribedPlaces_over_finite_set hB oW oA d0 hδ hE
  obtain ⟨B₂, hB₂⟩ := pre.fin
  let B : Finset ℕ := (B₁ ∪ B₂ ∪ {l, l'}).filter Nat.Prime
  have offB : ∀ P : Ideal Zb, (P ∈ U ∨ P ∈ S ∨ (l : Zb) ∈ P ∨ (l' : Zb) ∈ P) → ¬ Off B P := by
    intro P h o
    have o' : ∀ p ∈ B₁ ∪ B₂ ∪ {l, l'}, p.Prime → (p : Zb) ∉ P := fun p hp pp =>
      o p (Finset.mem_filter.2 ⟨hp, pp⟩) pp
    rcases h with h | h | h | h
    · exact hB₁ P h fun p hp => o' p (by simp [hp])
    · exact hB₂ P h fun p hp => o' p (by simp [hp])
    · exact o' l (by simp) Fact.out h
    · exact o' l' (by simp) Fact.out h
  have tf₁ := (hX L W oW).2.2.2.1 l (NeZero.ne _)
  have tf₂ := (hX L A oA).2.2.2.1 l' (NeZero.ne _)
  have lp : 0 < l ^ 2 := pow_pos (Fact.out : l.Prime).pos 2
  have lp' : 0 < l' ^ 2 := pow_pos (Fact.out : l'.Prime).pos 2
  have lq : 0 < l := (Fact.out : l.Prime).pos
  have lq' : 0 < l' := (Fact.out : l'.Prime).pos
  let X₀ : Fld := tf L W l ⊔ tf L A l' ⊔ cyc (l ^ 2) ⊔ cyc (l' ^ 2) ⊔ cyc l ⊔ cyc l'
  have fX₀ : FiniteDimensional ℚ X₀ :=
    fd_sup (fd_sup (fd_sup (fd_sup (fd_sup tf₁.1 tf₂.1) (fd_cyc lp)) (fd_cyc lp')) (fd_cyc lq)) (fd_cyc lq')
  have LX₀ : tf L W l ≤ X₀ := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have LL₀ : L ≤ tf L W l := le_sup_left
  obtain ⟨X, X₀X, fX, gX⟩ := hR.2.2.2.2 F₁ X₀ fX₀ ((le_sup_left.trans LL₀).trans LX₀)
  obtain ⟨K, sK, tK, hK⟩ := exK (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) pre.tr fX gX U B (by simp [B]) invU
  have FK : F₁ ≤ K := sK.1
  have fK : FiniteDimensional ℚ K := sK.2.1
  have GK : Gal K ≤ Gal F₁ := Gal_anti FK
  have locS : ∀ P ∈ S, loc K P = loc F₁ P := fun P hP =>
    (hK P (pre.max P hP).1 (offB P (.inr (.inl hP)))).2 fun h => h.2.1 hP
  have locl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P = loc F₁ P := fun P hP h =>
    (hK P hP (offB P (.inr (.inr (.inl h))))).2 fun w => w.2.2.1 h
  have locl' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∈ P → loc K P = loc F₁ P := fun P hP h =>
    (hK P hP (offB P (.inr (.inr (.inr h))))).2 fun w => w.2.2.2.1 h
  have locU : ∀ P ∈ U, loc K P ≤ Gal X := fun P hP => by
    rw [(hK P hP.1 (offB P (.inl hP))).1 hP]; exact inf_le_right
  have ML : Gal M ≤ Gal L := Gal_anti pre.qd.le
  have hgood : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (∃ a, GoodAt L W P a) ∧ (∃ a, GoodAt L A P a) ∧
      Ine P ⊓ Gal F₁ ≤ Gal E₀ := fun P hP hn => by
    by_cases a : P ∈ S
    · exact ⟨(pre.good P hP (.inl a)).1, (pre.good P hP (.inl a)).2, fun x hx =>
        (pre.max P a).2 ⟨Ine_le_Dec P hx.1, hx.2⟩⟩
    by_cases b : (l : Zb) ∈ P
    · exact ⟨(pre.good P hP (.inr (.inl b))).1, (pre.good P hP (.inr (.inl b))).2, fun x hx =>
        (mem_Gal_sup.1 (pre.spl.1 P hP b (Ine_le_Dec P hx.1))).2⟩
    by_cases c : (l' : Zb) ∈ P
    · exact ⟨(pre.good P hP (.inr (.inr c))).1, (pre.good P hP (.inr (.inr c))).2, fun x hx =>
        (mem_Gal_sup.1 (ML (pre.spl.2 P hP c (Ine_le_Dec P hx.1)))).2⟩
    obtain ⟨w₁, w₂⟩ := not_not.1 fun w => hn ⟨hP, a, b, c, w⟩
    have := w₂ 1 (one_mem _)
    rw [one_smul] at this
    exact ⟨this.1, this.2, w₁⟩
  let Fd' : Fld := K ⊔ E₀
  have fF : FiniteDimensional ℚ Fd' := fd_sup fK fE
  have LF : L ≤ Fd' := sup_le_sup_right FK _
  have KF : K ≤ Fd' := le_sup_left
  have GF : Gal Fd' ≤ Gal K := Gal_anti KF
  have goodF : ∀ {V : WeierstrassCurve Qb}, IsEllipticCurveOver L V → ∀ P : Ideal Zb, P.IsMaximal → (∃ a, GoodAt L V P a) →
      ∃ a, GoodAt Fd' V P a := fun {V} o P hP ⟨a, ga⟩ => (((hB L V o).2 P a hP ga).2.2.2 Fd' LF fF).1
  have unrE : ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal E₀ := fun P hP x hx => by
    by_cases a : P ∈ U
    · have hx' := locU P a ⟨Ine_le_Dec P hx.1, hx.2⟩
      exact (mem_Gal_sup.1 (Gal_anti (LL₀.trans (LX₀.trans X₀X)) hx')).2
    · exact (hgood P hP a).2.2 ⟨hx.1, GK hx.2⟩
  have cmK := cm_of tK d0 hδ hE unrE
  obtain ⟨cF, ek⟩ := hR.2.2.2.1 K E₀ tK im
  have bsF : IsAdmissibleCMField Fd' := by
    obtain ⟨m, x, a, b, c⟩ := pre.real
    exact baseField_sup_of_split tK cmK ek a (LF b) c im h7 hδ hE pre.six pre.deg FK
  have splF : SplC l Fd' := spl_up pre.spl.1 locl
  have eFM : Fd' ⊔ M = K ⊔ (E₀ ⊔ M₀) := by
    rw [hM]
    exact le_antisymm (sup_le (sup_le le_sup_left (le_sup_left.trans le_sup_right))
      (sup_le (sup_le (FK.trans le_sup_left) (le_sup_left.trans le_sup_right)) (le_sup_right.trans le_sup_right)))
      (sup_le (le_sup_left.trans le_sup_left) (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)))
  have splFM : SplC l' (Fd' ⊔ M) := by
    have h := pre.spl.2
    rw [hM, sup_assoc] at h
    rw [eFM]
    exact spl_up h locl'
  obtain ⟨P₀, hP₀, s, hs, hsM⟩ := pre.out
  have sK' : s ∈ Gal K := by
    have : s ∈ loc K P₀ := (locS P₀ hP₀) ▸ (⟨hs.1, (mem_Gal_sup.1 hs.2).1⟩ : s ∈ loc F₁ P₀)
    exact this.2
  have sF : s ∈ Gal Fd' := mem_Gal_sup.2 ⟨sK', (mem_Gal_sup.1 hs.2).2⟩
  have tF := tate_mono LF t
  have tF' := tate_mono LF t'
  have oWF := isEllipticCurveOver_mono LF fF oW
  have oAF := isEllipticCurveOver_mono LF fF oA
  have homL' := (((hX L A oA).2.2.2.2 l').2 e' ρ' t').1
  have homF := (((hX Fd' W oWF).2.2.2.2 l).2 e ρ tF).1
  have homF' := (((hX Fd' A oAF).2.2.2.2 l').2 e' ρ' tF').1
  obtain ⟨fullF, big⟩ := hC₃ l L Fd' W e ρ (by omega) oW t pre.full LF fF splF
  have big' : EllipticTateModule.HasBigImageWithConjugation Fd' ρ' := hC₁ l' L M Fd' ρ' θ (by omega) pre.qd homL' (hD l' L A e' ρ' oA t') pre.cm pre.mon LF fF
    splFM ⟨s, sF, hsM⟩
  obtain ⟨qd', cm', mon'⟩ : IsQuadraticExtensionFld Fd' (Fd' ⊔ M) ∧ IsCMTypeCharacter Fd' (Fd' ⊔ M) θ ∧ Mon Fd' (Fd' ⊔ M) (fun g => um l' (θ g)) (md ρ') := by
    obtain ⟨a, b⟩ := (li2 ine).2.2 l' L M Fd' θ pre.qd LF fF ⟨s, sF, hsM⟩
    exact ⟨a, (b pre.cm).1, (b pre.cm).2 _ _ pre.mon ⟨1, fun h _ => by simp⟩⟩
  have XW : Gal X ≤ Gal (tf L W l) := Gal_anti (LX₀.trans X₀X)
  have XA : Gal X ≤ Gal (tf L A l') := Gal_anti ((le_sup_right.trans (le_sup_left.trans (le_sup_left.trans
    (le_sup_left.trans le_sup_left)))).trans X₀X)
  have Xc : Gal X ≤ Gal (cyc (l ^ 2)) := Gal_anti ((le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))).trans X₀X)
  have Xc' : Gal X ≤ Gal (cyc (l' ^ 2)) := Gal_anti ((le_sup_right.trans (le_sup_left.trans le_sup_left)).trans X₀X)
  have Xd : Gal X ≤ Gal (cyc l) := Gal_anti ((le_sup_right.trans le_sup_left).trans X₀X)
  have Xd' : Gal X ≤ Gal (cyc l') := Gal_anti (le_sup_right.trans X₀X)
  have XE : Gal X ≤ Gal E₀ := fun x hx => (mem_Gal_sup.1 (Gal_anti LL₀ (XW hx))).2
  have locF : ∀ P ∈ U, loc Fd' P ≤ Gal X := fun P hP x hx => locU P hP ⟨hx.1, GF hx.2⟩
  have tg₁ : TotallyRealModularity.ModularityLiftingTarget Fd' Fd' U (du ρ) := tg hX hT hD hU hC hDU hl fF oWF tF
    (fun P hP hn => goodF oW P hP (hgood P hP hn).1)
    (fun P hP => ⟨hP.1, hP.2.2.1, fun g hg => md_eq_one_of_mem_gal_torsionField hX oW t (XW (locF P hP hg))⟩) (by rwa [sup_idem])
  have tg₂ : TotallyRealModularity.ModularityLiftingTarget Fd' Fd' U (du ρ') := tg hX hT hD hU hC hDU hl' fF oAF tF'
    (fun P hP hn => goodF oA P hP (hgood P hP hn).2.1)
    (fun P hP => ⟨hP.1, hP.2.2.2.1, fun g hg => md_eq_one_of_mem_gal_torsionField hX oA t' (XA (locF P hP hg))⟩) (by rwa [sup_idem])
  have sp0 : SplC p₀ Fd' := spl_up pre.gen.1 fun P hP h => locS P (pre.gen.2 P hP h)
  have gen₁ : Gen Fd' (AutomorphyLiftingStatement.red (du ρ)) := hC₂ l Fd' W e ρ (by omega) oWF tF sp0 fun P hP h =>
    goodF oW P hP (pre.good P hP (.inl (pre.gen.2 P hP h))).1
  have gen₂ : Gen Fd' (AutomorphyLiftingStatement.red (du ρ')) := hC₂ l' Fd' A e' ρ' (by omega) oAF tF' sp0 fun P hP h =>
    goodF oA P hP (pre.good P hP (.inl (pre.gen.2 P hP h))).2
  have cFM : IsCMNumberField₃ (Fd' ⊔ M) := by
    have e₁ : Fd' ⊔ M = Fd' ⊔ M₀ := by rw [eFM, ← sup_assoc]
    rw [e₁]
    exact ((hR.2.2.1 Fd' cF).2.2.2.2.1 M₀ imM).1
  have nrm : ∀ s ∈ Gal (kp Fd'), ∀ g ∈ Gal (Fd' ⊔ M), s * g * s⁻¹ ∈ Gal (Fd' ⊔ M) := fun a ha g hg => by
    have e₁ : Fd' ⊔ M = Fd' ⊔ M₀ := by rw [eFM, ← sup_assoc]
    rw [e₁] at hg ⊢
    obtain ⟨g₁, g₂⟩ := mem_Gal_sup.1 hg
    exact mem_Gal_sup.2 ⟨(hR.2.2.1 Fd' cF).2.2.2.1 a ha g g₁, by simpa using imM.conj a⁻¹ g₂⟩
  have img₁ : ImA Fd' (AutomorphyLiftingStatement.red (du ρ)) := (hIm l Fd' ρ homF).1 fullF
  have img₂ : ImB Fd' (AutomorphyLiftingStatement.red (du ρ')) := (hIm l' Fd' ρ' homF').2 _ θ hl' qd' nrm splFM cm' mon'
  have lv₁ : IsAuxiliaryLevelPlaceSet l Fd' U := ⟨fun P h => h.1, fun P h => h.2.2.1, ⟨B₁, hB₁⟩,
    fun P h g hg => invU P h g (GK (ek ▸ hg)),
    fun P h x hx => mem_Gal_sup.2 ⟨(ek ▸ hx : x ∈ loc K P).2, XE (locU P h (ek ▸ hx))⟩, fun P h => (locF P h).trans Xc,
    l', Fact.out, by omega, fun w => pre.ne w.symm, fun P h => ⟨h.2.2.2.1, (locF P h).trans Xd'⟩⟩
  have lv₂ : IsAuxiliaryLevelPlaceSet l' Fd' U := ⟨fun P h => h.1, fun P h => h.2.2.2.1, ⟨B₁, hB₁⟩,
    fun P h g hg => invU P h g (GK (ek ▸ hg)),
    fun P h x hx => mem_Gal_sup.2 ⟨(ek ▸ hx : x ∈ loc K P).2, XE (locU P h (ek ▸ hx))⟩, fun P h => (locF P h).trans Xc',
    l, Fact.out, by omega, pre.ne, fun P h => ⟨h.2.2.1, (locF P h).trans Xd⟩⟩
  obtain ⟨eA, ρA, tA⟩ := ((hX L A oA).2.2.2.2 l).1
  obtain ⟨Y, hY⟩ := pre.iso eA ρA tA
  have iso : Iso (Gal Fd') (AutomorphyLiftingStatement.red (du ρA)) (AutomorphyLiftingStatement.red (du ρ)) := ((hDU l (Gal Fd') ρA).2.2 (md ρ)
    ⟨Y, fun h hh => hY h (Gal_anti LF hh)⟩ ρ ⟨1, fun h _ => by simp⟩)
  have unr' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∉ P → Unram Fd' P (md ρ') := fun P hP hn g hg => by
    by_cases a : P ∈ U
    · exact md_eq_one_of_mem_gal_torsionField hX oA t' (XA (locF P a ⟨Ine_le_Dec P hg.1, hg.2⟩))
    · obtain ⟨b, gb⟩ := goodF oA P hP (hgood P hP a).2.1
      simp [md, (hT l' Fd' A e' ρ' P b oAF tF' hP gb hn).1 g hg]
  obtain ⟨θ', σ, T', h₁, h₂⟩ := hSeed l' Fd' (Fd' ⊔ M) ρ' θ hl' cF cFM qd' splFM cm' pre.conjugationSwapsPlaces₂ homF'
    (hD l' Fd' A e' ρ' oAF tF') mon' unr'
  refine ⟨Fd', U, LF, ⟨bsF, ⟨⟨h3, splF⟩, ⟨h4, spl_mono le_sup_left splFM⟩⟩, ⟨lv₁, lv₂⟩,
    ⟨⟨⟨tg₁.rep, tg₁.det, tg₁.unr, tg₁.box, .inl img₁, gen₁⟩, tg₁.triv, tg₁.uni⟩,
      ⟨⟨tg₂.rep, tg₂.det, tg₂.unr, tg₂.box, .inr img₂, gen₂⟩, tg₂.triv, tg₂.uni⟩⟩,
    fun P hP hn nl nl' φ hφ => ?_, ⟨_, θ', σ, T', h₁, h₂⟩, has_of hX hB hT hDU oWF tF, has_of hX hB hT hDU oAF tF'⟩,
    fun P hP => ?_⟩
  · obtain ⟨a, ga⟩ := goodF oA P hP (hgood P hP hn).2.1
    exact cmp_at hX hT hDU oAF tF' (tate_mono LF tA) iso hP ga nl nl' hφ
  · have hm := pre.max P hP
    refine ⟨fun x hx => mem_Gal_sup.2 ⟨((locS P hP).symm ▸ hx : x ∈ loc K P).2, hm.2 hx⟩, fun x hx => ?_, fun h => h.2.1 hP⟩
    have hx' : x ∈ loc K P := ek ▸ hx
    exact mem_Gal_sup.2 ⟨hx'.2, hm.2 ((locS P hP) ▸ hx')⟩
end ModularityOverCMFields.M
end
end
