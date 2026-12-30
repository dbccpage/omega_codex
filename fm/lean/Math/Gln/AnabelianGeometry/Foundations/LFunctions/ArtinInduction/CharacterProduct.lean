import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.CharacterFactorisation
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem isHecke_empty_eq_one_of_isLocU {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    {chη : Ide ka K →* Rˣ} (h : IsHecke ∅ chη) {y : B.HPlace ka K} {X : Ide ka K} (hX : IsLocU y X) :
    chη X = 1 := by
  refine h.2.2 X (fun v => ?_) (by simp)
  by_cases hv : v = y
  · subst hv; exact hX.2
  · rw [hX.1 v hv]; simp

theorem isHecke_empty_eq_one_of_valuation_eq_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    {chη : Ide ka K →* Rˣ} (h : IsHecke ∅ chη) {X : Ide ka K}
    (hX : ∀ v : B.HPlace ka K, v.1.valuation ((X : B.HPlace ka K → Kˣ) v : K) = 1) : chη X = 1 :=
  h.2.2 X hX (by simp)

theorem isHecke_mul_of_isHecke_empty {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    {M : Finset (B.HPlace ka K)} {chη ch1 : Ide ka K →* Rˣ} (he : IsHecke ∅ chη) (h1 : IsHecke M ch1) :
    IsHecke M (chη * ch1) := by
  obtain ⟨n1, hn1, h1n⟩ := he.1
  obtain ⟨n2, hn2, h2n⟩ := h1.1
  refine ⟨⟨n1 * n2, Nat.mul_pos hn1 hn2, fun x => ?_⟩, fun x hx => ?_, fun x hu hM => ?_⟩
  · rw [MonoidHom.mul_apply, mul_pow, pow_mul, h1n x, one_pow, mul_comm n1 n2, pow_mul, h2n x,
      one_pow, one_mul]
  · rw [MonoidHom.mul_apply, he.2.1 x hx, h1.2.1 x hx, one_mul]
  · rw [MonoidHom.mul_apply, he.2.2 x hu (by simp), h1.2.2 x hu hM, one_mul]

theorem conductor_mul_of_unramified {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    {M : Finset (B.HPlace ka K)} {chη ch1 : Ide ka K →* Rˣ} (he : IsHecke ∅ chη) :
    HeckeConductorPlaces M (chη * ch1) = HeckeConductorPlaces M ch1 := by
  unfold HeckeConductorPlaces
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨X, hX, hne⟩; refine ⟨X, hX, ?_⟩
    rwa [MonoidHom.mul_apply, isHecke_empty_eq_one_of_isLocU he hX, one_mul] at hne
  · rintro ⟨X, hX, hne⟩; refine ⟨X, hX, ?_⟩
    rwa [MonoidHom.mul_apply, isHecke_empty_eq_one_of_isLocU he hX, one_mul]

theorem twistedNormPullbackAtConductor_of (hSourceGaloisDataForLargePrimes : HeckeCharacterPullback) (hEta : UnramifiedHeckeCharOfGaloisChar) (hNC : ConductorOfNormPullback) (hCnt : SumResidueDegreesEqIndex) (hFin : FunctionFieldDivisorFiniteness) :
    TwistedNormPullbackAtConductor := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK' r hcard
    hfin j pi' hpi' hMf
  have hK := hEnv.1
  have hpi := hEnv.2.2.2
  have hHo : IsOpen ((preimageSubgroupGalois N C : Subgroup (HE.GK K)) : Set (HE.GK K)) :=
    Subgroup.isOpen_mono (fun g hg => by
      show QuotientGroup.mk' N g ∈ C
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]; exact C.one_mem) hNo
  obtain ⟨hfd, hsep, -, -⟩ := OpenSubgroupFixedField₄.fixedField_open_subgroup_isFunctionField p ka K hK (preimageSubgroupGalois N C) hHo
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) p :=
    charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).injective p
  have : CharP ka' p := ((algebraMap ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).charP_iff_charP p).mpr inferInstance
  have hcnt := hCnt l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH ka' hK' r hcard
    hfin j pi' hpi'
  have hS : {w : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | ∃ v ∈ M, placeLiesOver₃ v w}.Finite := by
    have : {w : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | ∃ v ∈ M, placeLiesOver₃ v w} =
        ⋃ v ∈ (M : Set (B.HPlace ka K)), {w | placeLiesOver₃ v w} := by ext w; simp
    rw [this]; exact M.finite_toSet.biUnion fun v _ => (hcnt v).1
  have hM1 : ∀ w, w ∈ hS.toFinset ↔ ∃ v ∈ M, PlaceLiesOver₄ w v := fun w => by
    rw [Set.Finite.mem_toFinset]; rfl
  obtain ⟨ch1, hH1, hRel, hOrd, hLoc⟩ := hSourceGaloisDataForLargePrimes l p hp hlp ka K hK pi hpi (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) hfd hsep
    ka' hK' pi' hpi' M hS.toFinset hM1 ch hH
  obtain ⟨chη, hHη, hvη, hoη⟩ := hEta l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH
    ka' hK' r hcard hfin j pi' hpi'
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hlN.to_subgroup C)
  have hNC1 := hNC l p hp hlp ka K g K0 om ψ pi hEnv N hNo hNi hlN C hC η M ch hH ka' hK' r hcard
    hfin j pi' hpi' hMf hS.toFinset ch1 hH1 hM1 hLoc
  refine ⟨hS.toFinset, chη * ch1, a, ⟨⟨isHecke_mul_of_isHecke_empty hHη hH1, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x y hxy
    rw [hM1]
    constructor
    · rintro ⟨v, hv, hvy⟩
      have : v = x := Subtype.ext (hvy.symm.trans hxy)
      exact this ▸ hv
    · intro hx; exact ⟨x, hx, hxy⟩
  · intro x y hxy; rw [conductor_mul_of_unramified hHη]; exact hNC1 x y hxy
  · intro x y hxy hx
    rw [hMf] at hx
    have hy : y ∉ hS.toFinset := fun hy => by
      obtain ⟨v, hv, hvy⟩ := (hM1 y).mp hy
      exact hx ((Subtype.ext (hvy.symm.trans hxy) : v = x) ▸ hv)
    obtain ⟨r1, hr1, hv1⟩ := hRel y hy x hxy
    have hdx : 1 ≤ x.deg := one_le_place_deg₂ (hFin ka K hK) x
    have hq : 2 ≤ Nat.card ka := Finite.one_lt_card
    have he : r * y.deg = x.deg * r1 := by
      rw [hcard, ← pow_mul] at hr1; exact Nat.pow_right_injective hq hr1
    have hf : r * y.deg / x.deg = r1 := by rw [he, Nat.mul_div_cancel_left r1 hdx]
    have hv1' : ch1 (piE pi' (Finsupp.single y 1)) = ch (piE pi (Finsupp.single x 1)) ^ r1 := hv1
    rw [hf, MonoidHom.mul_apply, Units.val_mul, hvη y, hv1', Units.val_pow_eq_pow_val]
  · intro y hy x hxy a' hva jumpPattern_of_ne X hX hXa Y hY hYa
    rw [MonoidHom.mul_apply, isHecke_empty_eq_one_of_isLocU hHη hX, one_mul]
    exact hLoc y hy x hxy a' hva jumpPattern_of_ne X hX hXa Y hY hYa
  · intro X
    have h1 : ch1 X ^ orderOf ch = 1 := hOrd (orderOf ch) (fun x => by
      rw [← MonoidHom.pow_apply, pow_orderOf_eq_one]; rfl) X
    have h2 : chη X ^ (l ^ a) = 1 := by rw [← ha]; exact hoη X
    rw [MonoidHom.mul_apply, mul_pow, pow_mul (ch1 X), h1, one_pow, mul_one, mul_comm, pow_mul, h2,
      one_pow]

end FunctionFieldLFunctionRoots
end G
end PadicSections
