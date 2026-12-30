import Gln.ArtinConjecture.GaloisFields.Parts.Part11
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f2_21xa
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem goodJ_of_good (C : Cx D c H) {L : Type} [Field L] {y : bT D c →+* L} (h : C.Good y) :
    C.IsUnobstructedOutside C.EisensteinClosureIdeal y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  by_contra hn
  apply h3
  rw [Cx.InE, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  intro a ha
  by_contra hne
  exact hn ⟨a, ha, fun h0 => hne (RingHom.mem_ker.2 h0)⟩

theorem good_of_goodJ (C : Cx D c H) {L : Type} [Field L] {y : bT D c →+* L} (h : C.IsUnobstructedOutside C.EisensteinClosureIdeal y) :
    C.Good y := by
  obtain ⟨h1, h2, a, ha, hya⟩ := h
  refine ⟨h1, h2, fun hE => hya ?_⟩
  rw [Cx.InE, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hE
  exact RingHom.mem_ker.1 (hE ha)

theorem occurs_of_good₂ (C : Cx D c H) {L : Type} [Field L] {y : bT D c →+* L} (h : C.Good y) :
    C.OccursInDegree D.β y := h.2.1.1.2.1

section fam
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x) (hls : Function.Surjective l)

def componentOfMinimalPrime₂ (C : Cx D c H) (Q : Ideal (base l hl).T) (hQ : Q ∈ ((base l hl).OccurringPointsIdeal C).minimalPrimes)
    (Y : (base l hl).T →+* Ql B.p) (hY : Q ≤ RingHom.ker Y) (hg : C.IsUnobstructedOutside C.EisensteinClosureIdeal (Y.comp (base l hl).incl)) :
    (base l hl).GoodFamilyComponent C C.EisensteinClosureIdeal :=
  haveI : Q.IsPrime := hQ.1.1
  { Z := (base l hl).T ⧸ Q
    π := Ideal.Quotient.mk Q
    surj := Ideal.Quotient.mk_surjective
    hπ := fun _ => rfl
    comp := by rw [Ideal.mk_ker]; exact hQ
    good := ⟨Ql B.p, inferInstance, Ideal.Quotient.lift Q Y hY, by
      have e : ((Ideal.Quotient.lift Q Y hY).comp (Ideal.Quotient.mk Q)) = Y := RingHom.ext fun _ => rfl
      rw [e]; exact hg⟩ }

theorem p_ne_zero {L : Type} [Field L] [CharZero L] : (B.p : L) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : Nat.Prime B.p).ne_zero

theorem exists_fam (h64 : SimplePointIdealCorollary) (C : Cx D c H) (hC : C.FamilyComplexHypotheses) {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (y0 : bT D c →+* Ql B.p) (hy0 : IsOldFormLimitPoint χ0 y0 φ0) (hg : C.Good y0) (hov : LiesOverCharacter χ0 y0)
    (hO : ∀ n (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), EvF n χ0 φ0 f → ∀ t, f t ∈ Oof B c.Ep) :
    ∃ (Zc : (base l hl).GoodFamilyComponent C C.EisensteinClosureIdeal) (x0 : Zc.Z →+* Ql B.p), (x0.comp Zc.π).comp (base l hl).incl = y0 ∧
      IsLocalFiniteAnchorFamily C χ0 φ0 (cmpOf l hl hls Zc) := by
  obtain ⟨σ, -, hσ⟩ := hov
  obtain ⟨Y, -, hYi⟩ := lift_base (base l hl) σ y0 fun s => hσ s (l s) ((hl s _).2 rfl)
  have hYc : Y.comp (base l hl).incl = y0 := RingHom.ext hYi
  have hgJ : C.IsUnobstructedOutside C.EisensteinClosureIdeal (Y.comp (base l hl).incl) := hYc ▸ goodJ_of_good C hg
  obtain ⟨Q, ⟨hQ, hQY⟩, -⟩ := (h64 B D c H C hC C.EisensteinClosureIdeal (base l hl)).1 (Ql B.p) Y hgJ
  let Zc := componentOfMinimalPrime₂ l hl C Q hQ Y hQY hgJ
  obtain ⟨hloc, hinj, hfin, ⟨J', hiff, het⟩, hgal⟩ := (h64 B D c H C hC C.EisensteinClosureIdeal (base l hl)).2 Zc
  let x0 : Zc.Z →+* Ql B.p := Ideal.Quotient.lift Q Y hQY
  have hx0 : (x0.comp Zc.π).comp (base l hl).incl = y0 := by rw [← hYc]; rfl
  refine ⟨Zc, x0, hx0, hloc, hinj, hfin, fun g hg t t' ht => hgal g hg t t' ht, x0, ⟨?_, ?_⟩, ?_⟩
  · show IsOldFormLimitPoint χ0 ((x0.comp Zc.π).comp (base l hl).incl) φ0
    rw [hx0]; exact hy0
  · intro a
    obtain ⟨t, rfl⟩ := (cmpOf l hl hls Zc).surj a
    show ((x0.comp Zc.π).comp (base l hl).incl) t ∈ _
    rw [hx0]; exact isOldFormLimitPoint_mem hy0 hO t
  · have hpJ : ∀ a ∈ J', a * (B.p : Zc.Z) ∈ J' ⊓ (Ideal.span {(B.p : Zc.Z)}).radical := fun a ha =>
      ⟨J'.mul_mem_right _ ha, Ideal.le_radical (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))⟩
    have key : ∀ {L : Type} [Field L] [CharZero L] (y : Zc.Z →+* L) (a : Zc.Z), y a ≠ 0 → y (a * (B.p : Zc.Z)) ≠ 0 := by
      intro L _ _ y a h
      rw [map_mul, map_natCast]
      exact mul_ne_zero h p_ne_zero
    refine ⟨J' ⊓ (Ideal.span {(B.p : Zc.Z)}).radical, inf_le_right, ?_, fun L _ y => ⟨fun h => ?_, ?_⟩,
      fun a ha => het a ha.1⟩
    · obtain ⟨a, ha, hxa⟩ := (hiff (Ql B.p) x0).1 (by rw [hx0]; exact goodJ_of_good C hg)
      exact ⟨a * (B.p : Zc.Z), hpJ a ha, key x0 a hxa⟩
    · have : CharZero L := h.1
      obtain ⟨a, ha, hya⟩ := (hiff L y).1 (goodJ_of_good C h)
      exact ⟨a * (B.p : Zc.Z), hpJ a ha, key y a hya⟩
    · rintro ⟨a, ha, hya⟩
      exact good_of_goodJ C ((hiff L y).2 ⟨a, ha.1, hya⟩)

end fam

section uniq
variable (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x) (hls : Function.Surjective l)

theorem uniq (h65 : FamilyRecognition) (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (Zc : (base l hl).GoodFamilyComponent C C.EisensteinClosureIdeal)
    {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (y0 : bT D c →+* Ql B.p) (hy0 : IsOldFormLimitPoint χ0 y0 φ0) (hg : C.Good y0)
    (x0 : Zc.Z →+* Ql B.p) (hx0 : (x0.comp Zc.π).comp (base l hl).incl = y0)
    (hfin : Module.Finite (base l hl).A Zc.Z)
    (Z' : Cmp D c) (h' : IsLocalFiniteAnchorFamily C χ0 φ0 Z') :
    RingHom.ker Z'.π = RingHom.ker (cmpOf l hl hls Zc).π := by
  obtain ⟨-, hinj', -, -, x0', hx0', J, -, ⟨a0, ha0, hxa0⟩, hiff, -⟩ := h'
  obtain ⟨Φ, -, hΦi⟩ := lift_base (base l hl) (algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A) Z'.π
    fun s => Z'.compat s (l s) ((hl s _).2 rfl)
  have hΦc : Φ.comp (base l hl).incl = Z'.π := RingHom.ext hΦi
  have hincl := incl_surj (base l hl) hls
  have hpt : (x0'.comp Φ).comp (base l hl).incl = y0 := by
    rw [RingHom.comp_assoc, hΦc]; exact isOldFormLimitPoint_unique hx0'.1 hy0
  have hle : RingHom.ker Zc.π ≤ RingHom.ker Φ := by
    refine (h65 B D c H C hC C.EisensteinClosureIdeal (base l hl) Zc Z'.A Φ
      {P | ∃ (L : Type) (_ : Field L) (y : Z'.A →+* L), RingHom.ker y = P ∧ ∃ a ∈ J, y a ≠ 0} ?_ ?_ ?_).1
    · rintro P ⟨L, _, y, rfl, hy⟩
      refine ⟨L, inferInstance, y, rfl, ?_⟩
      rw [RingHom.comp_assoc, hΦc]
      exact occurs_of_good₂ C ((hiff L y).2 hy)
    · rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_sInf] at hx
      have ha0' : a0 ≠ 0 := fun h => hxa0 (by rw [h, map_zero])
      have hn : x * a0 ∈ nilradical Z'.A := by
        rw [nilradical_eq_sInf, Submodule.mem_sInf]
        intro (P : Ideal Z'.A) hP
        have : P.IsPrime := hP
        by_cases hP0 : a0 ∈ P
        · exact Ideal.mul_mem_left (P : Ideal Z'.A) x hP0
        · exact Ideal.mul_mem_right a0 (P : Ideal Z'.A) (hx P ⟨P.ResidueField, inferInstance,
            algebraMap Z'.A P.ResidueField, Ideal.ker_algebraMap_residueField (I := P), a0, ha0,
            by rw [ne_eq, Ideal.algebraMap_residueField_eq_zero]; exact hP0⟩)
      have := (mul_eq_zero.1 (IsNilpotent.eq_zero hn)).resolve_right ha0'
      rw [this]; exact Submodule.zero_mem _
    · refine ⟨Ql B.p, inferInstance, x0', by rw [hpt]; exact goodJ_of_good C hg, ?_⟩
      have e : x0'.comp Φ = x0.comp Zc.π := by
        refine RingHom.ext fun z => ?_
        obtain ⟨t, rfl⟩ := hincl z
        exact (RingHom.congr_fun hpt t).trans (RingHom.congr_fun hx0 t).symm
      rw [e]
      intro z hz
      rw [RingHom.mem_ker] at hz ⊢
      rw [RingHom.comp_apply, hz, map_zero]
  have h1 : RingHom.ker (cmpOf l hl hls Zc).π ≤ RingHom.ker Z'.π := by
    intro t ht
    rw [RingHom.mem_ker] at ht ⊢
    rw [← hΦi]
    exact RingHom.mem_ker.1 (hle (RingHom.mem_ker.2 ht))
  refine le_antisymm ?_ h1
  have hnt : Nontrivial (WeightDiamondIwasawaAlgebra D c) := nontrivial_of_ne (0 : WeightDiamondIwasawaAlgebra D c) 1 fun h =>
    zero_ne_one ((map_zero (algebraMap (WeightDiamondIwasawaAlgebra D c) Z'.A)).symm.trans ((congrArg _ h).trans (map_one _)))
  have : Nontrivial (base l hl).A := hnt
  have : Algebra.IsIntegral (base l hl).A Zc.Z := Algebra.IsIntegral.of_finite _ _
  let I : Ideal Zc.Z := (RingHom.ker Z'.π).map (cmpOf l hl hls Zc).π
  have hI : I.comap (algebraMap (base l hl).A Zc.Z) = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    obtain ⟨t, ht, hts⟩ := (Ideal.mem_map_iff_of_surjective (cmpOf l hl hls Zc).π (cmpOf l hl hls Zc).surj).1
      (Ideal.mem_comap.1 hs)
    obtain ⟨s', rfl⟩ := hls s
    have hc : (cmpOf l hl hls Zc).π (levelwiseAlgebraMap D c s') = algebraMap (base l hl).A Zc.Z (l s') :=
      (cmpOf l hl hls Zc).compat s' (l s') ((hl s' _).2 rfl)
    have hk : levelwiseAlgebraMap D c s' - t ∈ RingHom.ker (cmpOf l hl hls Zc).π := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact hc.trans hts.symm
    have h2 := h1 hk
    rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.1 ht, sub_zero, Z'.compat s' (l s') ((hl s' _).2 rfl)] at h2
    exact Ideal.mem_bot.2 (hinj' (h2.trans (map_zero _).symm))
  have hI0 := Ideal.eq_bot_of_comap_eq_bot hI
  intro t ht
  rw [RingHom.mem_ker]
  have h3 : (cmpOf l hl hls Zc).π t ∈ I := Ideal.mem_map_of_mem _ ht
  rw [hI0] at h3
  exact Ideal.mem_bot.1 h3

end uniq

theorem exists_unique_fam (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x)
    (hls : Function.Surjective l) (h64 : SimplePointIdealCorollary) (h65 : FamilyRecognition) (C : Cx D c H) (hC : C.FamilyComplexHypotheses)
    {χ0 : Arith D} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (y0 : bT D c →+* Ql B.p) (hy0 : IsOldFormLimitPoint χ0 y0 φ0) (hg : C.Good y0) (hov : LiesOverCharacter χ0 y0)
    (hO : ∀ n (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), EvF n χ0 φ0 f → ∀ t, f t ∈ Oof B c.Ep) :
    ∃ Z : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z ∧ ∀ Z' : Cmp D c, IsLocalFiniteAnchorFamily C χ0 φ0 Z' → RingHom.ker Z'.π = RingHom.ker Z.π := by
  obtain ⟨Zc, x0, hx0, hA⟩ := exists_fam l hl hls h64 C hC y0 hy0 hg hov hO
  exact ⟨cmpOf l hl hls Zc, hA, fun Z' h' => uniq l hl hls h65 C hC Zc y0 hy0 hg x0 hx0 hA.2.2.1 Z' h'⟩

end ArtinGaloisProofs.f2_21xa
