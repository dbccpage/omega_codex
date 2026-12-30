import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.InvolutionIsMinusOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace S3FrobA

open LiftFamilyAction InvolutionKummerRestriction

theorem push_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] (s : B.ConstantPreservingAut₃ K F)
    (V : B.HPlace K F) (e : F) (h : V.1.valuation (s.σ.symm e) < 1) :
    (B.HPlace.push s V).1.valuation e < 1 := by
  have := (B.HPlace.push_lt_iff s V e 1).2 (by simpa using h)
  simpa using this

section Restr
variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} {C : KCurve Om F f} {p : ℕ}

def liftRestriction₂ {τ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (h : S3Lifts C p τ t) :
    B.ConstantPreservingAut₃ Om F where
  σ := restr t (keep h) (keep (lifts_symm h))
  keep c := ⟨τ c, by
    apply (algebraMap F (S3M Om F E p)).injective
    rw [restr_spec, h.1]⟩
  keep_symm c := ⟨τ.symm c, by
    rw [RingEquiv.symm_apply_eq]
    apply (algebraMap F (S3M Om F E p)).injective
    rw [restr_spec, h.1, RingEquiv.apply_symm_apply]⟩

theorem liftRestriction_spec {τ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (h : S3Lifts C p τ t)
    (a : F) : algebraMap F (S3M Om F E p) ((liftRestriction₂ h).σ a) = t (algebraMap F (S3M Om F E p) a) :=
  restr_spec _ _ _ a

theorem liftRestriction_algebraMap {τ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (h : S3Lifts C p τ t)
    (c : Om) : (liftRestriction₂ h).σ (algebraMap Om F c) = algebraMap Om F (τ c) := by
  apply (algebraMap F (S3M Om F E p)).injective
  rw [liftRestriction_spec, h.1]

theorem liftRestriction_x {τ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (h : S3Lifts C p τ t) :
    (liftRestriction₂ h).σ C.x = C.x := by
  apply (algebraMap F (S3M Om F E p)).injective
  rw [liftRestriction_spec, h.2.1]

theorem liftRestriction_y {τ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (h : S3Lifts C p τ t) :
    (liftRestriction₂ h).σ C.y = C.y := by
  apply (algebraMap F (S3M Om F E p)).injective
  rw [liftRestriction_spec, h.2.2]

end Restr

section Pts
variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem symm_c {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ) (c : K) :
    s.σ.symm (algebraMap K F (τ c)) = algebraMap K F c := by
  rw [RingEquiv.symm_apply_eq, hs.1]

theorem symm_x {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ) :
    s.σ.symm C.x = C.x := by
  rw [RingEquiv.symm_apply_eq, hs.2.1]

theorem symm_y {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ) :
    s.σ.symm C.y = C.y := by
  rw [RingEquiv.symm_apply_eq, hs.2.2]

theorem at_push {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ)
    (V : B.HPlace K F) (a b : K) (h : C.IsFirstChartPoint V a b) : C.IsFirstChartPoint (B.HPlace.push s V) (τ a) (τ b) := by
  refine ⟨push_lt_one s V _ ?_, push_lt_one s V _ ?_⟩
  · rw [map_sub, symm_x hs, symm_c hs]; exact h.1
  · rw [map_sub, symm_y hs, symm_c hs]; exact h.2

theorem secondChart_at_push_of_lifts {C : KCurve K F f} {s : B.ConstantPreservingAut₃ K F} {τ : K ≃+* K} (hs : C.Lifts τ s.σ)
    (g : ℕ) (V : B.HPlace K F) (u w : K) (h : C.IsSecondChartPoint g V u w) :
    C.IsSecondChartPoint g (B.HPlace.push s V) (τ u) (τ w) := by
  refine ⟨push_lt_one s V _ ?_, push_lt_one s V _ ?_⟩
  · rw [map_sub, map_inv₀, symm_x hs, symm_c hs]; exact h.1
  · rw [map_sub, map_div₀, map_pow, symm_x hs, symm_y hs, symm_c hs]; exact h.2

end Pts

section Red
variable {Om F : Type} [Field Om] [Field F] [Algebra Om F] {O : ValuationSubring Om} {fO : O[X]}
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  {C : KCurve Om F (fO.map (algebraMap O Om))}
  {Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))} {g : ℕ}

theorem redPt_push {s : B.ConstantPreservingAut₃ Om F} {γ : Om ≃+* Om} (hs : C.Lifts γ s.σ)
    (hdec : ∀ c, γ c ∈ O ↔ c ∈ O) {Fr : B.ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb}
    {τb : IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField O} (hFr : Cb.Lifts τb Fr.σ)
    (hτ : ∀ (c : O) (hc : γ (c : Om) ∈ O),
      τb (IsLocalRing.residue O c) = IsLocalRing.residue O ⟨γ c, hc⟩)
    {V : B.HPlace Om F} {W : B.HPlace (IsLocalRing.ResidueField O) Fb} (h : KRedPt C Cb g V W) :
    KRedPt C Cb g (B.HPlace.push s V) (B.HPlace.push Fr W) := by
  rcases h with ⟨a, b, h1, h2⟩ | ⟨u, w, h1, h2⟩
  · refine Or.inl ⟨⟨γ a, (hdec a).2 a.2⟩, ⟨γ b, (hdec b).2 b.2⟩, ?_, ?_⟩
    · exact at_push hs V a b h1
    · rw [← hτ a, ← hτ b]
      exact at_push hFr W _ _ h2
  · refine Or.inr ⟨⟨γ u, (hdec u).2 u.2⟩, ⟨γ w, (hdec w).2 w.2⟩, ?_, ?_⟩
    · exact secondChart_at_push_of_lifts hs g V u w h1
    · rw [← hτ u, ← hτ w]
      exact secondChart_at_push_of_lifts hFr g W _ _ h2

theorem red_nat (red : B.Pic Om F →+ B.Pic (IsLocalRing.ResidueField O) Fb)
    (hred : KIsRed C Cb g red) (hall : ∀ V, ∃ W, KRedPt C Cb g V W) (s : B.ConstantPreservingAut₃ Om F)
    (Fr : B.ConstantPreservingAut₃ (IsLocalRing.ResidueField O) Fb)
    (hpt : ∀ V W, KRedPt C Cb g V W → KRedPt C Cb g (B.HPlace.push s V) (B.HPlace.push Fr W))
    (E : B.HDiv Om F) :
    red (DivisorClass₂ (B.HDiv.push s E)) = B.Pic.push Fr (red (DivisorClass₂ E)) := by
  have key : red.comp ((QuotientAddGroup.mk' (B.Prin Om F)).comp (B.HDiv.push s)) =
      (B.Pic.push Fr).comp (red.comp (QuotientAddGroup.mk' (B.Prin Om F))) := by
    apply Finsupp.addHom_ext
    intro V n
    rw [← Finsupp.smul_single_one]
    simp only [AddMonoidHom.comp_apply, map_zsmul]
    congr 1
    obtain ⟨W, hW⟩ := hall V
    have e1 : B.HDiv.push s (Finsupp.single V 1) = Finsupp.single (B.HPlace.push s V) 1 := by
      simp [B.HDiv.push, Finsupp.mapDomain_single]
    have e2 : B.HDiv.push Fr (Finsupp.single W 1) = Finsupp.single (B.HPlace.push Fr W) 1 := by
      simp [B.HDiv.push, Finsupp.mapDomain_single]
    rw [e1, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply]
    have r1 := hred _ _ (hpt V W hW)
    have r2 := hred _ _ hW
    unfold DivisorClass₂ at r1 r2
    rw [r1, r2, ← e2]
    rfl
  exact congrArg (fun φ => φ E) key

end Red

section Cls
variable {Om F : Type} [Field Om] [Field F] [Algebra Om F] {k Fb : Type} [Field k] [Field Fb]
  [Algebra k Fb]

theorem divisorClass_eq_zero_iff₂ {K F : Type} [Field K] [Field F] [Algebra K F] (E : B.HDiv K F) :
    DivisorClass₂ E = 0 ↔ E ∈ B.Prin K F :=
  QuotientAddGroup.eq_zero_iff E

theorem divisorClass_eq_mk {K F : Type} [Field K] [Field F] [Algebra K F] (E : B.HDiv K F) :
    DivisorClass₂ E = QuotientAddGroup.mk' (B.Prin K F) E := rfl

theorem cls_zero (red : B.Pic Om F →+ B.Pic k Fb) (N : ℕ) (hN : N ≠ 0)
    (hinj : ∀ a : B.Pic Om F, red a = 0 → N • a = 0 → a = 0)
    (hdeg : ∀ (h : Fb) (Db : B.HDiv k Fb), h ≠ 0 → B.IsDivOf k Fb h Db → B.HDiv.deg Db = 0)
    (Φ : B.HDiv Om F →+ B.HDiv Om F) (Φb : B.HDiv k Fb →+ B.HDiv k Fb)
    (hcomm : ∀ E Eb, red (DivisorClass₂ E) = DivisorClass₂ Eb → red (DivisorClass₂ (Φ E)) = DivisorClass₂ (Φb Eb))
    (hΦP : ∀ E ∈ B.Prin Om F, Φ E ∈ B.Prin Om F)
    (hrel : ∀ Db ∈ B.DegreeZeroDivisors k Fb, N • Db ∈ B.Prin k Fb → Φb Db ∈ B.Prin k Fb)
    (D : B.HDiv Om F) (hD : N • D ∈ B.Prin Om F) : Φ D ∈ B.Prin Om F := by
  obtain ⟨Db, hDb⟩ := QuotientAddGroup.mk_surjective (red (DivisorClass₂ D))
  have hDb' : red (DivisorClass₂ D) = DivisorClass₂ Db := hDb.symm
  have hNb : N • Db ∈ B.Prin k Fb := by
    rw [← divisorClass_eq_zero_iff₂, divisorClass_eq_mk, map_nsmul, ← divisorClass_eq_mk, ← hDb', ← map_nsmul, divisorClass_eq_mk,
      ← map_nsmul, ← divisorClass_eq_mk, (divisorClass_eq_zero_iff₂ _).2 hD, map_zero]
  have hD0 : Db ∈ B.DegreeZeroDivisors k Fb := by
    obtain ⟨h, hh0, hhD⟩ := hNb
    have h0 := hdeg h _ hh0 hhD
    change B.degHom k Fb Db = 0
    have : B.degHom k Fb (N • Db) = 0 := h0
    rw [map_nsmul, nsmul_eq_mul] at this
    have hN' : ((N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hN
    exact (mul_eq_zero.1 this).resolve_left hN'
  have h1 : red (DivisorClass₂ (Φ D)) = 0 := by
    rw [hcomm D Db hDb', divisorClass_eq_zero_iff₂]
    exact hrel Db hD0 hNb
  have h2 : N • DivisorClass₂ (Φ D) = 0 := by
    rw [divisorClass_eq_mk, ← map_nsmul, ← map_nsmul, ← divisorClass_eq_mk, divisorClass_eq_zero_iff₂]
    exact hΦP _ hD
  exact (divisorClass_eq_zero_iff₂ _).1 (hinj _ h1 h2)

end Cls

section Chars
variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E]
  {f : Om[X]} {C : KCurve Om F f} {p : ℕ}

theorem isDivOf_zpow {h : F} {D : B.HDiv Om F} (hD : B.IsDivOf Om F h D) (n : ℤ) :
    B.IsDivOf Om F (h ^ n) (n • D) := by
  intro V t ht
  rw [map_zpow₀, hD V t ht, Finsupp.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem tr_char {γ : Om ≃+* Om} {t : S3M Om F E p ≃+* S3M Om F E p} (hL : S3Lifts C p γ t)
    {ζ : Om} {l : ℕ} (hγζ : γ ζ = ζ ^ l) (ρ ρ' : MaximalProPGaloisGroup Om F E p)
    (hρ : ∀ x, ρ' x = t (ρ (t.symm x))) (u : S3M Om F E p) (e : ℕ)
    (hu : ρ u = algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ e)) * u) :
    ρ' (t u) = algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ (l * e))) * t u := by
  rw [hρ, RingEquiv.symm_apply_apply, hu, map_mul, hL.1, map_pow, hγζ, ← pow_mul]

end Chars

def PlaceReducesToPlace : Prop :=
  ∀ (Om F : Type) [Field Om] [IsAlgClosed Om] [Field F] [Algebra Om F] (O : ValuationSubring Om)
    (fO : O[X]) (g : ℕ) (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (C : KCurve Om F (fO.map (algebraMap O Om)))
    (Cb : KCurve (IsLocalRing.ResidueField O) Fb (fO.map (IsLocalRing.residue O))),
    HasHyperellipticGoodReduction O fO g → ∀ V : B.HPlace Om F, ∃ W, KRedPt C Cb g V W

theorem smooth_red {Om : Type} [Field Om] {O : ValuationSubring Om} {fO : O[X]} {g : ℕ}
    (hG : HasHyperellipticGoodReduction O fO g) : KSmooth (fO.map (IsLocalRing.residue O)) g := by
  obtain ⟨hg, h2, hd, hsq, hd2⟩ := hG
  refine ⟨hg, ?_, hsq, ?_⟩
  · have h3 : IsUnit ((IsLocalRing.residue O) 2) := h2.map _
    rw [map_ofNat] at h3
    exact h3.ne_zero
  · have := (natDegree_map_le (f := IsLocalRing.residue O) (p := fO)).trans hd
    omega

end S3FrobA
end K
end PadicSections

end
