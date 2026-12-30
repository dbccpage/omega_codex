import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem primePowerClasses_lemma2 : ExistsIntegralPrimitiveRoot := by
  intro l _ Ω κ _ _ b p hp
  have : IsAlgClosed Ω := b.ok.1.1
  have : CharZero Ω := (RingHom.charZero_iff b.j.injective).2 inferInstance
  have : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Ω) (Polynomial.degree_cyclotomic_pos p Ω hp.pos).ne'
  have hzp : IsPrimitiveRoot z p := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have hO : z ∈ b.O := by
    rw [b.ok.2.2.1 z]
    have h1 : ‖b.j z‖ ^ p = 1 := by rw [← norm_pow, ← map_pow, hzp.pow_eq_one, map_one, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 h1).le
  exact ⟨⟨z, hO⟩, hzp⟩
theorem primePowerClasses_lemma1 : GenusNonneg := by
  intro K F _ _ _ _ g hF hg
  obtain ⟨⟨n, hn⟩, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨D, hD⟩ := hg.2
  obtain ⟨D', hD'⟩ := hn.2
  have h1 := (hn.1 D).2
  have h2 := (hg.1 D').2
  omega
theorem LtL_Kc2_KaH_holds : PicZeroTorsionRepresentatives₂ := by
  intro Ω F _ _ _ _ p hp hF hfin
  have : Fintype (Pic0Tors Ω F p) := Fintype.ofFinite _
  have hs : ∀ x : Pic0Tors Ω F p, ∃ E : DegreeZeroDivisors Ω F, (QuotientAddGroup.mk E : PicardZero Ω F) = x.1 := fun x => QuotientAddGroup.mk_surjective x.1
  choose E hE using hs
  have hP : ∀ x : Pic0Tors Ω F p, ∃ f : F, f ≠ 0 ∧ IsDivOf Ω F f (p • (E x).1) := by
    intro x
    have hx : p • x.1 = 0 := x.2
    rw [← hE x, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨f, hf0, hfD⟩ := hx
    exact ⟨f, hf0, by simpa using hfD⟩
  choose f hf0 hfD using hP
  have hcore : ∀ a c, EqModPowers p (f a) (f c) → a = c := by
    rintro a c ⟨z, hz0, hz⟩
    have hdiv : IsDivOf Ω F z ((E a).1 - (E c).1) := by
      intro V t ht
      have ha := hfD a V t ht
      have hc := hfD c V t ht
      have ht0 : V.1.valuation t ≠ 0 := valuation_ne_zero_of_isUnif₄ ht
      have hfc : V.1.valuation (f c) ≠ 0 := (Valuation.ne_zero_iff _).2 (hf0 c)
      rw [hz, map_mul, map_pow] at ha
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul] at ha hc ⊢
      have key : V.1.valuation t ^ ((p : ℤ) * (E a).1 V) = V.1.valuation (f c) * (V.1.valuation t ^ ((E a).1 V - (E c).1 V)) ^ p := by
        rw [hc, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht0]; congr 1; ring
      have hzp : V.1.valuation z ^ p = (V.1.valuation t ^ ((E a).1 V - (E c).1 V)) ^ p := mul_left_cancel₀ hfc (ha.trans key)
      exact (pow_left_inj₀ zero_le zero_le hp.ne_zero).1 hzp
    apply Subtype.ext
    rw [← hE a, ← hE c, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have he : ((-(E a) + E c : DegreeZeroDivisors Ω F) : HDiv Ω F) = -((E a : HDiv Ω F) - E c) := by push_cast; abel
    rw [he]; exact (Prin Ω F).neg_mem ⟨z, hz0, hdiv⟩
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    exact ⟨(E x).1, hf0 x, hfD x⟩
  · intro g hg g' hg' hpe
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hg'
    rw [hcore x y hpe]
  · rw [Finset.card_image_of_injective _ (fun x y h => hcore x y ⟨1, one_ne_zero, by rw [h, one_pow, mul_one]⟩), Finset.card_univ, Nat.card_eq_fintype_card]
end PadicSections.G.LocalCurveModels
