import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.ReductionMultiplicative
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem Dv_pow₂ {k L : Type} [Field k] [Field L] [Algebra k L] {a : L} {D : HDiv k L} (n : ℕ)
    (ha : IsPrincipalDivisorOf a D) : IsPrincipalDivisorOf (a ^ n) (n • D) := by
  refine ⟨pow_ne_zero _ ha.1, fun V t ht => ?_⟩
  rw [map_pow, ha.2 V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem exists_const_of_divisor_eq_zero {κ L : Type} [Field κ] [IsAlgClosed κ] [Field L] [Algebra κ L] (hL : IsFunField κ L)
    (z : L) (hz : IsPrincipalDivisorOf z (0 : HDiv κ L)) : ∃ c : κ, z = algebraMap κ L c := by
  have h1 : Module.finrank κ (LSp (0 : HDiv κ L)) = 1 := (PadicSections.V.CBaseT_base κ L hL).2.2.2.1
  have hin : ∀ y : L, (∀ (V : HPlace κ L) (t : L), IsUnif V t → V.1.valuation y ≤ 1) → y ∈ LSp (0 : HDiv κ L) := by
    intro y hy
    exact Submodule.subset_span (fun V t ht => by simpa using hy V t ht)
  have h1m : (1 : L) ∈ LSp (0 : HDiv κ L) := hin 1 (fun V t ht => by simp)
  have hzm : z ∈ LSp (0 : HDiv κ L) := hin z (fun V t ht => by rw [hz.2 V t ht]; simp)
  have hne : (⟨1, h1m⟩ : LSp (0 : HDiv κ L)) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 h1 ⟨z, hzm⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
  exact this.symm

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem mem_V_of_valuation_eq_one (i : Fin M.n) {a : F} (h : (M.V i).valuation a = 1) : a ∈ M.V i :=
  (ValuationSubring.valuation_le_one_iff _ _).1 h.le

theorem gaussModel_red_sub (i : Fin M.n) (a c : F) (ha : a ∈ M.V i) (hc : c ∈ M.V i) :
    M.red i (a - c) = M.red i a - M.red i c := by
  unfold GaussModel.red
  rw [dif_pos (sub_mem ha hc), dif_pos ha, dif_pos hc, ← map_sub]
  rfl

theorem gaussModel_red_one (i : Fin M.n) : M.red i 1 = 1 := by
  unfold GaussModel.red
  rw [dif_pos (one_mem _), ← map_one (M.R i)]
  rfl

theorem gaussModel_red_pow₂ (i : Fin M.n) (a : F) (ha : a ∈ M.V i) (n : ℕ) : M.red i (a ^ n) = M.red i a ^ n := by
  unfold GaussModel.red
  rw [dif_pos (pow_mem ha n), dif_pos ha, ← map_pow]
  rfl

theorem valuation_lt_one_of_red_eq_zero₂ (i : Fin M.n) (a : F) (ha : a ∈ M.V i) (h0 : M.red i a = 0) : (M.V i).valuation a < 1 :=
  lt_of_le_of_ne ((ValuationSubring.valuation_le_one_iff _ _).2 ha) fun h => red_ne_zero_of_valuation_eq_one₂ M i a h h0

theorem red_zero_eq_zero (i : Fin M.n) : M.red i 0 = 0 := by
  unfold GaussModel.red
  rw [dif_pos (zero_mem _), ← map_zero (M.R i)]
  rfl

theorem exists_valuation_pow_div_sub_one_lt_one (hb : IsAlgClosed Ω ∧ IsAlgClosed κ) (i : Fin M.n) (p : ℕ) (hp : p.Prime) (f f0 : F) (c c0 : Ω)
    (G G0 : HDiv κ (M.Fb i)) (g : M.Fb i)
    (hD : IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) (p • G)) (hD0 : IsPrincipalDivisorOf (M.red i (algebraMap Ω F c0 * f0)) (p • G0))
    (hg : IsPrincipalDivisorOf g (G - G0)) : ∃ h ≠ 0, (M.V i).valuation (h ^ p / (f / f0) - 1) < 1 := by
  have : IsAlgClosed Ω := hb.1
  have : IsAlgClosed κ := hb.2
  set a := algebraMap Ω F c * f
  set a0 := algebraMap Ω F c0 * f0
  have hv := valuation_eq_one_of_red_ne_zero₂ M i _ hD.1
  have hv0 := valuation_eq_one_of_red_ne_zero₂ M i _ hD0.1
  have ha0 : a0 ≠ 0 := fun h => by rw [h, map_zero] at hv0; exact zero_ne_one hv0
  have ha : a ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  have hc0 : c0 ≠ 0 := fun h => ha0 (by simp [a0, h])
  have hc : c ≠ 0 := fun h => ha (by simp [a, h])
  have hq : algebraMap Ω F (c / c0) * (f / f0) = a / a0 := by rw [map_div₀, div_mul_div_comm]
  have hqv : (M.V i).valuation (a / a0) = 1 := by rw [map_div₀, hv, hv0, div_one]
  have hr : M.red i (a / a0) = M.red i a / M.red i a0 := by
    rw [eq_div_iff hD0.1, ← gaussModel_red_mul₂ M i _ _ (mem_V_of_valuation_eq_one M i hqv) (mem_V_of_valuation_eq_one M i hv0),
      div_mul_cancel₀ _ ha0]
  have hz : IsPrincipalDivisorOf (M.red i (a / a0) / g ^ p) (0 : HDiv κ (M.Fb i)) := by
    have := divisor_div₂ (divisor_div₂ hD hD0) (Dv_pow₂ p hg)
    rw [hr]
    convert this using 1
    rw [smul_sub, sub_self]
  obtain ⟨la, hla⟩ := exists_const_of_divisor_eq_zero (M.rd i).1 _ hz
  have hla0 : la ≠ 0 := by
    rintro rfl
    rw [map_zero] at hla
    exact hz.1 hla
  obtain ⟨mu, hmu⟩ := IsAlgClosed.exists_pow_nat_eq la hp.pos
  set y := algebraMap κ (M.Fb i) mu * g
  have hy : M.red i (a / a0) = y ^ p := by
    rw [mul_pow, ← map_pow, hmu, ← hla, div_mul_cancel₀ _ (pow_ne_zero _ hg.1)]
  have hmu0 : mu ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hmu
    exact hla0 hmu.symm
  have hy0 : y ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hmu0) hg.1
  obtain ⟨h0', hh0'⟩ := (M.rd i).2.2.1 y
  set h0 : F := h0'.1
  have hred0 : M.red i h0 = y := by
    unfold GaussModel.red
    rw [dif_pos h0'.2]
    exact hh0'
  have hh0v : (M.V i).valuation h0 = 1 := valuation_eq_one_of_red_ne_zero₂ M i h0 (by rw [hred0]; exact hy0)
  have hh00 : h0 ≠ 0 := fun h => by rw [h, map_zero] at hh0v; exact zero_ne_one hh0v
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c / c0) hp.pos
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hd
    exact div_ne_zero hc hc0 hd.symm
  have hform : (h0 / algebraMap Ω F d) ^ p / (f / f0) = h0 ^ p / (a / a0) := by
    rw [div_pow, ← map_pow, hd, div_div, hq]
  set x := h0 ^ p / (a / a0)
  have hxv : (M.V i).valuation x = 1 := by
    simp only [x]
    rw [map_div₀, map_pow, hh0v, one_pow, hqv, div_one]
  have hx1 : M.red i x * M.red i (a / a0) = 1 * M.red i (a / a0) := by
    rw [one_mul, ← gaussModel_red_mul₂ M i _ _ (mem_V_of_valuation_eq_one M i hxv) (mem_V_of_valuation_eq_one M i hqv),
      show x * (a / a0) = h0 ^ p from div_mul_cancel₀ _ (div_ne_zero ha ha0),
      gaussModel_red_pow₂ M i h0 (mem_V_of_valuation_eq_one M i hh0v), hred0, ← hy]
  have hx1' : M.red i x = 1 := mul_right_cancel₀ (red_ne_zero_of_valuation_eq_one₂ M i _ hqv) hx1
  refine ⟨h0 / algebraMap Ω F d, div_ne_zero hh00 ((map_ne_zero _).2 hd0), ?_⟩
  rw [hform]
  exact valuation_lt_one_of_red_eq_zero₂ M i (x - 1) (sub_mem (mem_V_of_valuation_eq_one M i hxv) (one_mem _))
    (by rw [gaussModel_red_sub M i _ _ (mem_V_of_valuation_eq_one M i hxv) (one_mem _), hx1', gaussModel_red_one, sub_self])

theorem exists_divisor_red_eq_nsmul_and_torsion (hb : IsAlgClosed κ) (hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) (p : ℕ) (hp : p.Prime) (f : F) (s : M.SpecialFibrePlace → ℤ)
    (hs : M.IsResidueOrder f s) (hps : ∀ w, (p : ℤ) ∣ s w) (i : Fin M.n) :
    ∃ (c : Ω) (G : HDiv κ (M.Fb i)) (hG : G ∈ DegreeZeroDivisors κ (M.Fb i)), IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) (p • G) ∧
      p • (QuotientAddGroup.mk ⟨G, hG⟩ : PicardZero κ (M.Fb i)) = 0 := by
  have : IsAlgClosed κ := hb
  obtain ⟨c, E, hE, hsE⟩ := hs i
  have hdvd : ∀ W, (p : ℤ) ∣ E W := fun W => hsE W ▸ hps ⟨i, W⟩
  set G : HDiv κ (M.Fb i) := E.mapRange (fun m => m / (p : ℤ)) (by simp)
  have hpG : p • G = E := by
    ext W
    simp only [G, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hdvd W)
  have hdegE : degHom κ (M.Fb i) E = 0 := hDP κ (M.Fb i) (M.rd i).1 E ⟨_, hE⟩
  have hG : G ∈ DegreeZeroDivisors κ (M.Fb i) := by
    rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    have h : degHom κ (M.Fb i) (p • G) = p • degHom κ (M.Fb i) G := map_nsmul _ _ _
    rw [hpG, hdegE, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (by exact_mod_cast hp.ne_zero)
  refine ⟨c, G, hG, by rw [hpG]; exact hE, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  refine ⟨_, hE.1, ?_⟩
  have : ((p • (⟨G, hG⟩ : DegreeZeroDivisors κ (M.Fb i)) : DegreeZeroDivisors κ (M.Fb i)) : HDiv κ (M.Fb i)) = E := by
    rw [AddSubgroup.coe_nsmul]; exact hpG
  rw [this]; exact hE.2
end R

theorem componentPicTorsionClass_holds : ComponentPicTorsionClass := by
  intro l _ Ω κ F _ _ _ _ b M p hp hpl hfin R hRk hRfr
  have hbΩ : IsAlgClosed Ω := b.ok.1.1
  have hbκ : IsAlgClosed κ := b.ok.1.2.1
  have hDP : PadicSections.V.PrincipalDivisorDegreeZero₄.{0} := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed
  have hx : ∀ f ∈ R, ∃ x : (∀ i, Pic0Tors κ (M.Fb i) p), ∀ i, ∃ (c : Ω) (G : HDiv κ (M.Fb i)) (hG : G ∈ DegreeZeroDivisors κ (M.Fb i)),
      IsPrincipalDivisorOf (M.red i (algebraMap Ω F c * f)) (p • G) ∧ (x i).1 = QuotientAddGroup.mk ⟨G, hG⟩ := by
    intro f hf
    obtain ⟨s, hs, hps⟩ := (hRk f hf).2
    choose c G hG hD hT using exists_divisor_red_eq_nsmul_and_torsion M hbκ hDP p hp f s hs hps
    exact ⟨fun i => ⟨QuotientAddGroup.mk ⟨G i, hG i⟩, hT i⟩, fun i => ⟨c i, G i, hG i, hD i, rfl⟩⟩
  choose! β hβ using hx
  have : ∀ i, Fintype (Pic0Tors κ (M.Fb i) p) := fun i => Fintype.ofFinite _
  have hN : (R.image β).card ≤ ∏ i, Nat.card (Pic0Tors κ (M.Fb i) p) := by
    calc (R.image β).card ≤ Fintype.card (∀ i, Pic0Tors κ (M.Fb i) p) := Finset.card_le_univ _
      _ = ∏ i, Fintype.card (Pic0Tors κ (M.Fb i) p) := Fintype.card_pi
      _ = ∏ i, Nat.card (Pic0Tors κ (M.Fb i) p) := by simp only [Nat.card_eq_fintype_card]
  obtain ⟨T, hTR, hTβ, hcard⟩ := exists_fibre_card_le_mul R β _ hN
  rcases T.eq_empty_or_nonempty with hT0 | ⟨f0, hf0⟩
  · refine ⟨∅, fun f hf => by simp at hf, fun f hf => by simp at hf, ?_⟩
    simpa [hT0] using hcard
  have hk0 := (hRk f0 (hTR hf0)).1
  have hne0 : f0 ≠ 0 := by obtain ⟨E, hE⟩ := hk0; exact hE.1
  obtain ⟨hfr, hc⟩ := powerInequivalent_image_div p R T hRfr hTR f0 hne0
  refine ⟨T.image (· / f0), ?_, hfr, by rw [hc]; exact hcard⟩
  intro g hg
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg
  refine ⟨hasDivisibleDivisor_div (hRk f (hTR hf)).1 hk0, fun i => ?_⟩
  obtain ⟨c, G, hG, hD, hx⟩ := hβ f (hTR hf) i
  obtain ⟨c0, G0, hG0, hD0, hx0⟩ := hβ f0 (hTR hf0) i
  have heq : (QuotientAddGroup.mk ⟨G0, hG0⟩ : PicardZero κ (M.Fb i)) = QuotientAddGroup.mk ⟨G, hG⟩ := by
    rw [← hx0, ← hx, hTβ f0 hf0 f hf]
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at heq
  obtain ⟨g, hg0, hgD⟩ := heq
  have hgD' : IsPrincipalDivisorOf g (G - G0) := ⟨hg0, by
    have : ((-(⟨G0, hG0⟩ : DegreeZeroDivisors κ (M.Fb i)) + ⟨G, hG⟩ : DegreeZeroDivisors κ (M.Fb i)) : HDiv κ (M.Fb i)) = G - G0 := by
      rw [AddSubgroup.coe_add, AddSubgroup.coe_neg]; exact neg_add_eq_sub G0 G
    rw [← this]; exact hgD⟩
  exact exists_valuation_pow_div_sub_one_lt_one M ⟨hbΩ, hbκ⟩ i p hp f f0 c c0 G G0 g hD hD0 hgD'
end PadicSections.G.LocalCurveModels
