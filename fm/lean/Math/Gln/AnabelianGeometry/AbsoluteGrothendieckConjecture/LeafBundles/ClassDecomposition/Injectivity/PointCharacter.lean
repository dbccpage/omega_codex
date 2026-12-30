import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.TwistedRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

theorem const_mem_OP (c : Cp) : (MvPowerSeries.C c : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

section Point

variable {n : ℕ} (φ : S.Ainf → Cp)
    (hφ : ∀ a ∈ S.A n ⊤, ∀ b ∈ S.A n ⊤, φ (a + b) = φ a + φ b ∧ φ (a * b) = φ a * φ b)
    (hC : ∀ c : Cp, φ (S.mono 0 (MvPowerSeries.C c)) = c)
    (h0 : ∀ f ∈ S.PolydiscTateAlgebra ⊤, MvPowerSeries.constantCoeff f = 0 → φ (S.mono 0 f) = 0)
include hφ

theorem point_map_zero : φ 0 = 0 := by
  have h := (hφ 0 (zero_mem _) 0 (zero_mem _)).1
  rw [add_zero] at h
  linear_combination -h

theorem point_map_neg {x : S.Ainf} (hx : x ∈ S.A n ⊤) : φ (-x) = -φ x := by
  have h := (hφ x hx (-x) (neg_mem hx)).1
  rw [add_neg_cancel, point_map_zero φ hφ] at h
  linear_combination -h

include hC h0 in
theorem phi_mono0 {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    φ (S.mono 0 f) = MvPowerSeries.constantCoeff f := by
  set c := MvPowerSeries.constantCoeff f
  have hd : f - MvPowerSeries.C c ∈ S.PolydiscTateAlgebra ⊤ := sub_mem hf (const_mem_OP c)
  have hd0 : MvPowerSeries.constantCoeff (f - MvPowerSeries.C c) = 0 := by simp [c]
  have hsplit : S.mono 0 f = S.mono 0 (MvPowerSeries.C c) + S.mono 0 (f - MvPowerSeries.C c) := by
    rw [← mono_add₂, add_sub_cancel]
  rw [hsplit, (hφ _ (mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (const_mem_OP c)) _ (mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) hd)).1,
    hC, h0 _ hd hd0, add_zero]

include hC in
theorem point_map_one : φ 1 = 1 := by
  have h := hC 1
  rwa [map_one, mono_zero_one_eq_one] at h

include hC in
theorem point_mono_mul_point_mono_neg {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) :
    φ (S.mono a 1) * φ (S.mono (-a) 1) = 1 := by
  rw [← (hφ _ (mono_mem_A_of_mem_lat_of_mem_OP ha (one_mem _)) _ (mono_mem_A_of_mem_lat_of_mem_OP (neg_mem ha) (one_mem _))).2,
    mono_mul_mono_eq_mono_add_mul, add_neg_cancel, mul_one, mono_zero_one_eq_one, point_map_one φ hφ hC]

include hC in
def pointCharacter : S.lat n →+ Additive Cpˣ where
  toFun a := Additive.ofMul (Units.mkOfMulEqOne _ _ (point_mono_mul_point_mono_neg φ hφ hC a.2))
  map_zero' := by
    apply Additive.toMul.injective
    ext
    simp [mono_zero_one_eq_one, point_map_one φ hφ hC]
  map_add' a b := by
    apply Additive.toMul.injective
    ext
    simp only [toMul_ofMul, toMul_add, Units.val_mul, Units.val_mkOfMulEqOne, AddSubgroup.coe_add]
    rw [← (hφ _ (mono_mem_A_of_mem_lat_of_mem_OP a.2 (one_mem _)) _ (mono_mem_A_of_mem_lat_of_mem_OP b.2 (one_mem _))).2,
      mono_mul_mono_eq_mono_add_mul, mul_one]

include hC h0 in
theorem exists_pointCharacter₂ (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) :
    ∃ ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ,
      (∀ a ∈ S.lat n, ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp) = φ (S.mono a 1)) ∧
      ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1 := by
  haveI := unitsDivisibleBy (Cp := Cp)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Cpˣ)).extension_property_addMonoidHom
    (S.lat n).subtype Subtype.val_injective (pointCharacter φ hφ hC)
  have hval : ∀ a (ha : a ∈ S.lat n),
      ((AddMonoidHom.toMultiplicativeLeft h (Multiplicative.ofAdd a) : Cpˣ) : Cp) = φ (S.mono a 1) := by
    intro a ha
    have h1 := DFunLike.congr_fun hh ⟨a, ha⟩
    change ((Additive.toMul (h a) : Cpˣ) : Cp) = _
    have h2 : h a = pointCharacter φ hφ hC ⟨a, ha⟩ := h1
    rw [h2]
    rfl
  refine ⟨AddMonoidHom.toMultiplicativeLeft h, fun a ha => hval a ha, fun t ht => ?_⟩
  apply Units.ext
  rw [hval t (hT ht), Units.val_one]
  have hm : S.mono t 1 = S.mono 0 (S.expLin (S.lin t)) := by
    have := Snorm.mono_add_T S ht 0 1
    rwa [zero_add, one_mul] at this
  rw [hm, phi_mono0 φ hφ hC h0 (expLin_mem S ht)]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin]
  simp

include hC h0 in
theorem point_eq_constantCoeff_twistedRestriction (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1)
    (hψφ : ∀ a ∈ S.lat n, ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp) = φ (S.mono a 1))
    {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    φ x = PowerSeries.constantCoeff (twistedRestriction S ψ hψ x) := by
  induction hx using Subring.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hz
    have hsplit : S.mono a f = S.mono a 1 * S.mono 0 f := by
      rw [mono_mul_mono_eq_mono_add_mul, add_zero, one_mul]
    rw [twistedRestriction_mono, hsplit, (hφ _ (mono_mem_A_of_mem_lat_of_mem_OP ha (one_mem _)) _
      (mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) hf)).2, phi_mono0 φ hφ hC h0 hf, ← hψφ a ha]
    simp only [map_mul, coordLineRestriction_constantCoeff, PowerSeries.constantCoeff_C]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp]
    simp
    ring
  | zero => rw [point_map_zero φ hφ, map_zero, map_zero]
  | one => rw [point_map_one φ hφ hC, map_one, map_one]
  | add x y hx hy ihx ihy => rw [(hφ x hx y hy).1, ihx, ihy, map_add, map_add]
  | neg x hx ihx => rw [point_map_neg φ hφ hx, ihx, map_neg, map_neg]
  | mul x y hx hy ihx ihy => rw [(hφ x hx y hy).2, ihx, ihy, map_mul, map_mul]

end Point

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
