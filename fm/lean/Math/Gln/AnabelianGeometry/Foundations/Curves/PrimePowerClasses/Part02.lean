import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.RootIntegrality
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem gaussModel_red_zero {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (i : Fin M.n) : M.red i 0 = 0 := by
  rw [red_eq_R_of_mem M (zero_mem _)]; exact map_zero (M.R i)

theorem existsRootExponents_of (hM2 : M2) : ExistsRootExponents := by
  intro l _ Ω κ F _ _ _ _ b M p ze hp hpl hze hRu f hK hPw
  obtain ⟨hEq, -, hM2w⟩ := hM2 l Ω κ F b M
  have hp0 : p ≠ 0 := hp.ne_zero
  have hzeO : IsPrimitiveRoot ze p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := b.O.subtype) Subtype.val_injective).1 hze
  set Z : F := algebraMap Ω F ze.1 with hZ
  have hZp : Z ^ p = 1 := by rw [hZ, ← map_pow, hze.pow_eq_one, map_one]
  have hZm : ∀ i, Z ∈ M.V i := fun i => algebraMap_integer_mem_V M i ze
  choose h0 hh0 using hRu f hK hPw
  choose y hy using hPw
  let rep : M.SpecialFibrePlace → M.SpecialFibrePlace := fun w => @Classical.epsilon _ ⟨w⟩ (fun w' => M.SameChartValues w w')
  have hrep : ∀ w, M.SameChartValues w (rep w) := fun w => @Classical.epsilon_spec _ (fun w' => M.SameChartValues w w') ⟨w, hEq.refl w⟩
  have hrepeq : ∀ w w', M.SameChartValues w w' → rep w = rep w' := by
    intro w w' hww
    have : (fun x => M.SameChartValues w x) = (fun x => M.SameChartValues w' x) :=
      funext fun x => propext ⟨fun h' => hEq.trans (hEq.symm hww) h', fun h' => hEq.trans hww h'⟩
    show @Classical.epsilon _ ⟨w⟩ (fun x => M.SameChartValues w x) = @Classical.epsilon _ ⟨w'⟩ (fun x => M.SameChartValues w' x)
    rw [this]
  let g : M.SpecialFibrePlace → F := fun w => h0 (rep w)
  have hB : ∀ w, g w ^ p / f ∈ M.V w.1 ∧ Val w.2 (M.red w.1 (g w ^ p / f)) 1 :=
    fun w => (hh0 (rep w)).1 w (hEq.symm (hrep w))
  have hz : ∀ w, y w.1 / g w ∈ M.V w.1 ∧ ∃ k < p, Val w.2 (M.red w.1 (y w.1 / g w)) (b.r ze ^ k) := by
    intro w
    obtain ⟨hBm, hBv⟩ := hB w
    have hv1 : w.2.1.valuation (M.red w.1 (g w ^ p / f)) = 1 := valuation_eq_one_of_Val_ne_zero w.2 hBv one_ne_zero
    have hBr0 : M.red w.1 (g w ^ p / f) ≠ 0 := by
      intro e; rw [e, map_zero] at hv1; exact zero_ne_one hv1
    obtain ⟨hBi, hBir⟩ := inv_mem_and_red_inv₂ M hBm hBr0
    obtain ⟨hAm, hAr⟩ := mem_and_red_eq_one_of_valuation_sub_one_lt M (hy w.1).2
    have hg0 : g w ≠ 0 := by
      intro e; apply hBr0; rw [e, zero_pow hp0, zero_div]; exact gaussModel_red_zero M _
    have hf0 : f ≠ 0 := by
      intro e; apply hBr0; rw [e, div_zero]; exact gaussModel_red_zero M _
    have hup : (y w.1 / g w) ^ p = (y w.1 ^ p / f) * (g w ^ p / f)⁻¹ := by
      rw [div_pow]; field_simp
    have hupm : (y w.1 / g w) ^ p ∈ M.V w.1 := by rw [hup]; exact mul_mem hAm hBi
    have hum := mem_V_of_pow_mem M hp0 hupm
    refine ⟨hum, ?_⟩
    have hzp : M.red w.1 (y w.1 / g w) ^ p = (M.red w.1 (g w ^ p / f))⁻¹ := by
      rw [← (pow_mem_and_red_pow M hum p).2, hup, (mul_mem_and_red_mul M hAm hBi).2, hAr, hBir, one_mul]
    have hzle : w.2.1.valuation (M.red w.1 (y w.1 / g w)) ≤ 1 := by
      have : w.2.1.valuation (M.red w.1 (y w.1 / g w)) ^ p = 1 := by
        rw [← map_pow, hzp, map_inv₀, hv1, inv_one]
      exact (pow_le_one_iff hp0).1 (le_of_eq this)
    have hzp1 : w.2.1.valuation (M.red w.1 (y w.1 / g w) ^ p - 1) < 1 := by
      rw [hzp]
      have hBv' : w.2.1.valuation (M.red w.1 (g w ^ p / f) - 1) < 1 := by
        have h' : w.2.1.valuation (M.red w.1 (g w ^ p / f) - algebraMap κ _ 1) < 1 := hBv
        rwa [map_one] at h'
      have := valuation_div_sub_one_lt_one₂ w.2.1 (a := 1) (c := M.red w.1 (g w ^ p / f)) (by simp) hBv'
      simpa [one_div] using this
    exact exists_val_eq_primitiveRoot_pow w.2 b.r hp.pos hzeO hzle hzp1
  choose hzm k hk hkv using hz
  let hfun : M.SpecialFibrePlace → F := fun w => if M.Gd w then g w * Z ^ k w else g w
  have hhp : ∀ w, hfun w ^ p = g w ^ p := by
    intro w
    by_cases hw : M.Gd w
    · simp only [hfun, if_pos hw]
      rw [mul_pow, ← pow_mul, mul_comm (k w) p, pow_mul, hZp, one_pow, mul_one]
    · simp only [hfun, if_neg hw]
  refine ⟨fun e => (k e.1 : ZMod p), y, hfun, hy, ?_, ?_, ?_⟩
  · intro w
    rw [hhp w]
    exact ⟨fun w' hw' => (hh0 (rep w)).1 w' (hEq.trans (hEq.symm (hrep w)) hw'),
      fun Q hQ => (hh0 (rep w)).2 Q (((hM2w w).2.1 Q (rep w) hQ).2 (hrep w))⟩
  · intro w w' hww
    by_cases hw : M.Gd w
    · have := hw.1 w' hww; subst this; rfl
    by_cases hw' : M.Gd w'
    · have := hw'.1 w (hEq.symm hww); subst this; rfl
    simp only [hfun, if_neg hw, if_neg hw', g, hrepeq w w' hww]
  · intro w
    by_cases hw : M.Gd w
    · simp only [hfun, if_pos hw, dif_pos hw]
      have hZk : Z ^ k w * Z ^ (p - k w) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (hk w).le, hZp]
      have e : y w.1 / (g w * Z ^ k w) = y w.1 / g w * Z ^ (p - k w) := by
        rw [div_mul_eq_div_div, div_eq_mul_inv (y w.1 / g w), inv_eq_of_mul_eq_one_right hZk]
      rw [e]
      obtain ⟨hm, hr⟩ := mul_mem_and_red_mul M (hzm w) (pow_mem (hZm w.1) (p - k w))
      refine ⟨hm, ?_⟩
      rw [hr, (pow_mem_and_red_pow M (hZm w.1) _).2, hZ, LtL_valuationRingModelStatement_bH_cred M w.1 ze, ← map_pow]
      have := Val_mul_algebraMap w.2 (hkv w) (b.r ze ^ (p - k w))
      rwa [← pow_add, Nat.add_sub_cancel' (hk w).le, ← map_pow b.r ze p, hzeO.pow_eq_one, map_one] at this
    · simp only [hfun, if_neg hw, dif_neg hw]
      refine ⟨hzm w, ?_⟩
      rw [ZMod.val_natCast_of_lt (hk w)]
      exact hkv w
end PadicSections.G.LocalCurveModels
