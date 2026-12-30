import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.ResidueAutomorphism

noncomputable section
namespace PadicSections
namespace G
open Polynomial PadicSections.B PadicSections.V

def RelativeAutKeepingConstants {E F F'' : Type} [Field E] [Field F] [Field F''] [Algebra E F] [Algebra E F'']
    [Algebra F F''] [IsScalarTower E F F''] (σ : F'' ≃ₐ[F] F'') : ConstantPreservingAut₃ E F'' :=
  ⟨σ.toRingEquiv, fun c => ⟨c, by
      change σ (algebraMap E F'' c) = _
      rw [IsScalarTower.algebraMap_apply E F F'', σ.commutes]⟩,
    fun c => ⟨c, by
      change σ.symm (algebraMap E F'' c) = _
      rw [IsScalarTower.algebraMap_apply E F F'', σ.symm.commutes]⟩⟩

theorem isDiv_push {E F'' : Type} [Field E] [Field F''] [Algebra E F'']
    (s : ConstantPreservingAut₃ E F'') {h : F''} {D : HDiv E F''} (hD : IsDivOf E F'' h D) :
    IsDivOf E F'' (s.σ h) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

theorem isDivisorDivisibleOff_algEquiv_apply {E F F'' : Type} [Field E] [Field F] [Field F''] [Algebra E F]
    [Algebra E F''] [Algebra F F''] [IsScalarTower E F F''] (S : Set (HPlace E F)) (l : ℕ)
    (σ : F'' ≃ₐ[F] F'') {f : F''} (hf : IsDivisorDivisibleOff (PlacesOverSet (F := F) (F' := F'') S) l f) :
    IsDivisorDivisibleOff (PlacesOverSet (F := F) (F' := F'') S) l (σ f) := by
  obtain ⟨hf0, D, hD, hdv⟩ := hf
  let s := RelativeAutKeepingConstants (E := E) σ
  refine ⟨(_root_.map_ne_zero σ).2 hf0, HDiv.push s D, isDiv_push s hD, fun P hP => ?_⟩
  rw [← HPlace.push_inv s P, HDiv.push_apply]
  apply hdv
  intro hm
  apply hP
  obtain ⟨Q, hQ, hPQ⟩ := hm
  refine ⟨Q, hQ, ?_⟩
  rw [← hPQ]
  change P.1.comap (algebraMap F F'') = (P.1.comap (s.inv.σ.symm.toRingHom)).comap (algebraMap F F'')
  rw [ValuationSubring.comap_comap]
  congr 1
  ext x
  change algebraMap F F'' x = σ (algebraMap F F'' x)
  rw [σ.commutes]

theorem isDivisorDivisibleOff_div_pow {K L : Type} [Field K] [Field L] [Algebra K L] (T : Set (HPlace K L))
    (l : ℕ) {a b : L} (ha : IsDivisorDivisibleOff T l a) (hb : IsDivisorDivisibleOff T l b) (j : ℕ) :
    IsDivisorDivisibleOff T l (a / b ^ j) := by
  obtain ⟨ha0, Da, hDa, hda⟩ := ha
  obtain ⟨hb0, Db, hDb, hdb⟩ := hb
  refine ⟨div_ne_zero ha0 (pow_ne_zero _ hb0), Da - (j : ℤ) • Db, fun V t ht => ?_, fun P hP => ?_⟩
  · have ht0 := Voc_unif_ne_zero V ht
    rw [map_div₀, map_pow, hDa V t ht, hDb V t ht, Finsupp.sub_apply, Finsupp.smul_apply,
      smul_eq_mul, zpow_sub₀ ht0, zpow_mul', zpow_natCast]
  · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_sub (hda P hP) (dvd_mul_of_dvd_right (hdb P hP) _)


theorem goodRed_red_mul_of_mem {E : Type} [Field E] {O : ValuationSubring E} {L Lb : Type} [Field L]
    [Algebra E L] [Field Lb] [Algebra (IsLocalRing.ResidueField O) Lb] (G : GoodRed E O L Lb)
    {x y : L} (hx : x ∈ G.A) (hy : y ∈ G.A) : G.red (x * y) = G.red x * G.red y := by
  rw [Defs_red_mem G (G.A.mul_mem _ _ hx hy), Defs_red_mem G hx, Defs_red_mem G hy, ← map_mul]
  rfl

theorem goodRed_inv_mem_and_red_inv {E : Type} [Field E] {O : ValuationSubring E} {L Lb : Type} [Field L]
    [Algebra E L] [Field Lb] [Algebra (IsLocalRing.ResidueField O) Lb] (G : GoodRed E O L Lb)
    {x : L} (hx : x ∈ G.A) (hr : G.red x ≠ 0) : x⁻¹ ∈ G.A ∧ G.red x⁻¹ = (G.red x)⁻¹ := by
  have hv1 : G.A.valuation x ≤ 1 := (G.A.valuation_le_one_iff _).2 hx
  have hv : G.A.valuation x = 1 := by
    refine le_antisymm hv1 (not_lt.1 fun h => hr ?_)
    rw [Defs_red_mem G hx]
    exact (G.res_eq_zero ⟨x, hx⟩).2 h
  have hx0 : x ≠ 0 := by
    intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hi : x⁻¹ ∈ G.A := by
    rw [← G.A.valuation_le_one_iff, map_inv₀, hv, inv_one]
  refine ⟨hi, ?_⟩
  have : G.red x * G.red x⁻¹ = 1 := by
    rw [← goodRed_red_mul_of_mem G hx hi, mul_inv_cancel₀ hx0, Defs_red_mem G G.A.one_mem]
    exact map_one _
  exact eq_inv_of_mul_eq_one_right this

theorem exists_eq_pow_mul_pow_of_red_eq (hN : ReductionOfNonPowerIsNonPower) {E : Type} [Field E] {O : ValuationSubring E}
    {L Lb : Type} [Field L] [Algebra E L] [Field Lb] [Algebra (IsLocalRing.ResidueField O) Lb]
    {T : Set (HPlace E L)} {l : ℕ} (hE : IsClosedEquicharRankOneValuedField E O) (hl : l.Prime)
    (hl0 : (l : IsLocalRing.ResidueField O) ≠ 0) (R : GoodReductionWithPlaces E O L Lb T) {f g : L}
    (hf : f ∈ R.Gr.A) (hfu : IsDivisorDivisibleOff T l f) (hr : R.Gr.red f ≠ 0) (hg : g ∈ R.Gr.A)
    (hgu : IsDivisorDivisibleOff T l g) (hg0 : R.Gr.red g ≠ 0) (j : ℕ) (e : Lb)
    (hrel : R.Gr.red g = R.Gr.red f ^ j * e ^ l) : ∃ u : L, g = f ^ j * u ^ l := by
  obtain ⟨hi, hri⟩ := goodRed_inv_mem_and_red_inv R.Gr hf hr
  have hfj : (f⁻¹) ^ j ∈ R.Gr.A := R.Gr.A.pow_mem hi j
  have hh : g / f ^ j ∈ R.Gr.A := by
    rw [div_eq_mul_inv, ← inv_pow]; exact R.Gr.A.mul_mem _ _ hg hfj
  have hred : R.Gr.red (g / f ^ j) = e ^ l := by
    rw [div_eq_mul_inv, ← inv_pow, goodRed_red_mul_of_mem R.Gr hg hfj]
    have hp : ∀ n : ℕ, R.Gr.red (f⁻¹ ^ n) = (R.Gr.red f)⁻¹ ^ n := by
      intro n
      induction n with
      | zero => rw [pow_zero, pow_zero, Defs_red_mem R.Gr R.Gr.A.one_mem]; exact map_one _
      | succ n ih =>
        rw [pow_succ, goodRed_red_mul_of_mem R.Gr (R.Gr.A.pow_mem hi n) hi, ih, hri, pow_succ]
    rw [hp, hrel, inv_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr), one_mul]
  have hf0 : f ≠ 0 := hfu.1
  by_contra hno
  have hnp : ¬ ∃ c : L, c ^ l = g / f ^ j := by
    rintro ⟨c, hc⟩
    apply hno
    exact ⟨c, by rw [hc, mul_div_cancel₀ _ (pow_ne_zero _ hf0)]⟩
  have hred0 : R.Gr.red (g / f ^ j) ≠ 0 := by
    intro h0
    apply hg0
    rw [hrel]
    rw [hred] at h0
    rw [pow_eq_zero_iff hl.ne_zero] at h0
    rw [h0, zero_pow hl.ne_zero, mul_zero]
  apply hN E O L Lb T l hE hl hl0 R (g / f ^ j) hh (isDivisorDivisibleOff_div_pow T l hgu hfu j) hred0 hnp
  exact ⟨e, by rw [← Defs_red_mem R.Gr hh, hred]⟩

end G
end PadicSections
