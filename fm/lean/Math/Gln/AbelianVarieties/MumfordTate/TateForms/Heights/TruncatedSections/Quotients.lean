import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.UniformSize

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

theorem map_mem_padicClosureField_and_norm_le_one (h : Std Φ K l) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k) (f : RegK Φ K) :
    Δ.φ f ∈ padicClosureField p io K ∧ ‖Δ.φ f‖ ≤ 1 ∧ Δ.φ f ∈ Φ.Kx io K Δ.z Δ.x := by
  obtain ⟨hz, hK, ⟨hg, hn, ⟨hx, -⟩, -⟩, -⟩ := Δ.pt
  obtain ⟨ψ, hψ⟩ := val_reg h io hz hg hn
  have e : Δ.φ f = ψ f := by rw [Δ.eq.1, (hψ f).1]
  refine ⟨?_, by rw [e]; exact (hψ f).2.1, by rw [e]; exact (hψ f).2.2⟩
  rw [Δ.eq.1]
  obtain ⟨F, hF⟩ := ser_K h ⟨Δ.z, hz⟩ hK f.2
  refine val_mem_padicClosureField io (fun β => ?_) hx (fun i => ?_)
  · rw [← hF, MvPowerSeries.coeff_map]; exact (MvPowerSeries.coeff β F).2
  · rw [← Δ.eq.2.1 i]; exact SetLike.coe_mem _

theorem map_coordinate_eq_padic_point (h : Std Φ K l) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k) (i : Fin n) :
    Δ.φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = Δ.x i := by
  rw [Δ.eq.1]; exact value_extendZero_coordinate h.fam io Δ.pt.1 Δ.x i

def quotientSubfield (kF : Subfield ℂ_[p]) (R : Subring ℂ_[p]) : Subfield ℂ_[p] where
  carrier := {x | x ∈ kF ∧ ∃ a ∈ R, a ≠ 0 ∧ a * x ∈ R}
  mul_mem' := by
    rintro x y ⟨hx, a, ha, ha0, hax⟩ ⟨hy, b, hb, hb0, hby⟩
    refine ⟨mul_mem hx hy, a * b, mul_mem ha hb, mul_ne_zero ha0 hb0, ?_⟩
    rw [show a * b * (x * y) = (a * x) * (b * y) by ring]; exact mul_mem hax hby
  one_mem' := ⟨one_mem _, 1, one_mem _, one_ne_zero, by simpa using one_mem R⟩
  add_mem' := by
    rintro x y ⟨hx, a, ha, ha0, hax⟩ ⟨hy, b, hb, hb0, hby⟩
    refine ⟨add_mem hx hy, a * b, mul_mem ha hb, mul_ne_zero ha0 hb0, ?_⟩
    rw [show a * b * (x + y) = b * (a * x) + a * (b * y) by ring]; exact add_mem (mul_mem hb hax) (mul_mem ha hby)
  zero_mem' := ⟨zero_mem _, 1, one_mem _, one_ne_zero, by simpa using zero_mem R⟩
  neg_mem' := by
    rintro x ⟨hx, a, ha, ha0, hax⟩
    exact ⟨neg_mem hx, a, ha, ha0, by rw [mul_neg]; exact neg_mem hax⟩
  inv_mem' := by
    rintro x ⟨hx, a, ha, ha0, hax⟩
    by_cases h0 : x = 0
    · subst h0; rw [inv_zero]; exact ⟨zero_mem _, 1, one_mem _, one_ne_zero, by simpa using zero_mem R⟩
    · exact ⟨inv_mem hx, a * x, hax, mul_ne_zero ha0 h0, by rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]; exact ha⟩

theorem ratCast_mem_quotientSubfield (kF : Subfield ℂ_[p]) (R : Subring ℂ_[p]) (q : ℚ) : algebraMap ℚ ℂ_[p] q ∈ quotientSubfield kF R := by
  rw [eq_ratCast]
  refine ⟨SubfieldClass.ratCast_mem _ q, (q.den : ℂ_[p]), natCast_mem _ _, Nat.cast_ne_zero.2 q.den_nz, ?_⟩
  have : (q.den : ℂ_[p]) * (q : ℂ_[p]) = q.num := by rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  rw [this]; exact intCast_mem _ _

theorem mem_padicClosureField_and_exists_mul_mem_range (h : Std Φ K l) {io : ℂ →+* ℂ_[p]} {k : ℕ} (Δ : Dat Φ K io k) :
    ∀ x ∈ Φ.Kx io K Δ.z Δ.x, x ∈ padicClosureField p io K ∧ ∃ a ∈ Δ.φ.range, a ≠ 0 ∧ a * x ∈ Δ.φ.range := by
  haveI := h.fin
  have hz := Δ.pt.1
  have hR : ∀ y ∈ Δ.φ.range, y ∈ padicClosureField p io K := by rintro _ ⟨f, rfl⟩; exact (map_mem_padicClosureField_and_norm_le_one h Δ f).1
  have memR : ∀ f, Δ.φ f ∈ quotientSubfield (padicClosureField p io K) Δ.φ.range := fun f =>
    ⟨hR _ ⟨f, rfl⟩, 1, one_mem _, one_ne_zero, by rw [one_mul]; exact ⟨f, rfl⟩⟩
  have gens : insert (Φ.val io Δ.z Δ.x Φ.a) (io '' K ∪ Set.range Δ.x) ⊆
      ((quotientSubfield (padicClosureField p io K) Δ.φ.range).toIntermediateField (ratCast_mem_quotientSubfield _ _) : Set ℂ_[p]) := by
    rintro y (rfl | ⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · have e : Δ.φ ⟨_, a_mem⟩ = Φ.val io Δ.z Δ.x Φ.a := by rw [Δ.eq.1]; exact val_res h.fam io hz Δ.x Φ.a
      rw [← e]; exact memR _
    · have hx : IsAlgebraic ℚ (algebraMap K ℂ ⟨c, hc⟩) := (Algebra.IsAlgebraic.isAlgebraic (⟨c, hc⟩ : K)).algebraMap
      have hx' : IsAlgebraic ℤ (algebraMap K ℂ ⟨c, hc⟩) := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hx
      obtain ⟨d, hd, hi⟩ := hx'.exists_integral_multiple
      have hmem : (d : ℂ) * c ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨mul_mem (intCast_mem K d) hc, by simpa [zsmul_eq_mul] using hi⟩
      have e : Δ.φ ⟨_, pol_le (cst_pol hmem)⟩ = io ((d : ℂ) * c) := by rw [Δ.eq.1]; exact val_cst h.fam io hz Δ.x _
      refine ⟨map_mem_padicClosureField io hc, Δ.φ (d : RegK Φ K), ⟨_, rfl⟩, by rw [map_intCast]; exact_mod_cast hd, ?_⟩
      rw [map_intCast, ← map_intCast io, ← map_mul, ← e]; exact ⟨_, rfl⟩
    · rw [← map_coordinate_eq_padic_point h Δ i]; exact memR _
  intro x hx
  exact IntermediateField.adjoin_le_iff.2 gens hx

end MumfordTateTateForms.LU.S
