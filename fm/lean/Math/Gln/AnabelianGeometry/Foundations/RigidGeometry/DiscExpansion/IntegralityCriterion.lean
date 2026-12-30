import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.RingHomExtension
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.GaloisFixedPlaces
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PowerSeriesOnDisc
open LaurentSeriesCauchyProduct
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {wj : M.SpecialFibrePlace} {tj : F} {c : F → ℕ → Ω}
  {K : Type} [NormedCommRing K] (L : Lr 0 ℂ_[l] K)
def IsExpansionMap (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (wj : M.SpecialFibrePlace) (tj : F) (c : F → ℕ → Ω) (ex : F →+* K) : Prop :=
  (∀ a, IsRegularOverDisc M wj a → ex a = ph L b c a) ∧ ∀ a, ∃ (m : ℕ) (z : Fin m → Ω),
    (∀ s, ‖b.j (z s)‖ < 1) ∧ IsRegularOverDisc M wj ((∏ s, (tj - algebraMap Ω F (z s))) * a) ∧
      ex a = ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a) * ∏ s, L.of (gz (b.j (z s)))
theorem norm_le_one_iff_coeff_norm_le_one {x : K} : ‖x‖ ≤ 1 ↔ ∀ j i, ‖L.co x j i‖ ≤ 1 := L.nr x 1 zero_le_one
theorem boundedLaurent_norm_one_le (L : Lr 0 ℂ_[l] K) : ‖(1 : K)‖ ≤ 1 := by
  rw [norm_le_one_iff_coeff_norm_le_one L, ← map_one L.c]
  intro j i
  rw [L.cs]
  split_ifs <;> simp
theorem norm_prod_invLinearFactor_le_one {m : ℕ} (z : Fin m → ℂ_[l]) (hz : ∀ s, ‖z s‖ < 1) : ‖∏ s, L.of (gz (z s))‖ ≤ 1 := by
  induction m with
  | zero => simpa using boundedLaurent_norm_one_le L
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    refine (norm_mul_le _ _).trans ?_
    have h1 := norm_invLinearFactor_le_one L (hz 0)
    have h2 := ih (fun s => z s.succ) (fun s => hz s.succ)
    nlinarith [norm_nonneg (L.of (gz (z 0))), norm_nonneg (∏ s : Fin m, L.of (gz (z s.succ)))]
theorem bO (z : Ω) : z ∈ b.O ↔ ‖b.j z‖ ≤ 1 := b.ok.2.2.1 z
theorem r_small {z : b.O} (hz : ‖b.j z‖ < 1) : b.r z = 0 := by
  by_contra h
  have hR : IsLocalHom b.r := b.ok.1.2.2
  have hu : IsUnit z := isUnit_of_map_unit b.r z (isUnit_iff_ne_zero.2 h)
  obtain ⟨v, hv⟩ := hu
  have h1 : (z : Ω) * ((v⁻¹ : b.Oˣ) : b.O) = 1 := by rw [← hv]; exact congrArg Subtype.val v.mul_inv
  have h2 : ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ ≤ 1 := (bO _).1 ((v⁻¹ : b.Oˣ) : b.O).2
  have h3 : ‖b.j (z : Ω)‖ * ‖b.j ((v⁻¹ : b.Oˣ) : b.O)‖ = 1 := by rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  nlinarith [norm_nonneg (b.j ((v⁻¹ : b.Oˣ) : b.O)), norm_nonneg (b.j (z : Ω))]
section H
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c)
include hc
theorem gsV : LiesOverGaussPoint₂ b M.t (M.V wj.1) := (M.ff.2.2.2 _).2 ⟨wj.1, rfl⟩
theorem algebraMap_mem_gaussValuationRing {z : Ω} (hz : z ∈ b.O) : algebraMap Ω F z ∈ M.V wj.1 := ((gsV hc).1 z).2 hz
theorem tV : tj ∈ M.V wj.1 := (hc.ob tj hc.lw.1).2 (fun n => by
  rw [hc.ct]
  split_ifs
  · exact b.O.one_mem
  · exact b.O.zero_mem)
include hH
theorem linearFactor_mem_and_inv_mem {z : Ω} (hz : ‖b.j z‖ < 1) : tj - algebraMap Ω F z ∈ M.V wj.1 ∧ (tj - algebraMap Ω F z)⁻¹ ∈ M.V wj.1 := by
  have hzO : z ∈ b.O := (bO z).2 hz.le
  have hm : tj - algebraMap Ω F z ∈ M.V wj.1 := (M.V wj.1).sub_mem (tV hc) (algebraMap_mem_gaussValuationRing hc hzO)
  refine ⟨hm, ?_⟩
  have hR : IsLocalHom (M.R wj.1) := (M.rd wj.1).2.1
  have hx : (⟨_, hm⟩ : M.V wj.1) = ⟨tj, tV hc⟩ - ⟨algebraMap Ω F z, algebraMap_mem_gaussValuationRing hc hzO⟩ := rfl
  have e1 : M.R wj.1 ⟨algebraMap Ω F z, algebraMap_mem_gaussValuationRing hc hzO⟩ = 0 := by
    have := (M.rd wj.1).2.2.2 ⟨z, hzO⟩ (algebraMap_mem_gaussValuationRing hc hzO)
    rw [this, r_small hz, map_zero]
  have e2 : M.R wj.1 ⟨tj, tV hc⟩ ≠ 0 := by
    have h1 : M.red wj.1 tj = M.R wj.1 ⟨tj, tV hc⟩ := dif_pos (tV hc)
    rw [← h1]
    intro h0
    have := Voc_unif_ne_zero wj.2 hH.un
    rw [h0, map_zero] at this
    exact this rfl
  have hne : M.R wj.1 ⟨_, hm⟩ ≠ 0 := by rw [hx, map_sub, e1, sub_zero]; exact e2
  have hu : IsUnit (⟨_, hm⟩ : M.V wj.1) := isUnit_of_map_unit (M.R wj.1) _ (isUnit_iff_ne_zero.2 hne)
  exact ((GaloisFixesSpecialFibrePoles.unit_iff _ _).1 hu).2
theorem dV {m : ℕ} (z : Fin m → Ω) (hz : ∀ s, ‖b.j (z s)‖ < 1) :
    (∏ s, (tj - algebraMap Ω F (z s))) ∈ M.V wj.1 ∧ (∏ s, (tj - algebraMap Ω F (z s)))⁻¹ ∈ M.V wj.1 := by
  refine ⟨prod_mem (fun s _ => (linearFactor_mem_and_inv_mem hH hc (hz s)).1), ?_⟩
  rw [← Finset.prod_inv_distrib]
  exact prod_mem (fun s _ => (linearFactor_mem_and_inv_mem hH hc (hz s)).2)
end H
section E
variable (hc : D1LocP M k τ wj tj c) {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hc hex
theorem ex_co {a : F} (ha : IsRegularOverDisc M wj a) : L.co (ex a) = ps (cf b c a) := by rw [hex.1 a ha, co_ph_eq_ps_cf L hc ha]
theorem se (a : F) (ha : IsRegularOverDisc M wj a) (n : ℕ) : b.j (c a n) = L.co (ex a) 0 (n : ℤ) := by
  rw [ex_co L hc hex ha]
  simp [ps, cf]
theorem coeff_neg_eq_zero_of_regular (a : F) (ha : IsRegularOverDisc M wj a) : ∀ n < (0 : ℤ), L.co (ex a) 0 n = 0 := by
  intro n hn
  rw [ex_co L hc hex ha]
  simp [ps, not_le.2 hn]
end E
section N
variable (hH : IsDiscParameter M k τ wj tj) (hc : D1LocP M k τ wj tj c)
include hc
theorem dL (L : Lr 0 ℂ_[l] K) {m : ℕ} (z : Fin m → Ω) : IsRegularOverDisc M wj (∏ s, (tj - algebraMap Ω F (z s))) :=
  (isRegularOverDisc_prod_and_ph_prod L hc _ _ (fun s => isRegularOverDisc_sub_algebraMap hc (z s))).1
theorem dU {m : ℕ} (z : Fin m → Ω) (hz : ∀ s, ‖b.j (z s)‖ < 1) :
    ph L b c (∏ s, (tj - algebraMap Ω F (z s))) * ∏ s, L.of (gz (b.j (z s))) = 1 := by
  rw [(isRegularOverDisc_prod_and_ph_prod L hc _ _ (fun s => isRegularOverDisc_sub_algebraMap hc (z s))).2, ← Finset.prod_mul_distrib]
  simp only [ph_sub_algebraMap L hc, lin_inv L (hz _)]
  simp
theorem phV {y : F} (hy : IsRegularOverDisc M wj y) : y ∈ M.V wj.1 ↔ ‖ph L b c y‖ ≤ 1 := by
  rw [hc.ob y hy, norm_le_one_iff_coeff_norm_le_one L, co_ph_eq_ps_cf L hc hy]
  constructor
  · intro h j i
    simp only [ps, cf]
    split_ifs
    · exact (bO _).1 (h _)
    · simp
  · intro h n
    have h1 := h 0 n
    simp only [ps, cf, Nat.cast_nonneg, if_true, Int.toNat_natCast] at h1
    exact (bO _).2 h1
theorem boundedLaurent_one_ne_zero (L : Lr 0 ℂ_[l] K) : (1 : K) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => L.co x 0 0) h
  simp only [map_zero] at h1
  rw [← map_one L.c, L.cs] at h1
  simp at h1
theorem d_ne (L : Lr 0 ℂ_[l] K) {m : ℕ} (z : Fin m → Ω) (hz : ∀ s, ‖b.j (z s)‖ < 1) : (∏ s, (tj - algebraMap Ω F (z s))) ≠ 0 := by
  intro h
  have h1 := dU L hc z hz
  rw [h, ← map_zero (algebraMap Ω F), disc_expansion_algebraMap L hc, map_zero, map_zero, zero_mul] at h1
  exact boundedLaurent_one_ne_zero hc L h1.symm
variable {ex : F →+* K} (hex : IsExpansionMap L b M wj tj c ex)
include hH hex
theorem nm1 (a : F) : a ∈ M.V wj.1 ↔ ∀ n, ‖L.co (ex a) 0 n‖ ≤ 1 := by
  obtain ⟨m, z, hz, hL, he⟩ := hex.2 a
  obtain ⟨hdV, hdi⟩ := dV hH hc z hz
  have hU := norm_prod_invLinearFactor_le_one L (fun s => b.j (z s)) hz
  have hd1 := dU L hc z hz
  constructor
  · intro ha
    have h2 := (phV L hc hL).1 (mul_mem hdV ha)
    have h3 : ‖ex a‖ ≤ 1 := by
      rw [he]
      exact (norm_mul_le _ _).trans (mul_le_one₀ h2 (norm_nonneg _) hU)
    intro n
    exact (norm_le_one_iff_coeff_norm_le_one L).1 h3 0 n
  · intro h
    have h3 : ‖ex a‖ ≤ 1 := (norm_le_one_iff_coeff_norm_le_one L).2 (fun j i => by obtain rfl := Fin.fin_one_eq_zero j; exact h i)
    have h4 : ph L b c ((∏ s, (tj - algebraMap Ω F (z s))) * a) = ex a * ph L b c (∏ s, (tj - algebraMap Ω F (z s))) := by
      rw [he, mul_assoc, mul_comm (∏ s, L.of (gz (b.j (z s)))), hd1, mul_one]
    have h5 : ‖ph L b c (∏ s, (tj - algebraMap Ω F (z s)))‖ ≤ 1 := (phV L hc (dL hc L z)).1 hdV
    have h6 : (∏ s, (tj - algebraMap Ω F (z s))) * a ∈ M.V wj.1 := (phV L hc hL).2 (by
      rw [h4]
      exact (norm_mul_le _ _).trans (mul_le_one₀ h3 (norm_nonneg _) h5))
    have h7 : a = (∏ s, (tj - algebraMap Ω F (z s)))⁻¹ * ((∏ s, (tj - algebraMap Ω F (z s))) * a) := by
      rw [← mul_assoc, inv_mul_cancel₀ (d_ne hc L z hz), one_mul]
    rw [h7]
    exact mul_mem hdi h6
end N
end PowerSeriesOnDisc
end PadicSections.G.LocalCurveModels
