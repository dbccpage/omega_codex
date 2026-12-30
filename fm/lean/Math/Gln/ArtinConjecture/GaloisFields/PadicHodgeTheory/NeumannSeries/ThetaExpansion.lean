import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.NeumannSeries.SeriesOrders
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.ActionMultiplicative
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent
namespace ArtinGaloisProofs.gap178k
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_fixedFieldIntegers_iff (x : Fl p) : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) ↔ ∀ h ∈ kerEps (p := p), σF h x = x := Iff.rfl

theorem kerEps_conj {g h : Γ p} (hh : h ∈ kerEps (p := p)) : g⁻¹ * h * g ∈ kerEps (p := p) := by
  have hn : (kerEps (p := p)).Normal := by unfold kerEps; exact MonoidHom.normal_ker _
  simpa using hn.conj_mem h hh g⁻¹

theorem galois_mem_OE (g : Γ p) {x : Fl p} (hx : x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) : σF g x ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have e : h * g = g * (g⁻¹ * h * g) := by group
  rw [← σF_mul, e, σF_mul, hx _ (kerEps_conj hh)]

theorem ratio_zpow_mem_fixedFieldIntegers {z : Fl p} (hz : IsZeta z) (g : Γ p) (n : ℤ) :
    (((ratio z g) ^ n : (Fl p)ˣ) : Fl p) ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by
  intro h hh
  have h1 : ratio z h = 1 := ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hh)
  have h2 : ratio z (g⁻¹ * h * g) = 1 := ArtinGaloisProofs.CyclotomicDescentTrace.ratio_one hz (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem (kerEps_conj hh))
  have e1 := ArtinGaloisProofs.CircleCohomologyDescent.ratio_zpow hz h g n
  have e2 := ArtinGaloisProofs.CircleCohomologyDescent.ratio_zpow hz g (g⁻¹ * h * g) n
  rw [h1, one_zpow, Units.val_one, mul_one] at e1
  rw [h2, one_zpow, Units.val_one, map_one, one_mul] at e2
  have e : h * g = g * (g⁻¹ * h * g) := by group
  rw [← e1, e, e2]

theorem varpi_mem_fixedFieldIntegers {z : Fl p} (hz : IsZeta z) : varpi z ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := fun h hh =>
  ArtinGaloisProofs.CyclotomicDescentTrace.varpi_fix hz h (ArtinGaloisProofs.CyclotomicDescentTrace.chi_of_mem hh)

theorem isHat_add {z : Fl p} {f g : ℤ → Fl p} (hf : IsHat z f) (hg : IsHat z g) : IsHat z (f + g) := by
  intro k
  refine ((hf k).union (hg k)).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq, Set.mem_union] at hn ⊢
  by_contra hc; push_neg at hc; exact hn (by simpa using dvd_add hc.1 hc.2)

theorem isHat_sub {z : Fl p} {f g : ℤ → Fl p} (hf : IsHat z f) (hg : IsHat z g) : IsHat z (f - g) := by
  intro k
  refine ((hf k).union (hg k)).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq, Set.mem_union] at hn ⊢
  by_contra hc; push_neg at hc; exact hn (by simpa using dvd_sub hc.1 hc.2)

theorem isHat_smul {z : Fl p} (a : Fl p) {f : ℤ → Fl p} (hf : IsHat z f) : IsHat z (a • f) := by
  intro k
  refine (hf k).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq] at hn ⊢
  intro hc; exact hn (by simpa [smul_eq_mul] using hc.mul_left a)

theorem isHat_completedCircleMulXPow {z : Fl p} (j : ℕ) {f : ℤ → Fl p} (hf : IsHat z f) : IsHat z (completedCircleMulXPow z j f) := by
  intro k
  refine ((hf k).image (· + (j : ℤ))).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq, Set.mem_image] at hn ⊢
  refine ⟨n - j, fun hc => hn ?_, by ring⟩
  rw [completedCircleMulXPow]; exact hc.mul_left _

theorem isHat_completedCircleAction {z : Fl p} (g : Γ p) {f : ℤ → Fl p} (hf : IsHat z f) : IsHat z (completedCircleAction z g f) := by
  intro k
  refine (hf k).subset fun n hn => ?_
  simp only [Set.mem_setOf_eq] at hn ⊢
  intro hc; exact hn (by rw [completedCircleAction]; exact ((dvd_σF_iff k g _).2 hc).mul_right _)

theorem isHat_zero (z : Fl p) : IsHat z (0 : ℤ → Fl p) := fun k => by simp

theorem eSer_zero (z : Fl p) : IsFixedFieldSeries z (0 : ℤ → Fl p) := ⟨isHat_zero z, fun n => by simpa using (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).zero_mem⟩

theorem isFixedFieldSeries_add {z : Fl p} {f g : ℤ → Fl p} (hf : IsFixedFieldSeries z f) (hg : IsFixedFieldSeries z g) : IsFixedFieldSeries z (f + g) :=
  ⟨isHat_add hf.1 hg.1, fun n => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).add_mem (hf.2 n) (hg.2 n)⟩

theorem eSer_sub {z : Fl p} {f g : ℤ → Fl p} (hf : IsFixedFieldSeries z f) (hg : IsFixedFieldSeries z g) : IsFixedFieldSeries z (f - g) :=
  ⟨isHat_sub hf.1 hg.1, fun n => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).sub_mem (hf.2 n) (hg.2 n)⟩

theorem eSer_smul₂ {z : Fl p} {a : Fl p} (ha : a ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p)) {f : ℤ → Fl p} (hf : IsFixedFieldSeries z f) : IsFixedFieldSeries z (a • f) :=
  ⟨isHat_smul a hf.1, fun n => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem ha (hf.2 n)⟩

theorem natCast_mem_fixedFieldIntegers (j : ℕ) : (j : Fl p) ∈ ArtinGalois.CyclotomicTiltDescent.OE (p := p) := by simpa using (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).natCast_mem j

theorem eSer_completedCircleMulXPow {z : Fl p} (hz : IsZeta z) (j : ℕ) {f : ℤ → Fl p} (hf : IsFixedFieldSeries z f) : IsFixedFieldSeries z (completedCircleMulXPow z j f) :=
  ⟨isHat_completedCircleMulXPow j hf.1, fun n => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem ((ArtinGalois.CyclotomicTiltDescent.OE (p := p)).pow_mem (varpi_mem_fixedFieldIntegers hz) _) (hf.2 _)⟩

theorem eSer_completedCircleAction {z : Fl p} (hz : IsZeta z) (g : Γ p) {f : ℤ → Fl p} (hf : IsFixedFieldSeries z f) : IsFixedFieldSeries z (completedCircleAction z g f) :=
  ⟨isHat_completedCircleAction g hf.1, fun n => (ArtinGalois.CyclotomicTiltDescent.OE (p := p)).mul_mem (galois_mem_OE g (hf.2 n)) (ratio_zpow_mem_fixedFieldIntegers hz g n)⟩

theorem eSer_finset_sum {z : Fl p} {ι : Type} (s : Finset ι) (F : ι → ℤ → Fl p) (h : ∀ i ∈ s, IsFixedFieldSeries z (F i)) :
    IsFixedFieldSeries z (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eSer_zero z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isFixedFieldSeries_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem eSer_actH_of_isZeta {z : Fl p} (hz : IsZeta z) (c : ℕ) (g : Γ p) {f : ℤ → Fl p} (hf : IsFixedFieldSeries z f) :
    IsFixedFieldSeries z (twistedTruncatedAction z c g f) := by
  unfold twistedTruncatedAction
  exact eSer_finset_sum _ _ fun j _ => eSer_smul₂ (natCast_mem_fixedFieldIntegers (p := p) _) (eSer_completedCircleMulXPow hz j (eSer_completedCircleAction hz g hf))

theorem natCast_eq_zero_of {x : ℕ} (hx : ((x : ℕ) : ZMod p) = 0) : (x : Fl p) = 0 := by
  rw [← map_natCast (ZMod.castHom (dvd_refl p) (Fl p)), hx, map_zero]

theorem theta_expand (hθ : Theta178 (p := p)) {z : Fl p} {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
    (he : EpsNear m γ) (hne : ¬ EpsNear (m + 1) γ) {k : ℕ} {f : ℤ → Fl p} (hf : VarpiPowDvdCoeff z k f) :
    VarpiPowDvdCoeff z (k + 2 * p ^ m) (twistedTruncatedAction z c γ f - completedCircleAction z γ f -
      ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : Fl p) • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ f)) := by
  obtain ⟨h0, h1⟩ := hθ γ m c hm hmc he hne
  have hP0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hPN : p ^ m ≤ (ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c := by
    by_contra hlt; push_neg at hlt
    exact h1 (by rw [Nat.choose_eq_zero_of_lt hlt]; simp)
  have hmem0 : 0 ∈ Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c + 1) := by simp
  have hmemP : p ^ m ∈ (Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c + 1)).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]; exact ⟨hP0, by omega⟩
  have key : twistedTruncatedAction z c γ f - completedCircleAction z γ f -
      ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : Fl p) • completedCircleMulXPow z (p ^ m) (completedCircleAction z γ f) =
      ∑ j ∈ ((Finset.range ((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c + 1)).erase 0).erase (p ^ m),
        ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose j : ℕ) : Fl p) • completedCircleMulXPow z j (completedCircleAction z γ f) := by
    unfold twistedTruncatedAction
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemP]
    have e0 : completedCircleMulXPow z 0 (completedCircleAction z γ f) = completedCircleAction z γ f := by funext n; simp [completedCircleMulXPow]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, e0]
    abel
  rw [key]
  refine divW_sum _ _ fun j hj => ?_
  simp only [Finset.mem_erase, Finset.mem_range] at hj
  obtain ⟨hjP, hj0, _⟩ := hj
  by_cases hd : p ^ m ∣ j
  · obtain ⟨t, rfl⟩ := hd
    have ht : 2 ≤ t := by
      rcases t with _ | _ | t
      · simp at hj0
      · simp at hjP
      · omega
    refine divW_smul _ (divW_of_le (divW_completedCircleMulXPow _ (divW_completedCircleAction γ hf)) ?_)
    have : p ^ m * 2 ≤ p ^ m * t := Nat.mul_le_mul_left _ ht
    omega
  · rw [natCast_eq_zero_of (h0 j (Nat.pos_of_ne_zero hj0) hd), zero_smul]
    exact divW_zero_series z _

theorem theta_unit (hθ : Theta178 (p := p)) {γ : Γ p} {m c : ℕ} (hm : 2 ≤ m) (hmc : m < c)
    (he : EpsNear m γ) (hne : ¬ EpsNear (m + 1) γ) :
    ∃ j : ℕ, (j : Fl p) * ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : Fl p) = 1 := by
  obtain ⟨-, h1⟩ := hθ γ m c hm hmc he hne
  set x : ZMod p := ((((ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ).appr c).choose (p ^ m) : ℕ) : ZMod p) with hxdef
  refine ⟨(x⁻¹).val, ?_⟩
  have e := congrArg (ZMod.castHom (dvd_refl p) (Fl p)) (inv_mul_cancel₀ h1)
  rw [map_mul, map_one] at e
  rw [← e, ← map_natCast (ZMod.castHom (dvd_refl p) (Fl p)) (x⁻¹).val, ZMod.natCast_zmod_val,
    ← map_natCast (ZMod.castHom (dvd_refl p) (Fl p))]

end
end ArtinGaloisProofs.gap178k
