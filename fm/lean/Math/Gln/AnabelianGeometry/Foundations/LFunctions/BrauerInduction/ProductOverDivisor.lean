import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductiveInvariant
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductOverDivisor
open HE HR
open InductionInGroup InductiveInvariant LocalFrobenius ComapCoprimePartFixed
theorem cnt {ι β : Type} [Fintype ι] (φ : ι → β) (w : β → ℕ) (v : ι → ℕ) (h0 : ∀ i, w (φ i) ≠ 0) (h1 : ∀ i, w (φ i) ≤ v i)
    (h : ∑ b ∈ Finset.univ.image φ, w b = ∑ i, v i) : Function.Injective φ ∧ ∀ i, w (φ i) = v i := by
  have a : ∀ b ∈ Finset.univ.image φ, w b ≤ (Finset.univ.filter fun i => φ i = b).card • w b := fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact Nat.le_mul_of_pos_left _ (Finset.card_pos.2 ⟨i, by simp⟩)
  have a1 := Finset.sum_le_sum a
  have a2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have a3 := Finset.sum_comp (s := Finset.univ) w φ
  refine ⟨fun i j e => ?_, fun i => (Finset.sum_eq_sum_iff_of_le fun i _ => h1 i).1 (by omega) i (Finset.mem_univ i)⟩
  have := (Finset.sum_eq_sum_iff_of_le a).1 (by omega) (φ j) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [smul_eq_mul, eq_comm, mul_eq_right₀ (h0 j)] at this
  exact Finset.card_le_one.1 this.le i (by simp [e]) j (by simp)
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' : Subgroup (GK K)} {s : ClosureValuationSubring K} {Z : ValuationSubringSet K} {B : Type} [CommGroup B]
def FrobeniusProductOverDivisor (p : ℕ) (H : Subgroup (GK K)) (c : ClosureValuationSubring K → ℤ) (f : GK K → B) : B := ∏ᶠ o : PlaceOrbitQuotient H, f (fr p H o.out)⁻¹ ^ c o.out
theorem finite_mulSupport_zpow_divisor {c : ClosureValuationSubring K → ℤ} (hc : {o : PlaceOrbitQuotient H | c o.out ≠ 0}.Finite) (f : PlaceOrbitQuotient H → B) :
    (Function.mulSupport fun o : PlaceOrbitQuotient H => f o ^ c o.out).Finite :=
  hc.subset fun o ho e => ho (by simp only [e, zpow_zero])
theorem prodOverDivisor_mul {c : ClosureValuationSubring K → ℤ} (hc : IsInvariantDivisorOff H Z c) (f f' : GK K → B) : FrobeniusProductOverDivisor p H c (f * f') = FrobeniusProductOverDivisor p H c f * FrobeniusProductOverDivisor p H c f' := by
  simp only [FrobeniusProductOverDivisor, Pi.mul_apply, mul_zpow]
  exact finprod_mul_distrib (finite_mulSupport_zpow_divisor hc.2.1 _) (finite_mulSupport_zpow_divisor hc.2.1 _)
variable (E : LocalFrobeniusFacts p K)
include E
theorem pd_congr₂ (h : IsOpenGaloisSubgroup₂ H) {c : ClosureValuationSubring K → ℤ} (hc : IsInvariantDivisorOff H Z c) {f f' : GK K → B} (e : ∀ g ∈ H, f g = f' g) : FrobeniusProductOverDivisor p H c f = FrobeniusProductOverDivisor p H c f' := by
  refine finprod_congr fun o => ?_
  by_cases h0 : c o.out = 0
  · simp only [h0, zpow_zero]
  · rw [e _ (H.inv_mem (E H h _ (hc.2.2 _ h0).1).1)]
theorem isInvariantDivisorOff_of_le (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) {c : ClosureValuationSubring K → ℤ} (hc : IsInvariantDivisorOff H Z c) : IsInvariantDivisorOff H' Z c :=
  ⟨fun g hg => hc.1 g (hl hg), fin_lift E h h' hl (fun s => c s ≠ 0) (fun g hg s hs => by rwa [hc.1 g hg])
    (fun s hs => (hc.2.2 s hs).1) hc.2.1, hc.2.2⟩
theorem bij [Nontrivial R] (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ H') (hs : IsPlaceOff Z s) {κ : GK K → R[X]}
    (hκ : IsNormalizedPolynomialClassFunction H' Z κ) (hu : ∀ g ∈ H', IsUnit (κ g).leadingCoeff) (g : H) (hg : g.1 = (fr p H s)⁻¹) :
    ∃ T : Finset (PlaceOrbitQuotient H'), (∀ o, o ∈ T ↔ ∃ g ∈ H, act g s = o.out) ∧
      (ik H' H κ g).leadingCoeff = ∏ o ∈ T, (κ (fr p H' o.out)⁻¹).leadingCoeff := by
  obtain ⟨T, hT, hsum⟩ := fib E h h' hl hs.1
  refine ⟨T, hT, ?_⟩
  have := fi h'
  obtain ⟨ι, _, y, m, rp, hm, hi, e⟩ := exists_inducedFactor_eq_prod_expand (H'.subgroupOf H) g
  have hF := E H h s hs.1
  have ha : ∀ i, (((y i)⁻¹ * g ^ m i * y i : H) : GK K) ∈ H' := fun i => (rp.2.2 i _).1 dvd_rfl
  rw [ik_eq_ig_subgroupOf, e, (leadingCoeff_natDegree_prod_expand _ m hm fun i => hu _ (ha i)).1]
  let φ : ι → PlaceOrbitQuotient H' := fun i => mk H' (act (y i)⁻¹ s)
  choose u hu1 hu2 using fun i => (mk_eq (φ i)).1 rfl
  have hO : ∀ i, IsPlaceOff Z (φ i).out := fun i => hu2 i ▸ of_act _ (of_act _ hs)
  have hb : ∀ i, Fr p (u i * (((y i)⁻¹ * g ^ m i * y i : H) : GK K)⁻¹ * (u i)⁻¹) (φ i).out (dg p H s * m i) := fun i => by
    have := fr_conj p (u i) (fr_conj p (y i)⁻¹ (FunctionFieldLFunctionRoots₂.isFrobenius_pow hF.2.1 (m i) (Nat.one_le_iff_ne_zero.2 (hm i))))
    rw [hu2] at this
    convert this using 3
    simp [hg, mul_assoc]
  have hb' := fun i => H'.mul_mem (H'.mul_mem (hu1 i) (H'.inv_mem (ha i))) (H'.inv_mem (hu1 i))
  have hd := fun i => (E H' h' _ (hO i).1).2.2.2.2.1 _ (hb' i) _ (hb i)
  have hI : T = Finset.univ.image φ := by
    ext o
    rw [hT, Finset.mem_image]
    refine ⟨fun ⟨x, hx, ex⟩ => ?_, fun ⟨i, _, ei⟩ => ⟨u i * (y i)⁻¹, H.mul_mem (hl (hu1 i)) (H.inv_mem (y i).2), ?_⟩⟩
    · obtain ⟨i, k, hk⟩ := rp.1 ⟨x, hx⟩⁻¹
      refine ⟨i, Finset.mem_univ _, (mk_eq' o).2 ⟨_, hk, ?_⟩⟩
      rw [← ex]
      show act ((y i : GK K)⁻¹ * (g : GK K) ^ k * x⁻¹) _ = _
      rw [act_mul, act_inv, act_mul, hg, inv_zpow', act_fr hF.2.1]
    · rw [act_mul, ← ei]; exact hu2 i
  have d0 := frobeniusDegree_ne_zero E h hs.1
  obtain ⟨inj, hw⟩ := cnt φ (fun o => dg p H' o.out) (fun i => dg p H s * m i) (fun i => frobeniusDegree_ne_zero E h' (hO i).1)
    (fun i => Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero d0 (hm i))) (hd i).1) (by
      rw [← hI, ← Finset.mul_sum, hi]
      refine mul_left_cancel₀ hF.2.2.1 ?_
      rw [Finset.mul_sum, ← mul_assoc, mul_comm _ (Subgroup.index _)]
      refine Eq.trans (Finset.sum_congr rfl fun o ho => ?_) hsum
      obtain ⟨x, hx, ex⟩ := (hT o).1 ho
      rw [ramificationIdx_eq_of_isPlaceOff E h hl hz (ex ▸ of_act x hs), ← ex, ramificationIdx_act_eq_of_open E h hs.1 hx])
  rw [hI, Finset.prod_image fun a _ b _ e => inj e]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h3 := (hd i).2
  rw [← hw i, Nat.div_self (Nat.pos_of_ne_zero (frobeniusDegree_ne_zero E h' (hO i).1)), pow_one] at h3
  have h4 := ((hκ _ (H'.inv_mem (hb' i))).2 _ (H'.mul_mem (hb' i) (H'.inv_mem (E H' h' _ (hO i).1).1))).2 ⟨_, hO i, h3⟩
  rw [inv_mul_cancel_left] at h4
  rw [h4, ← ((hκ _ (ha i)).2 _ (hu1 i)).1]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ProductOverDivisor
