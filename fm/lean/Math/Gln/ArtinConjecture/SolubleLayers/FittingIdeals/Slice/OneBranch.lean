import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.EulerPolynomials
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Existence
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T Q : Set (Place p)} {Λ ν : Type} [CommRing Λ]
  [Fintype ν] [DecidableEq ν] {ρ : MatRep D.GK ν Λ} {E : ImagQuad p}
  [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] {θ : System D.K.toSubgroup Λ}

theorem dvd_of_free {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {g : Bool → G} (hg : IsFreeFamily p g)
    {P H H' : Λ[X]} (h0 : H'.coeff 0 = 1)
    (h : aeval (of Λ (g true)) P ∣ aeval (of Λ (g true)) H * aeval (of Λ (g false)) H') :
    aeval (1 + PowerSeries.X : PowerSeries Λ) P ∣ aeval (1 + PowerSeries.X : PowerSeries Λ) H := by
  obtain ⟨f, -, hf⟩ := deform hg (aug Λ G) (fun b => cond b (1 + .X) 1) (by simp)
  obtain ⟨F, -, hF⟩ := deform hg f (fun b => cond b 1 (1 + .X)) (by simp)
  obtain ⟨k, hk⟩ : ∃ k, IsUnit ((H'.comp (1 + X)).coeff k) := by
    by_contra! hn
    have : (H'.comp (1 + X)).eval (-1) ∈ maximalIdeal Λ := by
      rw [eval_eq_sum_range]; exact sum_mem fun k _ => Ideal.mul_mem_right _ _ (hn k)
    simp [← coeff_zero_eq_eval_zero, h0] at this
  have h1 : ∀ P : Λ[X], F (aeval (of Λ (g true)) P) = PowerSeries.C (aeval (1 + PowerSeries.X : PowerSeries Λ) P) := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a => simp [hF, hf, PowerSeries.algebraMap_apply]
  have h2 : ∀ P : Λ[X], F (aeval (of Λ (g false)) P) = PowerSeries.map PowerSeries.C ((P.comp (1 + X) : Λ[X]) : PowerSeries Λ) := fun P => by
    induction P using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_comp, hp, hq, Polynomial.coe_add]
    | monomial n a => simp [hF, hf, PowerSeries.algebraMap_apply]
  have := _root_.map_dvd F h
  rw [map_mul, h1, h1, h2] at this
  exact dvd_of_C_dvd_C_mul (k := k) (by rw [PowerSeries.coeff_map, Polynomial.coeff_coe]; exact hk.map _) this

theorem good_deep_smul {w : Place p} (h : D.Good w ∧ w.IsDeep D.K) {g : 𝔾 p} (hg : g ∈ D.F) :
    D.Good (g • w) ∧ (g • w).IsDeep D.K :=
  ⟨(D.good_smul hg).mpr h.1, h.2.conj fun x => ⟨fun hx => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) hx, D.conj_mem_K hg⟩⟩

theorem exists_large_free {w : Place p} (hw : w ∉ D.pR) (hg : D.Good w) {φ φ' : 𝔾 p} (hφ : w.IsFrob D.K φ)
    (hφ' : (D.c • w).IsFrob D.K φ') :
    ∃ S, D.IsLarge S ∧ D.CStable S ∧ w ∉ S ∧ IsFreeFamily p fun b => cl D.K S (cond b φ φ') := by
  have hT := (D.isGoodModulus_basePlaces.toIsLevel.union (w.isPrimeSet_prime _)).union ((D.c • w).isPrimeSet_prime _)
  obtain ⟨Q, hQ, hgd, hav, ho⟩ := exists_good_aux hT
  have hQ' := isPrimeSet_primesOf D.F.toSubgroup hQ.finite
  have h₁ := goodModulus_union D.isGoodModulus_basePlaces (hQ'.mono D.K_le_F)
    (by rintro _ ⟨v, hv, g, hg, rfl⟩; exact good_deep_smul (hgd v hv) hg)
  obtain ⟨S, hS, hl, hc, hd⟩ := h₁.exists_large_avoid (Z := {w})
    (fun v hv => hv.imp (D.conjStable_basePlaces v) (hQ'.stable _ D.c_mem_F v)) ((Set.finite_singleton _).image _)
    (Set.disjoint_singleton_right.mpr (by
      rintro (h | ⟨v, hv, g, -, e⟩)
      exacts [hw h, hav v hv g (.inl (.inr (e ▸ Place.mem_prime_self _ _)))]))
  obtain ⟨F, hF⟩ := ho.frob_basis (S := S) (fun b => cond b w (D.c • w)) (fun b => cond b φ φ')
    (by rintro (_ | _); exacts [hφ', hφ])
    (by rintro (_ | _); exacts [.inr (Place.mem_prime_self _ _), .inl (.inr (Place.mem_prime_self _ _))])
    (by
      rintro (_ | _) (_ | _) g h e
      exacts [rfl, (hg.c_notMem_prime ⟨g⁻¹, inv_mem h, inv_smul_eq_iff.mpr e.symm⟩).elim, (hg.c_notMem_prime ⟨g, h, e⟩).elim, rfl])
    fun v hv => hS.1 (.inr ⟨v, hv, 1, one_mem _, one_smul _ _⟩)
  exact ⟨S, hl, hc, Set.disjoint_singleton_right.mp hd, isFreeFamily_of_basis F hF⟩

theorem pR_subset_of_isGoodModulus (h : D.IsGoodModulus S) : D.pR ⊆ S := Set.union_subset h.pPlaces_subset h.R_subset

theorem euler_dvd (hE : D.K ≤ E.E) (hρ : ρ.IsRep Λ D.pR) (hθ : θ.NormRel D.pR) (h0 : ∀ w ∉ D.pR, (θ.H w).coeff 0 = 1)
    (hprim : ∀ S, D.IsLarge S → IsPrimitive (θ.meas S))
    (hmain : ∀ S, D.IsLarge S → D.CStable S → Associated (θ.meas S) (xi ρ E S))
    {w : Place p} (hw : w ∉ D.pR) (hg : D.Good w) (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) :
    aeval (1 + PowerSeries.X : PowerSeries Λ) (ρ φ).charpolyRev ∣ aeval (1 + PowerSeries.X : PowerSeries Λ) (θ.H w) := by
  obtain ⟨φ', hφ'⟩ := (D.c • w).exists_isFrob D.K
  obtain ⟨S, hl, hc, hwS, hfree⟩ := exists_large_free hw hg hφ hφ'
  have hS := hl.toIsGoodModulus
  have := System.zpFinite hS.toIsLevel
  have hcw := good_deep_smul ⟨hg, hd⟩ D.c_mem_F
  have hS₁ := goodModulus_union hS (w.isPrimeSet_prime _) (good_prime hg hd)
  have hS₂ := goodModulus_union hS₁ ((D.c • w).isPrimeSet_prime _) (good_prime hcw.1 hcw.2)
  have hw' : D.c • w ∉ S ∪ w.prime D.K := fun h => h.elim (fun h => hwS (hc.mem_of_c_smul hS.stable _ h)) hg.c_notMem_prime
  have h2 := (hmain _ (hl.mono hS₂ fun v hv => .inl (.inl hv)) (by
    rintro v ((hv | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact .inl (.inl (hc v hv))
    · exact .inr ⟨_, D.conj_mem_K D.c_mem_F hg, by simp [mul_smul]⟩
    · exact .inl (.inr ⟨D.c * g * D.c⁻¹ * (D.c * D.c), mul_mem (D.conj_mem_K D.c_mem_F hg)
        (D.mem_Kω.mp (D.K1_le_Kω (D.N_le_K1 D.c_sq))).1, by simp [mul_smul]⟩))).symm.dvd
  have h1 := dvd_of_mul_left_dvd ((lower_xi hE (hρ.mono (pR_subset_of_isGoodModulus hS₁)) hS₁.toIsLevel hw' (φ := ⟨φ', hφ'.mem⟩) hφ').symm.dvd.trans
    (_root_.map_dvd _ h2))
  rw [hθ.lower_eq _ hS₁.toIsLevel (pR_subset_of_isGoodModulus hS₁) _ hw' _ hφ'] at h1
  have h := ((hmain S hl hc).mul_left _).dvd.trans
    ((lower_xi hE (hρ.mono (pR_subset_of_isGoodModulus hS)) hS.toIsLevel hwS hφ).symm.dvd.trans (_root_.map_dvd _ h1))
  rw [map_mul, lower_euler, hθ.lower_eq _ hS.toIsLevel (pR_subset_of_isGoodModulus hS) _ hwS _ hφ, ← mul_assoc,
    dvd_cancel_right_mem_nonZeroDivisors ((hprim S hl).mem_nonZeroDivisors (p := p)), mul_comm, ← cl_coe] at h
  exact dvd_of_free hfree (h0 _ fun h => hw' (pR_subset_of_isGoodModulus hS₁ h)) h

theorem main_of_large (hE : D.K ≤ E.E) (hρ : ρ.IsRep Λ D.pR) (hθ : θ.NormRel D.pR)
    (hH : ∀ w ∉ D.pR, D.Good w → w.IsDeep D.K → ∃ φ : D.GK, w.IsFrob D.K φ ∧ θ.H w = (ρ φ).charpolyRev)
    (hmain : ∀ S, D.IsLarge S → D.CStable S → Associated (θ.meas S) (xi ρ E S)) (hS : D.IsGoodModulus S) :
    Associated (θ.meas S) (xi ρ E S) := by
  obtain ⟨T, hST, hl, hc⟩ := hS.exists_large
  let P := fun U => Associated (θ.meas U) (xi ρ E U)
  have hT : P (S ∪ T \ S) := by rw [Set.union_diff_cancel hST]; exact hmain T hl hc
  refine prime_induction (hl.toIsPrimeSet.diff hS.stable) (P := fun Y => P (S ∪ Y) → P S) (by rw [Set.union_empty]; exact id) ?_ hT
  intro Y _ hY w hw hwY ih h
  rw [← Set.union_assoc] at h
  have hU := hS.toIsLevel.union hY
  have hle : D.pR ⊆ S ∪ Y := (pR_subset_of_isGoodModulus hS).trans Set.subset_union_left
  have hwU : w ∉ S ∪ Y := fun h => h.elim hw.2 hwY
  have hwp : w ∉ pPlaces p := fun h => hw.2 (hS.pPlaces_subset h)
  have := System.zpFinite hU
  obtain ⟨φ, hφ, e⟩ := hH w (fun h => hwU (hle h)) (hl.good w hw.1 hwp) (hl.deep w hw.1 hwp)
  obtain ⟨u, hu⟩ := (Associated.map (lower D.K.toSubgroup Λ Set.subset_union_left) h).trans (lower_xi hE (hρ.mono hle) hU hwU hφ)
  rw [hθ.lower_eq _ hU hle _ hwU _ hφ, euler, e, cl_coe, mul_assoc] at hu
  refine ih ⟨u, (mul_cancel_left_mem_nonZeroDivisors (IsPrimitive.mem_nonZeroDivisors (p := p) (isPrimitive_aeval (p := p) (fun h => ?_) fun h => ?_))).mp hu⟩
  · obtain ⟨_, hΓ⟩ := (D.good_iff hwp hφ).mp (hl.good w hw.1 hwp)
    exact not_isOfFinOrder_of_isMulTorsionFree ((D.clToΓ_toCl hU.pPlaces_subset φ).trans_ne hΓ)
      ((D.clToΓ hU.pPlaces_subset).toMonoidHom.isOfFinOrder h)
  · simpa [charpolyRev_coeff_zero] using congrArg (coeff · 0) h

end ArtinSoluble.R.Nine
