import Gln.ForMathlib.LFunction.Artin.Basic
later_mathlib

open Complex Finset LSeries Module
open scoped BigOperators

namespace NumberField

theorem artinLSeries_inducedClassFun_fixingSubgroup {E N : Type*} [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra ℚ N] [IsGalois ℚ N] (φ : E →+* N) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries N
    ((fixingSubgroup Gal(N/ℚ) (Set.range φ)).inducedClassFun 1) s = dedekindZeta E s := by
  algebraize [φ]
  set H := fixingSubgroup Gal(N/ℚ) (Set.range φ)
  have : Fintype H := .ofFinite _
  have : IsGaloisGroup H E N := IsGaloisGroup.of_isScalarTower Gal(N/ℚ) ℚ N E
  calc artinLSeries N (H.inducedClassFun 1) s = artinLSeries N (1 : H → ℂ) s := by
        simp only [artinLSeries, artinVonMangoldt_inducedClassFun]
    _ = dedekindZeta E s := artinLSeries_one E N hs

section Gamma

open InfinitePlace MulAction MulSemiringAction

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

noncomputable instance (priority := low) instMulActionInfinitePlace : MulAction G (InfinitePlace L) :=
  .compHom _ (toAlgAut G ℚ L)

def IsEvenChar (ψ : G →* ℂˣ) : Prop := ∀ w : InfinitePlace L, stabilizer G w ≤ ψ.ker

variable [Fintype G]

open Classical in
noncomputable def evenGammaExponent : (G → ℂ) →+ ℂ :=
  .mk' (fun χ => 𝔼 σ, χ σ * #{w : InfinitePlace L | σ • w = w}) fun _ _ => by
    simp [add_mul, expect_add_distrib]

noncomputable def oddGammaExponent : (G → ℂ) →+ ℂ :=
  .mk' (fun χ => χ 1 * finrank ℚ L / Fintype.card G) (by simp [add_mul, add_div]) -
    evenGammaExponent L

section

variable [IsGaloisGroup G K L]

theorem oddGammaExponent_eq (χ : G → ℂ) :
    oddGammaExponent L χ = χ 1 * finrank ℚ K - evenGammaExponent L χ := by
  simp [oddGammaExponent, ← finrank_mul_finrank ℚ K L, ← IsGaloisGroup.card_eq_finrank G K L,
    ← mul_assoc]

variable {K L} in
omit [NumberField K] in
theorem comap_eq_comap_iff {w w' : InfinitePlace L} :
    w'.comap (algebraMap K L) = w.comap (algebraMap K L) ↔ w' ∈ orbit G w :=
  have := IsGaloisGroup.isGalois G K L
  (eq_comm.trans mem_orbit_iff.symm).trans (IsGaloisGroup.mulEquivAlgEquiv G K L).surjective.exists

variable {K L} in
open Classical in
theorem evenGammaExponent_eq_sum {χ : G → ℂ} (hχ : ∀ σ τ, χ (τ * σ * τ⁻¹) = χ σ)
    {t : InfinitePlace K → ℂ} (mean : ∀ v, ∃ w : InfinitePlace L,
      w.comap (algebraMap K L) = v ∧ 𝔼 σ : stabilizer G w, χ σ = t v) :
    evenGammaExponent L χ = ∑ v, t v := by
  let S (w : InfinitePlace L) := ∑ σ with σ • w = w, χ σ
  have conj_eq (τ : G) (w) : S (τ • w) = S w :=
    (sum_equiv (MulAut.conj τ).toEquiv (by simp [mul_smul]) (by simp [hχ])).symm
  have above (v) : ∑ w with w.comap (algebraMap K L) = v, S w = Fintype.card G * t v := by
    obtain ⟨w, rfl, mean⟩ := mean v
    have total : S w = ∑ σ : stabilizer G w, χ σ := sum_subtype _ (by simp) χ
    calc _ = ∑ _w' ∈ (orbit G w).toFinset, S w :=
          sum_congr (by simp [Finset.ext_iff, comap_eq_comap_iff (G := G)])
            (by simp [MulAction.mem_orbit_iff, conj_eq])
      _ = _ := by
          rw [← mean, ← card_orbit_mul_card_stabilizer_eq_card_group G w, Nat.cast_mul, mul_assoc,
            Fintype.card_mul_expect]
          simp [total]
  calc _ = (∑ w, S w) / Fintype.card G := by
        simp only [S, sum_filter]
        rw [sum_comm]
        simp [evenGammaExponent, Fintype.expect_eq_sum_div_card, sum_ite, mul_comm]
    _ = ∑ v, t v := by
      rw [← sum_fiberwise _ (comap · (algebraMap K L))]
      simp [above, ← mul_sum]

variable {L} in
theorem IsEvenChar.gammaExponent_eq {ψ : G →* ℂˣ} (even : IsEvenChar L ψ) :
    evenGammaExponent L (ψ ·) = Fintype.card (InfinitePlace K) ∧
      oddGammaExponent L (ψ ·) = nrComplexPlaces K := by
  have places : evenGammaExponent L (ψ ·) = ∑ _v : InfinitePlace K, 1 :=
    evenGammaExponent_eq_sum (by simp) <| comap_surjective.forall.2 fun w =>
      ⟨w, rfl, by simp [ψ.mem_ker.1 (even w (Subtype.prop _))]⟩
  simp [oddGammaExponent_eq K, places, ← card_add_two_mul_card_eq_rank,
    card_eq_nrRealPlaces_add_nrComplexPlaces, two_mul]

open IsGaloisGroup in
omit [Fintype G] in
variable (G) in
theorem map_restrictHom_stabilizer [Finite G] (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ E]
    [IsGaloisGroup Γ K E] (u : InfinitePlace L) :
    (stabilizer G u).map (restrictHom G Γ K E L) = stabilizer Γ (u.comap (algebraMap E L)) := by
  set r := restrictHom G Γ K E L
  have below (σ : G) : r σ • u.comap (algebraMap E L) = (σ • u).comap (algebraMap E L) := by
    ext x
    change u (algebraMap E L ((r σ)⁻¹ • x)) = u (σ⁻¹ • algebraMap E L x)
    rw [← map_inv, algebraMap_restrictHom_smul]
  refine le_antisymm ?_ ((restrictHom_surjective G Γ K E L).forall.2 fun σ fixes => ?_)
  · rintro _ ⟨σ, fixes : σ • u = u, rfl⟩
    rw [mem_stabilizer_iff, below, fixes]
  let H := fixingSubgroup G (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := .of_isScalarTower G K L E
  have := Fintype.ofFinite H
  obtain ⟨ν, eq : ν.1 • u = σ • u⟩ := (comap_eq_comap_iff (G := H)).1 ((below σ).symm.trans fixes)
  have trivial : r ν = 1 := fixingSubgroup_le_ker_restrictHom K L G E Γ ν.2
  exact ⟨ν.1⁻¹ * σ, by simp [mul_smul, ← eq], by simp [r, trivial]⟩

end

noncomputable def completedArtinLSeries (χ : G → ℂ) (s : ℂ) : ℂ :=
  (s * (s - 1)) ^ (𝔼 σ, χ σ) *
    (Gammaℝ s ^ evenGammaExponent L χ * Gammaℝ (s + 1) ^ oddGammaExponent L χ) * artinLSeries L χ s

theorem completedArtinLSeries_zero (s : ℂ) : completedArtinLSeries L (0 : G → ℂ) s = 1 := by
  simp [completedArtinLSeries, artinLSeries_zero]

theorem completedArtinLSeries_add (χ ψ : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    completedArtinLSeries L (χ + ψ) s =
      completedArtinLSeries L χ s * completedArtinLSeries L ψ s := by
  have poles : s * (s - 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_one_lt_re hs) (ne_zero_of_re_pos (by simpa))
  have even : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (one_pos.trans hs)
  have odd : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (add_pos (one_pos.trans hs) one_pos)
  simp only [completedArtinLSeries, artinLSeries_add L χ ψ hs, map_add, Pi.add_apply,
    expect_add_distrib, cpow_add _ _ poles, cpow_add _ _ even, cpow_add _ _ odd]
  ring

theorem completedArtinLSeries_sum {ι : Type*} (I : Finset ι) (χ : ι → G → ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    completedArtinLSeries L (∑ i ∈ I, χ i) s = ∏ i ∈ I, completedArtinLSeries L (χ i) s := by
  induction I using Finset.cons_induction <;>
    simp [completedArtinLSeries_zero, completedArtinLSeries_add, *]

variable {L} in
theorem IsEvenChar.completedArtinLSeries_eq [IsGaloisGroup G K L] {ψ : G →* ℂˣ}
    (even : IsEvenChar L ψ) (s : ℂ) :
    completedArtinLSeries L (ψ ·) s = (s * (s - 1)) ^ (𝔼 σ, (ψ σ : ℂ)) *
      (dedekindGammaFactor K s * artinLSeries L (ψ ·) s) / exp (s * Real.log √|(discr K : ℝ)|) := by
  simp [completedArtinLSeries, even.gammaExponent_eq K, dedekindGammaFactor_eq, field]

variable (G) in
theorem completedArtinLSeries_one [IsGaloisGroup G K L] {s : ℂ} (hs : 1 < s.re) :
    completedArtinLSeries L (fun _ : G => 1) s =
      dedekindXi K s / exp (s * Real.log √|(discr K : ℝ)|) := by
  simpa [dedekindXi_eq K hs, artinLSeries_one K L hs] using
    IsEvenChar.completedArtinLSeries_eq K (L := L) (G := G) (ψ := 1) (fun _ => by simp) s

def dedekindZeros : Set ℂ :=
  {ρ | ∃ (F : Type) (_ : Field F) (_ : NumberField F), dedekindXi F ρ = 0}

variable (G) in
def meromorphicSubgroup : AddSubgroup (G → ℂ) where
  carrier := {χ | (∃ a b : ℤ, evenGammaExponent L χ = a ∧ oddGammaExponent L χ = b) ∧
    ∃ f, Meromorphic f ∧ (∀ ρ ∉ dedekindZeros, AnalyticAt ℂ f ρ ∧ f ρ ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → f s = completedArtinLSeries L χ s}
  zero_mem' := ⟨⟨0, 0, by simp⟩, 1, .const 1, fun _ _ => ⟨analyticAt_const, one_ne_zero⟩,
    by simp [completedArtinLSeries_zero]⟩
  add_mem' := fun ⟨⟨a, b, ha, hb⟩, f, hf, unit, eq⟩ ⟨⟨c, d, hc, hd⟩, g, hg, unit', eq'⟩ =>
    ⟨⟨a + c, b + d, by simp [ha, hb, hc, hd]⟩, f * g, hf.mul hg,
      fun ρ hρ => ⟨(unit ρ hρ).1.mul (unit' ρ hρ).1, mul_ne_zero (unit ρ hρ).2 (unit' ρ hρ).2⟩,
      by simp +contextual [completedArtinLSeries_add, eq, eq']⟩
  neg_mem' := fun ⟨⟨a, b, ha, hb⟩, f, hf, unit, eq⟩ => ⟨⟨-a, -b, by simp [ha, hb]⟩, f⁻¹, hf.inv,
    fun ρ hρ => ⟨(unit ρ hρ).1.inv (unit ρ hρ).2, inv_ne_zero (unit ρ hρ).2⟩,
    fun s hs => inv_eq_of_mul_eq_one_right <| by
      simp [eq s hs, ← completedArtinLSeries_add L _ _ hs, completedArtinLSeries_zero]⟩

variable {K L}

theorem inducedClassFun_mem_meromorphicSubgroup {H : Subgroup G} [Fintype H] {φ : H → ℂ}
    (mem : φ ∈ meromorphicSubgroup L H) :
    H.inducedClassFun φ ∈ meromorphicSubgroup L G := by
  have even : evenGammaExponent L (H.inducedClassFun φ) = evenGammaExponent L φ :=
    H.expect_inducedClassFun_mul φ fun σ τ => congrArg Nat.cast <|
      card_equiv (toPerm τ⁻¹) (by simp [mul_smul, smul_eq_iff_eq_inv_smul τ])
  have odd : oddGammaExponent L (H.inducedClassFun φ) = oddGammaExponent L φ := by
    simp [oddGammaExponent, even, Subgroup.inducedClassFun, ← OneMemClass.one_def, field]
  have same (s) : completedArtinLSeries L (H.inducedClassFun φ) s =
      completedArtinLSeries L φ s := by
    simp only [completedArtinLSeries, artinLSeries, even, odd, H.expect_inducedClassFun,
      artinVonMangoldt_inducedClassFun]
  exact ⟨by simpa only [even, odd] using mem.1, by simpa only [same] using mem.2⟩

open IsGaloisGroup in
variable (K) in
theorem mem_meromorphicSubgroup_of_comp_restrictHom [IsGaloisGroup G K L] {E : Type*}
    [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] {Γ : Type*}
    [Group Γ] [Fintype Γ] [MulSemiringAction Γ E] [IsGaloisGroup Γ K E] {φ : Γ → ℂ}
    (hφ : ∀ σ τ, φ (τ * σ * τ⁻¹) = φ σ)
    (mem : φ ∘ restrictHom G Γ K E L ∈ meromorphicSubgroup L G) :
    φ ∈ meromorphicSubgroup E Γ := by
  classical
  set r := restrictHom G Γ K E L
  obtain ⟨u, above⟩ := (comap_surjective (k := K) (K := L)).hasRightInverse
  let t (v) := 𝔼 τ : stabilizer Γ ((u v).comap (algebraMap E L)), φ τ
  have upper : evenGammaExponent L (φ ∘ r) = ∑ v, t v :=
    evenGammaExponent_eq_sum (by simp [hφ]) fun v => ⟨u v, above v,
      Subgroup.expect_comp_of_map_eq (map_restrictHom_stabilizer K L G E Γ (u v)) φ⟩
  have lower : evenGammaExponent E φ = ∑ v, t v := evenGammaExponent_eq_sum hφ fun v =>
    ⟨_, by simpa [← comap_comp, ← IsScalarTower.algebraMap_eq] using above v, rfl⟩
  have even : evenGammaExponent L (φ ∘ r) = evenGammaExponent E φ := upper.trans lower.symm
  have odd : oddGammaExponent L (φ ∘ r) = oddGammaExponent E φ := by
    simp [oddGammaExponent_eq K, even]
  have mean : 𝔼 σ, (φ ∘ r) σ = 𝔼 τ, φ τ :=
    r.expect_comp_of_surjective (restrictHom_surjective G Γ K E L) φ
  have same (s) : completedArtinLSeries L (φ ∘ r) s = completedArtinLSeries E φ s := by
    rw [completedArtinLSeries, even, odd, mean, artinLSeries,
      artinVonMangoldt_comp_restrictHom K L G E hφ, completedArtinLSeries, artinLSeries]
  exact ⟨by simpa only [even, odd] using mem.1, by simpa only [same] using mem.2⟩

theorem ne_zero_of_mem_meromorphicSubgroup {χ : G → ℂ}
    (mem : χ ∈ meromorphicSubgroup L G) {Ξ : ℂ → ℂ} (entire : Differentiable ℂ Ξ)
    (eq : ∀ s : ℂ, 1 < s.re → Ξ s = completedArtinLSeries L χ s) {ρ : ℂ} (off : ρ ∉ dedekindZeros) :
    Ξ ρ ≠ 0 := by
  obtain ⟨-, f, hf, unit, continues⟩ := mem
  have same : f ρ = Ξ ρ := hf.meromorphicOn.eq_of_eqOn_one_lt_re
    (fun z _ => (entire.analyticAt z).meromorphicAt) isPreconnected_univ trivial
    (fun s hs => (continues s hs).trans (eq s hs).symm) trivial (unit ρ off).1 (entire.analyticAt ρ)
  exact same ▸ (unit ρ off).2

variable [FaithfulSMul G L]

theorem IsEvenChar.mem_meromorphicSubgroup_of_differentiable {ψ : G →* ℂˣ}
    (even : IsEvenChar L ψ) {Ξ : ℂ → ℂ} (entire : Differentiable ℂ Ξ)
    (ne : ∀ ρ ∉ dedekindZeros, Ξ ρ ≠ 0)
    (eq : ∀ s : ℂ, 1 < s.re → Ξ s = completedArtinLSeries L (ψ ·) s) :
    (fun σ => (ψ σ : ℂ)) ∈ meromorphicSubgroup L G :=
  ⟨⟨_, _, mod_cast even.gammaExponent_eq (FixedPoints.subfield G L)⟩, Ξ,
    (entire.analyticAt · |>.meromorphicAt), fun ρ hρ => ⟨entire.analyticAt ρ, ne ρ hρ⟩, eq⟩

theorem inducedClassFun_one_mem_meromorphicSubgroup (L : Type) [Field L] [NumberField L]
    [MulSemiringAction G L] [FaithfulSMul G L] (H : Subgroup G) :
    H.inducedClassFun 1 ∈ meromorphicSubgroup L G := by
  have := Fintype.ofFinite H
  let F := FixedPoints.subfield H L
  have even : IsEvenChar L (1 : H →* ℂˣ) := fun _ => by simp
  refine inducedClassFun_mem_meromorphicSubgroup <|
    even.mem_meromorphicSubgroup_of_differentiable ?entire ?ne_zero
      fun s hs => (completedArtinLSeries_one F L H hs).symm
  case entire => fun_prop (disch := simp)
  case ne_zero => exact fun ρ off => div_ne_zero (fun zero => off ⟨F, _, _, zero⟩) (exp_ne_zero _)

end Gamma

end NumberField
