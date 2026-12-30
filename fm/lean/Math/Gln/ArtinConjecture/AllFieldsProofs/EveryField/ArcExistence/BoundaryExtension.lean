import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.BoundedPowerSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ExtensionHomomorphism
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries Topology
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Filter

variable {C : Type} [NormedField C] [IsUltrametricDist C] {O R : Type} [CommRing O] [IsCNL O] [CommRing R] [IsCNL R] [Algebra O R]

omit [IsUltrametricDist C] in
theorem norm_le_one_of_bound {Λ : Type} [CommRing Λ] (φ : Λ →+* C) {M : ℝ} (h : ∀ a, ‖φ a‖ ≤ M) (a : Λ) : ‖φ a‖ ≤ 1 := by
  by_contra h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (lt_of_not_ge h1)
  have := h (a ^ n)
  rw [map_pow, norm_pow] at this
  linarith

omit [IsUltrametricDist C] in
theorem norm_le_of_bound {Λ : Type} [CommRing Λ] (φ : Λ →+* C) {I : Ideal Λ} {M ρ : ℝ} (h0 : 0 ≤ ρ)
    (h : ∀ k, ∀ a ∈ I ^ k, ‖φ a‖ ≤ M * ρ ^ k) {a : Λ} (ha : a ∈ I) : ‖φ a‖ ≤ ρ := by
  by_contra h1
  have hlt := lt_of_not_ge h1
  have hpos : 0 < ‖φ a‖ := lt_of_le_of_lt h0 hlt
  have hq : ρ / ‖φ a‖ < 1 := (div_lt_one hpos).2 hlt
  have hM : 0 < |M| + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hM) hq
  have hb := h n (a ^ n) (Ideal.pow_mem_pow ha n)
  rw [map_pow, norm_pow] at hb
  rw [div_pow, div_lt_iff₀ (pow_pos hpos n)] at hn
  have h2 : M * ρ ^ n ≤ (|M| + 1) * ρ ^ n := mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) (pow_nonneg h0 n)
  have h3 : (|M| + 1) * ρ ^ n < (|M| + 1) * ((|M| + 1)⁻¹ * ‖φ a‖ ^ n) := mul_lt_mul_of_pos_left hn hM
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at h3
  linarith

theorem isLocalHom_of_span {P : Ideal R} (hP : P ≤ maximalIdeal R) {d : ℕ} {g : Fin d → R}
    (hg : ∀ r, ∃ c : Fin d → O, r - ∑ j, c j • g j ∈ P) : IsLocalHom (algebraMap O R) := by
  classical
  have hfin : Module.Finite O (R ⧸ maximalIdeal R) := by
    refine ⟨⟨Finset.univ.image fun j => Ideal.Quotient.mk _ (g j), eq_top_iff.2 fun x _ => ?_⟩⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := hg r
    rw [Ideal.Quotient.eq.2 (hP hc), map_sum]
    refine sum_mem fun j _ => ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk O, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have := Algebra.IsIntegral.of_finite O (R ⧸ maximalIdeal R)
  have hmax : ((⊥ : Ideal (R ⧸ maximalIdeal R)).comap (algebraMap O (R ⧸ maximalIdeal R))).IsMaximal := by
    let := Ideal.Quotient.field (maximalIdeal R)
    have : (⊥ : Ideal (R ⧸ maximalIdeal R)).IsMaximal := Ideal.bot_isMaximal
    exact CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ⊥
  refine ((local_hom_TFAE (algebraMap O R)).out 1 4).2 fun a ha => ?_
  have hz : a ∈ (⊥ : Ideal (R ⧸ maximalIdeal R)).comap (algebraMap O (R ⧸ maximalIdeal R)) := by
    rwa [IsLocalRing.eq_maximalIdeal hmax]
  rw [Ideal.mem_comap, Ideal.mem_bot, ← Ideal.Quotient.mk_algebraMap] at hz
  exact show algebraMap O R a ∈ maximalIdeal R from Ideal.Quotient.eq_zero_iff_mem.1 hz

theorem exists_bdry_ext [CompleteSpace C] [IsAlgClosed C] [IsLocalHom (algebraMap O R)] (small : ∃ x : C, x ≠ 0 ∧ ‖x‖ < 1)
    (e : 𝕆 O →+* C) (he : IsPoint e) (ι₀ : R →+* C⟦X⟧)
    (compat : ι₀.comp (algebraMap O R) = (PowerSeries.C : C →+* C⟦X⟧).comp (e.comp (algebraMap O (𝕆 O))))
    {P : Ideal R} (hP : P ≤ maximalIdeal R) {d : ℕ} {g : Fin d → R} (hg : ∀ r, ∃ c : Fin d → O, r - ∑ j, c j • g j ∈ P)
    (bd : ∀ n, ∃ M ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k, ∀ r ∈ maximalIdeal R ^ k, ‖PowerSeries.coeff n (ι₀ r)‖ ≤ M * ρ ^ k) :
    ∃ ι : 𝕆 R →+* C⟦X⟧, ι.comp (algebraMap R (𝕆 R)) = ι₀ ∧
      ι.comp (𝕆.map (algebraMap O R)) = (PowerSeries.C : C →+* C⟦X⟧).comp e ∧
      IsPoint ((PowerSeries.constantCoeff : C⟦X⟧ →+* C).comp ι) := by
  choose M ρ h0 h1 hb using bd
  obtain ⟨Me, ρe, he0, he1, hbe⟩ := he
  have e_le : ∀ x, ‖e x‖ ≤ 1 := norm_le_one_of_bound e (M := Me) fun x => by
    simpa using hbe 0 x (by simp)
  have e_max : ∀ x ∈ maximalIdeal (𝕆 O), ‖e x‖ ≤ ρe := fun x hx => norm_le_of_bound e he0 hbe hx
  let φ₀ : R →+* C := (PowerSeries.constantCoeff : C⟦X⟧ →+* C).comp ι₀
  have hb0 : ∀ k, ∀ r ∈ maximalIdeal R ^ k, ‖φ₀ r‖ ≤ M 0 * ρ 0 ^ k := fun k r hr => by
    simpa [φ₀, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hb 0 k r hr
  have φ_le : ∀ r, ‖φ₀ r‖ ≤ 1 := norm_le_one_of_bound φ₀ (M := M 0) fun r => by simpa using hb0 0 r (by simp)
  have φ_max : ∀ r ∈ maximalIdeal R, ‖φ₀ r‖ ≤ ρ 0 := fun r hr => norm_le_of_bound φ₀ (h0 0) hb0 hr
  obtain ⟨x₀, x0, x1⟩ := small
  obtain ⟨a, a0, a1, ha⟩ := exists_large_small x0 x1 (le_max_of_le_left (h0 0) : 0 ≤ max (ρ 0) ρe) (max_lt (h1 0) he1)
  have apos : 0 < ‖a‖ := norm_pos_iff.2 a0
  obtain ⟨w, hw, hwM⟩ := exists_extWt (fun k => |M k| / ‖a‖)
  let B := extBall (C := C) hw
  let J : Ideal B := extIdeal hw a a1.le
  have := extIdeal_complete hw a1 a0
  have memJ : ∀ (x : B), x ∈ J ↔ ∀ k, ‖PowerSeries.coeff k x.1‖ ≤ ‖a‖ * w k := fun x => by
    simpa using mem_extIdeal_pow hw a1.le a0 (x := x) (n := 1)
  have hbk : ∀ k r, k ≠ 0 → ‖PowerSeries.coeff k (ι₀ r)‖ ≤ ‖a‖ * w k := fun k r hk => by
    have := hb k 0 r (by simp)
    rw [pow_zero, mul_one] at this
    refine this.trans ((le_abs_self _).trans ?_)
    rw [← div_le_iff₀' apos]
    exact hwM k hk
  have hι : ∀ r, ι₀ r ∈ B := fun r k => by
    by_cases hk : k = 0
    · subst hk; rw [hw.zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact φ_le r
    · exact (hbk k r hk).trans (mul_le_of_le_one_left (hw.pos k).le a1.le)
  let γ : R →+* B := ι₀.codRestrict B hι
  have hγ : ∀ r ∈ maximalIdeal R, γ r ∈ J := fun r hr => (memJ _).2 fun k => by
    by_cases hk : k = 0
    · subst hk; rw [hw.zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (φ_max r hr).trans ((le_max_left _ _).trans ha)
    · exact hbk k r hk
  let ε : 𝕆 O →+* B := ((PowerSeries.C : C →+* C⟦X⟧).comp e).codRestrict B fun x => C_mem_extBall hw (e_le x)
  have hε : ∀ x ∈ maximalIdeal (𝕆 O), ε x ∈ J := fun x hx => (memJ _).2 fun k => by
    change ‖PowerSeries.coeff k (PowerSeries.C (e x))‖ ≤ _
    rw [PowerSeries.coeff_C]
    split
    · next hk => subst hk; rw [hw.zero, mul_one]; exact (e_max x hx).trans ((le_max_right _ _).trans ha)
    · simp [(mul_pos apos (hw.pos k)).le]
  have hcompat : γ.comp (algebraMap O R) = (ε.comp (𝕆.of O)).comp PowerSeries.C := RingHom.ext fun o => Subtype.ext <| by
    simpa [γ, ε] using RingHom.congr_fun compat o
  obtain ⟨G, hG, hG'⟩ := exists_series_ext J (ε.comp (𝕆.of O)) γ hcompat hγ hP hg
  have hX : IsUnit (G PowerSeries.X) := by
    have := hG' PowerSeries.X
    rw [PowerSeries.map_X] at this
    rw [this]
    exact BoundaryRing₂.isUnit_of_X.map ε
  obtain ⟨F, hF⟩ := BoundaryRing₂.exists_lift J G (fun r hr => by rw [hG]; exact hγ r hr) hX
  have hFa : ∀ r, F (algebraMap R (𝕆 R) r) = γ r := fun r => by rw [← 𝕆.of_C, hF, hG]
  have hFJ : ∀ x ∈ maximalIdeal (𝕆 R), F x ∈ J := by
    rw [𝕆.maximalIdeal_eq]
    exact fun x hx => (Ideal.map_le_iff_le_comap.2 fun r hr => (show F (algebraMap R (𝕆 R) r) ∈ J from (hFa r).symm ▸ hγ r hr) : _ ≤ J.comap F) hx
  have hFmap : ∀ x, F (𝕆.map (algebraMap O R) x) = ε x := fun x => by
    refine sub_eq_zero.1 (IsHausdorff.haus (inferInstance : IsHausdorff J B) _ fun n => ?_)
    rw [smul_eq_mul, Ideal.mul_top, SModEq.zero]
    obtain ⟨m, s, hs⟩ := (BoundaryRing₂.dense n x).exists
    rw [Ideal.map_pow, ← 𝕆.maximalIdeal_eq] at hs
    have i1 : F (𝕆.map (algebraMap O R) (x * 𝕆.of O PowerSeries.X ^ m - 𝕆.of O s)) ∈ J ^ n := by
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => hFJ _ (map_nonunit (𝕆.map (algebraMap O R)) y hy) :
        (maximalIdeal (𝕆 O)).map (F.comp (𝕆.map (algebraMap O R))) ≤ J) n ?_
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem (F.comp (𝕆.map (algebraMap O R))) hs
    have i2 : ε (x * 𝕆.of O PowerSeries.X ^ m - 𝕆.of O s) ∈ J ^ n := by
      refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hε : (maximalIdeal (𝕆 O)).map ε ≤ J) n ?_
      rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem ε hs
    have h := sub_mem i1 i2
    have eo : ∀ s, F (𝕆.map (algebraMap O R) (𝕆.of O s)) = ε (𝕆.of O s) := fun s => by
      rw [𝕆.map_of, hF, hG']; rfl
    simp only [map_sub, map_mul, map_pow, eo] at h
    rw [show ∀ u v t q : B, u * t - q - (v * t - q) = (u - v) * t from fun u v t q => by ring] at h
    exact (Ideal.mul_unit_mem_iff_mem _ ((BoundaryRing₂.isUnit_of_X.map ε).pow m)).1 h
  refine ⟨B.subtype.comp F, RingHom.ext fun r => congrArg Subtype.val (hFa r), RingHom.ext fun x => congrArg Subtype.val (hFmap x),
    1, ‖a‖, norm_nonneg a, a1, fun k x hx => ?_⟩
  have hk : F x ∈ J ^ k := by
    refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hFJ : (maximalIdeal (𝕆 R)).map F ≤ J) k ?_
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem F hx
  have := (mem_extIdeal_pow hw a1.le a0).1 hk 0
  rw [hw.zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
  simpa using this

theorem exists_span_bdry [IsLocalHom (algebraMap O R)] {π : O} (hπ : maximalIdeal O = Ideal.span {π})
    (e : 𝕆 O →+* C) (he : IsPoint e) (f : 𝕆 R →+* C) (hf : IsPoint f) (hfe : f.comp (𝕆.map (algebraMap O R)) = e)
    {d : ℕ} {g : Fin d → R} (hg : ∀ r, ∃ c : Fin d → O, r - ∑ j, c j • g j ∈ RingHom.ker (f.comp (algebraMap R (𝕆 R))))
    (x : 𝕆 R) : ∃ A : Fin d → 𝕆 O, f x = ∑ j, e (A j) * f (algebraMap R _ (g j)) := by
  classical
  set α := algebraMap O R with hα
  set P := RingHom.ker (f.comp (algebraMap R (𝕆 R))) with hPdef
  let L : 𝕆 R → Prop := fun y => ∃ A : Fin d → 𝕆 O, f y = ∑ j, e (A j) * f (algebraMap R _ (g j))
  have Lof : ∀ s, L (𝕆.of R s) := fun s => by
    choose c hc using hg
    let a : Fin d → O⟦X⟧ := fun j => PowerSeries.mk fun i => c (PowerSeries.coeff i s) j
    refine ⟨fun j => 𝕆.of O (a j), ?_⟩
    let D := s - ∑ j, PowerSeries.C (g j) * (a j).map α
    have hD : ∀ i, PowerSeries.coeff i D ∈ P := fun i => by
      simpa [D, a, hα, PowerSeries.coeff_C_mul, Algebra.smul_def, mul_comm] using hc (PowerSeries.coeff i s)
    obtain ⟨q, hq⟩ := IsNoetherian.noetherian P
    choose b hb using fun i => Submodule.mem_span_finset.1 (hq.symm ▸ hD i)
    have hDe : D = ∑ v ∈ q, PowerSeries.C v * PowerSeries.mk (fun i => b i v) := PowerSeries.ext fun i => by
      simp [← (hb i).2, PowerSeries.coeff_C_mul, mul_comm]
    have hz : f (𝕆.of R D) = 0 := by
      rw [hDe, map_sum, map_sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      have : v ∈ P := hq ▸ Submodule.subset_span hv
      rw [hPdef, RingHom.mem_ker, RingHom.comp_apply] at this
      rw [map_mul, 𝕆.of_C, map_mul, this, zero_mul]
    rw [map_sub, map_sub, sub_eq_zero] at hz
    rw [hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, 𝕆.of_C, map_mul, ← hfe, RingHom.comp_apply, 𝕆.map_of, mul_comm]
  have hloc : ∀ r ∈ P, f (algebraMap R _ r) = 0 := fun r hr => hr
  set Q : Ideal R := P ⊔ Ideal.span {α π} with hQdef
  have hk : ∃ k, maximalIdeal R ^ k ≤ Q := by
    have hker : ∀ o ∈ maximalIdeal O, algebraMap O (R ⧸ Q) o = 0 := fun o ho => by
      rw [hπ, Ideal.mem_span_singleton] at ho
      obtain ⟨b, rfl⟩ := ho
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨α b, map_mul _ _ _⟩))
    let ψ : ResidueField O →+* R ⧸ Q := Ideal.Quotient.lift (maximalIdeal O) (algebraMap O (R ⧸ Q)) hker
    let : Algebra (ResidueField O) (R ⧸ Q) := ψ.toAlgebra
    have : Module.Finite (ResidueField O) (R ⧸ Q) := by
      refine ⟨⟨Finset.univ.image fun j => Ideal.Quotient.mk _ (g j), eq_top_iff.2 fun x _ => ?_⟩⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hc⟩ := hg r
      rw [Ideal.Quotient.eq.2 (Ideal.mem_sup_left hc), map_sum]
      refine sum_mem fun j _ => ?_
      rw [Algebra.smul_def, map_mul, show Ideal.Quotient.mk Q (algebraMap O R (c j)) * Ideal.Quotient.mk Q (g j) =
        residue O (c j) • Ideal.Quotient.mk Q (g j) from rfl]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have : IsArtinianRing (R ⧸ Q) := IsArtinianRing.of_finite (ResidueField O) _
    exact IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient Q
  obtain ⟨k, hk⟩ := hk
  have step : ∀ y, ∃ (A : Fin d → 𝕆 O) (z : 𝕆 R), f y = ∑ j, e (A j) * f (algebraMap R _ (g j)) + e (algebraMap O _ π) * f z := fun y => by
    obtain ⟨m, s, hs⟩ := (BoundaryRing₂.dense k y).exists
    obtain ⟨u, hu⟩ := (BoundaryRing₂.isUnit_of_X (R := O)).pow m
    have hm : ∀ z ∈ (maximalIdeal R ^ k).map (algebraMap R (𝕆 R)), ∃ z', f z = e (algebraMap O _ π) * f z' := fun z hz => by
      have : z ∈ Q.map (algebraMap R (𝕆 R)) := Ideal.map_mono hk hz
      rw [hQdef, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at this
      obtain ⟨z1, h1, z2, h2, rfl⟩ := this
      obtain ⟨z', rfl⟩ := Ideal.mem_span_singleton.1 h2
      have : f z1 = 0 := (Ideal.map_le_iff_le_comap.2 hloc : P.map (algebraMap R _) ≤ RingHom.ker f) h1
      refine ⟨z', ?_⟩
      rw [map_add, this, zero_add, map_mul, ← hfe, RingHom.comp_apply, hα, ← 𝕆.of_C π, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C]
    obtain ⟨z', hz'⟩ := hm _ hs
    obtain ⟨A, hA⟩ := Lof s
    refine ⟨fun j => A j * ↑u⁻¹, z' * 𝕆.map α ↑u⁻¹, ?_⟩
    have hux : f (𝕆.of R PowerSeries.X ^ m) = e ↑u := by
      rw [hu, ← hfe, RingHom.comp_apply, map_pow, map_pow, map_pow, 𝕆.map_of, PowerSeries.map_X]
    have hui : e ↑u * e ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [map_sub, map_mul, hux, hA] at hz'
    rw [map_mul, show f (𝕆.map α ↑u⁻¹) = e ↑u⁻¹ from RingHom.congr_fun hfe _]
    simp only [map_mul, mul_right_comm _ (e ↑u⁻¹), ← Finset.sum_mul]
    calc f y = f y * e ↑u * e ↑u⁻¹ := by rw [mul_assoc, hui, mul_one]
      _ = _ := by rw [sub_eq_iff_eq_add.1 hz']; ring
  choose A z hz using step
  let y : ℕ → 𝕆 R := fun n => z^[n] x
  let S : ℕ → Fin d → 𝕆 O := fun n j => ∑ i ∈ Finset.range n, algebraMap O _ π ^ i * A (y i) j
  have hS : ∀ n, f x = ∑ j, e (S n j) * f (algebraMap R _ (g j)) + e (algebraMap O _ π) ^ n * f (y n) := fun n => by
    induction n with
    | zero => simp [S, y]
    | succ n ih =>
      have hy : y (n + 1) = z (y n) := Function.iterate_succ_apply' z n x
      rw [ih, hy, hz (y n)]
      simp only [S, Finset.sum_range_succ, map_add, map_mul, map_pow, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      ring_nf
  have hπm : algebraMap O (𝕆 O) π ∈ maximalIdeal (𝕆 O) := by
    rw [𝕆.maximalIdeal_eq]; exact Ideal.mem_map_of_mem _ (hπ ▸ Ideal.mem_span_singleton_self π)
  have hlim : ∀ j, ∃ T, ∀ n, T - S n j ∈ maximalIdeal (𝕆 O) ^ n := fun j => by
    have hd : ∀ {m n}, m ≤ n → S m j - S n j ∈ maximalIdeal (𝕆 O) ^ m := fun {m n} l => by
      rw [← neg_mem_iff, neg_sub]
      simp only [S, ← Finset.sum_Ico_eq_sub _ l]
      exact sum_mem fun i hi => Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hi).1 (Ideal.pow_mem_pow hπm i))
    obtain ⟨T, hT⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal (𝕆 O)) (𝕆 O)) (f := fun n => S n j) fun {m n} l => by
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]; exact hd l
    refine ⟨T, fun n => ?_⟩
    have := hT n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at this
    rw [← neg_mem_iff, neg_sub]; exact this
  choose T hT using hlim
  refine ⟨T, ?_⟩
  obtain ⟨Me, ρe, he0, he1, hbe⟩ := he
  obtain ⟨Mf, ρf, hf0, hf1, hbf⟩ := hf
  have f_le : ∀ y, ‖f y‖ ≤ 1 := norm_le_one_of_bound f (M := Mf) fun y => by simpa using hbf 0 y (by simp)
  have bound : ∀ n, ‖f x - ∑ j, e (T j) * f (algebraMap R _ (g j))‖ ≤ max Me 0 * ρe ^ n := fun n => by
    have hn : ∀ u ∈ maximalIdeal (𝕆 O) ^ n, ∀ y, ‖e u * f y‖ ≤ max Me 0 * ρe ^ n := fun u hu y => by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (f_le y)).trans ((hbe n u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg he0 n)))
    rw [hS n, add_sub_right_comm, ← Finset.sum_sub_distrib]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg he0 n)) fun j _ => ?_
      rw [← sub_mul, ← map_sub]
      exact hn _ (neg_sub (T j) (S n j) ▸ neg_mem (hT j n)) _
    · rw [← map_pow]; exact hn _ (Ideal.pow_mem_pow hπm n) _
  have h0 : Tendsto (fun n => max Me 0 * ρe ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one he0 he1).const_mul (max Me 0)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' h0 bound))

end ArtinAllFieldsProofs.ArcExistence
