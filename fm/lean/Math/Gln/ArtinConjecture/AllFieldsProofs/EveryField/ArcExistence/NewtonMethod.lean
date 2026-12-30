import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open IsLocalRing ArtinSoluble.CA
open scoped Classical PowerSeries Matrix
namespace ArtinAllFieldsProofs.ArcExistence

theorem isCompleteNoetherianLocal_powerSeries (B : Type) [CommRing B] [IsCNL B] : IsCNL B⟦X⟧ := IsCNL.mk (R := MvPowerSeries Unit B)

variable {L : Type} [CommRing L] {B : Type} [CommRing B] [IsCNL B] {a c : ℕ}

theorem mem_max_series {F : B⟦X⟧} [IsLocalRing B⟦X⟧] : F ∈ maximalIdeal B⟦X⟧ ↔ PowerSeries.constantCoeff F ∈ maximalIdeal B :=
  PowerSeries.isUnit_iff_constantCoeff.not

theorem hom_X_mem {S : Type} [CommRing S] [IsLocalRing S] (z : MvPowerSeries (Fin a) L →+* S) (hz : Function.Surjective z) (i : Fin a) :
    z (.X i) ∈ maximalIdeal S := by
  rw [← jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.mem_jacobson_bot]
  intro y
  obtain ⟨r, rfl⟩ := hz y
  have : IsUnit (MvPowerSeries.X i * r + 1 : MvPowerSeries (Fin a) L) := MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  simpa using this.map z

theorem rescale_C' (s b : B) : PowerSeries.rescale s (PowerSeries.C b) = PowerSeries.C b := by
  ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]

theorem constantCoeff_rescale (s : B) (F : B⟦X⟧) : PowerSeries.constantCoeff (PowerSeries.rescale s F) = PowerSeries.constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem eval_ext {S : Type} [CommRing S] [IsCNL S] {F G : MvPowerSeries (Fin a) L →+* S}
    (c : ∀ l, F (MvPowerSeries.C l) = G (MvPowerSeries.C l)) (h : ∀ i, F (.X i) = G (.X i))
    (m : ∀ i, F (.X i) ∈ maximalIdeal S) (r) : F r = G r :=
  RingHom.congr_fun (ArtinSoluble.Iwasawa.Adic.series_ext (maximalIdeal S) m c h) r

theorem exists_mvPowerSeries_ringHom_of_mem_maximalIdeal {S : Type} [CommRing S] [IsCNL S] (β : L →+* S) (x : Fin a → S) (m : ∀ i, x i ∈ maximalIdeal S) :
    ∃ F : MvPowerSeries (Fin a) L →+* S, (∀ l, F (MvPowerSeries.C l) = β l) ∧ ∀ i, F (.X i) = x i := by
  letI := β.toAlgebra
  obtain ⟨F, hF⟩ := exists_eval (R := L) (maximalIdeal S) x m
  exact ⟨F.toRingHom, fun l => F.commutes l, hF⟩

theorem rescale_sub (s : B) (F : B⟦X⟧) :
    PowerSeries.C s * PowerSeries.X ∣ PowerSeries.rescale s F - PowerSeries.C (PowerSeries.constantCoeff F) := by
  refine ⟨PowerSeries.rescale s (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) F), ?_⟩
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const F]
  simp [PowerSeries.rescale_X, rescale_C']

theorem step (e : Fin c → MvPowerSeries (Fin a) L) (d : Fin c → Derivation L (MvPowerSeries (Fin a) L) (MvPowerSeries (Fin a) L))
    (z : MvPowerSeries (Fin a) L →+* B) (hX : ∀ i, z (.X i) ∈ maximalIdeal B) {δ : B} (hδ : z (Matrix.of fun i k => d i (e k)).det = δ)
    (zK : MvPowerSeries (Fin a) L →+* B⟦X⟧) {K : ℕ} (hK : 1 ≤ K)
    (hc : ∀ r, PowerSeries.C δ * PowerSeries.X ∣ zK r - PowerSeries.C (z r))
    (he : ∀ k, PowerSeries.C δ ^ 2 * PowerSeries.X ^ K ∣ zK (e k)) :
    ∃ z' : MvPowerSeries (Fin a) L →+* B⟦X⟧, (∀ l, z' (MvPowerSeries.C l) = zK (MvPowerSeries.C l)) ∧
      (∀ r, PowerSeries.C δ * PowerSeries.X ∣ z' r - PowerSeries.C (z r)) ∧
      (∀ k, PowerSeries.C δ ^ 2 * PowerSeries.X ^ (K + 1) ∣ z' (e k)) ∧
      ∀ r, PowerSeries.C δ * PowerSeries.X ^ K ∣ z' r - zK r := by
  have := isCompleteNoetherianLocal_powerSeries B
  obtain ⟨w, hw⟩ := hc (Matrix.of fun i k => d i (e k)).det
  rw [hδ, sub_eq_iff_eq_add] at hw
  obtain ⟨u, hu⟩ : IsUnit (1 + PowerSeries.X * w : B⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
  choose g hg using he
  set A := zK.mapMatrix (Matrix.of fun i k => d i (e k)) with hA
  have hdet : A.det = PowerSeries.C δ * ↑u := by rw [hA, ← zK.map_det, hw, hu]; ring
  let ε : Fin c → B⟦X⟧ := (PowerSeries.C δ * PowerSeries.X ^ K * ((u⁻¹ : B⟦X⟧ˣ) : B⟦X⟧)) • Matrix.vecMul g A.adjugate
  have hε (k) : ∑ i, ε i * zK (d i (e k)) = zK (e k) := by
    change Matrix.vecMul ε A k = _
    simp only [ε, Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one,
      Pi.smul_apply, smul_eq_mul, hdet, hg]
    linear_combination (PowerSeries.C δ ^ 2 * PowerSeries.X ^ K * g k) * (u.inv_mul)
  let Δ (r : MvPowerSeries (Fin a) L) : B⟦X⟧ := ∑ i, ε i * zK (d i r)
  have dΔ (r) : PowerSeries.C δ * PowerSeries.X ^ K ∣ Δ r :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.intro _ rfl) _) _
  have sq (r s) : PowerSeries.C δ ^ 2 * PowerSeries.X ^ (K + 1) ∣ Δ r * Δ s :=
    (mul_dvd_mul_left _ (pow_dvd_pow _ (by omega : K + 1 ≤ K + K))).trans
      (by rw [pow_add, show PowerSeries.C δ ^ 2 * (PowerSeries.X ^ K * PowerSeries.X ^ K) =
        (PowerSeries.C δ * PowerSeries.X ^ K) * (PowerSeries.C δ * PowerSeries.X ^ K) by ring]
          exact mul_dvd_mul (dΔ r) (dΔ s))
  have mul (r s) : Δ (r * s) = zK r * Δ s + zK s * Δ r := by
    simp [Δ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  let I : Ideal B⟦X⟧ := Ideal.span {PowerSeries.C δ ^ 2 * PowerSeries.X ^ (K + 1)}
  have Ile : I ≤ maximalIdeal B⟦X⟧ := by
    rw [Ideal.span_singleton_le_iff_mem, mem_max_series]; simp
  have : Nontrivial (B⟦X⟧ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top Ile)
  have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨v, hv⟩ : ∃ v : MvPowerSeries (Fin a) L →+* B⟦X⟧ ⧸ I, ∀ r, v r = Ideal.Quotient.mk I (zK r - Δ r) :=
    ⟨.mk' ⟨⟨fun r => Ideal.Quotient.mk I (zK r - Δ r), by simp [Δ]⟩, fun r s => by
        rw [← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact (dvd_neg.2 (sq r s)).trans (dvd_of_eq (by rw [map_mul, mul]; ring))⟩
      fun r s => by simp [Δ, mul_add, Finset.sum_add_distrib, add_sub_add_comm], fun _ => rfl⟩
  have hx (i) : zK (.X i) - Δ (.X i) ∈ maximalIdeal B⟦X⟧ := by
    obtain ⟨w₁, e₁⟩ := hc (.X i)
    obtain ⟨w₂, e₂⟩ := dΔ (.X i)
    rw [mem_max_series, map_sub, sub_eq_iff_eq_add.1 e₁, e₂]
    simpa [zero_pow (by omega : K ≠ 0)] using hX i
  obtain ⟨z', hC, hz'⟩ := exists_mvPowerSeries_ringHom_of_mem_maximalIdeal (zK.comp MvPowerSeries.C) (fun i => zK (.X i) - Δ (.X i)) hx
  have agree (r) : Ideal.Quotient.mk I (z' r) = v r :=
    eval_ext (F := (Ideal.Quotient.mk I).comp z') (G := v)
      (fun l => by
        have : ∀ i, d i (MvPowerSeries.C l) = 0 := fun i => (d i).map_algebraMap l
        simp [hv, hC, Δ, this])
      (fun i => by simp [hv, hz'])
      (fun i => by
        rw [RingHom.comp_apply, hz', ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ (hx i)) r
  simp only [hv, Ideal.Quotient.eq, I, Ideal.mem_span_singleton] at agree
  have near (r) : PowerSeries.C δ * PowerSeries.X ^ K ∣ z' r - zK r := by
    have h₁ : PowerSeries.C δ * PowerSeries.X ^ K ∣ PowerSeries.C δ ^ 2 * PowerSeries.X ^ (K + 1) :=
      mul_dvd_mul (dvd_pow_self _ two_ne_zero) (pow_dvd_pow _ (by omega))
    have := (h₁.trans (agree r)).sub (dΔ r)
    rwa [show z' r - (zK r - Δ r) - Δ r = z' r - zK r by ring] at this
  refine ⟨z', hC, fun r => ?_, fun k => ?_, near⟩
  · have := ((mul_dvd_mul_left _ (dvd_pow_self _ (by omega : K ≠ 0))).trans (near r)).add (hc r)
    rwa [sub_add_sub_cancel] at this
  · simpa [Δ, hε] using agree (e k)

theorem exists_arc_rescale_of_newton (e : Fin c → MvPowerSeries (Fin a) L) (d : Fin c → Derivation L (MvPowerSeries (Fin a) L) (MvPowerSeries (Fin a) L))
    (z : MvPowerSeries (Fin a) L →+* B) (hz : Function.Surjective z) {δ : B} (hδ : z (Matrix.of fun i k => d i (e k)).det = δ) (he : ∀ k, z (e k) = 0)
    (β : L →+* B⟦X⟧) (hβ : ∀ l, PowerSeries.constantCoeff (β l) = z (MvPowerSeries.C l)) :
    ∃ ψ : MvPowerSeries (Fin a) L →+* B⟦X⟧, (∀ k, ψ (e k) = 0) ∧
      (∀ l, ψ (MvPowerSeries.C l) = PowerSeries.rescale (δ ^ 2) (β l)) ∧ ∀ r, PowerSeries.constantCoeff (ψ r) = z r := by
  have := isCompleteNoetherianLocal_powerSeries B
  have hX := hom_X_mem z hz
  obtain ⟨z₁, h₁C, h₁X⟩ := exists_mvPowerSeries_ringHom_of_mem_maximalIdeal β (fun i => PowerSeries.C (z (.X i))) fun i => by
    rw [mem_max_series, PowerSeries.constantCoeff_C]; exact hX i
  have c₁ (r) : PowerSeries.constantCoeff (z₁ r) = z r :=
    eval_ext (F := PowerSeries.constantCoeff.comp z₁) (G := z) (fun l => by simp [h₁C, hβ]) (fun i => by simp [h₁X])
      (fun i => by simp [h₁X, hX i]) r
  let P (n : ℕ) (F : MvPowerSeries (Fin a) L →+* B⟦X⟧) : Prop :=
    (∀ l, F (MvPowerSeries.C l) = PowerSeries.rescale (δ ^ 2) (β l)) ∧
    (∀ r, PowerSeries.C δ * PowerSeries.X ∣ F r - PowerSeries.C (z r)) ∧
    ∀ k, PowerSeries.C δ ^ 2 * PowerSeries.X ^ (n + 1) ∣ F (e k)
  have start : P 0 ((PowerSeries.rescale (δ ^ 2)).comp z₁) := by
    refine ⟨fun l => by simp [h₁C], fun r => ?_, fun k => ?_⟩
    · have := rescale_sub (δ ^ 2) (z₁ r)
      rw [c₁, map_pow] at this
      exact (mul_dvd_mul_right (dvd_pow_self _ two_ne_zero) _).trans this
    · simpa [c₁, he, ← map_pow] using rescale_sub (δ ^ 2) (z₁ (e k))
  have next' (n F) (h : P n F) : ∃ G, P (n + 1) G ∧ ∀ r, PowerSeries.C δ * PowerSeries.X ^ (n + 1) ∣ G r - F r := by
    obtain ⟨G, a₁, a₂, a₃, a₄⟩ := step e d z hX hδ F (by omega) h.2.1 h.2.2
    exact ⟨G, ⟨fun l => (a₁ l).trans (h.1 l), a₂, a₃⟩, a₄⟩
  choose nxt hnP hnN using next'
  let zs : ∀ n, {F // P n F} := fun n => Nat.rec ⟨_, start⟩ (fun k F => ⟨nxt k F.1 F.2, hnP k F.1 F.2⟩) n
  have nb (n r) : PowerSeries.X ^ (n + 1) ∣ (zs (n + 1)).1 r - (zs n).1 r := (Dvd.intro_left _ rfl).trans (hnN n _ (zs n).2 r)
  have stable (r) {m n : ℕ} (h : m ≤ n) : PowerSeries.coeff m ((zs n).1 r) = PowerSeries.coeff m ((zs m).1 r) := by
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact PowerSeries.X_pow_dvd_iff.1 (nb k r) m (by omega)
  let x (i : Fin a) : B⟦X⟧ := PowerSeries.mk fun m => PowerSeries.coeff m ((zs m).1 (.X i))
  have hx (i) : x i ∈ maximalIdeal B⟦X⟧ := by
    rw [mem_max_series, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    show PowerSeries.coeff 0 (PowerSeries.mk _) ∈ _
    simp [zs, c₁, hX i, PowerSeries.coeff_rescale]
  obtain ⟨ψ, hC, hψ⟩ := exists_mvPowerSeries_ringHom_of_mem_maximalIdeal ((PowerSeries.rescale (δ ^ 2)).comp β) x hx
  have agree (n r) : PowerSeries.coeff n (ψ r) = PowerSeries.coeff n ((zs n).1 r) := by
    let I : Ideal B⟦X⟧ := Ideal.span {PowerSeries.X ^ (n + 1)}
    have : Nontrivial (B⟦X⟧ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      (by rw [Ideal.span_singleton_le_iff_mem, mem_max_series]; simp))
    have := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have := eval_ext (F := (Ideal.Quotient.mk I).comp ψ) (G := (Ideal.Quotient.mk I).comp (zs n).1)
      (fun l => by simp [hC, (zs n).2.1 l])
      (fun i => by
        simp only [RingHom.comp_apply, hψ, Ideal.Quotient.eq, I, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
        intro m hm
        rw [map_sub, sub_eq_zero, stable _ (by omega : m ≤ n)]
        exact PowerSeries.coeff_mk m _)
      (fun i => by
        rw [RingHom.comp_apply, hψ, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ (hx i)) r
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at this
    simpa [sub_eq_zero] using this n (by omega)
  refine ⟨ψ, fun k => PowerSeries.ext fun n => ?_, hC, fun r => ?_⟩
  · rw [agree, map_zero]
    exact PowerSeries.X_pow_dvd_iff.1 ((Dvd.intro_left _ rfl).trans ((zs n).2.2.2 k)) n (by omega)
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, agree, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [zs, c₁, constantCoeff_rescale]

end ArtinAllFieldsProofs.ArcExistence
