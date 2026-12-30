import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.Uniformiser
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.NormCharacterOnUnits
open LocalCorrespondence

variable {y : LocalCorrespondence.LF}

def U1 (P : y.K) (hP : ‖P‖ < 1) : Subgroup y.Kˣ where
  carrier := {z | ‖(z : y.K) - 1‖ ≤ ‖P‖}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have h1 : ‖(a : y.K)‖ ≤ 1 := by
      have := SymplecticTransfer.norm_add_le_of_le_local (ha.trans hP.le) (le_of_eq (norm_one : ‖(1 : y.K)‖ = 1))
      simpa using this
    show ‖((a * b : y.Kˣ) : y.K) - 1‖ ≤ ‖P‖
    rw [Units.val_mul, show (a : y.K) * b - 1 = a * ((b : y.K) - 1) + ((a : y.K) - 1) by ring]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ha
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hb
  inv_mem' := fun {a} ha => by
    have h1 : ‖(a : y.K)‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (a : y.K) - 1) (y := 1)
        (by rw [norm_one]; exact (ha.trans_lt hP).ne)
      rw [sub_add_cancel, norm_one] at this
      rw [this]; exact max_eq_right (ha.trans hP.le)
    show ‖((a⁻¹ : y.Kˣ) : y.K) - 1‖ ≤ ‖P‖
    rw [Units.val_inv_eq_inv_val, show (a : y.K)⁻¹ - 1 = -((a : y.K)⁻¹ * ((a : y.K) - 1)) by
      rw [mul_sub, inv_mul_cancel₀ a.ne_zero]; ring]
    rw [norm_neg, norm_mul, norm_inv, h1, inv_one, one_mul]
    exact ha

theorem norm_one_add {u : y.K} (hu : ‖u‖ < 1) : ‖1 + u‖ = 1 := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hu.ne'), norm_one]
  exact max_eq_left hu.le

theorem prod_expand {ι : Type} (s : Finset ι) (P : y.K) (hP : ‖P‖ < 1) (b : ι → y.K) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ∃ r : y.K, ‖r‖ < 1 ∧ ∏ i ∈ s, (1 + P * b i) = 1 + P * (∑ i ∈ s, b i + r) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨r, hr, he⟩ := ih fun k hk => hb k (Finset.mem_insert_of_mem hk)
    refine ⟨r + P * b i * (∑ k ∈ s, b k + r), SymplecticTransfer.norm_add_lt_of_lt_local hr ?_, ?_⟩
    · rw [norm_mul, norm_mul]
      calc ‖P‖ * ‖b i‖ * ‖∑ k ∈ s, b k + r‖ ≤ ‖P‖ * 1 * 1 := by
            gcongr
            · exact hb i (by simp)
            · exact SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k hk => hb k (Finset.mem_insert_of_mem hk)) hr.le
        _ < 1 := by rw [mul_one, mul_one]; exact hP
    · rw [Finset.prod_insert hi, Finset.sum_insert hi, he]; ring

theorem deg_zero {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (w : y.W) : LocalCorrespondence.LF.deg w = 0 ↔ ‖(a y w : y.K)‖ = 1 := by
  rw [(ha y).2.1 w, zpow_eq_one_iff_right₀ (by linarith [q1 y]) (q1 y).ne']

theorem main : ArtinGalois.EllipticWhittakerLocal.NormCharSt := by
  intro a εf rr hL _ _ _ x y j n e χ ϖ ϖ' hu he hϖ hϖ' htriv hinv
  have hA := hL.1
  obtain ⟨G, _, t, htf, hti, htsymm, htinv, hnm, -, θ, hθ, hθ1⟩ := gal_data hu
  have hπ := unif_map hu hϖ hϖ'
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hinv ⊢
  have hm : 1 ≤ m := by omega
  have hπ1 : ‖j.f ϖ‖ < 1 := by rw [hπ, unif_norm hϖ']; exact inv_lt_one_of_one_lt₀ (q1 y)
  set P : y.K := j.f ϖ ^ m with hPdef
  have hP : ‖P‖ < 1 := by rw [hPdef, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hπ1 (by omega)
  have hP0 : P ≠ 0 := pow_ne_zero _ ((map_ne_zero j.f).2 ϖ.ne_zero)
  have hPm : ‖(ϖ' : y.K) ^ m‖ = ‖P‖ := by rw [hPdef, norm_pow, norm_pow, hπ]
  have hPe : ‖(ϖ' : y.K) ^ (m + 1)‖ = ‖P‖ * ‖j.f ϖ‖ := by rw [hPdef, norm_pow, norm_pow, ← pow_succ, hπ]
  let g : y.K → ℂ := fun u => if h : ∃ w, (a y w : y.K) = u then χ.ρ h.choose 0 0 else 0
  have gval : ∀ w : y.W, ‖(a y w : y.K) - 1‖ ≤ ‖P‖ → g (a y w) = χ.ρ w 0 0 := by
    intro w hw
    have hd : LocalCorrespondence.LF.deg w = 0 := (deg_zero hA w).2 (by
      have := norm_one_add (hw.trans_lt hP)
      rwa [add_sub_cancel] at this)
    have h : ∃ w', (a y w' : y.K) = a y w := ⟨w, rfl⟩
    simp only [g, dif_pos h]
    rw [hinv (RingEquiv.refl _) (fun _ => rfl) w h.choose (by rw [ArtinGalois.EllipticPrimeRank.Congr, hPm]; exact hw) hd h.choose_spec]
  have lift : ∀ u : y.K, ‖u - 1‖ ≤ ‖P‖ → ∃ w : y.W, (a y w : y.K) = u ∧ LocalCorrespondence.LF.deg w = 0 := by
    intro u hu1
    have h1 : ‖u‖ = 1 := by
      have := norm_one_add (hu1.trans_lt hP)
      rwa [add_sub_cancel] at this
    obtain ⟨w, hw⟩ := (hA y).1 (Units.mk0 u (fun h => by simp [h] at h1))
    have hw' : (a y w : y.K) = u := by rw [hw]; rfl
    exact ⟨w, hw', (deg_zero hA w).2 (by rw [hw', h1])⟩
  have gmul : ∀ u v : y.Kˣ, u ∈ U1 P hP → v ∈ U1 P hP → g (u * v : y.Kˣ) = g u * g v := by
    intro u v hu1 hv1
    have huv := (U1 P hP).mul_mem hu1 hv1
    obtain ⟨w, hw, -⟩ := lift _ hu1
    obtain ⟨w', hw', -⟩ := lift _ hv1
    have e1 : (a y (w * w') : y.K) = (u * v : y.Kˣ) := by rw [map_mul, Units.val_mul, hw, hw', Units.val_mul]
    rw [← hw, ← hw', gval w (by rw [hw]; exact hu1), gval w' (by rw [hw']; exact hv1), ← e1,
      gval (w * w') (by rw [e1]; exact huv), map_mul, Matrix.mul_apply, Fin.sum_univ_one]
  have gone : ∀ u : y.K, ‖u - 1‖ ≤ ‖P‖ * ‖j.f ϖ‖ → g u = 1 := by
    intro u hu1
    have hu2 : ‖u - 1‖ ≤ ‖P‖ := hu1.trans (mul_le_of_le_one_right (norm_nonneg _) hπ1.le)
    obtain ⟨w, hw, hd⟩ := lift u hu2
    rw [← hw, gval w (by rw [hw]; exact hu2), htriv w (by rw [ArtinGalois.EllipticPrimeRank.Congr, hPe, hw]; exact hu1) hd]
    simp
  have gt : ∀ (s : G) (u : y.K), ‖u - 1‖ ≤ ‖P‖ → ‖t s u - 1‖ ≤ ‖P‖ → g (t s u) = g u := by
    intro s u hu1 hu2
    obtain ⟨w, hw, hd⟩ := lift u hu1
    obtain ⟨w', hw', -⟩ := lift _ hu2
    rw [← hw', gval w' (by rw [hw']; exact hu2), ← hw, gval w (by rw [hw]; exact hu1),
      hinv (t s) (htf s) w w' (by rw [ArtinGalois.EllipticPrimeRank.Congr, hPm, hw]; exact hu1) hd (by rw [hw', hw])]
  have mem : ∀ z : y.K, ‖z‖ ≤ 1 → ‖1 + P * z - 1‖ ≤ ‖P‖ := fun z hz => by
    rw [add_sub_cancel_left, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hz
  let F : y.K → ℂ := fun z => g (1 + P * z)
  have Fsmall : ∀ z : y.K, ‖z‖ < 1 → F z = 1 := fun z hz => gone _ (by
    rw [add_sub_cancel_left, norm_mul, hπ, unif_norm hϖ']
    exact mul_le_mul_of_nonneg_left (lt_one_le hz) (norm_nonneg _))
  have Fadd : ∀ z z' : y.K, ‖z‖ ≤ 1 → ‖z'‖ ≤ 1 → F (z + z') = F z * F z' := by
    intro z z' hz hz'
    have hzz : ‖z + z'‖ ≤ 1 := SymplecticTransfer.norm_add_le_of_le_local hz hz'
    have un : ∀ z : y.K, ‖z‖ ≤ 1 → ‖1 + P * z‖ = 1 := fun z hz => norm_one_add
      (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hP)
    have nz : ∀ z : y.K, ‖z‖ ≤ 1 → 1 + P * z ≠ 0 := fun z hz h => by
      have := un z hz; rw [h, norm_zero] at this; exact zero_ne_one this
    let r : y.K := P * z * z' / (1 + P * (z + z'))
    have hr : ‖r‖ < 1 := by
      simp only [r]
      rw [norm_div, un _ hzz, div_one, norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hz')
        (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hz) hP)
    have e1 : Units.mk0 _ (nz _ hz) * Units.mk0 _ (nz _ hz') = Units.mk0 _ (nz _ hzz) * Units.mk0 _ (nz r hr.le) := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_mk0, r]
      have := nz _ hzz
      field_simp
      ring
    have g1 := gmul (Units.mk0 _ (nz _ hz)) (Units.mk0 _ (nz _ hz')) (mem z hz) (mem z' hz')
    have g2 := gmul (Units.mk0 _ (nz _ hzz)) (Units.mk0 _ (nz r hr.le)) (mem _ hzz) (mem r hr.le)
    rw [e1, g2] at g1
    simp only [Units.val_mk0] at g1
    change F (z + z') * F r = F z * F z' at g1
    rw [← g1, Fsmall r hr, mul_one]
  have Fsum : ∀ (s : Finset G) (b : G → y.K), (∀ i ∈ s, ‖b i‖ ≤ 1) → F (∑ i ∈ s, b i) = ∏ i ∈ s, F (b i) := by
    intro s b
    induction s using Finset.induction_on with
    | empty => intro _; simpa using Fsmall 0 (by simp)
    | insert i s hi ih =>
      intro hb
      rw [Finset.sum_insert hi, Finset.prod_insert hi, Fadd _ _ (hb i (by simp))
        (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k hk => hb k (Finset.mem_insert_of_mem hk)),
        ih fun k hk => hb k (Finset.mem_insert_of_mem hk)]
  have htP : ∀ s, t s P = P := fun s => by rw [hPdef, map_pow, htf]
  have Ft : ∀ (s : G) (z : y.K), ‖z‖ ≤ 1 → F (t s z) = F z := by
    intro s z hz
    have e1 : t s (1 + P * z) = 1 + P * t s z := by rw [map_add, map_one, map_mul, htP]
    show g (1 + P * t s z) = g (1 + P * z)
    rw [← e1]
    exact gt s _ (mem z hz) (by rw [e1]; exact mem _ (hti s z hz))
  have key : ∀ z : y.K, ‖z‖ ≤ 1 → F z = F (θ * ∑ s, t s z) := by
    intro z hz
    have hb : ∀ s : G, ‖θ * (t s).symm z‖ ≤ 1 := fun s => by
      rw [norm_mul]; exact mul_le_one₀ hθ (norm_nonneg _) (htsymm s z hz)
    have e1 : z = ∑ s, t s (θ * (t s).symm z) := by
      simp only [map_mul, RingEquiv.apply_symm_apply, ← Finset.sum_mul, hθ1, one_mul]
    rw [← htinv, Finset.mul_sum, Fsum _ _ fun s _ => hb s]
    conv_lhs => rw [e1]
    rw [Fsum _ _ fun s _ => hti s _ (hb s)]
    exact Finset.prod_congr rfl fun s _ => Ft s _ (hb s)
  set Px : x.K := (ϖ : x.K) ^ m with hPx
  have hPxy : j.f Px = P := by rw [hPx, map_pow]
  have hPx1 : ‖Px‖ < 1 := f_lt_rev (j := j) (by rw [hPxy]; exact hP)
  have hPx0 : Px ≠ 0 := pow_ne_zero _ ϖ.ne_zero
  have cx : ∀ z : x.Kˣ, z ∈ U1 Px hPx1 → ‖j.f (((z : x.K) - 1) / Px)‖ ≤ 1 := fun z hz => f_le (by
    rw [norm_div, div_le_one (norm_pos_iff.2 hPx0)]; exact hz)
  let h : U1 Px hPx1 → ℂ := fun z => F (θ * j.f (((z : x.Kˣ) - 1 : x.K) / Px))
  have cθ : ∀ c : y.K, ‖c‖ ≤ 1 → ‖θ * c‖ ≤ 1 := fun c hc => by
    rw [norm_mul]; exact mul_le_one₀ hθ (norm_nonneg _) hc
  let φ0 : U1 Px hPx1 →* ℂ :=
    { toFun := h
      map_one' := by simp [h]; exact Fsmall 0 (by simp)
      map_mul' := fun u v => by
        have hu1 := cx _ u.2
        have hv1 := cx _ v.2
        have hs : ‖P * j.f (((u : x.Kˣ) - 1 : x.K) / Px) * (θ * j.f (((v : x.Kˣ) - 1 : x.K) / Px))‖ < 1 := by
          rw [norm_mul, norm_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (cθ _ hv1))
            (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hu1) hP)
        have e1 : θ * j.f ((((u * v : U1 Px hPx1) : x.Kˣ) - 1 : x.K) / Px) =
            θ * j.f (((u : x.Kˣ) - 1 : x.K) / Px) + θ * j.f (((v : x.Kˣ) - 1 : x.K) / Px) +
              P * j.f (((u : x.Kˣ) - 1 : x.K) / Px) * (θ * j.f (((v : x.Kˣ) - 1 : x.K) / Px)) := by
          simp only [map_div₀, hPxy, Subgroup.coe_mul, Units.val_mul, map_sub, map_mul, map_one]
          field_simp
          ring
        show F _ = F _ * F _
        rw [e1, Fadd _ _ (SymplecticTransfer.norm_add_le_of_le_local (cθ _ hu1) (cθ _ hv1)) hs.le, Fadd _ _ (cθ _ hu1) (cθ _ hv1),
          Fsmall _ hs, mul_one] }
  obtain ⟨μ, hμ⟩ := char_extend (U1 Px hPx1) φ0.toHomUnits
  have hμ' : ∀ z : U1 Px hPx1, (μ z : ℂ) = h z := fun z => by rw [hμ]; rfl
  have small : ∀ z : x.Kˣ, ArtinGalois.EllipticPrimeRank.Congr x ϖ (m + 1) (z : x.K) → μ z = 1 := by
    intro z hz
    rw [ArtinGalois.EllipticPrimeRank.Congr, pow_succ, norm_mul, ← hPx] at hz
    have hϖ1 : ‖(ϖ : x.K)‖ < 1 := f_lt_rev (j := j) hπ1
    have hzU : z ∈ U1 Px hPx1 := hz.trans (mul_le_of_le_one_right (norm_nonneg _) hϖ1.le)
    refine Units.ext ((hμ' ⟨z, hzU⟩).trans (Fsmall _ ?_))
    rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hθ) (f_lt ?_)
    rw [norm_div, div_lt_one (norm_pos_iff.2 hPx0)]
    exact hz.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.2 hPx0) hϖ1)
  refine ⟨μ, ?_, small, ?_⟩
  · refine continuous_of_continuousAt_one μ (tendsto_nhds_of_eventually_eq ?_)
    rw [map_one]
    have hop : ∀ᶠ z : x.Kˣ in 𝓝 1, ‖(z : x.K) - 1‖ < ‖(ϖ : x.K) ^ (m + 1)‖ := by
      have hc : Continuous fun z : x.Kˣ => ‖(z : x.K) - 1‖ := (Units.continuous_val.sub continuous_const).norm
      exact hc.continuousAt.eventually_lt continuousAt_const
        (by simp)
    exact hop.mono fun z hz => small z hz.le
  · intro w z hw hd hz
    rw [ArtinGalois.EllipticPrimeRank.Congr, hPm] at hw
    set u : y.K := (a y w : y.K) with huu
    set c : y.K := (u - 1) / P with hc0
    have hc : ‖c‖ ≤ 1 := by rw [hc0, norm_div, div_le_one (norm_pos_iff.2 hP0)]; exact hw
    have hu1 : u = 1 + P * c := by rw [hc0, mul_div_cancel₀ _ hP0]; ring
    obtain ⟨r, hr, hprod⟩ := prod_expand Finset.univ P hP (fun s => t s c) fun s _ => hti s c hc
    have hz' : j.f z = 1 + P * (∑ s, t s c + r) := by
      rw [hz, hnm, ← hprod, hu1]
      exact Finset.prod_congr rfl fun s _ => by rw [map_add, map_one, map_mul, htP]
    have hsum : ‖∑ s, t s c‖ ≤ 1 := SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun s _ => hti s c hc
    have hq : j.f (((z : x.K) - 1) / Px) = ∑ s, t s c + r := by
      rw [map_div₀, map_sub, map_one, hz', hPxy, add_sub_cancel_left, mul_div_cancel_left₀ _ hP0]
    have hzU : z ∈ U1 Px hPx1 := by
      show ‖(z : x.K) - 1‖ ≤ ‖Px‖
      by_contra hlt
      have hp : 0 < ‖(z : x.K) - 1‖ := (norm_nonneg _).trans_lt (not_le.1 hlt)
      have h1 : ‖j.f (Px / ((z : x.K) - 1))‖ < 1 := f_lt (by rw [norm_div, div_lt_one hp]; exact not_le.1 hlt)
      rw [← inv_div, map_inv₀, norm_inv, hq] at h1
      have h2 : ‖∑ s, t s c + r‖ ≤ 1 := SymplecticTransfer.norm_add_le_of_le_local hsum hr.le
      rcases (norm_nonneg (∑ s, t s c + r)).eq_or_lt with h0 | h0
      · have : (((z : x.K) - 1) / Px) = 0 := (map_eq_zero j.f).1 (by rw [hq]; exact norm_eq_zero.1 h0.symm)
        rcases div_eq_zero_iff.1 this with h | h
        · rw [h, norm_zero] at hp; exact lt_irrefl _ hp
        · exact hPx0 h
      · rw [inv_lt_one₀ h0] at h1; linarith
    rw [hμ' ⟨z, hzU⟩]
    show χ.ρ w 0 0 = F (θ * j.f (((z : x.K) - 1) / Px))
    rw [hq, mul_add, Fadd _ _ (cθ _ hsum) (cθ _ hr.le),
      Fsmall (θ * r) (lt_of_le_of_lt (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hθ) hr),
      mul_one, ← key c hc]
    show _ = g (1 + P * c)
    rw [← hu1, gval w hw]

end ArtinGaloisProofs.NormCharacterOnUnits

theorem ArtinGalois.EllipticWhittakerLocal.e3NormChar_holds : ArtinGalois.EllipticWhittakerLocal.E3NormChar := ArtinGaloisProofs.NormCharacterOnUnits.main
