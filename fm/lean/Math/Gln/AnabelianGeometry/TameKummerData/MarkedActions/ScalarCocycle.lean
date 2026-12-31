import Gln.AnabelianGeometry.TameKummerData.MarkedActions.MagnusMetabelianQuotient
import Gln.AnabelianGeometry.TameKummerData.MarkedActions.DerivedAutomorphismScalar

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {Ω W0 : Type} [Field Ω] [Field W0] [Algebra W0 Ω]

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

theorem aUx_conj {ι : Type} {z b x : NoncommPadicPowerSeries p ι} (hz : z [] = 1) (hb : b [] = 1)
    (hc : mul z x = mul x z) : conj (mul (inv z) b) x = conj b x := by
  have hzb : mul (inv z) b [] = 1 := by rw [tr_mul_const, tr_inv_const hz, hb, one_mul]
  have hinv : inv (mul (inv z) b) = mul (inv b) z := by
    symm
    apply ncSeries_eq_inv_of_mul_eq_one _ hzb
    rw [tr_mul_assoc, ← tr_mul_assoc z, tr_mul_inv hz, tr_one_mul, tr_inv_mul hb]
  show mul (inv (mul (inv z) b)) (mul x (mul (inv z) b)) = mul (inv b) (mul x b)
  rw [hinv, tr_mul_assoc]
  congr 1
  rw [← tr_mul_assoc z x, hc, tr_mul_assoc, ← tr_mul_assoc z (inv z), tr_mul_inv hz, tr_one_mul]

theorem exists_scalar_of_marked_close (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) {chi : G →* ℤ_[p]ˣ}
    {H : Subgroup G} {ρJ ρ0J : G → twoFiniteCusps.End' p} (hρ : twoFiniteCusps.Marked chi H ρJ)
    (hρ0 : twoFiniteCusps.Marked chi H ρ0J) (hcl : S6Close twoFiniteCusps H ρJ ρ0J) {si : G} (hsi : si ∈ H) :
    ∃ r, aMuIs D ρJ ρ0J si r := by
  obtain ⟨β, ⟨b, hbF, hβb, -, hz⟩, hrel⟩ := hcl si hsi
  choose z hzF hzcg using hz
  have hc : ∀ c : Fin 2, (mul (inv (z c)) (b c) : NoncommPadicPowerSeries p (Fin 2)) [] = 1 :=
    fun c => subst_F_const (hzcg c).2.1
  obtain ⟨m0, hm0⟩ := magnus_exists_isMetabelianImage (D := D) (hc 0)
  obtain ⟨m1, hm1⟩ := magnus_exists_isMetabelianImage (D := D) (hc 1)
  have haut : twoFiniteCusps.aut (fun c => mul (inv (z c)) (b c)) = β := by
    rw [hβb]
    show subst _ = subst _
    congr 1
    funext c
    exact aUx_conj (subst_F_const (hzF c)) (subst_F_const (hbF c)) (hzcg c).1
  exact ⟨D.mu (m0, m1), fun c => mul (inv (z c)) (b c), fun c => (hzcg c).2,
    fun g hg => by rw [haut]; exact hrel g hg, m0, m1, hm0, hm1, rfl⟩

theorem aUx_inv_map (u : (MvPowerSeries (Fin 2) ℤ_[p])ˣ) :
    mapSeriesToPadic ((u⁻¹ : _ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) = (mapSeriesToPadic (u : MvPowerSeries (Fin 2) ℤ_[p]))⁻¹ := by
  have h : mapSeriesToPadic ((u⁻¹ : _ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) * mapSeriesToPadic (u : MvPowerSeries (Fin 2) ℤ_[p]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hc : MvPowerSeries.constantCoeff (mapSeriesToPadic (u : MvPowerSeries (Fin 2) ℤ_[p])) ≠ 0 := by
    intro h'
    have := congrArg MvPowerSeries.constantCoeff h
    rw [map_mul, h', mul_zero, map_one] at this
    exact zero_ne_one this
  exact (MvPowerSeries.eq_inv_iff_mul_eq_one hc).mpr h

theorem NN_mapSeriesToPadic (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1)
    {r : MvPowerSeries (Fin 2) ℤ_[p]} (hr : D.NN r) : NN p (mapSeriesToPadic r) := by
  obtain ⟨s, rfl⟩ := hr
  have hX : ∀ i, mapSeriesToPadic (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℤ_[p]) = MvPowerSeries.X i :=
    fun i => MvPowerSeries.map_X _ i
  have he0 : mapSeriesToPadic D.e0 = B4e p 0 := by
    rw [G5Data.e0, map_sub, h0, map_add, map_one, hX, add_sub_cancel_left]; rfl
  have he1 : mapSeriesToPadic D.e1 = B4e p 1 := by
    rw [G5Data.e1, map_sub, h1, map_add, map_one, hX, add_sub_cancel_left]; rfl
  have he2 : mapSeriesToPadic D.e2 = InvProdSubOne p := by
    rw [G5Data.e2, map_sub, map_one, aUx_inv_map, Units.val_mul, map_mul, h0, h1, map_add, map_add,
      map_one, hX, hX]
    rfl
  refine ⟨mapSeriesToPadic s, fun k => ?_, ?_⟩
  · show ‖algebraMap ℤ_[p] ℚ_[p] (MvPowerSeries.coeff k s)‖ ≤ 1
    exact PadicInt.norm_le_one _
  · rw [map_add, map_one, map_mul, map_mul, map_mul, he0, he1, he2]

theorem aUx_pow {H : Subgroup G} (hH : H.FiniteIndex) : ∃ N : ℕ, 0 < N ∧ ∀ g : G, g ^ N ∈ H := by
  haveI := hH
  exact ⟨H.normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero,
    fun g => H.normalCore_le (H.normalCore.pow_index_mem g)⟩

theorem aUx_norm {x : ℤ_[p]} (hx : ‖(x : ℚ_[p]) - 1‖ < 1) (n : ℕ) :
    ‖((x ^ n : ℤ_[p]) : ℚ_[p]) - 1‖ < 1 := by
  show ‖x ^ n - 1‖ < 1
  have hx' : ‖x - 1‖ < 1 := hx
  rw [← geom_sum_mul, norm_mul]
  calc ‖∑ i ∈ Finset.range n, x ^ i‖ * ‖x - 1‖ ≤ 1 * ‖x - 1‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hx'

theorem aUx_rho_F {chi : G →* ℤ_[p]ˣ} {H : Subgroup G} {ρ : G → twoFiniteCusps.End' p}
    (hρ : twoFiniteCusps.Marked chi H ρ) {si : G} (hsi : si ∈ H) {g : NoncommPadicPowerSeries p (Fin 2)}
    (hg : g ∈ F p (Fin 2)) : ρ si g ∈ F p (Fin 2) := by
  rw [hρ.2.2.1 si hsi]
  refine subst_mem_freeProP (fun c => ?_) hg
  obtain ⟨a, haF, he⟩ := hρ.2.2.2.2 si hsi c
  rw [he]
  exact mul_mem_freeProP_aux (inv_mem_freeProP_aux haF) (mul_mem_freeProP_aux (padicIntPow_mem_freeProP_aux (gen_mem_freeProP_aux c) _) haF)

theorem aUx_aut_F {b : Fin 2 → NoncommPadicPowerSeries p (Fin 2)} (hb : ∀ c, b c ∈ gam p (Fin 2) 2)
    {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g ∈ F p (Fin 2)) : twoFiniteCusps.aut b g ∈ F p (Fin 2) :=
  subst_mem_freeProP (fun c => mul_mem_freeProP_aux (inv_mem_freeProP_aux (hb c).1) (mul_mem_freeProP_aux (gen_mem_freeProP_aux c) (hb c).1)) hg

theorem aUx_rho_inv {chi : G →* ℤ_[p]ˣ} {H : Subgroup G} {ρ : G → twoFiniteCusps.End' p}
    (hρ : twoFiniteCusps.Marked chi H ρ) {si : G} (hsi : si ∈ H) (g : NoncommPadicPowerSeries p (Fin 2)) :
    ρ si (ρ si⁻¹ g) = g := by
  have := congrFun (hρ.2.1 si hsi si⁻¹ (H.inv_mem hsi)) g
  rw [mul_inv_cancel, hρ.1] at this
  exact this.symm

theorem scalar_cocycle_mul (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) {chi : G →* ℤ_[p]ˣ}
    {H : Subgroup G} {ρJ ρ0J : G → twoFiniteCusps.End' p} (hρ : twoFiniteCusps.Marked chi H ρJ)
    (hρ0 : twoFiniteCusps.Marked chi H ρ0J) (mu : G → MvPowerSeries (Fin 2) ℤ_[p])
    (hmu : ∀ si ∈ H, aMuIs D ρJ ρ0J si (mu si)) {s t : G} (hs : s ∈ H) (ht : t ∈ H) :
    mu (s * t) = mu s * padicIntPowerSubst (chi s : ℤ_[p]) (mu t) := by
  have hst : s * t ∈ H := H.mul_mem hs ht
  obtain ⟨bs, hbs, hrs, m0s, m1s, hm0s, hm1s, hms⟩ := hmu s hs
  obtain ⟨bt, hbt, hrt, m0t, m1t, hm0t, hm1t, hmt⟩ := hmu t ht
  obtain ⟨bst, hbst, hrst, obj570, obj571, hyp446, hyp448, hmst⟩ := hmu (s * t) hst
  rw [hms, hmt, hmst]
  have hy : ∃ y ∈ F p (Fin 2), ρ0J s y = (gen (0 : Fin 2) : NoncommPadicPowerSeries p (Fin 2)) :=
    ⟨ρ0J s⁻¹ (gen (0 : Fin 2)), aUx_rho_F hρ0 (H.inv_mem hs) (gen_mem_freeProP_aux 0),
      aUx_rho_inv hρ0 hs _⟩
  have hrel : ∀ g ∈ F p (Fin 2), twoFiniteCusps.aut bst (ρ0J s g) = twoFiniteCusps.aut bs (ρ0J s (twoFiniteCusps.aut bt g)) := by
    intro g hg
    have hg' : ρ0J t⁻¹ g ∈ F p (Fin 2) := aUx_rho_F hρ0 (H.inv_mem ht) hg
    have hgg : ρ0J t (ρ0J t⁻¹ g) = g := aUx_rho_inv hρ0 ht g
    have e1 := hrst _ hg'
    rw [hρ0.2.1 s hs t ht] at e1
    have e1' : ρJ (s * t) (ρ0J t⁻¹ g) = twoFiniteCusps.aut bst (ρ0J s g) := by
      rw [e1]; show twoFiniteCusps.aut bst (ρ0J s (ρ0J t (ρ0J t⁻¹ g))) = _; rw [hgg]
    have e2 : ρJ (s * t) (ρ0J t⁻¹ g) = twoFiniteCusps.aut bs (ρ0J s (twoFiniteCusps.aut bt g)) := by
      rw [hρ.2.1 s hs t ht]
      show ρJ s (ρJ t (ρ0J t⁻¹ g)) = _
      rw [hrt _ hg', hgg, hrs _ (aUx_aut_F hbt hg)]
    exact e1'.symm.trans e2
  exact mu_chain h0 h1 (hρ0.2.2.1 s hs) (hρ0.2.2.2.2 s hs) (hρ0.2.2.2.1 s hs) hy hbst hbs hbt
    (fix_of_rel hρ hρ0 hst hrst) (fix_of_rel hρ hρ0 hs hrs) (fix_of_rel hρ hρ0 ht hrt)
    hrel ⟨hyp446, hyp448⟩ ⟨hm0s, hm1s⟩ ⟨hm0t, hm1t⟩

theorem senHyp_scalar_cocycle (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) {chi : G →* ℤ_[p]ˣ}
    (hinf : S6ChiInf chi) {I H : Subgroup G} (hH : H.FiniteIndex) (hG : aGrp chi I)
    {ρJ ρ0J : G → twoFiniteCusps.End' p} (hρ : twoFiniteCusps.Marked chi H ρJ) (hρ0 : twoFiniteCusps.Marked chi H ρ0J)
    (hcl : S6Close twoFiniteCusps H ρJ ρ0J) (mu : G → MvPowerSeries (Fin 2) ℤ_[p])
    (hmu : ∀ si ∈ H, aMuIs D ρJ ρ0J si (mu si))
    (hlast : ∀ m : ℕ, ∃ S : Finset (PadicBivariateSeries p), ∀ s ∈ I, s ∈ H →
      ‖((chi s : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) →
      ∃ t ∈ S, InJ p m (MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mu s) - t)) :
    SenHyp p (chi.comp H.subtype) (I.comap H.subtype)
      (fun s => MvPowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mu s)) := by
  obtain ⟨⟨γ, hγ1, hγ2⟩, hcomm, ⟨n0, hn0, hpow⟩⟩ := hG
  obtain ⟨N, hN, hNH⟩ := aUx_pow hH
  refine ⟨⟨⟨γ ^ N, hNH γ⟩, ?_, ?_⟩, ?_, ⟨n0 * N, Nat.mul_pos hn0 hN, fun s => ?_⟩, fun s => ?_,
    fun s t => ?_, fun m => ?_⟩
  · show ‖(((chi (γ ^ N) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1‖ < 1
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact aUx_norm hγ1 N
  · intro n hn h
    apply hγ2 (N * n) (Nat.mul_pos hN hn)
    rw [pow_mul, ← map_pow]
    exact h
  · intro s t
    show ((s : G) * t * (s : G)⁻¹ * (t : G)⁻¹) ∈ I
    exact hcomm s t
  · obtain ⟨t, htI, ht⟩ := hpow s
    refine ⟨⟨t ^ N, hNH t⟩, ?_, ?_⟩
    · show t ^ N ∈ I
      exact I.pow_mem htI N
    · show chi (t ^ N) = (chi s) ^ (n0 * N)
      rw [map_pow, ht, ← pow_mul]
  · obtain ⟨b, hb, hr, m0, m1, hm0, hm1, hmu'⟩ := hmu s.1 s.2
    have hX := fixesProductOfGenerators_of_isMetabelianImage h0 h1 hb (fix_of_rel hρ hρ0 s.2 hr) (M := (m0, m1)) hm0 hm1
    show NN p (mapSeriesToPadic (mu s))
    rw [hmu']
    exact NN_mapSeriesToPadic h0 h1 (NN_mu_and_quotientCoordinate_lin h0 h1 hX).1
  · show mapSeriesToPadic (mu ((s : G) * t)) = mapSeriesToPadic (mu s) * sig p (chi s : ℤ_[p]) (mapSeriesToPadic (mu t))
    rw [scalar_cocycle_mul h0 h1 hρ hρ0 mu hmu s.2 t.2, map_mul, aUm_I_sig]
  · obtain ⟨S, hS⟩ := hlast m
    exact ⟨S, fun s hs hn => hS s.1 hs s.2 hn⟩

end

end TameKummerData
