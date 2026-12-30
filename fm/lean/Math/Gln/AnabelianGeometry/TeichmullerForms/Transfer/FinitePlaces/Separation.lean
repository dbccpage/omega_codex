import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.RootSeparationStatement
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.ChartEstimates

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Transfer
open Filter Nonarch Nonarch.Level
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F]

theorem Nonarch.Level.exists_size {d : ℕ} (v : AbsoluteValue Qbar ℝ) (a : Fin d → Qbar) :
    ∃ R, 1 ≤ R ∧ ∀ i, v (a i) ≤ R :=
  ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun _ => eventually_ge_atTop _)).exists

theorem PeriodMap.separationAtP (A : PeriodMap p F) (hA : A.IsEtaleOn A.tower Set.univ)
    (h : A.LargeDerivatives) : A.SeparationAtP := by
  classical
  intro z₀ u₀ hu₀ hz₀
  obtain ⟨N⟩ := nonempty_noetherChart A hu₀ hz₀
  obtain ⟨m, u, hu, c, hc, κ, hJ⟩ := N.exists_large_jacobian hA h
  obtain ⟨r, hr, hr₁, κ', hrad⟩ := exists_radius_level N.C A N.x_mem
  refine ⟨u ^ (m + 2 + ((κ + κ') * N.d + (m + 2 + (m + 2)))), 4 * (c / r) ^ N.d, Level.finite_pow hu.finite _, ?_⟩
  rw [Level.domain_pow A hu.one_mem (by omega)]
  refine ⟨hu.mem_domain, fun Z hZ hX he v hna hvp z hz S hS hfin hne => ?_⟩
  have hv : IsAbove v p := ⟨Fact.out, hna, hvp⟩
  have hp : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have hXK : A.X ≤ Z ⊔ A.tower := hX.trans le_sup_left
  have ht := A.isLinearSystem.mono hXK
  have he : A.IsEtaleOn (Z ⊔ A.tower) (A.domain u₀) := fun z hz => Point.IsUnramified.sup (he z hz) (hA z trivial)
  have hfg (n) : (Z ⊔ A.level n).FG := IntermediateField.fg_sup hZ (A.level_fg n)
  obtain ⟨G, hG, hval⟩ := Point.exists_interpolation (K := Z ⊔ A.tower) (hfin.insert z).toFinset
    (fun z' hz' => hu.inChart (Set.insert_subset hz hS ((Set.Finite.mem_toFinset _).1 hz')))
    (fun z' => if Point.SameCentre (Z ⊔ A.tower) A.t z z' then 1 else 0)
    fun _ _ _ _ h => if_congr ⟨(·.trans ht h), (·.trans ht h.symm)⟩ rfl rfl
  obtain ⟨n₀, hn₀⟩ := A.mem_sup_tower.1 hG.1
  obtain ⟨k, hk, a, ha, hdom⟩ := exists_exponent (N.centred z) hv (Set.finite_singleton G)
    (Set.singleton_subset_iff.2 (N.mem_regular_centred hG z)) 1 (β := z G)
    (by simp [hval z (by simp), Point.SameCentre.refl ht]) (θ := 2⁻¹) (by norm_num) (by norm_num)
  refine hu.absorb hXK hS fun R hR => ?_
  have hR₁ := hu.one_le hR
  refine separates_mono (hu.separates_of_root hv hR hz (B := 2 * (R ^ κ' / r) ^ N.d) (c := (c * R ^ κ)⁻¹ ^ N.d)
    (θ := 2⁻¹) hp (by positivity) (by positivity) (by positivity) (zero_add N.d) hfg
    (fun _ => hX.trans le_sup_left) (fun n => sup_le_sup_left (A.level_le_tower n) _) he ?_ (fun n => ?_)
    (fun z' => ?_) hk ?_ (hdom G (.of_mem rfl)) (by rwa [z.value_smul]) hfin hS fun z' hz' => ?_) (le_of_eq ?_)
  · filter_upwards [hrad v hv _ R hR₁ (fun i => hR _ (hu.x_mem i)) Z hZ] with n hn
    have := Level.essFiniteType (hfg n)
    refine traceBound_of_radius _ hv (r := r / R ^ κ' / p ^ n) (by positivity) ?_
      (hasRadius_restrict (N.centred z) _ hn) ?_
    · exact (div_le_self (by positivity) (one_le_pow₀ hp.le)).trans ((div_le_self hr.le (one_le_pow₀ hR₁)).trans hr₁)
    · simp only [div_pow]
      field_simp
      norm_num
  · obtain ⟨y, hy, h⟩ := hJ v hv z hz R hR n
    refine ⟨y, fun i => ⟨le_sup_right (a := Z) (hy i).1, (hy i).2⟩, ?_⟩
    rwa [← mul_pow, inv_mul_eq_div, ← inv_div, inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]
  · obtain ⟨R', h₁, h₂⟩ := exists_size v fun i => z' (N.C.x i)
    exact ⟨_, by positivity, hrad v hv _ R' h₁ h₂ Z hZ⟩
  · exact (eventually_ge_atTop n₀).mono fun n hn =>
      IntermediateField.smul_mem _ (sup_le_sup_left (A.level_mono hn) Z hn₀)
  · rw [zero_mul]
    exact ((Level.VanishesTo.of_mem_stalk (hu.isEtaleAt_of_le (hS hz') hXK he) ht ((hu.inChart (hS hz')).mem_stalk hG)).one
      (by simp [hval z' (by simp [hz']), hne z' hz'])).smul a
  · simp only [div_eq_mul_inv, inv_pow, mul_inv, inv_inv, mul_pow]
    ring

theorem Nonarch.Level.exists_tame_chart (T : Tower p F) {z₀ : Point F} (hz₀ : z₀ ∈ T.interior) :
    ∃ (U : _) (N : NoetherChart T.toPeriodMap U z₀) (m : ℕ) (u : Set F), N.IsSize m u ∧ (∀ K, T.IsEtaleOn K U) ∧
      ∀ w : Place, w.IsAway p → ∃ ℓ, IsAbove w.abs ℓ ∧ ∀ (z : Point F) R, (∀ ρ ∈ u, w.abs (z ρ) ≤ R) →
        ∀ Z : IntermediateField Qbar F, Z.FG → ∀ (hX : T.X ≤ Z), ∀ c > 1, N.Bound w.abs z hX (c * R) := by
  obtain ⟨u₀, hu₀, hz₀, hint⟩ := T.exists_domain_subset hz₀
  obtain ⟨N⟩ := nonempty_noetherChart T.toPeriodMap hu₀ hz₀
  let n := ((IntermediateField.adjoin Qbar (Set.range N.C.x)).relfinrank T.X).factorial
  obtain ⟨m, u, hsub, hu⟩ := N.exists_isSize (Set.finite_singleton (algebraMap Qbar F (n : Qbar)⁻¹))
    (Set.singleton_subset_iff.2 ((z₀.localRing T.isLinearSystem).algebraMap_mem _))
  refine ⟨_, N, m, u, hu, fun K z hz => (T.isUnramified_top (hint hz)).mono le_rfl le_top, fun w ⟨ℓ, hℓ, hne⟩ => ?_⟩
  have hv : IsAbove w.abs ℓ := ⟨ℓ.2, Place.isNonarchimedean (by simp [hℓ]), Place.abs_prime hℓ⟩
  refine ⟨ℓ, hv, fun z R hR Z hZ hX c hc => ?_⟩
  have := Level.essFiniteType hZ
  refine traceBound_of_tower T.X Z _ hv hX (N.centred_mem le_rfl z) (fun f h => ?_) ?_
  · obtain ⟨k, hk⟩ := T.proP f
    exact hne ((Nat.prime_dvd_prime_iff_eq ℓ.2 Fact.out).1 (ℓ.2.dvd_of_dvd_pow (hk ▸ h)))
  · have h := hR _ (hsub rfl)
    rw [z.value_algebraMap, map_inv₀,
      inv_le_iff_one_le_mul₀ (w.abs.pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))] at h
    simp only [coe_restrict_x]
    rw [mul_assoc, show IntermediateField.adjoin Qbar (Set.range fun i => (N.centred z).x i) = _ from
      Level.adjoin_sub N.C.x _]
    exact one_lt_mul_of_lt_of_le hc h

theorem Tower.fibreSeparation (T : Tower p F) : T.FibreSeparation := by
  intro z₀ hz₀
  obtain ⟨U, N, m, u, hu, he, hB⟩ := exists_tame_chart T hz₀
  obtain ⟨h, hint, hpos⟩ := Place.exists_integrable_pos
  refine ⟨u ^ (m + 1 + (m + 2 + (m + 1) + 1)), h + h, Level.finite_pow hu.finite _, ?_⟩
  rw [Level.domain_pow _ hu.one_mem (by omega)]
  refine ⟨hu.mem_domain, hint.add hint, fun Z hZ hX z hz w hw => ?_⟩
  obtain ⟨ℓ, hv, hB⟩ := hB w hw
  have h₁ := Real.one_lt_exp_iff.2 (hpos w)
  refine hu.absorb hX (fun z' hz' => Set.Subset.trans hz (hz'.1.stalk_eq T.isLinearSystem).subset) fun R hR => ?_
  refine separates_mono (hu.separates_fibre hv hR hz hZ hX (he Z) (hB z R hR Z hZ hX _ h₁)
    (by positivity) (inv_lt_one_of_one_lt₀ h₁)) (le_of_eq ?_)
  rw [Pi.add_apply, Real.exp_add, div_inv_eq_mul]
  ring

theorem Tower.rootSeparation (T : Tower p F) : T.RootSeparation := by
  intro z₀ hz₀
  obtain ⟨U, N, m, u, hu, he, hB⟩ := exists_tame_chart T hz₀
  obtain ⟨h, hint, hpos⟩ := Place.exists_integrable_pos
  refine ⟨u ^ (m + 2 + (m + 2 + (m + 2) + 1)), h + h, Level.finite_pow hu.finite _, ?_⟩
  rw [Level.domain_pow _ hu.one_mem (by omega)]
  refine ⟨hu.mem_domain, hint.add hint, fun K hK w hw z hz S hS hfin u' c hu' hzu' hG => ?_⟩
  obtain ⟨ℓ, hv, hB⟩ := hB w hw
  have ht := T.isLinearSystem
  have h₁ := Real.one_lt_exp_iff.2 (hpos w)
  obtain ⟨b, hb, hzb, hbu⟩ := (hu.inChart hz).exists_denominator ht hu' hzu'
  obtain ⟨k, hk, a, ha, hdom⟩ := exists_exponent (N.centred z) hv ((Set.finite_singleton b).mul hu')
    (by rintro _ ⟨_, rfl, f, hf, rfl⟩; exact N.mem_regular_centred (hbu f hf) z) (1 * c) hzb
    (θ := (Real.exp (h w))⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ h₁)
  obtain ⟨G, hGK, hGd, hGz, hGS⟩ := hG (N.d * k)
  let Z := T.X ⊔ IntermediateField.adjoin Qbar {G}
  have hX : T.X ≤ Z := le_sup_left
  have hZ : Z.FG := IntermediateField.fg_sup T.fg (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton G))
  refine hu.absorb hK hS fun R hR => ?_
  have hR₁ := hu.one_le hR
  refine separates_mono (hu.separates_of_root hv hR hz (B := Real.exp (h w) * R) (θ := (Real.exp (h w))⁻¹)
    one_lt_two (by positivity) one_pos (by positivity) (add_zero N.d) (fun _ => hZ) (fun _ => hX)
    (fun _ => sup_le hK (IntermediateField.adjoin_simple_le_iff.2 hGK)) (he K) (.of_forall fun _ => ?_)
    (fun _ => ⟨(N.centred z).x, fun i => ⟨N.centred_mem hX z i, ?_⟩, ?_⟩) (fun z' => ?_) hk (.of_forall fun _ => ?_)
    (hdom _ ((Dominated.of_mem (Set.mem_singleton b)).mul hGd)) ?_ hfin hS fun z' hz' => ?_) (le_of_eq ?_)
  · rw [pow_zero, mul_one]
    exact hB z R hR Z hZ hX _ h₁
  · exact mem_integers_of_dominated _ hv (m := 1) (.of_mem (by simp))
  · simp [show N.C.jacobian (N.centred z).x = 1 from (N.centred z).jacobian_x]
  · obtain ⟨R', h₁, h₂⟩ := exists_size w.abs fun i => z' (N.C.x i)
    obtain ⟨r, hr, κ, hrad⟩ := exists_radius N.C ℓ hZ
    exact ⟨r / R' ^ κ, by positivity, .of_forall fun n w' hw' f hf => hasRadius_mono w'.nonneg
      (hrad _ hv _ R' h₁ h₂ w' hw' f hf) (by positivity) (div_le_self (by positivity) (one_le_pow₀ one_le_two))⟩
  · exact Z.smul_mem (Z.mul_mem (hX hb.1) (le_sup_right (a := T.X) (IntermediateField.mem_adjoin_simple_self Qbar G)))
  · rwa [z.value_smul, z.value_mul (z.mem_of_value_ne_zero hzb) (z.mem_of_value_ne_zero (by simp [hGz])), hGz, mul_one]
  · rw [mul_comm b]
    exact ((Level.VanishesTo.of_mem_pow (hu.isEtaleAt_of_le (hS hz') le_top (he ⊤)) (ht.mono le_top) (hGS z' hz')).mul
      (.of_mem_stalk (hu.isEtaleAt z' (hS hz')) ht ((hu.inChart (hS hz')).mem_stalk hb))).smul a
  · rw [Pi.add_apply, Real.exp_add, mul_one, div_inv_eq_mul]
    ring

end MainClauses.AnabelianReciprocity.Forms.Transfer
