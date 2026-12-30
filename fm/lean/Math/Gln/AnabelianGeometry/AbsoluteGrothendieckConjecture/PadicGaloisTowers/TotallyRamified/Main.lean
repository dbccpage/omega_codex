import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.TotallyRamified.Approximation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheoremInstance.GaloisHypotheses

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

theorem valueGroup_cyclic_of_finite_extension (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    {π : ℂ_[p]} (hπK : π ∈ completedMaxUnramified p) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hdisc : ∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖π‖ ^ m) :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∀ a ∈ E, a ≠ 0 → ∃ j : ℤ, ‖a‖ = ‖vp‖ ^ j) ∧
      ∃ D : ℕ, ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ D := by
  have hn0 : 0 < Module.finrank (completedMaxUnramified p) E := Module.finrank_pos
  have hval : ∀ a ∈ E, a ≠ 0 → ∃ m : ℤ, ‖a‖ ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ m := by
    intro a ha ha0
    obtain ⟨x, hxK, hx0, hx⟩ := normPowFinrankMemValueGroup_holds E inferInstance a ha ha0
    obtain ⟨m, hm⟩ := hdisc x hxK hx0
    exact ⟨m, hx.trans hm⟩
  have hπE : π ∈ E := E.algebraMap_mem (⟨π, hπK⟩ : completedMaxUnramified p)
  have hex : ∃ d : ℕ, ∃ a ∈ E, a ≠ 0 ∧
      ‖a‖ ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ (d + 1) :=
    ⟨Module.finrank (completedMaxUnramified p) E - 1, π, hπE, norm_pos_iff.1 hπ0, by
      rw [Nat.sub_add_cancel hn0]⟩
  classical
  obtain ⟨vp, hvpE, hvp0, hvpn⟩ := Nat.find_spec hex
  have hmin : ∀ d < Nat.find hex, ¬ ∃ a ∈ E, a ≠ 0 ∧
      ‖a‖ ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ (d + 1) := fun d hd => Nat.find_min hex hd
  have hs0 : 0 < ‖vp‖ := norm_pos_iff.2 hvp0
  have hs1 : ‖vp‖ < 1 := by
    have : ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E < 1 := by
      rw [hvpn]; exact pow_lt_one₀ hπ0.le hπ1 (Nat.succ_ne_zero _)
    exact (pow_lt_one_iff_of_nonneg hs0.le hn0.ne').1 this
  refine ⟨vp, hvpE, hs0, hs1, ?_, Nat.find hex + 1, hvpn⟩
  intro a ha ha0
  obtain ⟨m, hm⟩ := hval a ha ha0
  set D : ℤ := ((Nat.find hex + 1 : ℕ) : ℤ) with hDdef
  have hD : 0 < D := by omega
  have key : ∀ k : ℤ, (‖vp‖ ^ k) ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ (D * k) := by
    intro k
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hvpn, ← zpow_natCast,
      ← zpow_mul]
  have hπ0' : ‖π‖ ≠ 0 := hπ0.ne'
  have hb : a * vp ^ (-(m / D)) ∈ E := mul_mem ha (zpow_mem hvpE _)
  have hb0 : a * vp ^ (-(m / D)) ≠ 0 := mul_ne_zero ha0 (zpow_ne_zero _ hvp0)
  have hbn : ‖a * vp ^ (-(m / D))‖ ^ Module.finrank (completedMaxUnramified p) E = ‖π‖ ^ (m % D) := by
    rw [norm_mul, norm_zpow, mul_pow, hm, key, ← zpow_add₀ hπ0', Int.emod_def]
    congr 1; ring
  have hr0 : 0 ≤ m % D := Int.emod_nonneg _ hD.ne'
  have hrD : m % D < D := Int.emod_lt_of_pos _ hD
  have hr : m % D = 0 := by
    by_contra hne
    refine hmin ((m % D).toNat - 1) (by omega) ⟨_, hb, hb0, ?_⟩
    rw [hbn, ← zpow_natCast]
    congr 1; omega
  have hmD : m = D * (m / D) := by
    have := Int.emod_def m D; rw [hr] at this; linarith
  refine ⟨m / D, ?_⟩
  refine (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg hs0.le _) hn0.ne').1 ?_
  rw [hm, key, ← hmD]

theorem exists_mem_span_pow_norm_sub_le (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    {π vp : ℂ_[p]} (hπK : π ∈ completedMaxUnramified p) (hvpE : vp ∈ E) (hs0 : 0 < ‖vp‖) (hs1 : ‖vp‖ < 1)
    (G : ∀ a ∈ E, a ≠ 0 → ∃ j : ℤ, ‖a‖ = ‖vp‖ ^ j) (e : ℕ) (he0 : 0 < e)
    (he : ‖vp‖ ^ e = ‖π‖) :
    ∀ w ∈ E, w ≠ 0 → ∃ u ∈ Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)),
      ‖w - u‖ ≤ ‖vp‖ * ‖w‖ := by
  intro w hw hw0
  obtain ⟨j, hj⟩ := G w hw hw0
  obtain ⟨k, i, hi0, hie, hjki⟩ : ∃ k i : ℤ, 0 ≤ i ∧ i < e ∧ j = e * k + i :=
    ⟨j / e, j % e, Int.emod_nonneg _ (by exact_mod_cast he0.ne'),
      Int.emod_lt_of_pos _ (by exact_mod_cast he0), by rw [Int.emod_def]; ring⟩
  have hπE : π ∈ E := E.algebraMap_mem (⟨π, hπK⟩ : completedMaxUnramified p)
  have hyE : π ^ k * vp ^ i.toNat ∈ E := mul_mem (zpow_mem hπE k) (pow_mem hvpE _)
  have hy : ‖π ^ k * vp ^ i.toNat‖ = ‖w‖ := by
    rw [norm_mul, norm_zpow, norm_pow, ← he, hj, hjki, zpow_add₀ hs0.ne', zpow_mul, zpow_natCast,
      ← zpow_natCast ‖vp‖ i.toNat, Int.toNat_of_nonneg hi0]
  have hw0' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hy0 : π ^ k * vp ^ i.toNat ≠ 0 := norm_pos_iff.1 (hy ▸ hw0')
  have ht : w / (π ^ k * vp ^ i.toNat) ∈ E := div_mem hw hyE
  have ht1 : ‖w / (π ^ k * vp ^ i.toNat)‖ ≤ 1 := by
    rw [norm_div, hy, div_self hw0'.ne']
  obtain ⟨x, hxK, hx⟩ := residueFieldApproximation_holds E inferInstance _ ht ht1
  have hxE : x ∈ E := E.algebraMap_mem (⟨x, hxK⟩ : completedMaxUnramified p)
  refine ⟨x * (π ^ k * vp ^ i.toNat), ?_, ?_⟩
  · have hc : x * π ^ k ∈ completedMaxUnramified p := mul_mem hxK (zpow_mem hπK k)
    have e1 : x * (π ^ k * vp ^ i.toNat) = (⟨x * π ^ k, hc⟩ : completedMaxUnramified p) •
        (fun l : Fin e => vp ^ (l : ℕ)) ⟨i.toNat, by omega⟩ := by
      show x * (π ^ k * vp ^ i.toNat) = (x * π ^ k) * vp ^ i.toNat
      ring
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · have hdiff : w - x * (π ^ k * vp ^ i.toNat) =
        (π ^ k * vp ^ i.toNat) * (w / (π ^ k * vp ^ i.toNat) - x) := by
      have : (π ^ k * vp ^ i.toNat) * (w / (π ^ k * vp ^ i.toNat)) = w := by
        calc (π ^ k * vp ^ i.toNat) * (w / (π ^ k * vp ^ i.toNat))
            = w * ((π ^ k * vp ^ i.toNat) / (π ^ k * vp ^ i.toNat)) := by ring
          _ = w := by rw [div_self hy0, mul_one]
      rw [mul_sub, this, mul_comm]
    have hlt : ‖w - x * (π ^ k * vp ^ i.toNat)‖ < ‖w‖ := by
      rw [hdiff, norm_mul, hy]
      calc ‖w‖ * ‖w / (π ^ k * vp ^ i.toNat) - x‖ < ‖w‖ * 1 := mul_lt_mul_of_pos_left hx hw0'
        _ = ‖w‖ := mul_one _
    by_cases h0 : w - x * (π ^ k * vp ^ i.toNat) = 0
    · rw [h0, norm_zero]; positivity
    · have hmem : w - x * (π ^ k * vp ^ i.toNat) ∈ E := sub_mem hw (mul_mem hxE hyE)
      obtain ⟨j', hj'⟩ := G _ hmem h0
      rw [hj', hj] at hlt
      rw [hj', hj, ← zpow_one_add₀ hs0.ne']
      have hjj : j < j' := (zpow_lt_zpow_iff_right_of_lt_one₀ hs0 hs1).1 hlt
      exact zpow_le_zpow_right_of_le_one₀ hs0 hs1.le (by omega)

theorem mem_span_pow_uniformizer (E : IntermediateField (completedMaxUnramified p) ℂ_[p]) [FiniteDimensional (completedMaxUnramified p) E]
    {π vp : ℂ_[p]} (hπK : π ∈ completedMaxUnramified p) (hvpE : vp ∈ E) (hs0 : 0 < ‖vp‖) (hs1 : ‖vp‖ < 1)
    (G : ∀ a ∈ E, a ≠ 0 → ∃ j : ℤ, ‖a‖ = ‖vp‖ ^ j) (e : ℕ) (he0 : 0 < e)
    (he : ‖vp‖ ^ e = ‖π‖) :
    ∀ z ∈ E, z ∈ Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)) := by
  let : NontriviallyNormedField (completedMaxUnramified p) :=
    AbsoluteGrothendieck.LeafBundles.TraceDecomposition.subfieldNontriviallyNormedField₂ (completedMaxUnramified p) _ inv_prime_mem_and_one_lt_norm.1 inv_prime_mem_and_one_lt_norm.2
  have : CompleteSpace (completedMaxUnramified p) := AbsoluteGrothendieck.LeafBundles.TraceDecomposition.completeSpace_subfield_of_isClosed _ (completedMaxUnramified_closed p)
  have : FiniteDimensional (completedMaxUnramified p)
      (Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hVc : IsClosed ((Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)) :
      Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]) :=
    Submodule.closed_of_finiteDimensional _
  have hVE : ∀ v ∈ Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)), v ∈ E :=
    fun v hv => (Submodule.span_le (p := Subalgebra.toSubmodule E.toSubalgebra)).2
      (by rintro _ ⟨i, rfl⟩; exact pow_mem hvpE _) hv
  intro z hz
  by_contra hzV
  have hne : ((Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)) :
      Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]).Nonempty := ⟨0, Submodule.zero_mem _⟩
  have hd := (hVc.notMem_iff_infDist_pos hne).1 hzV
  have hlt : Metric.infDist z ((Submodule.span (completedMaxUnramified p)
      (Set.range fun i : Fin e => vp ^ (i : ℕ)) : Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]) <
      Metric.infDist z ((Submodule.span (completedMaxUnramified p)
      (Set.range fun i : Fin e => vp ^ (i : ℕ)) : Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]) /
        ‖vp‖ := by
    rw [lt_div_iff₀ hs0]; nlinarith
  obtain ⟨v, hv, hzv⟩ := (Metric.infDist_lt_iff hne).1 hlt
  have hw : z - v ∈ E := sub_mem hz (hVE v hv)
  have hw0 : z - v ≠ 0 := fun h => hzV (by rwa [sub_eq_zero.1 h])
  obtain ⟨u, hu, hwu⟩ := exists_mem_span_pow_norm_sub_le E hπK hvpE hs0 hs1 G e he0 he (z - v) hw hw0
  have h1 : dist z (v + u) < Metric.infDist z ((Submodule.span (completedMaxUnramified p)
      (Set.range fun i : Fin e => vp ^ (i : ℕ)) : Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]) := by
    rw [dist_eq_norm, show z - (v + u) = z - v - u by ring]
    refine hwu.trans_lt ?_
    rw [← dist_eq_norm]
    calc ‖vp‖ * dist z v < ‖vp‖ * (Metric.infDist z ((Submodule.span (completedMaxUnramified p)
        (Set.range fun i : Fin e => vp ^ (i : ℕ)) : Submodule (completedMaxUnramified p) ℂ_[p]) : Set ℂ_[p]) /
          ‖vp‖) := mul_lt_mul_of_pos_left hzv hs0
      _ = _ := by field_simp
  exact absurd (Metric.infDist_le_dist_of_mem (Submodule.add_mem _ hv hu)) (not_le.2 h1)

theorem finite_extension_totally_ramified (p : ℕ) [Fact p.Prime] (hR : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.integralSpanReduction p) :
    ∀ E : IntermediateField (completedMaxUnramified p) ℂ_[p], FiniteDimensional (completedMaxUnramified p) E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ completedMaxUnramified p, ‖π‖ = ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E) ∧
      (∀ x ∈ completedMaxUnramified p, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (completedMaxUnramified p) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (completedMaxUnramified p) E) → ℂ_[p], (∀ i, a i ∈ completedMaxUnramified p) ∧
        z = ∑ i, a i * vp ^ (i : ℕ)) := by
  intro E hE
  obtain ⟨π, hπK, hπ0, hπ1, hdisc⟩ := discrete_of (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ hR)
  obtain ⟨vp, hvpE, hs0, hs1, G, D, hD⟩ := valueGroup_cyclic_of_finite_extension E hπK hπ0 hπ1 hdisc
  have hn0 : 0 < Module.finrank (completedMaxUnramified p) E := Module.finrank_pos
  have hπE : π ∈ E := E.algebraMap_mem (⟨π, hπK⟩ : completedMaxUnramified p)
  obtain ⟨j0, hj0⟩ := G π hπE (norm_pos_iff.1 hπ0)
  have hj0pos : 0 < j0 := by
    by_contra h
    rw [not_lt] at h
    have : 1 ≤ ‖vp‖ ^ j0 := one_le_zpow_of_nonpos₀ hs0 hs1.le h
    linarith
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, j0 = e := ⟨j0.toNat, (Int.toNat_of_nonneg hj0pos.le).symm⟩
  have he : ‖vp‖ ^ e = ‖π‖ := by rw [hj0, zpow_natCast]
  have he0 : 0 < e := by exact_mod_cast hj0pos
  have hsp := mem_span_pow_uniformizer E hπK hvpE hs0 hs1 G e he0 he
  have hne : Module.finrank (completedMaxUnramified p) E ≤ e := by
    have : FiniteDimensional (completedMaxUnramified p)
        (Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ))) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range _)
    let f : E →ₗ[completedMaxUnramified p] Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ)) :=
      LinearMap.codRestrict _ (IsScalarTower.toAlgHom (completedMaxUnramified p) E ℂ_[p]).toLinearMap
        (fun y => hsp y y.2)
    have hf : Function.Injective f := by
      intro a b h
      have h2 := congrArg Subtype.val h
      exact Subtype.val_injective h2
    calc Module.finrank (completedMaxUnramified p) E ≤ Module.finrank (completedMaxUnramified p)
          (Submodule.span (completedMaxUnramified p) (Set.range fun i : Fin e => vp ^ (i : ℕ))) :=
          LinearMap.finrank_le_finrank_of_injective hf
      _ ≤ e := by
          have := finrank_range_le_card (R := completedMaxUnramified p) (fun i : Fin e => vp ^ (i : ℕ))
          rw [Fintype.card_fin] at this
          exact this
  have hen : Module.finrank (completedMaxUnramified p) E = e * D := by
    have h1 : ‖vp‖ ^ Module.finrank (completedMaxUnramified p) E = ‖vp‖ ^ (e * D) := by rw [hD, ← he, pow_mul]
    exact pow_right_injective₀ hs0 hs1.ne h1
  have heq : e = Module.finrank (completedMaxUnramified p) E := by
    rcases Nat.eq_zero_or_pos D with h | h
    · rw [h, mul_zero] at hen; omega
    · have : e ≤ e * D := Nat.le_mul_of_pos_right e h
      omega
  subst heq
  refine ⟨vp, hvpE, hs0, hs1, ⟨π, hπK, he.symm⟩, fun x hx hx0 => ?_, fun z hz => ?_⟩
  · obtain ⟨k, hk⟩ := hdisc x hx hx0
    exact ⟨k, by rw [hk, ← he, zpow_mul, zpow_natCast]⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (completedMaxUnramified p)).1 (hsp z hz)
    exact ⟨fun i => (c i : ℂ_[p]), fun i => (c i).2, hc.symm⟩

end AbsoluteGrothendieck.PadicGaloisTowers.TotallyRamified₂
