import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField

theorem lev_rel {P : Type} [CommGroup P] {h : ℕ} (a b : Fin h → P) : rel a b = 1 := by
  unfold rel
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  simp

variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {h : ℕ}

theorem lev_quo (z : Ix h → O) (hz : IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)) : ∃ t : O →* Multiplicative (Ix h → ZMod p), IsLocallyConstant t ∧ Function.Surjective t ∧
    (∀ i, t (z i) = .ofAdd (Pi.single i 1)) ∧ (∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → ∀ q, (φ q).toAdd = (t q).toAdd ⬝ᵥ fun i => (φ (z i)).toAdd) ∧
    ∀ q, t q = 1 ↔ ∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1 := by
  have hp : p.Prime := Fact.out
  have P1 : IsPGroup p (Multiplicative (Ix h → ZMod p)) := IsPGroup.of_card (n := Fintype.card (Ix h)) (by simp [Nat.card_pi])
  have P2 : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := hz.2.2 _ P1 (fun i => .ofAdd (Pi.single (.inl i) 1)) (fun i => .ofAdd (Pi.single (.inr i) 1)) (lev_rel _ _)
  have t4 : ∀ i, t (z i) = .ofAdd (Pi.single i 1) := by
    rintro (i | i)
    · exact congrFun t2 i
    · exact congrFun t3 i
  let s : (Ix h → ZMod p) → Multiplicative (Ix h → ZMod p) →* Multiplicative (ZMod p) := fun w =>
    MonoidHom.mk' (fun v => .ofAdd (v.toAdd ⬝ᵥ w)) fun a b => by simp [add_dotProduct]
  have t5 : ∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → ∀ q, (φ q).toAdd = (t q).toAdd ⬝ᵥ fun i => (φ (z i)).toAdd := fun φ hφ q => by
    have := (hz.2.2 _ P2 (φ ∘ z ∘ .inl) (φ ∘ z ∘ .inr) (lev_rel _ _)).unique ⟨hφ, rfl, rfl⟩
      (y₂ := (s fun i => (φ (z i)).toAdd).comp t) ⟨t1.comp (s _), funext fun i => by simp [s, t4], funext fun i => by simp [s, t4]⟩
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this q)
  refine ⟨t, t1, fun v => ?_, t4, t5, fun q => ⟨fun e φ hφ => ?_, fun e => ?_⟩⟩
  · have : v = ∏ i, t (z i) ^ (v.toAdd i).val := by
      apply Multiplicative.toAdd.injective
      funext j
      simp [t4, toAdd_prod, Finset.sum_apply, Pi.single_apply, -Fintype.sum_sum_type, -Fintype.prod_sum_type, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    have m : v ∈ t.range := this ▸ prod_mem fun i _ => pow_mem (MonoidHom.mem_range.2 ⟨_, rfl⟩) _
    exact m
  · apply Multiplicative.toAdd.injective
    rw [t5 φ hφ, e]; simp
  · apply Multiplicative.toAdd.injective
    funext j
    have := e ((s (Pi.single j 1)).comp t) (t1.comp (s _))
    simpa [s] using this

theorem lev_idx (z : Ix h → O) (hz : IsProPSurfaceGroup p (z ∘ .inl) (z ∘ .inr)) (K : Subgroup O)
    (hK : ∀ q, q ∈ K ↔ ∀ φ : O →* Multiplicative (ZMod p), IsLocallyConstant φ → φ q = 1) : IsOpen (K : Set O) ∧ K.index = p ^ (2 * h) := by
  obtain ⟨t, t1, t2, -, -, t3⟩ := lev_quo z hz
  obtain rfl : K = t.ker := Subgroup.ext fun q => (hK q).trans (t3 q).symm
  refine ⟨t1.isOpen_fiber 1, ?_⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 t2]
  simp [Nat.card_pi, two_mul]

theorem lev_chr {P : Type} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) : ∃ (φ : P →* Multiplicative (ZMod p)) (x : P), φ x ≠ 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, n0, hn⟩ := hP.nontrivial_iff_card.1 inferInstance
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p (G := P) (n := n) (hn ▸ pow_dvd_pow _ n.le_succ)
  have i : K.index = p := by
    have := K.card_mul_index
    rw [hK, hn, pow_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  haveI : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [i, hn, hp.pow_minFac n.succ_ne_zero])
  let e : (P ⧸ K) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq i (by simp)
  obtain ⟨y, hy⟩ := exists_ne (1 : Multiplicative (ZMod p))
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective K (e.symm y)
  exact ⟨e.toMonoidHom.comp (QuotientGroup.mk' K), x, by rw [MonoidHom.comp_apply, hx]; simpa using hy⟩
end ProPGrothendieck.SurfaceActionLimitTower.J
