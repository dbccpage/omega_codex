import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles

private theorem padicUnit_eq_one_of_finOrder_of_toZModPow_two {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (h : IsOfFinOrder u) (h2 : PadicInt.toZModPow 2 (u : ℤ_[p]) = 1) : u = 1 := by
  by_contra hu
  obtain ⟨q, hq, n, hn⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 hu)
  have hpos := h.orderOf_pos
  have hn0 : n ≠ 0 := by rintro rfl; omega
  have h1 : u ^ n ≠ 1 := pow_ne_one_of_lt_orderOf hn0 (by have := hq.one_lt; have := Nat.pos_of_ne_zero hn0; nlinarith)
  have h3 : ((u : ℤ_[p]) ^ n) ^ q = 1 := by
    rw [← pow_mul, mul_comm, ← hn, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have h4 := geom_sum_mul ((u : ℤ_[p]) ^ n) q
  rw [h3, sub_self, mul_eq_zero, sub_eq_zero] at h4
  have h5 := h4.resolve_right fun e => h1 (Units.ext (by simpa using e))
  have h6 := congrArg (PadicInt.toZModPow 2) h5
  simp only [map_sum, map_pow, h2, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h6
  rw [ZMod.natCast_eq_zero_iff] at h6
  have hp := (Fact.out : p.Prime)
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hq.prime.squarefree p (by rwa [← pow_two])))

open Classical in
private theorem isLocallyConstant_dite_clopen_sum {X A R : Type} [TopologicalSpace X] [TopologicalSpace A] [Fintype A] [AddCommGroup R] (S : Set X) (hS : IsClopen S)
    (φ : S × A → R) (hφ : IsLocallyConstant φ) : IsLocallyConstant fun t : X => if h : t ∈ S then ∑ a, φ (⟨t, h⟩, a) else 0 := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  by_cases ht : t ∈ S
  · have h1 : ∀ a, ∀ᶠ y : S in nhds ⟨t, ht⟩, φ (y, a) = φ (⟨t, ht⟩, a) := fun a =>
      (hφ.comp_continuous (f := fun y : S => (y, a)) (by fun_prop)).eventually_eq _
    have h2 := hS.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t, ht⟩
    change _ = nhds t at h2
    rw [← h2, Filter.eventually_map]
    filter_upwards [Filter.eventually_all.2 h1] with y hy
    rw [dif_pos y.2, dif_pos ht]
    exact Finset.sum_congr rfl fun a _ => hy a
  · filter_upwards [hS.compl.isOpen.mem_nhds ht] with y hy
    rw [dif_neg hy, dif_neg ht]

theorem wb_of_lv_w0 : ProfiniteActionLemma2 → W0 → ProfiniteActionLemma4 := by
  intro hL hW p _ G X _ _ _ _ _ _ _ _ _ χ W J w₀ e m Z hA _ hZ hfix hm hJ h0 x₀ k₀ φ₀ hφ₀
  classical
  obtain ⟨Y, _, _, π, hπ, -, he, hf⟩ := hL G X _ φ₀ φ₀.isLocallyConstant
  let S : SubMulAction G X :=
    { carrier := π ⁻¹' (π '' Z)ᶜ
      smul_mem' := fun x t ht hx => by
        obtain ⟨z, hz, hx⟩ := hx
        exact ht ⟨x⁻¹ • z, hZ _ _ hz, by rw [he, hx, he, inv_smul_smul]⟩ }
  have hS : IsClopen (S : Set X) := ⟨⟨hπ (π '' Z)ᶜᶜ⟩, hπ (π '' Z)ᶜ⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isClosed.isCompact
  have : ContinuousSMul G S := ⟨Continuous.subtype_mk (f := fun z : G × S => z.1 • (z.2 : X)) (by fun_prop) _⟩
  let c : G →* (ZMod (p ^ 2))ˣ := (Units.map (PadicInt.toZModPow 2).toMonoidHom).comp χ
  have hc : IsLocallyConstant c :=
    IsLocallyConstant.desc _ Units.val ((isLocallyConstant_toZModPow₉ 2).comp_continuous (Units.continuous_val.comp hA.1)) Units.val_injective
  have hU : IsOpen (c.ker : Set G) := hc.isOpen_fiber 1
  have : DiscreteTopology (G ⧸ c.ker) := QuotientGroup.discreteTopology hU
  have : Finite (G ⧸ c.ker) := finite_of_compact_of_discrete
  have : Fintype (G ⧸ c.ker) := Fintype.ofFinite _
  let T : ∀ k, LocallyConstant (S × (G ⧸ c.ker)) (ZMod (p ^ k)) → LocallyConstant X (ZMod (p ^ k)) := fun k φ =>
    ⟨_, isLocallyConstant_dite_clopen_sum (S : Set X) hS φ φ.isLocallyConstant⟩
  have T1 : ∀ k φ t (h : t ∈ S), T k φ t = ∑ a, φ (⟨t, h⟩, a) := fun k φ t h => dif_pos h
  have T0 : ∀ k φ t, t ∉ S → T k φ t = 0 := fun k φ t h => dif_neg h
  have TM : ∀ a : TestFunctionFunctional p X, IsPadicMeasure₂ a → IsPadicMeasure₂ fun k φ => a k (T k φ) := by
    intro a ha
    refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ha.2 k k' θ _ _ fun t => ?_⟩
    · rw [← ha.1]
      refine congrArg (a k) (LocallyConstant.ext fun t => ?_)
      by_cases ht : t ∈ S
      · simp only [LocallyConstant.add_apply, T1 _ _ t ht, Finset.sum_add_distrib]
      · simp only [LocallyConstant.add_apply, T0 _ _ t ht, add_zero]
    · by_cases ht : t ∈ S
      · simp only [T1 _ _ t ht, h, map_sum]
      · simp only [T0 _ _ t ht, map_zero]
  have TV : ∀ k (b : ℤ_[p]) (x : G) φ ψ, IsScaledPullback b (x • ·) φ ψ → IsScaledPullback b (x • ·) (T k φ) (T k ψ) := by
    intro k b x φ ψ h t
    by_cases ht : t ∈ S
    · rw [T1 _ _ t ht, T1 _ _ _ (S.smul_mem x ht), Finset.mul_sum]
      exact Fintype.sum_equiv (MulAction.toPerm x) _ _ fun a => h (⟨t, ht⟩, a)
    · have : x • t ∉ S := fun h' => ht (by simpa using S.smul_mem x⁻¹ h')
      rw [T0 _ _ t ht, T0 _ _ _ this, mul_zero]
  have key := hW p G (S × (G ⧸ c.ker)) χ W J w₀ e (fun x k φ => m x k (T k φ)) hA
    (by
      rintro x ⟨t, a⟩ h
      have h1 : x • (t : X) = t := congrArg (fun z : S × (G ⧸ c.ker) => (z.1 : X)) h
      have h2 : x • a = a := congrArg Prod.snd h
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      have h3 : (x * g)⁻¹ * g ∈ c.ker := QuotientGroup.eq.1 h2
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, mul_eq_right] at h3
      exact padicUnit_eq_one_of_finOrder_of_toZModPow_two _ (hfix x t (fun hz => t.2 ⟨t, hz, rfl⟩) h1) (congrArg Units.val h3))
    ⟨fun x => TM _ (hm.1 x), fun k φ => hm.2.1 k _, fun x y k φ ψ h => hm.2.2 x y k _ _ (TV k _ x φ ψ h)⟩
    (fun w => by
      obtain ⟨a, ha, h⟩ := hJ w
      exact ⟨_, TM a ha, fun x hx k φ ψ h' => h x hx k _ _ (TV k _ x φ ψ h')⟩)
    (fun x hx k φ => h0 x hx k _)
  have hl : IsLocallyConstant fun z : S × (G ⧸ c.ker) => if z.2 = 1 then φ₀ z.1 else 0 :=
    ((IsLocallyConstant.of_discrete id).comp_continuous continuous_snd).comp₂
      (φ₀.isLocallyConstant.comp_continuous (f := fun z : S × (G ⧸ c.ker) => (z.1 : X)) (by fun_prop)) fun a r => if a = 1 then r else 0
  have := key x₀ k₀ ⟨_, hl⟩
  rw [← this]
  refine congrArg (m x₀ k₀) (LocallyConstant.ext fun t => ?_)
  by_cases ht : t ∈ S
  · rw [T1 _ _ t ht]
    simp
  · rw [T0 _ _ t ht]
    obtain ⟨z, hz, h⟩ : π t ∈ π '' Z := not_not.1 ht
    exact (hf _ _ h).symm.trans (hφ₀ z hz)
end ProPGrothendieck.CuspidalExtension
