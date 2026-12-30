import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

private theorem padicUnit_eq_one_of_isOfFinOrder_of_toZModPow_two {p : ℕ} [Fact p.Prime] (u : ℤ_[p]ˣ) (h : IsOfFinOrder u) (h2 : PadicInt.toZModPow 2 (u : ℤ_[p]) = 1) : u = 1 := by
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

private theorem isLocallyConstant_extend_clopen_sum {X A R : Type} [TopologicalSpace X] [TopologicalSpace A] [Fintype A] [AddCommGroup R] (S : Set X) (hS : IsClopen S)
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

variable {G X : Type} [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X]
variable (X) in
theorem exists_equivariant_orbit_quotientMap (N : Subgroup G) (hn : N.Normal) (hc : IsClosed (N : Set G)) : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
    (_ : TotallyDisconnectedSpace Y) (_ : MulAction G Y) (_ : ContinuousSMul G Y) (q : X → Y), Topology.IsQuotientMap q ∧ (∀ (x : G) t, q (x • t) = x • q t) ∧
      ∀ s t, q s = q t ↔ ∃ x : N, x.1 • t = s := by
  let Y := MulAction.orbitRel.Quotient N X
  let q : X → Y := Quotient.mk _
  have hq : IsOpenQuotientMap q := MulAction.isOpenQuotientMap_quotientMk
  have : TotallySeparatedSpace Y := totallySeparatedSpace_iff_exists_isClopen.2 (by
    rintro ⟨s⟩ ⟨t⟩ h
    obtain ⟨Q, hQ⟩ := gr_sep hc.isCompact (fun x => x • t) (fun _ => s) (by fun_prop) continuous_const fun x hx e => h (Quotient.sound ⟨⟨x, hx⟩, e⟩)
    obtain ⟨L, _, _, π, p1, -, p3, p4⟩ := profiniteActionLemma2_holds G X _ _ Q.proj_isLocallyConstant
    let V : Set L := {y | ∃ x ∈ N, x • y = π s}
    have e : q ⁻¹' (q '' (π ⁻¹' V)) = π ⁻¹' V := Set.Subset.antisymm (by
      rintro a ⟨b, ⟨x, hx, h1⟩, h2⟩
      obtain ⟨y, rfl⟩ := Quotient.exact h2
      exact ⟨x * y, mul_mem hx y.2, by rw [mul_smul, ← p3]; exact h1⟩) (Set.subset_preimage_image _ _)
    refine ⟨q '' (π ⁻¹' V), hq.isQuotientMap.isClopen_preimage.1 (e.symm ▸ ⟨⟨p1 Vᶜ⟩, p1 V⟩), ⟨s, ⟨1, one_mem _, one_smul _ _⟩, rfl⟩, fun o => ?_⟩
    obtain ⟨x, hx, h1⟩ := e.le o
    exact hQ x hx (p4 _ _ ((p3 _ _).trans h1)))
  let A : MulAction G Y :=
    { smul := fun x => Quotient.map (x • ·) (by
        rintro _ t ⟨y, rfl⟩
        exact ⟨⟨_, hn.conj_mem _ y.2 x⟩, by simp [mul_smul, Subgroup.smul_def]⟩)
      one_smul := by rintro ⟨t⟩; exact congrArg q (one_smul _ t)
      mul_smul := by rintro x y ⟨t⟩; exact congrArg q (mul_smul x y t) }
  exact ⟨Y, _, Quotient.compactSpace, inferInstance, inferInstance, A, ⟨(IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff.1 (hq.continuous.comp continuous_smul)⟩,
    q, hq.isQuotientMap, fun _ _ => rfl, fun s t => Quotient.eq⟩

theorem exists_equivariant_transfer_to_quotient {p : ℕ} [Fact p.Prime] (χ : G →* ℤ_[p]ˣ) (hχ : Continuous χ) (N : Subgroup G) (hn : N.Normal) (hN : IsClosed (N : Set G)) (hk : N ≤ χ.ker)
    (Z : Set X) (hZ : ∀ (x : G), ∀ t ∈ Z, x • t ∈ Z) (hfix : ∀ (x : G) (t : X), t ∉ Z → x • t = t → IsOfFinOrder (χ x))
    {k₀ : ℕ} (φ₁ : LocallyConstant X (ZMod (p ^ k₀))) (h1 : IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z φ₁) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (_ : TotallyDisconnectedSpace Y) (_ : MulAction G Y) (_ : ContinuousSMul G Y)
      (T : ∀ k, LocallyConstant Y (ZMod (p ^ k)) → LocallyConstant X (ZMod (p ^ k))), (∀ (x : G) (t : Y), x • t = t → χ x = 1) ∧
      (∀ k φ, IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z (T k φ)) ∧ (∀ a, IsMeasureOnAdaptedFunctions (fun x : N => (x.1 • ·)) Z a → IsPadicMeasure₂ fun k φ => a k (T k φ)) ∧
      (∀ k (b : ℤ_[p]) (x : G) φ ψ, IsScaledPullback b (x • ·) φ ψ → IsScaledPullback b (x • ·) (T k φ) (T k ψ)) ∧ ∃ φ, T k₀ φ = φ₁ := by
  obtain ⟨X', _, _, _, _, _, _, q, q1, q2, q3⟩ := exists_equivariant_orbit_quotientMap X N hn hN
  choose s hs using q1.surjective
  have e0 : ∀ t, φ₁ (s (q t)) = φ₁ t := fun t => by
    obtain ⟨x, hx⟩ := (q3 _ _).1 (hs (q t))
    rw [← hx]; exact h1.1 x t
  let φ₀ : LocallyConstant X' (ZMod (p ^ k₀)) := ⟨φ₁ ∘ s, fun V => q1.isOpen_preimage.1 (by convert φ₁.2 V using 1; ext t; simp [e0])⟩
  obtain ⟨Y, _, _, π, hπ, -, he, hf⟩ := profiniteActionLemma2_holds G X' _ φ₀ φ₀.isLocallyConstant
  let S : SubMulAction G X' :=
    { carrier := π ⁻¹' (π ∘ q '' Z)ᶜ
      smul_mem' := fun x t ht hx => by
        obtain ⟨z, hz, hx⟩ := hx
        exact ht ⟨x⁻¹ • z, hZ _ _ hz, by rw [Function.comp_apply] at hx ⊢; rw [q2, he, hx, he, inv_smul_smul]⟩ }
  have hS : IsClopen (S : Set X') := ⟨⟨hπ (π ∘ q '' Z)ᶜᶜ⟩, hπ (π ∘ q '' Z)ᶜ⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isClosed.isCompact
  have : ContinuousSMul G S := ⟨Continuous.subtype_mk (f := fun z : G × S => z.1 • (z.2 : X')) (by fun_prop) _⟩
  let c : G →* (ZMod (p ^ 2))ˣ := (Units.map (PadicInt.toZModPow 2).toMonoidHom).comp χ
  have hc : IsLocallyConstant c :=
    IsLocallyConstant.desc _ Units.val ((isLocallyConstant_toZModPow₉ 2).comp_continuous (Units.continuous_val.comp hχ)) Units.val_injective
  have hU : IsOpen (c.ker : Set G) := hc.isOpen_fiber 1
  have : DiscreteTopology (G ⧸ c.ker) := QuotientGroup.discreteTopology hU
  have : Finite (G ⧸ c.ker) := finite_of_compact_of_discrete
  have : Fintype (G ⧸ c.ker) := Fintype.ofFinite _
  let T : ∀ k, LocallyConstant (S × (G ⧸ c.ker)) (ZMod (p ^ k)) → LocallyConstant X (ZMod (p ^ k)) := fun k φ =>
    ⟨_, (isLocallyConstant_extend_clopen_sum (S : Set X') hS φ φ.isLocallyConstant).comp_continuous q1.continuous⟩
  have T1 : ∀ k φ t (h : q t ∈ S), T k φ t = ∑ a, φ (⟨q t, h⟩, a) := fun k φ t h => dif_pos h
  have T0 : ∀ k φ t, q t ∉ S → T k φ t = 0 := fun k φ t h => dif_neg h
  have TO : ∀ k φ, IsInvariantVanishingOn (fun x : N => (x.1 • ·)) Z (T k φ) := fun k φ =>
    ⟨fun x t => congrArg (fun t : X' => if h : t ∈ (S : Set X') then ∑ a, φ (⟨t, h⟩, a) else 0) ((q3 _ _).2 ⟨x, rfl⟩), fun t ht => T0 _ _ _ fun o => o ⟨t, ht, rfl⟩⟩
  have hl : IsLocallyConstant fun z : S × (G ⧸ c.ker) => if z.2 = 1 then φ₀ z.1 else 0 :=
    ((IsLocallyConstant.of_discrete id).comp_continuous continuous_snd).comp₂
      (φ₀.isLocallyConstant.comp_continuous (f := fun z : S × (G ⧸ c.ker) => (z.1 : X')) (by fun_prop)) fun a r => if a = 1 then r else 0
  refine ⟨S × (G ⧸ c.ker), _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T, ?_, TO, fun a ha => ?_, fun k b x φ ψ h t => ?_,
    ⟨_, hl⟩, LocallyConstant.ext fun t => ?_⟩
  · rintro x ⟨⟨t, ht⟩, a⟩ h
    obtain ⟨t, rfl⟩ := q1.surjective t
    have h1 : x • q t = q t := congrArg (fun z : S × (G ⧸ c.ker) => (z.1 : X')) h
    have h2 : x • a = a := congrArg Prod.snd h
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    have h3 : (x * g)⁻¹ * g ∈ c.ker := QuotientGroup.eq.1 h2
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_mul, mul_eq_right] at h3
    obtain ⟨y, hy⟩ := (q3 _ _).1 ((q2 _ _).trans h1).symm
    have := hfix (y * x) t (fun hz => ht ⟨t, hz, rfl⟩) ((mul_smul _ _ _).trans hy)
    rw [map_mul, show χ y = 1 from hk y.2, one_mul] at this
    exact padicUnit_eq_one_of_isOfFinOrder_of_toZModPow_two _ this (congrArg Units.val h3)
  · refine ⟨fun k φ ψ => ?_, fun k k' θ φ ψ h => ha.2 k k' θ _ _ (TO _ _) fun t => ?_⟩
    · rw [← ha.1 _ _ _ (TO _ _) (TO _ _)]
      refine congrArg (a k) (LocallyConstant.ext fun t => ?_)
      by_cases ht : q t ∈ S
      · simp only [LocallyConstant.add_apply, T1 _ _ t ht, Finset.sum_add_distrib]
      · simp only [LocallyConstant.add_apply, T0 _ _ t ht, add_zero]
    · by_cases ht : q t ∈ S
      · simp only [T1 _ _ t ht, h, map_sum]
      · simp only [T0 _ _ t ht, map_zero]
  · by_cases ht : q t ∈ S
    · rw [T1 _ _ t ht, T1 _ _ _ (q2 x t ▸ S.smul_mem x ht), Finset.mul_sum]
      simp only [q2]
      exact Fintype.sum_equiv (MulAction.toPerm x) _ _ fun a => h (⟨q t, ht⟩, a)
    · have : q (x • t) ∉ S := fun h' => ht (by simpa [q2] using S.smul_mem x⁻¹ h')
      rw [T0 _ _ t ht, T0 _ _ _ this, mul_zero]
  · by_cases ht : q t ∈ S
    · rw [T1 _ _ t ht]
      simpa using show φ₀ (q t) = φ₁ t from e0 t
    · rw [T0 _ _ t ht]
      obtain ⟨z, hz, h⟩ : π (q t) ∈ π ∘ q '' Z := not_not.1 ht
      exact ((h1.2 z hz).symm.trans (e0 z).symm).trans ((hf _ _ h).trans (e0 t))
end ProPGrothendieck.CuspidalExtension
