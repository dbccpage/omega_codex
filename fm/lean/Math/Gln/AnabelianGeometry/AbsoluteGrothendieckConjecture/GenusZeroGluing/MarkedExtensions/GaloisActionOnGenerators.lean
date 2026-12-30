import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.QuotientExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.TwoMarkedMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi Eps Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂)
variable (l : ℕ) [Fact l.Prime]

theorem pw_chi_of_forall_open_normal {k : Type} [Field k] [CharZero k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {B : Subgroup E} [CompactSpace B] (hP : ProP l B)
    {σ : AbsGaloisGroup₂ k} {x y : B} (h : ∀ N : Subgroup E, N.Normal → IsOpen (N : Set E) →
      ∃ a : ℕ, Chi σ N.index a ∧ (y : E) * ((x : E) ^ a)⁻¹ ∈ N) : IsPadicPower₂ l x (chi l k σ : ℤ_[l]) y := by
  obtain ⟨ex, he, he1⟩ := AbsoluteGrothendieck.PuncturedLineInertia.proPPadicPowers_holds₂ l B x hP
  refine ⟨ex, he, he1, Subtype.ext (mul_inv_eq_one.1 (by_contra fun hne => ?_))⟩
  obtain ⟨N, n1, n2, n3⟩ := exists_open_normal_subset (isOpen_compl_singleton (x := _)) (Set.mem_compl_singleton_iff.2 (Ne.symm hne))
  refine n3 (a := _) ?_ rfl
  obtain ⟨a, ha, h1⟩ := h N n1 n2
  obtain ⟨j, hj⟩ := hP (N.subgroupOf B) (n2.preimage continuous_subtype_val) inferInstance
  have hd : l ^ j ∣ N.index := hj ▸ Subgroup.relIndex_dvd_index_of_normal N B
  obtain ⟨t, ht⟩ := co_chi l (AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.chi_dvd ha hd)
  have h2 : ex (Multiplicative.ofAdd t) ^ l ^ j ∈ N.subgroupOf B := hj ▸ Subgroup.pow_index_mem _ _
  have h3 : x ^ a = ex (Multiplicative.ofAdd t) ^ l ^ j * ex (Multiplicative.ofAdd (chi l k σ : ℤ_[l])) := by
    rw [← he1, ← map_pow ex, ← map_pow ex, ← map_mul ex, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, nsmul_one, ht,
      add_comm]
  have h4 := N.mul_mem h1 (Subgroup.mem_subgroupOf.1 h2)
  have h5 := congrArg Subtype.val h3
  rw [Subgroup.coe_mul, Subgroup.coe_pow] at h5
  rw [h5, mul_inv_rev, mul_assoc, inv_mul_cancel_right] at h4
  exact h4

theorem mx_of_isMarkedMap {k : Type} [Field k] [NumberField k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
    [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] {ι : Kb k →+* Ω} {ε : ℕ+ → Kb k}
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k} {n : ℕ} {z : Fin n → pr.ker} {p : Fin n → k}
    {π : (Ω ≃ₐ[RatFunc k] Ω) →* E} (hε : Eps ε) (ho : IsEmbeddingOverBase k ι) (hc : Continuous pr) (hs : Function.Surjective pr)
    (hP : ProP l pr.ker) (hM : IsMarkedMap pr ε z k p ι π) (hπ : Function.Surjective π) : IsMarkedExtension₂ l (chi l k) pr z := by
  refine ⟨hc, hs, fun e c => ?_⟩
  have := co_cpt hc
  have := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.isAlgClosed_of_isAlgClosure_ratFunc k Ω
  have := IsAlgClosure.isAlgebraic (R := RatFunc k) (K := Ω)
  obtain ⟨τ, rfl⟩ := hπ e
  obtain ⟨ν, f, ⟨O, hO, hν, hr⟩, hf⟩ := hM.2.2.2 c
  obtain ⟨δ, d1, d2⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_dec k Ω O (p c) τ hO
  have hζ : ∀ M : ℕ+, IsPrimitiveRoot (ι (ε M)) (M : ℕ) := fun M => (hε.1 M).map_of_injective ι.injective
  have hδ : pr (π δ) = pr (π τ) := proj_eq_of_embedding_eq hM.2.1 fun s => by rw [hM.2.1, d2 _ (co_alg ho s)]
  have hinv : ∀ w : Ω, δ (δ⁻¹ w) = w := fun w => δ.apply_symm_apply w
  have hμ : Ine k O (δ * ν * δ⁻¹) := ⟨conj_mem_geo hν.1 δ, fun w => by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← d1, ← hν.2, d1 (δ⁻¹ w), hinv]⟩
  have hcy := (AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.canonical_generator_generates_inertia k Ω O _ ν _ hO hν hζ hr _).1 hμ
  have hu : π δ * (π τ)⁻¹ ∈ pr.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hδ, mul_inv_cancel]
  refine ⟨f⁻¹ * ⟨_, hu⟩ * MulAut.conjNormal (π τ) f, pw_chi_of_forall_open_normal l hP fun N hN hNo => ?_⟩
  have : Finite (E ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  let M : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions.gr_chi (pr (π τ)) M
  refine ⟨a, ha, ?_⟩
  obtain ⟨r, hrM⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω (p c)) M.pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow M.ne_zero] at hrM
    exact X_sub_ne_zero_of_isAlgebraic hO.1 hrM.symm
  have h1 : (δ * ν * δ⁻¹) r = ι (ε M) ^ a * r := by
    have h2 : (δ⁻¹ r) ^ (M : ℕ) = algebraMap (RatFunc k) Ω RatFunc.X - algebraMap k Ω (p c) := by
      rw [← map_pow, hrM, map_sub, AlgEquiv.commutes, IsScalarTower.algebraMap_apply k (RatFunc k) Ω,
        AlgEquiv.commutes]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr M _ h2, map_mul, hinv, ← hM.2.1, hδ, ha _ (hε.1 M).pow_eq_one,
      map_pow]
  have hopen : IsOpen {γ : Ω ≃ₐ[RatFunc k] Ω | π (δ * ν * δ⁻¹) * (π γ)⁻¹ ∈ N ∧ γ r = (δ * ν * δ⁻¹) r} :=
    (hNo.preimage (continuous_const.mul hM.1.inv)).inter ((AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia.ge_ev_lc r).isOpen_fiber _)
  have hcl : δ * ν * δ⁻¹ ∈ closure (Subgroup.zpowers ν : Set (Ω ≃ₐ[RatFunc k] Ω)) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hcy
  obtain ⟨γ, ⟨h3, h4⟩, hγ⟩ := mem_closure_iff.1 hcl _ hopen ⟨by rw [mul_inv_cancel]; exact N.one_mem, rfl⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hγ
  have hζ0 : ι (ε M) ≠ 0 := (hζ M).ne_zero M.ne_zero
  rw [zpow_apply_eq_zpow_mul hζ0 (hν.1 _ (co_alg ho _)) (hr M r hrM), h1] at h4
  have h5 : ι (ε M) ^ (m - a) = 1 := by
    rw [zpow_sub₀ hζ0, mul_right_cancel₀ hr0 h4, zpow_natCast, div_self (pow_ne_zero _ hζ0)]
  obtain ⟨s, hs'⟩ := ((hζ M).zpow_eq_one_iff_dvd _).1 h5
  have h6 : π ν ^ (m - a) ∈ N := by
    rw [hs', zpow_mul, zpow_natCast]
    exact N.zpow_mem (Subgroup.pow_index_mem N _) s
  have h7 := hN.conj_mem _ (N.mul_mem h3 h6) (f : E)⁻¹
  have hz : (z c : E) = (f : E)⁻¹ * π ν * f := by
    rw [hf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; group
  have hz' : (z c : E) ^ a = (f : E)⁻¹ * π ν ^ a * f := by
    have := conj_pow (i := a) (a := (f : E)⁻¹) (b := π ν)
    rw [inv_inv] at this
    rw [hz, this]
  convert h7 using 1
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, map_mul, map_inv, map_zpow]
  rw [hz', hz]
  group

end AbsoluteGrothendieck.GenusZeroProLGluing
