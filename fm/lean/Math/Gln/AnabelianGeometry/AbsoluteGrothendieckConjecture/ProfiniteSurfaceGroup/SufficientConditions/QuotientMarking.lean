import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
variable (p : ℕ) [Fact p.Prime]

theorem eq_of_forall_open_normal_mul_inv_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {a b : G} (h : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → a * b⁻¹ ∈ N) :
    a = b := by
  by_contra h1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := a * b⁻¹)) (fun k => h1 (mul_inv_eq_one.1 (Set.mem_singleton_iff.1 k).symm))
  exact hN (h N.toSubgroup N.isNormal' N.isOpen) rfl

theorem mk_padicInt_hom_eq_pow_of_modEq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (uu : Multiplicative ℤ_[p] →* G)
    (hc : Continuous uu) (N : Subgroup G) [N.Normal] (hN : IsOpen (N : Set G)) (i a : ℕ) (χ : ℤ_[p])
    (hy : ((uu (Multiplicative.ofAdd 1) : G) : G ⧸ N) ^ p ^ i = 1) (ha : a ≡ (PadicInt.toZModPow i χ).val [MOD p ^ i]) :
    ((uu (Multiplicative.ofAdd χ) : G) : G ⧸ N) = ((uu (Multiplicative.ofAdd 1) : G) : G ⧸ N) ^ a := by
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  let g : Multiplicative ℤ_[p] →* G ⧸ N := (QuotientGroup.mk' N).comp uu
  have hg : Continuous g := QuotientGroup.continuous_mk.comp hc
  have hn : ∀ k : ℕ, g (Multiplicative.ofAdd (k : ℤ_[p])) = g (Multiplicative.ofAdd 1) ^ k := fun k => by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  have h0 : ∀ r : ℤ_[p], g (Multiplicative.ofAdd r) ^ p ^ i = 1 := fun r => by
    refine PadicInt.denseRange_natCast.induction_on (p := fun r => g (Multiplicative.ofAdd r) ^ p ^ i = 1) r
      (isClosed_eq ((hg.comp continuous_ofAdd).pow _) continuous_const) fun k => ?_
    rw [hn, ← pow_mul, mul_comm, pow_mul, show g (Multiplicative.ofAdd 1) ^ p ^ i = 1 from hy, one_pow]
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 : χ - (a : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow i : ℤ_[p] →+* ZMod (p ^ i)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 ha, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h1
  obtain ⟨r, hr⟩ := h1
  have h2 : χ = (a : ℤ_[p]) + (p ^ i) • r := by
    rw [nsmul_eq_mul, Nat.cast_pow, ← hr]; ring
  change g _ = g _ ^ a
  rw [h2, ofAdd_add, map_mul, ofAdd_nsmul, map_pow, h0, mul_one, hn]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup π.ker} {q : U →* F1}
  {n n1 : ℕ} {x : Fin n → π.ker} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → π.ker}

theorem exists_conj_padicCyclotomicChar_power [(QuotientKernel q).Normal] (hP : ProP p F1) (hM : MkAll p π x) (hU : IsOpen (U : Set π.ker)) (hq : Continuous q)
    (hL : ListsCuspDoubleCosets x U cb tb) (hI : Img x q cb tb y) (e : E) (κ : MulAut F1)
    (hκ : ∀ u u' : U, (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → q u' = κ (q u))
    (hUe : ∀ u ∈ U, MulAut.conjNormal e u ∈ U) (b : Fin n1)
    (hb : ∀ (b' : Fin n1) (t : F1), κ (y b) ∈ Cyc (t * y b' * t⁻¹) → b' = b)
    (uu : Multiplicative ℤ_[p] →* F1) (hc : Continuous uu) (h1 : uu (Multiplicative.ofAdd 1) = y b) :
    ∃ t : F1, κ (y b) = t * uu (Multiplicative.ofAdd ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ := by
  obtain ⟨f, hf⟩ := hM e (cb b)
  set ψ : MulAut π.ker := MulAut.conjNormal e with hψ
  have key : ∀ N : Subgroup π.ker, N.Normal → IsOpen (N : Set π.ker) → ∃ a : ℕ,
      (∀ ζ : Qb p, ζ ^ N.index = 1 → (π e : padicAbsGaloisGroup p) ζ = ζ ^ a) := fun N hN hO => by
    have : Finite (π.ker ⧸ N) := N.quotient_finite_of_isOpen hO
    have h0 : N.index ≠ 0 := N.index_ne_zero_of_finite
    have : NeZero N.index := ⟨h0⟩
    have : NeZero ((N.index : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 h0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N.index
    have h1 : IsPrimitiveRoot ((π e : padicAbsGaloisGroup p) ζ) N.index := hζ.map_of_injective (π e : padicAbsGaloisGroup p).injective
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
    refine ⟨a, fun ξ hξ => ?_⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  set w : π.ker := f * ψ (x (cb b)) * f⁻¹ with hw
  have hwc : w ∈ Cyc (x (cb b)) := mem_procyclic_of_forall_open_normal fun N hN hO => (key N hN hO).imp fun a h => hf N hN hO a h
  obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b) (ψ (tb b) * f⁻¹)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, cu U (tb b) (x (cb b)) = (tb b * x (cb b) * (tb b)⁻¹) ^ m := ⟨_, rfl⟩
  have hv0 := cu_mem_of_isOpen hU (tb b) (x (cb b))
  have hy : q ⟨_, hv0⟩ = y b := hI b _ rfl
  have hzw : z * w ^ m = w ^ m * z := mul_comm_of_mem_cyc₃ (x (cb b)) hz (pow_mem hwc m)
  have e2 : ψ (cu U (tb b) (x (cb b))) = (ψ (tb b) * f⁻¹) * w ^ m * (ψ (tb b) * f⁻¹)⁻¹ := by
    rw [hm, map_pow, ← conj_pow, hw, map_mul, map_mul, map_inv]
    congr 1
    group
  have hk : q ⟨_, hUe _ hv0⟩ = κ (y b) := by rw [← hy]; exact hκ _ _ rfl
  have hbb : b' = b := by
    refine hb b' (q ⟨u, hu⟩) ?_
    rw [← e0] at hz
    rw [← hk, map_mem_procyclic_conj_image_iff hU hq hI b' ⟨u, hu⟩ hz]
    refine Subgroup.mem_sup_left ?_
    change ψ _ ∈ Cyc (u * tb b' * z * x (cb b') * (u * tb b' * z)⁻¹)
    rw [← e1, e2, mem_cyc_conj_iff_conj_mem_cyc, e0]
    simpa [mul_assoc] using pow_mem hwc m
  subst hbb
  have e3 : ψ (cu U (tb b') (x (cb b'))) = u * (tb b' * w ^ m * (tb b')⁻¹) * u⁻¹ := by
    rw [e2, e1]
    calc u * tb b' * z * w ^ m * (u * tb b' * z)⁻¹ = u * tb b' * (z * w ^ m) * (u * tb b' * z)⁻¹ := by group
      _ = _ := by rw [hzw]; group
  have hv1 : tb b' * w ^ m * (tb b')⁻¹ ∈ U := by
    have := U.mul_mem (U.mul_mem (U.inv_mem hu) (hUe _ hv0)) hu
    rw [e3] at this
    simpa [mul_assoc] using this
  refine ⟨q ⟨u, hu⟩, ?_⟩
  rw [← hk, show (⟨_, hUe _ hv0⟩ : U) = ⟨u, hu⟩ * ⟨_, hv1⟩ * ⟨u, hu⟩⁻¹ from Subtype.ext e3, map_mul, map_mul, map_inv]
  congr 2
  refine eq_of_forall_open_normal_mul_inv_mem fun N1 hN1 hO1 => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hO1.preimage hq)) ⟨1, by simp, rfl⟩
  have hNn := N.isNormal'
  have hN' : ∀ v : U, (v : π.ker) ∈ N.toSubgroup → ((q v : F1) : F1 ⧸ N1) = 1 := fun v hv => by
    obtain ⟨v', h', h''⟩ := hN hv
    rw [← show v' = v from Subtype.ext h'']
    exact (QuotientGroup.eq_one_iff _).2 h'
  obtain ⟨a, ha⟩ := key N.toSubgroup hNn N.isOpen
  have k1 := (QuotientGroup.eq_one_iff _).2 (hf N.toSubgroup hNn N.isOpen a ha)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at k1
  have k2 : ((q ⟨_, hv1⟩ : F1) : F1 ⧸ N1) = ((y b' : F1) : F1 ⧸ N1) ^ a := by
    have h := hN' (⟨_, hv1⟩ * (⟨_, hv0⟩ ^ a)⁻¹) ((QuotientGroup.eq_one_iff _).1 (by
      change ((tb b' * w ^ m * (tb b')⁻¹ * (cu U (tb b') (x (cb b')) ^ a)⁻¹ : π.ker) : π.ker ⧸ N.toSubgroup) = 1
      clear_value w
      rw [hm, ← pow_mul, conj_pow]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at k1 ⊢
      rw [k1, ← pow_mul, mul_comm a m, mul_inv_cancel]))
    rw [map_mul, map_inv, map_pow, hy, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h
    exact h
  have k3 : ((y b' : F1) : F1 ⧸ N1) ^ N.toSubgroup.index = 1 := by
    have h := hN' (⟨_, hv0⟩ ^ N.toSubgroup.index) (N.toSubgroup.pow_index_mem _)
    rwa [map_pow, hy] at h
  obtain ⟨k, hk1⟩ := hP N1 hO1 hN1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (hk1 ▸ orderOf_dvd_natCard ((y b' : F1) : F1 ⧸ N1) : orderOf ((y b' : F1) : F1 ⧸ N1) ∣ p ^ k)
  have k4 : p ^ i ∣ N.toSubgroup.index := hi ▸ orderOf_dvd_of_pow_eq_one k3
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((p ^ i : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ i)
  have k5 := (ha ζ ((hζ.pow_eq_one_iff_dvd _).2 k4)).symm.trans (padicCyclotomicChar_bar i ζ hζ.pow_eq_one (π e : padicAbsGaloisGroup p))
  have k6 : a ≡ (PadicInt.toZModPow i ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])).val [MOD p ^ i] := by
    have h := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 k5
    rwa [← hζ.eq_orderOf] at h
  have k7 := mk_padicInt_hom_eq_pow_of_modEq p uu hc N1 hO1 i a _ (by rw [h1, ← hi, pow_orderOf_eq_one]) k6
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, k2, k7, h1, mul_inv_cancel]

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
