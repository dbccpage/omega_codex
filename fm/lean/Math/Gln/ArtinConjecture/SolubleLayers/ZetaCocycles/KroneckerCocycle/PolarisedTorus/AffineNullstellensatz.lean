import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Variety
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

theorem mem_radical (hU : IsAff L U) (I : Ideal (regRing L U)) (g : regRing L U)
    (h : ∀ z : U, (∀ f ∈ I, f.1 z = 0) → g.1 z = 0) : g ∈ I.radical := by
  have := hU.finiteType
  have : IsJacobsonRing (regRing L U) := isJacobsonRing_of_finiteType (A := ℂ)
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨le, hm⟩
  obtain ⟨z, hz⟩ : ∃ z : U, ∀ f ∈ m, f.1 z = 0 := by by_contra! h; exact hm.ne_top (eq_top hU m h)
  rw [hm.eq_of_le (RingHom.ker_ne_top (ev L z)) hz]
  exact h z fun f hf => hz f (le hf)

theorem exists_pow_eq (hU : IsAff L U) {ι : Type} [Fintype ι] {a : ι → (J → ℂ) → ℂ} (ha : ∀ i, IsReg L U (a i))
    (hG : IsReg L U G) (h : ∀ z ∈ U, (∀ i, a i z = 0) → G z = 0) :
    ∀ᶠ r : ℕ in atTop, ∃ C : ι → (J → ℂ) → ℂ, (∀ i, IsReg L U (C i)) ∧ ∀ z ∈ U, ∑ i, C i z * a i z = G z ^ r := by
  obtain ⟨n, hn⟩ := mem_radical hU (.span (range fun i => mk (ha i))) (mk hG) fun z hz =>
    h z z.2 fun i => hz _ (Ideal.subset_span ⟨i, rfl⟩)
  filter_upwards [eventually_ge_atTop n] with r hr
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.pow_mem_of_pow_mem _ hn hr)
  choose C hC e using fun i => exists_mk hU (c i)
  refine ⟨C, hC, fun z hz => ?_⟩
  have := congrArg (ev L ⟨z, hz⟩) hc
  simp only [map_sum, map_mul, map_pow, ← e] at this
  exact this

theorem isAff_ne (hU : IsAff L U) (hG : IsReg L U G) : IsAff L (U ∩ {z | G z ≠ 0}) := by
  obtain ⟨H, h, a, -, b, hb, e⟩ := hG
  convert hU.inter ⟨H, h, b, hb, rfl⟩ using 1
  exact Set.ext fun z => and_congr_right fun hz => by simp [e z hz]

theorem hasFDerivAt_period (hU : IsAff L U) (hG : IsReg L U G) {x y : J → ℂ} (hy : y ∈ U) (e : x - y ∈ L)
    {l : (J → ℂ) →L[ℂ] ℂ} (h : HasFDerivAt G l x) : HasFDerivAt G l y := by
  rw [← add_sub_cancel y x, ← hasFDerivAt_comp_add_right] at h
  exact h.congr_of_eventuallyEq (mem_of_superset (hU.isOpen.mem_nhds hy) fun z hz =>
    (hG.periodic e hz ((hU.add_mem_iff e).2 hz)).symm)

theorem eq_of_period (hG : IsReg L U G) {x y : J → ℂ} (hx : x ∈ U) (hy : y ∈ U) (e : x - y ∈ L) : G x = G y := by
  simpa using hG.periodic e hy (by simpa)

theorem isolated (hU : IsAff L U) (x : U) {t : J → (J → ℂ) → ℂ} (ht : ∀ j, IsReg L U (t j)) (t0 : ∀ j, t j x = 0)
    (td : ∀ j, HasFDerivAt (t j) (.proj j : (J → ℂ) →L[ℂ] ℂ) x) :
    ∃ G, IsReg L U G ∧ G x ≠ 0 ∧ ∀ z ∈ U, (∀ j, t j z = 0) → z - x ∉ L → G z = 0 := by
  classical
  have := hU.finiteType
  have := Algebra.FiniteType.isNoetherianRing ℂ (regRing L U)
  let I : Ideal (regRing L U) := .span (range fun j => mk (ht j))
  let m : Ideal (regRing L U) := RingHom.ker (ev L x)
  have : m ≤ I ⊔ m ^ 2 := fun g hg => by
    obtain ⟨G, hG, rfl⟩ := exists_mk hU g
    replace hg : G x = 0 := hg
    have nh := hU.isOpen.mem_nhds x.2
    let c (j : J) := fderiv ℂ G x (Pi.single j 1)
    have h1 : ∑ j, c j • mk (ht j) ∈ I := I.sum_mem fun j _ => I.smul_of_tower_mem _ (Ideal.subset_span ⟨j, rfl⟩)
    refine Submodule.mem_sup.2 ⟨_, h1, _, mem_pow (G := G - ∑ j, c j • t j) hU x 2 _ (fun z => ?_) ?_, add_sub_cancel _ _⟩
    · rw [← ev_apply]; simp only [map_sub, map_sum, map_smul, Pi.sub_apply, Finset.sum_apply]; rfl
    obtain ⟨P, hP⟩ := IsReg.analyticAt (L := L) (G := G - ∑ j, c j • t j)
      ((regAlg hU).sub_mem hG (sum_mem fun j _ => (regAlg hU).smul_mem (ht j) (c j))) nh
    have d0 : fderiv ℂ G x = ∑ j, c j • .proj j := ContinuousLinearMap.coe_injective (by ext j; simp [c, Pi.single_apply])
    have := hP.hasFDerivAt.unique ((hG.analyticAt nh).differentiableAt.hasFDerivAt.sub
      (HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) => (td j).const_smul (c j)))
    rw [← d0, sub_self, LinearIsometryEquiv.map_eq_zero_iff] at this
    refine ((hP.isBigO_sub_partialSum_pow 2).comp_tendsto (tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 x.1)))).congr_left
      fun z => ?_
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, this, hP.coeff_zero, hg, t0]
  obtain ⟨u, u1, u2⟩ : ∃ u, u - 1 ∈ m ∧ ∀ g ∈ m, u * g ∈ I := by
    obtain ⟨u, u1, u2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := m) (N := I) (N' := m) (P := m)
      (IsNoetherian.noetherian _) le_rfl (by rwa [pow_two] at this)
    exact ⟨u, u1, fun g hg => u2 ⟨g, hg, rfl⟩⟩
  obtain ⟨G, hG, rfl⟩ := exists_mk hU u
  refine ⟨G, hG, ne_zero_of_eq_one (sub_eq_zero.1 u1), fun z hz z0 hn => ?_⟩
  obtain ⟨f, hf, f1, f0⟩ := reg_separate hU hz hn
  have : I ≤ RingHom.ker (ev L ⟨z, hz⟩) := Ideal.span_le.2 (range_subset_iff.2 z0)
  exact (mul_eq_zero.1 (show G z * f z = 0 from this (u2 (mk hf) f0))).resolve_right f1

theorem exists_cut (h : IsPol L H) (s : Finset (J → ℂ)) : ∃ (U : _) (t : J → (J → ℂ) → ℂ), IsAff L U ∧ (∀ j, IsReg L U (t j)) ∧
    (∀ z, (∃ x ∈ s, z - x ∈ L) ↔ z ∈ U ∧ ∀ j, t j z = 0) ∧
    ∀ z, (∃ x ∈ s, z - x ∈ L) → ∀ j, HasFDerivAt (t j) (.proj j : (J → ℂ) →L[ℂ] ℂ) z := by
  classical
  let Z := {z | ∃ x ∈ s, z - x ∈ L}
  obtain ⟨U, hU, sU, -⟩ := h.exists_aff s ∅ (by simp)
  have sZ : ∀ x ∈ s, x ∈ Z := fun x hx => ⟨x, hx, by simp⟩
  have ZU : Z ⊆ U := fun z ⟨x, hx, e⟩ => by simpa using (hU.add_mem_iff e).2 (sU x hx)
  obtain ⟨A, As, hA⟩ := exists_subset_bijOn (s : Set (J → ℂ)) L.mkQ
  lift A to Finset (J → ℂ) using s.finite_toSet.subset As
  have : ∀ j, ∃ t, IsReg L U t ∧ ∀ z ∈ Z, t z = 0 ∧ HasFDerivAt t (.proj j : (J → ℂ) →L[ℂ] ℂ) z := fun j => by
    let l : (J → ℂ) →L[ℂ] ℂ := .proj j
    obtain ⟨t, ht, o⟩ := hU.jets A (fun a ha => sU a (As ha)) (fun a ha b hb e => hA.injOn ha hb ((Submodule.Quotient.eq L).2 e))
      (fun a z => l z - l a) (fun a _ => (l.analyticAt a).sub analyticAt_const) 2
    refine ⟨t, ht, fun z hz => ?_⟩
    obtain ⟨x, hx, e⟩ := id hz
    obtain ⟨a, ha, e'⟩ := hA.surjOn ⟨x, hx, ((Submodule.Quotient.eq L).2 e).symm⟩
    replace e' := (Submodule.Quotient.eq L).1 e'
    refine ⟨?_, hasFDerivAt_period hU ht (ZU hz) e' ?_⟩
    · rw [← eq_of_period ht (sU a (As ha)) (ZU hz) e']; simpa using (o a ha).eq_zero_of_norm_pow two_ne_zero
    · simpa only [sub_add_cancel, zero_add] using ((o a ha).hasFDerivAt (𝕜 := ℂ) one_lt_two).add (l.hasFDerivAt.sub_const (l a))
  choose t ht tZ using this
  obtain ⟨G, ⟨(hG : IsReg L U G), G0⟩, G1⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    ((regAlg hU).toSubmodule ⊓ .pi {z | z ∈ U ∧ (∀ j, t j z = 0) ∧ z ∉ Z} fun _ => ⊥)
    (fun a : s => (LinearMap.proj a.1 : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ)) fun ⟨x, hx⟩ => by
      obtain ⟨G, hG, G1, G0⟩ := isolated hU ⟨x, sU x hx⟩ ht (fun j => (tZ j x (sZ x hx)).1) fun j => (tZ j x (sZ x hx)).2
      exact ⟨G, ⟨hG, fun z hz => G0 z hz.1 hz.2.1 fun e => hz.2.2 ⟨x, hx, e⟩⟩, G1⟩
  refine ⟨_, t, isAff_ne hU hG, fun j => (ht j).subset inter_subset_left,
    fun z => ⟨fun hz => ⟨⟨ZU hz, ?_⟩, fun j => (tZ j z hz).1⟩, fun hz => ?_⟩, fun z hz j => (tZ j z hz).2⟩
  · obtain ⟨x, hx, e⟩ := id hz
    exact (eq_of_period hG (ZU hz) (sU x hx) e).trans_ne (G1 ⟨x, hx⟩)
  · by_contra hn; exact hz.1.2 (G0 z ⟨hz.1.1, hz.2, hn⟩)

theorem not_isAff_univ [Nonempty J] : ¬ IsAff L (univ : Set (J → ℂ)) := fun hU => by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨G, hG, G0, hd⟩ := reg_tangent hU (mem_univ 0) (.proj j)
  obtain ⟨H, h, -⟩ := hU
  have := h.lat.discrete
  have : IsZLattice ℝ L := ⟨h.lat.span⟩
  have df : Differentiable ℂ G := fun z => (hG.analyticAt univ_mem).differentiableAt
  obtain ⟨c, rfl⟩ := df.exists_eq_const_of_bounded
    (IsZLattice.isCompact_range_of_periodic L G df.continuous fun z a ha => hG.periodic ha trivial trivial).isBounded
  simpa using DFunLike.congr_fun (hd.unique (hasFDerivAt_const c 0)) 1

end ArtinSoluble.Z.K.Variety
