import Mathlib
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.f6_65

variable {R : Type} [CommRing R] {p : ℕ}

theorem pow_expand (y : R) : ∀ m : ℕ, ∃ t, (1 + y) ^ m = 1 + (m : R) * y + (m.choose 2 : R) * y ^ 2 + t * y ^ 3
  | 0 => ⟨0, by simp⟩
  | m + 1 => by
    obtain ⟨t, ht⟩ := pow_expand y m
    refine ⟨t * (1 + y) + (m.choose 2 : R), ?_⟩
    rw [pow_succ, ht, Nat.choose_succ_succ' m 1, Nat.choose_one_right]
    push_cast
    ring

theorem pow_p (hp : p.Prime) (h2 : p ≠ 2) (j : ℕ) (w : R) :
    ∃ r, (1 + (p : R) ^ (j + 1) * w) ^ p = 1 + (p : R) ^ (j + 2) * (w + (p : R) * r) := by
  obtain ⟨t, ht⟩ := pow_expand ((p : R) ^ (j + 1) * w) p
  obtain ⟨b, hb⟩ : p ∣ p.choose 2 := hp.dvd_choose_self (by norm_num) (by have := hp.two_le; omega)
  refine ⟨(b : R) * (p : R) ^ j * w ^ 2 + t * w ^ 3 * (p : R) ^ (2 * j), ?_⟩
  rw [ht, hb]
  push_cast
  ring

def PrincipalUnitsModPow (R : Type) [CommRing R] (p n : ℕ) : Subgroup Rˣ :=
  (Units.map (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})).toMonoidHom).ker

theorem mem_principalUnits_iff₂ {n : ℕ} {u : Rˣ} : u ∈ PrincipalUnitsModPow R p n ↔ ∃ w, (u : R) = 1 + (p : R) ^ n * w := by
  rw [PrincipalUnitsModPow, MonoidHom.mem_ker, Units.ext_iff]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_one]
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {(p : R) ^ n})), Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, by linear_combination hw⟩, fun ⟨w, hw⟩ => ⟨w, by linear_combination hw⟩⟩

theorem pow_pow (hp : p.Prime) (h2 : p ≠ 2) (w : R) : ∀ n, ∃ r, (1 + (p : R) * w) ^ p ^ n = 1 + (p : R) ^ (n + 1) * r
  | 0 => ⟨w, by simp⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := pow_pow hp h2 w n
    obtain ⟨s, hs⟩ := pow_p hp h2 n r
    exact ⟨r + (p : R) * s, by rw [pow_succ p n, pow_mul, hr, hs]⟩

theorem pow_prime_pow_mem_principalUnits₃ (hp : p.Prime) (h2 : p ≠ 2) {u : Rˣ} (hu : u ∈ PrincipalUnitsModPow R p 1) : ∀ n, u ^ p ^ n ∈ PrincipalUnitsModPow R p (n + 1)
  | 0 => by simpa using hu
  | n + 1 => by
    obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 (pow_prime_pow_mem_principalUnits₃ hp h2 hu n)
    obtain ⟨r, hr⟩ := pow_p hp h2 n w
    refine mem_principalUnits_iff₂.2 ⟨w + (p : R) * r, ?_⟩
    rw [pow_succ p n, pow_mul, Units.val_pow_eq_pow_val, hw, hr]

theorem dvd_of_pow_eq_one (hp : p.Prime) (h2 : p ≠ 2) (hn : (p : R) ∈ nonZeroDivisors R) :
    ∀ (m : ℕ), 0 < m → ∀ (j : ℕ) (w : R), (1 + (p : R) ^ (j + 1) * w) ^ m = 1 → (p : R) ∣ w := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm j w h
    by_cases hd : p ∣ m
    · obtain ⟨m', rfl⟩ := hd
      have hm' : 0 < m' := Nat.pos_of_ne_zero fun e => by simp [e] at hm
      obtain ⟨r, hr⟩ := pow_p hp h2 j w
      rw [pow_mul, hr] at h
      have := ih m' (lt_mul_of_one_lt_left hm' hp.one_lt) hm' (j + 1) _ h
      simpa using dvd_sub this (dvd_mul_right (p : R) r)
    · obtain ⟨t, ht⟩ := pow_expand ((p : R) ^ (j + 1) * w) m
      have h0 : ((m : R) * w + (p : R) * ((m.choose 2 : R) * (p : R) ^ j * w ^ 2 + t * w ^ 3 * (p : R) ^ (2 * j + 1))) *
          (p : R) ^ (j + 1) = 0 := by
        linear_combination h - ht
      have h1 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hn _)).1 h0
      have h3 : (p : R) ∣ (m : R) * w := ⟨-((m.choose 2 : R) * (p : R) ^ j * w ^ 2 + t * w ^ 3 * (p : R) ^ (2 * j + 1)),
        by linear_combination h1⟩
      obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd).2 hd)).map (Int.castRingHom R)
      simp only [map_natCast] at hab
      obtain ⟨c, hc⟩ := h3
      exact ⟨a * w + b * c, by linear_combination -w * hab + b * hc⟩

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem isOpen_principalUnits (ho : ∀ n, IsOpen ((Ideal.span {(p : R) ^ n} : Ideal R) : Set R)) (n : ℕ) : IsOpen (PrincipalUnitsModPow R p n : Set Rˣ) := by
  have e : (PrincipalUnitsModPow R p n : Set Rˣ) = (fun u : Rˣ => (u : R) - 1) ⁻¹' (Ideal.span {(p : R) ^ n} : Ideal R) := by
    ext u
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_principalUnits_iff₂, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, by linear_combination hw⟩, fun ⟨w, hw⟩ => ⟨w, by linear_combination hw⟩⟩
  rw [e]
  exact (ho n).preimage (Units.continuous_val.sub continuous_const)

theorem exists_principalUnits_subset_of_mem_nhds (hs : ∀ s ∈ 𝓝 (0 : R), ∃ n, ((Ideal.span {(p : R) ^ n} : Ideal R) : Set R) ⊆ s) {s : Set Rˣ}
    (h : s ∈ 𝓝 1) : ∃ n, (PrincipalUnitsModPow R p n : Set Rˣ) ⊆ s := by
  rw [(Units.isEmbedding_embedProduct (M := R)).isInducing.nhds_eq_comap, mem_comap] at h
  obtain ⟨t, ht, hts⟩ := h
  obtain ⟨A, hA, C, hC, hAC⟩ := mem_nhds_prod_iff.1 ht
  have hA' : (fun x : R => 1 + x) ⁻¹' A ∈ 𝓝 (0 : R) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hA)
  have hC' : (fun x : R => MulOpposite.op (1 + x)) ⁻¹' C ∈ 𝓝 (0 : R) :=
    (MulOpposite.continuous_op.comp (continuous_const.add continuous_id)).continuousAt.preimage_mem_nhds
      (by simpa using hC)
  obtain ⟨n, hn⟩ := hs _ (inter_mem hA' hC')
  refine ⟨n, fun u hu => hts (hAC ⟨?_, ?_⟩)⟩
  · obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 hu
    simpa [hw] using (hn (Ideal.mem_span_singleton.2 (dvd_mul_right _ w))).1
  · obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 (inv_mem hu)
    simpa [hw] using (hn (Ideal.mem_span_singleton.2 (dvd_mul_right _ w))).2

variable [CompactSpace R] [T2Space R]

theorem isUnit_one_add (hp : p.Prime) (h2 : p ≠ 2)
    (hs : ∀ s ∈ 𝓝 (0 : R), ∃ n, ((Ideal.span {(p : R) ^ n} : Ideal R) : Set R) ⊆ s) (w : R) :
    IsUnit (1 + (p : R) * w) := by
  set a := 1 + (p : R) * w with ha
  obtain ⟨b, hb⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => a ^ (p ^ n - 1)) atTop)
  have ht : Tendsto (fun n : ℕ => a * a ^ (p ^ n - 1)) atTop (𝓝 1) := by
    intro s hs'
    obtain ⟨N, hN⟩ := hs ((fun x => 1 + x) ⁻¹' s)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hs'))
    refine mem_map.2 (mem_atTop_sets.2 ⟨N, fun n hn' => ?_⟩)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn'
    obtain ⟨r, hr⟩ := pow_pow hp h2 w (N + d)
    have h := hN (Ideal.mem_span_singleton.2 ⟨(p : R) ^ (d + 1) * r, rfl⟩)
    show a * a ^ (p ^ (N + d) - 1) ∈ s
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hr]
    simp only [Set.mem_preimage] at h
    convert h using 1
    ring
  have hc : MapClusterPt (a * b) atTop (fun n : ℕ => a * a ^ (p ^ n - 1)) :=
    MapClusterPt.continuousAt_comp (f := fun x => a * x) (continuous_const.mul continuous_id).continuousAt hb
  exact IsUnit.of_mul_eq_one b (eq_of_nhds_neBot (ClusterPt.mono hc ht))

theorem isFiniteZpModule_units_mod_torsion (hp : p.Prime) (h2 : p ≠ 2) (hn : (p : R) ∈ nonZeroDivisors R)
    (ho : ∀ n, IsOpen ((Ideal.span {(p : R) ^ n} : Ideal R) : Set R))
    (hs : ∀ s ∈ 𝓝 (0 : R), ∃ n, ((Ideal.span {(p : R) ^ n} : Ideal R) : Set R) ⊆ s) :
    IsClosed (CommGroup.torsion Rˣ : Set Rˣ) ∧ ArtinSoluble.IsFiniteZpModule p (Rˣ ⧸ CommGroup.torsion Rˣ) := by
  have O := isOpen_principalUnits ho
  have S := fun {s : Set Rˣ} (h : s ∈ 𝓝 1) => exists_principalUnits_subset_of_mem_nhds hs h
  have hone : ∀ u : Rˣ, (∀ n, u ∈ PrincipalUnitsModPow R p n) → u = 1 := fun u hu => by
    by_contra hne
    obtain ⟨n, hn'⟩ := S (compl_singleton_mem_nhds (Ne.symm hne))
    exact hn' (hu n) rfl
  have tf : ∀ u ∈ PrincipalUnitsModPow R p 1, IsOfFinOrder u → u = 1 := fun u hu hf => by
    refine hone u fun n => ?_
    suffices H : ∀ n, u ∈ PrincipalUnitsModPow R p (n + 1) by
      obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 (H n)
      exact mem_principalUnits_iff₂.2 ⟨(p : R) * w, by rw [hw]; ring⟩
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 ih
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      have h := congrArg Units.val hm1
      rw [Units.val_pow_eq_pow_val, hw, Units.val_one] at h
      obtain ⟨c, rfl⟩ := dvd_of_pow_eq_one hp h2 hn m hm n w h
      exact mem_principalUnits_iff₂.2 ⟨c, by rw [hw]; ring⟩
  have : Finite (Rˣ ⧸ PrincipalUnitsModPow R p 1) := Subgroup.quotient_finite_of_isOpen _ (O 1)
  set e := Nat.card (Rˣ ⧸ PrincipalUnitsModPow R p 1) with he
  have e0 : 0 < e := Nat.card_pos
  have pe : ∀ g : Rˣ, g ^ e ∈ PrincipalUnitsModPow R p 1 := fun g => by
    have := (PrincipalUnitsModPow R p 1).pow_index_mem g
    rwa [Subgroup.index_eq_card] at this
  have teq : (CommGroup.torsion Rˣ : Set Rˣ) = {u | u ^ e = 1} := by
    ext u
    simp only [SetLike.mem_coe, CommGroup.mem_torsion, Set.mem_ofPred_eq]
    exact ⟨fun hu => tf _ (pe u) hu.pow, fun hu => isOfFinOrder_iff_pow_eq_one.2 ⟨e, e0, hu⟩⟩
  have tc : IsClosed (CommGroup.torsion Rˣ : Set Rˣ) := by
    rw [teq]; exact isClosed_eq (continuous_pow e) continuous_const
  have key : ∀ g : Rˣ, ∀ V : Subgroup Rˣ, IsOpen (V : Set Rˣ) → CommGroup.torsion Rˣ ≤ V → ∃ n, g ^ p ^ n ∈ V := by
    intro g V hV hT
    obtain ⟨a, M, hM, hMe⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0.ne' p hp.ne_one
    have hM0 : 0 < M := Nat.pos_of_ne_zero fun h => hM (by simp [h])
    obtain ⟨ω, hω⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => g ^ p ^ n) atTop)
    have htend : Tendsto (fun n : ℕ => (g ^ p ^ n) ^ M) atTop (𝓝 1) := by
      intro s hs'
      obtain ⟨N, hN⟩ := S hs'
      refine mem_map.2 (mem_atTop_sets.2 ⟨a + N, fun n hn' => hN ?_⟩)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn'
      have := pow_prime_pow_mem_principalUnits₃ hp h2 (pe g) (N + d)
      obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 this
      refine mem_principalUnits_iff₂.2 ⟨(p : R) ^ (d + 1) * w, ?_⟩
      show (((g ^ p ^ (a + N + d)) ^ M : Rˣ) : R) = _
      rw [← pow_mul, show p ^ (a + N + d) * M = e * p ^ (N + d) by rw [hMe]; ring, pow_mul, hw]
      ring
    have hcl : MapClusterPt (ω ^ M) atTop (fun n : ℕ => (g ^ p ^ n) ^ M) :=
      MapClusterPt.continuousAt_comp (continuous_pow M).continuousAt hω
    have h1 : ω ^ M = 1 := eq_of_nhds_neBot (ClusterPt.mono hcl htend)
    have hωV : ω ∈ V := hT ((CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM0, h1⟩))
    exact ((mapClusterPt_iff_frequently.1 hω) V (hV.mem_nhds hωV)).exists
  have : IsClosed (CommGroup.torsion Rˣ : Set Rˣ) := tc
  let q := QuotientGroup.mk' (CommGroup.torsion Rˣ)
  have qs : Function.Surjective q := QuotientGroup.mk'_surjective _
  have qc : Continuous q := QuotientGroup.continuous_mk
  have qo : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hbase : ∀ s ∈ 𝓝 (1 : Rˣ ⧸ CommGroup.torsion Rˣ), ∃ n, ∀ u ∈ PrincipalUnitsModPow R p n, q u ∈ s := fun s hs' =>
    S (qc.continuousAt.preimage_mem_nhds (by simpa using hs'))
  have na : NonarchimedeanGroup (Rˣ ⧸ CommGroup.torsion Rˣ) := ⟨fun s hs' => by
    obtain ⟨n, hn'⟩ := hbase s hs'
    exact ⟨⟨(PrincipalUnitsModPow R p n).map q, qo _ (O n)⟩, by rintro _ ⟨u, hu, rfl⟩; exact hn' u hu⟩⟩
  have hpm : ∀ (U : OpenSubgroup (Rˣ ⧸ CommGroup.torsion Rˣ)) x, ∃ n : ℕ, x ^ p ^ n ∈ U := fun U x => by
    obtain ⟨g, rfl⟩ := qs x
    obtain ⟨n, hn'⟩ := key g (U.toSubgroup.comap q) (U.isOpen.preimage qc) fun u hu => by
      have h1 : q u = 1 := (QuotientGroup.eq_one_iff u).2 hu
      show q u ∈ U.toSubgroup
      rw [h1]; exact one_mem _
    exact ⟨n, by simpa using hn'⟩
  refine ⟨tc, ⟨hp, inferInstance, inferInstance, inferInstance, hpm, ?_⟩⟩
  have pw : ∀ u ∈ PrincipalUnitsModPow R p 2, ∃ y : Rˣ, y ^ p = u := by
    intro u hu
    have cl : IsClosed (Set.range fun y : Rˣ => y ^ p) := (isCompact_range (continuous_pow p)).isClosed
    have stp : ∀ n, ∃ y : Rˣ, u * (y ^ p)⁻¹ ∈ PrincipalUnitsModPow R p (n + 2) := by
      intro n
      induction n with
      | zero => exact ⟨1, by simpa using hu⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 hy
        obtain ⟨r, hr⟩ := pow_p hp h2 n w
        obtain ⟨v, hv⟩ := isUnit_one_add hp h2 hs ((p : R) ^ n * w)
        have hv' : (v : R) = 1 + (p : R) ^ (n + 1) * w := by rw [hv]; ring
        refine ⟨y * v, mem_principalUnits_iff₂.2 ⟨-r * ((v ^ p)⁻¹ : Rˣ), ?_⟩⟩
        have e1 : u * ((y * v) ^ p)⁻¹ = u * (y ^ p)⁻¹ * (v ^ p)⁻¹ := by
          rw [mul_pow, mul_inv]; exact (mul_assoc _ _ _).symm
        have e2 : ((v ^ p : Rˣ) : R) * ((v ^ p)⁻¹ : Rˣ) = 1 := Units.mul_inv _
        rw [e1, Units.val_mul, hw]
        rw [Units.val_pow_eq_pow_val, hv', hr] at e2
        linear_combination e2
    by_contra hne
    obtain ⟨n, hn'⟩ := S (((continuous_inv.mul continuous_const).continuousAt (x := (1 : Rˣ))).preimage_mem_nhds
      (cl.isOpen_compl.mem_nhds (show (1 : Rˣ)⁻¹ * u ∈ (Set.range fun y : Rˣ => y ^ p)ᶜ by simpa using hne)))
    obtain ⟨y, hy⟩ := stp n
    have hy' : u * (y ^ p)⁻¹ ∈ PrincipalUnitsModPow R p n := by
      obtain ⟨w, hw⟩ := mem_principalUnits_iff₂.1 hy
      exact mem_principalUnits_iff₂.2 ⟨(p : R) ^ 2 * w, by rw [hw]; ring⟩
    exact hn' hy' ⟨y, by simp⟩
  classical
  let P : OpenSubgroup (Rˣ ⧸ CommGroup.torsion Rˣ) := ⟨(PrincipalUnitsModPow R p 2).map q, qo _ (O 2)⟩
  have : Finite ((Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ P.isOpen
  have := Fintype.ofFinite ((Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup)
  refine ⟨Finset.univ.image fun c : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup => c.out, ?_⟩
  set H := Subgroup.closure ((Finset.univ.image fun c : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup => c.out :
    Finset (Rˣ ⧸ CommGroup.torsion Rˣ)) : Set (Rˣ ⧸ CommGroup.torsion Rˣ)) with hH
  refine dense_iff_inter_open.2 fun s hs' ⟨x, hx⟩ => ?_
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((continuous_const.mul continuous_inv).continuousAt.preimage_mem_nhds
      (hs'.mem_nhds (show x * (1 : Rˣ ⧸ CommGroup.torsion Rˣ)⁻¹ ∈ s by simpa using hx)))
  let K := H ⊔ V.toSubgroup
  have hK : IsOpen (K : Set (Rˣ ⧸ CommGroup.torsion Rˣ)) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have : Finite ((Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ K) := Subgroup.quotient_finite_of_isOpen _ hK
  have surj : Function.Surjective fun z : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ K => z ^ p := fun z => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    have hg : (QuotientGroup.mk g : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup).out⁻¹ * g ∈ P.toSubgroup :=
      QuotientGroup.eq.1 (Quotient.out_eq _)
    obtain ⟨u, hu, hu'⟩ := hg
    obtain ⟨y, rfl⟩ := pw u hu
    refine ⟨QuotientGroup.mk (q y), ?_⟩
    show (QuotientGroup.mk (q y) : _ ⧸ K) ^ p = _
    rw [← QuotientGroup.mk_pow, ← map_pow, hu', QuotientGroup.eq, mul_inv_rev, inv_inv]
    have : (QuotientGroup.mk g : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ P.toSubgroup).out ∈ K :=
      Subgroup.mem_sup_left (Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  have inj := Finite.injective_iff_surjective.2 surj
  have hall : ∀ n : ℕ, ∀ z : (Rˣ ⧸ CommGroup.torsion Rˣ) ⧸ K, z ^ p ^ n = 1 → z = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      rw [pow_succ, pow_mul] at hz
      exact ih z (inj (by simpa using hz))
  have hxK : x ∈ K := by
    obtain ⟨n, hn'⟩ := hpm ⟨K, hK⟩ x
    exact (QuotientGroup.eq_one_iff x).1 (hall n _ (by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hn'))
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.1 hxK
  exact ⟨a, by simpa using hV hb, ha⟩

end ArtinGaloisProofs.f6_65
