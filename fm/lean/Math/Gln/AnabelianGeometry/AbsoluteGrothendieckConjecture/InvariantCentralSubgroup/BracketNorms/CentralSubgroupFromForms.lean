import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.WeightedFreeAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.BracketNorms.ActionOnLeadingForms

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Y : Type} {wt : Y → ℕ} {K : ℕ → Subgroup G} {ld : ℕ → G → T l Y}

theorem lead_filtration_antitone (hL : Lead l wt K ld) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : K n ≤ K m := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hL.anti n (hm.trans hn)).trans ih

theorem lead_exists_filtration_le_of_isOpen [CompactSpace G] (hL : Lead l wt K ld) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) : ∃ n : ℕ, K (n + 1) ≤ U := by
  obtain ⟨n, hn⟩ := hU.isClosed_compl.isCompact.elim_directed_family_closed
    (fun n : ℕ => (K (n + 1) : Set G)) (fun n => hL.closed _ (by omega)) (by
      rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨h1, h2⟩
      rw [Set.mem_iInter] at h2
      have hx : x = 1 := hL.sep x fun n hn => by
        have h3 := h2 (n - 1)
        rwa [Nat.sub_add_cancel hn] at h3
      exact h1 (hx ▸ one_mem U)) (fun m n => ⟨max m n,
        lead_filtration_antitone l hL (by omega) (by omega), lead_filtration_antitone l hL (by omega) (by omega)⟩)
  refine ⟨n, fun x hx => ?_⟩
  by_contra hc
  exact (Set.eq_empty_iff_forall_notMem.1 hn.inter_eq) x ⟨hc, hx⟩

theorem exists_open_subgroup_mem_filtration_succ [CompactSpace G] [TotallyDisconnectedSpace G] (hW : IsLocallyFinitePositiveWeight wt) (hL : Lead l wt K ld)
    {m : ℕ} (hm : 1 ≤ m) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ U' : Subgroup G, IsOpen (U' : Set G) ∧ U' ≤ U ∧ ∀ x ∈ U', x ∈ K m → x ∈ K (m + 1) := by
  have hf := weightedHomogeneous_finite l wt hW m
  let F : K m →* Multiplicative (HomogeneousSubmodule₂ l wt m) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd ⟨ld m g, hL.hom m hm g g.2⟩) fun x y => by
      rw [← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (Subtype.ext (hL.add m hm x x.2 y y.2))
  have hk : (K (m + 1)).subgroupOf (K m) = F.ker := by
    ext x
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, ← hL.ker m hm x x.2]
    exact ⟨fun h => congrArg Multiplicative.ofAdd (Subtype.ext h),
      fun h => congrArg (fun z : Multiplicative (HomogeneousSubmodule₂ l wt m) => ((Multiplicative.toAdd z : HomogeneousSubmodule₂ l wt m) : T l Y)) h⟩
  have hfi : ((K (m + 1)).subgroupOf (K m)).FiniteIndex := by
    rw [hk]
    exact ⟨by rw [Subgroup.index_ker]; exact Nat.card_pos.ne'⟩
  have ho := Subgroup.isOpen_of_isClosed_of_finiteIndex ((K (m + 1)).subgroupOf (K m))
    ((hL.closed (m + 1) (by omega)).preimage continuous_subtype_val)
  obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 ho
  have hO1 : ∀ x : K m, (x : G) ∈ O ↔ (x : G) ∈ K (m + 1) := fun x => Set.ext_iff.1 hO' x
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO.inter hU)
    ⟨(hO1 1).2 (one_mem _), one_mem U⟩
  exact ⟨H.toSubgroup, H.isOpen', fun x hx => (hH hx).2, fun x hx hx' => (hO1 ⟨x, hx'⟩).1 (hH hx).1⟩

variable {Φ : Type} [Group Φ] {act : Φ →* MulAut G} {N : Subgroup Φ}

theorem exists_linearIndependent_norm_leadingForm (hB2 : IteratedBracketNorms l) [N.Normal] [Fintype (Φ ⧸ N)] (hl : ¬ l ∣ N.index) (R : ℕ)
    (hW : IsLocallyFinitePositiveWeight wt) (hL : Lead l wt K ld) (hN : ∀ π ∈ N, Tr l (act π).toMonoidHom)
    (hc : ∀ π : Φ, Continuous (act π)) :
    ∃ R' : ℕ, ∀ (B : Subgroup G) (d : ℕ) (h : Fin R' → G), 1 ≤ d →
      (∀ i : Fin R', h i ∈ B ∧ h i ∈ K d) →
      (LinearIndependent (ZMod l) fun i : Fin R' => ld d (h i)) →
      ∀ j m : ℕ, 2 * N.index ≤ j → (l - 1) ∣ (j + 1) → m = d * (j + 1) →
      ∃ c : Fin R → G, (∀ t : Fin R, c t ∈ B ∧ c t ∈ K m) ∧
        LinearIndependent (ZMod l) fun t : Fin R => ∑ π : Φ ⧸ N, ld m (act π.out (c t)) := by
  obtain ⟨R', hR'⟩ := hB2 (Φ ⧸ N) hl R
  refine ⟨R', fun B d h hd hh hi j m hj hlj hm => ?_⟩
  subst hm
  obtain ⟨E, hE⟩ := exists_submodule_of_leadingForms l hL hd (K d) le_rfl
  obtain ⟨X, hX⟩ := exists_submodule_of_leadingForms l hL hd (B ⊓ K d) inf_le_right
  obtain ⟨ρ, hρ⟩ := exists_representation_on_leadingForms l hL hN hc hd E hE
  have hK : ∀ π : Φ, ∀ g ∈ K d, act π g ∈ K d := fun π g hg =>
    hL.char (act π).toMonoidHom (hc π) d hd g hg
  obtain ⟨a, ha, b, hb, hind⟩ := hR' Y wt hW.1 d E ρ E.subtype Subtype.val_injective
    (fun e => by
      obtain ⟨g, hg, he⟩ := (hE e).1 e.2
      rw [Submodule.subtype_apply, ← he]
      exact hL.hom d hd g hg)
    (X.comap E.subtype) (fun i => ⟨ld d (h i), (hE _).2 ⟨h i, (hh i).2, rfl⟩⟩)
    (fun i => (hX _).2 ⟨h i, hh i, rfl⟩) (LinearIndependent.of_comp E.subtype hi) j hj hlj
  obtain ⟨x, hx, hxa⟩ := (hX _).1 ha
  choose y hy hyb using fun t : Fin R => (hX _).1 (hb t)
  refine ⟨fun t => iteratedLeftCommutator x j (y t), fun t =>
    ⟨iteratedLeftCommutator_mem hx.1 (hy t).1 j, (leadingForm_iteratedLeftCommutator l hL hd hx.2 (hy t).2 j).1⟩, ?_⟩
  convert hind using 3 with t π
  rw [map_iteratedLeftCommutator, (leadingForm_iteratedLeftCommutator l hL hd (hK _ _ hx.2) (hK _ _ (hy t).2) j).2,
    Submodule.subtype_apply, Submodule.subtype_apply, hρ π a x hx.2 hxa,
    hρ π (b t) (y t) (hy t).2 (hyb t)]

theorem exists_common_degree_eq_mul_succ {ι : Type} [Finite ι] (d : ι → ℕ) (hd : ∀ i : ι, 1 ≤ d i) (p n : ℕ) :
    ∃ m : ℕ, n + 1 ≤ m ∧ ∀ i : ι, ∃ j : ℕ, p ≤ j ∧ (l - 1) ∣ (j + 1) ∧ m = d i * (j + 1) := by
  have := Fintype.ofFinite ι
  have hl : 1 ≤ l - 1 := by have := (Fact.out : l.Prime).two_le; omega
  have hD : 0 < ∏ i : ι, d i := Finset.prod_pos fun i _ => hd i
  refine ⟨(∏ i : ι, d i) * ((l - 1) * (p + n + 1)), ?_, fun i => ?_⟩
  · calc n + 1 ≤ 1 * (1 * (p + n + 1)) := by omega
      _ ≤ _ := Nat.mul_le_mul hD (Nat.mul_le_mul hl le_rfl)
  · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hq1 : 1 ≤ q := by
      rw [hq] at hD
      exact Nat.pos_of_mul_pos_left hD
    have h1 : 1 * (1 * (p + n + 1)) ≤ q * ((l - 1) * (p + n + 1)) :=
      Nat.mul_le_mul hq1 (Nat.mul_le_mul hl le_rfl)
    refine ⟨q * ((l - 1) * (p + n + 1)) - 1, by omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact Dvd.dvd.mul_left (dvd_mul_right _ _) q
    · rw [Nat.sub_add_cancel (by omega), hq, mul_assoc]

theorem invariantCentralSubgroupOfLeadingForms_of_bracketNorms (hB1 : NonProcyclicManyLeadingForms l) (hB2 : IteratedBracketNorms l) (hD : ClassDuality l) (hC : CharacteristicSubgroupsCofinal) :
    AssemblyStatement l := by
  intro G _ _ _ _ _ _ Φ _ act N ι _ _ B U Y wt K ld hW hL hG hNn hl hN hc hB hU
  have hfin : Finite (Φ ⧸ N) :=
    Subgroup.index_ne_zero_iff_finite.1 fun h => hl (h ▸ dvd_zero l)
  have hft := Fintype.ofFinite (Φ ⧸ N)
  obtain ⟨R', hR'⟩ := exists_linearIndependent_norm_leadingForm l hB2 hl (Nat.card ι) hW hL hN hc
  choose d h hd hh hi using fun i : ι =>
    hB1 G Y wt K ld hW hL (B i) (hB i).1 (hB i).2.1 (hB i).2.2 R'
  obtain ⟨n, hn⟩ := lead_exists_filtration_le_of_isOpen l hL hU
  obtain ⟨m, hm, hj⟩ := exists_common_degree_eq_mul_succ l d hd (2 * N.index) n
  have hm1 : 1 ≤ m := by omega
  choose j hj1 hj2 hj3 using hj
  choose c hc1 hc2 using fun i : ι =>
    hR' (B i) (d i) (h i) (hd i) (hh i) (hi i) (j i) m (hj1 i) (hj2 i) (hj3 i)
  obtain ⟨f, hf⟩ := hD (T l Y) ι (Nat.card ι)
    (fun i t => ∑ π : Φ ⧸ N, ld m (act π.out (c i t)))
    (Nat.lt_pow_self (Fact.out : l.Prime).one_lt) hc2
  obtain ⟨U', hU1, hU2, hU3⟩ := exists_open_subgroup_mem_filtration_succ l hW hL hm1 hU
  obtain ⟨V, hV1, hV2, hV3, hV4⟩ := hC G hG U' hU1
  have hK : ∀ k : ℕ, 1 ≤ k → ∀ π : Φ, ∀ g ∈ K k, act π g ∈ K k := fun k hk π g hg =>
    hL.char (act π).toMonoidHom (hc π) k hk g hg
  refine exists_central_subgroup_of_invariant_form l act B U (K m) V (fun g => f (∑ π : Φ ⧸ N, ld m (act π.out g)))
    (hL.normal m hm1) hV2 ((lead_filtration_antitone l hL (by omega) hm).trans hn) (hV3.trans hU2) hV1 ?_ ?_
    (hK m hm1) ?_ (fun π x hx => hV4 (act π).toMonoidHom (hc π) x hx) ?_ ?_
  · intro x hx y hy
    rw [← map_add, ← Finset.sum_add_distrib]
    refine congrArg f (Finset.sum_congr rfl fun π _ => ?_)
    rw [map_mul, hL.add m hm1 _ (hK m hm1 _ x hx) _ (hK m hm1 _ y hy)]
  · intro g hg x
    refine congrArg f (Finset.sum_congr rfl fun π _ => ?_)
    rw [map_mul, map_mul, map_inv, hL.conj m hm1 _ (hK m hm1 _ g hg)]
  · intro σ g hg
    refine congrArg f (Fintype.sum_equiv (Equiv.mulRight (σ : Φ ⧸ N)) _ _ fun π => ?_)
    rw [← MulAut.mul_apply, ← map_mul]
    exact leadingForm_act_eq_of_quotient_eq l hL hN hc hm1 (by simp) hg
  · intro x hx hxK
    have h1 := hU3 x (hV3 hx) hxK
    rw [Finset.sum_eq_zero fun π _ =>
      (hL.ker m hm1 _ (hK m hm1 _ x hxK)).2 (hK (m + 1) (by omega) _ x h1), map_zero]
  · intro i
    obtain ⟨t, ht⟩ := hf i
    exact ⟨c i t, (hc1 i t).1, (hc1 i t).2, ht⟩

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
