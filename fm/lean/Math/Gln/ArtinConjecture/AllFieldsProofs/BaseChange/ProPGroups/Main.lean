import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ProPGroups.SerreLemma
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ProPGroups.CentralFiltration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ProPGroupOfLevel
open ArtinSoluble ArtinAllFields ArtinAllFields.EisensteinLadder IsLocalRing
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

def IsMember (S : F.Lev) (U : Subgroup (𝔾 p)) : Prop := IsGalPExt p F.G U ∧ UnramOutside F.G U S.set

theorem isMember_top (S : F.Lev) : IsMember S F.G :=
  ⟨⟨F.K.isOpen', le_rfl, fun _ hh _ hu => mul_mem (mul_mem hh hu) (inv_mem hh), ⟨0, fun h hh => by simpa using hh⟩⟩,
    fun _ _ => inf_le_right⟩

theorem IsMember.inf {U V : Subgroup (𝔾 p)} (hU : IsMember S U) (hV : IsMember S V) : IsMember S (U ⊓ V) := by
  refine ⟨⟨hU.1.isOpen.inter hV.1.isOpen, inf_le_left.trans hU.1.le,
    fun h hh u hu => ⟨hU.1.conj_mem h hh u hu.1, hV.1.conj_mem h hh u hu.2⟩, ?_⟩, fun w hw => le_inf (hU.2 w hw) (hV.2 w hw)⟩
  obtain ⟨m, hm⟩ := hU.1.pow_mem
  obtain ⟨n, hn⟩ := hV.1.pow_mem
  refine ⟨m + n, fun h hh => ⟨?_, ?_⟩⟩
  · rw [pow_add, pow_mul]; exact U.pow_mem (hm h hh) _
  · rw [pow_add, mul_comm, pow_mul]; exact V.pow_mem (hn h hh) _

theorem pKer_le_member {U : Subgroup (𝔾 p)} (hU : IsMember S U) : pKer S ≤ U := sInf_le hU

theorem pKer_closed (S : F.Lev) : IsClosed (pKer S : Set (𝔾 p)) := by
  rw [pKer, Subgroup.coe_sInf]
  exact isClosed_biInter fun U hU => U.isClosed_of_isOpen hU.1.isOpen

theorem pKer_normal (S : F.Lev) : ((pKer S).subgroupOf F.G).Normal := by
  refine ⟨fun u hu g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hu ⊢
  simp only [pKer, Subgroup.mem_sInf] at hu ⊢
  exact fun U hU => hU.1.conj_mem g g.2 u (hu U hU)

theorem pKer_subgroupOf_closed (S : F.Lev) : IsClosed (((pKer S).subgroupOf F.G : Subgroup F.G) : Set F.G) :=
  (pKer_closed S).preimage continuous_subtype_val

theorem exists_member_le {U : Subgroup (𝔾 p)} (hU : IsOpen (U : Set (𝔾 p))) (h : pKer S ≤ U) :
    ∃ L, IsMember S L ∧ L ≤ U := by
  classical
  let M := {L : Subgroup (𝔾 p) // IsMember S L}
  obtain ⟨t, ht⟩ := (hU.isClosed_compl.isCompact).elim_finite_subfamily_closed (fun L : M => (L.1 : Set (𝔾 p)))
    (fun L => L.1.isClosed_of_isOpen L.2.1.isOpen) (by
      refine Set.disjoint_iff_inter_eq_empty.2 <| Set.eq_empty_of_forall_notMem fun g hg => hg.1 (h ?_)
      simp only [pKer, Subgroup.mem_sInf]
      exact fun L hL => Set.mem_iInter.1 hg.2 ⟨L, hL⟩)
  have : ∀ s : Finset M, ∃ L, IsMember S L ∧ ∀ V ∈ s, L ≤ V.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, isMember_top S, by simp⟩
    | insert V s _ ih =>
      obtain ⟨L, hL, hs⟩ := ih
      exact ⟨L ⊓ V.1, hL.inf V.2, Finset.forall_mem_insert _ _ _ |>.2 ⟨inf_le_right, fun W hW => inf_le_left.trans (hs W hW)⟩⟩
  obtain ⟨L, hL, hs⟩ := this t
  refine ⟨L, hL, fun g hg => ?_⟩
  by_contra hgU
  exact Set.eq_empty_iff_forall_notMem.1 ht.inter_eq g ⟨hgU, Set.mem_iInter₂.2 fun V hV => hs V hV hg⟩

theorem exists_member_le_of_open {U : Subgroup F.G} (hU : IsOpen (U : Set F.G)) (h : (pKer S).subgroupOf F.G ≤ U) :
    ∃ L, IsMember S L ∧ L.subgroupOf F.G ≤ U := by
  have ho : IsOpen (((U.map F.G.subtype : Subgroup (𝔾 p))) : Set (𝔾 p)) := F.K.isOpen'.isOpenMap_subtype_val _ hU
  have hle : pKer S ≤ U.map F.G.subtype := fun g hg =>
    ⟨⟨g, pKer_le_member (isMember_top S) hg⟩, h hg, rfl⟩
  obtain ⟨L, hL, hLU⟩ := exists_member_le ho hle
  refine ⟨L, hL, fun g hg => ?_⟩
  obtain ⟨u, hu, e⟩ := hLU hg
  rwa [← Subtype.ext e]

theorem isProP_pKer (S : F.Lev) : IsProP p ((pKer S).subgroupOf F.G) := by
  intro U _ hU h
  obtain ⟨L, hL, hLU⟩ := exists_member_le_of_open hU h
  obtain ⟨n, hn⟩ := hL.1.pow_mem
  exact ⟨n, fun g => hLU (show ((g ^ p ^ n : F.G) : 𝔾 p) ∈ L by simpa using hn g g.2)⟩

theorem compactSpace_G (F : Fld E) : CompactSpace F.G :=
  isCompact_iff_compactSpace.1 (F.G.isClosed_of_isOpen F.K.isOpen').isCompact

theorem gens (S : F.Lev) : ∃ (r : ℕ) (a : Fin r → F.G),
    (Subgroup.closure (Set.range a) ⊔ (pKer S).subgroupOf F.G).topologicalClosure = ⊤ := by
  have := compactSpace_G F
  have := pKer_normal S
  obtain ⟨s, hsK, hs⟩ := exists_generators (K := F.K) S.isLevel.1
  let a : Fin (Fintype.card s) → F.G := fun i => ⟨((Fintype.equivFin s).symm i).1, hsK _ ((Fintype.equivFin s).symm i).2⟩
  refine ⟨_, a, eq_top_iff.2 fun g _ => ?_⟩
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff]
  intro U hU hgU
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.preimage (continuous_const_mul g)) (show g * 1 ∈ U by rwa [mul_one])
  have : W.toSubgroup.Normal := W.isNormal'
  obtain ⟨L, hL, hLU⟩ := exists_member_le_of_open (S := S)
    (U := (pKer S).subgroupOf F.G ⊔ W.toSubgroup) (Subgroup.isOpen_mono le_sup_right W.isOpen') le_sup_left
  have hgen := hs ⟨L, hL.1.isOpen⟩ hL.1 hL.2
  have key : Subgroup.closure (s : Set (𝔾 p)) ⊔ L ≤
      ((Subgroup.closure (Set.range a) ⊔ (pKer S).subgroupOf F.G) ⊔ W.toSubgroup).map F.G.subtype := by
    refine sup_le ((Subgroup.closure_le _).2 fun u hu => ?_) fun u hu => ?_
    · exact ⟨a (Fintype.equivFin s ⟨u, hu⟩), Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨_, rfl⟩)), by simp [a]⟩
    · refine ⟨⟨u, hL.1.le hu⟩, ?_, rfl⟩
      rw [sup_assoc]; exact Subgroup.mem_sup_right (hLU hu)
  obtain ⟨u, hu, e⟩ := key (hgen.ge g.2)
  rw [Subtype.ext e] at hu
  rw [Subgroup.mul_normal] at hu
  obtain ⟨z, hz, w, hw, rfl⟩ := hu
  refine ⟨z, ?_, hz⟩
  have := hW (W.toSubgroup.inv_mem hw)
  simpa using this

theorem has {M : Type} [CommGroup M] (χ : F.G →* M) (h : ∀ g : F.G, ↑g ∈ pKer S → χ g = 1) : S.Has χ := by
  have := compactSpace_G F
  have := pKer_normal S
  obtain ⟨r, a, ha⟩ := gens S
  set P := (pKer S).subgroupOf F.G
  have hD := isClosed_sup_commutator (pKer_subgroupOf_closed S) (isProP_pKer S) ha
  have hχ : P ⊔ commutator F.G ≤ χ.ker := sup_le (fun g hg => h g hg) (Subgroup.commutator_le.2 fun g _ u _ => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _))
  intro g hg
  refine hχ ?_
  by_contra hgD
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hD.isOpen_compl.preimage (continuous_const_mul g)) (show g * 1 ∉ P ⊔ commutator F.G by rwa [mul_one])
  have : W.toSubgroup.Normal := W.isNormal'
  let U : Subgroup F.G := (P ⊔ commutator F.G) ⊔ W.toSubgroup
  have hUo : IsOpen (U : Set F.G) := Subgroup.isOpen_mono le_sup_right W.isOpen'
  obtain ⟨L, hL, hLU⟩ := exists_member_le_of_open hUo (le_sup_left.trans le_sup_left)
  have hU : clKer F.G S.set ≤ U := by
    refine sInf_le ⟨hUo, le_sup_right.trans le_sup_left, ?_, fun w hw u hu => hLU (hL.2 w hw ⟨hu, u.2⟩)⟩
    obtain ⟨n, hn⟩ := hL.1.pow_mem
    exact ⟨n, fun u => hLU (show ((u ^ p ^ n : F.G) : 𝔾 p) ∈ L by simpa using hn u u.2)⟩
  have hgU : g ∈ ((P ⊔ commutator F.G) ⊔ W.toSubgroup : Subgroup F.G) := hU hg
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hgU
  obtain ⟨d, hd, w, hw, rfl⟩ := hgU
  refine hW (W.toSubgroup.inv_mem hw) ?_
  simpa using hd

variable {A B C ι : Type} [CommRing A] [CA.IsCNL A] [Ring B] [Algebra A B] [CommRing C] [Algebra A C] [Finite ι]

theorem exists_alg {Γ : Type} [Group Γ] (x : Γ →* B) (fg : (Submodule.span A (Set.range x)).FG) (π : ι → B →ₐ[A] C)
    (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) :
    ∃ (B₀ : Subalgebra A B) (x₀ : Γ →* B₀) (π₀ : ι → B₀ →ₐ[A] C), Module.Finite A B₀ ∧
      B₀.toSubmodule = Submodule.span A (Set.range x) ∧ (∀ g, (x₀ g : B) = x g) ∧
      (∀ b, (∀ i, π₀ i b = 0) → IsNilpotent b) ∧ ∀ i g, ∃ a ∈ maximalIdeal A, π₀ i (x₀ g) = 1 + algebraMap A C a := by
  set N := Submodule.span A (Set.range x) with hN
  let B₀ := N.toSubalgebra (Submodule.subset_span ⟨1, map_one x⟩) fun u v hu hv => by
    have h1 : N * N ≤ N := by
      rw [hN, Submodule.span_mul_span]
      refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨g', rfl⟩, rfl⟩
      exact ⟨g * g', map_mul x g g'⟩
    exact h1 (Submodule.mul_mem_mul hu hv)
  have hB : B₀.toSubmodule = N := Submodule.toSubalgebra_toSubmodule _ _ _
  refine ⟨B₀, x.codRestrict B₀ fun g => Submodule.subset_span ⟨g, rfl⟩, fun i => (π i).comp B₀.val,
    Module.Finite.iff_fg.2 (hB ▸ fg), hB, fun g => rfl, fun b hb => ?_, fun i g => one i g⟩
  obtain ⟨n, hn⟩ := nil (b : B) fun i => hb i
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

theorem smul_mem_coe (B₀ : Subalgebra A B) (I : Ideal A) (b : B₀) :
    (b : B) ∈ I • B₀.toSubmodule ↔ b ∈ I • (⊤ : Submodule A B₀) := by
  have e : I • B₀.toSubmodule = (I • (⊤ : Submodule A B₀)).map B₀.val.toLinearMap := by
    rw [Submodule.map_smul'']
    congr 1
    ext u; exact ⟨fun hu => ⟨⟨u, hu⟩, trivial, rfl⟩, fun ⟨v, _, e⟩ => e ▸ v.2⟩
  rw [e]
  exact ⟨fun ⟨v, hv, e⟩ => Subtype.ext e ▸ hv, fun hb => ⟨b, hb, rfl⟩⟩

theorem smul_top_mul {R : Type} [Ring R] [Algebra A R] (I : Ideal A) {u : R} (hu : u ∈ I • (⊤ : Submodule A R)) (v : R) :
    u * v ∈ I • (⊤ : Submodule A R) ∧ v * u ∈ I • (⊤ : Submodule A R) := by
  induction hu using Submodule.smul_induction_on' with
  | smul c hc u _ =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem_smul hc trivial, Submodule.smul_mem_smul hc trivial⟩
  | add u _ w _ hu hw =>
    rw [add_mul, mul_add]
    exact ⟨add_mem hu.1 hw.1, add_mem hu.2 hw.2⟩

def congr' {Γ R : Type} [Group Γ] [Ring R] [Algebra A R] (x : Γ →* R) (I : Ideal A) : Subgroup Γ where
  carrier := {g | x g - 1 ∈ I • (⊤ : Submodule A R)}
  one_mem' := by
    show x 1 - 1 ∈ I • (⊤ : Submodule A R)
    rw [map_one, sub_self]; exact zero_mem _
  mul_mem' := by
    intro g h hg hh
    show x (g * h) - 1 ∈ I • (⊤ : Submodule A R)
    rw [map_mul, show x g * x h - 1 = x g * (x h - 1) + (x g - 1) by noncomm_ring]
    exact add_mem (smul_top_mul I hh (x g)).2 hg
  inv_mem' := by
    intro g hg
    show x g⁻¹ - 1 ∈ I • (⊤ : Submodule A R)
    rw [show x g⁻¹ - 1 = -(x g⁻¹ * (x g - 1)) by rw [mul_sub, ← map_mul, inv_mul_cancel, map_one, mul_one, neg_sub]]
    exact neg_mem (smul_top_mul I hg _).2

theorem congr'_normal {Γ R : Type} [Group Γ] [Ring R] [Algebra A R] (x : Γ →* R) (I : Ideal A) : (congr' x I).Normal := by
  refine ⟨fun u hu g => ?_⟩
  show x (g * u * g⁻¹) - 1 ∈ I • (⊤ : Submodule A R)
  rw [show x (g * u * g⁻¹) - 1 = x g * (x u - 1) * x g⁻¹ by
    rw [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  exact (smul_top_mul I (smul_top_mul I hu (x g)).2 _).1

theorem isCont (hp : (p : A) ∈ maximalIdeal A) (x : F.G →* B) (hx : ∀ g : F.G, ↑g ∈ pKer S → x g = 1)
    (fg : (Submodule.span A (Set.range x)).FG) (π : ι → B →ₐ[A] C) (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) : IsCont A x := by
  have := compactSpace_G F
  have := pKer_normal S
  have : IsLocalRing A := CA.IsCNL.isLocalRing
  have : IsNoetherianRing A := CA.IsCNL.isNoetherianRing
  obtain ⟨B₀, x₀, π₀, hfin, hB, hx₀, nil₀, one₀⟩ := exists_alg x fg π nil one
  obtain ⟨K, h0, hker, hle, hc, hpow, hn⟩ := exists_chain hp x₀ π₀ nil₀ one₀
  obtain ⟨r, a, ha⟩ := gens S
  have hPK : ∀ k, (pKer S).subgroupOf F.G ≤ K k := fun k g hg =>
    hker k g (Subtype.ext ((hx₀ g).trans (hx g hg)))
  have hopen : ∀ k, IsOpen (K k : Set F.G) := by
    intro k
    induction k with
    | zero => rw [h0]; exact isOpen_univ
    | succ k ih => exact isOpen_step (pKer_subgroupOf_closed S) (isProP_pKer S) ha ih (hPK k) (hPK _) (hle k) (hc k) (hpow k)
  refine ⟨Submodule.span A (Set.range x), fg, fun t => Submodule.subset_span ⟨t, rfl⟩, fun n t => ?_⟩
  obtain ⟨k, hk⟩ := hn n
  have : ∀ᶠ t' in nhds t, t⁻¹ * t' ∈ K k :=
    ((hopen k).preimage (continuous_const_mul t⁻¹)).mem_nhds (show t⁻¹ * t ∈ K k by rw [inv_mul_cancel]; exact one_mem _)
  refine this.mono fun t' ht => ?_
  have h1 := (smul_top_mul _ (hk _ ht) (x₀ t)).2
  rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left] at h1
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, ← hB, ← hx₀, ← hx₀]
  exact (smul_mem_coe B₀ _ (x₀ t' - x₀ t)).2 h1

theorem eq_one (hp : (p : A) ∈ maximalIdeal A) (x : F.G →* B) (hc : IsCont A x)
    (hx : ∀ g ∈ inertiaOff F.G S.set, x g = 1) (π : ι → B →ₐ[A] C) (nil : ∀ b, (∀ i, π i b = 0) → IsNilpotent b)
    (one : ∀ i g, ∃ a ∈ maximalIdeal A, π i (x g) = 1 + algebraMap A C a) {g : F.G} (hg : ↑g ∈ pKer S) : x g = 1 := by
  have : IsLocalRing A := CA.IsCNL.isLocalRing
  have : IsNoetherianRing A := CA.IsCNL.isNoetherianRing
  obtain ⟨N, hN, hxN, hcont⟩ := hc
  have : Module.Finite A N := Module.Finite.iff_fg.2 hN
  have hsN : Submodule.span A (Set.range x) ≤ N := Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact hxN t)
  have hfg : (Submodule.span A (Set.range x)).FG := by
    have h := IsNoetherian.noetherian ((Submodule.span A (Set.range x)).comap N.subtype)
    have e := h.map N.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hsN] at e
  obtain ⟨B₀, x₀, π₀, hfin, hB, hx₀, nil₀, one₀⟩ := exists_alg x hfg π nil one
  obtain ⟨K, h0, -, -, -, hpow, hn⟩ := exists_chain hp x₀ π₀ nil₀ one₀
  obtain ⟨c, hAR⟩ := Ideal.exists_pow_inf_eq_pow_smul (maximalIdeal A) (B₀.toSubmodule.comap N.subtype)
  have hmem : ∀ n, x₀ g - 1 ∈ maximalIdeal A ^ n • (⊤ : Submodule A B₀) := by
    intro n
    let U := congr' x₀ (maximalIdeal A ^ n)
    have hev : ∀ᶠ t' in nhds (1 : F.G), t' ∈ U := by
      have h := hcont (n + c) 1
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at h
      refine h.mono fun t' ht => ?_
      rw [map_one] at ht
      show x₀ t' - 1 ∈ maximalIdeal A ^ n • (⊤ : Submodule A B₀)
      rw [← smul_mem_coe]
      have hz : (x₀ t' : B) - 1 = x t' - 1 := by rw [hx₀]
      let z : N := ⟨x t' - 1, sub_mem (hxN t') (by simpa using hxN 1)⟩
      have h1 : z ∈ maximalIdeal A ^ (n + c) • (⊤ : Submodule A N) := by
        have e : maximalIdeal A ^ (n + c) • N = (maximalIdeal A ^ (n + c) • (⊤ : Submodule A N)).map N.subtype := by
          rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
        rw [e] at ht
        obtain ⟨u, hu, eu⟩ := ht
        rwa [show z = u from Subtype.ext eu.symm]
      have h2 : z ∈ B₀.toSubmodule.comap N.subtype := by
        show x t' - 1 ∈ B₀.toSubmodule
        rw [← hx₀]; exact (x₀ t' - 1).2
      have h3 : z ∈ maximalIdeal A ^ n • (maximalIdeal A ^ c • (⊤ : Submodule A N) ⊓ B₀.toSubmodule.comap N.subtype) := by
        have := (hAR (n + c) (Nat.le_add_left c n)).le (show z ∈ maximalIdeal A ^ (n + c) • ⊤ ⊓ B₀.toSubmodule.comap N.subtype from ⟨h1, h2⟩)
        rwa [Nat.add_sub_cancel] at this
      have h4 := Submodule.mem_map_of_mem (f := N.subtype) (Submodule.smul_mono le_rfl inf_le_right h3)
      rw [Submodule.map_smul''] at h4
      have h5 := Submodule.smul_mono le_rfl (Submodule.map_comap_le _ _) h4
      show (x₀ t' : B) - 1 ∈ _
      rw [hz]; exact h5
    have hUo : IsOpen (U : Set F.G) := U.isOpen_of_mem_nhds (g := 1) hev
    have hUn : U.Normal := congr'_normal x₀ _
    have hU' : IsMember S (U.map F.G.subtype) := by
      refine ⟨⟨F.K.isOpen'.isOpenMap_subtype_val _ hUo, Subgroup.map_subtype_le U, ?_, ?_⟩, fun w hw u hu => ?_⟩
      · rintro h hh _ ⟨u, hu, rfl⟩
        exact ⟨⟨h, hh⟩ * u * ⟨h, hh⟩⁻¹, hUn.conj_mem u hu _, rfl⟩
      · obtain ⟨k, hk⟩ := hn n
        refine ⟨k, fun h hh => ⟨⟨h, hh⟩ ^ p ^ k, hk _ ?_, rfl⟩⟩
        clear hk
        induction k with
        | zero => rw [h0]; trivial
        | succ k ih => rw [pow_succ, pow_mul]; exact hpow k _ ih
      · refine ⟨⟨u, hu.2⟩, ?_, rfl⟩
        show x₀ ⟨u, hu.2⟩ - 1 ∈ maximalIdeal A ^ n • (⊤ : Submodule A B₀)
        rw [show x₀ ⟨u, hu.2⟩ = 1 from Subtype.ext ((hx₀ _).trans (hx _ ⟨w, hw, hu.1⟩)), sub_self]
        exact zero_mem _
    obtain ⟨u, hu, e⟩ := pKer_le_member hU' hg
    rwa [← Subtype.ext e]
  have h : x₀ g - 1 ∈ ⨅ n, maximalIdeal A ^ n • (⊤ : Submodule A B₀) := Submodule.mem_iInf _ |>.2 hmem
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top, Submodule.mem_bot, sub_eq_zero] at h
  rw [← hx₀, h]; rfl

end ArtinAllFieldsProofs.ProPGroupOfLevel
