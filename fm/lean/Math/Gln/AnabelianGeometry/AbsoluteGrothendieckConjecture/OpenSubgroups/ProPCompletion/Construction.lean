import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Statement

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂

open Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime] (Ga : Type) [Group Ga]

def co_Idx : Type :=
  {N : Subgroup Ga // N.Normal ∧ ∃ n : ℕ, N.index = p ^ n}

instance co_Idx_normal (N : co_Idx p Ga) : N.1.Normal := N.2.1

def co_Q (N : co_Idx p Ga) : Type := Ga ⧸ N.1

instance (N : co_Idx p Ga) : Group (co_Q p Ga N) :=
  inferInstanceAs (Group (Ga ⧸ N.1))

instance (N : co_Idx p Ga) : TopologicalSpace (co_Q p Ga N) := ⊥

instance (N : co_Idx p Ga) : DiscreteTopology (co_Q p Ga N) := ⟨rfl⟩

instance (N : co_Idx p Ga) : Finite (co_Q p Ga N) := by
  obtain ⟨n, hn⟩ := N.2.2
  have hc : Nat.card (Ga ⧸ N.1) = p ^ n := hn
  exact Nat.finite_of_card_ne_zero (α := Ga ⧸ N.1)
    (by rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

def co_diag : Ga →* ∀ N : co_Idx p Ga, co_Q p Ga N :=
  MonoidHom.pi fun N => (QuotientGroup.mk' N.1 : Ga →* Ga ⧸ N.1)

def co_F : Subgroup (∀ N : co_Idx p Ga, co_Q p Ga N) := (co_diag p Ga).range.topologicalClosure

theorem co_F_coe : (co_F p Ga : Set (∀ N : co_Idx p Ga, co_Q p Ga N)) =
    closure (Set.range (co_diag p Ga)) := by
  rw [co_F, Subgroup.topologicalClosure_coe, MonoidHom.coe_range]

theorem co_diag_mem (g : Ga) : co_diag p Ga g ∈ co_F p Ga :=
  Subgroup.le_topologicalClosure _ (MonoidHom.mem_range.2 ⟨g, rfl⟩)

def co_j : Ga →* co_F p Ga := (co_diag p Ga).codRestrict _ (co_diag_mem p Ga)

def proPCompletionProj (N : co_Idx p Ga) : co_F p Ga →* co_Q p Ga N :=
  (Pi.evalMonoidHom (fun M : co_Idx p Ga => co_Q p Ga M) N).comp (co_F p Ga).subtype

theorem proPCompletionProj_of (N : co_Idx p Ga) (g : Ga) :
    proPCompletionProj p Ga N (co_j p Ga g) = (QuotientGroup.mk g : Ga ⧸ N.1) := rfl

theorem continuous_proPCompletionProj (N : co_Idx p Ga) : Continuous (proPCompletionProj p Ga N : co_F p Ga → co_Q p Ga N) :=
  (continuous_apply N).comp continuous_subtype_val

theorem isLocallyConstant_proPCompletionProj (N : co_Idx p Ga) : IsLocallyConstant (proPCompletionProj p Ga N : co_F p Ga → co_Q p Ga N) :=
  (IsLocallyConstant.iff_continuous _).2 (continuous_proPCompletionProj p Ga N)

instance co_compact : CompactSpace (co_F p Ga) := by
  have : IsClosed ((co_F p Ga : Set (∀ N : co_Idx p Ga, co_Q p Ga N))) := by
    rw [co_F_coe]; exact isClosed_closure
  exact isCompact_iff_compactSpace.1 this.isCompact

theorem co_j_dense : DenseRange (co_j p Ga) := by
  intro u
  have hI : IsInducing (Subtype.val : co_F p Ga → ∀ N : co_Idx p Ga, co_Q p Ga N) :=
    Topology.IsEmbedding.subtypeVal.isInducing
  rw [hI.closure_eq_preimage_closure_image, Set.mem_preimage]
  have him : Subtype.val '' Set.range (co_j p Ga) = Set.range (co_diag p Ga) := by
    rw [← Set.range_comp]; rfl
  rw [him]
  have hu : (u : ∀ K : co_Idx p Ga, co_Q p Ga K) ∈ (co_F p Ga : Set (∀ K : co_Idx p Ga, co_Q p Ga K)) :=
    u.2
  rw [co_F_coe] at hu
  exact hu

theorem proPCompletion_proj_compatible {M N : co_Idx p Ga} (h : M.1 ≤ N.1) (u : co_F p Ga) :
    proPCompletionProj p Ga N u = QuotientGroup.map M.1 N.1 (MonoidHom.id _) h (proPCompletionProj p Ga M u) := by
  let f1 : (∀ K : co_Idx p Ga, co_Q p Ga K) → co_Q p Ga N := fun v => v N
  let f2 : (∀ K : co_Idx p Ga, co_Q p Ga K) → co_Q p Ga N := fun v =>
    (QuotientGroup.map M.1 N.1 (MonoidHom.id _) h (v M : Ga ⧸ M.1) : co_Q p Ga N)
  have hc1 : Continuous f1 := continuous_apply N
  have hc2 : Continuous f2 := continuous_of_discreteTopology.comp (continuous_apply M)
  have hcl : IsClosed {v | f1 v = f2 v} := isClosed_eq hc1 hc2
  have hsub : Set.range (co_diag p Ga) ⊆ {v | f1 v = f2 v} := by
    rintro _ ⟨g, rfl⟩
    rfl
  have hu : (u : ∀ K : co_Idx p Ga, co_Q p Ga K) ∈ (co_F p Ga : Set (∀ K : co_Idx p Ga, co_Q p Ga K)) :=
    u.2
  rw [co_F_coe] at hu
  exact closure_minimal hsub hcl hu

theorem co_ker_idx {P : Type} [Group P] [Finite P] (hP : IsPGroup p P)
    (f : Ga →* P) : ∃ n : ℕ, f.ker.index = p ^ n := by
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p)).1 hP
  have hd : f.ker.index ∣ p ^ m := by
    rw [Subgroup.index_ker, ← hm]; exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
  exact ⟨i, hi⟩

theorem co_exists {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (f0 : Ga →* P) :
    ∃ f : co_F p Ga →* P, IsLocallyConstant f ∧ ∀ g, f (co_j p Ga g) = f0 g := by
  let N : co_Idx p Ga := ⟨f0.ker, inferInstance, co_ker_idx p Ga hP f0⟩
  let f : co_F p Ga →* P := (QuotientGroup.kerLift f0).comp (proPCompletionProj p Ga N)
  refine ⟨f, (isLocallyConstant_proPCompletionProj p Ga N).comp _, fun g => ?_⟩
  show QuotientGroup.kerLift f0 (proPCompletionProj p Ga N (co_j p Ga g)) = f0 g
  rw [proPCompletionProj_of, QuotientGroup.kerLift_mk]

theorem co_unique {P : Type} [Group P] (f g : co_F p Ga →* P) (hf : IsLocallyConstant f)
    (hg : IsLocallyConstant g) (hfg : f.comp (co_j p Ga) = g.comp (co_j p Ga)) : f = g := by
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have hfc : Continuous f := (IsLocallyConstant.iff_continuous _).1 hf
  have hgc : Continuous g := (IsLocallyConstant.iff_continuous _).1 hg
  have := (co_j_dense p Ga).equalizer hfc hgc (by
    funext γ
    exact congrArg (fun h : Ga →* P => h γ) hfg)
  exact MonoidHom.ext (congrFun this)

theorem co_open_idx (N : Subgroup (co_F p Ga)) (hN : IsOpen (N : Set (co_F p Ga))) :
    ∃ n : ℕ, N.index = p ^ n := by
  classical
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 hN
  have h1 : (1 : ∀ K : co_Idx p Ga, co_Q p Ga K) ∈ O := by
    have : (1 : co_F p Ga) ∈ (N : Set (co_F p Ga)) := N.one_mem
    rw [← hON] at this
    exact this
  obtain ⟨I, U, hU, hIU⟩ := isOpen_pi_iff.1 hO 1 h1
  let q : Ga →* ∀ M : I, Ga ⧸ (M : co_Idx p Ga).1 :=
    MonoidHom.pi fun M => QuotientGroup.mk' (M : co_Idx p Ga).1
  have hPp : IsPGroup p (∀ M : I, Ga ⧸ (M : co_Idx p Ga).1) := by
    have hcard : ∀ M : I, Nat.card (Ga ⧸ (M : co_Idx p Ga).1) =
        p ^ (M : co_Idx p Ga).2.2.choose := fun M => (M : co_Idx p Ga).2.2.choose_spec
    refine IsPGroup.of_card (n := ∑ M : I, (M : co_Idx p Ga).2.2.choose) ?_
    rw [Nat.card_pi, Finset.prod_congr rfl (fun M _ => hcard M), Finset.prod_pow_eq_pow_sum]
  have : Finite (∀ M : I, Ga ⧸ (M : co_Idx p Ga).1) := by
    have : ∀ M : I, Finite (Ga ⧸ (M : co_Idx p Ga).1) := fun M =>
      inferInstanceAs (Finite (co_Q p Ga M))
    infer_instance
  let N0 : co_Idx p Ga := ⟨q.ker, inferInstance, co_ker_idx p Ga hPp q⟩
  have hle : ∀ M : I, N0.1 ≤ (M : co_Idx p Ga).1 := by
    intro M g hg
    have : q g M = 1 := by rw [MonoidHom.mem_ker.1 hg]; rfl
    exact (QuotientGroup.eq_one_iff g).1 this
  have hker : (proPCompletionProj p Ga N0).ker ≤ N := by
    intro u hu
    have hu1 : proPCompletionProj p Ga N0 u = 1 := hu
    have hmem : (u : ∀ K : co_Idx p Ga, co_Q p Ga K) ∈ O := by
      refine hIU fun M hM => ?_
      have hc := proPCompletion_proj_compatible p Ga (hle ⟨M, hM⟩) u
      rw [hu1] at hc
      have : (u : ∀ K : co_Idx p Ga, co_Q p Ga K) M = 1 := hc.trans (map_one _)
      rw [this]
      exact (hU M hM).2
    have : u ∈ (N : Set (co_F p Ga)) := by rw [← hON]; exact hmem
    exact this
  obtain ⟨i, hi⟩ := N0.2.2
  have hd : N.index ∣ p ^ i := by
    refine (Subgroup.index_dvd_of_le hker).trans ?_
    rw [Subgroup.index_ker, ← hi]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
  exact ⟨k, hk⟩

theorem proP_proPCompletion : AbsoluteGrothendieck.SecondMomentDistributions.ProP p (co_F p Ga) := fun N hN _ => co_open_idx p Ga N hN

def co_up (F : Type) [Group F] : F →* (⊤ : Subgroup F) where
  toFun x := ⟨x, Subgroup.mem_top x⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem co_up_cont (F : Type) [Group F] [TopologicalSpace F] : Continuous (co_up F) :=
  continuous_id.subtype_mk _

def toProPCompletionTop : Ga →* (⊤ : Subgroup (co_F p Ga)) := (co_up (co_F p Ga)).comp (co_j p Ga)

theorem co_topEx {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (f0 : Ga →* P) :
    ∃ t : (⊤ : Subgroup (co_F p Ga)) →* P, IsLocallyConstant t ∧ ∀ g, t (toProPCompletionTop p Ga g) = f0 g := by
  obtain ⟨f, hf, hfj⟩ := co_exists p Ga hP f0
  exact ⟨f.comp (⊤ : Subgroup (co_F p Ga)).subtype, hf.comp_continuous continuous_subtype_val,
    fun g => hfj g⟩

theorem co_topUnique {P : Type} [Group P] (t1 t2 : (⊤ : Subgroup (co_F p Ga)) →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2)
    (h : t1.comp (toProPCompletionTop p Ga) = t2.comp (toProPCompletionTop p Ga)) : t1 = t2 := by
  have hs : t1.comp (co_up (co_F p Ga)) = t2.comp (co_up (co_F p Ga)) :=
    co_unique p Ga _ _ (h1.comp_continuous (co_up_cont _)) (h2.comp_continuous (co_up_cont _))
      (by rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc]; exact h)
  ext ⟨x, hx⟩
  exact congrArg (fun s : co_F p Ga →* P => s x) hs

end

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂
