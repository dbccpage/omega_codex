import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.DenseSubmonoid
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem dif_map_subtype_val {F : Type} [Group F] {N : Subgroup F} {A : Type} [AddCommGroup A] :
    ∀ (l : List N) (h : F → A), dif (l.map Subtype.val) h = dif l (fun z : N => h z)
  | [], h => rfl
  | v :: l, h => by
    simp only [List.map_cons, dif]
    rw [dif_map_subtype_val l]
    rfl

theorem exists_list_subtype_map_val_eq {F : Type} [Group F] {N : Subgroup F} :
    ∀ (l : List F), (∀ v ∈ l, v ∈ N) → ∃ l' : List N, l'.map Subtype.val = l ∧ l'.length = l.length
  | [], _ => ⟨[], rfl, rfl⟩
  | v :: l, hl => by
    obtain ⟨l', h1, h2⟩ := exists_list_subtype_map_val_eq l fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact ⟨⟨v, hl v List.mem_cons_self⟩ :: l', by simp [h1], by simp [h2]⟩

theorem dif_span {F : Type} [Group F] {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (S : Submodule ℤ_[p] M) :
    ∀ (l : List F) (h : F → M), (∀ z, h z ∈ S) → dif l h ∈ S
  | [], h, hh => hh 1
  | v :: l, h, hh => dif_span S l _ fun z => S.sub_mem (hh _) (hh _)

theorem mul_quotient_out_inv_mem₂ {F : Type} [Group F] (N : Subgroup F) [N.Normal] (y : F) :
    y * ((y : F ⧸ N).out)⁻¹ ∈ N := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N y
  rw [hh, mul_inv_rev, ← mul_assoc]
  exact ‹N.Normal›.conj_mem _ (N.inv_mem h.2) y

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem isOpen_subgroup_of_forall_isHom_dvd (V N : Subgroup F) [Finite (F ⧸ N)] (k : ℕ) (hVo : IsOpen (V : Set F))
    (hN : ∀ v, v ∈ N ↔ v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) : IsOpen (N : Set F) := by
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine N.isOpen_of_isClosed_of_finiteIndex ?_
  have hVc : IsClosed (V : Set F) := (⟨V, hVo⟩ : OpenSubgroup F).isClosed
  have hT : IsClosed {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
    have : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = Metric.closedBall 0 ((p : ℝ) ^ (-(k : ℤ))) := by
      ext x
      rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
        PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    rw [this]; exact Metric.isClosed_closedBall
  have e : (N : Set F) = (V : Set F) ∩ ⋂ l : {l : F → ℤ_[p] // IsHom p V l},
      ((V : Set F) ∩ l.1 ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x}) := by
    ext v
    simp only [SetLike.mem_coe, hN, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_ofPred_eq, Subtype.forall]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun l hl => ⟨h1, h2 l hl⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun l hl => (h2 l hl).2⟩
  rw [e]
  exact hVc.inter (isClosed_iInter fun l => l.2.1.preimage_isClosed_of_isClosed hVc hT)

theorem exists_generators_le_closure_sup_open {R0 : ℕ} (b0 : Fin R0 → (⊤ : Subgroup F)) (hF : ProP p F) (hb0 : IsFreeProPBasis p ⊤ R0 b0)
    (V : Subgroup F) [V.FiniteIndex] :
    ∃ (h : ℕ) (s : Fin h → F), (∀ i, s i ∈ V) ∧ ∀ N : Subgroup F, IsOpen (N : Set F) → N ≤ V →
      V ≤ Subgroup.closure (Set.range s) ⊔ N := by
  classical
  set Γ : Subgroup F := Subgroup.closure (Set.range fun i => (b0 i : F)) with hΓ
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).2
    ⟨Finset.univ.image (fun i => (b0 i : F)), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.1 (inferInstance : Group.FG (V.subgroupOf Γ))
  set ι : V.subgroupOf Γ →* F := Γ.subtype.comp (V.subgroupOf Γ).subtype with hι
  set T := hSf.toFinset
  refine ⟨T.card, fun i => ι (T.equivFin.symm i), fun i => ?_, fun N hNo hNV v hv => ?_⟩
  · exact Subgroup.mem_subgroupOf.1 (T.equivFin.symm i : V.subgroupOf Γ).2
  have hrange : ι.range ≤ Subgroup.closure (Set.range fun i => ι (T.equivFin.symm i)) := by
    rw [MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T.equivFin ⟨x, hSf.mem_toFinset.2 hx⟩, ?_⟩
    simp
  have hd := dense_submonoid_closure_freeProPBasis p b0 hF hb0
  have hO : IsOpen {y : F | v⁻¹ * y ∈ N} := hNo.preimage (continuous_const_mul _)
  obtain ⟨γ, hγM, hγN⟩ := hd.exists_mem_open hO ⟨v, by simp [N.one_mem]⟩
  have hγΓ : γ ∈ Γ := (Submonoid.closure_le.2 (Subgroup.subset_closure (G := F))) hγM
  have hγV : γ ∈ V := by
    have := V.mul_mem hv (hNV hγN); rwa [mul_inv_cancel_left] at this
  have hγs : γ ∈ Subgroup.closure (Set.range fun i => ι (T.equivFin.symm i)) :=
    hrange ⟨⟨⟨γ, hγΓ⟩, Subgroup.mem_subgroupOf.2 hγV⟩, rfl⟩
  have : v = γ * (v⁻¹ * γ)⁻¹ := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hγs) (Subgroup.mem_sup_right (N.inv_mem hγN))

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
