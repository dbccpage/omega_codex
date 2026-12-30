import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.ClopenNhdofOne
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V]
  [TotallyDisconnectedSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}

theorem dense_closure_freeProPBasis (hP : ProP p V) (hF : IsFreeProPBasis p ⊤ R b) :
    Dense (Subgroup.closure (Set.range fun r => (b r : V)) : Set V) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hU ⟨u, hu⟩
  have hU' : IsOpen ((fun v => u * v) ⁻¹' U) := hU.preimage (continuous_const_mul u)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
    (by simpa using hu)
  set N' : Subgroup V := N.toOpenSubgroup.toSubgroup with hN'
  have : N'.Normal := N.isNormal'
  have hNo : IsOpen (N' : Set V) := N.toOpenSubgroup.isOpen'
  obtain ⟨n, hn⟩ := hP N' hNo inferInstance
  have hcard : Nat.card (V ⧸ N') = p ^ n := hn
  have : Finite (V ⧸ N') :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hpg : IsPGroup p (V ⧸ N') := IsPGroup.of_card hcard
  set q : V →* V ⧸ N' := QuotientGroup.mk' N' with hqdef
  set K : Subgroup (V ⧸ N') := Subgroup.closure (Set.range fun r => q (b r : V)) with hK
  have hKp : IsPGroup p K := hpg.to_subgroup K
  have hbK : ∀ r, q (b r : V) ∈ K := fun r => Subgroup.subset_closure ⟨r, rfl⟩
  obtain ⟨f, hf, hfb⟩ := (hF K hKp fun r => ⟨q (b r : V), hbK r⟩).exists
  have hq : IsLocallyConstant (q : V → V ⧸ N') := by
    rw [IsLocallyConstant.iff_exists_open]
    intro a
    refine ⟨(fun v => a⁻¹ * v) ⁻¹' N', hNo.preimage (continuous_const_mul _), ?_, fun v hv => ?_⟩
    · simp [N'.one_mem]
    · exact (QuotientGroup.eq.2 hv).symm
  have hq' : IsLocallyConstant (q.comp (⊤ : Subgroup V).subtype : (⊤ : Subgroup V) → V ⧸ N') := by
    rw [MonoidHom.coe_comp]; exact hq.comp_continuous continuous_subtype_val
  have hg : IsLocallyConstant (K.subtype.comp f : (⊤ : Subgroup V) → V ⧸ N') := by
    rw [MonoidHom.coe_comp]; exact hf.comp _
  have hgb : ∀ r, K.subtype.comp f (b r) = q (b r : V) := fun r => by
    show ((f (b r) : K) : V ⧸ N') = _
    rw [hfb]
  have huniq : q.comp (⊤ : Subgroup V).subtype = K.subtype.comp f :=
    (hF (V ⧸ N') hpg fun r => q (b r : V)).unique ⟨hq', fun r => rfl⟩ ⟨hg, hgb⟩
  have hKu : q u ∈ K := by
    have e : q u = ((f ⟨u, Subgroup.mem_top u⟩ : K) : V ⧸ N') :=
      congrArg (fun φ : (⊤ : Subgroup V) →* V ⧸ N' => φ ⟨u, Subgroup.mem_top u⟩) huniq
    rw [e]; exact (f _).2
  have hqu : q u ∈ (Subgroup.closure (Set.range fun r => (b r : V))).map q := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; exact hKu
  obtain ⟨w, hw, hwq⟩ := hqu
  have hmem : u⁻¹ * w ∈ N' := QuotientGroup.eq.1 hwq.symm
  refine ⟨w, ?_, hw⟩
  have := hN hmem
  simpa using this

theorem dense_mon (hP : ProP p V) (hF : IsFreeProPBasis p ⊤ R b) :
    Dense (Submonoid.closure (Set.range fun r => (b r : V)) : Set V) :=
  dense_submonoidClosure_iff_subgroupClosure.2 (dense_closure_freeProPBasis p hP hF)

theorem eq_univ_of_isClosed_of_mul_right_mem (hP : ProP p V) (hF : IsFreeProPBasis p ⊤ R b) (K : Set V) (hK : IsClosed K)
    (h1 : 1 ∈ K) (hb : ∀ v ∈ K, ∀ r, v * (b r : V) ∈ K) : K = Set.univ := by
  let S : Submonoid V :=
    { carrier := {x | ∀ v ∈ K, v * x ∈ K}
      one_mem' := fun v hv => by simpa using hv
      mul_mem' := fun {x y} hx hy v hv => by rw [← mul_assoc]; exact hy _ (hx v hv) }
  have hS : Submonoid.closure (Set.range fun r => (b r : V)) ≤ S :=
    Submonoid.closure_le.2 (by rintro _ ⟨r, rfl⟩ v hv; exact hb v hv r)
  have hsub : (Submonoid.closure (Set.range fun r => (b r : V)) : Set V) ⊆ K := fun x hx => by
    have h' : ∀ v ∈ K, v * x ∈ K := hS hx
    simpa using h' 1 h1
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (dense_mon p hP hF).closure_eq]
  exact closure_minimal hsub hK

theorem eq_univ_of_isClosed_of_mul_left_mem (hP : ProP p V) (hF : IsFreeProPBasis p ⊤ R b) (K : Set V) (hK : IsClosed K)
    (h1 : 1 ∈ K) (hb : ∀ v ∈ K, ∀ r, (b r : V) * v ∈ K) : K = Set.univ := by
  let S : Submonoid V :=
    { carrier := {x | ∀ v ∈ K, x * v ∈ K}
      one_mem' := fun v hv => by simpa using hv
      mul_mem' := fun {x y} hx hy v hv => by rw [mul_assoc]; exact hx _ (hy v hv) }
  have hS : Submonoid.closure (Set.range fun r => (b r : V)) ≤ S :=
    Submonoid.closure_le.2 (by rintro _ ⟨r, rfl⟩ v hv; exact hb v hv r)
  have hsub : (Submonoid.closure (Set.range fun r => (b r : V)) : Set V) ⊆ K := fun x hx => by
    have h' : ∀ v ∈ K, x * v ∈ K := hS hx
    simpa using h' 1 h1
  refine Set.eq_univ_of_univ_subset ?_
  rw [← (dense_mon p hP hF).closure_eq]
  exact closure_minimal hsub hK

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
