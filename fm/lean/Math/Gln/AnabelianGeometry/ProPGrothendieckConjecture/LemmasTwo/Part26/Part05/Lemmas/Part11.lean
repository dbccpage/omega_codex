import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open AbsoluteGrothendieck
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll ListsCuspDoubleCosets cu)
open AbsoluteGrothendieck.CurveGroupType (Kill IsConjCuspElements)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem sq_lc {F T : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group T] (s : F →* T) (o : IsOpen (s.ker : Set F)) : IsLocallyConstant s :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(fun y => x⁻¹ * y) ⁻¹' s.ker, o.preimage (continuous_const.mul continuous_id), by simp, fun y hy => by
    have : s (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm⟩
theorem sq_cast {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g m m' : ℕ} (h : m = m') {α β : Fin g → F} {y : Fin m' → F} (p : PreAll α β y) : PreAll α β (y ∘ Fin.cast h) := by
  subst h
  exact p
theorem openSubgroup_preAll_riemann_hurwitz {F P : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] {g : ℕ} {α β : Fin g → F} {x : Fin 1 → F} (pa : PreAll α β x) {q : F →* P} (kq : Kill (Set.range x) q) (O : Subgroup P) (oO : IsOpen (O : Set P)) :
    ∃ (g1 : ℕ) (a b : Fin g1 → O) (y : Fin 0 → O), PreAll a b y ∧ 2 * (g1 : ℤ) - 2 = O.index * (2 * (g : ℤ) - 2) := by
  classical
  obtain ⟨qc, qs, qx, qu⟩ := kq
  obtain ⟨U, hU⟩ : ∃ U, U = O.comap q := ⟨_, rfl⟩
  have mU : ∀ f, f ∈ U ↔ q f ∈ O := fun f => by rw [hU]; rfl
  have oU : IsOpen (U : Set F) := by rw [hU]; exact oO.preimage qc
  have iU : U.index = O.index := by rw [hU]; exact O.index_comap_of_surjective qs
  have := U.quotient_finite_of_isOpen oU
  have kU : q.ker ≤ U := fun f h => (mU f).2 ((show q f = 1 from h) ▸ O.one_mem)
  have kn : q.ker.Normal := inferInstance
  have ck : IsClosed (q.ker : Set F) := by rw [MonoidHom.coe_ker]; exact isClosed_singleton.preimage qc
  let e : Fin U.index ≃ F ⧸ U := (Finite.equivFinOfCardEq rfl).symm
  let tb : Fin U.index → F := fun b => ((e b).out)⁻¹
  have dec : ∀ f b, f * (tb b)⁻¹ ∈ U ↔ b = e.symm (QuotientGroup.mk f⁻¹) := fun f b => by
    have h1 : (QuotientGroup.mk f⁻¹ : F ⧸ U) = QuotientGroup.mk (e b).out ↔ f⁻¹⁻¹ * (e b).out ∈ U := QuotientGroup.eq
    rw [QuotientGroup.out_eq', inv_inv] at h1
    rw [Equiv.eq_symm_apply, eq_comm, h1]
    show f * ((e b).out)⁻¹⁻¹ ∈ U ↔ _
    rw [inv_inv]
  have cyc : ∀ c, Cyc (x c) ≤ q.ker := fun c => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (qx _ ⟨c, rfl⟩)) ck
  have lst : ListsCuspDoubleCosets x U (fun _ => 0) tb := fun c f => ⟨e.symm (QuotientGroup.mk f⁻¹), ⟨Subsingleton.elim _ _, f * (tb _)⁻¹, (dec f _).2 rfl, 1, one_mem _, by group⟩, fun b ⟨_, u, hu, z, hz, e1⟩ => (dec f b).1 (by
    rw [e1, show u * tb b * z * (tb b)⁻¹ = u * (tb b * z * (tb b)⁻¹) by group]
    exact mul_mem hu (kU (kn.conj_mem z (cyc c hz) (tb b))))⟩
  obtain ⟨g1, α1, β1, y, cuspCondition₂, pa1, eq⟩ := CurveGroupType.openSubgroupHasType_holds F g 1 α β x U U.index (fun _ => 0) tb le_rfl pa oU lst
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oO).isCompact
  let q' : U →* O := (q.comp U.subtype).codRestrict O fun u => (mU u.1).1 u.2
  have hw : ∀ b, tb b * x 0 * (tb b)⁻¹ ∈ q.ker := fun b => kn.conj_mem _ (qx _ ⟨0, rfl⟩) _
  have hcu : ∀ b, cu U (tb b) (x 0) = tb b * x 0 * (tb b)⁻¹ := fun b => by
    rw [cu, Subgroup.relIndex_eq_one.2 (Subgroup.zpowers_le.2 (kU (hw b))), pow_one]
  have hy : ∀ b, ∃ v : U, y b = v * ⟨_, kU (hw b)⟩ * v⁻¹ := fun b => (cuspCondition₂ b).imp fun v hv => Subtype.ext (hv.trans (by rw [hcu]; rfl))
  have kill : Kill (Set.range fun c : Fin U.index => (y ∘ Fin.cast (Nat.zero_add _)) (Fin.natAdd 0 c)) q' := by
    refine ⟨(qc.comp continuous_subtype_val).subtype_mk _, fun o => ?_, ?_, fun T _ _ t lt ht f hf => ?_⟩
    · obtain ⟨f, hf⟩ := qs o.1
      exact ⟨⟨f, (mU f).2 (hf ▸ o.2)⟩, Subtype.ext hf⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨v, hv⟩ := hy (Fin.cast (Nat.zero_add _) (Fin.natAdd 0 c))
      refine Subtype.ext (show q ((y _ : U) : F) = 1 from ?_)
      rw [hv]
      exact kn.conj_mem _ (hw _) v.1
    · have tw : ∀ b, t ⟨_, kU (hw b)⟩ = 1 := fun b => by
        obtain ⟨v, hv⟩ := hy b
        have h1 := ht (y b) ⟨b, congrArg y (Fin.ext (by simp))⟩
        rwa [hv, map_mul, map_mul, map_inv, conj_eq_one_iff] at h1
      obtain ⟨W, hW⟩ : ∃ W, W = t.ker.map U.subtype := ⟨_, rfl⟩
      have oW : IsOpen (W : Set F) := by rw [hW]; exact oU.isOpenMap_subtype_val _ (lt.isOpen_fiber 1)
      have := W.quotient_finite_of_isOpen oW
      have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have oC : IsOpen (W.normalCore : Set F) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen oW))
      have := W.normalCore.quotient_finite_of_isOpen oC
      have xC : x 0 ∈ W.normalCore := fun r => by
        obtain ⟨b, hu⟩ : ∃ b, r * (tb b)⁻¹ ∈ U := ⟨_, (dec r _).2 rfl⟩
        rw [hW]
        refine ⟨⟨_, hu⟩ * ⟨_, kU (hw b)⟩ * ⟨_, hu⟩⁻¹, ?_, ?_⟩
        · show t _ = 1
          rw [map_mul, map_mul, map_inv, conj_eq_one_iff, tw]
        · show r * (tb b)⁻¹ * (tb b * x 0 * (tb b)⁻¹) * (r * (tb b)⁻¹)⁻¹ = r * x 0 * r⁻¹
          group
      have := qu (F ⧸ W.normalCore) (QuotientGroup.mk' _) (sq_lc _ (by rw [QuotientGroup.ker_mk']; exact oC)) (by
        rintro _ ⟨c, rfl⟩
        rw [Subsingleton.elim c 0]
        exact (QuotientGroup.eq_one_iff _).2 xC) f.1 (congrArg Subtype.val hf)
      obtain ⟨u, hu, e2⟩ := hW.le (W.normalCore_le ((QuotientGroup.eq_one_iff _).1 this))
      rw [← Subtype.ext e2]
      exact hu
  refine ⟨g1, _, _, _, CurveGroupType.quotientByCuspInertia_holds U O g1 0 U.index α1 β1 _ q' (sq_cast (Nat.zero_add _) pa1) kill, ?_⟩
  rw [← iU]
  push_cast at eq
  linear_combination eq
end ProPGrothendieck.MotivicMarkedExtensions.T1
