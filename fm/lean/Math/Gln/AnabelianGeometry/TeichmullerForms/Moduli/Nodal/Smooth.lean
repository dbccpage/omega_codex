import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Admissible
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.GaloisCurve

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity MulAction Series Nodal

variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] {n g : ℕ} {W : Cover G n k}

theorem Cover.IsSmooth.exists_galoisCurve (h : W.IsSmooth g) : ∃ C : GaloisCurve k g G, Nonempty (C.Presentation W) := by
  obtain ⟨Δ, h, hΔ⟩ := h
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing W
  obtain ⟨X, H, ⟨⟨c⟩, hc⟩, -, hg⟩ := h.exists_models j hj
  rw [H.separable_iff, Finset.eq_empty_iff_forall_notMem] at hΔ
  replace hc : ∀ c', c' = c := Set.eq_univ_iff_forall.1 (hc {c} (by simp) fun P => by simp [Gluing.partner_eq (hΔ P)])
  let ι : G →* stabilizer G c := (MonoidHom.id G).codRestrict _ fun _ => hc _
  let := MulSemiringAction.compHom c.F ι
  have : SMulCommClass G k c.F := ⟨fun γ => smul_comm (ι γ)⟩
  let e := AlgEquiv.ofBijective c.restrict ⟨fun _ _ h => ext_restrict k fun c' => by rwa [hc c'], c.restrict_surjective⟩
  refine ⟨⟨c.F, fun v γ hγ => H.admissible.free ⟨c, v⟩ (hΔ _) γ ?_, ?_⟩, ⟨j.expand.comp e.symm.toAlgHom,
    fun γ => e.surjective.forall.2 fun f => ?_, Subalgebra.ext fun f => ?_⟩⟩
  · exact (Point.smul_mk (ι γ) v).trans (congrArg _ (Place.ext ((v.ring_smul (ι γ)).trans hγ)))
  · rw [Fintype.sum_eq_single c fun c' h => (h (hc c')).elim, Gluing.degree,
      Finset.eq_empty_of_forall_notMem (s := X.branchesOn c) (by simp [hΔ]), Finset.card_empty, Nat.cast_zero] at hg
    linarith
  · have : γ • e f = e (γ • f) := c.smul_restrict (ι γ) f
    simp [this, j.expand_smul]
  · simp [← hj, e.surjective.exists]

theorem Nodal.surjective_algHom_id (k F : Type) [Field k] [Field F] [Algebra k F] : Function.Surjective (AlgHom.id k F) :=
  Function.surjective_id

theorem Nodal.Point.ofPlace_id_surjective {F : Type} [Field F] [Algebra k F] [IsFunctionField k F] :
    Function.Surjective (Point.ofPlace (.id k F) (surjective_algHom_id k F)) :=
  fun P => P.exists_ofPlace_eq (Component.eq_of_restrict (by simp))

theorem Nodal.exists_presents_of_isSmooth (h : W.IsSmooth g) {C : GaloisCurve k g G} (j : C.Presentation W) {x : C.F}
    (hx : j.expand x = coord) : ∃ (j' : Coordinate k G n C.F) (X : Gluing k C.F),
      j'.x = x ∧ j'.expand = j.expand ∧ X.branches = ∅ ∧ X.Presents j' W := by
  obtain ⟨Δ, h, hΔ⟩ := h
  have : Nontrivial (Series G n k) := (sheet (1, ⟨0, h.pos⟩)).domain_nontrivial
  obtain ⟨j', e⟩ := W.exists_coordinate j.expand j.expand.toRingHom.injective j.expand_smul j.range_eq
  obtain ⟨X, H, -⟩ := h.exists_models j' (e ▸ j.range_eq)
  exact ⟨j', X, j'.injective (by rw [j'.expand_x, e, hx]), e, H.separable_iff.1 hΔ, H.toPresents⟩

theorem Cover.IsSmooth.mem_ring (h : W.IsSmooth g) {C : GaloisCurve k g G} (j : C.Presentation W) {x f : C.F}
    (hx : j.expand x = coord) : j.expand f ∈ W.ring ↔ ∀ v : Place k C.F, x ∈ v.ring → f ∈ v.ring := by
  obtain ⟨j', X, rfl, e, hX, H⟩ := exists_presents_of_isSmooth h j hx
  rw [← e, H.mem_ring_iff, Point.ofPlace_id_surjective.forall]
  simp [hX, Point.mem_stalk_ofPlace, Place.mem_stalk_zero]

theorem Cover.IsSmooth.differentials_eq (h : W.IsSmooth g) {C : GaloisCurve k g G} (j : C.Presentation W) {x : C.F}
    (hx : j.expand x = coord) {m : ℕ} (hm : 1 ≤ m) :
    W.differentials m = (sections (m • canonicalDivisor k x)).map j.expand.toLinearMap := by
  obtain ⟨j', X, rfl, e, hX, H⟩ := exists_presents_of_isSmooth h j hx
  rw [← e, ← Submodule.map_comap_eq_self (q := W.differentials m)
    (inf_le_left.trans ((H.dualizing_pow hm).trans_le LinearMap.map_le_range))]
  congr 1
  ext f
  refine (H.mem_differentials hm).trans (Point.ofPlace_id_surjective.forall.trans (forall_congr' fun v => ?_))
  simp [Gluing.IsDifferentialAt, Gluing.canonical, hX, Point.mem_stalk, Point.ordDiff_ofPlace _ _ _ j'.isNonconstant]

end MainClauses.AnabelianReciprocity.Forms.Moduli
