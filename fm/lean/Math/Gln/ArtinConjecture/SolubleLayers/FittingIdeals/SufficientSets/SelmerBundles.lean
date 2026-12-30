import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SufficientSets.Basic
noncomputable section
namespace ArtinSoluble.R.Setting.Layer
open Moduli Matrix Lines
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y : D.Pt X} {Q : Finset D.Probe} {L : D.Layer}
  {E : ImagQuad p} (R : Type) [CommRing R] [Algebra (Iwasawa X.Λbar D.Γ) R]

theorem Splits.lined_VΓ (h : L.Splits Q) (hE : D.K ≤ E.E)
    (hu : ∀ q ∈ Q, ∀ j, j ≠ 0 → IsUnit (algebraMap _ R ((D.θtw X D.Γ (D.ξ j q.φ)).1 - 1))) :
    (((D.VΓ X).base R).res (L := L.U.toSubgroup) L.le_K).Lined (Iwasawa X.Λbar D.Γ) E (pPlaces p) E.ConjugatePlaces
      (fun w : L.Places Q => L.marked w.1 w.2) fun w => (D.VΓ X).base R (L.lift w.2)⁻¹ 0 := by
  refine ⟨D.p_ne_two, .tilde (L.le_K.trans hE) (isLevel_pPlaces _), ((VΓ_isRep le_rfl).base R).res _,
    ⟨fun w => marked_isDeep (h.split _ w.1.2) _, fun w => Place.smul_mem_pPlaces.not.2 w.1.1.notMem_pPlaces, h.isReps.inj⟩,
    fun w => ?_⟩
  have : IsLineMat 1 ((D.VΓ X).base R w.1.1.φK) (Pi.single 0 1) 0 0 := by
    rw [MatRep.map_apply, VΓ_φ, diagonal_map (map_zero _), ← diagonal_one]
    exact .of_diagonal 0 (by simp) (by simp) fun j hj => by simpa using hu _ w.1.2 j hj
  generalize (D.VΓ X).base R = ρ at this ⊢
  have := this.conj (P := ρ (L.lift w.2)) (P' := ρ (L.lift w.2)⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])
  simp only [mul_one, ← map_mul, mul_inv_cancel, map_one, single_one_vecMul] at this
  rwa [res_marked ρ (φ_mem h _ w.1.2)]

theorem Sufficient.lined (h : L.Sufficient y Q) (hE : D.K ≤ E.E) :
    (((D.VΓ X).base (Localization.AtPrime y.asIdeal)).res (L := L.U.toSubgroup) L.le_K).Lined (Iwasawa X.Λbar D.Γ) E
      (pPlaces p) E.ConjugatePlaces (fun w : L.Places Q => L.marked w.1 w.2)
      fun w => (D.VΓ X).base (Localization.AtPrime y.asIdeal) (L.lift w.2)⁻¹ 0 :=
  h.splits.lined_VΓ _ hE fun q hq j hj =>
    IsLocalization.map_units (M := y.asIdeal.primeCompl) _ ⟨_, simple_iff.1 (h.simple q hq) j hj⟩

theorem Sufficient.isBundlePoint_field (h : L.Sufficient y Q) (k : Type) [Field k] [Algebra (Iwasawa X.Λbar D.Γ) k]
    (hk : ∀ a, algebraMap _ k a = 0 → a ∈ y.asIdeal) :
    (((D.VΓ X).base k).res (L := L.U.toSubgroup) L.le_K).IsBundlePoint (Iwasawa X.Λbar D.Γ) (pPlaces p)
      (fun w : L.Places Q => L.marked w.1 w.2) fun w => (D.VΓ X).base k (L.lift w.2)⁻¹ 0 := by
  have hn : D.Near y ((D.VΓ X).base k) := near_VΓ _ hk
  obtain ⟨r, hr, H⟩ := h.spread
  obtain ⟨h1, h2⟩ := H k (isUnit_iff_ne_zero.2 fun e => hr (hk r e))
  refine ⟨fun v hv => hn.localInv_eq_bot (h.inU.noInv v hv) _, fun v hv => ?_, h1,
    fun w => (D.VΓ X).dual.base k (L.lift w.2)⁻¹ 0, fun w => ?_, ?_⟩
  · rw [MatRep.tate_res]; exact (hn.tate _).localInv_eq_bot (h.inU.noInv v hv) _
  · have e : (D.VΓ X).dual.base k (L.lift w.2)⁻¹ 0 = (D.VΓ X).base k (L.lift w.2) *ᵥ Pi.single 0 1 := by ext j; simp
    beta_reduce
    rw [res_marked _ (φ_mem h.splits _ w.1.2), e, mulVec_rep, inv_mul_cancel_right, ← mulVec_rep]
    congr 1
    rw [MatRep.map_apply, VΓ_φ, diagonal_map (map_zero _), diagonal_mulVec_single]; simp
  · rw [MatRep.tate_res, MatRep.tate_eq_dual]
    · exact h2
    · rw [← map_natCast (algebraMap (Iwasawa X.Λbar D.Γ) k), CharP.cast_eq_zero, map_zero]
    · intro g hg
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
        RingHom.sub_mem_ker_iff, D.eps_K g hg, map_one]

theorem Sufficient.isBundlePoint_tower (h : L.Sufficient y Q) (k : Type) [Field k] [Algebra (Iwasawa X.Λbar D.Γ) k]
    [Algebra R k] [IsScalarTower (Iwasawa X.Λbar D.Γ) R k] (hk : ∀ a, algebraMap _ k a = 0 → a ∈ y.asIdeal) :
    ((((D.VΓ X).base R).res (L := L.U.toSubgroup) L.le_K).base k).IsBundlePoint (Iwasawa X.Λbar D.Γ) (pPlaces p)
      (fun w : L.Places Q => L.marked w.1 w.2) fun w => algebraMap R k ∘ (D.VΓ X).base R (L.lift w.2)⁻¹ 0 := by
  have := h.isBundlePoint_field k hk
  rwa [MatRep.base, IsScalarTower.algebraMap_eq _ R k] at this

theorem Sufficient.isBundlePoint (h : L.Sufficient y Q) [Algebra R y.asIdeal.ResidueField]
    [IsScalarTower (Iwasawa X.Λbar D.Γ) R y.asIdeal.ResidueField] :
    ((((D.VΓ X).base R).res (L := L.U.toSubgroup) L.le_K).base y.asIdeal.ResidueField).IsBundlePoint (Iwasawa X.Λbar D.Γ)
      (pPlaces p) (fun w : L.Places Q => L.marked w.1 w.2)
      fun w => algebraMap R y.asIdeal.ResidueField ∘ (D.VΓ X).base R (L.lift w.2)⁻¹ 0 :=
  h.isBundlePoint_tower R _ fun _ => Ideal.algebraMap_residueField_eq_zero.1

end ArtinSoluble.R.Setting.Layer
