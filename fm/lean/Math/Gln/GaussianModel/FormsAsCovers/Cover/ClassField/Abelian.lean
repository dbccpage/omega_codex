import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Square

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points NumberField
open CoverField (toPow ext_legs)
open GaussianFoundations.Integers (constants)
open FormsAsCovers.Graph (base)
open Shtuka (Kbar)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {F : CoverField L}

theorem Weil.index_eq (G : Weil F) (le : legField L n ≤ F.field) : (G.overLeg n).index = Module.finrank ℚ (Fld n) := by
  obtain ⟨f, -, onto, res⟩ := G.N.galExt.exists_onto (absolute L).N.galExt (.refl _) (by simp) (by rw [PartialFieldEmb.range_refl, G.eq, (absolute L).eq]; exact le_bar F)
  replace res {ι : Type} [Finite ι] (g : (absolute L).Z.ker) (X : F.lin.Sub ι) : (absolute L).act g (toBar F X) = toBar F (G.act (f g) X) :=
    (Kbar L).incl.eq_iff.1 (by simp only [Weil.incl_act, SubField.incl_inclusion]; exact res g (G.mem X))
  rw [← (absolute L).index_overLeg n, ← Subgroup.index_comap_of_surjective _ onto]; congr 1; ext g
  rw [Subgroup.mem_comap, Weil.mem_overLeg, Weil.mem_overLeg]
  refine ⟨fun h _ _ X m => ?_, fun h _ _ X m => (toBar F).eq_iff.1 ((res ..).symm.trans (h (by rwa [SubField.incl_inclusion])))⟩
  obtain ⟨Y, e⟩ := F.field.exists_incl (le m)
  obtain rfl : toBar F Y = X := (Kbar L).incl.eq_iff.1 (by rwa [SubField.incl_inclusion])
  rw [res, h (e ▸ m)]

theorem exists_conjugate [IsGalois ℚ (Fld (base n))] (w : (absolute L).Z.ker) (X : (RankOneShtuka L n).Sub ι) :
    ∃ Y, (rankOne L n graphs).emb Y = ((absolute L).act w).upow _ ((rankOne L n graphs).emb X) := by
  obtain ⟨k, i, comp⟩ := (RankTwoForms.Planes.Adm.eventually_layer (embeddingInAlgebraicClosure₂ (base n))).exists
  replace comp (c) : (i c : Motives.Qbar) = embeddingInAlgebraicClosure₂ (base n) c := congr($comp c)
  obtain ⟨f, conj⟩ := (Conjugates.galExt L k).conjugate (.refl _) (((absolute L).N.act w).restrict ((coverField_le_closure L _).trans (absolute L).eq.ge))
    fun _ _ _ => (absolute L).N.galExt.fixes w
  obtain ⟨κ, eq⟩ : ∃ κ : Fld (base n) ≃ₐ[ℚ] Fld (base n), ∀ c, i (κ c) = f⁻¹ (i c) :=
    letI := i.toAlgebra; ⟨f⁻¹.restrictNormal _, f⁻¹.restrictNormal_commutes _⟩
  obtain ⟨c, sum, -⟩ := exists_coord (m := base n) rfl
  obtain ⟨γ, mul⟩ : ∃ γ : GL (Fin (base n)) ℚ, ∀ t, c (γ.1.mulVec t) = κ (c t) :=
    ⟨Matrix.GeneralLinearGroup.toLin.symm (.ofLinearEquiv (c ≪≫ₗ κ.toLinearEquiv ≪≫ₗ c.symm)), fun t => c.eq_symm_apply.1 (LinearMap.toMatrix'_mulVec _ t)⟩
  let α (a) := i (unitDir (base n) a)
  have old (g) : Conjugates.point g α = onePoint g := FarPoint.ext rfl (funext fun _ => comp _)
  have new (s) : (Conjugates.point (std n s) (f⁻¹ • α)).model (matrices L) = (model L n (std n s)).act (ratGL γ) := by
    rw [FarPoint.model_act, ← FarPoint.model_mul_rat _ ⟨(ratGL γ)⁻¹ * _, _⟩ γ]
    refine congrArg _ (FarPoint.ext (by simp [std, mul_assoc, shrink_comm]) (funext fun a => ?_))
    have := congrArg (embeddingInAlgebraicClosure₂ (base n)) (mul (Pi.single a 1))
    simpa [sum, α, ← eq, comp, Matrix.vecMul, dotProduct, mul_comm, Pi.single_apply, apply_ite] using this.symm
  have : invariants (rankOne L n graphs).generic.const (rankOne L n graphs).generic.model (ulim graphs.𝒰 fun j => (absolute L).N.act w (value X (graphs.ξ j))) := fun ε pos => by
    obtain ⟨e, gap⟩ := Sht.exists_gap_lt X pos
    refine ⟨e.act (ratGL γ), (tendsto_nhds_unique ((rankOne L n graphs).generic.tendsto_gap _ _) (((tendsto_gap X e).comp graphs.tendsto).congr fun j => ?_)).trans_lt gap⟩
    have m : Conjugates.field L k (value X (graphs.ξ j)) := FarPoint.invariants_le_coverField _ (fun _ => ⟨_, comp _⟩) (invariant_value X _)
    have := Conjugates.gap_conj (std n (graphs.ξ j)) α f⁻¹ m e
    rw [old, new] at this
    rw [Formula.gap_act]; exact this.symm.trans (congrArg _ (conj m).symm)
  obtain ⟨Y, e⟩ := (SitedFieldEmbedding.range_apply _).1 ((rankOne L n graphs).generic.isGeneric.range_emb.ge this)
  refine ⟨Y, ((Kbar L).incl.upow _).eq_iff.1 (((rankOne L n graphs).incl_emb Y).trans (e.trans ?_))⟩
  simp only [rankOne_eq, ultrapower_ultralimit, Weil.incl_act, (Kbar L).field.incl_toLin (closure_value X _)]

variable [one : Subsingleton (InfinitePlace (Fld n))]

variable (n) in
theorem degree_eq : Module.finrank ℚ (Fld (base n)) = 1 ∨ Module.finrank ℚ (Fld (base n)) = 2 := by
  have : Subsingleton (InfinitePlace (Fld (base n))) := one
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld (base n))) := inferInstance
  rw [← InfinitePlace.sum_mult_eq, Fintype.sum_subsingleton _ w, InfinitePlace.mult]
  split_ifs <;> simp

instance : IsGalois ℚ (Fld (base n)) := by
  obtain e | e := degree_eq n
  · exact .of_card_aut_eq_finrank _ _ (le_antisymm (Nat.card_eq_fintype_card.trans_le AlgEquiv.card_le) (e ▸ Nat.card_pos))
  · have : Algebra.IsQuadraticExtension ℚ (Fld (base n)) := ⟨e⟩
    infer_instance

theorem normal_overLeg (G : Weil F) (le : legField L (base n) ≤ F.field) : (G.overLeg (base n)).Normal :=
  (degree_eq n).elim (Subgroup.normal_of_index_eq_one ∘ (G.index_eq le).trans) (Subgroup.normal_of_index_eq_two ∘ (G.index_eq le).trans)

theorem second_bar {X : (RankOneShtuka L n).Sub ι} (rad : radial L n X) {g} (mem : g ∈ (absolute L).overLeg (base n)) :
    (absolute L).second g ((receives_bar L n).emb X) = (receives_bar L n).emb X := by
  have h := receives_bar L n
  have index := (absolute L).index_overLeg (base n)
  have normal := normal_overLeg (absolute L) h.leg_le
  obtain ⟨c, Z, m, moves, two⟩ : ∃ (c : _) (Z : (Kbar L).lin.Sub Unit), legField L (base n) ((Kbar L).incl Z) ∧
      (∀ g : (absolute L).Z.ker, (absolute L).act g Z = Z → g ∈ (absolute L).overLeg (base n)) ∧ ∀ x, x ∈ (absolute L).overLeg (base n) ∨ x * c ∈ (absolute L).overLeg (base n) := by
    obtain e | e := degree_eq n
    · exact ⟨1, ⊤, by simp [Subgroup.index_eq_one.1 (index.trans e)]⟩
    obtain ⟨c, two⟩ := Subgroup.index_eq_two_iff.1 (index.trans e)
    obtain ⟨Z, m, ne⟩ : ∃ Z : (Kbar L).lin.Sub Unit, legField L (base n) ((Kbar L).incl Z) ∧ (absolute L).act c Z ≠ Z := by
      by_contra! all
      exact (show c ∉ (absolute L).overLeg (base n) by simpa [Xor] using two 1) (Tuples.Sum.le_of_unit (k := (Kbar L).consts) (F' := .equalizer ((absolute L).act c) (.id _))
        Volume.Exact.packings ((SitedFieldEmbedding.range_le _).2 fun _ _ C => by simpa using legField_const C) ((SitedFieldEmbedding.range_le _).2 (by simp)) all)
    exact ⟨c, Z, m, fun g fix => (two g).or.resolve_left fun mem => ne (by simpa [Action.mul_apply, fix] using Weil.mem_overLeg.1 mem m), (two · |>.or.symm)⟩
  obtain ⟨S⟩ : Nonempty (Stage L n) := inferInstance
  have key {ι : Type} [Finite ι] (z) (X : Lin.Sub _ ι) : S.ρ z (S.j (Both.one L n X)) = S.j (Both.one L n X) ↔ (absolute L).second z (h.emb X) = h.emb X := by
    rw [show Both.one L n X = Both.sq L n (h.emb X) from cover_ext (by rw [Both.incl_sq, h.toPow_emb, incl_coverOne]), ← (S.j.comp (Both.sq L n)).eq_iff (X := (absolute L).second z _)]
    exact Eq.congr_left (ext_legs ((S.ρ z).comp (S.j.comp (Both.sq L n))) ((S.j.comp (Both.sq L n)).comp ((absolute L).second z))
      (by simp [S.const z (S.leg₁ _)]) (by simp [S.leg₂]) _)
  have cheb := S.chebotarev (Class.prod _ rad (radial_leg₂ m)) index
  simp only [key] at cheb
  simp only [Lax.map_prod, h.emb_leg₂ m, Weil.second_leg₂] at cheb
  have split {A A' : (Kbar L).Sq.Sub ι} {B B' : (Kbar L).Sq.Sub Unit} (e : A.prod B = A'.prod B') : A = A' ∧ B = B' :=
    ⟨by simpa using congr(($e).map .fst), by simpa using congr(($e).map .snd)⟩
  let H : Subgroup (absolute L).Z.ker := .ofDiv {g | (absolute L).second g (h.emb X) = h.emb X} ⟨1, Action.one_apply ..⟩ fun a (ha : _ = _) b (hb : _ = _) =>
    show (absolute L).second (a * b.1⁻¹) _ = _ by rw [Action.mul_apply, ha.trans hb.symm, Action.inv_apply_apply]
  have conj {s k} (m : s ∈ (absolute L).overLeg (base n)) (fix : (absolute L).second (k : (absolute L).Z.ker) (h.emb X) = h.emb X) : s⁻¹ * (k * s) ∈ H := by
    have := congrArg ((absolute L).pair s s ·) fix
    simp only [Weil.second_eq, Weil.pair_pair, one_mul, h.pair_diag X m] at this
    exact (h.pair_emb X m _).symm.trans this
  obtain le | le := (SubgroupClass.subset_union (H := (absolute L).overLeg (base n)) (K := H) (L := H.comap (MulAut.conj c⁻¹).toMonoidHom)).1 fun g mem =>
    have ⟨x, e⟩ := cheb (fun g e => moves g ((Kbar L).leg₂.eq_iff.1 (split e).2)) g mem
    have e := (split e).1
    (two x).imp (fun m => by simpa [mul_assoc] using conj m e) fun m => by simpa [mul_assoc] using conj m e
  exacts [le mem, show g ∈ H by simpa [mul_assoc] using le (normal.conj_mem g mem c)]

theorem radial_le {D : SubField (RankOneShtuka L n)}
    (mem : ∀ ⦃ι : Type⦄ [Finite ι] ⦃Z : L.Sub ι⦄, legField L (base n) Z → D (Sht.leg₁ L _ Z) ∧ D (Sht.leg₂ L _ Z)) : radial L n ≤ D := fun _ _ X rad => by
  have h := receives_bar L n
  have legs {ι : Type} [Finite ι] {Z : (Kbar L).lin.Sub ι} (m : legField L (base n) ((Kbar L).incl Z)) : D.image h.emb ((Kbar L).leg₁ Z) ∧ D.image h.emb ((Kbar L).leg₂ Z) :=
    ⟨SubField.image_apply.2 ⟨_, (mem m).1, h.emb_leg₁ m⟩, SubField.image_apply.2 ⟨_, (mem m).2, h.emb_leg₂ m⟩⟩
  rw [← D.preimage_image h.emb, SubField.preimage_apply]
  refine (absolute L).mem_of_fixed (fun _ _ _ m => legs (intField_le_legField L _ m)) fun y z fix => ?_
  have a : y ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).1
  have b : z ∈ (absolute L).overLeg (base n) := Weil.mem_overLeg.2 fun _ _ _ m => by simpa using fix (legs m).2
  exact (h.pair_emb X a z).trans (second_bar (g := y⁻¹ * z) rad (mul_mem (inv_mem a) b))

variable (L n) in
theorem radial_eq : radial L n = (Sht.leg₁ L (base n)).range ⊔ (Sht.leg₂ L (base n)).range :=
  (radial_le fun _ _ _ m => ⟨SubField.sup_left (PartialFieldEmb.range_self _ m), SubField.sup_right (PartialFieldEmb.range_self _ m)⟩).antisymm
    (sup_le ((PartialFieldEmb.range_le _).2 fun _ _ _ => radial_leg₁) ((PartialFieldEmb.range_le _).2 fun _ _ _ => radial_leg₂))

namespace Receives
variable (h : Receives n F) (G : Weil F)

theorem exists_class {g} (mem : g ∈ G.overLeg (base n)) :
    ∃ c : normOne n, ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), G.second g (h.emb X) = h.emb (shift L n c X) := by
  refine ((shift L n).restrict (normOne n)).conjugate h.emb.toPoint ((G.second g).comp h.emb).toPoint fun _ _ _ rad =>
    radial_le (D := .equalizer ((G.second g).comp h.emb) h.emb) (fun _ _ Z m => ?_) rad
  obtain ⟨Z, rfl⟩ := F.field.exists_incl (h.leg_le m)
  simp [h.emb_leg₁ m, h.emb_leg₂ m, Weil.mem_overLeg.1 mem m]

theorem exists_translate {B : Shtuka.Base} (x : B.Point L (base n)) :
    ∃ c : normOne n, ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), x.emb X = toPow (le_bar F) B.far (h.emb (shift L n c X)) := by
  obtain ⟨g, mem, e⟩ := (receives_bar L n).exists_point (absolute L) x
  exact ((receives_bar L n).exists_class _ mem).imp fun c eq _ _ X => by rw [e, eq, ← h.sqMap_emb _ _ (le_bar F), toPow_sqMap]

theorem exists_exact (B : Shtuka.Base) : ∃ x : B.Point L (base n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), x.emb X = toPow (le_bar F) B.far (h.emb X) := by
  obtain ⟨⟨c, pos⟩, e⟩ := h.exists_translate (rankOne L n B)
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
  let x : B.Point L (base n) := ⟨fun i => onePoint ((ideleGL _ z)⁻¹ * standard n B i),
    (tendsto_onePoint _ rfl).comp ((tendsto_mul_distant (inv_mem (ideleGL_mem ..))).comp tendsto_standard), by
      simp only [← map_inv, density_mul, Real.log_mul (density_pos _).ne' (density_pos _).ne', log_density_ideleGL]
      simp [density_standard, mem_normOne.1 pos]⟩
  refine ⟨x, fun X => ?_⟩
  specialize e (Sht.act _ (ideleGL _ z) X)
  rw [shift_mk, Sht.act_inv_act] at e
  rw [← e, ← ((Kbar L).incl.upow _).eq_iff, x.incl_emb, Shtuka.Base.Point.incl_emb]
  exact ((Shtuka.hasValues_val X).emb_eq x.generic).trans ((Shtuka.hasValues_val X).emb_act (rankOne L n B).generic (ideleGL_mem ..)).symm

theorem exists_diag (g : G.Z.ker) (X : (RankOneShtuka L n).Sub ι) : ∃ Y, h.emb Y = G.pair g g (h.emb X) := by
  obtain ⟨f, onto, pos, res⟩ := G.exists_restrict (absolute L) (le_bar F)
  obtain ⟨w, e⟩ := onto g
  refine (exists_conjugate ⟨w, (pos w).symm.trans (e ▸ g.2)⟩ X).imp fun Y eq => h.emb_eq (eq.trans ?_)
  rw [← h.toPow_emb]
  refine ext_legs ((((absolute L).act w).upow _).comp (toPow (le_bar F) graphs.far)) ((toPow (le_bar F) graphs.far).comp (G.pair g g))
    (fun _ _ Z => ?_) (fun _ _ Z => ?_) (h.emb X) <;>
    simp only [SitedFieldEmbedding.comp_apply, Weil.pair_leg₁, Weil.pair_leg₂, CoverField.toPow_leg₁, CoverField.toPow_leg₂, ← ulim_const_eq_ultrapowerDiagonal, ultrapower_ultralimit, ← e, res, Weil.act_flow]

end Receives
end FormsAsCovers.Cover.ClassField
