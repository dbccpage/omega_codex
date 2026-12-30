import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SemilinearMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.LinearAlgebra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
section
variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]
def shiftInvariantFunctionsAgree (S : Set (Matrix n n ℚ_[p])) (Θ Ξ : Matrix n n ℂ_[p]) : Prop := ∀ Φ, SurfaceGroupOuterActions.IsHiggsFieldIndependent S Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
theorem charpoly_add_eq_of_commutator_eq (T θ : Matrix n n ℂ_[p]) (h : T * θ = θ * T + θ) : (T + θ).charpoly = T.charpoly := by
  let e := reindexAlgEquiv ℂ_[p] ℂ_[p] (Fintype.equivFin n)
  have := ((la_holds₂ ℂ_[p] _).1 (e T) (e θ) 1 (by rw [← map_mul, h, map_add, map_mul])).2
  rw [one_smul, ← map_add] at this
  exact (charpoly_reindex _ _).symm.trans (this.trans (charpoly_reindex _ _))
variable {S : Set (Matrix n n ℚ_[p])} {Θ Ξ Λ : Matrix n n ℂ_[p]}
theorem charpoly_eq_of_shiftInvariantFunctionsAgree (h : shiftInvariantFunctionsAgree S Θ Ξ) : Ξ.charpoly = Θ.charpoly := by
  have k : ∀ (M : Matrix n n ℂ_[p]) i, ((charpoly.univ ℂ_[p] n).coeff i).eval (fun x => M x.1 x.2) = M.charpoly.coeff i :=
    fun M i => charpoly.univ_coeff_eval₂Hom n (RingHom.id _) _ i
  ext i
  rw [← k, ← k]
  exact h _ fun T θ _ _ e => by rw [k, k, charpoly_add_eq_of_commutator_eq T θ e]
theorem shiftInvariantFunctionsAgree_trans (h : shiftInvariantFunctionsAgree S Θ Ξ) (h' : shiftInvariantFunctionsAgree S Ξ Λ) : shiftInvariantFunctionsAgree S Θ Λ :=
  fun Φ l => (h' Φ fun T θ u => l T θ (u.trans (charpoly_eq_of_shiftInvariantFunctionsAgree h))).trans (h Φ l)
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem nv_se_conj {B B' : Set E} (a : E →* padicAbsGaloisGroup p) (ρ : E →* Matrix n n ℚ_[p]) (e : E) (m : a e = 1) (hB : ∀ y ∈ B', e⁻¹ * y * e ∈ B)
    (t : SurfaceGroupOuterActions.C.EventuallyMatrixRelation B a ρ (SurfaceGroupOuterActions.C.SenExponentialRelation Ξ)) : SurfaceGroupOuterActions.C.EventuallyMatrixRelation B' a ρ (SurfaceGroupOuterActions.C.SenExponentialRelation (bc (ρ e) * Ξ * bc (ρ e⁻¹))) := by
  obtain ⟨P, t⟩ := t
  let u : GL n ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits e
  refine ⟨u * P, ?_⟩
  filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t] with y k k' l l1 l2
  have r1 : a (e⁻¹ * y * e) = a y := by simp [m]
  have := k (hB y k') l l1
  simp only [r1] at this
  have f := SurfaceGroupOuterActions.C.exp_conj_mul_eq_mul_exp u (zC p l • Ξ)
  rw [mul_smul_comm, smul_mul_assoc] at f
  rw [Units.val_mul, ← mul_assoc]
  erw [f, SurfaceGroupOuterActions.C.map_smul_bc_mul]
  rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
  congr 1
  change _ = bc (ρ e) * _
  simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
theorem shiftInvariantFunctionsAgree_of_conj_near_one (ρ : E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (h : ∀ U ∈ nhds (1 : E), ∃ e ∈ U, shiftInvariantFunctionsAgree S Θ (bc (ρ e⁻¹) * Ξ * bc (ρ e⁻¹⁻¹))) : shiftInvariantFunctionsAgree S Θ Ξ := fun Φ l => by
  have b : Continuous fun e => bc (ρ e) := c.matrix_map (continuous_algebraMap _ _)
  have k : Continuous fun e => Φ.eval fun x => (bc (ρ e⁻¹) * Ξ * bc (ρ e⁻¹⁻¹)) x.1 x.2 := Φ.continuous_eval.comp (continuous_pi fun x =>
    (((b.comp continuous_inv).matrix_mul continuous_const).matrix_mul (b.comp continuous_inv.inv)).matrix_elem _ _)
  have := (isClosed_eq k (continuous_const (y := Φ.eval fun x => Θ x.1 x.2))).closure_subset (mem_closure_iff_nhds.2 fun U m => (h U m).imp fun e v => ⟨v.1, v.2 Φ l⟩)
  simpa [bc] using this
theorem isOpenMap_of_isOpen_range₃ [CompactSpace E] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] (π : E →* Γ) (c : Continuous π) (o : IsOpen (π.range : Set Γ)) : IsOpenMap π :=
  have c' : Continuous π.rangeRestrict := c.subtype_mk _
  have := π.rangeRestrict_surjective.compactSpace c'
  o.isOpenMap_subtype_val.comp (π.rangeRestrict.isOpenMap_of_sigmaCompact π.rangeRestrict_surjective c')
end
theorem basePointGroupData_of_operatorsAlongLine : OperatorsAlongLine → RationalPointProperties → DecompositionGroupConj → LineChainsDenseConjugates → BasePointGroupData := by
  intro pdl pts lod chn p _ Y Z W hd x
  have := uncountable_algebraic_closure (p := p)
  obtain ⟨-, P2, -, -, -, P6, -⟩ := pts (Qb p) W.d W.Ω W.t W.tb
  let r := W.π.liftOfSurjective W.con.2.1 ⟨Z.pr, W.con.2.2 ▸ by rintro _ ⟨q, rfl⟩; exact (Z.inn 1 q).2⟩
  have hr : ∀ e, r (W.π e) = Z.pr e := fun e => W.π.liftOfRightInverse_comp_apply _ _ _ e
  have hr' : r.comp W.π = Z.pr := MonoidHom.ext hr
  have lo := (lod p Y Z W x).1
  have cj : ∀ e u v, MovesPointTo₃ (W.π e) (Z.pr e) u v → ∀ s, s ∈ (W.De v).map W.π ↔ (W.π e)⁻¹ * s * W.π e ∈ (W.De u).map W.π := fun e u v m s => by
    rw [(lod p Y Z W u).2 e v m]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by simp [mul_assoc]⟩
    · rintro ⟨a, ha, k⟩; exact ⟨_, ⟨a, ha, rfl⟩, by simp [k, mul_assoc]⟩
  refine ⟨r, hr', (W.con.1.isClosedMap.isQuotientMap W.con.1 W.con.2.1).continuous_iff.2 (Z.con.2.2.congr fun e => (hr e).symm), (lo.1.isCompact.image W.con.1).isClosed, ?_, fun U m => ?_, ?_⟩
  · rintro _ ⟨e, m, rfl⟩ k
    have := (W.de x e).1 m
    rw [← hr, k] at this
    exact ⟨x, this⟩
  · obtain ⟨V, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_interior.preimage W.con.1) (show W.π 1 ∈ interior U by rw [map_one]; exact mem_interior_iff_mem_nhds.2 m)
    filter_upwards [(isOpen_map_pr_inf_of_lo lo V.toSubgroup V.isOpen).mem_nhds (one_mem _)]
    rintro _ ⟨e, ⟨a, b⟩, rfl⟩
    exact ⟨_, interior_subset (k a), ⟨e, b, rfl⟩, hr e⟩
  intro E n _ _ _ _ _ _ π ρ c1 c2 c3 c4 c5
  have L := pdl p Y Z W r hr' E n π ρ c1 c2 c3 c4 c5
  obtain ⟨P, hP, xP⟩ := P6 x ⟨0, hd⟩
  obtain ⟨Θ, t1, t2, t3⟩ := L P _ hP x xP
  have ch : ∀ z, Relation.ReflTransGen (fun u v => ∃ P i, LiesOverLine P i ∧ u ∈ IdealZeroLocus P ∧ v ∈ IdealZeroLocus P) x z → ∀ Ξ, SurfaceGroupOuterActions.C.EventuallyMatrixRelation (π ⁻¹' (W.De z).map W.π) (r ∘ π) ρ (SurfaceGroupOuterActions.C.SenExponentialRelation Ξ) →
      shiftInvariantFunctionsAgree {A | ∀ e, Commute A (ρ e)} Θ Ξ := fun z h => by
    induction h with
    | refl => exact t3 _ ⟨x, xP, rfl⟩
    | tail _ s ih =>
      obtain ⟨P, i, a, b, c⟩ := s
      obtain ⟨Λ, s1, -, s3⟩ := L P i a _ b
      exact fun Ξ k => shiftInvariantFunctionsAgree_trans (ih Λ s1) (s3 _ ⟨_, c, rfl⟩ Ξ k)
  refine ⟨Θ, t1, t2, fun g Ξ k => shiftInvariantFunctionsAgree_of_conj_near_one ρ c3 fun U m => ?_⟩
  obtain ⟨e, rfl⟩ := W.con.2.1 g
  obtain ⟨y, hy, -⟩ := (P2 (W.π e) (Z.pr e) (action_fixes_coordinate W e) (W.pr e)).2 x
  obtain ⟨S, hS⟩ := m_near W _ ((isOpenMap_of_isOpen_range₃ π c1 c2 _ isOpen_interior).preimage W.con.1) ⟨1, mem_interior_iff_mem_nhds.2 m, by simp⟩
  obtain ⟨z, s, s1, s2, s3, s4⟩ := chn (Qb p) W.d W.Ω W.t W.tb x y S
  obtain ⟨e', ⟨h, h1, h2⟩, h3, h4⟩ := hS s s1 s2
  refine ⟨h, interior_subset h1, ch z s4 _ (nv_se_conj (r.comp π) ρ h⁻¹ (by simp [h2, hr, h4]) (fun a ha => ?_) k)⟩
  exact (cj e x y hy _).1 ((cj e' z y (by rw [h3, h4]; exact s3) _).2 (by simpa [← h2, mul_assoc] using ha))
end ProPGrothendieck.SurfaceActionLimitTower.M
