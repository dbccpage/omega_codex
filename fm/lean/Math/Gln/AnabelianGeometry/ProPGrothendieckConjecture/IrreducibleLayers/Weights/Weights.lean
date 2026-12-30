import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsInertiaSectionWithSenOperators IsSenOperator SenTheoryOnInertia cH)
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
  {X : Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure inertiaCharacterFrame : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ e, π e ∈ B → r (π e) ∈ padicInertiaSubgroup p → X.χ (pr e) = padicCyclotomicChar (r (π e))
  geo : ∀ q, rb (X.j q) = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  lj : ∀ q, ∃ e, pr e = X.j q ∧ π e = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : X.E →* Matrix n n ℚ_[p]}
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : inertiaCharacterFrame r B In pr π rb)
include D
theorem belyiFunction_eval_eq_eval (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Ξ) →
    ∀ Φ, SurfaceGroupOuterActions.IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  have o : IsOpen (U.toSubgroup.comap pr : Set E) := U.isOpen.preimage D.c1
  have : CompactSpace (U.toSubgroup.comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, b, c⟩ := D.fp (U.toSubgroup.comap pr) n (π.comp (Subgroup.subtype _)) (ρ.comp (pr.comp (Subgroup.subtype _))) (D.c2.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact D.op _ o) (h.1.comp (D.c1.comp continuous_subtype_val)) (fun e => (k _ e.2).1)
    fun e m => (D.ine e m).elim (k _ e.2).2.1
  exact ⟨Θ, (nv_preimage_coe_iff _ o _ _ _ _).1 a, fun w P e => (nv_preimage_coe_iff _ o _ _ _ _).1 (b w P e), fun g Ξ e Φ l => c g Ξ ((nv_preimage_coe_iff _ o _ _ _ _).2 e) Φ
    fun T θ u v => l T θ u (by rintro _ ⟨q, rfl⟩; exact v _ fun e => (k _ e.2).2.2 q)⟩
omit [IsTopologicalGroup E] in
theorem exists_open_continuous_inertia_section : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B := by
  let E' := (B.comap π).map pr ⊓ (padicInertiaSubgroup p).comap rb
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (((D.cl.preimage D.c2).isCompact.image D.c1).inter_right ((padicInertiaSubgroup_closed p).preimage D.c3))
  let f : E' →* padicInertiaSubgroup p := (rb.comp E'.subtype).codRestrict _ fun x => x.2.2
  have o : IsOpen (f.range : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
    filter_upwards [continuous_subtype_val.tendsto' (1 : padicInertiaSubgroup p) 1 rfl (D.nb _ (D.op.isOpen_range.mem_nhds ⟨1, map_one π⟩))]
    rintro t ⟨_, ⟨e, rfl⟩, a, b⟩
    exact ⟨⟨pr e, ⟨e, a, rfl⟩, show rb _ ∈ _ by rw [D.cm, b]; exact t.2⟩, Subtype.ext ((D.cm e).trans b)⟩)
  have r1 := D.geo
  let i : X.Q →* f.rangeRestrict.ker := (X.j.codRestrict E' fun q => Subgroup.mem_inf.2 ⟨let ⟨e, k, k'⟩ := D.lj q; ⟨e, show π e ∈ B from k' ▸ one_mem B, k⟩, show rb _ ∈ padicInertiaSubgroup p from r1 q ▸ one_mem _⟩).codRestrict _
    fun q => Subtype.ext (Subtype.ext (r1 q))
  obtain ⟨s, a, b⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p f.range E' f.rangeRestrict o (((D.c3.comp continuous_subtype_val).subtype_mk _).subtype_mk _) f.rangeRestrict_surjective fun N u v => by
    rw [← N.index_comap_of_surjective (f := i)]
    · exact X.pro _ (u.preimage ((X.con.1.subtype_mk _).subtype_mk _)) inferInstance
    rintro ⟨⟨_, ⟨e, k, rfl⟩, l⟩, m⟩
    have m : rb (pr e) = 1 := congrArg (·.1.1) m
    obtain ⟨q, w⟩ := D.ine e (D.bi _ k (D.cm e ▸ m))
    exact ⟨q, Subtype.ext (Subtype.ext (inv_mul_eq_one.1 (D.inj ((X.j q)⁻¹ * pr e) (by simp [w]) (by simp [m, r1]))))⟩
  exact ⟨_, E'.subtype.comp s, o, continuous_subtype_val.comp a, fun t => ⟨congrArg (·.1.1) (b t), (s t).2.1.imp fun e k => k.symm⟩⟩
omit [CompactSpace E] [IsTopologicalGroup E] in
theorem inertiaCharacterFrame_k2 (h : SurfaceGroupOuterActions.IsOuterRepresentation ρ) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) {Θ}
    (v : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ)) : IsSenOperator (ρ.comp s) Θ := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  obtain ⟨P, v⟩ := v
  have u : (U : Set X.E) ∈ nhds 1 := U.isOpen.mem_nhds (one_mem _)
  have := D.op.image_mem_nhds (v.and (D.c1.tendsto' 1 1 (map_one _) u))
  rw [map_one] at this
  refine ⟨P, ?_⟩
  filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (D.nb _ this), c.tendsto' 1 1 (map_one _) u]
  rintro t ⟨_, ⟨e', ⟨a1, a2⟩, rfl⟩, a3, a4⟩ m
  obtain ⟨b1, e, b2, b3⟩ := hs t
  have a4 : r (π e') = t.1.1 := a4
  obtain ⟨q, w⟩ := D.ine (e'⁻¹ * e) (D.bi _ (by simpa using mul_mem (inv_mem a3) b3) (by simp [a4, ← D.cm e, b2, b1]))
  have z := (k _ (by simpa [b2] using mul_mem (inv_mem a2) m)).2.1 q w
  have z : ρ (s t) = ρ (pr e') := by simpa [← map_mul, b2] using congrArg (ρ (pr e') * ·) z
  have := a1 a3
  simp only [Function.comp, a4, ← z] at this
  exact this
theorem exists_section_diagonal_weight_operators (se : SenTheoryOnInertia) (G : Subgroup X.E) (hG : ∀ x ∈ G, ∃ e, pr e = x ∧ r (π e) = 1) : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E) (Θ : Fam p X.E), IsInertiaSectionWithSenOperators s Θ ∧ IR.IsRigidFamily G Θ ∧ ∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), SurfaceGroupOuterActions.IsOuterRepresentation ρ →
    ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) → EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i := by
  obtain ⟨H, s, o, c, hs⟩ := exists_open_continuous_inertia_section D
  obtain ⟨Θ, a, b⟩ := se p H X.odd o
  have x : ∀ t, X.χ (s t) = cH t := fun t => by
    obtain ⟨a, e, b, c⟩ := hs t
    have d : r (π e) = t := by rw [← D.cm, b, a]
    rw [← b, D.chi e c (d ▸ t.1.2), d]; rfl
  refine ⟨H, s, fun ι _ _ ρ => Θ ι (ρ.comp s), ⟨o, c, x, ⟨fun ρ e => a.1 _ fun t => by rw [← x, ← e]; rfl, fun ι κ _ _ _ _ ρ ρ' u v => ⟨fun A e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).1 A
    (c.tendsto' 1 1 (map_one _) e), fun r e => (a.2 ι κ _ _ (u.comp c) (v.comp c)).2 _ fun t => e _⟩⟩, fun ι _ _ ρ u => ((b ι _ (u.comp c)).1 _).2 rfl⟩, fun ι _ _ ρ Φ h l y m => ?_, fun ι _ _ ρ h => ?_⟩ <;>
    obtain ⟨T, t1, t2, t3⟩ := belyiFunction_eval_eq_eval D h <;> obtain rfl := ((b ι _ (h.1.comp c)).1 _).1 (inertiaCharacterFrame_k2 D h c hs t1)
  · obtain ⟨e, rfl, m'⟩ := hG y m
    refine t3 (π e) _ ?_ Φ l
    obtain ⟨P, t1⟩ := t1
    let u : GL ι ℂ_[p] := ((algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ).toHomUnits (pr e)
    refine ⟨u * P, ?_⟩
    filter_upwards [Continuous.tendsto' (f := fun y => e⁻¹ * y * e) (by fun_prop) 1 1 (by simp) t1] with y k k' l l1 l2
    have r1 : r (π (e⁻¹ * y * e)) = r (π y) := by simp [m']
    have := k (by simpa using k') l l1
    simp only [Function.comp, r1] at this l2 ⊢
    have f := exp_conj_mul_eq_mul_exp u (zC p l • Θ ι (ρ.comp s))
    rw [mul_smul_comm, smul_mul_assoc] at f
    rw [Units.val_mul, ← mul_assoc]
    erw [f, map_smul_bc_mul]
    rw [mul_assoc, ← this l2, ← mul_assoc, ← mul_assoc]
    congr 1
    change _ = bc (ρ (pr e)) * _
    simp [bc, ← Matrix.map_mul, ← map_mul, mul_assoc]
  · exact t2
theorem cyclotomic_weights_le_one (ww : IR.WW) (G : Subgroup X.E) (hG : ∀ x ∈ G, ∃ e, pr e = x ∧ r (π e) = 1) (g1 : IsClosed (G : Set X.E)) (g2 : X.j.range ≤ G) (g3 : G ≤ X.χ.ker) (g4 : IrreducibleOnCofinalLayers p (ka G))
    (O : OpenSubgroup X.Q) (f : O →* Multiplicative ℂ_[p]) (cf : Continuous f) : (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧
      ∃ m : ℕ, m ≤ 1 ∧ ∀ᶠ e in nhds (1 : E), π e ∈ B → ∀ u v : O, (v : X.Q) = X.κ (pr e) u → ψ v = zC p (padicCyclotomicChar (r (π e))) ^ m * r (π e) • ψ u} := by
  obtain ⟨H, s, Θ, pt, rg, ho⟩ := exists_section_diagonal_weight_operators D SurfaceGroupOuterActions.se_holds₂ G hG
  obtain ⟨w1, w2⟩ := ww p X G g1 g2 g3 g4 H s Θ pt rg
  have hA := layerCohomology_holds
  obtain ⟨O', le, st, -⟩ := (hA.1 p X O.toSubgroup).1 O.isOpen
  obtain ⟨-, d, ρ, φ, tf, hm⟩ := (hA.1 p X O').2 st
  obtain ⟨w, T, u, v⟩ := exists_diagonalization_weights_zero_neg_one hA (senEigenvectors_of_senTheoryOnInertia SurfaceGroupOuterActions.se_holds₂) pt w1 w2 tf hm
  exact mem_span_cyclotomic_eigenhoms hA tf hm O le _ D.c1 _ _ w u (ho _ ρ (hA.2 p X _ ρ φ O' tf hm).2.1 w T v) f cf
end ProPGrothendieck.IR
