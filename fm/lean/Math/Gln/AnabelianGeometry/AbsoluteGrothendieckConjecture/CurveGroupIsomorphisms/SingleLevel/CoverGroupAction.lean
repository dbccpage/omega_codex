import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.SingleLevel.OpenSubgroupField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.OpenSubgroupWeights

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_ext as_quot as_conj)
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_map_padicAbsGaloisGroup_of_isOpen {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    {pr : D →* padicAbsGaloisGroup p} (hc : Continuous pr) (ho : IsOpen (pr.range : Set (padicAbsGaloisGroup p))) {W : Subgroup D}
    (hW : IsOpen (W : Set D)) : IsOpen ((W.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hcl : IsClosed ((W.map pr : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((W.isClosed_of_isOpen hW).isCompact.image hc).isClosed
  have : Finite (D ⧸ W) := Subgroup.quotient_finite_of_isOpen W hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (W ⊔ pr.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : Finite (padicAbsGaloisGroup p ⧸ pr.range) := Subgroup.quotient_finite_of_isOpen pr.range ho
  have : pr.range.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (W.map pr).FiniteIndex := ⟨by
    rw [Subgroup.index_map]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  exact (W.map pr).isOpen_of_isClosed_of_finiteIndex hcl

theorem exists_extension_to_algebraicClosure {M F : Type} [Field M] [Group F] {π : GaM M →* F} (G : RingAut (Fx π)) :
    ∃ T : AlgebraicClosure M ≃+* AlgebraicClosure M, ∀ z : Fx π, T z = (G z : Fx π) := by
  have : IsAlgClosure (Fx π) (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := M) _⟩
  exact ⟨IsAlgClosure.equivOfEquiv (AlgebraicClosure M) (AlgebraicClosure M) G,
    fun z => IsAlgClosure.equivOfEquiv_algebraMap _ _ G z⟩

section
variable {F E J F1 M1 : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] [Group F1]
  [Field M1] [Algebra (RatFunc (Qb p)) M1] [FiniteDimensional (RatFunc (Qb p)) M1]
  [Algebra (Qb p) M1] [IsScalarTower (Qb p) (RatFunc (Qb p)) M1]
  {C : Cv p F E J} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {g : ℕ} {N : Subgroup E} {q : N.comap ι →* F1}
  {π1 : GaM M1 →* F1} {i : AlgebraicClosure M1 ≃+* AlgebraicClosure C.M}

theorem coverField_mem_fixedField (h : identifiesOpenSubgroupField p C.π (N.comap ι) q π1 i) (m : M1) :
    i (algebraMap M1 (AlgebraicClosure M1) m) ∈ Fx C.π := by
  rw [IntermediateField.mem_fixedField_iff]
  intro γ hγ
  exact (h.fx _).1 ⟨m, rfl⟩ γ (by rw [MonoidHom.mem_ker.1 hγ]; exact one_mem _)

theorem action_on_coverGroup (hC : Gal C ι pr g) (h : identifiesOpenSubgroupField p C.π (N.comap ι) q π1 i) {y : M1}
    (hy : (RatFunc (Qb p))⟮y⟯ = ⊤) {e : E} (he : e ∈ N)
    (e1 : C.Φ e ⟨_, coverField_mem_fixedField h (algebraMap (RatFunc (Qb p)) M1 RatFunc.X)⟩ =
      ⟨_, coverField_mem_fixedField h (algebraMap (RatFunc (Qb p)) M1 RatFunc.X)⟩)
    (e2 : C.Φ e ⟨_, coverField_mem_fixedField h y⟩ = ⟨_, coverField_mem_fixedField h y⟩) (s : AlgebraicClosure M1 ≃+* AlgebraicClosure M1)
    (a : RingAut M1)
    (hsa : ∀ z : M1, s (algebraMap M1 (AlgebraicClosure M1) z) = algebraMap M1 (AlgebraicClosure M1) (a z))
    (ha : Semi p (pr e) (a : M1 ≃+* M1))
    (a1 : a (algebraMap (RatFunc (Qb p)) M1 RatFunc.X) = algebraMap (RatFunc (Qb p)) M1 RatFunc.X) (a2 : a y = y)
    (r : MulAut F1) (hr : ∀ γ γ' : GaM M1, (∀ z : AlgebraicClosure M1, γ' (s z) = s (γ z)) → π1 γ' = r (π1 γ)) :
    ∃ e' ∈ N, pr e' = pr e ∧ ∀ u u' : N.comap ι, ι u' = e' * ι u * e'⁻¹ → q u' = r (q u) := by
  obtain ⟨-, -, -, -, ⟨-, hι, -, -, hk⟩, ⟨-, hs, -⟩, hsm, hΦ, -, hac, hov⟩ := hC
  obtain ⟨T, hT⟩ := exists_extension_to_algebraicClosure (C.Φ e)
  have hT1 : ∀ z : M1, ((i.trans T).trans i.symm) (algebraMap M1 (AlgebraicClosure M1) z) =
      algebraMap M1 (AlgebraicClosure M1) (a z) := by
    intro z
    refine as_ext (((i.trans T).trans i.symm).toRingHom.comp (algebraMap M1 (AlgebraicClosure M1)))
      ((algebraMap M1 (AlgebraicClosure M1)).comp (a : M1 ≃+* M1).toRingHom) hy (fun c => ?_) ?_ ?_ z
    · have k := hT (algebraMap C.M (Fx C.π) (algebraMap (Qb p) C.M c))
      rw [hov, hsm e c] at k
      show i.symm (T (i _)) = algebraMap M1 (AlgebraicClosure M1) ((a : M1 ≃+* M1) _)
      rw [ha c, i.symm_apply_eq, h.cs, h.cs]
      exact k
    · show i.symm (T (i _)) = algebraMap M1 (AlgebraicClosure M1) (a _)
      rw [a1, i.symm_apply_eq]
      exact (hT ⟨_, coverField_mem_fixedField h _⟩).trans (congrArg Subtype.val e1)
    · show i.symm (T (i _)) = algebraMap M1 (AlgebraicClosure M1) (a _)
      rw [a2, i.symm_apply_eq]
      exact (hT ⟨_, coverField_mem_fixedField h _⟩).trans (congrArg Subtype.val e2)
  obtain ⟨δ1, hδ1⟩ := as_quot _ s a hT1 hsa
  obtain ⟨δ, d1, d2⟩ := h.up δ1
  have h3 : pr (ι (C.π δ)) = 1 := by
    rw [← MonoidHom.mem_ker, ← hk]
    exact ⟨_, rfl⟩
  have h4 : ∀ z : Fx C.π, (C.Φ (ι (C.π δ) * e) z : AlgebraicClosure C.M) = i (s (i.symm z)) := fun z => by
    rw [map_mul, RingAut.mul_apply, hac, ← hT, ← hδ1, ← d2]
    simp
  refine ⟨ι (C.π δ) * e, N.mul_mem d1 he, by rw [map_mul, h3, one_mul], fun u u' hu => ?_⟩
  obtain ⟨γ, hγ⟩ := hs u
  obtain ⟨γ1, g1⟩ := exists_galois_descent_of_mem_openSubgroup h γ (hγ ▸ u.2)
  obtain ⟨γ1', g2⟩ := as_conj (M := M1) s (fun z => ⟨a.symm z, by rw [hsa]; simp⟩) γ1
  obtain ⟨γ2, g3, g4⟩ := h.up γ1'
  rw [← h.qq γ1 γ u g1 hγ, ← hr γ1 γ1' g2, h.qq γ1' γ2 ⟨_, g3⟩ g4 rfl]
  have h5 : ι (C.π γ2) * (ι (C.π δ) * e) = (ι (C.π δ) * e) * ι u := by
    refine hΦ (RingEquiv.ext fun z => Subtype.ext ?_)
    rw [map_mul C.Φ (ι (C.π γ2)), map_mul C.Φ _ (ι u), RingAut.mul_apply, RingAut.mul_apply, hac, h4, h4, ← hγ, hac,
      g4, g2]
    congr 2
    rw [eq_comm, i.symm_apply_eq, ← g1, i.apply_symm_apply]
  exact congrArg q (Subtype.ext (hι (by rw [hu, ← h5, mul_inv_cancel_right])))
end

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
