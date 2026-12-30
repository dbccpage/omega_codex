import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.Representation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Averages
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open Matrix MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction MvPowerSeries.WithPiTopology Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ u_as)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U B : Subgroup Y.Q}
theorem t0_pi (st : SO.U.IsSaturatedLatticePreimage U B) {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) : ∃ (n : ℕ) (π : U →* Fin n → Multiplicative ℤ_[p]), Continuous π ∧ Function.Surjective π ∧ B.subgroupOf U = π.ker := by
  classical
  have ub := ub_of_uv proP_surfaceGroup₂ u
  have := ub.1
  obtain ⟨L, l1, l2, -, -, l5⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p U h _ _ ub.2.2.1 u.2.1
  rw [Sum.elim_comp_inl_inr] at l1
  have l4 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ∀ y : U, l y = ∑ i, zC p (L i y).toAdd * l (x i) := fun l a => mem_closed_subgroup_of_generators_mem₄ ub (MonoidHom.eqLocus (.mk' (fun y => ofAdd (l y)) fun u v => a.2.2 _ u.2 _ v.2)
    (.mk' (fun y => ofAdd (∑ i, zC p (L i y).toAdd * l (x i))) fun u v => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type, -ofAdd_sum])) (isClosed_eq (X := ℂ_[p]) (g := fun y => ∑ i, zC p (L i y).toAdd * l (x i)) (a.1.comp continuous_subtype_val)
      (continuous_finsetSum _ fun i _ => (SurfaceActionWeightCriterion.continuous_zC.comp (l1 i).1).mul continuous_const)) fun i => congrArg ofAdd (by simp [(l1 _).2, apply_ite (zC p), -Fintype.sum_sum_type])
  let S : Submodule ℤ_[p] (Fin h ⊕ Fin h → ℤ_[p]) := ⟨⟨⟨{v | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → ∑ i, zC p (v i) * l (x i) = 0}, fun a b l c d => by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, a l c d, b l c d, add_zero]⟩, by simp⟩, fun c v a l d e => by simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, a l d e, mul_zero]⟩
  have : Module.IsTorsionFree ℤ_[p] (_ ⧸ S) := .of_smul_eq_zero fun c => (Submodule.mkQ_surjective S).forall.2 fun v z => or_iff_not_imp_left.2 fun c0 => (Submodule.Quotient.mk_eq_zero _).2 fun l d e => by
    have := (Submodule.Quotient.mk_eq_zero S).1 z l d e
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (by rwa [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero])
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[p]) (M := _ ⧸ S)
  exact ⟨n, .mk' (fun y => (b.equivFun.toLinearMap ∘ₗ S.mkQ) fun i => (L i y).toAdd)
    fun u v => (congrArg _ (funext fun i => map_mul (L i) u v)).trans (map_add (b.equivFun.toLinearMap ∘ₗ S.mkQ) (fun i => (L i u).toAdd) fun i => (L i v).toAdd), (b.equivFun.toLinearMap ∘ₗ S.mkQ).continuous_on_pi.comp (continuous_pi fun i => continuous_toAdd.comp (l1 i).1),
    (b.equivFun.surjective.comp (Submodule.mkQ_surjective S)).comp (f := fun y i => (L i y).toAdd) fun v => (l2 v).imp fun _ => funext, Subgroup.ext fun y => (st y).trans ((and_iff_right y.2).trans
      (.trans (.trans (forall₂_congr fun l a => by rw [l4 l a]) (Submodule.Quotient.mk_eq_zero S).symm) b.equivFun.map_eq_zero_iff.symm))⟩
theorem t0_tor {K G : Subgroup (MulAut Y.Q)} (le : K ≤ G) (so : IsVirtuallySolubleOnLayers G) {J : Type} [Fintype J] {d : ℕ} (jz : ∀ W : Submodule ℂ_[p] (Y.Q → ℂ_[p]), FiniteDimensional ℂ_[p] W → Module.finrank ℂ_[p] W ≤ Fintype.card J →
      (∀ φ ∈ W, IsPolynomialAlongLayer φ ∧ ∀ k ∈ K, φ ∘ k ∈ W) → IsVirtuallySolubleOn K (W : Set (Y.Q → ℂ_[p])) → ∀ k ∈ dr K d, ∀ φ ∈ W, φ ∘ k = φ) (o : IsOpen (U : Set Y.Q)) {ψ : U →* ℂ_[p]} (q : IsOpen (ψ.ker : Set U)) (x : J → U)
    (inj : ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = 0 → c = 0) (kp : ∀ k ∈ K, Continuous k ∧ ∃ g : U → U, ∀ y, (g y : Y.Q) = k y ∧ ψ (g y) = ψ y) {k} (hk : k ∈ dr K d) {g : U → U} (hg : ∀ y, (g y : Y.Q) = k y) {c} (m : c ∈ ContinuousTwistedCocycles ψ) :
    (fun d => d ∘ g - d)^[2] c = 0 := by
  classical
  obtain ⟨O, lO, cr⟩ := exists_cr_le_of_sf proP_surfaceGroup₂ Y.sf (O := ψ.ker.map U.subtype) (o.isOpenMap_subtype_val _ q)
  have le' := lO.trans (Subgroup.map_subtype_le _)
  let R : (U → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := LinearMap.pi fun y => if h : y ∈ O then LinearMap.proj ⟨y, le' h⟩ else 0
  have r1 : ∀ c (y : U), y.1 ∈ O → R c y = c y := fun c y h => by simp [R, h]
  have r0 : ∀ c, ∀ y ∉ O, R c y = 0 := fun c y h => by simp [R, h]
  clear_value R
  have ho : ∀ c ∈ ContinuousTwistedCocycles ψ, IsZeroExtendedHom O (R c) := fun c m => by
    obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ cr.1 (f := c ∘ Subgroup.inclusion le') ((mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_inclusion le')) fun u v => by
      rw [Function.comp_apply, map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, show ψ _ = 1 from (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (lO u.2), one_mul]; rfl
    rwa [show R c = l from funext fun y => (em (y ∈ O)).elim (fun h => (r1 c ⟨y, le' h⟩ h).trans (l2 ⟨y, h⟩).symm) fun h => (r0 c y h).trans (l1.2.1 y h).symm]
  have zk : ∀ k ∈ K, ∀ g : U → U, (∀ y, (g y : Y.Q) = k y) → (∀ y, ψ (g y) = ψ y) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ g ∈ ContinuousTwistedCocycles ψ ∧ R (c ∘ g) = R c ∘ k := fun k m g e => by
    obtain ⟨ck, g', e'⟩ := kp k m
    obtain rfl : g = g' := funext fun y => Subtype.ext ((e y).trans (e' y).1.symm)
    have ke := (C.Ke_of_Cr cr ck).2
    refine ⟨fun y => (e' y).2, fun c z => ⟨IR.comp_mem_continuousTwistedCocycles₂ (continuous_induced_rng.2 ((ck.comp continuous_subtype_val).congr fun y => (e y).symm)) (fun u v => Subtype.ext (by simp [e])) (fun y => (e' y).2) z,
      funext fun y => (em (y ∈ O)).elim (fun h => ?_) fun h => (r0 _ y h).trans (r0 _ _ (mt (ke y).1 h)).symm⟩⟩
    exact (r1 _ ⟨y, le' h⟩ h).trans ((r1 c (g ⟨y, le' h⟩) (by rw [e]; exact (ke y).2 h)).symm.trans (congrArg _ (e _)))
  have i : Function.Injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ψ).subtype) := (injective_iff_map_eq_zero _).2 fun c o => Subtype.ext (inj _ c.2 o)
  have := Module.Finite.of_injective _ i
  obtain ⟨P, e, P0, hP⟩ := so O cr
  have dd : ∀ j, dr (P.map G.subtype ⊓ K) j ≤ (derivedSeries P j).map (G.subtype.comp P.subtype) := fun j => by
    induction j with
    | zero => rw [dr_zero]; rintro _ ⟨⟨a, b, rfl⟩, -⟩; exact ⟨⟨a, b⟩, trivial, rfl⟩
    | succ j ih => rw [dr_succ, derivedSeries_succ, Subgroup.map_commutator]; exact Subgroup.commutator_mono ih ih
  have w := jz ((ContinuousTwistedCocycles ψ).map R) inferInstance ((Submodule.finrank_map_le _ _).trans (by simpa using LinearMap.finrank_le_finrank_of_injective i)) (by
    rintro _ ⟨c, z, rfl⟩
    refine ⟨⟨(ho c z).1, O, 2, cr, (matrixLog_ho (ho c z)).2⟩, fun k m => ?_⟩
    obtain ⟨g, e⟩ := (kp k m).2
    exact ⟨_, ((zk k m g fun y => (e y).1).2 c z).1, ((zk k m g fun y => (e y).1).2 c z).2⟩) ⟨P.map G.subtype ⊓ K, inf_le_right, e, by
      rw [Subgroup.inf_relIndex_right]
      refine fun z => P0 ?_
      have := Subgroup.relIndex_eq_zero_of_le_right le z
      rwa [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective G.subtype_injective] at this, by
      rintro k m _ ⟨c, z, rfl⟩
      obtain ⟨a, b, rfl⟩ := dd e m
      exact hP a b _ (ho c z)⟩ k hk _ ⟨c, m, rfl⟩
  obtain ⟨a1, a2⟩ := zk k (dr_le_self d hk) g hg
  have z1 : ∀ y : U, y.1 ∈ O → (c ∘ g - c) y = 0 := fun y h => by rw [← r1 (c ∘ g - c) y h, map_sub, (a2 c m).2, w, sub_self]; rfl
  have c2 := (mem_Zc_iff_continuous_cocycle.1 (sub_mem (a2 c m).1 m)).2
  show (c ∘ g - c) ∘ g - (c ∘ g - c) = 0
  generalize c ∘ g - c = c at z1 c2
  have := C.normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have z2 : ∀ y, ψ y = 1 → c y = 0 := fun y w => by
    have : ∀ n : ℕ, c (y ^ n) = n * c y := fun n => by
      induction n with
      | zero => simpa using twistedCocycle_one c2
      | succ n i => rw [pow_succ', c2, w, i]; push_cast; ring
    exact (mul_eq_zero.1 ((this _).symm.trans (z1 _ (O.pow_index_mem y.1)))).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)
  refine funext fun y => sub_eq_zero.2 ?_
  have t : ψ (g y * y⁻¹) = 1 := by rw [map_mul, a1, ← map_mul, mul_inv_cancel, map_one]
  have := c2 (g y * y⁻¹) y
  rwa [inv_mul_cancel_right, z2 _ t, t, zero_add, one_mul] at this
theorem t0_op {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} (c : Continuous ψ) {n : ℕ} (n0 : 0 < n) (h : ∀ y, ψ y ^ n = 1) : IsOpen (ψ.ker : Set V) := by
  classical
  rw [show (ψ.ker : Set V) = (ψ ⁻¹' ↑((Polynomial.nthRoots n (1 : ℂ_[p])).toFinset.erase 1))ᶜ from Set.ext fun y => by simp [Polynomial.mem_nthRoots n0, h, MonoidHom.mem_ker]]
  exact ((Finset.finite_toSet _).isClosed.preimage c).isOpen_compl
theorem small_of_mem_sup_inner {D : Subgroup (MulAut Y.Q)} (h : ∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {k} (m : k ∈ D ⊔ In Y) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k := by
  have : (In Y).Normal := ⟨by rintro _ ⟨y, rfl⟩ k; exact ⟨k y, MulEquiv.ext fun z => by simp⟩⟩
  obtain ⟨a, b, _, ⟨q, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
  refine ⟨(h a b).1.comp (C.hasMultiplier_conj_one q).1, fun _ => .rfl, fun u _ => ((h a b).2.2 (MulAut.conj q u) trivial).imp fun v w => ⟨trivial, fun l z => (w.2 l z).trans (congrArg (· + _) ?_)⟩⟩
  exact congrFun (C.form_comp_conj (U := ⊤) ⟨continuousOn_univ.1 z.2.1, fun _ o => (o trivial).elim, fun s e t f => by simpa using (z.2.2.2 s e t f).2⟩ trivial) u
theorem t0_nil {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x} (b : C.IsDualBasisOfForms U l x) {k : MulAut Y.Q} (c : Continuous k) (e : C.IsOpenInvariant k U) {N} (g : IsUnipotentLogarithm U k N) : (C.mx l x k - 1) ^ (Fintype.card I + 1) = 0 := by
  obtain ⟨m, g, -⟩ := g
  have := (C.Eo_aeval_pb_iff_aeval_matrix b c e ((Polynomial.X - 1) ^ m)).1 (by rwa [map_pow, map_sub, Polynomial.aeval_X, map_one])
  rw [map_pow, map_sub, Polynomial.aeval_X, map_one, ← map_one (zC p).mapMatrix, ← map_sub, ← map_pow] at this
  have n := (isNilpotent_charpoly_sub_pow_of_isNilpotent ⟨m, map_injective C.zC_injective (this.trans (map_zero (zC p).mapMatrix).symm)⟩).eq_zero
  have := (C.mx l x k - 1).aeval_self_charpoly
  rw [sub_eq_zero.1 n, map_pow, Polynomial.aeval_X] at this
  rw [pow_succ, this, zero_mul]
end ProPGrothendieck.SO.F
