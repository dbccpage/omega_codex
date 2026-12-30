import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
def conjIntoSelfSubgroup {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] (D : Subgroup P) (c : IsClosed (D : Set P)) : ClosedSubgroup P :=
  let M : Submonoid P :=
    { carrier := {x | ∀ d ∈ D, x * d * x⁻¹ ∈ D}
      one_mem' := fun d m => by simpa using m
      mul_mem' := fun {x y} u v d m => by simpa [mul_assoc] using u _ (v d m) }
  have cl : IsClosed (M : Set P) := by
    show IsClosed {x | ∀ d ∈ D, x * d * x⁻¹ ∈ D}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun _ => c.preimage (f := fun x => x * d * x⁻¹) (by fun_prop)
  { M with
    inv_mem' := fun {x} m => by
      have h : x⁻¹ ∈ closure (Subgroup.closure ({x} : Set P) : Set P) := subset_closure (inv_mem (Subgroup.subset_closure rfl))
      rw [← closure_submonoidClosure_eq_closure_subgroupClosure] at h
      exact closure_minimal (Submonoid.closure_le.2 (Set.singleton_subset_iff.2 m)) cl h
    isClosed' := cl }
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q)
def f1S : Subgroup ((meM Q)ˣ × ℤ_[p]ˣ) where
  carrier := {e | ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (meF e.1.1 ∘ a) (meF e.1.1 ∘ b) l m = e.2 * om p a b l m}
  one_mem' := fun l m _ _ => (one_mul _).symm
  mul_mem' := fun {e f} e1 f1 l m hl hm => by
    have h1 := f1 (l.comp (meF e.1.1)) (m.comp (meF e.1.1)) (hl.comp (continuous_endomorphism_apply _)) (hm.comp (continuous_endomorphism_apply _))
    have h2 : om p a b (l.comp (meF e.1.1)) (m.comp (meF e.1.1)) = _ := e1 l m hl hm
    rw [h2, ← mul_assoc, mul_comm f.2.1] at h1
    exact h1
  inv_mem' := fun {e} e1 l m hl hm => by
    have h1 := e1 (l.comp (meF (e.1⁻¹).1)) (m.comp (meF (e.1⁻¹).1)) (hl.comp (continuous_endomorphism_apply _)) (hm.comp (continuous_endomorphism_apply _))
    have h2 : om p (meF e.1.1 ∘ a) (meF e.1.1 ∘ b) (l.comp (meF (e.1⁻¹).1)) (m.comp (meF (e.1⁻¹).1)) = om p a b l m := by
      simp only [om, MonoidHom.comp_apply, Function.comp_apply, endomorphism_unit_inv_apply_apply]
    rw [h2] at h1
    rw [h1, Prod.snd_inv, Units.inv_mul_cancel_left]
    rfl
theorem f1S_closed : IsClosed (f1S p a b : Set ((meM Q)ˣ × ℤ_[p]ˣ)) := by
  have h2 : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, Continuous fun e : (meM Q)ˣ × ℤ_[p]ˣ => (l (meF e.1.1 q)).toAdd :=
    fun l hl q => continuous_toAdd.comp (hl.comp ((continuous_meF_apply q).comp (Units.continuous_val.comp continuous_fst)))
  show IsClosed {e : (meM Q)ˣ × ℤ_[p]ˣ | ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → _}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun l => isClosed_iInter fun m => isClosed_iInter fun hl => isClosed_iInter fun hm => isClosed_eq ?_ ?_
  · exact continuous_finsetSum _ fun i _ => ((h2 l hl _).mul (h2 m hm _)).sub ((h2 l hl _).mul (h2 m hm _))
  · exact (Units.continuous_val.comp continuous_snd).mul continuous_const
variable {p}
theorem f1_mono {G G' : Set (Q → Q)} (h : G ⊆ G') (s : IrreducibleOnCofinalLayers p G) : IrreducibleOnCofinalLayers p G' := fun U => by
  obtain ⟨O, a, b, ψ, c, d, e⟩ := s U
  exact ⟨O, a, b, ψ, c, d, fun W u v w => e W u v fun k ⟨⟨x, y, z⟩, l⟩ => w k ⟨⟨x, h y, z⟩, l⟩⟩
theorem injective_units_to_mulAut : Function.Injective (meK : (meM Q)ˣ →* MulAut Q) := fun _ _ r => Units.ext (endomorphism_coe_injective (funext fun x => DFunLike.congr_fun r x))
theorem innerAutomorphismUnit_range_normal [IsTopologicalGroup Q] : (innerAutomorphismUnit : Q →* (meM Q)ˣ).range.Normal := ⟨by
  rintro _ ⟨q, rfl⟩ u
  refine ⟨meF u.1 q, Units.ext (endomorphism_coe_injective (funext fun x => ?_))⟩
  change meF u.1 q * x * (meF u.1 q)⁻¹ = meF u.1 (q * meF (u⁻¹).1 x * q⁻¹)
  rw [map_mul, map_mul, endomorphism_unit_apply_inv_apply, map_inv]⟩
end
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (j : Y.Q →* E)
theorem centralizer_discrete_and_Gl_open_subgroup (z1 : Z1) (fi : IrreducibleLayersFiniteIndex) (κ : E →* MulAut Y.Q) (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2) (kj : ∀ q, κ (j q) = MulAut.conj q) (gl : IrreducibleOnCofinalLayers p (cs κ.range)) (E₀ : Subgroup E) (cl : IsClosed (E₀ : Set E))
    (h0 : ∀ e, e ∈ E₀ ↔ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (κ e ∘ Y.a) (κ e ∘ Y.b) l m = 1 * om p Y.a Y.b l m) :
    (∃ N : OpenSubgroup Y.Q, ∀ c, CentralizesModuloInner κ.range c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range) ∧ ∀ U : Subgroup E, IsOpen (U : Set E) → j.range ≤ U → IrreducibleOnCofinalLayers p (cs (U.map κ)) := by
  have hP : ProP p Y.Q := fun U o _ => Y.pro ⟨U, o⟩
  have : CompactSpace E₀ := isCompact_iff_compactSpace.1 cl.isCompact
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  have j0 : j.range ≤ E₀ := by
    rintro _ ⟨q, rfl⟩
    exact (h0 _).2 fun l m _ _ => by simp [om, kj]
  have n0 : ∀ U : Subgroup E, j.range ≤ U → MulAut.conj.range ≤ U.map κ := by
    rintro U u _ ⟨q, rfl⟩
    exact ⟨j q, u ⟨q, rfl⟩, kj q⟩
  have n1 := n0 E₀ j0
  have n2 : ∀ k ∈ E₀.map κ, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨e, o, rfl⟩
    exact ⟨kc e, fun l m u v => ((h0 e).1 o l m u v).trans (one_mul _)⟩
  have g1 : IrreducibleOnCofinalLayers p (cs (E₀.map κ)) := f1_mono (by
    rintro _ ⟨_, ⟨⟨e, rfl⟩, h⟩, rfl⟩
    exact ⟨_, ⟨e, (h0 e).2 ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h), rfl⟩, rfl⟩) (g0_holds p Y κ.range (by rintro _ ⟨e, rfl⟩; exact kc e) gl)
  refine ⟨?_, fun U o u => f1_mono (Set.image_mono (Subgroup.map_mono inf_le_left)) (fi p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf n1 n2 ((U ⊓ E₀).map κ) (Subgroup.map_mono inf_le_right)
    (n0 _ (le_inf u j0)) (fun h0 => ?_) g1)⟩
  · obtain ⟨O, -, cr, ir⟩ := g1 ⊤
    obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf n1 n2 O O.isOpen
    let M : Subgroup (MulAut Y.Q) :=
      { carrier := {k | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O.toSubgroup l → l ∘ k = l}
        mul_mem' := fun {s t} c d l m => by rw [MulAut.coe_mul, ← Function.comp_assoc, c l m, d l m]
        one_mem' := fun l _ => rfl
        inv_mem' := fun {s} c l m => funext fun y => by simpa using (congrFun (c l m) (s⁻¹ y)).symm }
    obtain ⟨N, hN⟩ := z1 p Y.Q Y.g Y.a Y.b _ Y.odd hP Y.sf n1 n2 E₀ (κ.comp (Subgroup.subtype _)) (_ ⊓ M) O O h x χ
      (cκ.comp (continuous_subtype_val.prodMap continuous_id)) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]) ⟨O.isOpen, cr⟩ ⟨O.isOpen, cr⟩ le_rfl u (fun _ => Iff.rfl) ir g1
    exact ⟨N, fun c w => hN c ⟨w.1, fun k m => w.2 k (Subgroup.map_le_range _ _ m)⟩⟩
  · rw [← Subgroup.relIndex_comap] at h0
    have h1 := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) h0
    rw [Subgroup.inf_relIndex_right] at h1
    have := U.quotient_finite_of_isOpen o
    exact U.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero h1)
theorem exists_open_normal_centralizer_mod_inner (G : Subgroup (meM Y.Q)ˣ) (N : OpenSubgroup Y.Q) (hN : ∀ c, CentralizesModuloInner (G.map meK) c → (∀ q, (c q)⁻¹ * q ∈ N) → c ∈ MulAut.conj.range) : ∃ I : Subgroup (meM Y.Q)ˣ, I.Normal ∧
    IsOpen (I : Set (meM Y.Q)ˣ) ∧ innerAutomorphismUnit.range ≤ I ∧ ∀ c ∈ I, (∀ k ∈ G, c * k * c⁻¹ * k⁻¹ ∈ innerAutomorphismUnit.range) → c ∈ innerAutomorphismUnit.range := by
  have he := endomorphismsEquicontinuous_of_proP (fun U o _ => Y.pro ⟨U, o⟩) Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have jn := innerAutomorphismUnit_range_normal (Q := Y.Q)
  have : TotallyDisconnectedSpace (meM Y.Q)ˣ := ⟨isTotallyDisconnected_of_image (f := fun e : (meM Y.Q)ˣ => (meF e.1 : Y.Q → Y.Q))
    (isEmbedding_meF.continuous.comp Units.continuous_val).continuousOn (fun e f k => Units.ext (endomorphism_coe_injective k)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have c1 : Continuous fun z : (meM Y.Q)ˣ × Y.Q => meF z.1.1 z.2 := (continuous_meF_uncurry_of_equicontinuous he).comp (f := fun z : (meM Y.Q)ˣ × Y.Q => (z.1.1, z.2)) (by fun_prop)
  have op : IsClosed (Prod.fst '' {z : (meM Y.Q)ˣ × Y.Q | (meF z.1.1 z.2)⁻¹ * z.2 ∈ N}ᶜ) := isClosedMap_fst_of_compactSpace _
    (N.isOpen.preimage (c1.inv.mul continuous_snd)).isClosed_compl
  obtain ⟨C, hC⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one op.isOpen_compl (by
    rintro ⟨⟨_, q⟩, m, rfl⟩
    exact m (show q⁻¹ * q ∈ N by simp [one_mem]))
  refine ⟨innerAutomorphismUnit.range ⊔ C.toSubgroup, inferInstance, Subgroup.isOpen_mono le_sup_right C.isOpen, le_sup_left, fun c m w => ?_⟩
  obtain ⟨r, m1, c, m2, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
  obtain ⟨q, e⟩ := hN (meK c) ⟨continuous_endomorphism_apply _, by
    rintro _ ⟨k, o, rfl⟩
    obtain ⟨q, e⟩ := mul_mem (mul_mem (inv_mem m1) (w k o)) (jn.conj_mem _ m1 k)
    refine ⟨q, (congrArg meK e).trans ?_⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg meK (by group)⟩ fun q => by_contra fun n => hC m2 ⟨(c, q), n, rfl⟩
  exact mul_mem m1 ⟨q, injective_units_to_mulAut e⟩
end
end ProPGrothendieck.IR
