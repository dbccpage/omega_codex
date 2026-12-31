import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)
def tnz : SurfaceGroupOuterActions.K.Y.HandleIndex M.g ⊕ Fin M.n → M.Q := Sum.elim (Sum.elim M.a M.b) fun c => M.x c.succ
theorem existsUnique_locallyConstant_hom_of_isPGroup (P : Type) [Group P] [Finite P] (h : IsPGroup p P) (α : SurfaceGroupOuterActions.K.Y.HandleIndex M.g ⊕ Fin M.n → P) : ∃! t : M.Q →* P, IsLocallyConstant t ∧ t ∘ tnz M = α := by
  have r : ∀ {G : Type} [Group G] (a b : Fin M.g → G) (ξ : Fin (M.n + 1) → G), CuspedSurfaceGroupWeights.rel a b ξ = 1 ↔
      ξ 0 = (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod⁻¹ * (List.ofFn fun c => ξ (Fin.succ c)).prod⁻¹ := fun a b ξ => by
    rw [CuspedSurfaceGroupWeights.rel, List.ofFn_succ, List.prod_cons, eq_mul_inv_iff_mul_eq, eq_comm (b := _⁻¹), inv_eq_iff_mul_eq_one]
  refine (existsUnique_congr fun t => and_congr_right' ?_).1 (M.mk'.2.2.2 P h (fun i => α (.inl (.inl i))) (fun i => α (.inl (.inr i)))
    (Fin.cons ((List.ofFn fun i => α (.inl (.inl i)) * α (.inl (.inr i)) * (α (.inl (.inl i)))⁻¹ * (α (.inl (.inr i)))⁻¹).prod⁻¹ * (List.ofFn fun c => α (.inr c)).prod⁻¹) fun c => α (.inr c)) ((r _ _ _).2 rfl))
  refine ⟨fun ⟨u, v, w⟩ => funext fun i => ?_, ?_⟩
  · rcases i with (i | i) | i
    exacts [u i, v i, w i.succ]
  · rintro rfl
    refine ⟨fun _ => rfl, fun _ => rfl, Fin.cases ?_ fun _ => rfl⟩
    rw [(r _ _ _).1 M.mk'.2.2.1]
    simp [map_list_prod, List.map_ofFn, Function.comp_def, tnz]
theorem markedGroup_endomorphismsEquicontinuous : endomorphismsEquicontinuous M.Q := by
  intro U hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := interior U) isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨n, hn⟩ := M.pro N.toSubgroup N.isOpen inferInstance
  have hf : {t : M.Q →* M.Q ⧸ N.toSubgroup | IsLocallyConstant t}.Finite :=
    Set.Finite.of_finite_image (f := fun t => t ∘ tnz M) (Set.toFinite _) fun t ht s hs e => (existsUnique_locallyConstant_hom_of_isPGroup M _ (IsPGroup.of_card hn) _).unique ⟨ht, rfl⟩ ⟨hs, e.symm⟩
  refine ((eventually_all_finite hf).2 fun t ht => IsLocallyConstant.eventually_eq ht 1).mono fun x hx f hc => interior_subset (hN ?_)
  have h2 := hx ((QuotientGroup.mk' N.toSubgroup).comp f) ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N.toSubgroup N.isOpen).comp_continuous hc)
  rw [map_one] at h2
  exact (QuotientGroup.eq_one_iff _).1 h2
instance markedEndomorphism_continuousMul : ContinuousMul (meM M.Q) := continuousMul_meM_of_equicontinuous (markedGroup_endomorphismsEquicontinuous M)
instance auxiliary_lemma : CompactSpace (meM M.Q) := compactSpace_meM_of_equicontinuous (markedGroup_endomorphismsEquicontinuous M)
theorem actsOnSecondHomologyBy_conj (q : M.Q) : M.RaisesMarksToPower (MulAut.conj q) 1 fun _ => q :=
  ⟨(continuous_const.mul continuous_id).mul continuous_const, fun c => by rw [Units.val_one, (M.lop c).2]; rfl⟩
def markedMapMultiplierGroup : Subgroup ((meM M.Q)ˣ × ℤ_[p]ˣ) where
  carrier := {x | ∃ τ, M.RaisesMarksToPower (meK x.1) x.2 τ}
  one_mem' := ⟨_, by simpa using actsOnSecondHomologyBy_conj M 1⟩
  mul_mem' := fun ⟨_, u⟩ ⟨_, v⟩ => ⟨_, actsOnSecondHomologyBy_mul u v⟩
  inv_mem' := fun ⟨_, u⟩ => ⟨_, actsOnSecondHomologyBy_inv u⟩
def markedMapToMulAut : markedMapMultiplierGroup M →* MulAut M.Q := (meK.comp (MonoidHom.fst _ _)).comp (markedMapMultiplierGroup M).subtype
def markedMapMultiplier : markedMapMultiplierGroup M →* ℤ_[p]ˣ := (MonoidHom.snd _ _).comp (markedMapMultiplierGroup M).subtype
def innerMarkedMap : M.Q →* markedMapMultiplierGroup M := ((MonoidHom.inl _ _).comp innerAutomorphismUnit).codRestrict _ fun q => ⟨_, actsOnSecondHomologyBy_conj M q⟩
instance multiplierGroup_compactSpace : CompactSpace (markedMapMultiplierGroup M) := by
  have : IsClosed {z : ((meM M.Q)ˣ × ℤ_[p]ˣ) × (Fin (M.n + 1) → M.Q) | ∀ c, meF z.1.1.1 (M.x c) = z.2 c * M.u c (.ofAdd z.1.2) * (z.2 c)⁻¹} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun c => isClosed_eq ((continuous_meF_apply _).comp (Units.continuous_val.comp (by fun_prop))) ?_
    have : Continuous fun z : ((meM M.Q)ˣ × ℤ_[p]ˣ) × (Fin (M.n + 1) → M.Q) => M.u c (.ofAdd z.1.2) :=
      (M.lop c).1.comp (continuous_ofAdd.comp (Units.continuous_val.comp (by fun_prop)))
    fun_prop
  refine isCompact_iff_compactSpace.1 ?_
  convert this.isCompact.image continuous_fst
  ext x
  exact ⟨fun ⟨τ, h⟩ => ⟨(x, τ), h.2, rfl⟩, by rintro ⟨z, h, rfl⟩; exact ⟨z.2, continuous_endomorphism_apply _, h⟩⟩
variable {M}
theorem markedMapToMulAut_injective : Function.Injective (markedMapToMulAut M) := fun x y u => by
  obtain ⟨_, a⟩ := x.2
  obtain ⟨_, b⟩ := y.2
  exact Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (funext fun q => DFunLike.congr_fun u q))) (actsOnSecondHomologyBy_scalar_unique b (by rwa [show meK y.1.1 = meK x.1.1 from u.symm])))
theorem continuous_markedMapToMulAut_uncurry : Continuous fun x : markedMapMultiplierGroup M × M.Q => markedMapToMulAut M x.1 x.2 :=
  (continuous_meF_uncurry_of_equicontinuous (markedGroup_endomorphismsEquicontinuous M)).comp ((Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)).prodMap continuous_id)
theorem continuous_markedMapToMulAut (x) : Continuous (markedMapToMulAut M x) := continuous_endomorphism_apply _
instance multiplierGroup_totallyDisconnected : TotallyDisconnectedSpace (markedMapMultiplierGroup M) :=
  ⟨isTotallyDisconnected_of_image (f := fun x => (markedMapToMulAut M x : M.Q → M.Q)) (continuous_pi fun q => continuous_markedMapToMulAut_uncurry.comp (Continuous.prodMk_left q)).continuousOn
    (DFunLike.coe_injective.comp markedMapToMulAut_injective) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
theorem markedMapToMulAut_innerMarkedMap (q) : markedMapToMulAut M (innerMarkedMap M q) = MulAut.conj q := rfl
theorem tnJ_tnK_eq_conj (x q) : innerMarkedMap M (markedMapToMulAut M x q) = x * innerMarkedMap M q * x⁻¹ := markedMapToMulAut_injective (by simp only [map_mul, map_inv, markedMapToMulAut_innerMarkedMap]; ext y; simp)
instance innerMarkedMap_range_normal : (innerMarkedMap M).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, tnJ_tnK_eq_conj x q⟩⟩
theorem continuous_tnJ : Continuous (innerMarkedMap M) := (continuous_innerAutomorphismUnit.prodMk continuous_const).subtype_mk _
theorem continuous_tnX : Continuous (markedMapMultiplier M) := continuous_snd.comp continuous_subtype_val
theorem exists_markedMap_of_actsOnSecondHomologyBy {c v τ} (b : M.RaisesMarksToPower c v τ) : ∃ x, markedMapToMulAut M x = c ∧ markedMapMultiplier M x = v := ⟨⟨(unitOfContinuousMulAut c b.1 (actsOnSecondHomologyBy_inv b).1, v), τ, b⟩, rfl, rfl⟩
theorem exists_continuous_hom_markedMapMultiplierGroup {E : Type} [Group E] [TopologicalSpace E] (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ) (ck : ∀ q, Continuous fun e => κ e q) (b : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) :
    ∃ φ : E →* markedMapMultiplierGroup M, Continuous φ ∧ ∀ e, markedMapToMulAut M (φ e) = κ e ∧ markedMapMultiplier M (φ e) = χ e := by
  choose f u v using fun e => exists_markedMap_of_actsOnSecondHomologyBy (b e).choose_spec
  refine ⟨.mk' f fun x y => markedMapToMulAut_injective (by simp [u]), ?_, fun e => ⟨u e, v e⟩⟩
  refine ((continuous_pi fun q => continuous_markedMapToMulAut_uncurry.comp (Continuous.prodMk_left q)).isClosedEmbedding (f := fun x => (markedMapToMulAut M x : M.Q → M.Q)) (DFunLike.coe_injective.comp markedMapToMulAut_injective)).isInducing.continuous_iff.2 ?_
  exact continuous_pi fun q => (ck q).congr fun e => (DFunLike.congr_fun (u e) q).symm
end ProPGrothendieck.MarkedSurfaceGroups
