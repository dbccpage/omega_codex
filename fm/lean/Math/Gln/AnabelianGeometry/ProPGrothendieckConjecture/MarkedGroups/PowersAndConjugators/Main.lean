import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck
abbrev powerConjugatorAutTriple {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) : Type := ℤ_[p]ˣ × (Fin (M.n + 1) → M.Q) × (meM M.Y.Q)ˣ
section
variable (cn : DoubleOfMapProperties) {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
include cn
theorem double_map_unique {k v v' φ φ'} (h : M.IsDoubleOfAut k v φ) (h' : M.IsDoubleOfAut k v' φ') : φ = φ' := by
  obtain ⟨-, τ, -, b, -⟩ := id h
  obtain ⟨-, τ', -, b', -⟩ := id h'
  obtain ⟨u, w⟩ := ((cn p M).2 k v).1 τ b
  rw [w v' τ' b'] at h'
  exact u.unique h h'
theorem exists_continuous_action_on_double {E : Type} [Group E] [TopologicalSpace E] (κ : E →* MulAut M.Q) (χ : E → ℤ_[p]ˣ) (ck : ∀ q, Continuous fun e => κ e q)
    (b : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) : ∃ Φ : E →* (meM M.Y.Q)ˣ, Continuous Φ ∧ ∀ e, M.IsDoubleOfAut (κ e) (χ e) (meK (Φ e)) := by
  have he := endomorphismsEquicontinuous_of_proP M.dbl.1 M.Y.sf
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have ik : Function.Injective (meK : (meM M.Y.Q)ˣ → _) := fun _ _ u => Units.ext (endomorphism_coe_injective (funext fun q => DFunLike.congr_fun u q))
  have ex (e) : ∃ f : (meM M.Y.Q)ˣ, M.IsDoubleOfAut (κ e) (χ e) (meK f) := by
    obtain ⟨τ, t⟩ := b e
    obtain ⟨c, h, -⟩ := (((cn p M).2 _ _).1 τ t).1
    exact ⟨unitOfContinuousMulAut c h.1 (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv) h.1), h⟩
  choose f hf using ex
  refine ⟨.mk' f fun x y => ik (double_map_unique cn (hf _) (v' := χ x * χ y) ?_), continuous_iff_isClosed.2 fun C hC => ?_, hf⟩
  · rw [map_mul, map_mul]
    exact (((cn p M).2 _ _).2 _ (hf x)).2.2.1 _ _ _ (hf y)
  obtain ⟨-, -, ci, ci', -⟩ := M.dbl
  let s : E × powerConjugatorAutTriple M → M.Y.Q := fun w => M.i (w.2.2.1 M.o) * (M.i' (w.2.2.1 M.o))⁻¹
  have cs : Continuous s := by fun_prop
  have c1 (q) : Continuous fun w : E × powerConjugatorAutTriple M => κ w.1 q := (ck q).comp continuous_fst
  have c2 (q) : Continuous fun w : E × powerConjugatorAutTriple M => meK w.2.2.2 q := (continuous_meF_apply q).comp (Units.continuous_val.comp (by fun_prop))
  have c3 (c) : Continuous fun w : E × powerConjugatorAutTriple M => M.u c (.ofAdd w.2.1) := (M.lop c).1.comp (continuous_ofAdd.comp (Units.continuous_val.comp (by fun_prop)))
  have cl : IsClosed {w : E × powerConjugatorAutTriple M | w.2.2.2 ∈ C ∧ (∀ c, κ w.1 (M.x c) = w.2.2.1 c * M.u c (.ofAdd w.2.1) * (w.2.2.1 c)⁻¹) ∧
      (∀ z, meK w.2.2.2 (M.i z) = M.i (κ w.1 z) ∧ meK w.2.2.2 (M.i' z) = s w * M.i' (κ w.1 z) * (s w)⁻¹) ∧
      ∀ c, meK w.2.2.2 (M.t c) = M.i (w.2.2.1 c) * M.t c * (M.i' (w.2.2.1 c))⁻¹ * (s w)⁻¹} := by
    simp only [Set.setOf_and, Set.setOf_forall]
    refine (hC.preimage (f := fun w : E × powerConjugatorAutTriple M => w.2.2.2) (by fun_prop)).inter (.inter (isClosed_iInter fun c => isClosed_eq (c1 _) ?_)
      (.inter (isClosed_iInter fun z => .inter (isClosed_eq (c2 _) (ci.comp (c1 _))) (isClosed_eq (c2 _) ?_)) (isClosed_iInter fun c => isClosed_eq (c2 _) ?_)))
    · have := c3 c; fun_prop
    · exact (cs.mul (ci'.comp (c1 _))).mul cs.inv
    · fun_prop
  convert isClosedMap_fst_of_compactSpace _ cl using 1
  ext e
  constructor
  · intro m
    obtain ⟨-, τ, _, t, rfl, u, v⟩ := hf e
    exact ⟨(e, χ e, τ, f e), ⟨m, t.2, u, v⟩, rfl⟩
  · rintro ⟨⟨e, v, τ, g⟩, ⟨m, t, u, w⟩, rfl⟩
    obtain ⟨_, t'⟩ := b e
    have : f e = g := ik (double_map_unique cn (hf e) (v' := v) ⟨continuous_endomorphism_apply _, τ, _, ⟨t'.1, t⟩, rfl, u, w⟩)
    exact show f e ∈ C from this ▸ m
end
theorem doubleOfExtension_of_proTwoSections (cn : DoubleOfMapProperties) : DoubleOfExtension := by
  intro p _ M E Γ _ _ _ _ _ _ _ _ _ _ j κ π χ cj ij cπ kr jk b
  have ck (q) : Continuous fun e => κ e q := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, jk]; fun_prop)
  obtain ⟨Φ, cΦ, hΦ⟩ := exists_continuous_action_on_double cn κ χ ck b
  have he := endomorphismsEquicontinuous_of_proP M.dbl.1 M.Y.sf
  have := continuousMul_meM_of_equicontinuous he
  let J : M.Y.Q →* (meM M.Y.Q)ˣ × Γ := (MonoidHom.inl _ _).comp innerAutomorphismUnit
  let k : (meM M.Y.Q)ˣ × Γ →* MulAut M.Y.Q := meK.comp (MonoidHom.fst _ _)
  let m : E →* (meM M.Y.Q)ˣ × Γ := Φ.prod π
  have ex {x y : (meM M.Y.Q)ˣ × Γ} (u : k x = k y) (v : x.2 = y.2) : x = y := Prod.ext (Units.ext (endomorphism_coe_injective (funext fun q => DFunLike.congr_fun u q))) v
  have kj (q) : k (J q) = MulAut.conj q := rfl
  have Jk (x q) : J (k x q) = x * J q * x⁻¹ := ex (by simp only [map_mul, map_inv, kj]; ext y; simp) (show 1 = x.2 * 1 * x.2⁻¹ by simp)
  have : J.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, Jk x q⟩⟩
  have cJ : Continuous J := continuous_innerAutomorphismUnit.prodMk continuous_const
  have cm : Continuous m := cΦ.prodMk cπ
  have pj (q) : π (j q) = 1 := by rw [← MonoidHom.mem_ker, kr]; exact ⟨q, rfl⟩
  have mj (q) : m (j q) = J (M.i q) := by
    refine ex (double_map_unique cn (hΦ _) (v' := 1) ?_) (pj q)
    rw [show κ (j q) = MulAut.conj q from MulEquiv.ext fun z => ij (by simp [jk])]
    exact (cn p M).1 q
  let G := J.range ⊔ m.range
  have hG {x} (h : x ∈ G) : ∃ d e, x = J d * m e := by
    obtain ⟨_, ⟨d, rfl⟩, _, ⟨e, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 h
    exact ⟨d, e, rfl⟩
  have JG (d) : J d ∈ G := Subgroup.mem_sup_left ⟨d, rfl⟩
  have mG (e) : m e ∈ G := Subgroup.mem_sup_right ⟨e, rfl⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (by
    convert isCompact_range (f := fun x : M.Y.Q × E => J x.1 * m x.2) (by fun_prop) using 1
    ext x
    exact ⟨fun h => let ⟨d, e, u⟩ := hG h; ⟨(d, e), u.symm⟩, by rintro ⟨y, rfl⟩; exact mul_mem (JG _) (mG _)⟩)
  have : TotallyDisconnectedSpace G :=
    ⟨isTotallyDisconnected_of_image (f := fun e : G => ((meF e.1.1.1 : M.Y.Q → M.Y.Q), e.1.2))
      ((isEmbedding_meF.continuous.comp (Units.continuous_val.comp (by fun_prop))).prodMk (by fun_prop)).continuousOn
      (fun e f u => Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (Prod.mk.inj u).1)) (Prod.mk.inj u).2))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have iJ : Function.Injective J := (injective_iff_map_eq_one _).2 fun d h => NodalSurfaceGroup.as_center M.dbl.1 M.dbl.2.1 (c := d) fun s => by
    have := DFunLike.congr_fun ((kj d).symm.trans (congrArg k h)) s
    simp only [map_one, MulAut.conj_apply, MulAut.one_apply] at this
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  have kk : ((MonoidHom.snd _ _).comp G.subtype).ker = (J.codRestrict G JG).range := by
    ext ⟨x, h⟩
    constructor
    · intro u
      obtain ⟨d, e, rfl⟩ := hG h
      obtain ⟨q, rfl⟩ : e ∈ j.range := kr ▸ (one_mul (π e)).symm.trans u
      exact ⟨d * M.i q, Subtype.ext (show J _ = J d * m (j q) by rw [map_mul, mj])⟩
    · rintro ⟨d, u⟩
      rw [← u]; rfl
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, J.codRestrict G JG, k.comp G.subtype,
    (MonoidHom.snd _ _).comp G.subtype, m.codRestrict G mG, ⟨cj, ij, cm.subtype_mk _, jk, MonoidHom.ext fun q => Subtype.ext (mj q), hΦ, fun z => ?_, ?_⟩,
    cJ.subtype_mk _, fun x y u => iJ (congrArg Subtype.val u), continuous_snd.comp continuous_subtype_val, kk, rfl, fun e q => Subtype.ext (Jk e.1 q)⟩
  · obtain ⟨d, e, u⟩ := hG z.2
    exact ⟨d, e, Subtype.ext u⟩
  · rw [← kk, ← kr]; rfl
end ProPGrothendieck.MarkedSurfaceGroups
