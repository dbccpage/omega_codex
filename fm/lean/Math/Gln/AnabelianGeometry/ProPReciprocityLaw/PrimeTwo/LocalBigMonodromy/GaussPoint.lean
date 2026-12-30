import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.GaussPoint.TateTheorems
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology IntermediateField
open Forms.Rigidity.MochizukiProPIsomorphism (IsParameter IsGaussValuation RootSystem)
open AnabelianReciprocityLaw.DeRham (act)

variable {p : ℕ} [hp : Fact p.Prime]

namespace Gauss
variable {Ω K G : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] (t : Ω) [ht : IsParameter (PadicAlgCl p) t]

variable (p) in
theorem exists_completion : ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K) (_ : IsUltrametricDist K)
    (_ : CharZero K) (_ : IsAlgClosed K) (_ : NormedAlgebra ℂ_[p] K) (_ : Algebra Ω K), DenseRange (algebraMap Ω K) ∧
    (∀ c : PadicAlgCl p, algebraMap ℂ_[p] K c = algebraMap Ω K (algebraMap _ Ω c)) ∧
    IsGaussValuation (PadicAlgCl p) t ((NormedField.toAbsoluteValue K).comp (algebraMap Ω K).injective) := by
  obtain ⟨v, hv⟩ := Forms.Rigidity.MochizukiProPIsomorphism.GaussPoint.exists_isGaussValuation (PadicAlgCl p) t
  obtain ⟨K, _, _, _, _, dense, norm⟩ : ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : CompleteSpace K)
      (_ : IsUltrametricDist K) (_ : Algebra Ω K), DenseRange (algebraMap Ω K) ∧ ∀ x, ‖algebraMap Ω K x‖ = v x := by
    let := v.toNormedField
    have : IsUltrametricDist Ω := .isUltrametricDist_of_isNonarchimedean_norm hv.1
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm (PadicAlgCl p)
    let : NontriviallyNormedField (UniformSpace.Completion Ω) :=
      ⟨(algebraMap _ Ω a : Ω), by rw [UniformSpace.Completion.norm_coe]; exact ha.trans_eq (hv.2 a).symm⟩
    exact ⟨_, this, inferInstance, .of_normedAlgebra Ω, inferInstance, UniformSpace.Completion.denseRange_coe,
      UniformSpace.Completion.norm_coe⟩
  obtain ⟨f, iso, hf⟩ := Forms.Rigidity.MochizukiProPIsomorphism.GaussPoint.exists_ringHom_extend (algebraMap (PadicAlgCl p) ℂ_[p])
    UniformSpace.Completion.denseRange_coe ((algebraMap Ω K).comp (algebraMap _ Ω))
    fun c => ((norm _).trans (hv.2 c)).trans (PadicComplex.norm_extends p c).symm
  replace iso := iso.norm_map_of_map_zero f.map_zero
  have : CharZero K := (f.charZero_iff f.injective).1 inferInstance
  refine ⟨K, ‹_›, ‹_›, ‹_›, ‹_›, .of_denseRange dense,
    { f.toAlgebra with norm_smul_le c x := iso c ▸ norm_mul_le (f c) x }, ‹_›, dense, hf, ?_⟩
  rwa [show (NormedField.toAbsoluteValue K).comp (algebraMap Ω K).injective = v from AbsoluteValue.ext norm]

variable [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
  [NormedAlgebra ℚ_[p] K]

section
variable [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] (PadicAlgCl p) Ω]

variable (p) in
theorem normal : Normal ℚ_[p]⟮t⟯ Ω := by
  let E := algebraicClosure ℚ_[p]⟮t⟯ Ω
  have := Forms.Rigidity.MochizukiProPIsomorphism.GaussPoint.isAlgebraic_of_eq (PadicAlgCl p) t (L := E)
    (s := algebraMap ℚ_[p]⟮t⟯ E (AdjoinSimple.gen ℚ_[p] t)) rfl fun c =>
    ⟨⟨algebraMap _ Ω c, mem_algebraicClosure_iff'.2 (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).algebraMap.tower_top⟩, rfl⟩
  exact { toIsAlgebraic := .trans _ E Ω, splits' _ := IsAlgClosed.splits _ }

variable (p) [Algebra Ω K] [IsScalarTower ℚ_[p] Ω K]

theorem exists_group (dense : DenseRange (algebraMap Ω K)) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
      (_ : TotallyDisconnectedSpace G) (_ : MulSemiringAction G K) (_ : SMulCommClass G ℚ_[p] K) (aut : G →* Ω ≃+* Ω),
      IsGaloisAction ℚ_[p]⟮algebraMap Ω K t⟯ K G ∧ (∀ g x, algebraMap Ω K (aut g x) = g • algebraMap Ω K x) ∧
      ∀ x, ∀ᶠ g in 𝓝 1, aut g x = x := by
  have := normal p t
  have le : ℚ_[p]⟮t⟯ ≤ ℚ_[p]⟮algebraMap Ω K t⟯.comap (IsScalarTower.toAlgHom ℚ_[p] Ω K) :=
    adjoin_simple_le_iff.2 (mem_adjoin_simple_self ℚ_[p] (algebraMap Ω K t))
  let ι : ℚ_[p]⟮t⟯ →+* ℚ_[p]⟮algebraMap Ω K t⟯ := (algebraMap Ω K).restrict _ _ fun _ hx => le hx
  have integral (x : Ω) : IsIntegral ℚ_[p]⟮algebraMap Ω K t⟯ (algebraMap Ω K x) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]⟮t⟯) x).map_of_comp_eq ι (algebraMap Ω K) rfl
  obtain ⟨G, _, _, _, _, _, _, h⟩ := exists_isGaloisAction (p := p) (L := ℚ_[p]⟮algebraMap Ω K t⟯) (K := K)
    (by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; exact Padic.norm_p_lt_one)
    (dense.mono (Set.range_subset_iff.2 integral))
  have : SMulCommClass G ℚ_[p]⟮t⟯ K := ⟨fun g a x => by
    rw [Algebra.smul_def a, Algebra.smul_def a, smul_mul']
    exact congrArg (· * _) (h.smul_algebraMap g (ι a))⟩
  let aut : G →* Ω ≃+* Ω := (MulSemiringAction.toRingEquiv _ Ω).comp <|
    (AlgEquiv.restrictNormalHom Ω).comp (MulSemiringAction.toAlgAut G ℚ_[p]⟮t⟯ K)
  have hom (g x) : algebraMap Ω K (aut g x) = g • algebraMap Ω K x :=
    (MulSemiringAction.toAlgAut G ℚ_[p]⟮t⟯ K g).restrictNormal_commutes Ω x
  refine ⟨G, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨fun g a x => ?_⟩, aut, h, hom, fun x => ?_⟩
  · simpa only [algebraMap_smul] using smul_comm g (algebraMap ℚ_[p] ℚ_[p]⟮t⟯ a) x
  · exact ((h.isLocallyConstant (integral x)).eventually_eq 1).mono fun g hg =>
      (algebraMap Ω K).injective (by rw [hom, hg, one_smul])

end

variable [NormedAlgebra ℂ_[p] K] [Algebra (PadicAlgCl p) K] [IsScalarTower ℚ_[p] (PadicAlgCl p) K]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] K] [IsScalarTower ℚ_[p] ℂ_[p] K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [MulSemiringAction G K] [SMulCommClass G ℚ_[p] K]

def IsGaussAction.gaussPointField₂ {t : K} (h : IsGaussAction p G t) {R : RootSystem p (PadicAlgCl p)} {η : G → ℤ_[p]}
    (hη : IsKummerCocycle R t η) (hT : AnabelianReciprocityLaw.DeRham.AxSenTate p) : GaussPointField p where
  K := K
  G := G
  norm_smul := h.norm_smul
  continuous_smul := h.continuous_smul
  res := res p K
  map_nhds := h.map_nhds
  smul_algebraMap g c := by
    refine UniformSpace.Completion.induction_on c (isClosed_eq ?_ ?_) fun a => ?_
    · exact (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom G K g) (h.norm_smul g)).continuous.comp
        (continuous_algebraMap ℂ_[p] K)
    · exact (continuous_algebraMap ℂ_[p] K).comp (AnabelianReciprocityLaw.DeRham.continuous_act _)
    · rw [AnabelianReciprocityLaw.DeRham.act_coe]
      simp only [PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply, smul_const]
  t := t
  smul_t := h.smul_t
  t_ne c e := by
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt c one_pos
    rw [← (algebraMap_isometry ℂ_[p] K).dist_eq, ← e, dist_eq_norm, PadicComplex.coe_eq,
      ← IsScalarTower.algebraMap_apply] at ha
    exact ha.not_ge ((le_max_left ..).trans (h.isGauss.map_sub a).ge)
  kummer g := algebraMap ℚ_[p] _ (η g)
  continuous_kummer := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp
    ((continuous_subtype_val : Continuous ((↑) : ℤ_[p] → ℚ_[p])).comp hη.continuous)
  kummer_mul g g' := by rw [hη.map_mul, map_add, map_mul]; rfl
  act_kummer σ _ := AnabelianReciprocityLaw.DeRham.act_algebraMap σ _
  ax := h.ax.imp fun _ hC => ⟨hC.1, fun _ _ x δ hδ hx => (hC.2 x δ hδ).imp fun _ hy => ⟨fun g hg => hy.2 g (hx g hg), hy.1⟩⟩
  tate U := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
    simp only [algebraMap_smul]
    exact h.tate hη U.toSubgroup
  twist n x hn hx := by
    obtain ⟨W, hW, isOpen, one⟩ := eventually_nhds_iff.1 hx
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
    have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
    refine h.twist hT hn U.toSubgroup fun g hg => ?_
    rw [← algebraMap_smul ℂ_[p] (AnabelianReciprocityLaw.DeRham.cyclotomic _ ^ n), map_pow]
    exact hW g (hU hg)

end Gauss

theorem gaussPointFieldExists (hT : AnabelianReciprocityLaw.DeRham.AxSenTate p) : GaussPointFieldExists₂ p := by
  intro Ω _ _ _ t _ R
  obtain ⟨K, _, _, _, _, _, _, _, dense, const, hv⟩ := Gauss.exists_completion p t
  let : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap _ _)).toAlgebra
  let : Algebra (PadicAlgCl p) K := ((algebraMap ℂ_[p] K).comp (algebraMap _ _)).toAlgebra
  let : NormedAlgebra ℚ_[p] K := .restrictScalars ℚ_[p] ℂ_[p] K
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower (PadicAlgCl p) ℂ_[p] K := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ_[p] ℂ_[p] K := .of_algebraMap_eq' rfl
  have : IsScalarTower (PadicAlgCl p) Ω K := .of_algebraMap_eq const
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) K := .to₁₂₄ _ _ ℂ_[p] _
  have : IsScalarTower ℚ_[p] Ω K := .to₁₃₄ _ (PadicAlgCl p) _ _
  obtain ⟨G, _, _, _, _, _, _, _, aut, h, hom, fixed⟩ := Gauss.exists_group p t dense
  replace h : Gauss.IsGaussAction p G (algebraMap Ω K t) := ⟨h,
    (Forms.Rigidity.MochizukiProPIsomorphism.GaussPoint.isGaussValuation_algHom (IsScalarTower.toAlgHom (PadicAlgCl p) Ω K)
      (w := NormedField.toAbsoluteValue K) IsUltrametricDist.isNonarchimedean_norm fun _ => rfl).2 hv⟩
  obtain ⟨η, hη⟩ := Gauss.exists_isKummerCocycle R h.ne_zero h.smul_t fun _ _ hy =>
    h.isLocallyConstant (Gauss.isIntegral_root hy)
  have root (g : G) (hg : Gauss.res p K g = 1) (n y) (hy : y ^ p ^ n = t) : aut g y = R.pow n (η g) • y :=
    (algebraMap Ω K).injective <| by
      rw [hom, hη.smul_root (n := n) hg (by rw [← map_pow, hy])]
      exact (map_smul (IsScalarTower.toAlgHom (PadicAlgCl p) Ω K) _ y).symm
  exact ⟨h.gaussPointField₂ hη hT, ⟨algebraMap Ω K, fun c => (const c).symm, rfl, hv, aut, hom, fixed,
    fun g hg => ⟨η g, rfl, root g hg⟩⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Two
