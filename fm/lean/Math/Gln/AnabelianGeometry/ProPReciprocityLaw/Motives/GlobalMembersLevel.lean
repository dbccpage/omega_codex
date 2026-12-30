import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.FrobeniusDense
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.GlobalMembersHomology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
open NumberField Filter Topology Matrix Module AnabelianReciprocityLaw

variable {K : Type} [Field K] {X : Extension K} {P : Type} [Group P] [TopologicalSpace P]

theorem eventually_inertia_mem [NumberField K] {S : Set (GaloisGroup K)} (hS : S ∈ 𝓝 1) :
    ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → σ ∈ S := by
  obtain ⟨F, hF⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).1 hS
  have : NumberField F := .of_module_finite K F
  filter_upwards [Galois.FrobeniusDense.eventually_restrict_eq_one (K := K) F] with v hv σ hσ
  exact hF (F.toIntermediateField.restrictNormalHom_ker.le (hv σ hσ))

theorem eventually_restrict [NumberField K] (Y : X.Level) {Q : GaloisGroup K → Prop}
    (h : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → Q σ) :
    ∀ᶠ w : Place Y.L in cofinite, ∀ σ, IsInertia w σ → Q (Y.restrict σ) := by
  have under : Tendsto (fun w : Place Y.L => w.under (𝓞 K)) cofinite cofinite := by
    refine .cofinite_of_finite_preimage_singleton fun v => Set.Finite.to_subtype ?_
    refine (Ideal.finite_factors (Ideal.map_ne_bot_of_ne_bot (S := 𝓞 Y.L) v.ne_bot)).subset ?_
    rintro w rfl
    exact Ideal.dvd_iff_le.2 Ideal.map_comap_le
  filter_upwards [under.eventually h] with w hw σ ⟨𝔓, _, h𝔓, hσ⟩
  let j := RingOfIntegers.mapRingHom Y.τ.symm.toRingEquiv.toRingHom
  refine hw _ ⟨𝔓.comap j, inferInstance, ⟨Ideal.ext fun x => ?_⟩, fun x => ?_⟩
  · exact (𝔓.mem_of_liesOver w.asIdeal (algebraMap _ _ x)).trans
      (iff_of_eq (congrArg (· ∈ 𝔓) (RingOfIntegers.ext (Y.τ.symm.commutes x).symm)))
  · have : j (Y.restrict σ • x) = σ • j x := RingOfIntegers.ext (Y.τ.symm_apply_apply _)
    rw [Ideal.mem_comap, map_sub, this]
    exact hσ _

structure LevelAction (m : Marking X P) (U : Subgroup P) extends X.Level where
  aut : R →* MulAut P
  hom_aut : ∀ r γ, (m.hom (aut r γ) : X.E) = r * m.hom γ * (r : X.E)⁻¹
  mul_inv_mem : ∀ r γ, aut r γ * γ⁻¹ ∈ U
  exists_eq : ∀ r ∈ proj.ker, ∃ u ∈ U, (m.hom u : X.E) = r

theorem isEmbedding_hom (m : Marking X P) : IsEmbedding fun γ => (m.hom γ : X.E) :=
  IsEmbedding.subtypeVal.comp m.isOpenEmbedding.isEmbedding

theorem nonempty_levelAction [NumberField K] (m : Marking X P) {U : Subgroup P}
    (hU : IsOpen (U : Set P)) : Nonempty (LevelAction m U) := by
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 (m.isOpenEmbedding.isOpenMap _ hU)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV
    (hVU.ge ⟨1, U.one_mem, map_one _⟩)
  obtain ⟨Y, hY⟩ := X.exists_level N.toOpenSubgroup
  have mem (r : Y.R) : r.1 ∈ N.toSubgroup := hY.le r.2
  have lift {x : X.E} (h : x ∈ N.toSubgroup) (hx : x ∈ X.Δ) : ∃ u ∈ U, (m.hom u : X.E) = x :=
    ((Set.ext_iff.1 hVU ⟨x, hx⟩).1 (hN h)).imp fun u hu => ⟨hu.1, congrArg Subtype.val hu.2⟩
  have key (r : Y.R) (γ : P) : ∃ δ, (m.hom δ : X.E) = r * m.hom γ * (r : X.E)⁻¹ ∧ δ * γ⁻¹ ∈ U := by
    obtain ⟨u, hu, h⟩ := lift (mul_mem (mem r) (N.isNormal'.conj_mem _ (inv_mem (mem r)) (m.hom γ)))
      (by simp [show X.proj (m.hom γ) = 1 from (m.hom γ).2])
    exact ⟨u * γ, by simp [h, mul_assoc], by simpa⟩
  choose f hf hfU using key
  have inj {γ δ : P} (h : (m.hom γ : X.E) = m.hom δ) : γ = δ := (isEmbedding_hom m).injective h
  let _ : MulDistribMulAction Y.R P :=
    { smul := f
      one_smul γ := show f 1 γ = γ from inj (by simp [hf])
      mul_smul r s γ := show f (r * s) γ = f r (f s γ) from inj (by simp [hf, mul_assoc])
      smul_mul r γ δ := show f r (γ * δ) = f r γ * f r δ from inj (by simp [hf])
      smul_one r := show f r 1 = 1 from inj (by simp [hf]) }
  exact ⟨Y, MulDistribMulAction.toMulAut _ _, hf, hfU,
    fun r hr => lift (mem r) ((Y.mem_ker_proj r).1 hr)⟩

namespace LevelAction
variable {m : Marking X P} {U : Subgroup P} (Y : LevelAction m U)

theorem aut_eq {r : Y.R} {γ δ : P} (h : (m.hom δ : X.E) = r * m.hom γ * (r : X.E)⁻¹) :
    Y.aut r γ = δ :=
  (isEmbedding_hom m).injective ((Y.hom_aut r γ).trans h.symm)

theorem continuous_aut : Continuous fun x : Y.R × P => Y.aut x.1 x.2 := by
  have h : Continuous fun x : Y.R × P => (x.1 : X.E) := continuous_subtype_val.comp continuous_fst
  exact (isEmbedding_hom m).continuous_iff.2 <|
    ((h.mul ((isEmbedding_hom m).continuous.comp continuous_snd)).mul h.inv).congr
      fun x => (Y.hom_aut x.1 x.2).symm

theorem isClass_comp {M : Type} [AddCommGroup M] [TopologicalSpace M] {f : P → M} (hf : IsClass U f)
    (r : Y.R) : IsClass U (f ∘ Y.aut r) :=
  hf.comp (Y.continuous_aut.comp (.prodMk_right r)) fun x => by
    simpa using mul_mem_cancel_left (y := x) (Y.mul_inv_mem r x)

theorem exists_rep {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    {H : Submodule k (P → k)} {n : ℕ} (b : Basis (Fin n) k H) (hH : ∀ f ∈ H, IsClass U f)
    (stable : ∀ r, ∀ f ∈ H, f ∘ Y.aut r ∈ H) : ∃ ρ : GaloisGroup Y.L →ₜ* GL (Fin n) k,
      ∀ r x, (ρ (Y.proj r)).val *ᵥ coordinates b x = coordinates b (Y.aut r x) := by
  obtain ⟨A, hA⟩ : ∃ A : Y.R → Matrix (Fin n) (Fin n) k,
      ∀ r x, A r *ᵥ coordinates b x = coordinates b (Y.aut r x) :=
    ⟨fun r => .of fun i => b.equivFun ⟨_, stable r _ (b i).2⟩,
      fun r x => funext fun i => (apply_eq_dotProduct b ⟨_, stable r _ (b i).2⟩ x).symm⟩
  have ker (r) (hr : r ∈ Y.proj.ker) : A r = 1 := eq_of_mulVec_coordinates b fun x => by
    obtain ⟨u, hu, h⟩ := Y.exists_eq r hr
    rw [hA, one_mulVec, Y.aut_eq (δ := u * x * u⁻¹) (by simp [h])]
    exact funext fun i => (hH _ (b i).2).conj hu x
  let φ : Y.R →* Matrix (Fin n) (Fin n) k := ⟨⟨A, ker 1 (one_mem _)⟩, fun r s =>
    eq_of_mulVec_coordinates b fun x => by simp only [← mulVec_mulVec, hA, map_mul, MulAut.mul_apply]⟩
  have cont (v) (hv : v ∈ Submodule.span k (Set.range (coordinates b))) :
      Continuous fun r => A r *ᵥ v := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, rfl⟩ := hv
      simp only [hA]
      exact continuous_pi fun i => (hH _ (b i).2).1.comp (Y.continuous_aut.comp (.prodMk_left x))
    | zero => exact continuous_const.congr fun r => (mulVec_zero _).symm
    | add v w _ _ hv hw => exact (hv.add hw).congr fun r => (mulVec_add _ _ _).symm
    | smul c v _ hv => exact (hv.const_smul c).congr fun r => (mulVec_smul (A r) c v).symm
  let ρ := Y.proj.liftOfSurjective Y.surjective ⟨φ.toHomUnits, fun r hr => Units.ext (ker r hr)⟩
  have hρ (r : Y.R) : (ρ (Y.proj r)).val = A r :=
    congrArg Units.val (Y.proj.liftOfRightInverse_comp_apply _ _ _ r)
  have hc : Continuous fun σ => (ρ σ).val :=
    (Y.isOpenMap_proj.isQuotientMap Y.continuous_proj Y.surjective).continuous_iff.2 <|
      continuous_matrix fun i j => ((continuous_apply i).comp
        (cont (Pi.single j 1) (by simp [span_coordinates]))).congr fun r => by simp [hρ]
  exact ⟨⟨ρ, Units.continuous_iff.2
    ⟨hc, (hc.comp continuous_inv).congr fun σ => congrArg Units.val (map_inv ρ σ)⟩⟩,
    fun r x => by rw [← hA, ← hρ]; rfl⟩

theorem eventually_exists_aut {k : Type} [Field k] {ι : AlgebraicClosure K →+* k}
    {l : Filter (k ≃+* k)} {Φ : (k ≃+* k) → MulAut P} (h : m.Induces ι l Φ)
    {S : Set (GaloisGroup Y.L)} (hS : S ∈ 𝓝 1) : ∀ᶠ σ in l, ∃ r, Y.proj r ∈ S ∧
      (∀ y, ι (Y.τ (Y.proj r y)) = σ (ι (Y.τ y))) ∧ Y.aut r = Φ σ := by
  filter_upwards [h _ (Y.R.isOpen.isOpenMap_subtype_val.image_mem_nhds
    (Y.continuous_proj.tendsto' 1 1 (map_one _) hS))]
  rintro σ ⟨_, ⟨r, hr, rfl⟩, hσ, hΦ⟩
  exact ⟨r, hr, fun y => (congrArg ι (Y.proj_apply r y)).trans (hσ _),
    MulEquiv.ext fun γ => Y.aut_eq (hΦ γ)⟩

theorem eventually_exists_aut_eq_one [NumberField K] (hZ : Subgroup.center X.Δ = ⊥)
    (hX : ∀ᶠ v in cofinite, IsUnramifiedAt X v) :
    ∀ᶠ w : Place Y.L in cofinite, ∀ σ, IsInertia w σ → ∃ r, Y.proj r = σ ∧ Y.aut r = 1 := by
  let Z := (X.Δ : Set X.E).centralizer
  have near : (X.proj '' (Z \ Y.R))ᶜ ∈ 𝓝 1 := by
    refine (((Set.isClosed_centralizer _).sdiff Y.R.isOpen).isCompact.image
      X.continuous).isClosed.compl_mem_nhds ?_
    rintro ⟨z, ⟨hz, hR⟩, h⟩
    obtain rfl : z = 1 := congrArg Subtype.val <| hZ.le (x := ⟨z, h⟩) <|
      Subgroup.mem_center_iff.2 fun x => Subtype.ext (hz x x.2)
    exact hR Y.R.one_mem
  have lift : ∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → ∃ r : Y.R, r.1 ∈ Z ∧ X.proj r = σ := by
    filter_upwards [hX, eventually_inertia_mem near] with v hv he σ hσ
    obtain ⟨e, rfl⟩ := X.surjective σ
    obtain ⟨d, hd, hde⟩ := hv e hσ
    have hz : d⁻¹ * e ∈ Z := fun x hx => by
      simpa [mul_assoc] using congrArg (d⁻¹ * · * e) (hde x hx).symm
    have hproj : X.proj (d⁻¹ * e) = X.proj e := by simpa using hd
    exact ⟨⟨d⁻¹ * e, by_contra fun h => he _ hσ ⟨_, ⟨hz, h⟩, hproj⟩⟩, hz, hproj⟩
  filter_upwards [eventually_restrict Y.toLevel lift] with w hw σ hσ
  obtain ⟨r, hr, h⟩ := hw σ hσ
  exact ⟨r, Y.restrict_injective ((Y.restrict_proj r).trans h),
    MulEquiv.ext fun γ => Y.aut_eq (eq_mul_inv_of_mul_eq (hr _ (m.hom γ).2))⟩

end LevelAction
end MainClauses.AnabelianReciprocity.ProP.Motives.GlobalMembers
