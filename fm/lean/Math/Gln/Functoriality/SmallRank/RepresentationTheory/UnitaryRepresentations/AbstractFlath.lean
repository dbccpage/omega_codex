import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.PositiveForms
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open ContinuousLinearMap (adjoint)
def pull {A Y : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup Y] [Module ℂ Y] (ip : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ)
    (φ : A →ₗ[ℂ] Y) : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ := (ip ∘ₛₗ φ).compl₂ φ
theorem isPositiveDefiniteHermitian_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] : PD (innerₛₗ ℂ (E := E)) :=
  ⟨fun x h => re_inner_self_pos (𝕜 := ℂ).2 h, fun x y => (inner_conj_symm _ _).symm⟩
theorem PD.pull {A Y : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup Y] [Module ℂ Y] {ip : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ}
    (h : PD ip) {φ : A →ₗ[ℂ] Y} (hφ : ∀ x, φ x = 0 → x = 0) : PD (pull ip φ) :=
  ⟨fun x hx => h.1 _ fun e => hx (hφ x e), fun x y => h.2 _ _⟩
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H}
def FixedVectorsAlongHom (π : UnitaryContinuousRep H) (j2 : G2 →* H) (J : Subgroup G2) : Submodule ℂ π.E where
  carrier := {x | ∀ k ∈ J, π.ρ (j2 k) x = x}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun h h' k hk => by rw [map_add, h k hk, h' k hk]
  smul_mem' := fun c _ h k hk => by rw [map_smul, h k hk]
theorem fixedVectorsAlongHom_closed_invariant (f : Gen2 j1 j2) (π : UnitaryContinuousRep H) (J : Subgroup G2) : (π.comp j1 f.c1).IsClosedInvariant (FixedVectorsAlongHom π j2 J) :=
  ⟨by
    have : (FixedVectorsAlongHom π j2 J : Set π.E) = ⋂ k ∈ J, {x | π.ρ (j2 k) x = x} := by ext; simp [FixedVectorsAlongHom]
    rw [this]
    exact isClosed_biInter fun k _ => isClosed_eq (π.ρ _).continuous continuous_id,
  fun g x hx k hk => by
    show π.ρ _ (π.ρ (j1 g) x) = π.ρ (j1 g) x
    rw [← π.mul, ← f.comm, π.mul, hx k hk]⟩
theorem fix_near (c2 : Continuous j2) (lg : HasCompactOpenSubgroupBasis G2) (π : UnitaryContinuousRep H) {x : π.E} (h : x ≠ 0) : ∃ J : Subgroup G2,
    IsOpen (J : Set G2) ∧ IsCompact (J : Set G2) ∧ ∃ y ∈ FixedVectorsAlongHom π j2 J, ⟪x, y⟫_ℂ ≠ 0 := by
  have p := norm_pos_iff.2 h
  have c := (π.cont x).comp c2
  obtain ⟨J, Jo, Jc, hJ⟩ := lg {k | ‖π.ρ (j2 k) x - x‖ ≤ ‖x‖ / 2}
    (((c.sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const (by positivity))
  have := isCompact_iff_compactSpace.1 Jc
  borelize ↥J
  let μ : Measure J := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have it : Integrable (fun k : J => π.ρ (j2 k) x) μ :=
    (c.comp continuous_subtype_val).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨J, Jo, Jc, ∫ k : J, π.ρ (j2 k) x ∂μ, fun k hk => ?_, fun e => ?_⟩
  · rw [← π.L_apply, ← (π.L _).integral_comp_comm it,
      ← integral_mul_left_eq_self (fun k : J => π.ρ (j2 k) x) ⟨k, hk⟩]
    simp only [π.L_apply, Subgroup.coe_mul, map_mul j2, π.mul]
  · have := near (μ := μ) (a := fun _ => 1) (integrable_const _) (fun _ => zero_le_one) (by simp)
      (f := fun k : J => π.ρ (j2 k) x) (by simpa using it) (v := x) fun k _ => hJ k.2
    simp only [Complex.ofReal_one, one_smul] at this
    have h2 := norm_inner_le_norm (𝕜 := ℂ) x (∫ k : J, π.ρ (j2 k) x ∂μ - x)
    rw [inner_sub_right, e, zero_sub, norm_neg, inner_self_eq_norm_sq_to_K, norm_pow, norm_algebraMap', norm_norm] at h2
    nlinarith
theorem exists_fixed_intertwiner_inner_eq (f : Gen2 j1 j2) {π : UnitaryContinuousRep H} {E : URep G1} {T} (hT : T ∈ BoundedIntertwiners E π j1) {J : Subgroup G2}
    (Jo : IsOpen (J : Set G2)) : ∃ S : JSp E π j1 j2, S ∈ LB.fx (UnitaryMultiplicityRepresentation f E π) J ∧
      ∀ u, ∀ y ∈ FixedVectorsAlongHom π j2 J, ⟪S.1 u, y⟫_ℂ = ⟪T u, y⟫_ℂ := by
  have c := fixedVectorsAlongHom_closed_invariant f π J
  have := c.hop
  have m : ∀ k ∈ J, ∀ u, π.ρ (j2 k) ((FixedVectorsAlongHom π j2 J).starProjection (T u)) = (FixedVectorsAlongHom π j2 J).starProjection (T u) :=
    fun k hk u => (FixedVectorsAlongHom π j2 J).starProjection_apply_mem _ k hk
  refine ⟨⟨(FixedVectorsAlongHom π j2 J).starProjection ∘L T, fun g u => ?_, mem_of_superset (Jo.mem_nhds J.one_mem) m⟩,
    fun k hk => Subtype.ext (ContinuousLinearMap.ext (m k hk)), fun u y hy => ?_⟩
  · exact (congrArg _ (hT g u)).trans (c.proj g _)
  · exact ((FixedVectorsAlongHom π j2 J).inner_starProjection_left_eq_right _ _).trans
      (by rw [Submodule.starProjection_eq_self_iff.2 hy]; rfl)
theorem JSp_ne_bot_of_HomG_ne_bot (f : Gen2 j1 j2) (lg : HasCompactOpenSubgroupBasis G2) {π : UnitaryContinuousRep H} {E : URep G1} (h : BoundedIntertwiners E π j1 ≠ ⊥) :
    JSp E π j1 j2 ≠ ⊥ := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 T0
  obtain ⟨J, Jo, -, y, hy, h0⟩ := fix_near f.c2 lg π hu
  obtain ⟨S, -, hS⟩ := exists_fixed_intertwiner_inner_eq f hT Jo
  exact (Submodule.ne_bot_iff _).2 ⟨S.1, S.2, fun e => h0 (by rw [← hS u y hy, e]; simp)⟩
theorem totalW (f : Gen2 j1 j2) {π : URep H} {E : URep G1} {W : Submodule ℂ (JSp E (ur π) j1 j2)} (h0 : W ≠ ⊥)
    (hW : ∀ h, ∀ j ∈ W, UnitaryMultiplicityRepresentation f E (ur π) h j ∈ W) {y : π.E} (hy : ∀ j ∈ W, ∀ u, ⟪j.1 u, y⟫_ℂ = 0) : y = 0 := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (show T.1 ≠ 0 from fun e => T0 (Subtype.ext e))
  refine total π {x | ∃ j ∈ W, ∃ u, x = j.1 u} ?_ ⟨T, hT, u, rfl⟩ hu (by rintro _ ⟨j, hj, u, rfl⟩; exact hy j hj u)
  rintro g _ ⟨j, hj, u, rfl⟩
  obtain ⟨a, b, rfl⟩ := f.surj g
  exact Submodule.subset_span ⟨_, hW b j hj, E.ρ a u, ((ur π).mul _ _ _).trans ((UnitaryMultiplicityRepresentation f E (ur π) b j).2.1 a u).symm⟩
def bJ (E : URep G1) (π : UnitaryContinuousRep H) (j1 : G1 →* H) (j2 : G2 →* H) : JSp E π j1 j2 →ₗ[ℂ] E.E →ₗ[ℂ] OpenFixedVectors π j2 :=
  LinearMap.mk₂ ℂ (fun j u => ⟨j.1 u, j.2.2.mono fun _ e => e u⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => Subtype.ext (map_add _ _ _)) fun _ _ _ => Subtype.ext (map_smul _ _ _)
theorem smooth_JRep (f : Gen2 j1 j2) (E : URep G1) (π : UnitaryContinuousRep H) : Smooth (UnitaryMultiplicityRepresentation f E π) :=
  smooth_iff.2 fun j => j.2.2.mono fun k e => Subtype.ext (ContinuousLinearMap.ext e)
theorem flath_of (f : Gen2 j1 j2) (lg : HasCompactOpenSubgroupBasis G2) (π : URep H) (E : URep G1) (h0 : JSp E (ur π) j1 j2 ≠ ⊥)
    (adm : Admis (UnitaryMultiplicityRepresentation f E (ur π))) : ∃ ip, FlathSmoothTensorDecomposition f (ur π) E ip := by
  have := E.nontriv
  obtain ⟨u0, hu0⟩ := exists_norm_eq E.E zero_le_one
  have u00 : u0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hu0]; simp)
  obtain ⟨ip, hip⟩ : ∃ ip : JSp E (ur π) j1 j2 →ₗ⋆[ℂ] JSp E (ur π) j1 j2 →ₗ[ℂ] ℂ, ∀ j j', ip j j' = ⟪j.1 u0, j'.1 u0⟫_ℂ :=
    ⟨pull (innerₛₗ ℂ) ((OpenFixedVectors (ur π) j2).subtype ∘ₗ (bJ E (ur π) j1 j2).flip u0), fun _ _ => rfl⟩
  have pd : PD ip := ⟨fun x hx => by
    rw [hip]; exact isPositiveDefiniteHermitian_inner.1 _ fun e => hx (Subtype.ext (hom_zero x.2.1 u00 e)),
    fun x y => by rw [hip, hip, inner_conj_symm]⟩
  have inv : ∀ g x y, ip (UnitaryMultiplicityRepresentation f E (ur π) g x) (UnitaryMultiplicityRepresentation f E (ur π) g y) = ip x y := fun g x y => by
    rw [hip, hip]; exact (π.ρ _).inner_map_map _ _
  have ie : ∀ (j j' : JSp E (ur π) j1 j2) u u', ⟪j.1 u, j'.1 u'⟫_ℂ = ip j j' * ⟪u, u'⟫_ℂ := fun j j' u u' => by
    obtain ⟨c, -, hc⟩ := hom_inner j.2.1 j'.2.1
    rw [hip, hc, hc, inner_self_eq_norm_sq_to_K, hu0]; simp
  have irr : Irred (UnitaryMultiplicityRepresentation f E (ur π)) := ⟨Submodule.nontrivial_iff_ne_bot.2 h0, fun W hW => by
    refine or_iff_not_imp_left.2 fun w0 => eq_top_iff.2 fun j _ => ?_
    obtain ⟨J, Jo, Jc, hj⟩ := lg.fix adm.1 j
    have := LB.fd_adm adm Jo
    have := Submodule.finiteDimensional_of_le (inf_le_right : W ⊓ LB.fx (UnitaryMultiplicityRepresentation f E (ur π)) J ≤ _)
    obtain ⟨w, hw, k⟩ := compl adm.1 pd inv Jc hW hj
    have : (j - w).1 u0 = 0 := totalW f w0 hW fun w' hw' u => by
      rw [ie, pd.2, k w' hw']; simp
    rw [sub_eq_zero.1 (Subtype.ext (hom_zero (j - w).2.1 u00 this) : j - w = 0)]; exact hw.1⟩
  have bs : ∀ J : Subgroup G2, IsOpen (J : Set G2) → ∃ (m : ℕ) (e : Fin m → JSp E (ur π) j1 j2), IsOrthonormalForForm ip e ∧
      (∀ a, e a ∈ LB.fx (UnitaryMultiplicityRepresentation f E (ur π)) J) ∧ (∀ j ∈ LB.fx (UnitaryMultiplicityRepresentation f E (ur π)) J, ∑ a, ip (e a) j • e a = j) ∧
      ∀ x, (∀ k ∈ J, π.ρ (j2 k) x = x) → ∑ a, (e a).1 (adjoint (e a).1 x) = x := fun J Jo => by
    have := LB.fd_adm adm Jo
    obtain ⟨m, e, on, eW, he⟩ := pd.frame (LB.fx (UnitaryMultiplicityRepresentation f E (ur π)) J)
    refine ⟨m, e, on, eW, he, fun x hx => sub_eq_zero.1 (totalW f (E := E) (W := ⊤) (by
      have := irr.1; exact top_ne_bot) (fun _ _ _ => trivial) fun j _ u => ?_)⟩
    obtain ⟨S, hS, k⟩ := exists_fixed_intertwiner_inner_eq f j.2.1 Jo
    rw [← k u _ (sub_mem (Submodule.sum_mem _ fun a _ k hk =>
      congrArg (fun T : JSp E (ur π) j1 j2 => T.1 _) (eW a k hk)) hx), ← he S hS]
    simp only [Submodule.coe_sum, Submodule.coe_smul, sum_apply, smul_apply, sum_inner,
      inner_smul_left]
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [inner_sub_right, inner_sum, ie, on a, ContinuousLinearMap.adjoint_inner_right]
  have T : IsTensorProductForm (bJ E (ur π) j1 j2) ip (innerₛₗ ℂ) (pull (innerₛₗ ℂ) (OpenFixedVectors (ur π) j2).subtype) :=
    ⟨pd, isPositiveDefiniteHermitian_inner, fun a a' x x' => ie a a' x x', eq_top_iff.2 fun x _ => by
      obtain ⟨J, Jo, -, hJ⟩ := lg _ x.2
      obtain ⟨m, e, -, -, -, h⟩ := bs J Jo
      rw [show x = ∑ a, bJ E (ur π) j1 j2 (e a) (adjoint (e a).1 x.1) from
        Subtype.ext (by rw [Submodule.coe_sum]; exact (h x.1 hJ).symm)]
      exact Submodule.sum_mem _ fun a _ => Submodule.apply_mem_map₂ _ trivial trivial⟩
  have eqv : ∀ u (κ : OpenFixedVectors (ur π) j2 →ₗ[ℂ] JSp E (ur π) j1 j2), (∀ j x, ip j (κ x) = ⟪j.1 u, x.1⟫_ℂ) →
      ∀ h x, κ (SmoothVectorRep (ur π) j2 h x) = UnitaryMultiplicityRepresentation f E (ur π) h (κ x) := fun u κ hκ h x => pd.ext fun z => by
    rw [← rep_apply_rep_inv_apply (π := UnitaryMultiplicityRepresentation f E (ur π)) h z, inv, hκ, hκ]; exact (π.ρ _).inner_map_map _ _
  have sp : ∀ S : Finset (OpenFixedVectors (ur π) j2), ∃ (m : ℕ) (u : Fin m → E.E)
      (κ : Fin m → OpenFixedVectors (ur π) j2 →ₗ[ℂ] JSp E (ur π) j1 j2), Orthonormal ℂ u ∧
      (∀ i h x, κ i (SmoothVectorRep (ur π) j2 h x) = UnitaryMultiplicityRepresentation f E (ur π) h (κ i x)) ∧ (∀ i j x, ip j (κ i x) = ⟪j.1 (u i), x.1⟫_ℂ) ∧
      ∀ x ∈ Submodule.span ℂ {y | ∃ h, ∃ s ∈ S, y = SmoothVectorRep (ur π) j2 h s}, ∑ i, (κ i x).1 (u i) = x.1 := fun S => by
    obtain ⟨W, _, hW⟩ := fd_map₂ _ T.flip.span S
    obtain ⟨m, u, κ, on, -, hκ, k⟩ := T.flip.key W
    refine ⟨m, u, κ, orthonormal_iff_ite.2 on, fun i => eqv _ _ (hκ i), hκ, fun x hx => ?_⟩
    have := congrArg Subtype.val (k _ (bJ E (ur π) j1 j2).flip .id (fun _ _ => rfl) x (Submodule.span_le.2 ?_ hx))
    · rw [Submodule.coe_sum] at this; exact this
    rintro _ ⟨h, s, hs, rfl⟩
    exact (Submodule.map₂_le (p := W) (q := ⊤) (r := (Submodule.map₂ (bJ E (ur π) j1 j2).flip W ⊤).comap
      (SmoothVectorRep (ur π) j2 h))).2 (fun w hw j _ => Submodule.apply_mem_map₂ (bJ E (ur π) j1 j2).flip hw
        (Submodule.mem_top (x := UnitaryMultiplicityRepresentation f E (ur π) h j))) (hW s hs)
  refine ⟨ip, adm, irr, pd, inv, ie, bs, fun A S => ?_, fun u => ?_, fun Y _ _ τ hs hi φ φ0 hφ => ?_, sp⟩
  · obtain ⟨r, hr, k⟩ := GenericIrreducibility.dens _ irr.1 irr.2 (schur_adm adm irr) A S
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hr
    refine ⟨c, fun j hj u => ?_⟩
    rw [k j hj]
    simp only [Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum, sum_apply]; rfl
  · obtain ⟨κ, hκ⟩ := T.flip.contr u
    exact ⟨κ, hκ, eqv u κ hκ⟩
  · let φ' := φ.codRestrict (OpenFixedVectors (ur π) j2) fun y => (smooth_iff.1 hs y).mono fun k e => by rw [← hφ, e]
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 φ0
    obtain ⟨m, u, κ, -, e, -, k⟩ := sp {φ' y}
    have := k (φ' y) (Submodule.subset_span ⟨1, _, Finset.mem_singleton_self _, by simp⟩)
    obtain ⟨i, -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne hy)
    refine iso_of_irreducible_of_ne_zero₂ hi irr (φ := κ i ∘ₗ φ') (fun z => hi' ?_) fun g x => ?_
    · rw [show κ i (φ' y) = 0 from DFunLike.congr_fun z y]; rfl
    · exact (congrArg (κ i) (Subtype.ext (hφ g x))).trans (e i g (φ' x))
variable [MeasurableSpace H] [OpensMeasurableSpace H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
theorem fixedVectorsAlongHom_discretely_decomposable (f : Fl j1 j2) {π : UnitaryContinuousRep H} (h : CompactApproximateIdentity π μ) {J : Subgroup G2} (Jo : IsOpen (J : Set G2)) :
    ((π.comp j1 f.c1).sub (fixedVectorsAlongHom_closed_invariant f.toGen2 π J)).Disc :=
  h.disc_of _ (FixedVectorsAlongHom π j2 J).subtypeₗᵢ (f.nb J Jo) (by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨a, fun z => (π.mul _ _ _).trans (congrArg _ (z.2 b hb))⟩)
theorem admissible_JRep (f : Fl j1 j2) {π : UnitaryContinuousRep H} (h : CompactApproximateIdentity π μ) (E : URep G1) : Admis (UnitaryMultiplicityRepresentation f.toGen2 E π) := by
  refine ⟨smooth_JRep _ _ _, fun J Jo => ⟨LB.fx (UnitaryMultiplicityRepresentation f.toGen2 E π) J, ?_, fun _ h => h⟩⟩
  have := (fixedVectorsAlongHom_discretely_decomposable f h Jo).mult E
  let φ : LB.fx (UnitaryMultiplicityRepresentation f.toGen2 E π) J →ₗ[ℂ] BoundedIntertwiners E ((π.comp j1 f.c1).sub (fixedVectorsAlongHom_closed_invariant f.toGen2 π J)) (MonoidHom.id _) :=
    { toFun := fun T => ⟨T.1.1.codRestrict _ fun u k hk => congrArg (fun T : JSp E π j1 j2 => T.1 u) (T.2 k hk),
        fun g u => Subtype.ext (T.1.2.1 g u)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective φ fun a b e => Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun u =>
    congrArg (fun T : BoundedIntertwiners E ((π.comp j1 f.c1).sub (fixedVectorsAlongHom_closed_invariant f.toGen2 π J)) (MonoidHom.id _) => (T.1 u).1) e))
theorem unitaryFlathProperty_holds [IsTopologicalGroup H] : UnitaryFlathProperty H := fun G1 G2 _ _ _ _ _ j1 j2 f π μ _ h => ⟨by
  have := π.nontriv
  obtain ⟨x, hx⟩ := exists_ne (0 : π.E)
  obtain ⟨J, Jo, -, y, hy, h0⟩ := fix_near f.c2 f.lg (ur π) hx
  have : Nontrivial (FixedVectorsAlongHom (ur π) j2 J) := ⟨⟨y, hy⟩, 0, fun e => h0 (by
    rw [show y = 0 from congrArg Subtype.val e, inner_zero_right])⟩
  obtain ⟨V, -, hV⟩ := (fixedVectorsAlongHom_discretely_decomposable f h Jo).gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete (W := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ top_ne_bot
  refine ⟨hV.irreducibleSubrep, JSp_ne_bot_of_HomG_ne_bot f.toGen2 f.lg ((Submodule.ne_bot_iff _).2
    ⟨(FixedVectorsAlongHom (ur π) j2 J).subtypeL ∘L V.subtypeL, fun g u => rfl, fun e => hV.2.1 (eq_bot_iff.2 fun v hv => ?_)⟩)⟩
  have := DFunLike.congr_fun e ⟨v, hv⟩
  exact Subtype.ext this,
  fun E hE => flath_of f.toGen2 f.lg π E (JSp_ne_bot_of_HomG_ne_bot f.toGen2 f.lg hE) (admissible_JRep f h E)⟩
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G1] [TopologicalSpace G1]
  [IsTopologicalGroup G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2] {j1 : G1 →* H} {j2 : G2 →* H}
  {U Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
  {υ : Representation ℂ G1 U} {ipY : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ}
theorem smooth_comp_continuous_hom (hs : Smooth τ) (c : Continuous j1) : Smooth (τ.comp j1 : Representation ℂ G1 Y) :=
  fun x => (hs x).preimage c
theorem fdL (f : IsLocalProductBoth j1 j2) (ha : Admis τ) {J1 : Subgroup G1} {J2 : Subgroup G2} (o1 : IsOpen (J1 : Set G1))
    (o2 : IsOpen (J2 : Set G2)) :
    FiniteDimensional ℂ (LB.fx (τ.comp j1) J1 ⊓ LB.fx (τ.comp j2) J2 : Submodule ℂ Y) := by
  let J : Subgroup H := ⨅ y ∈ LB.fx (τ.comp j1) J1 ⊓ LB.fx (τ.comp j2) J2, stab τ y
  have m : ∀ h, h ∈ J ↔ ∀ y ∈ LB.fx (τ.comp j1) J1 ⊓ LB.fx (τ.comp j2) J2, τ h y = y := fun h => by
    simp only [J, Subgroup.mem_iInf]; rfl
  have := LB.fd_adm ha (J := J) (J.isOpen_of_mem_nhds (mem_of_superset (f.nb J1 J2 o1 o2) (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (m _).2 fun y hy => (LB.pi_mul _ _ _).trans ((congrArg _ (hy.2 b hb)).trans (hy.1 a ha)))))
  exact Submodule.finiteDimensional_of_le (S₂ := LB.fx τ J) fun y hy h hh => (m h).1 hh y hy
theorem algebraicIntertwiner_eq_zero_of_apply_eq_zero (hi : Irred υ) {T} (hT : T ∈ AlgebraicIntertwiners υ τ j1) {u} (u0 : u ≠ 0) (e : T u = 0) : T = 0 := by
  by_contra z
  exact u0 (inj_of hi.2 z (ρ := fun g => τ (j1 g)) hT (e.trans (map_zero _).symm))
theorem loc_ex (f : IsLocalProductBoth j1 j2) (ha : Admis τ) (hi : Irred τ) (pd : PD ipY)
    (inv : ∀ g x y, ipY (τ g x) (τ g y) = ipY x y) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (υ : Representation ℂ G1 U), Irred υ ∧ AlgebraicIntertwiners υ τ j1 ≠ ⊥ := by
  classical
  have := hi.1
  obtain ⟨y, y0⟩ := exists_ne (0 : Y)
  obtain ⟨J1, o1, k1, h1⟩ := f.lg1.fix (smooth_comp_continuous_hom ha.1 f.c1) y
  obtain ⟨J2, o2, -, h2⟩ := f.lg2.fix (smooth_comp_continuous_hom ha.1 f.c2) y
  have fd := fdL f ha o1 o2
  set L := LB.fx (τ.comp j1) J1
  set Z := LB.fx (τ.comp j2) J2
  have ex : ∃ k, ∃ V ≤ Z, (∀ g, ∀ x ∈ V, τ (j1 g) x ∈ V) ∧ V ⊓ L ≠ ⊥ ∧ Module.finrank ℂ (V ⊓ L : Submodule ℂ Y) = k :=
    ⟨_, Z, le_rfl, fun g x hx k hk => by
      show τ (j2 k) _ = _
      rw [← LB.pi_mul, ← f.comm, LB.pi_mul]; exact congrArg _ (hx k hk),
      (Submodule.ne_bot_iff _).2 ⟨y, ⟨h2, h1⟩, y0⟩, rfl⟩
  obtain ⟨V, VZ, hV, V0, Vk⟩ := Nat.find_spec ex
  have fd' : ∀ V' ≤ V, FiniteDimensional ℂ (V' ⊓ L : Submodule ℂ Y) := fun V' le =>
    Submodule.finiteDimensional_of_le (S₂ := L ⊓ Z) fun x hx => ⟨hx.2, VZ (le hx.1)⟩
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 V0
  let C := Submodule.span ℂ (Set.range fun g => τ (j1 g) v)
  have Cle : ∀ W : Submodule ℂ Y, (∀ g, ∀ x ∈ W, τ (j1 g) x ∈ W) → v ∈ W → C ≤ W := fun W hW h =>
    Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hW g v h)
  have vC : v ∈ C := Submodule.subset_span ⟨1, by simp⟩
  have hC : ∀ g, ∀ x ∈ C, τ (j1 g) x ∈ C := fun g => Submodule.span_le (p := C.comap (τ (j1 g))).2 (by
    rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, by simp⟩)
  let ρ : Representation ℂ G1 C :=
    { toFun := fun k => (τ (j1 k)).restrict (hC _)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  refine ⟨C, inferInstance, inferInstance, ρ, ⟨⟨⟨v, vC⟩, 0, fun e => v0 (congrArg Subtype.val e)⟩, fun W hW => ?_⟩,
    (Submodule.ne_bot_iff _).2 ⟨C.subtype, fun _ _ => rfl, fun e => v0 (DFunLike.congr_fun e (⟨v, vC⟩ : C) :)⟩⟩
  have hW' : ∀ g, ∀ x ∈ W.map C.subtype, τ (j1 g) x ∈ W.map C.subtype := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW g x hx, rfl⟩
  have le : W.map C.subtype ≤ V := (C.map_subtype_le W).trans (Cle V hV hv.1)
  have := fd' _ le
  obtain ⟨w, hw, k⟩ := compl (smooth_comp_continuous_hom ha.1 f.c1) pd (fun g => inv _) k1 hW' hv.2
  by_cases z : w = 0
  · refine .inl (eq_bot_iff.2 fun x hx => Subtype.ext (pd.zero ?_))
    have : C ≤ LinearMap.ker (ipY x.1) := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      have := k _ (hW' g⁻¹ _ ⟨x, hx, rfl⟩)
      rw [z, sub_zero, ← inv (j1 g), map_inv, rep_apply_rep_inv_apply] at this
      show ipY x.1 _ = 0
      rw [pd.2]; exact (congrArg _ this).trans (map_zero _))
    exact this x.2
  · have := fd' V le_rfl
    have e : W.map C.subtype ⊓ L = V ⊓ L := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le)
      (Vk ▸ Nat.find_min' ex ⟨_, le.trans VZ, hW', (Submodule.ne_bot_iff _).2 ⟨w, hw, z⟩, rfl⟩)
    refine .inr (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨y, hy, e⟩ := Cle _ hW' (e.ge hv).1 x.2
    exact (Subtype.ext e : y = x) ▸ hy
theorem exists_isotypicTensorDecomposition (f : IsLocalProductBoth j1 j2) (ha : Admis τ) (hi : Irred τ) (pdY : PD ipY)
    (invY : ∀ g x y, ipY (τ g x) (τ g y) = ipY x y) (iu : Irred υ) (h0 : AlgebraicIntertwiners υ τ j1 ≠ ⊥) :
    ∃ ipU ip, IsotypicTensorDecomposition₂ f.toGen2 τ ipY υ ipU ip := by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h0
  have Ti := inj_of iu.2 T0 (ρ := fun g => τ (j1 g)) hT
  obtain ⟨ipU, hU⟩ : ∃ ipU : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ, ∀ x y, ipU x y = ipY (T x) (T y) := ⟨pull ipY T, fun _ _ => rfl⟩
  have pdU : PD ipU := ⟨fun x hx => hU x x ▸ pdY.1 _ fun e => hx (Ti (e.trans (map_zero _).symm)),
    fun x y => by rw [hU, hU, pdY.2]⟩
  have invU : ∀ g x y, ipU (υ g x) (υ g y) = ipU x y := fun g x y => by rw [hU, hU, hT, hT, invY]
  obtain ⟨u0, uu⟩ : ∃ u0, ipU u0 u0 = 1 := by
    have := iu.1
    obtain ⟨u, hu⟩ := exists_ne (0 : U)
    obtain ⟨m, e, on, -, he⟩ := pdU.frame (ℂ ∙ u)
    obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((he u (Submodule.mem_span_singleton_self u)).trans_ne hu)
    exact ⟨e i, by simpa using on i i⟩
  have u00 : u0 ≠ 0 := fun e => by simp [e] at uu
  have evz : ∀ j : AlgebraicIntertwiners υ τ j1, j.1 u0 = 0 → j = 0 := fun j e => Subtype.ext (algebraicIntertwiner_eq_zero_of_apply_eq_zero iu j.2 u00 e)
  have smH : Smooth (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) := smooth_iff.2 fun j =>
    (smooth_iff.1 (smooth_comp_continuous_hom ha.1 f.c2) (j.1 u0)).mono fun k e => sub_eq_zero.1 (evz _ (sub_eq_zero.2 e))
  have smU : Smooth υ := smooth_iff.2 fun u =>
    (smooth_iff.1 (smooth_comp_continuous_hom ha.1 f.c1) (T u)).mono fun k e => Ti ((hT k u).trans e)
  have admU : Admis υ := ⟨smU, fun J Jo => ⟨LB.fx υ J, by
    have := fdL f ha Jo (J2 := stab (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) ⟨T, hT⟩) (smH _)
    exact Module.Finite.of_injective (T.restrict (q := LB.fx (τ.comp j1) J ⊓ LB.fx (τ.comp j2)
      (stab (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) ⟨T, hT⟩)) fun x hx =>
      ⟨fun k hk => (hT k x).symm.trans (congrArg T (hx k hk)),
        fun k hk => congrArg (fun j : AlgebraicIntertwiners υ τ j1 => j.1 x)
          (show AlgebraicMultiplicityRepresentation f.toGen2 υ τ k ⟨T, hT⟩ = ⟨T, hT⟩ from hk)⟩)
      fun a b e => Subtype.ext (Ti (congrArg Subtype.val e)), fun _ h => h⟩⟩
  have adm : Admis (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) := ⟨smH, fun J Jo => ⟨LB.fx (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) J, by
    have := fdL f ha (J1 := stab υ u0) (smU _) Jo
    exact Module.Finite.of_injective (((AlgebraicIntertwiners υ τ j1).subtype.flip u0).restrict
      (q := LB.fx (τ.comp j1) (stab υ u0) ⊓ LB.fx (τ.comp j2) J) fun x hx =>
      ⟨fun k hk => (x.2 k u0).symm.trans (congrArg x.1 hk),
        fun k hk => congrArg (fun j : AlgebraicIntertwiners υ τ j1 => j.1 u0) (hx k hk)⟩)
      fun a b e => Subtype.ext (sub_eq_zero.1 (evz _ (sub_eq_zero.2 (congrArg Subtype.val e)))), fun _ h => h⟩⟩
  obtain ⟨ip, hip⟩ : ∃ ip : AlgebraicIntertwiners υ τ j1 →ₗ⋆[ℂ] AlgebraicIntertwiners υ τ j1 →ₗ[ℂ] ℂ, ∀ x y, ip x y = ipY (x.1 u0) (y.1 u0) :=
    ⟨pull ipY ((AlgebraicIntertwiners υ τ j1).subtype.flip u0), fun _ _ => rfl⟩
  have pd : PD ip := ⟨fun x hx => hip x x ▸ pdY.1 _ fun e => hx (evz x e), fun x y => by rw [hip, hip, pdY.2]⟩
  have inv : ∀ g x y, ip (AlgebraicMultiplicityRepresentation f.toGen2 υ τ g x) (AlgebraicMultiplicityRepresentation f.toGen2 υ τ g y) = ip x y := fun g x y => by
    rw [hip, hip]; exact invY _ _ _
  have ie : ∀ (j j' : AlgebraicIntertwiners υ τ j1) u u', ipY (j.1 u) (j'.1 u') = ip j j' * ipU u u' := fun j j' u u' => by
    obtain ⟨c, hc⟩ := form_uniq f.lg1 admU iu pdU invU ((ipY ∘ₛₗ j.1).compl₂ j'.1) fun g x y => by
      show ipY (j.1 _) (j'.1 _) = ipY (j.1 _) (j'.1 _)
      rw [j.2, j'.2, invY]
    have hc' : ∀ x y, ipY (j.1 x) (j'.1 y) = c * ipU x y := hc
    rw [hip, hc', hc', uu, mul_one]
  have tot : ∀ W : Submodule ℂ (AlgebraicIntertwiners υ τ j1), W ≠ ⊥ → (∀ h, ∀ j ∈ W, AlgebraicMultiplicityRepresentation f.toGen2 υ τ h j ∈ W) →
      Submodule.map₂ (AlgebraicIntertwiners υ τ j1).subtype W ⊤ = ⊤ := fun W w0 hW => by
    obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 w0
    refine (hi.2 _ fun g => ?_).resolve_left ((Submodule.ne_bot_iff _).2
      ⟨_, Submodule.apply_mem_map₂ _ hw (Submodule.mem_top (x := u0)), fun e => w0 (evz w e)⟩)
    obtain ⟨a, b, rfl⟩ := f.surj g
    refine (Submodule.map₂_le (r := (Submodule.map₂ (AlgebraicIntertwiners υ τ j1).subtype W ⊤).comap (τ _))).2 fun j hj u _ => ?_
    have := Submodule.apply_mem_map₂ (AlgebraicIntertwiners υ τ j1).subtype (hW b j hj) (Submodule.mem_top (x := υ a u))
    rw [Submodule.subtype_apply, (AlgebraicMultiplicityRepresentation f.toGen2 υ τ b j).2] at this
    rw [Submodule.mem_comap, LB.pi_mul]; exact this
  have nt : Nontrivial (AlgebraicIntertwiners υ τ j1) := Submodule.nontrivial_iff_ne_bot.2 h0
  have irr : Irred (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) := ⟨nt, fun W hW => by
    refine or_iff_not_imp_left.2 fun w0 => eq_top_iff.2 fun j _ => ?_
    obtain ⟨J, Jo, Jc, hj⟩ := f.lg2.fix adm.1 j
    have := LB.fd_adm adm Jo
    have := Submodule.finiteDimensional_of_le (inf_le_right : W ⊓ LB.fx (AlgebraicMultiplicityRepresentation f.toGen2 υ τ) J ≤ _)
    obtain ⟨w, hw, k⟩ := compl adm.1 pd inv Jc hW hj
    have : ⊤ ≤ LinearMap.ker (ipY ((j - w).1 u0)) := tot W w0 hW ▸ Submodule.map₂_le.2 fun w' hw' u _ =>
      (ie _ _ _ _).trans (by rw [k w' hw', zero_mul])
    rw [sub_eq_zero.1 (evz _ (pdY.zero (this trivial)))]; exact hw.1⟩
  have Tn : IsTensorProductForm (AlgebraicIntertwiners υ τ j1).subtype ip ipU ipY := ⟨pd, pdU, ie, tot ⊤ top_ne_bot fun _ _ _ => trivial⟩
  have eq1 : ∀ (a : AlgebraicIntertwiners υ τ j1) (q : Y →ₗ[ℂ] U), (∀ u y, ipU u (q y) = ipY (a.1 u) y) →
      ∀ g y, q (τ (j1 g) y) = υ g (q y) := fun a q hq g y => pdU.ext fun z => by
    rw [← rep_apply_rep_inv_apply (π := υ) g z, invU, hq, hq, a.2, invY]
  refine ⟨ipU, ip, admU, pdU, invU, adm, irr, pd, inv, ie, fun S => ?_, fun u => ?_, Tn.bij,
    fun U' _ _ υ' iu' h' => ?_⟩
  · obtain ⟨W, _, hW⟩ := fd_map₂ _ Tn.span S
    obtain ⟨m, e, q, on, -, hq, k⟩ := Tn.key W
    refine ⟨m, e, q, on, fun a => eq1 _ _ (hq a), hq, fun a b u => ?_, fun y hy =>
      k _ (AlgebraicIntertwiners υ τ j1).subtype .id (fun _ _ => rfl) y (hW y hy)⟩
    exact (Tn.q_eq (hq a) (e b) u).trans (by rw [on]; split_ifs <;> simp)
  · obtain ⟨κ, hκ⟩ := Tn.flip.contr u
    refine ⟨κ, hκ, fun h y => pd.ext fun z => ?_⟩
    rw [← rep_apply_rep_inv_apply (π := AlgebraicMultiplicityRepresentation f.toGen2 υ τ) h z, inv, hκ, hκ]; exact invY _ _ _
  · obtain ⟨T', hT', T0'⟩ := (Submodule.ne_bot_iff _).1 h'
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 T0'
    obtain ⟨W, _, hW⟩ := fd_map₂ _ Tn.span {T' y}
    obtain ⟨m, e, q, -, -, hq, k⟩ := Tn.key W
    obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((k _ (AlgebraicIntertwiners υ τ j1).subtype .id (fun _ _ => rfl) _
      (hW _ (Finset.mem_singleton_self _))).trans_ne hy)
    refine iso_of_irreducible_of_ne_zero₂ iu' iu (φ := q i ∘ₗ T') (fun z => h ?_) fun g x => (congrArg (q i) (hT' g x)).trans (eq1 _ _ (hq i) g _)
    rw [LinearMap.id_apply, show q i (T' y) = 0 from DFunLike.congr_fun z y, map_zero]
theorem smoothFlathProperty_holds : SmoothFlathProperty H := fun G1 G2 _ _ _ _ _ _ j1 j2 f Y _ _ τ ipY ha hi pd inv =>
  ⟨loc_ex f ha hi pd inv, fun U _ _ υ => exists_isotypicTensorDecomposition f ha hi pd inv⟩
end LocalHarmonicAnalysis
end
end
section
end
