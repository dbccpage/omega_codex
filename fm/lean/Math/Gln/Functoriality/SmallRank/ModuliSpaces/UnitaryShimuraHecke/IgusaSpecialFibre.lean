import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeAction.KernelInclusion
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LevelStructure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteKernelFromTorsion
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS Cl

theorem residueCard_eq_prime_pow₂ {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) : ∃ f : ℕ, qw w = l.p ^ f := by
  haveI := w.isMaximal
  haveI : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI : Field (𝓞 k ⧸ w.asIdeal) := Ideal.Quotient.field _
  letI := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨r, hr⟩ := CharP.exists (𝓞 k ⧸ w.asIdeal)
  have hp : ((l.p : ℕ) : 𝓞 k ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]; exact Ideal.Quotient.eq_zero_iff_mem.2 l.p_mem
  obtain ⟨n, hrp, e⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) r
  have : r = l.p := (Nat.prime_dvd_prime_iff_eq hrp l.prime).1 ((CharP.cast_eq_zero_iff _ r _).1 hp)
  subst this
  exact ⟨n, by rw [qw, Nat.card_eq_fintype_card, e]⟩

variable (c : Ctx)

instance algClosedκ : IsAlgClosed c.κ := by
  refine IsAlgClosed.of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, hq, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective (residue c.𝒪) residue_surjective p)) hp
  have hdeg : (q.map c.𝒪.subtype).degree ≠ 0 := by
    rw [Polynomial.Monic.degree_map hm, Polynomial.degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast (Irreducible.natDegree_pos hi).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral c.𝒪 α := ⟨q, hm, by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hα; exact hα⟩
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨residue c.𝒪 a, ?_⟩
  have h0 : q.eval a = 0 := by
    apply c.𝒪.subtype_injective
    have : (q.map c.𝒪.subtype).eval (c.𝒪.subtype a) = 0 := hα
    rw [Polynomial.eval_map_apply] at this
    simpa using this
  rw [← hq, Polynomial.eval_map_apply, h0, map_zero]

abbrev sk : 𝓞 c.k →+* c.κ := (residue c.𝒪).comp c.s

theorem liesOver_sk : c.l.LiesOverPlace₃ (sk c) := fun x hx => by
  have : residue c.𝒪 (c.s x) = 0 := (residue_eq_zero_iff _).2 (c.ov x hx)
  show residue c.𝒪 (c.s x) ∈ _
  rw [this]; exact Ideal.zero_mem _

theorem p_zero : ((c.l.p : ℕ) : c.κ) = 0 := by
  have : residue c.𝒪 (c.s (c.l.p : 𝓞 c.k)) = 0 := (residue_eq_zero_iff _).2 (c.ov _ c.l.p_mem)
  simpa using this

theorem isUnit_discriminant₃ : IsUnit (c.s c.D.dis) := by
  haveI := c.w.isMaximal
  obtain ⟨y, i, hi, e⟩ := Ideal.IsMaximal.exists_inv c.w.isMaximal c.l.dis_notMem
  by_contra h
  have h1 : c.s c.D.dis ∈ maximalIdeal c.𝒪 := (mem_maximalIdeal _).2 h
  have h2 := (maximalIdeal c.𝒪).add_mem ((maximalIdeal c.𝒪).mul_mem_left (c.s y) h1) (c.ov i hi)
  rw [← map_mul, ← map_add, e, map_one] at h2
  exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal c.𝒪).ne_top h2

variable {c}

theorem kottwitzCondition_specialFibre (ob : ModuliObjectBaseChange) {B : c.B} {p : c.P} (M : c.M B p) : KottwitzCondition₂ c.D (sk c) M.v.X M.v.i := by
  have hu : IsUnit (B.s₀ c.D.dis) := by
    apply isUnit_of_map_unit B.inc
    rw [← RingHom.comp_apply, B.s_eq]; exact isUnit_discriminant₃ c
  have := ((ob c.k c.D B.O c.κ ((residue _).comp B.inc)).2.2 M.u.X M.v.X M.gv M.u.i M.v.i M.bcv.1 M.bcv.2.1).1
    B.s₀ hu M.kott
  have e : ((residue _).comp B.inc).comp B.s₀ = sk c := by rw [RingHom.comp_assoc, B.s_eq]
  rwa [e] at this

def IsogenyOfObjectsData {u u₁ : PObj c.D c.t c.κ} (φ : Hom u.X u₁.X) (c₁ c₂ d : ℕ) : Prop :=
  IsOrderLinearHom u.i u₁.i φ ∧ HasQuasiInverse φ ∧ SameCl u.X (tp (pb (Hom.m φ) u₁.L) c₂) (tp u.L c₁) ∧
    ∃ j₁, ∀ j ≥ j₁, Ord u.X (KernelPrimaryTorsion c.l u.i φ j) d

theorem master (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) {u u₁ u₂ : PObj c.D c.t c.κ} (hk : KottwitzCondition₂ c.D (sk c) u.X u.i)
    (φ₁ : Hom u.X u₁.X) (φ₂ : Hom u.X u₂.X) {c₁ c₂ d : ℕ} (h₁ : 0 < c₁) (h₂ : 0 < c₂)
    (P₁ : IsogenyOfObjectsData φ₁ c₁ c₂ d) (P₂ : IsogenyOfObjectsData φ₂ c₁ c₂ d)
    (hp : ∀ x : u.X.P c.κ, Loc.HasTrivialConjComponent c.l u.i x → (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0)) :
    ∃ θ, PObj.IsIsoBy u₁ u₂ θ ∧ Hom.comp θ φ₁ = φ₂ := by
  obtain ⟨o₁, q₁, s₁, j₁, e₁⟩ := P₁
  obtain ⟨o₂, q₂, s₂, j₂, e₂⟩ := P₂
  have h := f1 c.k c.D c.w c.l c.κ (sk c) u.X u₁.X u₂.X u.i u₁.i u₂.i φ₁ φ₂ (liesOver_sk c) hk o₁ o₂ q₁ q₂ hp
    ⟨max j₁ j₂, fun j hj => ⟨d, e₁ j (le_trans (le_max_left _ _) hj), e₂ j (le_trans (le_max_right _ _) hj)⟩⟩
  exact f0 c.k c.D c.w c.l c.t c.κ u u₁ u₂ φ₁ φ₂ c₁ c₂ c.ht h₁ h₂ o₁ o₂ q₁ q₂ s₁ s₂ h

theorem exists_isogenyOfObjectsData (hi : IsogenyReduction) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {δ : c.D.G} {m : ℕ}
    (hr : Rel δ p p') (hm : 0 < m) (hΛ : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ) {e : ℚ} {c₁ c₂ : ℕ} {d : ℤ}
    (hS : c.D.Sim δ e) (he : 0 < e) (h2 : 0 < c₂) (hc : (c₁ : ℚ) * e = m ^ 2 * c₂)
    (hd : Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d)) :
    ∃ φ : Hom M.v.X M'.v.X, IsogenyOfObjectsData φ c₁ c₂ (qw c.w ^ (d.toNat * c.D.N)) ∧
      ∀ y, Hom.app φ _ (M.sp (δ • y)) = M'.sp (m • y) := by
  obtain ⟨φ, o, q, h, s, j₁, hj⟩ := hi c B B' p p' M M' δ m hr hm hΛ
  exact ⟨φ, ⟨o, q, s e c₁ c₂ hS he h2 hc, j₁, fun j h' => hj j h' d hd⟩, h⟩

theorem isogenyOfObjectsData_comp_iso (oc : OrdCalc) {u u₁ u' : PObj c.D c.t c.κ} (θ : Hom u.X u₁.X) (hθ : PObj.IsIsoBy u u₁ θ)
    (φ : Hom u₁.X u'.X) {c₁ c₂ d : ℕ} (P : IsogenyOfObjectsData φ c₁ c₂ d) : IsogenyOfObjectsData (Hom.comp φ θ) c₁ c₂ d := by
  obtain ⟨o, ⟨ψ, n, hn, e⟩, s, j₁, hj⟩ := P
  haveI := hθ.1
  obtain ⟨θ', hθ'⟩ := Lvc.exists_inv θ
  refine ⟨HeckeRelationCalculus.oLinear_comp hθ.2.1 o, ⟨Hom.comp θ' ψ, n, hn, ?_⟩, ?_, j₁, fun j h' => ?_⟩
  · have hx : ∀ {T : SmallScheme₄} (t : T ⟶ Sp c.κ) (x : u.X.Pt t), Hom.app θ' t (Hom.app θ t x) = x := fun t x =>
      Subtype.ext (by simp [hθ'])
    have hψ : ∀ {T : SmallScheme₄} (t : T ⟶ Sp c.κ) (x : u₁.X.Pt t), Hom.app ψ t (Hom.app φ t x) = n • x := fun t x => by
      rw [← Hom.comp_app, e, Hom.app_nsmul_id]
    have key := fun {T : SmallScheme₄} (t : T ⟶ Sp c.κ) (x : u.X.Pt t) =>
      show Hom.app (Hom.comp (Hom.comp θ' ψ) (Hom.comp φ θ)) t x = Hom.app (n • Hom.id u.X) t x by
        rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, hψ, map_nsmul, hx, Hom.app_nsmul_id]
    have h1 := congrArg Subtype.val (key u.X.f ⟨𝟙 _, Category.id_comp _⟩)
    simp only [Hom.app_val, Category.id_comp] at h1
    exact Hom.ext' h1
  · rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ u'.inv u₁.inv] at s
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff (Hom.comp φ θ) u'.inv u.inv]
    intro T t x y
    rw [Hom.comp_app, Hom.comp_app, s]
    congr 1
    have h := bil_of_mem_loc ((locIso_iff u.X.f (invertible_pullback _ u₁.inv) u.inv).1 hθ.2.2) x y
    rw [bil_sub, sub_eq_zero, cl_pullback₂ _ u₁.inv, bil_picPullback_eq_bil_app] at h
    exact h
  · haveI : IsIso (Hom.m (Hom.id u'.X)) := by show IsIso (𝟙 _); infer_instance
    exact (oc c.k c.D c.w c.l).2.2.1 c.κ c.κ (RingHom.id _) u₁.X u'.X u.X u'.X (Hom.m θ) (Hom.m (Hom.id u'.X)) u₁.i u.i φ
      (Hom.comp φ θ) j d (IsogenyPointLifting.isBaseChange_id_of_isIso₂ θ) (IsogenyPointLifting.isBaseChange_id_of_isIso₂ (Hom.id u'.X))
      (fun b => congrArg Hom.m (hθ.2.1 b)) (by show (Hom.m θ ≫ Hom.m φ) ≫ 𝟙 _ = _; exact Category.comp_id _) (hj j h')

theorem pts (hw : SpecialisationMapProperties) {B : c.B} {p : c.P} (M : c.M B p) {Y₁ Y₂ : AbS c.κ c.D.g} (φ₁ : Hom M.v.X Y₁)
    (φ₂ : Hom M.v.X Y₂) (q₁ : HasQuasiInverse φ₁) (q₂ : HasQuasiInverse φ₂)
    (h : ∀ y, c.l.HasTrivialConjugateComponent y → (Hom.app φ₁ _ (M.sp y) = 0 ↔ Hom.app φ₂ _ (M.sp y) = 0)) (x : M.v.X.P c.κ)
    (hx : Loc.HasTrivialConjComponent c.l M.v.i x) : Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0 := by
  have tor : ∀ {Y : AbS c.κ c.D.g} (φ : Hom M.v.X Y), HasQuasiInverse φ → Hom.app φ _ x = 0 → ∃ y, c.l.HasTrivialConjugateComponent y ∧ M.sp y = x := by
    rintro Y φ ⟨ψ, n, hn, e⟩ h0
    refine (hw c B p M).2.2.1 x ⟨n, hn, ?_⟩ hx
    rw [← Hom.app_nsmul_id, ← e, Hom.comp_app, h0, map_zero]
  constructor
  · intro h0
    obtain ⟨y, hy, rfl⟩ := tor φ₁ q₁ h0
    exact (h y hy).1 h0
  · intro h0
    obtain ⟨y, hy, rfl⟩ := tor φ₂ q₂ h0
    exact (h y hy).2 h0

theorem exists_d {δ : c.D.G} {m : ℕ} (hm : 0 < m) : ∃ d : ℤ, Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d) := by
  have h1 : (c.l.cw δ⁻¹).det ≠ 0 := fun h => by
    have := congrArg Matrix.det (localComponent_mul_inv₃ c.l δ)
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at this
    exact (zero_ne_one (α := Kw c.w)) this
  have h2 : ((m : Kw c.w) • c.l.cw δ⁻¹).det ≠ 0 := by
    rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ (cast_ne m hm)) h1
  have h3 : Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  exact ⟨-WithZero.log (Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det), by rw [neg_neg, WithZero.exp_log h3]⟩
end UnitaryShimuraModels.IgusaPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS Cl
variable {c : Ctx}

theorem sp_eq (hw : SpecialisationMapProperties) {B : c.B} {p : c.P} (M : c.M B p) {a b : c.D.V} (h : a - b ∈ c.D.Λ) : M.sp a = M.sp b := by
  have := (hw c B p M).2.1 _ h
  rwa [map_sub, sub_eq_zero] at this

theorem vis_nsmul_of_vis {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w) (m : ℕ) {y : D.V}
    (h : l.HasTrivialConjugateComponent y) : l.HasTrivialConjugateComponent (m • y) := by
  obtain ⟨m₀, n, h₀, e⟩ := h
  exact ⟨m₀, n, h₀, by rw [smul_comm m₀ m, smul_comm _ m]; exact nsmul_mem e _⟩

theorem specialisation_eq_zero_iff_of_visible (hw : SpecialisationMapProperties) (la : LocAlg) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p')
    (hW : M.W c.l = M'.W c.l) {z : c.D.V} (hz : c.l.HasTrivialConjugateComponent z) : M.sp z = 0 ↔ M'.sp z = 0 := by
  obtain ⟨e, Y, he, hm⟩ := ((la c.k c.D c.w c.l).1 z).1 hz
  have hm' : z - (e + c.l.ι Y) ∈ c.D.Λ := by rwa [← sub_sub]
  rw [sp_eq hw M hm', sp_eq hw M' hm', (hw c B p M).2.2.2.1 e Y he, (hw c B' p' M').2.2.2.1 e Y he, hW]

theorem W_rel (hi : IsogenyReduction) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {δ : c.D.G}
    (hr : Rel δ p p') : M'.W c.l = (M.W c.l).comap (c.l.cw δ).mulVecLin := by
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  obtain ⟨φ, -, ⟨ψ, n, hn, e⟩, h, -⟩ := hi c B B' p p' M M' δ m hr hm hΛ
  ext y
  exact W_iff c.l M.sp M'.sp (Hom.app φ _) (Hom.app ψ _) δ m n hm hn h
    (fun a => by rw [← Hom.comp_app, e, Hom.app_nsmul_id]) y

theorem et_act (la : LocAlg) {δ : c.D.G} (hT : c.l.Triv δ) {m : ℕ} (hΛ : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ)
    {e : c.D.V} (he : c.l.Et e) : m • δ⁻¹ • e - m • e ∈ c.D.Λ := by
  obtain ⟨-, -, -, -, -, c6, -, c8, -⟩ := la c.k c.D c.w c.l
  exact c8 δ⁻¹ m (c6 δ δ hT hT).2 hΛ e he

theorem spA (hw : SpecialisationMapProperties) (la : LocAlg) {B : c.B} {p : c.P} (M : c.M B p) (hS : M.Std c.l) {δ : c.D.G}
    (h : c.l.InMirabolicUnitSubgroup δ) {m : ℕ} (hΛ : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ) {y : c.D.V} (hy : c.l.HasTrivialConjugateComponent y) :
    M.sp (m • δ⁻¹ • y) = M.sp (m • y) := by
  obtain ⟨e, Y, he, hm⟩ := ((la c.k c.D c.w c.l).1 y).1 hy
  set t := y - e - c.l.ι Y with ht
  have hy' : y = e + c.l.ι Y + t := by rw [ht]; abel
  set Z := c.l.cw δ⁻¹ * Y - Y with hZ
  have hZ0 : M.sp (c.l.ι Z) = 0 := by
    have := ((hw c B p M).2.2.2.1 0 Z (et_zero c.l)).2 ⟨c.D.Λ.zero_mem, fun j => ⟨fun i => Z i j, ?_, 0, fun i => by simp, by simp⟩⟩
    · rwa [zero_add] at this
    · rw [hS, mem_span_iff]
      intro i hi
      have := tri_inv (triangular_of_inN c.l h) (localComponent_mul_inv₃ c.l δ) (fun i => Y i j) hi
      simp only [hZ, Matrix.sub_apply, sub_eq_zero]
      exact this
  have key : m • δ⁻¹ • y - m • y = (m • δ⁻¹ • e - m • e) + (m • δ⁻¹ • t - m • t) + m • c.l.ι Z := by
    conv_lhs => rw [hy']
    rw [hZ, map_sub, ← c.l.smul_embedding_eq_localMatrix_mul]
    simp only [smul_add, smul_sub]
    abel
  have h1 := sp_eq hw M (a := m • δ⁻¹ • y - m • y) (b := m • c.l.ι Z) (by
    rw [key, add_sub_cancel_right]
    exact c.D.Λ.add_mem (et_act la h.2.2.2.1 hΛ he) (c.D.Λ.sub_mem (hΛ _ hm) (nsmul_mem hm _)))
  rw [map_sub, map_nsmul M.sp m (c.l.ι Z), hZ0, smul_zero, sub_eq_zero] at h1
  exact h1

theorem igusa_of_inN (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange)
    {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {δ : c.D.G} (hr : Rel δ p p') (hS : M.Std c.l)
    (h : c.l.InMirabolicUnitSubgroup δ) : M.IsSameIgusaPoint c.l M' := by
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have hT := triangular_of_inN c.l h
  have hS' : M'.Std c.l := by
    rw [IntegralPointModel.Std, W_rel hi M M' hr, hS]
    ext y
    rw [Submodule.mem_comap, mem_span_iff, mem_span_iff]
    exact forall₂_congr fun i hi => by rw [Matrix.mulVecLin_apply, tri_vec hT y hi]
  have hW : M.W c.l = M'.W c.l := by rw [hS, hS']
  obtain ⟨d, hd⟩ := exists_d (c := c) (δ := δ) hm
  have hΛ₁ : ∀ y ∈ c.D.Λ, m • (1 : c.D.G)⁻¹ • y ∈ c.D.Λ := fun y hy => by
    rw [inv_one, one_smul]; exact nsmul_mem hy _
  have hd₁ : Valued.v ((m : Kw c.w) • c.l.cw (1 : c.D.G)⁻¹).det = WithZero.exp (-d) := by
    rw [← hd, Matrix.det_smul, Matrix.det_smul, map_mul, map_mul, inv_one, map_one, Matrix.det_one, map_one]
    congr 1
    have h1 : Valued.v (c.l.cw δ).det = 1 := by rw [tri_det hT h.1]; exact h.2.1
    have h2 := congrArg (fun A => Valued.v (Matrix.det A)) (localComponent_mul_inv₃ c.l δ)
    simp only [Matrix.det_mul, map_mul, h1, one_mul, Matrix.det_one, map_one] at h2
    exact h2.symm
  have hc : (((m ^ 2 : ℕ)) : ℚ) * 1 = m ^ 2 * ((1 : ℕ) : ℚ) := by simp
  have hS₁ : c.D.Sim (1 : c.D.G) 1 := ⟨AddEquiv.refl _, fun y y' => by simp⟩
  obtain ⟨φ₀, P₀, h₀⟩ := exists_isogenyOfObjectsData hi M M (HeckeRelationCalculus.rel_refl p) hm hΛ₁ hS₁ one_pos one_pos hc hd₁
  obtain ⟨φ, P, hφ⟩ := exists_isogenyOfObjectsData hi M M' hr hm hΛ h.2.2.2.2 one_pos one_pos hc hd
  have e₀ : ∀ y, Hom.app φ₀ _ (M.sp y) = M.sp (m • y) := fun y => by simpa using h₀ y
  have e₁ : ∀ y, c.l.HasTrivialConjugateComponent y → Hom.app φ _ (M.sp y) = M'.sp (m • y) := fun y hy => by
    have := hφ (δ⁻¹ • y)
    rwa [smul_inv_smul, spA hw la M' hS' h hΛ hy] at this
  obtain ⟨θ, hθ, e⟩ := master f0 f1 (kottwitzCondition_specialFibre ob M) φ₀ φ (by positivity) one_pos P₀ P
    (pts hw M φ₀ φ P₀.2.1 P.2.1 fun y hy => by
      rw [e₀, e₁ y hy]; exact specialisation_eq_zero_iff_of_visible hw la M M' hW (vis_nsmul_of_vis c.l m hy))
  refine ⟨θ, hθ, fun y hy => ?_⟩
  obtain ⟨y₁, hy₁, hz⟩ := exists_visible_sub_nsmul_inv_smul_mem c.l la 1 m hm hΛ₁ hy
  rw [inv_one, one_smul] at hz
  rw [sp_eq hw M hz, sp_eq hw M' hz, ← e₀, ← Hom.comp_app, e, e₁ y₁ hy₁]

theorem exists_cl (δ : c.D.G) {m : ℕ} (hm : 0 < m) : ∃ (e : ℚ) (c₁ c₂ : ℕ), c.D.Sim δ e ∧ 0 < e ∧ 0 < c₁ ∧ 0 < c₂ ∧
    (c₁ : ℚ) * e = m ^ 2 * c₂ := by
  obtain ⟨e, u, he, hs⟩ := c.D.G_sim δ
  have hn : 0 < e.num := Rat.num_pos.2 he
  refine ⟨e, m ^ 2 * e.den, e.num.toNat, ⟨u, hs⟩, he, by have := e.den_pos; positivity, by omega, ?_⟩
  have h1 : ((e.num.toNat : ℕ) : ℚ) = e.num := by
    have : ((e.num.toNat : ℕ) : ℤ) = e.num := Int.toNat_of_nonneg hn.le
    exact_mod_cast this
  rw [h1]; push_cast
  rw [mul_assoc, Rat.den_mul_eq_num]

theorem igusa_of_rel (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (oc : OrdCalc)
    {B₁ B₂ B₃ B₄ : c.B} {p p' q q' : c.P} (M : c.M B₁ p) (M' : c.M B₂ p') (N : c.M B₃ q) (N' : c.M B₄ q')
    {δ : c.D.G} (hr : Rel δ p q) (hr' : Rel δ p' q') (hS : M.Std c.l) (hS' : M'.Std c.l) (hI : M.IsSameIgusaPoint c.l M') :
    N.IsSameIgusaPoint c.l N' := by
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have hW : N.W c.l = N'.W c.l := by rw [W_rel hi M N hr, W_rel hi M' N' hr', hS, hS']
  obtain ⟨e, c₁, c₂, hs, he, h₁, h₂, hc⟩ := exists_cl (c := c) δ hm
  obtain ⟨d, hd⟩ := exists_d (c := c) (δ := δ) hm
  obtain ⟨φ, P, hφ⟩ := exists_isogenyOfObjectsData hi M N hr hm hΛ hs he h₂ hc hd
  obtain ⟨φ', P', hφ'⟩ := exists_isogenyOfObjectsData hi M' N' hr' hm hΛ hs he h₂ hc hd
  obtain ⟨θ, hθ, hθy⟩ := hI
  have P₂ := isogenyOfObjectsData_comp_iso oc θ hθ φ' P'
  have e₁ : ∀ y, Hom.app φ _ (M.sp y) = N.sp (m • δ⁻¹ • y) := fun y => by
    have := hφ (δ⁻¹ • y); rwa [smul_inv_smul] at this
  have e₂ : ∀ y, c.l.HasTrivialConjugateComponent y → Hom.app (Hom.comp φ' θ) _ (M.sp y) = N'.sp (m • δ⁻¹ • y) := fun y hy => by
    have := hφ' (δ⁻¹ • y)
    rw [smul_inv_smul] at this
    rw [Hom.comp_app, hθy y hy, this]
  obtain ⟨θ', hθ', e⟩ := master f0 f1 (kottwitzCondition_specialFibre ob M) φ (Hom.comp φ' θ) h₁ h₂ P P₂
    (pts hw M φ _ P.2.1 P₂.2.1 fun y hy => by
      rw [e₁, e₂ y hy]; exact specialisation_eq_zero_iff_of_visible hw la N N' hW (visible_nsmul_smul c.l δ⁻¹ m hΛ hy))
  refine ⟨θ', hθ', fun z hz => ?_⟩
  obtain ⟨y, hy, hz'⟩ := exists_visible_sub_nsmul_inv_smul_mem c.l la δ m hm hΛ hz
  rw [sp_eq hw N hz', sp_eq hw N' hz', ← e₁, ← Hom.comp_app, e, e₂ y hy]
end UnitaryShimuraModels.IgusaPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS Cl
variable {c : Ctx}

theorem zero_point_comp_baseChange {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
    {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) {T : SmallScheme₄} (t : T ⟶ Sp R') :
    (0 : X'.Pt t).1 ≫ gA = (0 : X.Pt (t ≫ spm φ)).1 := by
  have hp : ((0 : X'.Pt t).1 ≫ gA) ≫ X.f = t ≫ spm φ := by
    rw [Category.assoc, hb.pb.w, ← Category.assoc, (0 : X'.Pt t).2]
  have h := hb.add t 0 0
  rw [add_zero] at h
  let e : X.Pt (t ≫ spm φ) := ⟨_, hp⟩
  have h' : e = e + e := Subtype.ext h
  have h'' : e = 0 := by simpa using h'
  exact congrArg Subtype.val h''

theorem isIso_spm_of_eq_pow {σ : c.κ →+* c.κ} {Q : ℕ} (hQ : 0 < Q) (hσ : ∀ x, σ x = x ^ Q) : IsIso (spm σ) := by
  have hb : Function.Bijective σ := ⟨σ.injective, fun y => by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq y hQ
    exact ⟨x, by rw [hσ, hx]⟩⟩
  have : IsIso (CommRingCat.ofHom σ) := (ConcreteCategory.isIso_iff_bijective (CommRingCat.ofHom σ)).2 hb
  infer_instance

theorem frob_inj {X X' : AbS c.κ c.D.g} {σ : c.κ →+* c.κ} {gA : X'.A ⟶ X.A} {Q : ℕ} {F : Hom X X'} (hQ : 0 < Q)
    (hσ : ∀ x, σ x = x ^ Q) (hb : IsBC σ X X' gA) (hF : IsFrob gA Q F) (x : X.P c.κ) (h : Hom.app F _ x = 0) : x = 0 := by
  have := isIso_spm_of_eq_pow hQ hσ
  have h1 := hF c.κ σ x hσ
  rw [h, zero_point_comp_baseChange hb, zero_val] at h1
  have ht : spm (algebraMap c.κ c.κ) = 𝟙 _ := Spec.map_id _
  have h2 : spm σ ≫ x.1 = spm σ ≫ (0 : X.P c.κ).1 := by
    rw [← h1, zero_val, ht]; simp
  exact Subtype.ext ((cancel_epi _).1 h2)

theorem baseChange_iso_comp {u u' v : PObj c.D c.t c.κ} {σ : c.κ →+* c.κ} {gA : u'.X.A ⟶ u.X.A} (hb : u.IsPolarisedObjectBaseChange σ u' gA) (θ : Hom v.X u'.X)
    (hθ : PObj.IsIsoBy v u' θ) : u.IsPolarisedObjectBaseChange σ v (Hom.m θ ≫ gA) := by
  haveI := hθ.1
  refine ⟨⟨?_, fun t x y => ?_⟩, fun b => ?_, ?_⟩
  · have h1 : IsPullback (Hom.m θ) v.X.f u'.X.f (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [Hom.over θ, Category.comp_id]⟩
    simpa using h1.paste_horiz hb.1.pb
  · have h := hb.1.add t (Hom.app θ t x) (Hom.app θ t y)
    rw [← map_add] at h
    simpa only [Hom.app_val, Category.assoc] using h
  · have e := congrArg Hom.m (hθ.2.1 b)
    simp only [Hom.comp_m] at e
    rw [← Category.assoc, e, Category.assoc, hb.2.1 b, Category.assoc]
  · have hL := u.inv
    refine (locIso_iff _ (invertible_pullback _ hL) v.inv).2 ?_
    have h1 := (locIso_iff _ (invertible_pullback _ hL) u'.inv).1 hb.2.2
    have h2 := (locIso_iff _ (invertible_pullback _ u'.inv) v.inv).1 hθ.2.2
    have h3 := picPullback_mem_loc_of_mem_loc v.X.f (Hom.m θ) (𝟙 _) (by rw [Hom.over θ, Category.comp_id]) h1
    rw [map_sub, cl_pullback₂ _ hL, picPullback_comp] at h3
    rw [cl_pullback₂ _ u'.inv] at h2
    rw [cl_pullback₂ _ hL]
    have := AddSubgroup.add_mem _ h3 h2
    rwa [sub_add_sub_cancel] at this
end UnitaryShimuraModels.IgusaPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS Cl
variable {c : Ctx}

theorem igusa_frobenius_match (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (fr : Frob)
    (fo : FrobOrd) {B B' : c.B} {p p' : c.P} (M : c.M B p) (M' : c.M B' p') {δ : c.D.G} {a : ℕ} {σ : c.κ →+* c.κ}
    (hr : Rel δ p p') (hF : c.l.FrT δ a) (hσ : ∀ x, σ x = x ^ qw c.w ^ a)
    (hI : ∀ y, IntV y → ∃ y', IntV y' ∧ c.l.cw δ *ᵥ y - y' ∈ M.W c.l) : M.FrMatch M' σ c.l.Et := by
  have hΛ : ∀ y ∈ c.D.Λ, 1 • δ⁻¹ • y ∈ c.D.Λ := fun y hy => by rw [one_nsmul]; exact hF.1 y hy
  obtain ⟨f, hf⟩ := residueCard_eq_prime_pow₂ c.l
  have hq : 0 < qw c.w := by rw [hf]; exact pow_pos c.l.prime.pos _
  have hQ : 0 < qw c.w ^ a := pow_pos hq a
  have hPQ : c.l.p ^ (f * a) = qw c.w ^ a := by rw [hf, pow_mul]
  obtain ⟨u', gA, hb⟩ := (ob c.k c.D c.κ c.κ σ).2.1 c.t M.v
  obtain ⟨F, hFr, -, ⟨V, hV⟩, hL, hβ⟩ := fr c.κ c.l.p (f * a) c.D.g σ M.v.X u'.X gA c.l.prime (p_zero c)
    (fun y => by rw [hσ, hPQ]) hb.1
  rw [hPQ] at hFr hV hL
  have hd : Valued.v (((1 : ℕ) : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-(a : ℤ)) := by
    rw [Nat.cast_one, one_smul, WithZero.exp_neg]
    have h2 := congrArg (fun A => Valued.v (Matrix.det A)) (localComponent_mul_inv₃ c.l δ)
    simp only [Matrix.det_mul, map_mul, hF.2.2.2, Matrix.det_one, map_one] at h2
    exact eq_inv_of_mul_eq_one_right h2
  have hq' : (0 : ℚ) < qw c.w := by exact_mod_cast hq
  have hc : ((qw c.w ^ a : ℕ) : ℚ) * ((qw c.w : ℚ) ^ a)⁻¹ = ((1 : ℕ) : ℚ) ^ 2 * ((1 : ℕ) : ℚ) := by
    push_cast; rw [mul_inv_cancel₀ (by positivity)]; simp
  obtain ⟨φ, P, hφ⟩ := exists_isogenyOfObjectsData hi M M' hr one_pos hΛ hF.2.2.1 (by positivity) one_pos hc hd
  rw [Int.toNat_natCast] at P
  have PF : IsogenyOfObjectsData (c := c) (u := M.v) (u₁ := u') F (qw c.w ^ a) 1 (qw c.w ^ (a * c.D.N)) := by
    refine ⟨fun b => hβ _ _ (hb.2.1 b), ⟨V, _, hQ, hV⟩, ?_, a, fun j hj =>
      fo c.k c.D c.w c.l c.κ (sk c) σ a M.v.X u'.X gA M.v.i F (liesOver_sk c) (kottwitzCondition_specialFibre ob M) hσ hb.1 hFr j hj⟩
    rw [HeckeRelationCalculus.sameCl_tensorPower_pullback_iff F u'.inv M.v.inv]
    intro T t x y
    have h1 := bil_of_mem_loc ((locIso_iff _ (invertible_pullback _ (invertible_pullback _ M.v.inv)) (invertible_tensorPower M.v.inv _)).1 (hL _ M.v.inv)) x y
    rw [bil_sub, sub_eq_zero, cl_pullback₂ _ (invertible_pullback _ M.v.inv), bil_picPullback_eq_bil_app, cl_tensorPower M.v.inv, bil_nsmul] at h1
    have h2 := bil_of_mem_loc ((locIso_iff _ (invertible_pullback _ M.v.inv) u'.inv).1 hb.2.2) (Hom.app F t x) (Hom.app F t y)
    rw [bil_sub, sub_eq_zero] at h2
    rw [one_nsmul, ← h2, h1]
  have hinj := frob_inj hQ hσ hb.1 hFr
  have hB : ∀ y, c.l.HasTrivialConjugateComponent y → Hom.app φ _ (M.sp y) = 0 → M.sp y = 0 := by
    intro y hy h0
    have h1 : M'.sp (δ⁻¹ • y) = 0 := by
      have := hφ (δ⁻¹ • y)
      rw [smul_inv_smul, one_nsmul] at this
      rw [← this]; exact h0
    obtain ⟨e, Y, he, hm⟩ := ((la c.k c.D c.w c.l).1 y).1 hy
    set t := y - e - c.l.ι Y with ht
    have hy' : y = e + c.l.ι Y + t := by rw [ht]; abel
    have h2 : δ⁻¹ • y - (e + c.l.ι (c.l.cw δ⁻¹ * Y)) ∈ c.D.Λ := by
      have e1 := et_act la hF.2.1 hΛ he
      rw [one_nsmul, one_nsmul] at e1
      have : δ⁻¹ • y - (e + c.l.ι (c.l.cw δ⁻¹ * Y)) = (δ⁻¹ • e - e) + δ⁻¹ • t := by
        conv_lhs => rw [hy']
        rw [← c.l.smul_embedding_eq_localMatrix_mul]
        simp only [smul_add]
        abel
      rw [this]; exact c.D.Λ.add_mem e1 (hF.1 _ hm)
    rw [sp_eq hw M' h2] at h1
    obtain ⟨he0, hcols⟩ := ((hw c B' p' M').2.2.2.1 e _ he).1 h1
    have h3 : M.sp y = M.sp (e + c.l.ι Y) := sp_eq hw M (by rwa [← sub_sub])
    rw [h3]
    refine ((hw c B p M).2.2.2.1 e Y he).2 ⟨he0, fun j => ?_⟩
    obtain ⟨a', ha', z, hz, ez⟩ := hcols j
    obtain ⟨y', hy'', hyw⟩ := hI z hz
    refine ⟨c.l.cw δ *ᵥ a' + (c.l.cw δ *ᵥ z - y'), ?_, y', hy'', ?_⟩
    · rw [W_rel hi M M' hr] at ha'
      exact (M.W c.l).add_mem ha' hyw
    · have e5 : c.l.cw δ *ᵥ (fun i => (c.l.cw δ⁻¹ * Y) i j) = fun i => Y i j := by
        have : (fun i => (c.l.cw δ⁻¹ * Y) i j) = c.l.cw δ⁻¹ *ᵥ (fun i => Y i j) := rfl
        rw [this, Matrix.mulVec_mulVec, localComponent_mul_inv₃, Matrix.one_mulVec]
      rw [← e5, ez, Matrix.mulVec_add]
      abel
  obtain ⟨θ, hθ, e⟩ := master f0 f1 (kottwitzCondition_specialFibre ob M) φ F hQ one_pos P PF
    (pts hw M φ F P.2.1 PF.2.1 fun y hy => ⟨fun h0 => by rw [hB y hy h0, map_zero],
      fun h0 => by rw [hinj _ h0, map_zero]⟩)
  refine ⟨Hom.m θ ≫ gA, baseChange_iso_comp hb θ hθ, fun y hy => ?_⟩
  have h1 : M'.sp y = Hom.app φ _ (M.sp y) := by
    have e1 := et_act la hF.2.1 hΛ hy
    rw [one_nsmul, one_nsmul] at e1
    have e2 : δ • y = y - δ • (δ⁻¹ • y - y) := by simp [smul_sub]
    have e3 := hφ y
    have e4 := hφ (δ⁻¹ • y - y)
    rw [one_nsmul, (hw c B' p' M').2.1 _ e1] at e4
    rw [one_nsmul, e2, map_sub, map_sub, e4, sub_zero] at e3
    exact e3.symm
  have h2 := hFr c.κ σ (M.sp y) hσ
  rw [← e, Hom.comp_app, ← h1, Hom.app_val, Category.assoc] at h2
  exact h2
end UnitaryShimuraModels.IgusaPoints
namespace UnitaryShimuraModels
open IgusaPoints

theorem igusaCalculus_of_isogenyReduction (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (la : LocAlg) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (oc : OrdCalc)
    (fr : Frob) (fo : FrobOrd) : IgusaCalculus := fun _ =>
  ⟨fun _ _ _ _ M M' _ hr => W_rel hi M M' hr,
    fun _ _ _ _ M M' _ _ _ hr hF hσ hI => igusa_frobenius_match hi hw la f0 f1 ob fr fo M M' hr hF hσ hI,
    fun _ _ _ _ M M' _ hr hS h => igusa_of_inN hi hw la f0 f1 ob M M' hr hS h,
    fun _ _ _ _ _ _ _ _ M M' N N' _ hr hr' hS hS' _ hI => igusa_of_rel hi hw la f0 f1 ob oc M M' N N' hr hr' hS hS' hI⟩
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels.IgusaPoints
open AbS Cl
variable {c : Ctx}

theorem finite_tors {g : ℕ} (X : AbS c.κ g) {E : ℕ} (hE : 0 < E) : {x : X.P c.κ | E • x = 0}.Finite := by
  have := X.bundle.proper
  have key : ∀ x : X.Pt (𝟙 (Sp c.κ)), (E * c.l.p + 1) • x = 0 → Hom.app (E • Hom.id X) _ x = 0 → x = 0 := by
    intro x e1 hu
    rw [Hom.app_nsmul_id] at hu
    rw [add_nsmul, mul_nsmul, hu, smul_zero, zero_add, one_nsmul] at e1
    exact e1
  have hF := RelativeGroupLaw.finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint c.κ X.L X.L
    (fun t x y => X.comm t x y) (E • Hom.id X).1 (fun t x y => Subtype.ext (congrArg Subtype.val ((E • Hom.id X).2 t x y)))
    (E * c.l.p + 1) (by have := c.l.prime.pos; nlinarith)
    (by push_cast; rw [p_zero c, mul_zero, zero_add]; exact one_ne_zero) (fun x hx hu => key x hx hu)
  refine (hF.preimage ((LevelStructurePoints.toId_inj X).injOn)).subset fun x hx => ?_
  show Hom.app (E • Hom.id X) _ (LevelStructurePoints.toId X x) = 0
  rw [Hom.app_nsmul_id, ← map_nsmul, show E • x = 0 from hx, map_zero]

theorem fin_of_rel {α β : Type*} {Z : Set α} {F : Set β} (hF : F.Finite) (R : α → β → Prop)
    (hA : ∀ z ∈ Z, ∃ d ∈ F, R z d) (hB : ∀ z₁ z₂ d, R z₁ d → R z₂ d → z₁ = z₂) : Z.Finite := by
  refine (hF.biUnion (t := fun d => {z | R z d}) fun d _ => Set.Subsingleton.finite fun a ha b hb => hB a b d ha hb).subset ?_
  intro z hz
  obtain ⟨d, hd, h⟩ := hA z hz
  exact Set.mem_biUnion hd h

def ReducedPairData (h : ProjectiveModelSetting c) {B₀ : c.B} {p₀ : c.P} (M₀ : c.M B₀ p₀) (c₁ c₂ D : ℕ) (a : c.D.V → c.D.V) (z' : Sp c.κ ⟶ h.S.X)
    (d : Set (M₀.v.X.P c.κ) × ({y // h.i.Pts y} → M₀.v.X.P c.κ)) : Prop :=
  ∃ (B B' : c.B) (p p' : c.P) (M : c.M B p) (M' : c.M B' p') (θ : Hom M₀.v.X M.v.X) (φ : Hom M.v.X M'.v.X),
    h.Red p' z' ∧ PObj.IsIsoBy M₀.v M.v θ ∧ IsogenyOfObjectsData φ c₁ c₂ D ∧
    (∀ y : {y // h.i.Pts y}, M'.sp y.1 = Hom.app φ _ (M.sp (a y.1))) ∧
    d.1 = {x | Loc.HasTrivialConjComponent c.l M₀.v.i x ∧ Hom.app (Hom.comp φ θ) _ x = 0} ∧
    ∀ y : {y // h.i.Pts y}, Hom.app θ _ (d.2 y) = M.sp (a y.1)

theorem reductionPoint_unique (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (oc : OrdCalc) (rd : RedCalc) (h : ProjectiveModelSetting c) {B₀ : c.B} {p₀ : c.P}
    (M₀ : c.M B₀ p₀) {c₁ c₂ D : ℕ} {a : c.D.V → c.D.V} (h₁ : 0 < c₁) (h₂ : 0 < c₂) {z₁ z₂ : Sp c.κ ⟶ h.S.X} {d}
    (H₁ : ReducedPairData h M₀ c₁ c₂ D a z₁ d) (H₂ : ReducedPairData h M₀ c₁ c₂ D a z₂ d) : z₁ = z₂ := by
  obtain ⟨_, B₁', _, p₁', M₁, M₁', θ₁, φ₁, r₁, i₁, P₁, s₁, d₁, e₁⟩ := H₁
  obtain ⟨_, B₂', _, p₂', M₂, M₂', θ₂, φ₂, r₂, i₂, P₂, s₂, d₂, e₂⟩ := H₂
  obtain ⟨θ, hθ, e⟩ := master f0 f1 (kottwitzCondition_specialFibre ob M₀) (Hom.comp φ₁ θ₁) (Hom.comp φ₂ θ₂) h₁ h₂
    (isogenyOfObjectsData_comp_iso oc θ₁ i₁ φ₁ P₁) (isogenyOfObjectsData_comp_iso oc θ₂ i₂ φ₂ P₂) (fun x hx => by
      have a₁ : x ∈ d.1 ↔ Hom.app (Hom.comp φ₁ θ₁) _ x = 0 := by rw [d₁]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      have a₂ : x ∈ d.1 ↔ Hom.app (Hom.comp φ₂ θ₂) _ x = 0 := by rw [d₂]; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      exact a₁.symm.trans a₂)
  refine ((rd c h).2.2.2.2.2.1 B₁' B₂' p₁' p₂' M₁' M₂' z₁ z₂ r₁ r₂).2 ⟨θ, hθ, fun y hy => ?_⟩
  calc Hom.app θ _ (M₁'.sp y) = Hom.app θ _ (Hom.app φ₁ _ (Hom.app θ₁ _ (d.2 ⟨y, hy⟩))) := by
        rw [(s₁ ⟨y, hy⟩ : M₁'.sp y = _), e₁]
    _ = Hom.app (Hom.comp θ (Hom.comp φ₁ θ₁)) _ (d.2 ⟨y, hy⟩) := by rw [Hom.comp_app, Hom.comp_app]
    _ = M₂'.sp y := by rw [e, Hom.comp_app, e₂]; exact (s₂ ⟨y, hy⟩).symm

theorem exists_reductionPoint (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (rcl : RelCalc) (rd : RedCalc) (h : ProjectiveModelSetting c) {B₀ : c.B} {p₀ : c.P}
    (M₀ : c.M B₀ p₀) {z : Sp c.κ ⟶ h.S.X} (hz₀ : h.Red p₀ z) {δ : c.D.G} {m m₂ : ℕ} (hm : 0 < m) (hm₂ : 0 < m₂)
    (hΛ : ∀ y ∈ c.D.Λ, m • δ⁻¹ • y ∈ c.D.Λ) (hΛ₂ : ∀ y ∈ c.D.Λ, m₂ • δ⁻¹⁻¹ • y ∈ c.D.Λ) {e : ℚ} {c₁ c₂ : ℕ} {d : ℤ}
    (hs : c.D.Sim δ e) (he : 0 < e) (h₂ : 0 < c₂) (hc : (c₁ : ℚ) * e = m ^ 2 * c₂)
    (hd : Valued.v ((m : Kw c.w) • c.l.cw δ⁻¹).det = WithZero.exp (-d))
    (E : {y // h.i.Pts y} → ℕ) (hE : ∀ y, E y • (δ • (m : ℚ)⁻¹ • y.1) ∈ c.D.Λ)
    {z' : Sp c.κ ⟶ h.S.X} (H : ∃ p p', Rel δ p p' ∧ h.Red p z ∧ h.Red p' z') :
    ∃ dt ∈ {S | S ⊆ {x : M₀.v.X.P c.κ | (m₂ * m) • x = 0}} ×ˢ
        Set.pi Set.univ (fun y => {x : M₀.v.X.P c.κ | E y • x = 0}),
      ReducedPairData h M₀ c₁ c₂ (qw c.w ^ (d.toNat * c.D.N)) (fun y => δ • (m : ℚ)⁻¹ • y) z' dt := by
  obtain ⟨p, p', hr, hz, hz'⟩ := H
  obtain ⟨r1, -, r3, r4, -, r6, -⟩ := rd c h
  have hmod : ∀ q : c.P, ∃ B : c.B, Nonempty (c.M B q) := fun q => by
    obtain ⟨B, y, -, ho⟩ := r3 q
    exact ⟨B, (r4 B q y ho).1⟩
  obtain ⟨B, ⟨M⟩⟩ := hmod p
  obtain ⟨B', ⟨M'⟩⟩ := hmod p'
  obtain ⟨θ, hθ, -⟩ := (r6 B₀ B p₀ p M₀ M z z hz₀ hz).1 rfl
  haveI := hθ.1
  obtain ⟨φ, P, hφ⟩ := exists_isogenyOfObjectsData hi M M' hr hm hΛ hs he h₂ hc hd
  have hq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsur := Lvc.app_surj θ (spm (algebraMap c.κ c.κ))
  choose G hG using fun y : {y // h.i.Pts y} => hsur (M.sp (δ • (m : ℚ)⁻¹ • y.1))
  have hrel : Rel δ⁻¹ p' p := (rcl c.k c.D c.Ω (c.𝒪.subtype.comp c.s)).2.2.1 δ p p' hr
  obtain ⟨ψ, -, -, hψ, -⟩ := hi c B' B p' p M' M δ⁻¹ m₂ hrel hm₂ hΛ₂
  refine ⟨({x | Loc.HasTrivialConjComponent c.l M₀.v.i x ∧ Hom.app (Hom.comp φ θ) _ x = 0}, G), ⟨?_, fun y _ => ?_⟩,
    B, B', p, p', M, M', θ, φ, hz', hθ, P, fun y => ?_, rfl, hG⟩
  · rintro x ⟨⟨m₀, n₀, h₀, e₀⟩, hx⟩
    have hx' : Hom.app φ _ (Hom.app θ _ x) = 0 := by rw [← Hom.comp_app]; exact hx
    have hv : Loc.HasTrivialConjComponent c.l M.v.i (Hom.app θ _ x) :=
      ⟨m₀, n₀, h₀, by rw [← map_nsmul, ← Lvc.app_orderActionOnPoints hθ.2.1, e₀, map_zero]⟩
    obtain ⟨ψ₀, n, hn, en⟩ := P.2.1
    obtain ⟨y, -, ey⟩ := (hw c B p M).2.2.1 _ ⟨n, hn, by
      rw [← Hom.app_nsmul_id, ← en, Hom.comp_app, hx', map_zero]⟩ hv
    have h1 : M'.sp (m • δ⁻¹ • y) = 0 := by
      rw [← hφ, smul_inv_smul, ey]; exact hx'
    have h2 := hψ (m • y)
    rw [act_nsmul, h1, map_zero, ← mul_nsmul', map_nsmul, ey] at h2
    apply Lvc.app_inj θ (spm (algebraMap c.κ c.κ))
    show Hom.app θ _ ((m₂ * m) • x) = Hom.app θ _ 0
    rw [map_zero, map_nsmul]; exact h2.symm
  · show E y • G y = 0
    apply Lvc.app_inj θ (spm (algebraMap c.κ c.κ))
    rw [map_nsmul, hG, map_zero, ← map_nsmul]
    exact (hw c B p M).2.1 _ (hE y)
  · rw [hφ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hq, one_smul]
end UnitaryShimuraModels.IgusaPoints
namespace UnitaryShimuraModels
open IgusaPoints AbS

theorem finRed_of_isogenyReduction (hi : IsogenyReduction) (hw : SpecialisationMapProperties) (f0 : IsogenyDeterminedByVisibleKernel) (f1 : VisibleKernelByPointsAndOrder) (ob : ModuliObjectBaseChange) (oc : OrdCalc) (rd : RedCalc)
    (rcl : RelCalc) : FinRed := by
  intro c h δ z
  rcases Set.eq_empty_or_nonempty {z' | ∃ p p', Rel δ p p' ∧ h.Red p z ∧ h.Red p' z'} with e | ⟨z₀, p₀, p₀', -, hz₀, -⟩
  · rw [e]; exact Set.finite_empty
  obtain ⟨B₀, y₀, -, ho⟩ := (rd c h).2.2.1 p₀
  obtain ⟨M₀⟩ := ((rd c h).2.2.2.1 B₀ p₀ y₀ ho).1
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  obtain ⟨m₂, hm₂, hΛ₂⟩ := c.D.G_commensurable δ⁻¹⁻¹
  obtain ⟨e, c₁, c₂, hs, he, h₁, h₂, hc⟩ := exists_cl (c := c) δ hm
  obtain ⟨d, hd⟩ := exists_d (c := c) (δ := δ) hm
  choose E hE0 hE using fun y : {y // h.i.Pts y} => c.D.tors (δ • (m : ℚ)⁻¹ • y.1)
  have hfin : Finite {y // h.i.Pts y} := by
    refine Set.Finite.to_subtype (s := {y | h.i.Pts y}) (((Set.finite_range fun j => ((h.i.n : ℚ)⁻¹ • c.D.e j)).union
      (Set.finite_range h.i.x)).subset ?_)
    rintro y (⟨j, rfl⟩ | ⟨r, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨r, rfl⟩
  have hF := (finite_tors M₀.v.X (Nat.mul_pos hm₂ hm)).finite_subsets.prod
    (Set.Finite.pi (t := fun y => {x : M₀.v.X.P c.κ | E y • x = 0}) fun y => finite_tors M₀.v.X (hE0 y))
  exact fin_of_rel hF (ReducedPairData h M₀ c₁ c₂ _ _) (fun z' H => exists_reductionPoint hi hw rcl rd h M₀ hz₀ hm hm₂ hΛ hΛ₂ hs he h₂ hc hd E hE H)
    fun _ _ _ H₁ H₂ => reductionPoint_unique f0 f1 ob oc rd h M₀ h₁ h₂ H₁ H₂
end UnitaryShimuraModels
end
end
