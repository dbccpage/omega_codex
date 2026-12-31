import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraVarieties.ChartDifferential
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.HolomorphicIntegrals
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.ComponentAction
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComponentGroupsLattices
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.Lattices.Minkowski.CovolumeNoShortVectors
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.ValuativeExtension
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
section
open CategoryTheory AlgebraicGeometry
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace CoverPointsLatticeBasis

def sig {R A₀ : Type} [CommRing R] [CommRing A₀] [Algebra R ℂ] [Algebra R A₀] (χ : A₀ →ₐ[R] ℂ) :
    (ℂ ⊗[R] A₀) →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) χ fun _ _ => Commute.all _ _

theorem hbT {R A₀ : Type} [CommRing R] [CommRing A₀] [Algebra R ℂ] [Algebra R A₀] [Algebra.FiniteType R A₀] (g : ℕ)
    (X₀ : AbS A₀ g) (d₀ : X₀.Lie) (f₀ : Module.Basis (Fin g) A₀ d₀.V) :
    ∃ (S : Finset (ℂ ⊗[R] A₀)) (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (χ : A₀ →ₐ[R] ℂ) (Y : AbS ℂ g) (gA : Y.A ⟶ X₀.A) (d' : Y.Lie) (b' : Module.Basis (Fin g) ℂ d'.V) Λ e
      (ℓ : d'.V ≃ₗ[ℂ] (Fin g → ℂ)), IsBC χ.toRingHom X₀ Y gA → IsTangentBaseChange χ.toRingHom d₀ d' gA f₀ b' →
      UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e → IsLieDifferentialOfUniformization d' Λ e ℓ →
      ∀ v ∈ Λ, v ≠ 0 → 1 ≤ C * (1 + ∑ s ∈ S, ‖sig χ s‖) ^ N * ‖(b'.map ℓ).equivFun v‖ := by
  classical
  let φT : A₀ →+* ℂ ⊗[R] A₀ := (Algebra.TensorProduct.includeRight : A₀ →ₐ[R] ℂ ⊗[R] A₀).toRingHom
  let _ : Algebra A₀ (ℂ ⊗[R] A₀) := φT.toAlgebra
  obtain ⟨X, gX, hX⟩ := UnitaryShimuraModels.bcEx_holds A₀ (ℂ ⊗[R] A₀) φT g X₀
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds (ℂ ⊗[R] A₀) g X
  obtain ⟨e₀, he₀, -⟩ := Om.tan_e (T := A₀) (T' := ℂ ⊗[R] A₀) hX d₀ d
  let bs : Module.Basis (Fin g) (ℂ ⊗[R] A₀) d.V := (f₀.baseChange (ℂ ⊗[R] A₀)).map e₀
  have hbs : IsTangentBaseChange φT d₀ d gX f₀ bs := Om.tangentBaseChange_iff_forall.2 fun j => by
    have : bs j = e₀ (1 ⊗ₜ f₀ j) := by simp [bs]
    rw [this]
    exact he₀ (f₀ j)
  obtain ⟨S, N, C, hb⟩ := period_height_lower_bound (ℂ ⊗[R] A₀) g X d bs
  refine ⟨S, N, |C| + 1, by positivity, ?_⟩
  intro χ Y gA d' b' Λ e ℓ hBC hT hU hL v hv hv0
  have hσ : (sig χ).toRingHom.comp φT = χ.toRingHom := by
    ext a
    simp [sig, φT]
  have hBC' : IsBC ((sig χ).toRingHom.comp φT) X₀ Y gA := by rw [hσ]; exact hBC
  have hT' : IsTangentBaseChange ((sig χ).toRingHom.comp φT) d₀ d' gA f₀ b' := by rw [hσ]; exact hT
  obtain ⟨g', hg1, hg2⟩ : ∃ g' : Y.A ⟶ X.A, g' ≫ gX = gA ∧ g' ≫ X.f = Y.f ≫ spm (sig χ).toRingHom :=
    ⟨hX.pb.lift gA (Y.f ≫ spm (sig χ).toRingHom) (by
      rw [Category.assoc, ← Cl.specMap_comp_eq₁₃]; exact hBC'.pb.w), hX.pb.lift_fst _ _ _, hX.pb.lift_snd _ _ _⟩
  have hC := AbelianSchemeRigidity.IsBC.cancel g' hX hBC' hg1 hg2
  have hTT : IsTangentBaseChange (sig χ).toRingHom d d' g' bs b' := Om.tan_cancel hX hC hbs (by rw [hg1]; exact hT')
  let B : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) := ((b'.map ℓ).equivFun).toContinuousLinearEquiv
  have hB : ∀ w, B w = (b'.map ℓ).equivFun w := fun _ => rfl
  have h1 := hb (sig χ) Y g' d' b' (UnitarySimilitudeShimura.DualNumberTangentPoints.mapL B Λ) (UnitarySimilitudeShimura.DualNumberTangentPoints.transportedUniformisation B e) (ℓ.trans B.toLinearEquiv) hC
    (fun j => hTT (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self _ j) (UnitarySimilitudeShimura.DualNumberTangentPoints.unif_map B hU) (UnitarySimilitudeShimura.DualNumberTangentPoints.isLieDifferentialOfUniformization_map B hL)
    (fun j => by
      funext k
      simp [hB, Pi.single_apply, eq_comm])
    (B v) ⟨v, hv, rfl⟩ (by simpa using hv0)
  refine h1.trans ?_
  rw [hB]
  have h0 : 0 ≤ (1 + ∑ s ∈ S, ‖sig χ s‖) ^ N * ‖(b'.map ℓ).equivFun v‖ := by positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) h0
end CoverPointsLatticeBasis
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry
open _root_.UnitaryShimuraModels
open UnitarySimilitudeShimura.RingValuedSectionValues
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace CoverPointsLatticeBasis
variable {X Y : SmallScheme₄} {A T : Type} [CommRing A] [CommRing T]

theorem top_le (m : Y ⟶ Sp A) (V : Y.Opens) : V ≤ m ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge

def glob (m : Y ⟶ Sp A) (V : Y.Opens) : A →+* Γ(Y, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ m.appLE ⊤ V (top_le m V)).hom

theorem glob_apply (m : Y ⟶ Sp A) (V : Y.Opens) (r : A) :
    glob m V r = m.appLE ⊤ V (top_le m V) ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) := rfl

theorem eval_glob (m : Y ⟶ Sp A) (V : Y.Opens) (x : Sp T ⟶ Y) (h : ⊤ ≤ x ⁻¹ᵁ V) (φ : A →+* T)
    (hx : x ≫ m = spm φ) (r : A) : evalAt x V h (glob m V r) = φ r := by
  have h' : ⊤ ≤ (spm φ) ⁻¹ᵁ (⊤ : (Sp A).Opens) := top_le _ _
  have h'' : ⊤ ≤ (x ≫ m) ⁻¹ᵁ (⊤ : (Sp A).Opens) := top_le _ _
  rw [glob_apply, ← evalAt_comp x m (top_le m V) h h'']
  have : ∀ (y : Sp T ⟶ Sp A) (_ : y = spm φ) (hy : ⊤ ≤ y ⁻¹ᵁ (⊤ : (Sp A).Opens)),
      evalAt y ⊤ hy ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) = φ r := by
    rintro y rfl hy
    rw [UnitarySimilitudeShimura.PeR.evalAt_top_spectrumMap]
    simp
  exact this _ hx _

theorem glob_aff {U : X.Opens} (hU : IsAffineOpen U) (f : X ⟶ Sp A) (st : A →+* Γ(X, U))
    (h : hU.fromSpec ≫ f = spm st) (r : A) : glob f U r = st r := by
  have e1 : Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) = 𝟙 _ := by
    rw [show CommRingCat.ofHom (RingHom.id Γ(X, U)) = 𝟙 _ from rfl, Spec.map_id]
  have hx : (Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫ hU.fromSpec) ≫ f = spm st := by
    rw [e1, Category.id_comp, h]
  have ht : ⊤ ≤ (Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U))) ≫ hU.fromSpec) ⁻¹ᵁ U :=
    fun z _ => by
      have : hU.fromSpec ((Spec.map (CommRingCat.ofHom (RingHom.id Γ(X, U)))) z) ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
      rw [hU.range_fromSpec] at this
      exact this
  have h1 := evalAt_spec hU (RingHom.id Γ(X, U)) ht (glob f U r)
  have h2 := eval_glob f U _ ht st hx r
  rw [h1] at h2
  exact h2

theorem glob_pull (m : Y ⟶ X) (f : X ⟶ Sp A) {U : X.Opens} {V : Y.Opens} (e : V ≤ m ⁻¹ᵁ U) (r : A) :
    m.appLE U V e (glob f U r) = glob (m ≫ f) V r := by
  simp only [glob_apply, ← CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE_comp_appLE]

theorem glob_comp {B : Type} [CommRing B] (m : Y ⟶ Sp A) (φ : B →+* A) (V : Y.Opens) (r : B) :
    glob (m ≫ spm φ) V r = glob m V (φ r) := by
  have e : (⊤ : (Sp A).Opens) ≤ spm φ ⁻¹ᵁ ⊤ := top_le _ _
  have h2 : (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ (spm φ).appLE ⊤ ⊤ e =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv := by
    have hA : (spm φ).appLE ⊤ ⊤ e = (spm φ).appTop := Scheme.Hom.appLE_eq_app (spm φ)
    rw [hA]
    exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
  have h3 := congrArg (fun q => (q ≫ m.appLE ⊤ V (top_le m V)).hom r) h2
  simp only [Category.assoc, Scheme.Hom.appLE_comp_appLE] at h3
  exact h3

theorem finiteType_of_fromSpec_comp_eq {U : X.Opens} (hU : IsAffineOpen U) (f : X ⟶ Sp A) [LocallyOfFiniteType f] (st : A →+* Γ(X, U))
    (h : hU.fromSpec ≫ f = spm st) : st.FiniteType := by
  have h1 : LocallyOfFiniteType (hU.fromSpec ≫ f) := inferInstance
  rw [h] at h1
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 h1

def rho {R A₀ B : Type} [CommRing R] [CommRing A₀] [CommRing B] [Algebra R ℂ] [Algebra R A₀] (c : ℂ →+* B)
    (a : A₀ →+* B) (h : c.comp (algebraMap R ℂ) = a.comp (algebraMap R A₀)) : ℂ ⊗[R] A₀ →+* B :=
  letI : Algebra R B := (a.comp (algebraMap R A₀)).toAlgebra
  (Algebra.TensorProduct.productMap (S := B) (⟨c, fun r => congrFun (congrArg DFunLike.coe h) r⟩ : ℂ →ₐ[R] B)
    (⟨a, fun _ => rfl⟩ : A₀ →ₐ[R] B)).toRingHom

theorem rho_tmul {R A₀ B : Type} [CommRing R] [CommRing A₀] [CommRing B] [Algebra R ℂ] [Algebra R A₀] (c : ℂ →+* B)
    (a : A₀ →+* B) (h : c.comp (algebraMap R ℂ) = a.comp (algebraMap R A₀)) (x : ℂ) (y : A₀) :
    rho c a h (x ⊗ₜ y) = c x * a y := by
  simp [rho, Algebra.TensorProduct.productMap_apply_tmul]

theorem sig_eq {R A₀ B : Type} [CommRing R] [CommRing A₀] [CommRing B] [Algebra R ℂ] [Algebra R A₀] (c : ℂ →+* B)
    (a : A₀ →+* B) (h : c.comp (algebraMap R ℂ) = a.comp (algebraMap R A₀)) (ev : B →+* ℂ) (χ : A₀ →ₐ[R] ℂ)
    (h1 : ∀ x, ev (c x) = x) (h2 : ∀ y, ev (a y) = χ y) (s : ℂ ⊗[R] A₀) : sig χ s = ev (rho c a h s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [rho_tmul, map_mul, h1, h2]
    simp [sig]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
end CoverPointsLatticeBasis
end UniformisedCompactification
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS evalAt IsTangentBaseChange IsLieDifferentialOfUniformization)
open _root_.UnitaryShimuraModels.AbS
open MiddleDegreeVanishing
open UnitarySimilitudeShimura.RingValuedSectionValues (evalAt_comp evalAt_spec evR)
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace CoverPointsLatticeBasis
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem cover_point_comp_eq_level_point {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i i' : MiddleDegreeVanishing.SG.Lev D} {R : Type} [CommRing R]
    {s₀ : 𝓞 k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {S' : MiddleDegreeVanishing.SG.Sh i' s₀} {a : S'.X ⟶ S.X} (hk : MiddleDegreeVanishing.SG.HeckePointDescription S S' 1 a)
    (ψ : R →+* ℂ) (hi : Function.Injective ψ) {sC : 𝓞 k →+* ℂ} (hs : ψ.comp s₀ = sC) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D sC)
    (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i' ℂ) (ob : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (x : Sp ℂ ⟶ S'.X) (h1 : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i' p o') (h2 : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p ob)
    (h3 : x ≫ S'.c = S'.pt ψ o') : x ≫ a ≫ S.c = S.pt ψ ob := by
  subst hs
  exact hk.2 ℂ ψ p p o' ob x hi ((MiddleDegreeVanishing.SG.Done.relCalc k D ℂ _).1 p) h1 h2 h3

section
variable (u : UniformisationData₄ F) (a : u.ω.I)

abbrev ChartSections₂ : Type := Γ(u.S.X, u.ω.U a)
abbrev ComplexChartOpen : u.XC.Opens := (u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a
abbrev ComplexChartSections : Type := Γ(u.XC, ComplexChartOpen u a)
@[reducible] def chartSectionsAlgebra₂ : Algebra u.R (ChartSections₂ u a) := (u.o.str a).toAlgebra
attribute [local instance] chartSectionsAlgebra₂

def chartSectionsPullback₂ : ChartSections₂ u a →+* ComplexChartSections u a := ((u.b' ≫ u.p).appLE (u.ω.U a) (ComplexChartOpen u a) le_rfl).hom

theorem cmp_over : (u.b' ≫ u.p) ≫ u.S.f = u.gC ≫ specMapOfRingHom₂ (algebraMap u.R ℂ) := by
  rw [Category.assoc, u.hk.1]
  exact u.pb.w

theorem str_over : (u.ω.aff a).fromSpec ≫ u.S.f = specMapOfRingHom₂ (u.o.str a) := by
  show _ ≫ u.S.c ≫ u.S.π = _
  rw [← Category.assoc, u.o.hu a, u.S.pt_over]

theorem chartSectionsPullback_comp_algebraMap₂ : (glob u.gC (ComplexChartOpen u a)).comp (algebraMap u.R ℂ) = (chartSectionsPullback₂ u a).comp (algebraMap u.R (ChartSections₂ u a)) := by
  ext r
  show glob u.gC (ComplexChartOpen u a) (algebraMap u.R ℂ r) = chartSectionsPullback₂ u a (u.o.str a r)
  rw [← glob_comp, ← cmp_over, ← glob_aff (u.ω.aff a) u.S.f _ (str_over u a) r]
  exact (glob_pull _ _ _ r).symm

def chartSectionsBaseChangeMap : ℂ ⊗[u.R] ChartSections₂ u a →+* ComplexChartSections u a := rho (glob u.gC (ComplexChartOpen u a)) (chartSectionsPullback₂ u a) (chartSectionsPullback_comp_algebraMap₂ u a)

theorem pt_bd (pd : PhiData) (wd : PullbackValueWellDefined) (S : Finset (ℂ ⊗[u.R] ChartSections₂ u a)) (N : ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀ (χ : ChartSections₂ u a →ₐ[u.R] ℂ) (Y : AbS ℂ u.c.D.g) (gA : Y.A ⟶ (u.o.u a).X.A) (d' : Y.Lie)
      (b' : Module.Basis (Fin u.c.D.g) ℂ d'.V) Λ e (ℓ : d'.V ≃ₗ[ℂ] (Fin u.c.D.g → ℂ)), IsBC χ.toRingHom (u.o.u a).X Y gA →
      IsTangentBaseChange χ.toRingHom (u.o.d a) d' gA (u.o.f a) b' → UnitarySimilitudeShimura.Unif Y.f Y.L u.c.D.g Λ e → IsLieDifferentialOfUniformization d' Λ e ℓ →
      ∀ v ∈ Λ, v ≠ 0 → 1 ≤ C * (1 + ∑ s ∈ S, ‖sig χ s‖) ^ N * ‖(b'.map ℓ).equivFun v‖)
    (j : u.J) (bL : Module.Basis (Fin u.c.D.g × Fin 2) ℝ (InfinitePlace F → RankFourIndex → ℂ))
    (hbL : ∀ (Γ : Submodule ℤ (Fin u.c.D.g → ℂ)) (jR : (InfinitePlace F → RankFourIndex → ℂ) ≃ₗ[ℝ] (Fin u.c.D.g → ℂ)), UnitarySimilitudeShimura.IsLat Γ →
        (∀ z, jR (archimedeanEmbeddingVector₂ z) ∈ Γ ↔ z ∈ rationalAdelicLatticeSet u.c (u.x j)) → (∀ z ∈ Γ, ∃ z', jR (archimedeanEmbeddingVector₂ z') = z) →
        ∀ n : Fin u.c.D.g × Fin 2 → ℤ, ∃ y ∈ rationalAdelicLatticeSet u.c (u.x j), ∑ k, (n k : ℝ) • bL k = archimedeanEmbeddingVector₂ y)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : BdFor u.ε bL κ) (Z : Frame₃ F) (h : ⊤ ≤ u.π j Z ⁻¹ᵁ ComplexChartOpen u a) (hZ : IsNeg Z) :
    ‖u.phi a j Z‖ ≤ κ * (C * (1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsBaseChangeMap u a s)‖) ^ N) ^ u.c.D.g * petF Z := by
  classical
  obtain ⟨hπ, hf', p', o', hLv', hUn, hc'⟩ := u.spec j Z hZ
  obtain ⟨ob, hob⟩ := MiddleDegreeVanishing.SG.Done.entry u.c.k u.c.D ℂ u.c.sC u.i p'
  have hyc : u.pt j Z ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) ob := by
    have := cover_point_comp_eq_level_point u.hk (algebraMap u.R ℂ) u.injC u.comp p' o' ob _ hLv' hob hc'
    simpa [UniformisationData₄.pt, Category.assoc] using this
  have hyf : u.pt j Z ≫ u.S.f = specMapOfRingHom₂ (algebraMap u.R ℂ) := by
    show (u.π j Z ≫ u.b' ≫ u.p) ≫ u.S.f = _
    rw [Category.assoc, Category.assoc, u.hk.1, ← Category.assoc]
    exact hf'
  have htop : ⊤ ≤ u.pt j Z ⁻¹ᵁ u.ω.U a := fun x hx => h hx
  obtain ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    pd F u.c u.i u.R u.s₀ (algebraMap u.R ℂ) u.S u.ω u.o a (u.pt j Z) Z (u.x j) p' ob htop hyf hob hUn hyc
  let χ' : ChartSections₂ u a →ₐ[u.R] ℂ := { χ with commutes' := fun r => congrFun (congrArg DFunLike.coe h2) r }
  have hI : IsIso (Hom.m t) := h5.1
  have hBC : IsBC χ'.toRingHom (u.o.u a).X p'.X (Hom.m t ≫ g) := _root_.UnitaryShimuraModels.ReductionValuativeLifting.isBaseChange_iso_comp h3.1 t hI
  let b' : Module.Basis (Fin u.c.D.g) ℂ d.V := bs.map Dt.symm
  have hDb : ∀ r, (Dt : d.V →ₗ[ℂ] e₁.V) (b' r) = bs r := fun r => by simp [b']
  have hTan : IsTangentBaseChange χ'.toRingHom (u.o.d a) d (Hom.m t ≫ g) (u.o.f a) b' := by
    intro A _ _ J hJ c r
    have e2 := h12 A J hJ c (b' r)
    rw [hDb] at e2
    have e4 := congrArg Subtype.val e2
    rw [Hom.app_val] at e4
    rw [← Category.assoc, e4]
    exact h4 A J hJ c r
  have hbv := hb χ' p'.X (Hom.m t ≫ g) d b' Γ e ℓ hBC hTan h6 h11
  have hphi := PhiValueChangeOfFrame.phiAtValue_spec (wd F u a j Z hZ) χ v e₁ g bs p' t Γ e jR d ℓ Dt b' h1 h3 h4 h5 h6 h7 h10 h11 h12 hDb
  have hfac : ∀ x : Sp ℂ ⟶ u.S.X, x = specMapOfRingHom₂ χ ≫ (u.ω.aff a).fromSpec → ∀ (hx : ⊤ ≤ x ⁻¹ᵁ u.ω.U a) (y : ChartSections₂ u a),
      evalAt x _ hx y = χ y := by
    rintro x rfl hx y
    exact evalAt_spec (u.ω.aff a) χ hx y
  have hs : ∀ s, sig χ' s = evalAt _ _ h (chartSectionsBaseChangeMap u a s) := sig_eq _ _ _ (evR (u.π j Z) _ h) χ'
    (fun x => eval_glob _ _ _ h (RingHom.id ℂ) (by
      rw [hπ]
      show _ = Spec.map (CommRingCat.ofHom (RingHom.id ℂ))
      rw [show CommRingCat.ofHom (RingHom.id ℂ) = 𝟙 _ from rfl, Spec.map_id]) x)
    (fun y => by
      have := evalAt_comp (u.π j Z) (u.b' ≫ u.p) (le_refl (ComplexChartOpen u a)) h htop y
      exact this.symm.trans (hfac _ h1 htop y))
  set P : ℝ := 1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsBaseChangeMap u a s)‖ with hP
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hPn : 0 < C * P ^ N := mul_pos hC (pow_pos (by linarith) _)
  have hl : ∀ n : Fin u.c.D.g × Fin 2 → ℤ, n ≠ 0 →
      (C * P ^ N)⁻¹ ≤ ‖(b'.map ℓ).equivFun (jR (∑ k, (n k : ℝ) • bL k))‖ := by
    intro n hn
    obtain ⟨y, hy, hye⟩ := hbL Γ jR h6.lat h8 h9 n
    have hm : jR (∑ k, (n k : ℝ) • bL k) ∈ Γ := by
      rw [hye]
      exact (h8 y).2 hy
    have hne : jR (∑ k, (n k : ℝ) • bL k) ≠ 0 := fun e0 =>
      nonzero_comb bL hn (jR.map_eq_zero_iff.1 e0)
    have h0 := hbv _ hm hne
    simp only [hs] at h0
    exact (inv_le_iff_one_le_mul₀' hPn).2 h0
  have hfin := det_bd u.ε bL hκ0 hκ hZ jR h7 (b'.map ℓ) (inv_pos.2 hPn) hl
  simp only [Module.Basis.map_apply, inv_inv] at hfin
  change ‖phiAtValue u.c u.ε u.o a (u.pt j Z) Z (u.x j)‖ ≤ _
  rw [hphi]
  exact hfin
end
end CoverPointsLatticeBasis
end UniformisedCompactification
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS evalAt IsTangentBaseChange IsLieDifferentialOfUniformization)
open _root_.UnitaryShimuraModels.AbS
open MiddleDegreeVanishing
open UnitarySimilitudeShimura.RingValuedSectionValues (evR)
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
attribute [local instance] CoverPointsLatticeBasis.chartSectionsAlgebra₂
open CoverPointsLatticeBasis

theorem phiHb (pd : PhiData) (wd : PullbackValueWellDefined) : PhiHodgeBound := by
  intro F _ _ _ u a
  classical
  have hft : Algebra.FiniteType u.R (ChartSections₂ u a) := by
    have : LocallyOfFiniteType u.S.f := (_root_.UnitaryShimuraModels.HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (MiddleDegreeVanishing.SG.ModelQuasiProjectiveFiniteType.quasiProjective_structureMap u.S)).1
    exact finiteType_of_fromSpec_comp_eq (u.ω.aff a) u.S.f (u.o.str a) (str_over u a)
  obtain ⟨S, N, C, hC, hb⟩ := hbT (R := u.R) (A₀ := ChartSections₂ u a) u.c.D.g (u.o.u a).X (u.o.d a) (u.o.f a)
  choose bL hbL using fun j => exists_realBasis_int_comb_mem_lattice u.c (u.x j) u.ε
  choose κ hκ0 hκ using fun j => (phiBd (F := F)) u.c.D.g u.ε (bL j)
  refine ⟨1, S.image (chartSectionsBaseChangeMap u a), N * u.c.D.g,
    (∑ j, κ j) * C ^ u.c.D.g * (1 + (S.card : ℝ)) ^ (N * u.c.D.g), one_mem _, ?_⟩
  intro j Z h hZ
  have b := pt_bd u a pd wd S N C hC hb j (bL j) (hbL j) (hκ0 j) (hκ j) Z h hZ
  have e1 : evalAt _ _ h (1 : ComplexChartSections u a) = 1 := map_one (evR _ _ h)
  rw [e1, norm_one, one_pow, mul_one]
  set Q : ℝ := 1 + ∑ t ∈ S.image (chartSectionsBaseChangeMap u a), ‖evalAt _ _ h t‖ with hQ
  set P : ℝ := 1 + ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsBaseChangeMap u a s)‖ with hP
  have hQ0 : 0 ≤ ∑ t ∈ S.image (chartSectionsBaseChangeMap u a), ‖evalAt _ _ h t‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right hQ0
  have hP1 : 1 ≤ P := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hPQ : P ≤ (1 + (S.card : ℝ)) * Q := by
    have h1 : ∑ s ∈ S, ‖evalAt _ _ h (chartSectionsBaseChangeMap u a s)‖ ≤ ∑ _s ∈ S, Q := Finset.sum_le_sum fun s hs => by
      have := Finset.single_le_sum (f := fun t => ‖evalAt _ _ h t‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_image_of_mem (chartSectionsBaseChangeMap u a) hs)
      exact this.trans (by rw [hQ]; linarith)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    nlinarith
  have hκs : κ j ≤ ∑ j, κ j := Finset.single_le_sum (f := κ) (fun i _ => (hκ0 i).le) (Finset.mem_univ j)
  have hpet : 0 ≤ petF Z := (BlockDeterminant₂.peterssonFactor_pos₅ Z hZ).le
  have hC0 : 0 ≤ C ^ u.c.D.g := pow_nonneg hC.le _
  calc ‖u.phi a j Z‖ ≤ κ j * (C * P ^ N) ^ u.c.D.g * petF Z := b
    _ = κ j * C ^ u.c.D.g * P ^ (N * u.c.D.g) * petF Z := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ (∑ j, κ j) * C ^ u.c.D.g * ((1 + (S.card : ℝ)) * Q) ^ (N * u.c.D.g) * petF Z := by
      have h2 : P ^ (N * u.c.D.g) ≤ ((1 + (S.card : ℝ)) * Q) ^ (N * u.c.D.g) :=
        pow_le_pow_left₀ (by linarith) hPQ _
      have h3 : κ j * C ^ u.c.D.g ≤ (∑ j, κ j) * C ^ u.c.D.g := mul_le_mul_of_nonneg_right hκs hC0
      have h4 : 0 ≤ (∑ j, κ j) * C ^ u.c.D.g := mul_nonneg ((hκ0 j).le.trans hκs) hC0
      exact mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 (pow_nonneg (by linarith) _) h4) hpet
    _ = _ := by rw [mul_pow]; ring
end UniformisedCompactification
end
end
