import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.KFiniteVectors.HarishChandraModule
section
open NumberField Matrix Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.FiniteVectorLocalAveraging
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tv (v : Pl K) : Representation ℂ (GLv (Fin n) v) (GK K n → ℂ) := (AutomorphicComparison.rtR (GK K n) ℂ).comp (finitePlaceEmbeddingGL v)
theorem localRightTranslate_apply (v : Pl K) (h : GLv (Fin n) v) (f : GK K n → ℂ) : tv v h f = rt (finitePlaceEmbeddingGL v h) f := rfl
def st {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V) (y : V) : Subgroup H where
  carrier := {h | τ h y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show τ (a * b) y = y
    rw [map_mul, Module.End.mul_apply, show τ b y = y from hb, show τ a y = y from ha]
  inv_mem' := fun {a} ha => by
    show τ a⁻¹ y = y
    conv_lhs => rw [← show τ a y = y from ha]
    rw [← Module.End.mul_apply, ← map_mul]; simp
theorem coset {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ H V) (Kc U : Subgroup H)
    (hf : Finite (Kc ⧸ U.subgroupOf Kc)) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (t : ι → H), (∀ i, t i ∈ Kc) ∧
      ∀ y, (∀ u ∈ U, τ u y = y) → ∀ k ∈ Kc, τ k (∑ i, τ (t i) y) = ∑ i, τ (t i) y := by
  have := Fintype.ofFinite (Kc ⧸ U.subgroupOf Kc)
  refine ⟨Kc ⧸ U.subgroupOf Kc, inferInstance, ⟨QuotientGroup.mk 1⟩, fun c => (c.out : Kc).1, fun c => c.out.2, fun y hy k hk => ?_⟩
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : Kc)) _ _ fun c => ?_
  have : ((⟨k, hk⟩ : Kc) * c.out)⁻¹ * ((⟨k, hk⟩ : Kc) • c).out ∈ U.subgroupOf Kc := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out]
  have h2 := hy _ (Subgroup.mem_subgroupOf.1 this)
  have e : ((((⟨k, hk⟩ : Kc) • c).out : Kc) : H) = (((⟨k, hk⟩ : Kc) * c.out : Kc) : H) *
      ((((⟨k, hk⟩ : Kc) * c.out)⁻¹ * ((⟨k, hk⟩ : Kc) • c).out : Kc) : H) := by
    rw [← Subgroup.coe_mul, mul_inv_cancel_left]
  show τ k (τ (c.out : Kc).1 y) = τ ((((⟨k, hk⟩ : Kc) • c).out : Kc) : H) y
  rw [e, map_mul, Module.End.mul_apply, h2, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
theorem fin_quot {v : Pl K} {U : Subgroup (GLv (Fin n) v)} (hU : IsOpen (U : Set (GLv (Fin n) v))) :
    Finite (IntegralGLSubgroup v (Fin n) ⧸ U.subgroupOf (IntegralGLSubgroup v (Fin n))) := by
  have := isCompact_iff_compactSpace.1 (SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin n))
  exact Subgroup.quotient_finite_of_isOpen _ (hU.preimage continuous_subtype_val)
def IsLocalComponentMap (π : Cusp K (Fin n)) (v : Pl K) (j : (π.loc v).Y →ₗ[ℂ] (GK K n → ℂ)) : Prop :=
  (∀ y, j y ∈ π.fin) ∧ ∀ g y, j ((π.loc v).π g y) = tv v g (j y)
def FixedVectorGeneratedPart (π : Cusp K (Fin n)) (v : Pl K) (U : Subgroup (GLv (Fin n) v)) : Submodule ℂ (GK K n → ℂ) :=
  Submodule.span ℂ {φ | ∃ j y, IsLocalComponentMap π v j ∧ (∀ u ∈ U, (π.loc v).π u y = y) ∧ φ = j y}
theorem AL_antitone {π : Cusp K (Fin n)} {v : Pl K} {U U' : Subgroup (GLv (Fin n) v)} (h : U' ≤ U) : FixedVectorGeneratedPart π v U ≤ FixedVectorGeneratedPart π v U' :=
  Submodule.span_mono fun _ ⟨j, y, a, b, c⟩ => ⟨j, y, a, fun u hu => b u (h hu), c⟩
theorem fin_lev (π : Cusp K (Fin n)) (v : Pl K) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) :
    ∃ U : Subgroup (GLv (Fin n) v), IsOpen (U : Set (GLv (Fin n) v)) ∧ U ≤ IntegralGLSubgroup v (Fin n) ∧ ψ ∈ FixedVectorGeneratedPart π v U := by
  obtain ⟨ρ, a, -, b⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
  have L := LocalHarmonicAnalysis.locAll.1 K n π v
  refine Submodule.span_induction (p := fun ψ _ => ∃ U : Subgroup (GLv (Fin n) v), IsOpen (U : Set (GLv (Fin n) v)) ∧
    U ≤ IntegralGLSubgroup v (Fin n) ∧ ψ ∈ FixedVectorGeneratedPart π v U) ?_ ?_ ?_ ?_ (b h)
  · rintro _ ⟨j, c1, c2, y, rfl⟩
    by_cases j0 : j = 0
    · exact ⟨IntegralGLSubgroup v _, SymplecticTransfer.integralGLSubgroup_open, le_rfl, by rw [j0]; exact zero_mem _⟩
    obtain ⟨e, he⟩ := L.2.2.1 ρ ⟨a, j, j0, fun y => (c1 y).1, c2⟩
    refine ⟨st (π.loc v).π (e y) ⊓ IntegralGLSubgroup v _, (L.2.1.1 (e y)).inter SymplecticTransfer.integralGLSubgroup_open, inf_le_right,
      Submodule.subset_span ⟨j ∘ₗ e.symm.toLinearMap, e y, ⟨fun y => c1 _, fun g y => ?_⟩, fun u hu => hu.1, by simp⟩⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    show j (e.symm ((π.loc v).π g (e y))) = tv v g (j (e.symm (e y)))
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]
    exact c2 g y
  · exact ⟨IntegralGLSubgroup v _, SymplecticTransfer.integralGLSubgroup_open, le_rfl, zero_mem _⟩
  · rintro _ _ _ _ ⟨U, a1, a2, a3⟩ ⟨U', b1, b2, b3⟩
    exact ⟨U ⊓ U', a1.inter b1, inf_le_left.trans a2, add_mem (AL_antitone inf_le_left a3) (AL_antitone inf_le_right b3)⟩
  · rintro c _ _ ⟨U, a1, a2, a3⟩
    exact ⟨U, a1, a2, Submodule.smul_mem _ c a3⟩
theorem mem_fin_of_mem_AL {π : Cusp K (Fin n)} {v : Pl K} {U} {φ} (h : φ ∈ FixedVectorGeneratedPart π v U) : φ ∈ π.fin := by
  refine KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 (Submodule.span_le.2 ?_ h)
  rintro _ ⟨j, y, a, -, rfl⟩
  exact KFiniteVectors.HarishChandraIrreducibility.mem_FS.2 (a.1 y)
theorem tv_eq_self_of_mem_AL {π : Cusp K (Fin n)} {v : Pl K} {U} {φ} (h : φ ∈ FixedVectorGeneratedPart π v U) {u} (hu : u ∈ U) : tv v u φ = φ := by
  refine LinearMap.eqOn_span' (f := tv v u) (g := LinearMap.id) ?_ h
  rintro _ ⟨j, y, a, b, rfl⟩
  rw [← a.2, b u hu]; rfl
theorem tv_mem_fin {π : Cusp K (Fin n)} (v : Pl K) (g) {ψ} (h : ψ ∈ π.fin) : tv v g ψ ∈ π.fin := by
  obtain ⟨U, -, -, m⟩ := fin_lev π v h
  refine KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 ((Submodule.span_le (p := (KFiniteVectors.HarishChandraIrreducibility.CuspFiniteVectorSpan π).comap (tv v g))).2 ?_ m)
  rintro _ ⟨j, y, a, -, rfl⟩
  show tv v g (j y) ∈ KFiniteVectors.HarishChandraIrreducibility.CuspFiniteVectorSpan π
  rw [← a.2]
  exact KFiniteVectors.HarishChandraIrreducibility.mem_FS.2 (a.1 _)
end RamanujanSelberg.FiniteVectorLocalAveraging
end
end
section
open NumberField Matrix Set
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.FiniteVectorLocalAveraging
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def IsFixedByIntegralGL (v : Pl K) (ψ : GK K n → ℂ) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin n), tv v k ψ = ψ
theorem adj {H : Type} [Group H] [TopologicalSpace H] (E : SymplecticTransfer.URep H) (g : H) (a b : E.E) :
    ⟪E.ρ g⁻¹ a, b⟫_ℂ = ⟪a, E.ρ g b⟫_ℂ := by
  have e : E.ρ g (E.ρ g⁻¹ a) = a := by
    have := congrArg (fun f => f a) (map_mul E.ρ g g⁻¹)
    simpa using this.symm
  rw [← (E.ρ g).inner_map_map, e]
theorem step (π : Cusp K (Fin n)) (v : Pl K) (hs : (π.loc v).Sph) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) (h0 : ψ ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → GLv (Fin n) v), (∑ i, tv v (t i) ψ) ≠ 0 ∧ IsFixedByIntegralGL v (∑ i, tv v (t i) ψ) := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective π.1.subtype (Submodule.ker_subtype _)
  let I : (GK K n → ℂ) →ₗ[ℂ] D.E.E := D.i ∘ₗ r
  have hI : ∀ φ (m : φ ∈ π.1), I φ = D.i ⟨φ, m⟩ := fun φ m => congrArg D.i (LinearMap.congr_fun hr ⟨φ, m⟩)
  have hI0 : ∀ φ ∈ π.1, φ ≠ 0 → I φ ≠ 0 := fun φ m n0 e => by
    rw [hI φ m] at e
    exact n0 (congrArg Subtype.val (D.inj (e.trans (map_zero D.i).symm)))
  have hIg : ∀ g, ∀ φ ∈ π.1, I (rt g φ) = Complex.exp (D.s * AutomorphicRepresentationsGL.tG g) • D.E.ρ g (I φ) := fun g φ m => by
    rw [hI _ (π.rinv g _ m), hI _ m]
    exact D.eqv g ⟨φ, m⟩
  have hIk : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ φ ∈ π.1, I (tv v k φ) = D.E.ρ (finitePlaceEmbeddingGL v k) (I φ) := fun k hk φ m => by
    rw [localRightTranslate_apply, hIg _ _ m, LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)]; simp
  let l : (GK K n → ℂ) →ₗ[ℂ] ℂ := (innerₛₗ ℂ (I ψ)) ∘ₗ I
  have hl : ∀ φ, l φ = ⟪I ψ, I φ⟫_ℂ := fun φ => rfl
  have l0 : l ψ ≠ 0 := by
    rw [hl]; exact inner_self_ne_zero.2 (hI0 ψ h.1 h0)
  obtain ⟨U0, -, -, m0⟩ := fin_lev π v h
  obtain ⟨j, y, hj, hy⟩ : ∃ j y, IsLocalComponentMap π v j ∧ l (j y) ≠ 0 := by
    by_contra! c
    refine l0 ((Submodule.span_le (p := LinearMap.ker l)).2 ?_ m0)
    rintro _ ⟨j, y, a, -, rfl⟩
    exact c j y a
  obtain ⟨y0, y00, fy⟩ := hs
  have irr := (LocalHarmonicAnalysis.locAll.1 K n π v).1.1.2
  let W : Submodule ℂ (π.loc v).Y := Submodule.span ℂ (range fun g => (π.loc v).π g y0)
  have hW : W = ⊤ := by
    refine (irr.2 W fun g ξ hξ => (Submodule.span_le (p := W.comap ((π.loc v).π g))).2 ?_ hξ).resolve_left fun e => ?_
    · rintro _ ⟨x, rfl⟩
      refine Submodule.subset_span ⟨g * x, ?_⟩
      simp
    · have : y0 ∈ W := Submodule.subset_span ⟨1, by simp⟩
      rw [e] at this
      exact y00 ((Submodule.mem_bot ℂ).1 this)
  obtain ⟨g, hg⟩ : ∃ g, l (j ((π.loc v).π g y0)) ≠ 0 := by
    by_contra! c
    refine hy ((Submodule.span_le (p := LinearMap.ker (l ∘ₗ j))).2 ?_ (hW ▸ Submodule.mem_top : y ∈ W))
    rintro _ ⟨x, rfl⟩
    exact c x
  have hx := hj.1 y0
  have fx : IsFixedByIntegralGL v (j y0) := fun k hk => by rw [← hj.2, fy k hk]
  rw [hj.2] at hg
  have m1 := tv_mem_fin v g⁻¹ h
  have e1 : ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ ≠ 0 := by
    have a1 := hIg (finitePlaceEmbeddingGL v g⁻¹) ψ h.1
    have a2 := hIg (finitePlaceEmbeddingGL v g) _ hx.1
    rw [hl, localRightTranslate_apply, a2, inner_smul_right] at hg
    rw [localRightTranslate_apply, a1, inner_smul_left, map_inv, adj]
    refine mul_ne_zero ?_ (right_ne_zero_of_mul hg)
    simp [Complex.exp_ne_zero]
  obtain ⟨U, Uo, Uk, mU⟩ := fin_lev π v m1
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (tv (n := n) v) (IntegralGLSubgroup v (Fin n)) U (fin_quot Uo)
  have hs1 : ∀ i, ⟪I (tv v (t i) (tv v g⁻¹ ψ)), I (j y0)⟫_ℂ = ⟪I (tv v g⁻¹ ψ), I (j y0)⟫_ℂ := fun i => by
    have := congrArg I (fx _ (tK i))
    rw [hIk _ (tK i) _ hx.1] at this
    rw [hIk _ (tK i) _ m1.1]
    conv_lhs => rw [← this]
    rw [LinearIsometryEquiv.inner_map_map]
  refine ⟨ι, inferInstance, fun i => t i * g⁻¹, fun e => ?_, fun k hk => ?_⟩
  · simp only [map_mul, Module.End.mul_apply] at e
    have := congrArg (fun f => ⟪I f, I (j y0)⟫_ℂ) e
    simp only [map_sum, sum_inner, hs1, Finset.sum_const, map_zero, inner_zero_left] at this
    rw [← Nat.cast_smul_eq_nsmul ℂ] at this
    exact (smul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_univ.trans_ne Fintype.card_ne_zero)) e1) this
  · simp only [map_mul, Module.End.mul_apply]
    exact ht _ (fun u hu => tv_eq_self_of_mem_AL mU hu) k hk
end RamanujanSelberg.FiniteVectorLocalAveraging
end
end
section
open NumberField Matrix Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace FiniteVectorLocalAveraging
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt IntegralGLSubgroup)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem finitePlaceInclusion_comm_of_ne {v w : Pl K} (h : w ≠ v) (a : GLv (Fin n) w) (b : GLv (Fin n) v) : finitePlaceEmbeddingGL w a * finitePlaceEmbeddingGL v b = finitePlaceEmbeddingGL v b * finitePlaceEmbeddingGL w a := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.adelicGL_ext₃ (by simp [finitePlaceEmbeddingGL]) fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = v
  · subst e
    rw [LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne h.symm, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, one_mul, mul_one]
  · rw [LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_one_of_ne e, one_mul, mul_one]
theorem localRightTranslate_comm_of_ne {v w : Pl K} (h : w ≠ v) (a : GLv (Fin n) w) (b : GLv (Fin n) v) (f : GK K n → ℂ) :
    tv w a (tv v b f) = tv v b (tv w a f) := by
  funext g
  show f (g * finitePlaceEmbeddingGL w a * finitePlaceEmbeddingGL v b) = f (g * finitePlaceEmbeddingGL v b * finitePlaceEmbeddingGL w a)
  rw [mul_assoc, finitePlaceInclusion_comm_of_ne h, mul_assoc]
theorem Fx_sum_tv_of_ne {v w : Pl K} (h : w ≠ v) {ι : Type} [Fintype ι] (t : ι → GLv (Fin n) v) {ψ : GK K n → ℂ} (f : IsFixedByIntegralGL w ψ) :
    IsFixedByIntegralGL w (∑ i, tv v (t i) ψ) := fun k hk => by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [localRightTranslate_comm_of_ne h, f k hk]
theorem fin_sum {π : Cusp K (Fin n)} (v : Pl K) {ι : Type} [Fintype ι] (t : ι → GLv (Fin n) v) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) :
    (∑ i, tv v (t i) ψ) ∈ π.fin :=
  KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 (Submodule.sum_mem _ fun i _ => KFiniteVectors.HarishChandraIrreducibility.mem_FS.2 (tv_mem_fin v _ h))
theorem ev_fix (π : Cusp K (Fin n)) {ψ : GK K n → ℂ} (h : ψ ∈ π.fin) : ∀ᶠ v : Pl K in Filter.cofinite, IsFixedByIntegralGL v ψ := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨ψ, h.1⟩) h
  filter_upwards [LocalHarmonicAnalysis.NumberFieldFlath.ev_J Jo] with v hv k hk
  funext g
  exact hJ _ (hv k hk) g
theorem heckeFix (π : Cusp K (Fin n)) (v : Pl K) {Q : Type} (O : Finset Q) (p : Q → GLv (Fin n) v) (c : ℂ)
    (hO : ∀ y, (∀ k ∈ IntegralGLSubgroup v (Fin n), (π.loc v).π k y = y) → ∑ h ∈ O, (π.loc v).π (p h) y = c • y)
    {ψ : GK K n → ℂ} (m : ψ ∈ π.fin) (f : IsFixedByIntegralGL v ψ) : ∑ h ∈ O, tv v (p h) ψ = c • ψ := by
  obtain ⟨U, Uo, Uk, mU⟩ := fin_lev π v m
  obtain ⟨ι, _, _, t, tK, ht⟩ := coset (π.loc v).π (IntegralGLSubgroup v (Fin n)) U (fin_quot Uo)
  let e : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) := ∑ i, tv v (t i)
  let L : (GK K n → ℂ) →ₗ[ℂ] (GK K n → ℂ) := ∑ h ∈ O, tv v (p h)
  have k : ∀ φ ∈ FixedVectorGeneratedPart π v U, L (e φ) = c • e φ := fun φ hφ => by
    refine LinearMap.eqOn_span' (f := L ∘ₗ e) (g := c • e) ?_ hφ
    rintro _ ⟨j, y, a, b, rfl⟩
    have e1 : e (j y) = j (∑ i, (π.loc v).π (t i) y) := by
      simp only [e, LinearMap.sum_apply, map_sum, a.2]
    have e2 : ∀ z, L (j z) = j (∑ h ∈ O, (π.loc v).π (p h) z) := fun z => by
      simp only [L, LinearMap.sum_apply, map_sum, a.2]
    show L (e (j y)) = c • e (j y)
    rw [e1, e2, hO _ (ht y b), map_smul]
  have e0 : e ψ = (Fintype.card ι : ℂ) • ψ := by
    simp only [e, LinearMap.sum_apply, f _ (tK _), Finset.sum_const, Nat.cast_smul_eq_nsmul, Finset.card_univ]
  have k0 := k ψ mU
  rw [e0, map_smul] at k0
  have c0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [smul_comm] at k0
  have := smul_right_injective (GK K n → ℂ) c0 k0
  simpa [L, LinearMap.sum_apply] using this
end FiniteVectorLocalAveraging
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open FiniteVectorLocalAveraging
theorem upV : UpV := fun K _ _ n π => by
  classical
  obtain ⟨ψ0, h0, n0⟩ := (LocalHarmonicAnalysis.flathAll K n π).ne
  have F := ev_fix π h0
  let B := (Filter.eventually_cofinite.1 F).toFinset
  have key : ∀ S : Finset (AdelicSymplecticBasics.Pl K), ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ (∀ v, v ∉ B → IsFixedByIntegralGL v ψ) ∧ ∀ v ∈ S, (π.loc v).Sph → IsFixedByIntegralGL v ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨ψ0, h0, n0, fun v hv => ?_, by simp⟩
      by_contra c
      exact hv ((Filter.eventually_cofinite.1 F).mem_toFinset.2 c)
    | insert a S ha ih =>
      obtain ⟨ψ, m, n1, f1, f2⟩ := ih
      by_cases sp : (π.loc a).Sph
      · obtain ⟨ι, _, t, e0, e1⟩ := step π a sp m n1
        refine ⟨_, fin_sum a t m, e0, fun v hv => ?_, fun v hv s => ?_⟩
        · by_cases e : v = a
          · exact e ▸ e1
          · exact Fx_sum_tv_of_ne e t (f1 v hv)
        · by_cases e : v = a
          · exact e ▸ e1
          · exact Fx_sum_tv_of_ne e t (f2 v ((Finset.mem_insert.1 hv).resolve_left e) s)
      · refine ⟨ψ, m, n1, f1, fun v hv s => ?_⟩
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact absurd s sp
        · exact f2 v hv s
  obtain ⟨ψ, m, n1, f1, f2⟩ := key B
  refine ⟨ψ, m, n1, fun v s => ?_⟩
  by_cases hv : v ∈ B
  · exact f2 v hv s
  · exact f1 v hv
theorem upH : UpH := fun hk su K _ _ n π v α hα ψ m f ϖ hϖ i hi g => by
  obtain ⟨e1, -, -, h⟩ := hk K n v
  obtain ⟨ho, hy⟩ := h ϖ hϖ i hi
  rw [finsum_mem_eq_finite_toFinset_sum _ ho]
  have := FiniteVectorLocalAveraging.heckeFix π v ho.toFinset (fun h : GL (Fin n) (AdelicSymplecticBasics.Fv K v) ⧸ KO v n => h.out) _ (fun y hy' => by
    rw [← finsum_mem_eq_finite_toFinset_sum (fun h : _ ⧸ KO v n => (π.loc v).π h.out y) ho]
    exact hy _ α y hα fun k hk' => hy' k (e1 ▸ hk')) m f
  have := congrFun this g
  simpa [LinearMap.sum_apply, localRightTranslate_apply, SymplecticTransfer.rt, mul_assoc] using this
end RamanujanSelberg
end
end
