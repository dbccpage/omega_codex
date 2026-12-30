import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.IwahoriVectors.FixedVectorExistence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaIwahoriVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.EigenfunctionalExtension GeneralLinearForms.Proofs₂.TorusLaurentExpansion

theorem fac {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (Φ : A →ₗ[ℂ] B) (L : A →ₗ[ℂ] ℂ) (h : ∀ m, Φ m = 0 → L m = 0) :
    ∃ ell : B →ₗ[ℂ] ℂ, ∀ m, ell (Φ m) = L m := by
  obtain ⟨s, hs⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict Φ)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ∘ₗ s)
  refine ⟨g, fun m => ?_⟩
  have e1 : g (Φ m) = L (s (Φ.rangeRestrict m)) := DFunLike.congr_fun hg (Φ.rangeRestrict m)
  have e2 : Φ (s (Φ.rangeRestrict m)) = Φ m := congrArg Subtype.val (DFunLike.congr_fun hs (Φ.rangeRestrict m))
  have := h (s (Φ.rangeRestrict m) - m) (by rw [map_sub, e2, sub_self])
  rw [map_sub, sub_eq_zero] at this
  rw [e1, this]

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

def UoL (v : Pl k) (n : ℕ) (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) : Module.End ℂ (G k n → ℂ) :=
  ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, LocalRightTranslation₃ v (uni (lf v b) * blockScalarDiagonal i ϖ)

theorem fin_b (v : Pl k) (n i : ℕ) : Finite (Blk n i → 𝓞 k ⧸ v.asIdeal) := by
  have : Finite (𝓞 k ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  infer_instance

theorem map_uOperatorLinear_eq_finsum (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (X : Type) [AddCommMonoid X] (A : (G k n → ℂ) →+ X) (F : G k n → ℂ) :
    A (UoL v n ϖ i F) = ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, A (LocalRightTranslation₃ v (uni (lf v b) * blockScalarDiagonal i ϖ) F) := by
  have := fin_b v n i
  let _ := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
  rw [UoL, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]

theorem uOperatorLinear_apply (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (F : G k n → ℂ) : UoL v n ϖ i F = IwahoriHeckeOperator₆ v ϖ i F := funext fun g =>
  map_uOperatorLinear_eq_finsum ϖ i ℂ (Pi.evalAddMonoidHom _ g) F

theorem RL_RL_eq_RL_mul (x y : GL (Fin n) (v.adicCompletion k)) (φ : G k n → ℂ) : LocalRightTranslation₃ v y (LocalRightTranslation₃ v x φ) = LocalRightTranslation₃ v (y * x) φ := funext fun g => by
  simp only [RL_apply_eq_mul_jFin, map_mul, mul_assoc]

def LocalTranslateSpan₃ (v : Pl k) (φ : G k n → ℂ) : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ (Set.range fun x => LocalRightTranslation₃ v x φ)

theorem uOperator_mem_localTranslateSpan (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (φ : G k n → ℂ) {ψ : G k n → ℂ} (hψ : ψ ∈ LocalTranslateSpan₃ v φ) : UoL v n ϖ i ψ ∈ LocalTranslateSpan₃ v φ := by
  have : (LocalTranslateSpan₃ v φ).map (UoL v n ϖ i) ≤ LocalTranslateSpan₃ v φ := by
    rw [LocalTranslateSpan₃, Submodule.map_span_le]
    rintro _ ⟨x, rfl⟩
    have := fin_b v n i
    let _ := Fintype.ofFinite (Blk n i → 𝓞 k ⧸ v.asIdeal)
    rw [UoL, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun b _ => Submodule.subset_span ⟨_, (RL_RL_eq_RL_mul _ _ _).symm⟩
  exact this (Submodule.mem_map_of_mem hψ)

theorem ell_uOperator_eq_mul (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (φ : G k n → ℂ) {F : GL (Fin n) (v.adicCompletion k) → ℂ} (ell : (G k n → ℂ) →ₗ[ℂ] ℂ) (hl : ∀ x, ell (LocalRightTranslation₃ v x φ) = F x)
    (lam : ℂ) (h : ∀ g, ∑ᶠ b : Blk n i → 𝓞 k ⧸ v.asIdeal, F (uni (lf v b) * blockScalarDiagonal i ϖ * g) = lam * F g) {ψ : G k n → ℂ} (hψ : ψ ∈ LocalTranslateSpan₃ v φ) :
    ell (UoL v n ϖ i ψ) = lam * ell ψ := by
  have : Set.EqOn (ell ∘ₗ UoL v n ϖ i) ((lam • ell : (G k n → ℂ) →ₗ[ℂ] ℂ)) (Set.range fun x => LocalRightTranslation₃ v x φ) := by
    rintro _ ⟨x, rfl⟩
    show ell (UoL v n ϖ i (LocalRightTranslation₃ v x φ)) = lam * ell (LocalRightTranslation₃ v x φ)
    rw [hl, ← h]
    refine (map_uOperatorLinear_eq_finsum ϖ i ℂ ell.toAddMonoidHom _).trans ?_
    exact finsum_congr fun b => by
      show ell (LocalRightTranslation₃ v _ (LocalRightTranslation₃ v x φ)) = _
      rw [RL_RL_eq_RL_mul, hl]
  exact LinearMap.eqOn_span this hψ

def IwahoriFixedSubmodule (v : Pl k) (n : ℕ) : Submodule ℂ (G k n → ℂ) where
  carrier := {F | IsIwahoriFixed v F}
  add_mem' := fun {a b} ha hb x hx hx' y => by simp only [Pi.add_apply, ha x hx hx' y, hb x hx hx' y]
  zero_mem' := fun _ _ _ _ => rfl
  smul_mem' := fun c a ha x hx hx' y => by simp only [Pi.smul_apply, ha x hx hx' y]

theorem VV_le_span (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) : LocalTranslateSpan₃ v φ ≤ spn {v} φ :=
  Submodule.span_mono (by
    rintro _ ⟨x, rfl⟩
    exact ⟨finitePlaceEmbedding v x, ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩, rfl⟩)

theorem exists_eq_act_of_mem_VV (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) {ψ : G k n → ℂ} (hψ : ψ ∈ LocalTranslateSpan₃ v φ) : ∃ μ : G k n →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces {v} y) ∧ ψ = act μ φ := by
  obtain ⟨m, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hψ
  refine ⟨m.mapDomain (finitePlaceEmbedding v), fun y hy => ?_, funext fun g => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact ⟨(C.jF v x).1, fun w hw => (C.jF v x).2.2 w (by simpa using hw)⟩
  · rw [act, Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum, Finset.sum_apply]
    rfl

theorem E_fin [TrivialFieldCondition k] [AdeleTopologyProperties k] (hadm : WhittakerRays.LevelVectorsFiniteDimensional) (hlevj : LocalZetaFunction.LevelIffLocalLevel) (Bs : AdeleComponentProperties k) (hcm : St_cmp) {f : Form k} {φ : G k f.n → ℂ} (hφ : InCuspidalClass f φ)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : ‖ϖ.val‖ < 1) : FiniteDimensional ℂ (LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n : Submodule ℂ (G k f.n → ℂ)) := by
  obtain ⟨M, hM⟩ := exists_idele_eq_at_place (hcm k 1) ϖ
  have := hadm k f φ {v} M hφ
  have le : LocalTranslateSpan₃ v φ ⊓ IwahoriFixedSubmodule v f.n ≤ Submodule.span ℂ {ψ | ψ ∈ spn {v} φ ∧ Lev (({v} : Finset (Pl k)) : Set (Pl k)) M ψ} := fun ψ hψ => by
    refine Submodule.subset_span ⟨VV_le_span (hcm k f.n) φ hψ.1, ?_⟩
    rw [Finset.coe_singleton, hlevj]
    exact fun κ hκ g => hψ.2 κ hκ.1 (mem_iwahori_of_mem_congruence Bs (hM ▸ hϖ) hκ).2 g
  exact Submodule.finiteDimensional_of_le le

end GeneralLinearForms.Proofs₂.GammaIwahoriVectors
