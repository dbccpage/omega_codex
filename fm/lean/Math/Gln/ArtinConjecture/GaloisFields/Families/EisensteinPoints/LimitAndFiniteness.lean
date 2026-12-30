import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.Statements
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EisensteinLimitFiniteness
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

lemma tendsto_of_isIwasawaUltralimit₂ {O G K : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [NormedField K]
    [IsUltrametricDist K] (p : ℕ) (f : ArtinSoluble.Iwasawa O G →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hp : ‖(p : K)‖ < 1)
    (hc : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖f x‖ ≤ ‖(p : K)‖ ^ k)
    {x : ℕ → ArtinSoluble.Iwasawa O G} {y : ArtinSoluble.Iwasawa O G} (hy : IsIwasawaUltralimit p x y) :
    Tendsto (fun m => f (x m)) NatHyperfilter₂ (𝓝 (f y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hp
  obtain ⟨U, hU⟩ := hc k
  filter_upwards [hy U k] with m hm
  rw [Ideal.mem_span_singleton'] at hm
  obtain ⟨z, hz⟩ := hm
  obtain ⟨w, rfl⟩ := ArtinSoluble.Iwasawa.proj_surjective U z
  have h := hU (x m - y - w * (p : ArtinSoluble.Iwasawa O G) ^ k) (by
    rw [map_sub, map_mul, map_pow, map_natCast, hz, sub_self])
  have e : f (x m) - f y = f (x m - y - w * (p : ArtinSoluble.Iwasawa O G) ^ k) + f w * (p : K) ^ k := by
    simp only [map_sub, map_mul, map_pow, map_natCast]; ring
  rw [dist_eq_norm, e]
  refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h ?_)) hk
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hf w)

variable {B : Base} {D : Datum B} {c : Coef B}

lemma norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends, Padic.norm_p]

lemma norm_p_lt : ‖(B.p : Ql B.p)‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : B.p.Prime).one_lt)

def coef {n : ℕ} (s : LevelWeightDiamondAlgebra D c n) (d : DiamondGroupModPow D n) : WeightIwasawaAlgebra D c :=
  (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s).coeff d

instance fin_Dn (n : ℕ) : Finite (DiamondGroupModPow D n) := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero⟩
  infer_instance

lemma Sn_eq_sum_coef_mul_of {n : ℕ} [Fintype (DiamondGroupModPow D n)] (s : LevelWeightDiamondAlgebra D c n) :
    s = ∑ d, algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (coef s d) * LevelWeightDiamondAlgebra.of D c d := by
  show (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s) = ∑ d,
    algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) ((show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from s).coeff d) *
      MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
  refine MonoidAlgebra.coeff_injective ?_
  ext e
  simp

lemma isFiniteZpModule_Wg {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
  have : T2Space (WeightGroup D) := e.toHomeomorph.symm.t2Space
  exact ArtinSoluble.IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) e.symm.surjective

lemma exists_lim (ha : WeightRingProperties) (n : ℕ) (s : ℕ → LevelWeightDiamondAlgebra D c n) : ∃ s0 : LevelWeightDiamondAlgebra D c n,
    ∀ (χ : Arith D) (f : LevelWeightDiamondAlgebra D c n →+* Ql B.p), IsOfFinOrder χ.μ → EvS χ n f →
      Tendsto (fun m => f (s m)) NatHyperfilter₂ (𝓝 (f s0)) := by
  obtain ⟨⟨m, ⟨e⟩⟩, -, -, -, -, -, hlim⟩ := ha B D c
  have := isFiniteZpModule_Wg e
  have := Fintype.ofFinite (DiamondGroupModPow D n)
  choose y hy using fun d : DiamondGroupModPow D n => (hlim (WeightGroup D) fun k => coef (s k) d).exists
  refine ⟨∑ d, algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (y d) * LevelWeightDiamondAlgebra.of D c d, fun χ f hμ hf => ?_⟩
  have h1 : ∀ d, Tendsto (fun k => f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) (coef (s k) d)) NatHyperfilter₂
      (𝓝 (f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) (y d))) := fun d =>
    tendsto_of_isIwasawaUltralimit₂ B.p _ (ArtinGaloisProofs.F8E_7a.ext_le hf.1 hμ) norm_p_lt
      (fun k => by rw [norm_p]; exact hf.1.2.2 k) (hy d)
  have e1 : (fun k => f (s k)) = fun k => ∑ d : DiamondGroupModPow D n,
      f.comp (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) (coef (s k) d) * f (LevelWeightDiamondAlgebra.of D c d) := by
    funext k
    conv_lhs => rw [Sn_eq_sum_coef_mul_of (s k), map_sum]
    simp [map_mul]
  rw [e1, map_sum]
  simp only [map_mul]
  exact tendsto_finsetSum _ fun d _ => (h1 d).mul_const _

theorem _root_.ArtinGalois.Fam.F8E_7c.universalLevelPointsIntegralAndLimits_holds : ArtinGalois.Fam.F8E_7c.UniversalLevelPointsIntegralAndLimits := by
  unfold ArtinGalois.Fam.F8E_7c.UniversalLevelPointsIntegralAndLimits
  intro _ ho ha B D c n
  exact ⟨fun χ f hμ hf s => ArtinGaloisProofs.F8E_7a.norm_levelEvaluation_le_one hf hμ s, exists_lim ha n⟩

section chainHomotopic_sq_pow_smul
variable {rk : ℕ → ℕ} {R : Type} [CommRing R] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R}
  {t t' t'' u u' x : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}

lemma h_refl (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : ChainHomotopic d t t :=
  ⟨0, by simp, fun i => by simp⟩

lemma h_symm (h : ChainHomotopic d t t') : ChainHomotopic d t' t := by
  obtain ⟨a, h0, h1⟩ := h
  refine ⟨-a, ?_, fun i => ?_⟩
  · rw [Pi.neg_apply, Matrix.neg_mul, ← h0, neg_sub]
  · rw [Pi.neg_apply, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← h1, neg_sub]

lemma h_add (h : ChainHomotopic d t t') (h' : ChainHomotopic d u u') : ChainHomotopic d (fun i => t i + u i) (fun i => t' i + u' i) := by
  obtain ⟨a, h0, h1⟩ := h
  obtain ⟨b, k0, k1⟩ := h'
  refine ⟨a + b, ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Matrix.add_mul, ← h0, ← k0]; abel
  · simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    have e : (t (i + 1) + u (i + 1)) - (t' (i + 1) + u' (i + 1)) =
        (t (i + 1) - t' (i + 1)) + (u (i + 1) - u' (i + 1)) := by abel
    rw [e, h1, k1]; abel

lemma h_trans (h : ChainHomotopic d t t') (h' : ChainHomotopic d t' t'') : ChainHomotopic d t t'' := by
  obtain ⟨a, h0, h1⟩ := h
  obtain ⟨b, k0, k1⟩ := h'
  refine ⟨a + b, ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Matrix.add_mul, ← h0, ← k0]; abel
  · simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
    rw [← sub_add_sub_cancel (t (i + 1)) (t' (i + 1)) (t'' (i + 1)), h1, k1]; abel

lemma h_mul (h : ChainHomotopic d t t') (hx : IsChain d x) : ChainHomotopic d (fun i => t i * x i) (fun i => t' i * x i) := by
  obtain ⟨a, h0, h1⟩ := h
  refine ⟨fun i => a i * x (i + 1), ?_, fun i => ?_⟩
  · rw [← Matrix.sub_mul, h0, Matrix.mul_assoc, hx 0, ← Matrix.mul_assoc]
  · rw [← Matrix.sub_mul, h1, Matrix.add_mul, Matrix.mul_assoc (a (i + 1)), hx (i + 1),
      ← Matrix.mul_assoc (a (i + 1)), Matrix.mul_assoc (d i)]
end chainHomotopic_sq_pow_smul

lemma chainHomotopic_heckeOperator_sum {H : Type} (C : Cx D c H) (n : ℕ) {ι : Type} (S : Finset ι) (a : ι → LevelWeightDiamondAlgebra D c n) (g : ι → AbstractLevelHeckeAlgebra D c n) :
    ChainHomotopic (C.d n) (C.opT n (∑ j ∈ S, algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (a j) * g j))
      (fun i => ∑ j ∈ S, a j • C.opT n (g j) i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨h, h0, h1⟩ := C.opT_add n 0 0
    refine ⟨-h, ?_, fun i => ?_⟩
    · rw [Pi.neg_apply, Matrix.neg_mul, ← h0]; simp
    · rw [Pi.neg_apply, Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← h1]; simp
  | insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    refine h_trans (C.opT_add n _ _) (h_add ?_ ih)
    refine h_trans (C.opT_mul n _ _) (h_trans (h_mul (C.opT_algebraMap n (a j)) (C.opT_isChain n (g j))) ?_)
    simp only [Matrix.smul_mul, Matrix.one_mul]
    exact h_refl _

lemma noeth (ho : CoefficientRingProperties) (ha : WeightRingProperties) (n : ℕ) : IsNoetherianRing (LevelWeightDiamondAlgebra D c n) := by
  obtain ⟨⟨_, _, hc, _, hu, _⟩, _⟩ := ho B c
  obtain ⟨⟨m, ⟨e⟩⟩, -⟩ := ha B D c
  have := isFiniteZpModule_Wg e
  have hp : (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu]
    simp only [SubringClass.coe_natCast]
    exact norm_p_lt.ne
  have := hc
  have : ArtinSoluble.PComplete B.p c.O := ArtinSoluble.PComplete.of_mem _ hp
  have : IsNoetherianRing (WeightIwasawaAlgebra D c) := ArtinSoluble.Iwasawa.instIsNoetherianRing
  have : Module.Finite (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) := inferInstance
  exact IsNoetherianRing.of_finite (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))

theorem _root_.ArtinGalois.Fam.F8E_7c.universalHomotopyOperatorsFinite_holds : ArtinGalois.Fam.F8E_7c.UniversalHomotopyOperatorsFinite := by
  unfold ArtinGalois.Fam.F8E_7c.UniversalHomotopyOperatorsFinite
  intro _ ho ha B D c H C n
  have := noeth (D := D) (c := c) ho ha n
  obtain ⟨m, hm⟩ := C.bnd
  let V : Type := ∀ i : Fin (m + 1), Matrix (Fin (C.rk n i.val)) (Fin (C.rk n i.val)) (LevelWeightDiamondAlgebra D c n)
  let F : AbstractLevelHeckeAlgebra D c n → V := fun t i => C.opT n t i.val
  obtain ⟨T, hT, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range F)).1
    (IsNoetherian.noetherian (Submodule.span (LevelWeightDiamondAlgebra D c n) (Set.range F)))
  choose g hg using fun x : T => hT x.2
  refine ⟨Fintype.card T, fun j => g ((Fintype.equivFin T).symm j), fun t => ?_⟩
  have h0 : F t ∈ Submodule.span (LevelWeightDiamondAlgebra D c n) (T : Set V) := hs ▸ Submodule.subset_span ⟨t, rfl⟩
  rw [Submodule.mem_span_finset'] at h0
  obtain ⟨a, ha'⟩ := h0
  refine ⟨fun j => a ((Fintype.equivFin T).symm j), ?_⟩
  have e : C.opT n t = fun i => ∑ j, a ((Fintype.equivFin T).symm j) • C.opT n (g ((Fintype.equivFin T).symm j)) i := by
    funext i
    by_cases hi : i < m + 1
    · have := congrFun ha' ⟨i, hi⟩
      rw [(Fintype.equivFin T).symm.sum_comp fun x => a x • C.opT n (g x) i]
      refine (this.symm).trans ?_
      simp only [← hg]
      exact Finset.sum_apply (⟨i, hi⟩ : Fin (m + 1)) _ _
    · ext p q
      exact absurd p.isLt (by have := hm n i (by omega); omega)
  rw [e]
  exact h_symm (chainHomotopic_heckeOperator_sum C n Finset.univ _ _)

end ArtinGaloisProofs.EisensteinLimitFiniteness
