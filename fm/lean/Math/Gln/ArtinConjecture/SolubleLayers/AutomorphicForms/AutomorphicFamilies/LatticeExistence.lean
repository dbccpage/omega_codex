import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Summands.HighestWeight
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Embeddings
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.Fr.Lat
open Matrix Filter NumberField
open PadicHodge (Qp Γ σC)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ cpt IsO)
open L.Op.OperatorSummands.HighestWeight₂ (tensorMatrix₂ tensorMatrix_mul_tensorMatrix tensorMatrix_one_eq_one)
variable {p : ℕ} [hp : Fact p.Prime] {O : Subring ℂ_[p]} {α β γ G : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] {N : ℕ}

variable (p) in
def R : Subring ℂ_[p] := (integralClosure ℚ_[p] ℂ_[p]).toSubring ⊓ NormedField.valuation.integer

theorem mem_R {x} : x ∈ R p ↔ IsIntegral ℚ_[p] x ∧ ‖x‖ ≤ 1 := .rfl

abbrev Fix (O : Subring ℂ_[p]) := {s : Γ p // ∀ x ∈ O, σC s x = x}

theorem cont (s : Γ p) : Continuous (σC s) := (AddMonoidHomClass.isometry_of_norm _ (PadicHodge.norm_σC s)).continuous

theorem mem_of_fix {E : IntermediateField ℚ_[p] ℂ_[p]} [FiniteDimensional ℚ_[p] E] (le : ∀ x ∈ O, x ∈ E) {x} (i : IsIntegral ℚ_[p] x)
    (h : ∀ s : Fix O, σC s.1 x = x) : x ∈ E := by
  have ex {z : ℂ_[p]} (h : IsIntegral ℚ_[p] z) : ∃ y : Qp p, (y : ℂ_[p]) = z :=
    minpoly.mem_range_of_degree_eq_one (Qp p) z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.tower_top))
  obtain ⟨x, rfl⟩ := ex i
  change x ∈ E.comap (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p])
  refine (InfiniteGalois.fixedField_fixingSubgroup _).le fun s => UniformSpace.Completion.coe_injective _ ((PadicHodge.σC_coe _ _).symm.trans (h ⟨s.1, fun y m => ?_⟩))
  obtain ⟨y, rfl⟩ := ex (z := y) ((IsIntegral.of_finite ℚ_[p] (⟨y, le y m⟩ : E)).map E.val)
  exact (PadicHodge.σC_coe _ _).trans (congrArg _ (s.2 ⟨y, le _ m⟩))

def Sim (M : G → Matrix α α ℂ_[p]) (V : G → Matrix β β ℂ_[p]) : Prop :=
  ∃ (X : Matrix β α ℂ_[p]) (Y : Matrix α β ℂ_[p]), X * Y = 1 ∧ Y * X = 1 ∧ ∀ g, V g = X * M g * Y

namespace Sim
variable {M : G → Matrix α α ℂ_[p]} {V : G → Matrix β β ℂ_[p]} {W : G → Matrix γ γ ℂ_[p]}

theorem trans : Sim M V → Sim V W → Sim M W := fun ⟨X, Y, a, b, e⟩ ⟨X', Y', a', b', e'⟩ => ⟨X' * X, Y * Y',
  by rw [Matrix.mul_assoc, ← X.mul_assoc, a, Matrix.one_mul, a'], by rw [Matrix.mul_assoc, ← Y'.mul_assoc, b', Matrix.one_mul, b], by simp [e, e', Matrix.mul_assoc]⟩

theorem of_equiv (e : α ≃ β) (h : ∀ g a b, V g (e a) (e b) = M g a b) : Sim M V := ⟨e.symm.toPEquiv.toMatrix, e.toPEquiv.toMatrix,
  by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans], by simp [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans], fun g => by
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; ext; simp [← h]⟩

theorem sub (h : Sim M V) (e : γ ≃ β) : Sim M fun g => (V g).submatrix e e := h.trans (of_equiv e.symm (by simp))

theorem eq : Sim M V → ∀ {g h}, M g = M h → V g = V h := fun ⟨_, _, _, _, e⟩ _ _ h => by rw [e, e, h]

open Kronecker in
theorem kron {n} {U : G → Matrix (Fin n) (Fin n) ℂ_[p]} : Sim M V → Sim W U → Sim (fun g => M g ⊗ₖ W g) fun g => V g ⊗ₖ U g :=
  fun ⟨X, Y, a, b, e⟩ ⟨X', Y', a', b', e'⟩ => ⟨X ⊗ₖ X', Y ⊗ₖ Y', by simp [← mul_kronecker_mul, a, b, e, a', b', e']⟩

theorem pi {a b : α → Type} [∀ i, Fintype (a i)] [∀ i, Fintype (b i)] [∀ i, DecidableEq (a i)] [∀ i, DecidableEq (b i)] {M : ∀ i, G → Matrix (a i) (a i) ℂ_[p]}
    {V : ∀ i, G → Matrix (b i) (b i) ℂ_[p]} (h : ∀ i, Sim (M i) (V i)) : Sim (fun g => tensorMatrix₂ (M · g)) fun g => tensorMatrix₂ (V · g) := by
  choose X Y a b e using h
  exact ⟨tensorMatrix₂ X, tensorMatrix₂ Y, by simp [tensorMatrix_mul_tensorMatrix, a, b, e, tensorMatrix_one_eq_one]⟩
end Sim

theorem descent (hO : IsO O) (π : Fix O → α ≃ α) {f : α → ℂ_[p]} (inj : Function.Injective f) (int : ∀ a, IsIntegral ℚ_[p] (f a))
    (ef : ∀ s a, f (π s a) = σC s.1 (f a)) (M : G → Matrix α α ℂ_[p]) : ∃ (n : ℕ) (V : G → Matrix (Fin n) (Fin n) ℂ_[p]), Sim M V ∧
    ∀ g, (∀ a b, M g a b ∈ R p) → (∀ s a b, M g (π s a) (π s b) = σC s.1 (M g a b)) → ∀ a b, V g a b ∈ O := by
  obtain ⟨E, _, hE⟩ := hO
  have le := fun x h => ((hE x).1 h).1
  let S := {Y : Matrix α α ℂ_[p] | ∀ a b, Y a b ∈ R p ∧ ∀ s, Y (π s a) b = σC s.1 (Y a b)}
  have dR : ∀ Y ∈ S, IsIntegral ℚ_[p] Y.det ∧ ‖Y.det‖ ≤ 1 := fun Y h => by
    rw [← mem_R, det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => (h _ _).1)
  have ds : ∀ Y ∈ S, ∀ s : Fix O, σC s.1 Y.det = Equiv.Perm.sign (π s) * Y.det := fun Y h s => by
    rw [← det_permute, RingHom.map_det]; exact congrArg det (Matrix.ext fun a b => ((h a b).2 s).symm)
  have dE : ∀ Y ∈ S, ∀ Z ∈ S, Y.det⁻¹ * Z.det ∈ E := fun Y y Z z => mem_of_fix le ((dR Y y).1.inv.mul (dR Z z).1) fun s => by
    rw [inv_mul_eq_div, map_div₀, ds Y y, ds Z z, mul_div_mul_left _ _ (by simp)]
  obtain ⟨Y₀, y₀, ne⟩ : ∃ Y ∈ S, Y.det ≠ 0 := by
    have e := Fintype.equivFin α
    have lt : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
    obtain ⟨n, h⟩ := (eventually_all.2 fun a => eventually_all.2 fun b =>
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const (f a ^ (e b).1)).norm.eventually_le_const (u := 1) (by simp)).exists
    refine ⟨(p : ℂ_[p]) ^ n • (vandermonde (f ∘ e.symm)).submatrix e e, fun a b => ?_, ?_⟩
    · simpa [ef] using mem_R.2 ⟨(IsIntegral.pow (natCast_mem (integralClosure ℚ_[p] ℂ_[p]) p) _).mul ((int a).pow _), h a b⟩
    · rw [det_smul, det_submatrix_equiv_self]; exact mul_ne_zero (by simp [hp.1.ne_zero]) (det_vandermonde_ne_zero_iff.2 (inj.comp e.symm.injective))
  obtain ⟨Y, y, max⟩ : ∃ Y ∈ S, ∀ Z ∈ S, ‖Z.det‖ ≤ ‖Y.det‖ := by
    let F := Subalgebra.toSubmodule E.toSubalgebra
    have : FiniteDimensional ℚ_[p] F := ‹FiniteDimensional ℚ_[p] E›
    have := FiniteDimensional.proper ℚ_[p] F
    have c : IsCompact (closure ((Y₀.det⁻¹ * det ·) '' S)) := ((isCompact_closedBall (0 : F) ‖Y₀.det⁻¹‖).image continuous_subtype_val).closure_of_subset
      (Set.image_subset_iff.2 fun Z z => ⟨⟨_, dE _ y₀ Z z⟩, mem_closedBall_zero_iff.2 ((norm_mul Y₀.det⁻¹ Z.det).trans_le (mul_le_of_le_one_right (norm_nonneg _) (dR Z z).2)), rfl⟩)
    obtain ⟨x, m, max⟩ := c.exists_isMaxOn ⟨_, subset_closure ⟨_, y₀, rfl⟩⟩ continuous_norm.continuousOn
    have max : ∀ Z ∈ S, ‖Y₀.det⁻¹ * Z.det‖ ≤ ‖x‖ := fun Z z => max (subset_closure ⟨Z, z, rfl⟩)
    obtain ⟨_, e, Y, y, rfl⟩ := mem_closure_iff.1 m _ (IsUltrametricDist.isOpen_sphere 0 (lt_of_lt_of_le (by simp [ne]) (max _ y₀)).ne') (by simp)
    exact ⟨Y, y, by simpa [← mem_sphere_zero_iff_norm.1 e, ne] using max⟩
  have u : IsUnit Y.det := (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le (max _ y₀))).isUnit
  refine ⟨_, _, Sim.sub ⟨Y⁻¹, Y, Y.nonsing_inv_mul u, Y.mul_nonsing_inv u, fun _ => rfl⟩ (Fintype.equivFin α).symm, fun g r e => ?_⟩
  suffices ∀ a b, (Y⁻¹ * M g * Y) a b ∈ O from fun _ _ => this _ _
  intro a b
  have z : Y.updateCol a ((M g * Y) · b) ∈ S := fun i j => by
    rw [updateCol_apply]; simp only [updateCol_apply, mul_apply]
    split_ifs
    exacts [⟨sum_mem fun _ _ => mul_mem (r _ _) (y _ _).1, fun s => by rw [← (π s).sum_comp]; simp [e, (y _ _).2]⟩, y i j]
  rw [show (Y⁻¹ * M g * Y) a b = Y.det⁻¹ * (Y.updateCol a ((M g * Y) · b)).det by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec, mul_assoc, inv_def, Ring.inverse_eq_inv, smul_mul]; rfl, hE, norm_mul, norm_inv]
  exact ⟨dE _ y _ z, inv_mul_le_one_of_le₀ (max _ z) (norm_nonneg _)⟩

theorem exists_integral_highestWeightRep (F : Type) [Field F] [CharZero F] (pos : 0 < N) (k : Fin N → ℤ) : ∃ (d : ℕ) (ξ : GL (Fin N) F →* Matrix (Fin d) (Fin d) F), StrictAnti k →
    ArtinGalois.Z.IsHighestWeightRep₂ (fun i => k i + (i.val + 1) - ((N : ℤ) + 1) / 2) ξ ∧ (∀ (s : F →+* F) g a b, ξ (.map s g) a b = s (ξ g a b)) ∧
    ∀ (A : Type) [CommRing A] (s : A →+* F) g a b, ∃ x, ξ (.map s g) a b = s x := by
  obtain n | h := em' (StrictAnti k)
  · exact ⟨0, 1, n.elim⟩
  obtain ⟨𝒱, rfl⟩ := L.Loc.Weight.exists_of_wt pos h
  obtain ⟨t, ht⟩ : ∃ t : ℤ, ∀ i, 𝒱.wt i + (i.val + 1) - ((N : ℤ) + 1) / 2 = t + 𝒱.hw i := ⟨𝒱.low + N - (N + 1) / 2, fun i => by have := 𝒱.highestWeightEq i; omega⟩
  obtain ⟨d, ⟨c⟩⟩ := Finite.exists_equiv_fin 𝒱.d
  obtain ⟨r, er⟩ : ∃ r : Matrix 𝒱.d 𝒱.d F ≃ₐ[F] Matrix (Fin d) (Fin d) F, ∀ x, r x = x.submatrix c.symm c.symm := ⟨reindexAlgEquiv F F c, fun _ => rfl⟩
  obtain ⟨ξ, e⟩ : ∃ ξ : GL (Fin N) F →* Matrix (Fin d) (Fin d) F, ∀ g, ξ g = g.1.det ^ t • r (𝒱.ρ g.1) :=
    ⟨⟨⟨fun g => g.1.det ^ t • r (𝒱.ρ g.1), by simp⟩, fun a b => by simp only [Units.val_mul, det_mul, mul_zpow, _root_.map_mul, smul_mul_smul_comm]⟩, fun _ => rfl⟩
  have m (A : Type) [CommRing A] (s : A →+* F) (g a b) : ξ (.map s g) a b = s ((g.det ^ t).1 * 𝒱.ρ g.1 (c.symm a) (c.symm b)) := by
    rw [e, er, s.map_mul, show (g.map s).1 = g.1.map s from rfl, ← 𝒱.map_ρ, show s (g.det ^ t).1 = _ from congrArg Units.val (map_zpow (Units.map s.toMonoidHom) g.det t)]
    simp [s.map_det]
  refine ⟨d, ξ, fun _ => ⟨⟨⟨(-t).toNat, fun a b => (mvPolynomialX _ _ F).det ^ t.toNat * 𝒱.ρ (mvPolynomialX _ _ F) (c.symm a) (c.symm b), fun g a b => ?_⟩,
    fun W st => or_iff_not_imp_left.2 fun ne => ?_, fun a => 𝒱.vec (c.symm a), fun z => 𝒱.vec_ne (funext fun a => by simpa using congrFun z (c a)), fun b tri => ?_⟩,
    fun s g a b => by rw [m]; simp [e, er], fun A _ s g a b => ⟨_, m ..⟩⟩⟩
  · rw [_root_.map_mul, map_pow, RingHom.map_det, ← map_apply (f := MvPolynomial.eval _) (M := 𝒱.ρ _), 𝒱.map_ρ, ← RingHom.mapMatrix_apply, mvPolynomialX_mapMatrix_eval,
      e, er, Matrix.smul_apply, smul_eq_mul, mul_right_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ g.det_ne_zero]
    exact congrArg (_ ^ · * _) (by omega)
  · obtain ⟨v, hv, ne⟩ := W.ne_bot_iff.1 ne
    obtain ⟨i, ne : v i ≠ 0⟩ := Function.ne_iff.1 ne
    have all : ∀ x : Matrix (Fin d) (Fin d) F, x *ᵥ v ∈ W := r.surjective.forall.2 fun x => by
      induction (𝒱.span_rep F).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
      | mem x h =>
        obtain ⟨g, rfl⟩ := h
        obtain ⟨z, ez⟩ : ∃ z : F, 𝒱.rep g = z • 𝒱.ρ g.1 := ⟨_, rfl⟩
        have := st g v hv
        rw [e, smul_mulVec, W.smul_mem_iff (zpow_ne_zero _ g.det_ne_zero)] at this
        rw [ez, _root_.map_smul, smul_mulVec]; exact W.smul_mem _ this
      | zero => simp
      | add x y _ _ a b => rw [map_add, add_mulVec]; exact add_mem a b
      | smul z x _ a => rw [_root_.map_smul, smul_mulVec]; exact W.smul_mem _ a
    exact eq_top_iff.2 fun w _ => by simpa [vecMulVec_mulVec, ne] using all (vecMulVec w (Pi.single i (v i)⁻¹))
  · rw [e, er, smul_mulVec, submatrix_mulVec_equiv]
    have ne := b.det_ne_zero
    rw [det_of_upperTriangular tri] at ne ⊢
    ext
    simp [ht, Function.comp_def, show 𝒱.ρ b.1 *ᵥ _ = _ from 𝒱.poly_vec F b.1 tri, fun i => zpow_add₀ (Finset.prod_ne_zero_iff.1 ne i (Finset.mem_univ _)),
      Finset.prod_mul_distrib, Finset.prod_zpow, mul_assoc]

theorem exists_padicEmbedding_completion {K : Type} [Field K] [NumberField K] (ι : ℂ →+* ℂ_[p]) (σ : K →+* ℂ) : ∃ (w : RamanujanSelberg.Pl K) (e : w.adicCompletion K →+* ℂ_[p]), Z.K.Induces ι σ w ∧
    Continuous e ∧ (∀ x, e (algebraMap K _ x) = ι (σ x)) ∧ ∀ x : w.adicCompletionIntegers K, e x ∈ R p := by
  obtain ⟨w, h, -⟩ := Z.K.Ad.existsUnique_induces ι σ
  obtain ⟨e, c, a, n, -⟩ := Z.K.Ad.padicEmb_spec h
  refine ⟨w, e, h, c, a, fun x => mem_R.2 ⟨?_, by simpa using (n x 1).2 (by rw [map_one]; exact x.2)⟩⟩
  have b := Module.finBasis ℚ K
  let W := Submodule.span ℚ_[p] (.range fun i => ι (σ (b i)))
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (Set.finite_range _)
  refine (show W ≤ Subalgebra.toSubmodule (integralClosure ℚ_[p] ℂ_[p]) from Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    ((IsIntegral.of_finite ℚ (b i)).map (ι.comp σ).toRatAlgHom).tower_top)) ?_
  refine (w.denseRange_algebraMap K).induction_on (p := (e · ∈ W)) x.1 (W.closed_of_finiteDimensional.preimage c) fun x => ?_
  rw [a, ← b.sum_repr x, map_sum, map_sum]
  exact sum_mem fun i _ => by 
    have := (congrArg (· ∈ W) (Algebra.smul_def (b.repr x i : ℚ_[p]) (ι (σ (b i))))).mp (W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
    simpa [Rat.smul_def] using this

variable (B : Z.Base p) (K : IntermediateField ℚ Qb) [NumberField K]

def emb (g : GQ) : K →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb))

variable {K} (σ : K →+* ℂ)

theorem emb_onto : ∃ g, emb K g = σ := by
  obtain ⟨g, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC (ComplexEmbedding.lift Qb σ) (Subsingleton.elim _ _)
  exact ⟨g.symm, RingHom.ext fun x => (RingHom.congr_fun e x).trans (ComplexEmbedding.lift_algebraMap_apply Qb σ x)⟩

def pl : RamanujanSelberg.Pl K := (exists_padicEmbedding_completion B.ι σ).choose
def le : (pl B σ).adicCompletion K →+* ℂ_[p] := (exists_padicEmbedding_completion B.ι σ).choose_spec.choose
theorem spec : Z.K.Induces B.ι σ (pl B σ) ∧ Continuous (le B σ) ∧ (∀ x, le B σ (algebraMap K _ x) = B.ι (σ x)) ∧
    ∀ x : (pl B σ).adicCompletionIntegers K, le B σ x ∈ R p := (exists_padicEmbedding_completion B.ι σ).choose_spec.choose_spec
def pe : FiniteAdeles₈ K →+* ℂ_[p] := (le B σ).comp (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) _)
theorem padicEmbedding_spec : Continuous (pe B σ) ∧ ∀ x, pe B σ (algebraMap K _ x) = B.ι (σ x) :=
  ⟨(spec B σ).2.1.comp (RestrictedProduct.continuous_eval (pl B σ)), (spec B σ).2.2.1⟩
theorem map_padicEmbedding (g : FiniteAdelicGeneralLinear₂ K N) : g.map (pe B σ) = (cpt _ g).map (le B σ) := rfl

variable {σ} in
theorem map_padicEmbedding_of_conj {τ : K →+* ℂ} {s} (h : ∀ x, B.ι (τ x) = σC s (B.ι (σ x))) (g : FiniteAdelicGeneralLinear₂ K N) : g.map (pe B τ) = (g.map (pe B σ)).map (σC s) :=
  Units.ext (congrArg g.1.map (Z.K.Ad.denseRange_algebraMap.equalizer (padicEmbedding_spec B τ).1 ((cont s).comp (padicEmbedding_spec B σ).1)
    (funext fun x => by simp only [Function.comp, (padicEmbedding_spec B _).2, h])))

theorem emb_loc (s g x) : B.ι (emb K (B.loc 1 s * g) x) = σC s (B.ι (emb K g x)) :=
  (B.coe_emb 1 (B.loc 1 s (g x))).symm.trans (by rw [B.emb_loc, ← PadicHodge.σC_coe, B.coe_emb]; rfl)

theorem place_embedding_eq_inducedPlace (g) : pl B (emb K g) = C.Zeta.pl K (B.inducedPlace g) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => ((spec B _).1 x).trans
  (.symm ((B.ind_inducedPlace g (algebraMap (𝓞 K) _ x)).trans (by rw [← PadicComplex.norm_extends, B.coe_emb]; rfl))))

theorem place_embedding_eq_iff {g x} : pl B (emb K g) = pl B (emb K x) ↔ ∃ s, ∃ h ∈ K.fixingSubgroup, x = B.loc 1 s * g * h := by
  have (h : GQ) : h • B.inducedPlace x = B.inducedPlace g ↔ ∃ s, x = B.loc 1 s * g * h := by
    rw [← inv_inv h, ← B.inducedPlace_mul, B.inducedPlace_eq_iff]
    simp [fun s => one_mul g ▸ B.loc_mul_left 1 g s, mul_inv_eq_iff_eq_mul, mul_assoc]
  rw [place_embedding_eq_inducedPlace, place_embedding_eq_inducedPlace, eq_comm, C.Zeta.place_eq_iff_exists_smul]
  simp only [this]
  exact ⟨fun ⟨h, m, s, e⟩ => ⟨s, h, m, e⟩, fun ⟨s, h, m, e⟩ => ⟨h, m, s, e⟩⟩

open scoped Classical

theorem block (hO : IsO O) {k : (K →+* ℂ) → G} (hk : ∀ (s : Fix O) σ τ, (∀ x : K, B.ι ((τ : K →+* ℂ) x) = σC s.1 (B.ι ((σ : K →+* ℂ) x))) → k τ = k σ) {d : G → ℕ}
    (ξ : ∀ k, GL (Fin N) ℂ_[p] →* Matrix (Fin (d k)) (Fin (d k)) ℂ_[p]) (eq : ∀ σ (s : ℂ_[p] →+* ℂ_[p]) g a b, ξ (k σ) (.map s g) a b = s (ξ _ g a b))
    (int : ∀ σ (A : Type) [CommRing A] (s : A →+* ℂ_[p]) g a b, ∃ x, ξ (k σ) (.map s g) a b = s x) (P : RamanujanSelberg.Pl K → Prop) [Fintype {σ // P (pl B σ)}] :
    ∃ (n : ℕ) (V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin n) (Fin n) ℂ_[p]), Sim (fun g : FiniteAdelicGeneralLinear₂ K N => tensorMatrix₂ fun σ : {σ // P (pl B σ)} => (ξ (k σ) (g⁻¹.map (pe B σ.1)))ᵀ) V ∧
      ∀ g, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) → ∀ a b, V g a b ∈ O := by
  have (s : Fix O) : ∃ τ : Equiv.Perm {σ // P (pl B σ)}, ∀ σ x, B.ι ((τ σ).1 x) = σC s.1 (B.ι (σ.1 x)) := by
    choose τ e using show ∀ σ : {σ // P (pl B σ)}, ∃ τ : {σ // P (pl B σ)}, ∀ x, B.ι (τ.1 x) = σC s.1 (B.ι (σ.1 x)) from fun ⟨σ, h⟩ => by
      obtain ⟨g, rfl⟩ := emb_onto σ
      exact ⟨⟨_, (congrArg P ((place_embedding_eq_iff B).2 ⟨s, 1, one_mem _, (mul_one _).symm⟩)).mp h⟩, emb_loc B s g⟩
    exact ⟨.ofBijective τ (Finite.injective_iff_bijective.1 fun a b h => Subtype.ext (RingHom.ext fun x => B.ι.injective ((σC s.1).injective (by rw [← e, h, e])))), e⟩
  choose τ e using this
  obtain ⟨θ, inj⟩ : ∃ θ, Function.Injective fun σ : K →+* ℂ => σ θ := (fun (K : Type) [Field K] [NumberField K] => show ∃ θ, Function.Injective fun σ : K →+* ℂ => σ θ from
    ⟨_, fun a b h => congrArg AlgHom.toRingHom ((Field.powerBasisOfFiniteOfSeparable ℚ K).algHom_ext (f := a.toRatAlgHom) (g := b.toRatAlgHom) h)⟩) K
  let Q (a : ∀ σ : {σ // P (pl B σ)}, Fin (d (k σ))) : Polynomial ℂ_[p] := ∏ σ, (.X - .C (B.ι (σ.1 θ))) ^ (a σ).1
  have cnt (a σ) : (Q a).roots.count (B.ι (σ.1 θ)) = (a σ).1 := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)), Multiset.count_bind]
    simp [Multiset.count_singleton, B.ι.injective.eq_iff, inj.eq_iff, Subtype.val_inj]
  obtain ⟨t, ht⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => show ∀ᶠ t : ℕ in cofinite, (Q a).eval ↑t = (Q b).eval ↑t → a = b from
    eventually_imp_distrib_right.2 fun h => funext fun σ => Fin.ext (by
      rw [← cnt, ← cnt, Polynomial.eq_of_infinite_eval_eq (Q a) (Q b) (frequently_cofinite_iff_infinite.1 (Nat.cast_injective.tendsto_cofinite.frequently h))])).exists
  have ek := fun s σ => (hk s _ _ (e s σ)).symm
  obtain ⟨n, V, sim, h⟩ := descent hO (fun s => Equiv.piCongr (τ s) fun σ => finCongr (congrArg d (ek s σ))) (f := fun a => (Q a).eval ↑t) ht (fun a => by
      rw [Polynomial.eval_prod]
      refine .prod _ fun σ _ => ?_
      simpa using (IsIntegral.sub (natCast_mem (integralClosure ℚ_[p] ℂ_[p]) t) ((IsIntegral.of_finite ℚ θ).map (B.ι.comp σ.1).toRatAlgHom).tower_top).pow _)
    (fun s a => by rw [Polynomial.eval_prod, Polynomial.eval_prod, ← Equiv.prod_comp (τ s)]; simp [e])
    fun g : FiniteAdelicGeneralLinear₂ K N => tensorMatrix₂ fun σ : {σ // P (pl B σ)} => (ξ (k σ) (g⁻¹.map (pe B σ.1)))ᵀ
  refine ⟨n, V, sim, fun g ko => h g (fun a b => prod_mem fun σ _ => ?_) fun s a b => ?_⟩
  · obtain ⟨u, eu⟩ := inv_mem (ko (pl B σ.1))
    obtain ⟨x, ex⟩ := int σ.1 _ ((le B σ.1).comp ((pl B σ.1).adicCompletionIntegers K).subtype) u (b σ) (a σ)
    dsimp only
    rw [map_padicEmbedding, _root_.map_inv (cpt _), ← eu]
    exact (congrArg (· ∈ R p) ex).mpr ((spec B σ.1).2.2.2 x)
  · simp only [tensorMatrix₂, of_apply, transpose_apply, _root_.map_prod]
    rw [← Equiv.prod_comp (τ s)]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← eq, map_padicEmbedding_of_conj B (e s σ), Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
    exact (show ∀ k l (h : k = l) g a b, ξ l g (finCongr (congrArg d h) a) (finCongr (congrArg d h) b) = ξ k g a b by rintro _ _ rfl _ _ _; rfl) _ _ (ek s σ) _ _ _

theorem split {W : Type} (c : α → W) {q : β → W} (inj : Function.Injective q) {d : α → ℕ} (M : G → ∀ σ, Matrix (Fin (d σ)) (Fin (d σ)) ℂ_[p])
    [∀ w, Fintype {σ // q w = c σ}] [Fintype {σ // c σ ∉ Set.range q}] :
    Sim (fun g => tensorMatrix₂ (M g)) fun g => kroneckerMap (· * ·) (tensorMatrix₂ fun w => tensorMatrix₂ fun σ : {σ // q w = c σ} => M g σ) (tensorMatrix₂ fun σ : {σ // c σ ∉ Set.range q} => M g σ) := by
  let ε : (Σ w, {σ // q w = c σ}) ⊕ {σ // c σ ∉ Set.range q} ≃ α := .ofBijective (Sum.elim (·.2) (·.1))
    ⟨.sumElim (fun a b h => Sigma.subtype_ext (inj (a.2.2.trans ((congrArg c h).trans b.2.2.symm))) h) Subtype.val_injective fun a b h => b.2 ⟨_, h ▸ a.2.2⟩,
      fun σ => (em (c σ ∈ Set.range q)).elim (fun ⟨w, h⟩ => ⟨.inl ⟨w, σ, h⟩, rfl⟩) fun h => ⟨.inr ⟨σ, h⟩, rfl⟩⟩
  refine .of_equiv (((ε.piCongrLeft fun σ => Fin (d σ)).symm.trans (.sumPiEquivProdPi _)).trans
    (.prodCongr (.piCurry fun w (σ : {σ // q w = c σ}) => Fin (d σ)) (.refl _))) fun g a b => .trans ?_ (ε.prod_comp _)
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]; rfl

open C.Mix.HolomorphicIdentity in
theorem _root_.ArtinSoluble.X.Fr.LatEx_holds : ArtinGalois.ZZ.LatEx := by
  intro p _ B _ K _ N k O odd hO anti hk
  choose d ξ hw eq int using exists_integral_highestWeightRep ℂ_[p] odd.pos
  have bl := block B hO (k := k) (fun s => hk (.ofBijective (σC s.1) ⟨RingHom.injective _, fun x => ⟨σC s.1⁻¹ x, by rw [← PadicHodge.σC_mul, mul_inv_cancel, PadicHodge.σC_one]⟩⟩)
    (cont _) s.2) ξ (fun σ => eq _ (anti σ)) fun σ => int _ (anti σ)
  choose n V sV iV using fun w => bl (w = ·)
  choose r U sU iU using fun m (q : Fin m → RamanujanSelberg.Pl K) => bl (· ∉ Set.range q)
  have lat (m q) (inj : Function.Injective q) : ArtinGalois.Z.IsLat B.ι k O fun g =>
      (kroneckerMap (· * ·) (tensorMatrix₂ fun w => V (q w) g) (U m q g)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm := by
    obtain ⟨X, Y, h⟩ := ((split (pl B) inj fun (g : FiniteAdelicGeneralLinear₂ K N) σ => (ξ (k σ) (g⁻¹.map (pe B σ)))ᵀ).trans ((Sim.pi fun w => sV (q w)).kron (sU m q))).sub (Fintype.equivFin _).symm
    exact ⟨anti, fun g h a b => mul_mem (by rw [tensorMatrix₂, of_apply]; exact prod_mem fun _ _ => iV _ g h _ _) (iU _ _ g h _ _), _, fun σ => ξ (k σ), pe B, X, Y, fun σ => hw _ (anti σ), padicEmbedding_spec B, h⟩
  refine ⟨⟨_, _, lat 0 Fin.elim0 (Function.injective_of_subsingleton _)⟩, fun F res hr le => ?_⟩
  have er (s) : res s = B.loc 1 s := AlgEquiv.ext fun x => (B.ι.comp Qb.toC).injective
    ((hr s x _ (B.coe_emb 1 x)).symm.trans (by rw [← B.emb_loc, B.coe_emb]; rfl))
  obtain ⟨m, q, inj, rg⟩ := ((Set.toFinite (emb K '' (F.embeddingsOver₂ F.τ₀ ∪ F.embeddingsOver₂ (Qb.conj * F.τ₀)))).image (pl B)).fin_param
  rw [Set.image_image] at rg
  choose g up mem eg using fun w => show ∃ g b, g ∈ Shapiro₂.em F F.τ₀ b ∧ pl B (emb K g) = q w from
    (rg.subset ⟨w, rfl⟩).imp fun g h => h.1.elim (⟨true, ·, h.2⟩) (⟨false, ·, h.2⟩)
  have this (w) : ∃ W : GL (Fin N) ℂ_[p] → Matrix _ _ ℂ_[p], ∀ u : FiniteAdelicGeneralLinear₂ K N, W (u.map (pe B (emb K (g w)))) = V (q w) u := by
    refine ⟨_, Function.FactorsThrough.extend_apply (f := fun u : FiniteAdelicGeneralLinear₂ K N => u.map (pe B (emb K (g w)))) (g := V (q w)) (fun a b e => (sV _).eq (congrArg tensorMatrix₂ (funext ?_))) 1⟩
    rintro ⟨σ, h⟩
    obtain ⟨x, rfl⟩ := emb_onto σ
    obtain ⟨s, y, hy, rfl⟩ := (place_embedding_eq_iff B).1 ((eg w).trans h)
    have := map_padicEmbedding_of_conj (N := N) B (τ := emb K (B.loc 1 s * g w * y)) fun x =>
      (congrArg (fun z => B.ι (Qb.toC (B.loc 1 s (g w z)))) (hy x)).trans (emb_loc B s (g w) x)
    simp only [_root_.map_inv, this, e]
  choose W eW using this
  have two : 2 ≤ Z.resDeg F.k F.v := by
    refine lt_of_le_of_ne' (Shapiro₂.em_over (Shapiro₂.induces₀ F)).1 fun h => F.deg ((Subgroup.relIndex_eq_one.1 h).trans (sup_le inf_le_right (F.unr _ ?_)))
    obtain ⟨g, -, e⟩ := (B.placesOf_eq _).subset F.v_mem
    exact e ▸ B.char_inducedPlace g
  have one (w) : W w 1 = 1 := by
    obtain ⟨X, Y, a, -, e⟩ := sV (q w)
    simpa [e, tensorMatrix_one_eq_one, a] using eW w 1
  refine ⟨⟨_, two, m, fun w => K.fixingSubgroup.comap (B.locHom (g w)).toMonoidHom,
      fun w => ⟨(FrobeniusInertiaGalois₂.isOpen_Gal K).preimage (B.locHom _).continuous, fun s h => (Shapiro₂.loc_mem (Shapiro₂.induces₀ F) (mem w) s).1 (le h)⟩,
      up, fun w s => Finset.univ.image (k (emb K (res s * g w))), N, _, W, one, O⟩, rfl, g, _, _, lat m q inj, le, rfl, ⟨hO, le_rfl⟩,
    fun w => by simpa [Shapiro₂.em, Bool.cond_eq_ite] using mem w, fun w s => by rw [er, ← B.loc_mul_left, one_mul]; rfl, fun x h => ?_, fun _ _ => by ext; simp only [Finset.mem_image]; rfl,
    _, U m q, (Fintype.equivFin _).symm, fun w => pe B (emb K (g w)), fun w => padicEmbedding_spec B _, fun a b h => (sU m q).eq (congrArg tensorMatrix₂ (funext fun σ => ?_)),
    fun u h => ⟨iU _ _ u h, ?_⟩⟩
  · simp only [er, ← place_embedding_eq_iff, eg]
    exact inj.existsUnique_of_mem_range (rg.ge ⟨x, h, rfl⟩)
  · rw [GeneralLinearGroup.map_inv, GeneralLinearGroup.map_inv, map_padicEmbedding, map_padicEmbedding, h]
    rintro ⟨v, hv, e⟩
    obtain ⟨x, hx, rfl⟩ := (B.placesOf_eq _).subset hv
    exact σ.2 (rg.ge ⟨x, hx, (place_embedding_eq_inducedPlace B x).trans (IsDedekindDomain.HeightOneSpectrum.ext e.symm)⟩)
  · simp only [eW]
    exact ⟨fun _ => iV _ u h, fun _ _ => rfl⟩

end ArtinSoluble.X.Fr.Lat
