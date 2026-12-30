import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HasseNormAlgebra
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.CompanionMatrices

noncomputable section
namespace GeneralLinearForms.TwistedTrace.Has
open NumberField Module TensorProduct Matrix Polynomial SteinbergForms.Hasse RamanujanSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.NoTransfers (nrm)
attribute [local instance] alg

theorem eig' (hc : St_comp) {k A T : Type} [CommRing k] [CommRing A] [CommRing T] (s : A →+* A) (τ : T →+* T) (i : k →+* A) (Ψ : A →+* T) (h : ∀ x, Ψ (s x) = τ (Ψ x))
    {m r : ℕ} (m0 : 0 < m) {γ : Matrix (Fin m) (Fin m) k} {p : Matrix (Fin m) (Fin m) A} {α : T} (hα : τ α = α) (c : Comp γ)
    (z : γ.charpoly.eval₂ (Ψ.comp i) α = 0) (cm : Commute p (i.mapMatrix γ)) (n : nrm s.mapMatrix p r = i.mapMatrix γ) : ∃ l, nrm τ l r = α := by
  refine eig hc τ m0 (g := γ.map (Ψ.comp i)) (x := Ψ.mapMatrix p) hα (fun a b hb => ?_) ?_ (cm.map Ψ.mapMatrix) ?_
  · rw [Matrix.map_apply, c a b hb]; split_ifs <;> simp
  · rw [charpoly_map, eval_map, z]
  · rw [← nrm_map Ψ.mapMatrix (σ := s.mapMatrix) (fun x => by ext; simp [h]), n]; rfl

theorem nrm_val {R : Type} [CommRing R] {m : ℕ} (s : R →+* R) (p : GL (Fin m) R) (r : ℕ) : (nrm (mp s) p r).val = nrm s.mapMatrix p.val r :=
  nrm_map (Units.coeHom (Matrix (Fin m) (Fin m) R)) (σ := mp s) (τ := s.mapMatrix) (fun _ => rfl) p r

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem real (φ : k →+* ℝ) : ∃ ρ : EE k →+* ℝ, ρ.comp (mixedEmbedding k) = φ := by
  have h : ComplexEmbedding.IsReal (Complex.ofRealHom.comp φ) := ComplexEmbedding.isReal_iff.2 (by ext; simp)
  refine ⟨(Pi.evalRingHom _ ⟨.mk _, InfinitePlace.isReal_mk_iff.2 h⟩).comp (.fst _ _), RingHom.ext fun x => Complex.ofReal_injective ?_⟩
  simp [InfinitePlace.embedding_mk_eq_of_isReal h]

theorem loc_alg (Y : Ext k K) (w v h) (a : k) : Y.loc w v h (algebraMap k _ a) = pv w (algebraMap K _ (algebraMap k K a)) := by
  rw [← Y.alg, Y.fin w v h, ((Main.Top.adelic_analysis_basis_statement k).alg a).2.1]

theorem down (σ : Gal(K/k)) {m r : ℕ} (r0 : 0 < r) (γ : GL (Fin m) k) (Q : K[X]) (h : γ.val.charpoly.map (algebraMap k K) ∣ nrm (mapRingHom (σ : K →+* K)) Q r - X) :
    ∃ δ, Commute δ (mp (algebraMap k K) γ) ∧ nrm (mp (σ : K →+* K)) δ r = mp (algebraMap k K) γ := by
  set g := mp (algebraMap k K) γ
  have gσ : (σ : K →+* K).mapMatrix g.val = g.val := by ext; simp [g]
  have e : nrm (σ : K →+* K).mapMatrix (aeval g.val Q) r = g.val := by
    rw [← nrm_map (aeval g.val) (σ := mapRingHom (σ : K →+* K))]
    · obtain ⟨c, e⟩ := h
      rw [← charpoly_map, sub_eq_iff_eq_add] at e
      rw [e, map_add, map_mul, aeval_X]; erw [aeval_self_charpoly]; simp
    · refine RingHom.congr_fun (f := (aeval g.val).toRingHom.comp (mapRingHom (σ : K →+* K))) (g := (σ : K →+* K).mapMatrix.comp (aeval g.val).toRingHom) (ringHom_ext (fun a => ?_) ?_)
      · ext i j; simp [algebraMap_matrix_apply, apply_ite σ]
      · simpa using gσ.symm
  have u : IsUnit (aeval g.val Q) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one.2 r0
    have := congrArg det e
    rw [nrm, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left (this ▸ (isUnit_iff_isUnit_det _).1 g.isUnit))
  refine ⟨u.unit, Units.ext ?_, Units.ext ((nrm_val ..).trans e)⟩
  simpa using congrArg (aeval g.val) (mul_comm Q X)

end Has
open NumberField Module TensorProduct Matrix Polynomial SteinbergForms.Hasse RamanujanSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions Has
open GeneralLinearForms.NoTransfers (nrm)
attribute [local instance] Has.alg
open scoped Classical

theorem s_hasse {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (X : CyclicTwistData k K) : St_hasse X := by
  have hc := s_comp
  intro m γ p c ir cm n fx
  have := X.gal
  set P := γ.val.charpoly with hP
  have i' : Fact (Irreducible (P.map (algebraMap k K))) := ⟨ir⟩
  have i : Fact (Irreducible P) := ⟨γ.val.charpoly_monic.irreducible_of_irreducible_map _ _ ir⟩
  have m0 : 0 < m := by simpa [P] using i.out.natDegree_pos
  obtain ⟨fd, σ, gen, hσ⟩ := exists_gen (P := P) X.σ X.gen
  have := (AdjoinRoot.powerBasis i.out.ne_zero).finite
  have : NumberField (AdjoinRoot P) := .of_module_finite k _
  have : NumberField (Up K P) := .of_module_finite (AdjoinRoot P) _
  have := gen.isGalois
  have := gen.isCyclic
  have cm' : Commute p.val ((X.ι.comp (algebraMap k _)).mapMatrix γ.val) := cm.map (Units.coeHom _)
  have n' : nrm X.s.mapMatrix p.val (finrank k K) = (X.ι.comp (algebraMap k _)).mapMatrix γ.val := (nrm_val ..).symm.trans (congrArg Units.val n)
  refine (exists_norm' (K := Up K P) (b := AdjoinRoot.root P) (fun w => ?_) fun φ => ?_).elim fun x e => ?_
  rotate_right
  · obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
    refine down X.σ gen.pos γ Q (AdjoinRoot.mk_eq_mk.1 ?_)
    rw [nrm_map (AdjoinRoot.mk _) (τ := AlgEquiv.toAlgHomHom _ _ σ), nrm_prod, AdjoinRoot.mk_X, ← alg_root, ← e, Algebra.norm_eq_prod_automorphisms, ← gen.prod]
    · rfl
    refine RingHom.congr_fun (f := (AdjoinRoot.mk _).comp (mapRingHom (X.σ : K →+* K))) (g := (σ : Up K P →+* Up K P).comp (AdjoinRoot.mk _)) (ringHom_ext (fun a => ?_) ?_)
    · simpa using (hσ a).symm
    · simp [← alg_root]
  · have := Main.Top.s_Ra_adelesLocallyCompact k
    have := Main.Top.s_Ra_adelesLocallyCompact (AdjoinRoot P)
    obtain ⟨Y⟩ := Main.Top.adelicAnalysis_aux_four_holds k (AdjoinRoot P)
    let v : Pl k := w.under (𝓞 k)
    let R := w.adicCompletion (AdjoinRoot P)
    let j : Up K P →ₐ[AdjoinRoot P] R ⊗[AdjoinRoot P] Up K P := Algebra.TensorProduct.includeRight
    obtain ⟨ψ, h1, h2⟩ := exists_lift X.bas.1 (lv X.toExt v) ((ProjectionToCompletionsAbove v).comp (algebraMap K _)) (fun a => funext fun u => loc_alg X.toExt u.1 v u.2 a) (X.bas.2 v)
      ((algebraMap R (R ⊗[AdjoinRoot P] Up K P)).comp (Y.loc w v rfl)) (j.toRingHom.comp (AdjoinRoot.of _)) fun a => by
        show algebraMap R _ (Y.loc w v rfl _) = j (AdjoinRoot.of _ _)
        rw [loc_alg, ((Main.Top.adelic_analysis_basis_statement _).alg _).2.1, ← alg_of, j.commutes, ← IsScalarTower.algebraMap_apply]; rfl
    have eqv (y) : ψ (X.sv v y) = act R σ (ψ y) := by
      obtain ⟨d, rfl, -⟩ := X.bas.2 v y
      simp only [map_sum, map_mul, map_pow, ← X.cmp.2.2.1, X.cmp.1, fun a => (X.fix.2.2 v _).2 ⟨a, rfl⟩, h1, show ∀ x, ψ (ProjectionToCompletionsAbove v (algebraMap K _ x)) = _ from h2]
      simp [j, hσ]
    obtain ⟨l, e⟩ := eig' hc X.s (act R σ).toRingHom _ (ψ.comp (ProjectionToCompletionsAbove v)) (fun y => (congrArg ψ (X.cmp.2.2.1 v y)).trans (eqv _)) m0
      (α := algebraMap R _ (algebraMap (AdjoinRoot P) R (AdjoinRoot.root P))) ((act R σ).commutes _) c (by
        have : (ψ.comp (ProjectionToCompletionsAbove v)).comp (X.ι.comp (algebraMap k _)) = (algebraMap (AdjoinRoot P) _).comp (AdjoinRoot.of P) := RingHom.ext fun a => by
          show ψ (ProjectionToCompletionsAbove v (X.ι _)) = algebraMap (AdjoinRoot P) _ (AdjoinRoot.of P a)
          rw [X.alg, ← j.commutes, alg_of]; exact h2 _
        rw [this, ← IsScalarTower.algebraMap_apply, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]) cm' n'
    refine ⟨l, (algebraMap R (R ⊗[AdjoinRoot P] Up K P)).injective ?_⟩
    rw [algebraMap_norm, ← gen.prod, ← nrm_prod]; exact e
  · obtain ⟨ρ, hρ⟩ := real (φ.comp (AdjoinRoot.of P))
    choose y hy using fun a b => (X.fix.2.1 (pinf (p.val a b))).1 ((X.cmp.2.1 _).symm.trans congr(($fx).val a b))
    let ι : EE k →+* EE K := X.ιE
    have inj : Function.Injective (ι.mapMatrix (m := Fin m)) := Matrix.map_injective ((injective_iff_map_eq_zero ι).2 fun z h => by
      have := X.iso z
      rwa [show X.ιE z = 0 from h, norm_zero, eq_comm, norm_eq_zero] at this)
    have e1 : ι.mapMatrix (Matrix.of y) = pinf.mapMatrix p.val := by ext1 a b; exact hy a b
    have e2 : ι.mapMatrix ((mixedEmbedding k).mapMatrix γ.val) = pinf.mapMatrix ((X.ι.comp (algebraMap k _)).mapMatrix γ.val) := by
      ext1 a b; exact ((X.inf _).trans (congrArg _ ((Main.Top.adelic_analysis_basis_statement k).alg _).1)).symm
    obtain ⟨l, e⟩ := eig' hc (.id _) (.id _) (mixedEmbedding k) ρ (fun _ => rfl) (r := finrank k K) m0 (p := Matrix.of y) (α := φ (AdjoinRoot.root P)) rfl c
      (by rw [hρ, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]) (inj (by rw [map_mul, map_mul, e1, e2, ← map_mul, cm'.eq, map_mul])) (inj (by
        rw [nrm_map ι.mapMatrix (τ := (X.sE : EE K →+* EE K).mapMatrix), e1, e2, ← n', nrm_map pinf.mapMatrix]
        · exact fun z => Matrix.ext fun a b => X.cmp.2.1 _
        · exact fun z => Matrix.ext fun a b => ((X.fix.2.1 _).2 ⟨_, rfl⟩).symm))
    exact ⟨l, by rw [gen.1, ← e]; exact (nrm_fix (.id ℝ) rfl _).symm⟩

end GeneralLinearForms.TwistedTrace
