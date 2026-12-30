import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.LocalCompactness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.Convolution
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement (invTranspose_mul₁₁ longWeylElement_mul_self invTranspose_blockEmbed map_longElement map_invTranspose₄ tinv_apply_eq_inv_transpose)
open GeneralLinearForms.Proofs₂.InverseTranspose₂ (inverseTranspose_mem_maximalCompact₂)
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (infinite_component_eq_one_of_near_zero near_inv)
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem near_transposeInverse (B : St_base) {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y) : Near S 0 M (transposeInverse₃ y) := by
  have hi := near_inv (B.cmp k n) h
  have e1 : glInfiniteComponent (transposeInverse₃ y) = transposeInverse₃ (glInfiniteComponent y) := map_invTranspose₄ (pinf (k := k)) _
  have e2 : ∀ v, gv v (transposeInverse₃ y) = transposeInverse₃ (gv v y) := fun v => map_invTranspose₄ (pv v) _
  refine ⟨by rw [e1, infinite_component_eq_one_of_near_zero h, transposeInverse_one, Units.val_one, sub_self, norm_zero], fun v hv => by rw [e2, h.2.1 v hv, transposeInverse_one], fun v => ⟨by rw [e2]; exact inverseTranspose_mem_maximalCompact₂ B.cmp (h.2.2 v).1, fun a b => ?_⟩⟩
  have := (hi.2.2 v).2 b a
  rw [map_inv] at this
  rw [e2, Matrix.sub_apply, tinv_apply_eq_inv_transpose]
  rw [Matrix.sub_apply] at this
  rwa [Matrix.one_apply, show (if a = b then (1 : v.adicCompletion k) else 0) = if b = a then 1 else 0 by simp only [eq_comm], ← Matrix.one_apply]

theorem cS_eq (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {g h : G k n} (e : ∀ v ∈ S, gv v g = gv v h) : EisensteinSums.cS S g = EisensteinSums.cS S h := by
  refine hc.ext _ _ (by rw [(cS_spec hc S g).1, (cS_spec hc S h).1]) fun v => ?_
  rw [(cS_spec hc S g).2, (cS_spec hc S h).2]
  split_ifs with hv
  · exact e v hv
  · rfl

theorem cS_l (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : IsTrivialOffPlaces S y) (g : G k n) : EisensteinSums.cS S (y * g) = y * EisensteinSums.cS S g := by
  refine hc.ext _ _ (by rw [map_mul, (cS_spec hc S _).1, (cS_spec hc S _).1, hy.1, one_mul]) fun v => ?_
  rw [map_mul, (cS_spec hc S _).2, (cS_spec hc S _).2, map_mul]
  split_ifs with hv
  · rfl
  · rw [hy.2 v (by simpa using hv), one_mul]

theorem cS_r (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : IsTrivialOffPlaces S y) (g : G k n) : EisensteinSums.cS S (g * y) = EisensteinSums.cS S g * y := by
  refine hc.ext _ _ (by rw [map_mul, (cS_spec hc S _).1, (cS_spec hc S _).1, hy.1, one_mul]) fun v => ?_
  rw [map_mul, (cS_spec hc S _).2, (cS_spec hc S _).2, map_mul]
  split_ifs with hv
  · rfl
  · rw [hy.2 v (by simpa using hv), one_mul]

theorem TT_l (y h : G k m) : TT (y * h) = rho y * TT h := by
  unfold TT rho
  rw [map_mul, invTranspose_mul₁₁]
  calc wl (m + 1) * (transposeInverse₃ (uh y) * transposeInverse₃ (uh h)) = wl (m + 1) * transposeInverse₃ (uh y) * 1 * transposeInverse₃ (uh h) := by group
    _ = _ := by rw [← longWeylElement_mul_self (n := m + 1)]; group

theorem rho_one {R : Type} [CommRing R] : rho (1 : GL (Fin m) R) = 1 := by
  unfold rho
  rw [map_one, transposeInverse_one, mul_one, longWeylElement_mul_self]

theorem map_rho (hm : St_mat) {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : GL (Fin m) R) : GeneralLinearGroup.map f (rho a) = rho (GeneralLinearGroup.map f a) := by
  unfold rho
  rw [map_mul, map_mul, map_longElement, map_invTranspose₄, ((hm R (m + 1)).map _ f).2.1]

theorem on_rho (hm : St_mat) {S : Finset (Pl k)} {y : G k m} (hy : IsTrivialOffPlaces S y) : IsTrivialOffPlaces S (rho y) := by
  refine ⟨?_, fun v hv => ?_⟩
  · have : glInfiniteComponent (rho y) = rho (glInfiniteComponent y) := map_rho hm (pinf (k := k)) y
    rw [this, hy.1, rho_one]
  · have : gv v (rho y) = rho (gv v y) := map_rho hm (pv v) y
    rw [this, hy.2 v hv, rho_one]

theorem asm (B : St_base) (T : Finset (Pl k)) (Cv : ∀ v : Pl k, Set (GL (Fin m) (v.adicCompletion k))) (hC : ∀ v ∈ T, IsCompact (Cv v)) :
    ∃ C : Set (G k m), IsCompact C ∧ ∀ g : G k m, (∀ v ∈ T, ∃ y j, Uni y ∧ j ∈ Cv v ∧ gv v g = y * j) → ∃ y, ∃ x ∈ C, Uni y ∧ ∀ v ∈ T, gv v g = gv v (y * x) := by
  have c := B.cmp k m
  have aux : ∀ T' : Finset (Pl k), T' ⊆ T → ∃ C : Set (G k m), IsCompact C ∧ ∀ f : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k), (∀ v ∈ T', f v ∈ Cv v) →
      ∃ x ∈ C, (∀ v ∈ T', gv v x = f v) ∧ ∀ v ∉ T', gv v x = 1 := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨{1}, isCompact_singleton, fun f _ => ⟨1, rfl, by simp, fun v _ => map_one _⟩⟩
    | insert w T' hw ih =>
      intro hT
      obtain ⟨C, hC', h⟩ := ih fun v hv => hT (Finset.mem_insert_of_mem hv)
      refine ⟨(finitePlaceEmbedding w '' Cv w) * C, ((hC w (hT (Finset.mem_insert_self _ _))).image (GeneralLinearForms.Proofs₂.LocalWhittakerTest.jFin_cont B w)).mul hC', fun f hf => ?_⟩
      obtain ⟨x, hx, h1, h2⟩ := h f fun v hv => hf v (Finset.mem_insert_of_mem hv)
      refine ⟨finitePlaceEmbedding w (f w) * x, Set.mul_mem_mul ⟨f w, hf w (Finset.mem_insert_self _ _), rfl⟩ hx, fun v hv => ?_, fun v hv => ?_⟩
      · rw [map_mul]
        rcases Finset.mem_insert.1 hv with e | hv
        · cases e; rw [(c.jF _ _).2.1, h2 _ hw, mul_one]
        · have : v ≠ w := fun e => hw (e ▸ hv)
          rw [(c.jF w _).2.2 v this, one_mul, h1 v hv]
      · rw [Finset.mem_insert, not_or] at hv
        rw [map_mul, (c.jF w _).2.2 v hv.1, one_mul, h2 v hv.2]
  obtain ⟨C, hC', h⟩ := aux T subset_rfl
  refine ⟨C, hC', fun g hg => ?_⟩
  have hd : ∀ v : Pl k, ∃ y j, Uni y ∧ (v ∈ T → j ∈ Cv v ∧ gv v g = y * j) ∧ (v ∉ T → y = 1) := by
    intro v; by_cases hv : v ∈ T
    · obtain ⟨y, j, a, b, c⟩ := hg v hv; exact ⟨y, j, a, fun _ => ⟨b, c⟩, fun h => absurd hv h⟩
    · exact ⟨1, 1, ((B.mat _ m).z0 _).2.1.2 ((B.mat _ m).zs 0).1, fun h => absurd h hv, fun _ => rfl⟩
  choose y j h1 h2 h3 using hd
  obtain ⟨x, hx, hx1, -⟩ := h j fun v hv => (h2 v hv).1
  obtain ⟨Y, hY1, hY2⟩ := c.ex 1 y (Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by
    by_contra h
    exact hv (by rw [h3 v (by simpa using h)]; exact one_mem _)))
  refine ⟨Y, x, hx, ?_, fun v hv => by rw [map_mul, hY2, hx1 v hv]; exact (h2 v hv).2⟩
  intro a b hab
  refine (B.bas k).ext _ _ ?_ fun v => ?_
  · have e1 : pinf (Y.val a b) = (glInfiniteComponent Y).val a b := rfl
    rw [e1, hY1]; by_cases e : a = b <;> simp [e]
  · have e1 : pv v (Y.val a b) = (gv v Y).val a b := rfl
    rw [e1, hY2, h1 v a b hab]; by_cases e : a = b <;> simp [e]

end GeneralLinearForms.Proofs₂.TestMeasureCompactSupport
