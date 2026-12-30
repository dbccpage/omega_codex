import Gln.Reciprocity.RegularWeight.RealGroups.ComplexPlace.HarmonicModule
open Matrix
open scoped Kronecker Matrix.Norms.Operator
namespace ArtinSoluble.X.F3
open LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.SP Function
open scoped InnerProductSpace

theorem bot_prod {N : ℕ} {I : Type} [Fintype I] [LinearOrder I] {f : I → Type} [∀ i, Fintype (f i)] [∀ i, DecidableEq (f i)]
    (c : ∀ i, (complexGLSymmetricSpace N).CoefficientSystem (f i)) (X : SymplecticTransfer.URep (I → GL (Fin N) ℂ)) (b : ℕ)
    (key : ∀ i, ∃ Y : SymplecticTransfer.URep (GL (Fin N) ℂ), (∃ T ∈ UnitaryBaseChange.Sw.FactorIntertwiners X (i := i) Y, T ≠ 0) ∧
      (∀ z ∈ (c i).RelativeLieCochains (ur Y), ∀ p, z p ≠ 0 → b ≤ p.1.card) ∧
      ∃ x₀ : Finset (Sy.ιP N) × f i → Y.E, x₀ ≠ 0 ∧ ∀ x, (x ∈ (c i).RelativeLieCochains (ur Y) ∧ ∀ p, p.1.card ≠ b → x p = 0) ↔ ∃ t : ℂ, x = t • x₀) :
    ∃ x₀ : Finset (Σₗ _ : I, Sy.ιP N) × (∀ i, f i) → X.E, x₀ ≠ 0 ∧
      ∀ x, (x ∈ (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N _) c).RelativeLieCochains (ur X) ∧
        ∀ p, p.1.card ≠ Fintype.card I * b → x p = 0) ↔ ∃ t : ℂ, x = t • x₀ := by
  choose Y occ low z ne line using key
  obtain ⟨D⟩ := TensorCochainNonvanishing.exDat X Y occ
  choose r₀ ne using fun i => Function.ne_iff.1 (ne i)
  have hz (i) := (line i (z i)).2 ⟨1, (one_smul ..).symm⟩
  have co := Sym.CoefficientSystem.pi_mem_Co (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N _) c (ur X)
  generalize (Sym.CoefficientSystem.pi (fun _ => complexGLSymmetricSpace N) (-1) (Or.inr rfl) (generalLinearSymmetricSpace_sign N _) c).RelativeLieCochains (ur X) = C at co
  let e : (∀ i, Finset (Sy.ιP N) × f i) ≃ Finset (Σₗ _ : I, Sy.ιP N) × ∀ i, f i := (Equiv.arrowProdEquivProdArrow ..).trans (fe.symm.prodCongr (.refl _))
  have card (r) : (e r).1.card = ∑ i, (r i).1.card := card_sigmaFinsetEquiv_symm _
  replace co (x : _ → X.E) : x ∈ C ↔ ∀ i r, (fun q => x (e (update r i q))) ∈ (c i).RelativeLieCochains (πi (ur X) i) := by
    have (i : I) (r : ∀ i, Finset (Sy.ιP N) × f i) : (fun q => x (e (update r i q))) = slc x (r · |>.1) (r · |>.2) i := funext fun q =>
      congrArg x (Prod.ext (congrArg fe.symm (funext (apply_update (fun _ => Prod.fst) r i q))) (funext (apply_update (fun _ => Prod.snd) r i q)))
    exact (co x).trans ⟨fun h i r => this i r ▸ h _ _ _, fun h i F d => (this i fun j => (F j, d j)) ▸ h _ _⟩
  clear_value e
  have t0 : D.T (fun i => z i (r₀ i)) ≠ 0 := by
    rw [← norm_ne_zero_iff, D.T_norm]; exact Finset.prod_ne_zero_iff.2 fun i _ => norm_ne_zero_iff.2 (ne i)
  have uniq (x : _ → X.E) (m : x ∈ C) (dg : ∀ p, p.1.card ≠ Fintype.card I * b → x p = 0) (r) (n : x (e r) ≠ 0) : ⟪D.T fun i => z i (r₀ i), x (e r₀)⟫_ℂ ≠ 0 := by
    have sl (u r i) : ∃ y : _ → (Y i).E, y ∈ (c i).RelativeLieCochains (ur (Y i)) ∧ ∀ v q, ⟪D.T (update u i v), x (e (update r i q))⟫_ℂ = ⟪v, y q⟫_ℂ :=
      let T := D.T.toContinuousLinearMap u i
      ⟨_, TensorCochainNonvanishing.Co_map (c i) (π := πi (ur X) i) (π' := ur (Y i)) T.adjoint.toLinearMap (fun g _ => adj_tw T _ _ fun v => D.T_hom i g v u) ((co x).1 m i r),
        fun v q => (T.adjoint_inner_right v _).symm⟩
    have deg (u r) (n : ⟪D.T u, x (e r)⟫_ℂ ≠ 0) : ∀ i ∈ Finset.univ, b = (r i).1.card := by
      refine (Finset.sum_eq_sum_iff_of_le fun i _ => ?_).1 (by_contra fun h => n ?_)
      · obtain ⟨y, m, h⟩ := sl u r i
        exact low i y m _ fun (k : y (r i) = 0) => n (by simpa [k] using h (u i) (r i))
      · rw [dg _ fun k => h (by simp [← card, k]), inner_zero_right]
    have (s : Finset I) : ∃ u r, ⟪D.T u, x (e r)⟫_ℂ ≠ 0 ∧ ∀ i ∈ s, u i = z i (r₀ i) ∧ r i = r₀ i := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨g, h⟩ := Sw.link X n t0
        rw [← D.T_prod] at h
        exact ⟨_, r, mt inner_eq_zero_symm.1 h, by simp⟩
      | insert i s hi ih =>
        obtain ⟨u, r, n, eq⟩ := ih
        obtain ⟨y, m, h⟩ := sl u r i
        obtain ⟨t, rfl⟩ := (line i y).1 ⟨m, fun q k => by_contra fun n => k (by simpa using (deg _ _ ((h _ q).trans_ne (inner_self_ne_zero.2 n)) i (by simp)).symm)⟩
        refine ⟨_, _, (h (z i (r₀ i)) (r₀ i)).trans_ne ?_, (Finset.forall_mem_insert ..).2 ⟨by simp, fun j m => by simpa [ne_of_mem_of_not_mem m hi] using eq j m⟩⟩
        rw [Pi.smul_apply, inner_smul_right]
        exact mul_ne_zero (fun k => n (by simpa [k] using h (u i) (r i))) (inner_self_ne_zero.2 (ne i))
    obtain ⟨u, r, n, h⟩ := this .univ
    rwa [show u = _ from funext fun i => (h i (by simp)).1, show r = _ from funext fun i => (h i (by simp)).2] at n
  obtain ⟨x₀, h₀⟩ : ∃ x₀ : _ → X.E, ∀ r, x₀ (e r) = D.T fun i => z i (r i) := ⟨fun p => D.T fun i => z i (e.symm p i), by simp⟩
  have m₀ : x₀ ∈ C := (co _).2 fun i r => by
    simp only [h₀, apply_update z]
    exact TensorCochainNonvanishing.Co_map (c i) (π := ur (Y i)) (π' := πi (ur X) i) (D.T.toMultilinearMap.toLinearMap _ i) (fun g _ v => D.T_hom i g v _) (hz i).1
  have d₀ : ∀ p, p.1.card ≠ Fintype.card I * b → x₀ p = 0 := e.surjective.forall.2 fun r n => by
    obtain ⟨i, h⟩ : ∃ i, (r i).1.card ≠ b := by contrapose! n; simp [card, n]
    exact (h₀ r).trans (D.T.map_coord_zero i ((hz i).2 _ h))
  rw [← h₀] at t0 uniq
  refine ⟨x₀, fun h => t0 (congrFun h _), fun (x : _ → X.E) => ⟨fun ⟨m, (d : ∀ p, _ → x p = (0 : X.E))⟩ => ?_, ?_⟩⟩
  · obtain ⟨t, ht⟩ : ∃ t : ℂ, ⟪x₀ (e r₀), x (e r₀)⟫_ℂ = t * ⟪x₀ (e r₀), x₀ (e r₀)⟫_ℂ := ⟨_, (div_mul_cancel₀ _ (inner_self_ne_zero.2 t0)).symm⟩
    exact ⟨t, funext (e.surjective.forall.2 fun r => by_contra fun n => uniq (x - t • x₀) (C.sub_mem m (C.smul_mem t m₀)) (fun p h => by simp [d p h, d₀ p h]) r
      (sub_ne_zero.2 n) (by rw [Pi.sub_apply, Pi.smul_apply, inner_sub_right, inner_smul_right, ht, sub_self]))⟩
  · rintro ⟨t, rfl⟩
    exact ⟨C.smul_mem t m₀, fun p h => smul_eq_zero_of_right t (d₀ p h)⟩

end ArtinSoluble.X.F3
