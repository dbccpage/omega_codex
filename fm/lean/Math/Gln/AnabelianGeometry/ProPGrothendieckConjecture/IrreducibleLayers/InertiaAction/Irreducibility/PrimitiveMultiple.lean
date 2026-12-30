import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.Irreducibility

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix PowerSeries
theorem subalgebra_eq_top_of_centralizer_eq_bot {F : Type} [Field F] {r : ℕ} (A : Subalgebra F (Matrix (Fin r) (Fin r) F)) [IsSemisimpleModule A (Fin r → F)] (h : Subalgebra.centralizer F (A : Set (Matrix (Fin r) (Fin r) F)) = ⊥) : A = ⊤ := by
  classical
  refine top_unique fun b _ => ?_
  let f : Module.End (Module.End A (Fin r → F)) (Fin r → F) :=
    { toFun := (b *ᵥ ·)
      map_add' := mulVec_add b
      map_smul' := fun g v => by
        have e : ∀ v, LinearMap.toMatrix' (g.restrictScalars F) *ᵥ v = g v := fun v => by simp
        obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h.le (show LinearMap.toMatrix' (g.restrictScalars F) ∈ _ from fun a o => ext_iff_mulVec.2 fun v => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, e, e]; exact (g.map_smul ⟨a, o⟩ v).symm))
        change b *ᵥ g v = g (b *ᵥ v)
        rw [← e, ← e, mulVec_mulVec, mulVec_mulVec, ← hc, Algebra.commutes] }
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image fun j => Pi.single j 1)
  convert a.2
  ext i j
  simpa using congrFun (show b *ᵥ _ = a.1 *ᵥ _ from ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
variable {K L N : Type} [Field K] [Field L] [Algebra K⟦X⟧ L] [IsFractionRing K⟦X⟧ L] {r : ℕ}
variable (K) in
theorem exists_primitive_powerSeries_multiple {ι : Type} [Finite ι] {x : ι → L} (x0 : x ≠ 0) : ∃ (c : L) (y : ι → K⟦X⟧) (i : ι), (∀ j, algebraMap _ L (y j) = c * x j) ∧ y i = 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 x0
  have : Nonempty ι := ⟨k⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ValuationRing.valuation K⟦X⟧ L (x i)
  have i0 : x i ≠ 0 := fun o => hk (by simpa [o] using hi k)
  have : ∀ j, ∃ a : K⟦X⟧, algebraMap _ L a = (x i)⁻¹ * x j := fun j => (ValuationRing.mem_integer_iff K⟦X⟧ L _).1 (by
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j) zero_le)
  choose y h using this
  exact ⟨_, y, i, h, IsFractionRing.injective K⟦X⟧ L (by rw [h, inv_mul_cancel₀ i0, map_one])⟩
variable (L) in
omit [IsFractionRing K⟦X⟧ L] in
theorem exists_powerSeries_matrix_lift_mem_span {ρ : N → Matrix (Fin r) (Fin r) K⟦X⟧} {M : Matrix (Fin r) (Fin r) K} (h : M ∈ Submodule.span K (Set.range fun u => (ρ u).map constantCoeff)) :
    ∃ a : Matrix (Fin r) (Fin r) K⟦X⟧, a.map constantCoeff = M ∧ a.map (algebraMap _ L) ∈ Submodule.span L (Set.range fun u => (ρ u).map (algebraMap _ L)) := by
  induction h using Submodule.span_induction with
  | mem _ m => obtain ⟨u, rfl⟩ := m; exact ⟨_, rfl, Submodule.subset_span ⟨u, rfl⟩⟩
  | zero => exact ⟨0, by ext; simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨a, rfl, a2⟩ := a
    obtain ⟨b, rfl, b2⟩ := b
    exact ⟨a + b, by ext; simp, by convert add_mem a2 b2; ext; simp⟩
  | smul c _ _ a =>
    obtain ⟨a, rfl, a2⟩ := a
    exact ⟨(C c : K⟦X⟧) • a, by ext; simp, by convert Submodule.smul_mem _ (algebraMap K⟦X⟧ L (C c)) a2; ext; simp⟩
theorem exists_powerSeries_vector_lift_mem {ρ : N → Matrix (Fin r) (Fin r) K⟦X⟧} {z : Fin r → K} (h : ∀ w, vecMulVec z w ∈ Submodule.span K (Set.range fun u => (ρ u).map constantCoeff)) (W : Submodule L (Fin r → L))
    (s : ∀ u, ∀ x ∈ W, (ρ u).map (algebraMap _ L) *ᵥ x ∈ W) (n : W ≠ ⊥) : ∃ v : Fin r → K⟦X⟧, constantCoeff ∘ v = z ∧ algebraMap _ L ∘ v ∈ W := by
  obtain ⟨x, m, x0⟩ := W.ne_bot_iff.1 n
  obtain ⟨c, y, i, e, y1⟩ := exists_primitive_powerSeries_multiple K x0
  obtain ⟨a, a1, a2⟩ := exists_powerSeries_matrix_lift_mem_span L (h (Pi.single i 1))
  refine ⟨a *ᵥ y, funext fun j => ?_, ?_⟩
  · rw [Function.comp_apply, RingHom.map_mulVec, a1, vecMulVec_mulVec]
    simp [y1]
  · rw [show algebraMap _ L ∘ (a *ᵥ y) = a.map (algebraMap _ L) *ᵥ (c • x) from funext fun j => (RingHom.map_mulVec _ a y j).trans (by rw [show algebraMap _ L ∘ y = c • x from funext e])]
    have m' := W.smul_mem c m
    generalize a.map (algebraMap _ L) = b at a2
    induction a2 using Submodule.span_induction with
    | mem _ m => obtain ⟨u, rfl⟩ := m; exact s u _ m'
    | zero => simp
    | add _ _ _ _ a b => rw [add_mulVec]; exact add_mem a b
    | smul c _ _ a => rw [smul_mulVec]; exact W.smul_mem c a
theorem dualModulesReduction_holds : DualModulesReduction := by
  intro K L N _ _ _ _ _ r ρ ρ' B z z' hB hs hv
  have z0 : z ≠ 0 := by
    rintro rfl
    exact hv 0 (C ∘ z') (by ext; simp) (by ext; simp) (by simp)
  obtain ⟨i₀, z1⟩ := Function.ne_iff.1 z0
  have : Nonempty (Fin r) := ⟨i₀⟩
  let σ : N →* Matrix (Fin r) (Fin r) L := (algebraMap K⟦X⟧ L).mapMatrix.toMonoidHom.comp ρ
  have e : Subalgebra.toSubmodule (Algebra.adjoin L (Set.range σ)) = Submodule.span L (Set.range fun u => (ρ u).map (algebraMap _ L)) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun T : Submonoid (Matrix (Fin r) (Fin r) L) => Submodule.span L (T : Set (Matrix (Fin r) (Fin r) L))) (Submonoid.closure_eq (MonoidHom.mrange σ))
  have ms : ∀ u, σ u ∈ Algebra.adjoin L (Set.range σ) := fun u => Algebra.subset_adjoin ⟨u, rfl⟩
  generalize Algebra.adjoin L (Set.range σ) = A at e ms
  have ir : ∀ W : Submodule L (Fin r → L), (∀ u, ∀ x ∈ W, σ u *ᵥ x ∈ W) → W = ⊥ ∨ W = ⊤ := fun W s => by
    by_contra! n
    obtain ⟨v, v1, v2⟩ := exists_powerSeries_vector_lift_mem (fun w => (hs w).1) W s n.1
    obtain ⟨v', v3, v4⟩ := exists_powerSeries_vector_lift_mem (fun w => (hs w).2) (LinearMap.ker ((toBilin' (B.map (algebraMap _ L))).compl₂ W.subtype)) (fun u x m => LinearMap.ext fun y => by
      have := LinearMap.congr_fun m ⟨_, s u⁻¹ _ y.2⟩
      simp only [LinearMap.compl₂_apply, toBilin'_apply', Submodule.subtype_apply, LinearMap.zero_apply] at this ⊢
      rw [← hB u, Matrix.map_mul, Matrix.map_mul, mulVec_mulVec, mul_assoc, show (ρ u).map (algebraMap _ L) * σ u⁻¹ = 1 from (map_mul σ u u⁻¹).symm.trans (by simp), mul_one, ← mulVec_mulVec,
        transpose_map, dotProduct_mulVec, vecMul_transpose] at this
      exact this) (LinearMap.ker_ne_bot_of_finrank_lt (Subspace.dual_finrank_eq.trans_lt (Submodule.finrank_lt n.2)))
    refine hv v v' v1 v3 (IsFractionRing.injective K⟦X⟧ L ?_)
    have := LinearMap.congr_fun v4 ⟨_, v2⟩
    simp only [LinearMap.compl₂_apply, toBilin'_apply', Submodule.subtype_apply, LinearMap.zero_apply] at this
    rw [map_zero, RingHom.map_dotProduct, ← this]
    exact congrArg _ (funext (RingHom.map_mulVec _ B v))
  have : IsSimpleModule A (Fin r → L) := (isSimpleModule_iff _ _).2 ⟨fun W => by
    have := ir (W.restrictScalars L) fun u x m => W.smul_mem (⟨σ u, ms u⟩ : A) m
    simpa using this⟩
  rw [← e, subalgebra_eq_top_of_centralizer_eq_bot A (eq_bot_iff.2 fun d m => by_contra fun n => ?_)]
  · rfl
  have m' := sub_mem m (Subalgebra.algebraMap_mem _ (d i₀ i₀))
  have d0 : (d - algebraMap L _ (d i₀ i₀)) i₀ i₀ = 0 := by simp [algebraMap_matrix_apply]
  have n' : d - algebraMap L _ (d i₀ i₀) ≠ 0 := fun o => n (sub_eq_zero.1 o ▸ Subalgebra.algebraMap_mem _ _)
  generalize d - algebraMap L _ (d i₀ i₀) = b at m' d0 n'
  obtain ⟨c, y, ⟨i, j⟩, f, y1⟩ := exists_primitive_powerSeries_multiple K (x := fun q : Fin r × Fin r => b q.1 q.2) fun o => n' (Matrix.ext fun i j => congrFun o (i, j))
  have y0 : y (i₀, i₀) = 0 := IsFractionRing.injective K⟦X⟧ L (by rw [f, d0, mul_zero, map_zero])
  have k : ∀ k l, z i₀ * constantCoeff (y (k, l)) = (∑ t, constantCoeff (y (i₀, t)) * z t) * (Pi.single k 1 : Fin r → K) l := fun k l => by
    obtain ⟨a, a1, a2⟩ := exists_powerSeries_matrix_lift_mem_span L (hs (Pi.single k 1)).1
    have q : a * of (Function.curry y) = of (Function.curry y) * a := map_injective (IsFractionRing.injective K⟦X⟧ L) (by
      show Matrix.map _ _ = Matrix.map _ _
      rw [Matrix.map_mul, Matrix.map_mul, show (of (Function.curry y)).map (algebraMap _ L) = c • b from Matrix.ext fun i j => f (i, j), mul_smul_comm, smul_mul_assoc, m' _ (e.ge a2)])
    have := congrArg (fun M => M.map constantCoeff i₀ l) q
    simp only [Matrix.map_mul, a1, vecMulVec_mul, mul_vecMulVec, vecMulVec_apply, single_vecMul] at this
    simpa [mulVec, dotProduct] using this
  have k0 := k i₀ i₀
  have k1 := k i j
  rw [y0, map_zero, mul_zero, Pi.single_eq_same, mul_one] at k0
  rw [← k0, y1, map_one, mul_one, zero_mul] at k1
  exact z1 k1
end ProPGrothendieck.IR.LogKillsPowerClasses
