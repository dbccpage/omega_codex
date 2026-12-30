import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.SplitInAllDirections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Module Submodule PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology
section
variable {V A R S : Type} [Group V] [TopologicalSpace V] [CommRing A] [TopologicalSpace A] [CommRing R] [CommRing S] {ι : A →+* R} {ψ : V →* A}
theorem ringHom_comp_mem_cocycleImageSpan (κ : R →+* S) {f : V → R} (m : f ∈ cocycleImageSpan ι ψ) : κ ∘ f ∈ cocycleImageSpan (κ.comp ι) ψ := by
  induction m using span_induction with
  | mem _ h => obtain ⟨c, m, rfl⟩ := h; exact subset_span ⟨c, m, rfl⟩
  | zero => convert Submodule.zero_mem _; funext; simp
  | add _ _ _ _ a b => convert add_mem a b; funext; simp
  | smul r _ _ a => convert smul_mem _ (κ r) a; funext; simp
theorem exists_lift_cocycleImageSpan_of_surjective {κ : R →+* S} (s : Function.Surjective κ) {f : V → S} (m : f ∈ cocycleImageSpan (κ.comp ι) ψ) : ∃ F ∈ cocycleImageSpan ι ψ, κ ∘ F = f := by
  induction m using span_induction with
  | mem _ h => obtain ⟨c, m, rfl⟩ := h; exact ⟨_, subset_span ⟨c, m, rfl⟩, rfl⟩
  | zero => exact ⟨0, zero_mem _, funext fun _ => by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨F, a, rfl⟩ := a
    obtain ⟨F', b, rfl⟩ := b
    exact ⟨_, add_mem a b, funext fun _ => by simp⟩
  | smul r _ _ a =>
    obtain ⟨F, a, rfl⟩ := a
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, smul_mem _ r a, funext fun _ => by simp⟩
theorem powerSeries_coeff_one_mul₃ (a b : R⟦X⟧) : coeff 1 (a * b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]
theorem coeff_zero_one_mem_continuousWithDenominator {P K : Type} [CommRing P] [IsDomain P] [TopologicalSpace P] [IsTopologicalRing P] [Field K] [Algebra P K] [IsFractionRing P K] [IsTopologicalRing A] {e : A →+* P⟦X⟧}
    (c : ∀ k, Continuous fun f => coeff k (e f)) {F : V → K⟦X⟧} (m : F ∈ cocycleImageSpan ((PowerSeries.map (algebraMap P K)).comp e) ψ) : (fun y => constantCoeff (F y)) ∈ continuousWithDenominator P K V ∧ (fun y => coeff 1 (F y)) ∈ continuousWithDenominator P K V := by
  induction m using span_induction with
  | mem _ h => obtain ⟨b, m, rfl⟩ := h; exact ⟨by convert algebraMap_comp_mem_continuousWithDenominator ((c 0).comp (mem_Zc_iff_continuous_cocycle.1 m).1); simp; rfl, by convert algebraMap_comp_mem_continuousWithDenominator ((c 1).comp (mem_Zc_iff_continuous_cocycle.1 m).1); simp⟩
  | zero => exact ⟨by convert Submodule.zero_mem _; simp, by convert Submodule.zero_mem _; simp⟩
  | add _ _ _ _ a b => exact ⟨by convert add_mem a.1 b.1; simp, by convert add_mem a.2 b.2; simp⟩
  | smul r _ _ a => exact ⟨by convert smul_mem _ (constantCoeff r) a.1; simp, by convert add_mem (smul_mem _ (constantCoeff r) a.2) (smul_mem _ (coeff 1 r) a.1); simp [powerSeries_coeff_one_mul₃]⟩
end
variable {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (u : IsUniversalSurfaceCharacter x χ) (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) (f2 : ∀ w, mu MvPowerSeries.X w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w)
include u f1
theorem exists_map_X_ne_zero_of_ne_one {R : Type} [CommRing R] {e : SurfacePowerSeriesRing p h →+* R} {y : O} (n : e (χ y) ≠ 1) : ∃ i, e (MvPowerSeries.X i) ≠ 0 := by
  by_contra! z
  obtain ⟨α, a⟩ := f1 y
  have := congrArg e (a _ (.id _) continuous_id _ (character_sub_one_mem_Zc u.2.2.1))
  exact n (by simpa [u.2.2.2, z, sub_eq_zero] using this)
include f2 in
theorem gram_det_ne_zero_of_linked_blocks (bk : LinkedBlocksStatement) {K N I : Type} [Field K] [Group N] [Fintype I] (a : N →* MulAut O) (ca : ∀ g, Continuous (a g)) (aχ : ∀ g y, χ (a g y) = χ y) (jm : ∀ g, ∃ J t δ, IsSurfaceCohomologyMatrix x χ (a g) J t δ)
    (e : SurfacePowerSeriesRing p h →+* K⟦X⟧) {y0 : O} (h0 : constantCoeff (e (χ y0)) ≠ 1) {r : ℕ} (b : Fin r × I → O → K) (b1 : ∀ q, b q ∈ cocycleImageSpan (constantCoeff.comp e) χ) (li : LinearIndependent K fun q => commutatorValues K (.id O) (b q))
    (b3 : (cocycleImageSpan (constantCoeff.comp e) χ).map (commutatorValues K (.id O)) = span K (Set.range fun q => commutatorValues K (.id O) (b q))) (σ : N → I → Matrix (Fin r) (Fin r) K)
    (σ1 : ∀ g i c, g3π K (a g) (commutatorValues K (.id O) (b (c, i))) = ∑ d, σ g i c d • commutatorValues K (.id O) (b (d, i))) (σ2 : span K (Set.range σ) = ⊤)
    (lk : ∀ i l, Relation.ReflTransGen (fun i l => ∀ s : Fin r → O → K⟦X⟧, (∀ c, s c ∈ cocycleImageSpan e χ ∧ constantCoeff ∘ s c = b (c, i)) → ∃ g c, g3π K (a g) (commutatorValues K (.id O) fun y => coeff 1 (s c y)) -
      ∑ d, σ g i c d • commutatorValues K (.id O) (fun y => coeff 1 (s d y)) ∉ span K ((fun q => commutatorValues K (.id O) (b q)) '' {q | q.2 ≠ l})) i l) :
    ∃ (k : Fin ((2 * h - 2) ^ 2) → N) (t : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i j, ∃ J δ, IsSurfaceCohomologyMatrix x χ (a (k i) ∘ a (k j)) J (t i j) δ) ∧ t.det ≠ 0 := by
  classical
  let L := FractionRing K⟦X⟧
  let ι := algebraMap K⟦X⟧ L
  have inj := IsFractionRing.injective K⟦X⟧ L
  have nj : (MonoidHom.id O).range.Normal := by rw [MonoidHom.range_eq_top.2 Function.surjective_id]; infer_instance
  obtain ⟨i0, n0⟩ := exists_map_X_ne_zero_of_ne_one u f1 (e := constantCoeff.comp e) h0
  have cd : Fintype.card (Fin r × I) = 2 * h - 2 := by
    rw [← finrank_span_eq_card li, ← b3]
    exact (trace_eq_of_linearIndependent_cocycles u f1 f2 n0 _ fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj h0).2.1
  obtain ⟨t1, t2, t3⟩ := trace_eq_of_linearIndependent_cocycles u f1 f2 (e := ι.comp e) (i := i0) (fun z => n0 (by rw [RingHom.comp_apply, show e _ = 0 from inj (z.trans (map_zero _).symm), map_zero])) (commutatorValues L (.id O))
    fun f m => commutatorValues_eq_zero_iff_coboundary (twisted_cocycle_of_mem_cocycleImageSpan m) nj (y := y0) fun z => h0 (by rw [show e (χ y0) = 1 from inj (z.trans (map_one _).symm), map_one])
  choose B B1 B2 using fun q => exists_lift_cocycleImageSpan_of_surjective constantCoeff_surj (b1 q)
  have az : ∀ g q, B q ∘ a g ∈ cocycleImageSpan e χ := fun g q => comp_mem_cocycleImageSpan (a g).toMonoidHom (ca g) (aχ g) (B1 q)
  have pi := fun (R : Type) [CommRing R] g => action_commutatorValues (R := R) (j := .id O) (k' := a g) (a g) fun _ => rfl
  obtain ⟨l1, l2, l3⟩ := mem_span_powerSeries_of_mem_span_comp ι inj (fun q => commutatorValues _ (.id O) (B q)) (by simp only [← B2] at li; exact li)
  have sp : span L (Set.range fun q => ι ∘ commutatorValues _ (.id O) (B q)) = (cocycleImageSpan (ι.comp e) χ).map (commutatorValues L (.id O)) := eq_of_le_of_finrank_eq (span_le.2 (by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, ringHom_comp_mem_cocycleImageSpan ι (B1 q), rfl⟩)) (by rw [finrank_span_eq_card l1, cd, t2])
  obtain ⟨ρ, hρ⟩ := exists_matrix_rep_of_right_action l2 (fun g => g3π _ (a g)) (fun f => by rw [map_one]; rfl) (fun g g' f => by rw [map_mul]; rfl) fun g q => l3 _ (sp.ge ⟨_, ringHom_comp_mem_cocycleImageSpan ι (az g q), by rw [pi]; rfl⟩)
  have ρ0 : ∀ g, (ρ g).map constantCoeff = Matrix.blockDiagonal (σ g) := fun g => Matrix.ext fun q => Fintype.linearIndependent_iffₛ.1 li _ _ (by
    refine Eq.trans (funext fun w => ?_) ((σ1 g q.2 q.1).trans (by simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]))
    simpa [← B2, commutatorValues, g3π, LinearMap.funLeft_apply] using (congrArg constantCoeff (congrFun (hρ g q) w)).symm)
  have top := bk K L N I r ρ σ ρ0 σ2 fun i l => by
    refine Relation.ReflTransGen.mono ?_ _ _ (lk i l)
    intro i l k Z
    by_contra! z
    obtain ⟨g, c, k⟩ := k (fun c => B (c, i) - ∑ d, (X * C (Z c d) : K⟦X⟧) • B (d, l)) fun c => ⟨sub_mem (B1 _) (sum_mem fun d _ => smul_mem _ _ (B1 _)), funext fun y => by simp [← B2]⟩
    have s : ∀ c, (fun y => coeff 1 ((B (c, i) - ∑ d, (X * C (Z c d) : K⟦X⟧) • B (d, l)) y)) = (fun y => coeff 1 (B (c, i) y)) - ∑ d, Z c d • b (d, l) := fun c => funext fun y => by simp [← B2, powerSeries_coeff_one_mul₃]
    have s1 : g3π K (a g) (commutatorValues K (.id O) fun y => coeff 1 (B (c, i) y)) = ∑ q, Matrix.blockDiagonal (σ g) (c, i) q • commutatorValues K (.id O) (fun y => coeff 1 (B q y)) + ∑ q, coeff 1 (ρ g (c, i) q) • commutatorValues K (.id O) (b q) :=
      funext fun w => by simpa [← B2, ← ρ0, powerSeries_coeff_one_mul₃, Finset.sum_add_distrib, commutatorValues, g3π, LinearMap.funLeft_apply] using congrArg (coeff 1) (congrFun (hρ g (c, i)) w)
    have s2 : ∀ d, coeff 1 (ρ g (c, i) (d, l)) = ∑ f, Z c f * σ g l f d - ∑ f, σ g i c f * Z f d := fun d => congrFun (congrFun (z g) c) d
    refine k ?_
    convert sum_mem (t := Finset.univ.erase l) fun m t => sum_mem (t := Finset.univ) fun d _ => smul_mem _ (coeff 1 (ρ g (c, i) (d, m))) (subset_span (R := K)
      (Set.mem_image_of_mem (fun q => commutatorValues K (.id O) (b q)) (show (d, m) ∈ {q : Fin r × I | q.2 ≠ l} from Finset.ne_of_mem_erase t))) using 1
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ l)]
    simp only [s, map_sub, s1, map_sum, map_smul, σ1, s2, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul, Fintype.sum_prod_type_right (fun q => coeff 1 (ρ g (c, i) q) • _)]
    rw [Finset.sum_comm (f := fun d f => (Z c f * σ g l f d) • _), Finset.sum_comm (f := fun d f => (σ g i c f * Z f d) • _)]
    simp [Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
    abel
  obtain ⟨T, T1, T2⟩ := (span_top_iff_trace_gram_det_ne_zero (S := Set.range fun g => Matrix.toLin' ((ρ g).map ι)) ((finrank_fintype_fun_eq_card L).trans cd)).1 (by
    have := congrArg (Submodule.map (Matrix.toLin' (R := L) (m := Fin r × I) (n := Fin r × I)).toLinearMap) top
    rwa [map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this)
  choose k hk using T1
  choose J t δ j using jm
  refine ⟨k, .of fun i j => t (k i * k j), fun i l => ⟨_, _, by have := j (k i * k l); rwa [map_mul] at this⟩, fun z => T2 ?_⟩
  rw [← map_zero (ι.comp e), ← z, RingHom.map_det]
  congr 1
  ext i l
  have := t3 _ _ _ _ (j (k i * k l)) (aχ _) _ (fun q => ι ∘ B q) ((ρ (k i * k l)).map ι) (fun q => ⟨ringHom_comp_mem_cocycleImageSpan ι (B1 q), ringHom_comp_mem_cocycleImageSpan ι (az _ q)⟩) l1 cd fun q => funext fun w => by
    have := congrArg ι (congrFun (hρ (k i * k l) q) w)
    rw [pi] at this
    simpa [-map_mul, map_mul ι, commutatorValues, LinearMap.funLeft_apply] using this
  rw [Matrix.of_apply, ← hk, ← hk, End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq, Matrix.trace_mul_comm, ← Matrix.map_mul, ← map_mul, this]
  rfl
end ProPGrothendieck.IR
