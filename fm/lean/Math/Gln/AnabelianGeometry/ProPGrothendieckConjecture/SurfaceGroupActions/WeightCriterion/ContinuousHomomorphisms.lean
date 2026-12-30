import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Descent

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
def continuousHomSubmodule₂ (O : Subgroup Y.Q) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {l | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l}
  zero_mem' := ⟨continuousOn_const, continuousOn_const, rfl, fun _ _ _ _ => by simp⟩
  add_mem' := fun {l m} a b => ⟨a.1, a.2.1.add b.2.1, rfl, fun u hu v hv => ⟨by simp, by
    simp only [Pi.add_apply, (a.2.2.2 u hu v hv).2, (b.2.2.2 u hu v hv).2]; ring⟩⟩
  smul_mem' := fun c l a => ⟨a.1, a.2.1.const_smul c, rfl, fun u hu v hv => ⟨by simp, by
    simp only [Pi.smul_apply, smul_eq_mul, (a.2.2.2 u hu v hv).2]; ring⟩⟩
def weightGenerators (Z : Ac Y) (A : Subgroup Z.E) (O : Subgroup Y.Q) (k : ℕ) : Set (Y.Q → ℂ_[p]) := {l | NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧
  Z.HoldsNearOne A fun e => ∀ u ∈ O, Z.κ e u ∈ O ∧ l (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • l u}
theorem continuous_kappa_apply₄ (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  have := Z.con.1
  rw [‹Z.j ∘ _ = _›]; fun_prop
theorem kappa_mem_of_comap_j_eq {U : OpenSubgroup Z.E} {O : Subgroup Y.Q} (h : U.toSubgroup.comap Z.j = O) {e} (he : e ∈ U) {u} (hu : u ∈ O) : Z.κ e u ∈ O := by
  subst h
  show Z.j _ ∈ U
  rw [(Z.inn _ _).1]
  exact mul_mem (mul_mem he hu) (inv_mem he)
theorem exists_finite_fixing_subset_image_pi (W : UnramifiedBaseExtension Z) (U : OpenSubgroup Z.E) : ∃ S : Set W.X.Ω, S.Finite ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup S, ∃ e ∈ U, W.π e = s := by
  have o : IsOpen ((U.toSubgroup.map W.π).comap W.π : Set Z.E) := Subgroup.isOpen_mono (Subgroup.le_comap_map _ _) U.isOpen
  obtain ⟨t, ht⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o.isClosed_compl.isCompact) (fun z : W.X.Ω => {e | W.π e z = z})
    (fun z => Subgroup.isClosed_of_isOpen ((MulAction.stabilizer W.X.Au z).comap W.π) (W.con z)) (by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro e ⟨a, b⟩
      refine a ⟨1, one_mem _, ?_⟩
      ext z
      simpa using (Set.mem_iInter.1 b z).symm)
  refine ⟨t ∪ W.S, t.finite_toSet.union W.fin.1, fun s hs => ?_⟩
  rw [Fx_union_eq_inf, ← W.rng.1] at hs
  obtain ⟨h1, e, rfl⟩ := hs
  by_contra n
  exact Set.eq_empty_iff_forall_notMem.1 ht e ⟨n, Set.mem_iInter₂.2 fun z hz => mem_pointwiseFixer_iff.1 h1 z hz⟩
theorem isOpen_comap_pi_fixing (W : UnramifiedBaseExtension Z) {S : Set W.X.Ω} (h : S.Finite) : IsOpen ((W.X.PointwiseFixingSubgroup S).comap W.π : Set Z.E) := by
  convert h.isOpen_biInter fun z _ => W.con z
  ext e; simp [mem_pointwiseFixer_iff]
theorem zC_units_ne_zero (u : ℤ_[p]ˣ) : zC p u ≠ 0 := (u.isUnit.map _).ne_zero
theorem smul_zC (σ : padicAbsGaloisGroup p) (a : ℤ_[p]) : σ • zC p a = zC p a := padicAbsGalois_smul_algebraMap σ (a : ℚ_[p])
theorem galois_smul_sum_zC_mul {ι : Type} [Fintype ι] (σ : padicAbsGaloisGroup p) (a : ι → ℤ_[p]) (v : ι → ℂ_[p]) : σ • ∑ i, zC p (a i) * v i = ∑ i, zC p (a i) * σ • v i :=
  (map_sum (MulSemiringAction.toRingHom _ ℂ_[p] σ) _ _).trans (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans (congrArg (· * _) (smul_zC σ (a i))))
variable {W : UnramifiedBaseExtension Z} {O : Subgroup Y.Q} {h : ℕ} {x : Ix h → Y.Q} {U T ρ} {V : W.X.ValuationRings}
theorem pr_smul_kappa_inv_eq_sum (r : W.IsHomActionMatrix O x U T ρ) {e} (he : e ∈ U) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (i) :
    Z.pr e • l (Z.κ e⁻¹ (x i)) = ∑ j, zC p (ρ (W.π e) (finSumFinEquiv i) j) * Z.pr e • l (x (finSumFinEquiv.symm j)) := by
  rw [r.2.2.2.2.2 e he l z i, galois_smul_sum_zC_mul, ← finSumFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
theorem sum_coefficient_mul_smul_eq_mul_char_zpow_key (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf O x) (r : W.IsHomActionMatrix O x U T ρ) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) (k : ℕ) : l ∈ weightGenerators Z (W.De V) O k ↔
    EventuallyInStabilizer W.X V fun s => ∀ i, ∑ j, zC p (ρ s i j) * W.X.res s • l (x (finSumFinEquiv.symm j)) = l (x (finSumFinEquiv.symm i)) * zC p (W.X.χ s) ^ (-k : ℤ) := by
  have pr : ∀ e, W.X.res (W.π e) = Z.pr e := fun e => by rw [W.rng.2.2]; rfl
  have ch : ∀ e, W.X.χ (W.π e) = padicCyclotomicChar (Z.pr e) := fun e => by rw [W.rng.2.2]; rfl
  have xO : ∀ i, x i ∈ O := fun i => by obtain ⟨-, w, a, -⟩ := y; rw [a]; exact (w i).2
  constructor
  · rintro ⟨-, U', a⟩
    obtain ⟨S, f, b⟩ := exists_finite_fixing_subset_image_pi W (U ⊓ U')
    refine ⟨S, f, fun s hs v i => ?_⟩
    obtain ⟨e, he, rfl⟩ := b s hs
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    have c := (a e v he.2 _ (kappa_mem_of_comap_j_eq r.2.2.2.1 (inv_mem he.1) (xO i))).2
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at c
    rw [pr, ch, ← pr_smul_kappa_inv_eq_sum r he.1 z, Equiv.symm_apply_apply, c, zpow_neg, zpow_natCast, mul_comm, inv_mul_cancel_left₀ (pow_ne_zero _ (zC_units_ne_zero _))]
  · rintro ⟨S, f, a⟩
    refine ⟨z, U ⊓ ⟨_, isOpen_comap_pi_fixing W f⟩, fun e v he u hu => ⟨kappa_mem_of_comap_j_eq r.2.2.2.1 he.1 hu, ?_⟩⟩
    obtain ⟨n, b⟩ := ((sy p Y O).2 h x y).2.2.2 _ (kappa_mem_of_comap_j_eq r.2.2.2.1 he.1 hu)
    have m := fun u => kappa_mem_of_comap_j_eq r.2.2.2.1 (inv_mem he.1) (u := u)
    have c := b (l ∘ Z.κ e⁻¹) ⟨z.1, z.2.1.comp (continuous_kappa_apply₄ _).continuousOn m, rfl, fun u hu v hv => ⟨by simp, by
      simpa using (z.2.2.2 _ (m u hu) _ (m v hv)).2⟩⟩
    rw [Function.comp_apply, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply] at c
    rw [c, b l z, galois_smul_sum_zC_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have d := a _ he.2 v (finSumFinEquiv i)
    rw [pr, ch, ← pr_smul_kappa_inv_eq_sum r he.1 z, Equiv.symm_apply_apply] at d
    rw [Function.comp_apply, d, zpow_neg, zpow_natCast]
    have := pow_ne_zero k (zC_units_ne_zero (padicCyclotomicChar (Z.pr e)))
    field_simp
theorem eventuallyInStabilizer_forall_iff {ι : Type} [Finite ι] {X : ClosedCurveField p} {V : X.ValuationRings} {R : ι → X.Au → Prop} : (EventuallyInStabilizer X V fun s => ∀ j, R j s) ↔ ∀ j, EventuallyInStabilizer X V (R j) := by
  refine ⟨fun a j => a.mono fun _ b => b j, fun a => ?_⟩
  choose S f b using a
  exact ⟨⋃ j, S j, Set.finite_iUnion f, fun s hs v j => b j s (pointwiseFixer_antitone (Set.subset_iUnion S j) hs) v⟩
theorem mem_weightGenerators_iff_eventuallyInStabilizer (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf O x) (r : W.IsHomActionMatrix O x U T ρ) {l : Fin (h + h) → _} (z : ∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (l j)) (k : Fin (h + h) → ℕ) {P : Matrix _ _ ℂ_[p]}
    (hP : ∀ i j, P i j = l j (x (finSumFinEquiv.symm i))) : (∀ j, l j ∈ weightGenerators Z (W.De V) O (k j)) ↔
    EventuallyInStabilizer W.X V fun s => (ρ s).map (zC p) * P.map (W.X.res s • ·) = P * Matrix.diagonal fun j => zC p (W.X.χ s) ^ (-k j : ℤ) := by
  simp only [sum_coefficient_mul_smul_eq_mul_char_zpow_key sy y r (z _), ← eventuallyInStabilizer_forall_iff, ← Matrix.ext_iff, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Matrix.map_apply, hP]
  exact ⟨fun a => a.mono fun _ b i j => b j i, fun a => a.mono fun _ b i j => b j i⟩
theorem exists_zc_one_apply_eq (sy : SystemsCocyclesSecondHomology) (y : Y.IsSurfaceSystemOf O x) (w : Fin (h + h) → ℂ_[p]) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ ∀ i, w i = l (x (finSumFinEquiv.symm i)) := by
  obtain ⟨-, a, b, -⟩ := (sy p Y O).2 h x y
  obtain ⟨ψ, c, z, d, e⟩ := (a 1 0 (by simp) (w ∘ finSumFinEquiv)).1 (by simp [SeriesGrowthTranscendence.sy])
  have f := (b ψ c 1 0 z (continuousHomSubmodule₂ O).zero_mem d).1
  refine ⟨c, ⟨continuousOn_const, z.2.1, rfl, fun u hu v hv => ⟨by simp, ?_⟩⟩, fun i => ?_⟩
  · rw [(z.2.2.2 u hu v hv).2, f hu]
  · simpa using (congrFun e (finSumFinEquiv.symm i)).symm
end
end ProPGrothendieck.SurfaceActionWeightCriterion
