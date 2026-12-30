import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.FarTwistDensity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedVanishing
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {z : Chars G C → ∀ δ : Blocks N A K, Multi δ} {E : Edge p G}

theorem enum_bijective (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] :
    (Function.uncurry (enum K)).Bijective ∧ ∀ t j, side (enum K t j) = t := by
  have len (t) : (cmType K t).toList.length = half K := (Finset.length_toList _).trans (AnalyticCoordinates.card_cmType K t)
  have e (t j) : enum K t j = (cmType K t).toList[j.1]'(j.2.trans_eq (len t).symm) := List.getD_eq_getElem _ _ _
  have sd (t j) : side (enum K t j) = t := by
    have : enum K t j ∈ cmType K t := by rw [e]; exact Finset.mem_toList.1 (List.getElem_mem _)
    simpa [cmType] using this
  refine ⟨⟨?_, fun σ => ?_⟩, sd⟩
  · rintro ⟨t, i⟩ ⟨s, j⟩ (h : enum K t i = enum K s j)
    obtain rfl : t = s := by rw [← sd t i, h, sd]
    rw [e, e, (Finset.nodup_toList _).getElem_inj_iff] at h
    rw [Fin.ext h]
  · obtain ⟨j, lt, h⟩ := List.getElem_of_mem (a := σ) (l := (cmType K (side σ)).toList) (by simp [cmType])
    exact ⟨⟨side σ, j, len _ ▸ lt⟩, (e _ _).trans h⟩

theorem IsAnalytic.coset (h : IsAnalytic β loc z) (hp : p ≠ 2) (χ₀ : Chars G C) (π : G →ₜ* G') {δ : Chars G' C → Blocks N A K}
    (hδ : ∀ ψ, δ ψ = blk β loc (χ₀ * ψ.comp π)) {U : Set (Chars G' C)} (hU : Affinoid U) {χ} (hχ : χ ∈ U) (off : ∀ v i, Off (δ χ v i)) :
    ∃ g : Chars G' C → C, Approx U g ∧ g χ ≠ 0 ∧ (∀ ψ ∈ U, g ψ ≠ 0 → ∀ v i, Off (δ ψ v i)) ∧ ∀ s : ∀ ψ, Position (δ ψ),
      (∀ a, IsSec (monomials G' C) U (s · a)) → Approx U fun ψ => g ψ • z (χ₀ * ψ.comp π) _ (s ψ) := by
  classical
  obtain rfl := funext hδ
  let ρ (v) (ψ : Chars G' C) : Chars (K v)ˣ C := (χ₀ * ψ.comp π).comp (loc v)
  have aff (v) : Affinoid (ρ v '' U) := hU.affine (χ₀.comp (loc v)) (π.comp (loc v))
  have hρ (v) : ∀ m ∈ monomials (K v)ˣ C, UnifLim (monomials G' C) U fun ψ => m (ρ v ψ) := by
    rintro _ ⟨u, rfl⟩
    exact ((Hol.apply (C := C) (loc v u)).affine χ₀ π U hU).unif
  obtain ⟨g, hg, k⟩ := h.chart _ aff (ρ · χ) (fun v => ⟨χ, hχ, rfl⟩) off
  choose w hw using fun a : Slot N K => AnalyticCoordinates.exists_coords (M := monomials G' C) (δ := fun ψ => blk β loc (χ₀ * ψ.comp π) a.1 a.2.1) hp
    (((Blk.isFam_twist (aff a.1) (β a.1 a.2.1) (.id _)).isSec_zero.comp hU.unif _ (Set.mapsTo_image _ _) (hρ a.1)).isFam) hχ (off a.1 a.2.1)
  choose b b1 b2 using fun (a : Slot N K) σ => (Blk.isFam_twist (aff a.1) (β a.1 a.2.1) (.id _)).exists_sec hp
    (Set.mem_image_of_mem _ hχ) (off a.1 a.2.1).2 (w a σ)
  choose d d1 d2 d3 using fun a => hw a (fun σ ψ => b a σ (ρ a.1 ψ)) (fun σ => (b1 a σ).comp hU.unif _ (Set.mapsTo_image _ _) (hρ a.1)) (b2 a)
  have a1 := UnifLim.prod hU.unif .univ fun v _ => (hg v).1.unif.comp hU.unif (ρ v) (Set.mapsTo_image _ _) (hρ v)
  have a2 := UnifLim.prod hU.unif .univ fun a _ => d1 a
  have a0 := (a1.mul hU.unif a2).approx
  refine ⟨fun ψ => (∏ v, g v (ρ v ψ)) * ∏ a, d a ψ, a0, ?_, fun ψ m ne v => ?_, fun s hs => ?_⟩
  · simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
    exact ⟨fun v _ => (hg v).2.1, fun a _ => d2 a⟩
  · simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at ne
    exact (hg v).2.2 (ρ v ψ) ⟨ψ, m, rfl⟩ (ne.1 v (Finset.mem_univ v))
  choose c c1 c2 using fun a => d3 a (s · a) (hs a)
  choose f _ f1 f2 using fun r : ∀ a : Slot N K, Emb p (K a.1) => k (fun a => b a (r a)) fun a => b1 a _
  have a3 (r : ∀ a : Slot N K, Emb p (K a.1)) := UnifLim.prod hU.unif .univ fun a _ => c1 a (r a)
  have a4 (r) := ((f1 r _ (hU.affine χ₀ π) (Set.forall_mem_image.2 fun ψ m _ => ⟨ψ, m, rfl⟩)).affine hU χ₀ π fun ψ m => ⟨ψ, m, rfl⟩).unif
  refine (UnifLim.sum .univ fun r _ => (a3 r).mul hU.unif (a4 r)).approx.congr fun ψ m => ?_
  beta_reduce
  rw [mul_smul, ← algebraMap_smul A (∏ a, d a ψ), map_prod, ← MultilinearMap.map_smul_univ, funext fun a => c2 a ψ m,
    MultilinearMap.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(f2 r _ fun _ => ⟨ψ, m, rfl⟩).2, mul_smul_comm]
  exact congrArg _ ((z _ (blk β loc (χ₀ * ψ.comp π))).map_smul_univ _ _).symm

theorem IsAnalytic.fibre (h : IsAnalytic β loc z) (hp : p ≠ 2) (χ₀ : Chars G C) (off : ∀ v i, Off (blk β loc χ₀ v i)) {π : G →ₜ* G'}
    (hπ : ∀ v u, π (loc v u) = 1) (x : Position (blk β loc χ₀)) :
    Hol (fun ψ : Chars G' C => z (χ₀ * ψ.comp π) _ x) ∧ ∃ M, ∀ ψ : Chars G' C, ‖z (χ₀ * ψ.comp π) _ x‖ ≤ M := by
  have e (ψ : Chars G' C) (v) : (χ₀ * ψ.comp π).comp (loc v) = χ₀.comp (loc v) := ContinuousMonoidHom.ext fun u =>
    show χ₀ (loc v u) * ψ (π (loc v u)) = χ₀ (loc v u) by rw [hπ, map_one, mul_one]
  obtain ⟨g, hg, k⟩ := h.chart _ (fun v => .singleton (χ₀.comp (loc v))) (fun v => χ₀.comp (loc v)) (fun _ => rfl) off
  choose s s1 s2 using fun a : Slot N K => (Blk.isFam_twist (.singleton (χ₀.comp (loc a.1))) (β a.1 a.2.1) (.id _)).exists_sec hp
    (Set.mem_singleton _) (off a.1 a.2.1).2 (x a)
  obtain ⟨f, M, f1, f2⟩ := k s s1
  have key (ψ : Chars G' C) : z (χ₀ * ψ.comp π) _ x = (∏ v, g v (χ₀.comp (loc v)))⁻¹ • f (χ₀ * ψ.comp π) := by
    rw [eq_inv_smul_iff₀ (Finset.prod_ne_zero_iff.2 fun v _ => (hg v).2.1), (f2 _ (e ψ)).2]
    obtain rfl : (fun a => s a (χ₀.comp (loc a.1))) = x := funext s2
    exact congrArg (fun ρ : ∀ v, Chars (K v)ˣ C => (∏ v, g v (ρ v)) •
      z (χ₀ * ψ.comp π) (fun v i => twist (β v i) (.id _) (ρ v)) fun a => s a (ρ a.1)) (funext (e ψ)).symm
  simp only [key]
  exact ⟨fun U hU => (Approx.const _).smul hU
    ((f1 _ (hU.affine χ₀ π) (Set.forall_mem_image.2 fun ψ _ => e ψ)).affine hU χ₀ π fun ψ m => ⟨ψ, m, rfl⟩),
    _, fun ψ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (f2 _ (e ψ)).1 (norm_nonneg _))⟩

variable (C β) in
theorem eventually_good {v} (hE : Blk.IsLocal E (loc v)) : ∀ᶠ χ in E.near C, Good (blk β loc χ v) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  refine (eventually_all.2 fun i => (hE.near (β v i) 2).mono fun χ h => ?_).and ?_
  · have := (h (blk β loc χ v i) fun u _ => by rw [Blk.twist_apply, Algebra.smul_def, mul_comm]).avoids
    exact ⟨fun m _ => (this m).1, fun m _ => (this m).2⟩
  suffices ∀ k : Fin N → ℕ, k ≠ 0 → ∀ᶠ χ in E.near C, Blk.AvoidsH2Collisions (∏ i, blk β loc χ v i ^ k i) from
    ((Set.finite_Iic fun _ : Fin N => 2 ^ (N * half (K v))).eventually_all.2 fun k _ => eventually_imp_distrib_left.2 (this k)).mono fun _ h k a b => h k b a
  intro k k0
  obtain ⟨φ, e⟩ : ∃ φ : G →ₜ* G, ∀ g, φ g = g ^ ∑ i, k i := ⟨⟨powMonoidHom _, continuous_pow _⟩, fun _ => rfl⟩
  have hφ : E.IsHom E φ := .of_mul (fun d h => e d ▸ pow_mem h _) (a := (∑ i, k i : ℕ))
    (Nat.cast_ne_zero.2 (by simpa [funext_iff] using k0)) fun d _ => by rw [e, map_pow, toAdd_pow, nsmul_eq_mul]
  refine ((hφ.tendsto C).eventually (hE.near (∏ i, β v i ^ k i) 2)).mono fun χ h m _ => ((h _ fun u _ => ?_).avoids m).2
  let ev : ((K v)ˣ →ₜ* Aˣ) →* A := ⟨⟨fun δ => δ u, rfl⟩, fun _ _ => rfl⟩
  change ev _ = (χ (φ (loc v u)) : C) • ev _
  rw [Algebra.smul_def, mul_comm, e, map_pow, Units.val_pow_eq_pow_val, ← Finset.prod_pow_eq_pow_sum]
  simp only [map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]; rfl

theorem NearHol.holNear {f : Chars G C → A} (h : NearHol E f) : E.HolNear f :=
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  h.imp fun c h => Edge.HolAt.mono (c := c) h c.le_succ

theorem NearBdd.eq_zero {f : Chars G C → A} (h : NearBdd E f) (δ : Chars G C)
    (e : ∀ ξ, IsOfFinOrder ξ → ∃ᶠ n in atTop, ∀ ζ : Roots p C, f (E.θ ζ n * (δ * ξ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 := 
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  Edge.OverFun.eq_zero_of_θ ⟨h.1.holNear, h.2⟩ δ e

theorem NearHol.eq_zero {f : Chars G C → A} (h : NearHol E f) (full : Blk.Full loc) (k : ℕ) (ζ : Roots p ℂ_[p])
    (e : E.Far fun n δ => (∀ v, High k ((E.θ ζ n * δ).comp (loc v))) → f (up C (E.θ ζ n * δ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  obtain ⟨c, ind, hc⟩ := AnalyticCoordinates.exists_forms full
  refine h.holNear.eq_zero_of_positive ind (k + 1) ζ fun r r1 => (e r r1).mono fun n h ev δ m pos => h ev δ m fun v σ => ?_
  rw [← hc, logForm_mul p, logForm_of_finOrder _ (E.isOfFinOrder_θ ζ n), zero_add]
  exact pos _

end ArtinSoluble.L.Multivectors
