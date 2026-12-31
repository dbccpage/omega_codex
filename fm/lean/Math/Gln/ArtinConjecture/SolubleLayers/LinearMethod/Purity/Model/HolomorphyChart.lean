import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Boundary.GoodTwists
namespace ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
open Chars Multivectors
open Blk (H twist IsSec)
variable {p N : ℕ} [Fact p.Prime] {C G G' V : Type} [CommGroup G] [TopologicalSpace G] [CompactSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [Fintype V] [DecidableEq V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)] (β : Multivectors.Blocks N C K) (loc : ∀ v, (K v)ˣ →ₜ* G)

theorem blk_eq (χ₀ ψ : Chars G C) (π : G →ₜ* G') (h : ∀ v, ψ.comp (loc v) = 1) : blk β loc (χ₀ * ψ) = blk β loc (χ₀ * (1 : Chars G' C).comp π) := by
  ext v i u
  simp [show ψ (loc v u) = 1 from DFunLike.congr_fun (h v) u]

variable {β loc}
set_option maxHeartbeats 600000 in
theorem exists_chart [Nonempty (Slot N K)] {z : Chars G C → ∀ δ : Multivectors.Blocks N C K, Multi δ} (h : IsAnalytic β loc z) (hp : p ≠ 2) (χ₀ : Chars G C)
    (π : G →ₜ* G') {δ : Chars G' C → Multivectors.Blocks N C K} (hδ : ∀ ψ, δ ψ = blk β loc (χ₀ * ψ.comp π)) {U : Set (Chars G' C)} (hU : Affinoid U) {χ} (hχ : χ ∈ U)
    (good : ∀ v, Multivectors.Good (δ χ v)) (R : Chars G' C → Chars G' C → Prop) (hR : ∀ θ θ', R θ θ' → ∀ v u, θ (π (loc v u)) = θ' (π (loc v u))) :
    ∃ M : Submonoid (Chars G' C → C), (∀ g, (∀ θ θ', R θ θ' → θ g = θ' g) → UnifLim M U fun θ => (θ g).1) ∧
      (∀ (v i x) {Y : Type} (f : ∀ η : (K v)ˣ →ₜ* Cˣ, H η → Y), ∃ s : ∀ θ, H (δ θ v i), IsSec M U s ∧ s χ = x ∧ ∀ θ θ', R θ θ' → f _ (s θ) = f _ (s θ')) ∧
      ∃ g : Chars G' C → C, g χ = 1 ∧ (∀ θ ∈ U, ∀ θ' ∈ U, R θ θ' → g θ = g θ') ∧ (∀ ψ, g ψ ≠ 0 → ∀ v, Multivectors.Good (δ ψ v)) ∧
        ∀ s : ∀ ψ, Position (δ ψ), (∀ a, IsSec M U (s · a)) → Approx U fun ψ => z (χ₀ * ψ.comp π) (δ ψ) fun a => g ψ • s ψ a := by
  classical
  obtain rfl := funext hδ
  have off v := (good v).1
  obtain ⟨M, mem⟩ : ∃ M : Submonoid (Chars G' C → C), ∀ {f}, f ∈ M ↔ f ∈ monomials G' C ∧ ∀ θ θ', R θ θ' → f θ = f θ' :=
    ⟨monomials G' C ⊓ ⟨⟨{f | ∀ θ θ', R θ θ' → f θ = f θ'}, fun a b θ θ' r => congrArg₂ (· * ·) (a θ θ' r) (b θ θ' r)⟩, fun _ _ _ => rfl⟩, Iff.rfl⟩
  have bd : UnifLim.Bdd M U := fun m h => hU.unif m (mem.1 h).1
  have up {f : Chars G' C → C} (h : UnifLim M U f) : UnifLim (monomials G' C) U f := h.comp hU.unif id (Set.mapsTo_id U) fun m h => .of_mem (mem.1 h).1
  have same {f : Chars G' C → C} (h : UnifLim M U f) {θ θ'} (m : θ ∈ U) (m' : θ' ∈ U) (r : R θ θ') : f θ = f θ' := eq_of_forall_dist_le fun ε hε => by
    obtain ⟨g, c, le⟩ := h ε hε
    have : g θ = g θ' := by
      clear le
      induction c with
      | single h => simp only [(mem.1 h).2 θ θ' r]
      | add _ _ a b => simp only [a, b]
    rw [dist_eq_norm]; exact Pow.sub_le (le θ m) (le θ' m') (by simp [this])
  let ρ (v) (ψ : Chars G' C) : Chars (K v)ˣ C := (χ₀ * ψ.comp π).comp (loc v)
  have eρ (v θ θ') (r : R θ θ') : ρ v θ = ρ v θ' := ContinuousMonoidHom.ext fun u => congrArg (χ₀ (loc v u) * ·) (hR θ θ' r v u)
  have aff (v) : Affinoid (ρ v '' U) := hU.affine (χ₀.comp (loc v)) (π.comp (loc v))
  have mono (g) (h : ∀ θ θ', R θ θ' → θ g = θ' g) : UnifLim M U fun θ => (θ g).1 := .of_mem (mem.2 ⟨⟨g, rfl⟩, fun θ θ' r => congrArg _ (h θ θ' r)⟩)
  have hρ (v) : ∀ m ∈ monomials (K v)ˣ C, UnifLim M U fun ψ => m (ρ v ψ) := by
    rintro _ ⟨u, rfl⟩
    exact (UnifLim.const (χ₀ (loc v u)).1).mul bd (mono _ fun θ θ' r => hR θ θ' r v u)
  have ex v i := (Blk.isFam_twist (aff v) (β v i) (.id _)).exists_sec hp (Set.mem_image_of_mem _ hχ) (off v i).2
  refine ⟨M, mono, fun v i x _ f => ?_, ?_⟩
  · suffices ∀ δ : Chars G' C → (K v)ˣ →ₜ* Cˣ, (δ = fun ψ => twist (β v i) (.id _) (ρ v ψ)) → ∀ x, ∃ s : ∀ θ, H (δ θ), IsSec M U s ∧ s χ = x ∧
      ∀ θ θ', R θ θ' → f _ (s θ) = f _ (s θ') from this (fun ψ => blk β loc (χ₀ * ψ.comp π) v i) rfl x
    rintro _ rfl x
    obtain ⟨s, h1, h2⟩ := ex v i x
    exact ⟨fun ψ => s (ρ v ψ), h1.comp bd _ (Set.mapsTo_image _ _) (hρ v), h2, fun θ θ' r => by beta_reduce; rw [eρ v θ θ' r]⟩
  obtain ⟨g, g1, g2, g3⟩ : ∃ g : Chars G' C → C, UnifLim M U g ∧ g χ ≠ 0 ∧ ∀ s : ∀ ψ : Chars G' C, Position (blk β loc (χ₀ * ψ.comp π)),
      (∀ a, IsSec M U (s · a)) → Approx U fun ψ => g ψ • z (χ₀ * ψ.comp π) _ (s ψ) := by
    obtain ⟨g, hg, k⟩ := h.chart _ aff (ρ · χ) (fun v => ⟨χ, hχ, rfl⟩) off
    choose w hw using fun a : Slot N K => AnalyticCoordinates.exists_coords (M := M) (δ := fun ψ => blk β loc (χ₀ * ψ.comp π) a.1 a.2.1) hp
      (((Blk.isFam_twist (aff a.1) (β a.1 a.2.1) (.id _)).isSec_zero.comp bd _ (Set.mapsTo_image _ _) (hρ a.1)).isFam) hχ (off a.1 a.2.1)
    choose b b1 b2 using fun (a : Slot N K) σ => ex a.1 a.2.1 (w a σ)
    choose d d1 d2 d3 using fun a => hw a (fun σ ψ => b a σ (ρ a.1 ψ)) (fun σ => (b1 a σ).comp bd _ (Set.mapsTo_image _ _) (hρ a.1)) (b2 a)
    have a1 := UnifLim.prod bd .univ fun v _ => (hg v).1.unif.comp bd (ρ v) (Set.mapsTo_image _ _) (hρ v)
    have a2 := UnifLim.prod bd .univ fun a _ => d1 a
    have a0 := a1.mul bd a2
    refine ⟨fun ψ => (∏ v, g v (ρ v ψ)) * ∏ a, d a ψ, a0, ?_, fun s hs => ?_⟩
    · simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff]
      exact ⟨fun v _ => (hg v).2.1, fun a _ => d2 a⟩
    choose c c1 c2 using fun a => d3 a (s · a) (hs a)
    choose f _ f1 f2 using fun r : ∀ a : Slot N K, Emb p (K a.1) => k (fun a => b a (r a)) fun a => b1 a _
    have a3 (r : ∀ a : Slot N K, Emb p (K a.1)) := UnifLim.prod hU.unif .univ fun a _ => up (c1 a (r a))
    have a4 (r) := ((f1 r _ (hU.affine χ₀ π) (Set.forall_mem_image.2 fun ψ m _ => ⟨ψ, m, rfl⟩)).affine hU χ₀ π fun ψ m => ⟨ψ, m, rfl⟩).unif
    refine (UnifLim.sum .univ fun r _ => (a3 r).mul hU.unif (a4 r)).approx.congr fun ψ m => ?_
    beta_reduce
    rw [mul_smul, ← algebraMap_smul C (∏ a, d a ψ), map_prod, ← MultilinearMap.map_smul_univ, funext fun a => c2 a ψ m,
      MultilinearMap.map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(f2 r _ fun _ => ⟨ψ, m, rfl⟩).2, mul_smul_comm]
    exact congrArg _ ((z _ (blk β loc (χ₀ * ψ.comp π))).map_smul_univ _ _).symm
  obtain ⟨f, f1, f2, f3, f4⟩ := BoundaryIdentity.exists_good β loc good
  have a := (UnifLim.const (g χ)⁻¹).mul hU.unif (f1.affine χ₀ π U hU).unif
  refine ⟨fun ψ => (g χ)⁻¹ * f (χ₀ * ψ.comp π) * g ψ, by simp [f2, g2], fun θ m θ' m' r => ?_,
    fun ψ n => f4 _ (right_ne_zero_of_mul (left_ne_zero_of_mul n)), fun s hs => ?_⟩
  · simp only [same g1 m m' r, f3 (χ₀ * θ.comp π) (χ₀ * θ'.comp π) fun v => DFunLike.congr_fun (eρ v θ θ' r)]
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := Slot N K))
  have b := ((UnifLim.prod hU.unif (.range n) fun _ _ => a.mul hU.unif (up g1)).mul hU.unif (a.mul hU.unif (g3 s hs).unif)).approx
  refine b.congr fun ψ _ => ?_
  simp only [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, e, Finset.card_range, pow_succ, smul_eq_mul, mul_assoc]

end ArtinSoluble.L.Purity₂.Mod.HolomorphyAverages
