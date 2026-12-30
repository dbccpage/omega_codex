import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.NaturalityAndCount

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open AbsoluteGrothendieck.TowerFormsPoints (HyperplanePointSet orbitCountBound_holds₅)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms (div_mem_adjoin_ratios proportional_sum)
theorem sysDeg_le_card (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (Ω : Type) [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (n m : ℕ) (g : Fin n → M) (θ : Fin n → Ω) (f : Fin m → M)
    (Y : Finset (Fin n → Ω)) (hθ : AlgebraicIndependent k θ) (hm : 2 ≤ m) (hf : LinearIndependent k f)
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hadj : IntermediateField.adjoin k {z : M | ∃ i j : Fin m, z = f i / f j} = ⊤)
    (hz : ∀ φ ∈ HyperplanePointSet k g θ, ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    FunctionFieldAdelesRiemannRoch.sysDeg k f ≤ Y.card := by
  classical
  obtain ⟨hfin, hcard, -⟩ := orbitCountBound_holds₅ k M Ω n m g θ f hθ hf (by omega) hs
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  choose! r r1 la r2 using hz
  have hc : ∀ i, ∃ c : Fin n → k, ∑ j, algebraMap k M (c j) * g j = f i := fun i => by
    have a1 : f i ∈ Submodule.span k (Set.range g) := hs ▸ Submodule.subset_span ⟨i, rfl⟩
    simpa only [Algebra.smul_def] using (Submodule.mem_span_range_iff_exists_fun k).mp a1
  choose c hc using hc
  have hla : ∀ φ ∈ HyperplanePointSet k g θ, la φ ≠ 0 := fun φ hφ h0 => by
    refine hf.ne_zero ⟨0, by omega⟩ ?_
    rw [← hc]
    refine Finset.sum_eq_zero fun j _ => ?_
    have a1 := r2 φ hφ j
    rw [h0, zero_mul, map_eq_zero] at a1
    rw [a1, mul_zero]
  have hinj : Set.InjOn r (hfin.toFinset : Set (M →ₐ[k] Ω)) := fun φ hφ φ' hφ' e => by
    have hφ := hfin.mem_toFinset.mp hφ
    have hφ' := hfin.mem_toFinset.mp hφ'
    have a1 : ∀ i, φ (f i) = la φ / la φ' * φ' (f i) := fun i => by
      have a2 := proportional_sum g g φ φ' _ _ _ (r2 φ hφ) (e ▸ r2 φ' hφ') (c i)
      rw [hc] at a2
      rw [div_mul_eq_mul_div, eq_div_iff (hla φ' hφ'), mul_comm, a2]
    let S : IntermediateField k M :=
      (RingHom.eqLocusField (φ : M →+* Ω) (φ' : M →+* Ω)).toIntermediateField
        fun s => (φ.commutes s).trans (φ'.commutes s).symm
    have hS : ⊤ ≤ S := by
      rw [← hadj]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z ⟨i, j, rfl⟩
      change φ (f i / f j) = φ' (f i / f j)
      rw [map_div₀, map_div₀, a1, a1, mul_div_mul_left _ _ (div_ne_zero (hla φ hφ) (hla φ' hφ'))]
    exact AlgHom.ext fun a => hS (IntermediateField.mem_top (x := a))
  have hsub : hfin.toFinset.image r ⊆ Y := fun y hy => by
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hy
    exact r1 φ (hfin.mem_toFinset.mp hφ)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_of_injOn hinj
  omega

variable {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
theorem genus_bounds_of_few_hyperplane_points (hQ : CliffordRefinedBound k) {n m n0 b : ℕ} (g : Fin n → K) (θ : Fin n → Ω) (f : Fin m → K) (Y : Finset (Fin n → Ω))
    (E : IntermediateField k K) [Algebra.IsAlgebraic E K] (hθ : AlgebraicIndependent k θ) (hm : 5 ≤ m) (hf : LinearIndependent k f)
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hE : E = adjoin k {z : K | ∃ i j : Fin m, z = f i / f j}) (hY : Y.card < b) (hG : IsFunctionFieldOfGenus k E n0)
    (hz : ∀ φ : K →ₐ[k] Ω, ∑ j, θ j * φ (g j) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    (b < 2 * m → 2 * n0 ≤ b + 1) ∧ (b ≤ 2 * m → n0 < b) := by
  let i0 : Fin m := ⟨0, by omega⟩
  have h0 := hf.ne_zero i0
  have hm' : ∀ u ∈ Submodule.span k (Set.range f), u / f i0 ∈ E := fun u hu =>
    hE ▸ div_mem_adjoin_ratios f i0 h0 hu (Submodule.subset_span ⟨i0, rfl⟩)
  let F : Fin m → E := fun i => ⟨_, hm' (f i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  let G : Fin n → E := fun j => ⟨_, hm' (g j) (hs ▸ Submodule.subset_span ⟨j, rfl⟩)⟩
  let L : E →ₗ[k] K := (LinearMap.mulRight k (f i0)).comp E.val.toLinearMap
  have hL : Function.Injective L := fun a b e => Subtype.ext (mul_right_cancel₀ h0 e)
  have e1 : L ∘ F = f := funext fun i => div_mul_cancel₀ _ h0
  have e2 : L ∘ G = g := funext fun i => div_mul_cancel₀ _ h0
  have hF : LinearIndependent k F := LinearIndependent.of_comp L (e1.symm ▸ hf)
  have hS : Submodule.span k (Set.range F) = Submodule.span k (Set.range G) := Submodule.map_injective_of_injective hL (by
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, e1, e2, hs])
  have hadj : adjoin k {z : E | ∃ i j : Fin m, z = F i / F j} = ⊤ := by
    have a1 : adjoin k {z : K | ∃ i j : Fin m, z = f i / f j} ≤ (adjoin k {z : E | ∃ i j : Fin m, z = F i / F j}).map E.val := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, j, rfl⟩
      exact ⟨F i / F j, subset_adjoin _ _ ⟨i, j, rfl⟩, div_div_div_cancel_right₀ h0 _ _⟩
    refine top_le_iff.1 fun z _ => ?_
    obtain ⟨z', h1, h2⟩ := a1 (hE.le z.2)
    obtain rfl : z' = z := Subtype.ext h2
    exact h1
  obtain ⟨q1, q2⟩ := hQ E n0 m F hG hm hF hadj
  obtain ⟨i1, i2, i3, -⟩ := hG
  have := sysDeg_le_card k E Ω n m G θ F Y hθ (by omega) hF hS hadj fun φ hφ => by
    obtain ⟨io, hio⟩ : ∃ io : K →ₐ[k] Ω, ∀ z : E, io z = φ z := by
      let _ : Algebra E Ω := (φ : E →+* Ω).toAlgebra
      let j : K →ₐ[E] Ω := IsAlgClosed.lift
      exact ⟨⟨j, fun s => (j.commutes (algebraMap k E s)).trans (φ.commutes s)⟩, fun z => j.commutes z⟩
    have h3 : ∀ j, φ (G j) = io (g j) / io (f i0) := fun j => by rw [← hio, ← map_div₀]
    have h4 : io (f i0) ≠ 0 := (map_ne_zero io).2 h0
    obtain ⟨y, hy, la, h5⟩ := hz io (by
      have h6 : ∑ j, θ j * φ (G j) = 0 := hφ
      simp only [h3, ← mul_div_assoc, ← Finset.sum_div] at h6
      exact (div_eq_zero_iff.1 h6).resolve_right h4)
    exact ⟨y, hy, la / io (f i0), fun j => by rw [h3, h5]; ring⟩
  omega

def ratioField (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (S : Set K) : IntermediateField k K :=
  adjoin k {z | ∃ a ∈ S, ∃ b ∈ S, z = a / b}

theorem exists_genus_ratioField_bounds (hQ : CliffordRefinedBound k) (ht : Algebra.trdeg k K = 1) {n w n1 b : ℕ} (M : IntermediateField k K) (hM : IsFunctionFieldOfGenus k M n1) (S : Set K)
    (hSM : ratioField k S ≤ M) (g : Fin n → K) (θ : Fin n → Ω) (u : Fin w → K) (Y : Finset (Fin n → Ω)) (hθ : AlgebraicIndependent k θ)
    (hw : 5 ≤ w) (hu : LinearIndependent k u) (hu' : ∀ i, u i ∈ S) (hg : ∀ j, g j ∈ S)
    (hS : ∀ z ∈ S, z ∈ Submodule.span k (Set.range g)) (hY : Y.card < b)
    (hz : ∀ φ : K →ₐ[k] Ω, ∑ j, θ j * φ (g j) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    ∃ n0, IsFunctionFieldOfGenus k (ratioField k S) n0 ∧ (b < 2 * w → 2 * n0 ≤ b + 1) ∧ (b ≤ 2 * w → n0 < b) := by
  have : Module.Finite k (Submodule.span k (Set.range g)) := FiniteDimensional.span_of_finite k (Set.finite_range g)
  obtain ⟨f, hf1, hs, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range g)
  have hm : w ≤ Module.finrank k (Submodule.span k (Set.range g)) := by
    have a : LinearIndependent k fun i => (⟨u i, hS _ (hu' i)⟩ : Submodule.span k (Set.range g)) :=
      LinearIndependent.of_comp (Submodule.subtype _) hu
    simpa using a.fintype_card_le_finrank
  generalize Module.finrank k (Submodule.span k (Set.range g)) = m at f hm hf1 hs hfi
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h0 := hfi.ne_zero i0
  have hE : ratioField k S = adjoin k {z | ∃ i j, z = f i / f j} := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact div_mem_adjoin_ratios f i0 h0 (hs ▸ hS _ ha) (hs ▸ hS _ hb)
    · rintro _ ⟨i, j, rfl⟩
      obtain ⟨a, ha⟩ := hf1 i
      obtain ⟨c, hc⟩ := hf1 j
      exact ⟨_, ha ▸ hg a, _, hc ▸ hg c, rfl⟩
  have hy : f i1 / f i0 ∈ ratioField k S := hE.ge (subset_adjoin _ _ ⟨i1, i0, rfl⟩)
  have hc : ∀ c, algebraMap k K c ≠ f i1 / f i0 := fun c e => by
    have h1 : (1 : k) • f i1 = c • f i0 := by rw [one_smul, Algebra.smul_def, e, div_mul_cancel₀ _ h0]
    have h2 := hfi.eq_of_smul_apply_eq_smul_apply 1 c i1 i0 one_ne_zero h1
    exact one_ne_zero (congrArg Fin.val h2)
  have ht' : Transcendental k (f i1 / f i0) := fun h => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact hc c e
  have : Algebra.IsAlgebraic (ratioField k S) K := ⟨isAlgebraic_of_trdeg_one_of_transcendental_mem ht _ ht' hy⟩
  obtain ⟨n0, -, hn, -⟩ := (gn_holds₂ k M (ratioField k S) _ hM).2 (inclusion hSM) fun e => by
    obtain ⟨c, e1⟩ := IntermediateField.mem_bot.1 (e.le ⟨⟨_, hy⟩, rfl⟩)
    exact hc c (congrArg Subtype.val e1)
  have := genus_bounds_of_few_hyperplane_points hQ g θ f Y _ hθ (by omega) hfi hs hE hY hn hz
  exact ⟨n0, hn, by omega⟩
end ProPGrothendieck.FreeGroupTowers
