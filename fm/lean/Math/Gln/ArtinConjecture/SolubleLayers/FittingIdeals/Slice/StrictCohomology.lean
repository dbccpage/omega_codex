import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
namespace ArtinSoluble.R.Nine
open Matrix IsLocalRing

variable {A R κ G Ω ι : Type} [CommRing A] [IsNoetherianRing A] [CommRing R] [IsLocalRing R] [Field κ] [Algebra A R]
  [Algebra R κ] [Algebra A κ] [IsScalarTower A R κ] [IsLocalHom (algebraMap R κ)] [Group G] [TopologicalSpace G]
  [MulAction G Ω] [Fintype ι] [DecidableEq ι] {ρ : MatRep G ι R} {J : Set G} {Z : Set Ω}
  {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]

variable (R κ M) in
theorem exists_linear_ne_zero [Module.Finite R M] [Nontrivial M] : ∃ l : M →ₗ[R] κ, l ≠ 0 := by
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule R M)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  have hle : I ≤ LinearMap.ker (Algebra.linearMap R κ) := fun r hr => by
    by_contra h
    exact hI.ne_top (I.eq_top_of_isUnit_mem hr (isUnit_of_map_unit (algebraMap R κ) r (Ne.isUnit h)))
  refine ⟨I.liftQ _ hle ∘ₗ e.toLinearMap ∘ₗ N.mkQ, fun h => ?_⟩
  obtain ⟨x, hx⟩ := N.mkQ_surjective (e.symm (Submodule.Quotient.mk 1))
  have := LinearMap.congr_fun h x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hx, LinearEquiv.coe_coe, e.apply_symm_apply,
    Submodule.liftQ_apply] at this
  simp at this

theorem mulVec_sub_one_module (D : Matrix ι ι R) (x : ι → M) : mvec (D - 1) x = mvec D x - x := by
  conv_rhs => rhs; rw [← matVec_one (R := R) x]
  ext i; simp only [mvec, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]

theorem prod_det_mem_symbolIdeal (hZ : ∀ (g : G), ∀ z ∈ Z, g • z ∈ Z) {Z₁ : Set Ω} (h₁ : Z₁ ⊆ Z) (hne : Z₁.Nonempty)
    (hreg : ∀ z ∈ Z₁, ∃ g : G, g • z = z ∧ IsUnit (ρ g - 1)) {𝒞 : Set G}
    (h𝒞 : ∀ g ∈ 𝒞, (∃ z ∈ Z, g • z = z) ∧ ∃ S, (ρ g - 1) * S * (ρ g - 1) = ρ g - 1)
    (hsel : ∀ h, IsContCocycle A (ρ.base κ).lin J h → h ∈ trivialOn (ρ.base κ).lin Z₁ →
      (∀ g ∈ 𝒞, ∃ x, h g = ρ.base κ g *ᵥ x - x) → ∃ x, ∀ g, h g = ρ.base κ g *ᵥ x - x)
    {I : Type} [Fintype I] (v : I → Ω) (hv : ∀ i, v i ∈ Z) (hcov : ∀ z ∈ Z, z ∈ Z₁ ∨ ∃ i, ∃ g : G, g • v i = z)
    (D : I → Matrix ι ι R) (hD : ∀ i, D i ∈ Ideal.span {m | ∃ g : G, g • v i = v i ∧ ρ g - 1 = m}) :
    ∏ i, (D i).det ∈ ρ.symbolIdeal A J Z := by
  classical
  refine Submodule.mem_sInf.mpr ?_
  rintro _ ⟨M, _, _, _, _, b, hb, hspan, rfl⟩
  replace hb : IsSymbol A (ρ.tensor M) J Z b := hb
  obtain ⟨z₀, hz₁⟩ := hne
  have hz₀ := h₁ hz₁
  let h : G → ι → M := fun g => b (z₀, g • z₀)
  let a : Ω → ι → M := fun z => b (z, z₀)
  have ha : ∀ z ∈ Z, ∀ g : G, h g = mvec (ρ g) (a z) - a (g • z) := fun z hz g =>
    eq_sub_of_add_eq' ((hb.add _ (hZ g z hz) _ hz₀ _ (hZ g _ hz₀)).trans (hb.equiv g z z₀))
  have ha' : ∀ z ∈ Z, ∀ g : G, g • z = z → h g = mvec (ρ g - 1) (a z) := fun z hz g hg => by
    rw [ha z hz, hg, mulVec_sub_one_module]
  have ha₀ : a z₀ = 0 := by simpa using hb.add _ hz₀ _ hz₀ _ hz₀
  have hmul : ∀ g g', h (g * g') = h g + mvec (ρ g) (h g') := fun g g' => by
    rw [← MatRep.tensor_apply, ← hb.equiv, ← mul_smul]
    exact (hb.add _ hz₀ _ (hZ g _ hz₀) _ (hZ _ _ hz₀)).symm
  have hareg : ∀ z ∈ Z₁, ∃ (S : Matrix ι ι R) (g : G), a z = mvec S (h g) := fun z hz => by
    obtain ⟨g, hg, hu⟩ := hreg z hz
    obtain ⟨S, hS⟩ := hu.exists_left_inv
    exact ⟨S, g, by rw [ha' z (h₁ hz) g hg, ← matVec_mul, hS, matVec_one]⟩
  have m0 : ∀ S : Matrix ι ι R, mvec S (0 : ι → M) = 0 := fun S => (matVecLin M S).map_zero
  have h0 : ∀ g, h g = 0 := by
    let N : Submodule R M := Submodule.span R (⋃ i, Set.range fun g => h g i)
    have hN : N.FG := by
      rw [show N = _ from Submodule.span_iUnion _]
      refine Submodule.fg_iSup _ fun i => ?_
      obtain ⟨s, hs⟩ := ((hb.cont z₀ hz₀).apply i).fg_span
      exact ⟨s, by rw [← Submodule.span_span_of_tower A, hs, Submodule.span_span_of_tower]⟩
    have := Module.Finite.iff_fg.mpr hN
    let k : G → ι → N := fun g i => ⟨h g i, Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, g, rfl⟩)⟩
    suffices Subsingleton N from fun g => funext fun i => congrArg Subtype.val (Subsingleton.elim (k g i) 0)
    by_contra! hN
    obtain ⟨l, hl⟩ := exists_linear_ne_zero R κ N
    let c : G → ι → κ := fun g i => l (k g i)
    let π := (algebraMap R κ).mapMatrix (m := ι)
    have tr : ∀ (S S' : Matrix ι ι R) g g' g'', h g = mvec S (h g') + mvec S' (h g'') →
        c g = π S *ᵥ c g' + π S' *ᵥ c g'' := fun S S' g g' g'' e => by
      ext i
      have : k g i = ∑ j, S i j • k g' j + ∑ j, S' i j • k g'' j := Subtype.ext (by simpa [k, mvec] using congrFun e i)
      simp only [c, this, map_add, map_sum, map_smul]
      simp [π, mulVec, dotProduct, Algebra.smul_def]
    have tr' : ∀ (S : Matrix ι ι R) g g', h g = mvec (ρ g - 1) (mvec S (h g')) →
        c g = ρ.base κ g *ᵥ (π S *ᵥ c g') - π S *ᵥ c g' := fun S g g' e => by
      rw [tr ((ρ g - 1) * S) 0 g g' g' (by rw [matVec_mul, ← e]; ext; simp [mvec]), map_zero, zero_mulVec, add_zero,
        map_mul, ← mulVec_mulVec, map_sub, map_one, sub_mulVec, one_mulVec]
      rfl
    have tr0 : ∀ g, h g = 0 → c g = 0 := fun g e => funext fun i => by
      simp only [c, show k g i = 0 from Subtype.ext (congrFun e i), map_zero, Pi.zero_apply]
    obtain ⟨x, hx⟩ := hsel c
      ⟨fun g g' => by
          rw [tr 1 (ρ g) (g * g') g g' (by rw [matVec_one, hmul]), map_one, one_mulVec]; rfl,
        IsCont.pi fun i => IsCont.map (h := fun g => k g i)
          (IsCont.of_injective (N.subtype.restrictScalars A) Subtype.val_injective ((hb.cont z₀ hz₀).apply i))
          (l.restrictScalars A),
        fun g hg => tr0 g (hb.unr z₀ hz₀ g hg)⟩
      (fun z hz => by
        obtain ⟨S, g', e⟩ := hareg z hz
        exact ⟨_, fun g hg => tr' S g g' (e ▸ ha' z (h₁ hz) g hg)⟩)
      (fun g hg => by
        obtain ⟨⟨z, hz, e⟩, S, hS⟩ := h𝒞 g hg
        exact ⟨_, tr' S g g (by rw [ha' z hz g e, ← matVec_mul, ← matVec_mul, hS])⟩)
    have hx0 : x = 0 := by
      obtain ⟨g, hg, hu⟩ := hreg z₀ hz₁
      refine mulVec_injective_iff_isUnit.mpr (hu.map π) ?_
      rw [mulVec_zero, ← tr0 g (by rw [ha' z₀ hz₀ g hg, ha₀, m0]), hx, map_sub, map_one, sub_mulVec, one_mulVec]
      rfl
    refine hl (LinearMap.ext_on Submodule.span_span_coe_preimage ?_)
    rintro ⟨m, hm⟩ hm'
    obtain ⟨i, g, rfl⟩ : ∃ i g, h g i = m := Set.mem_iUnion.mp hm'
    simpa [hx0, c, k] using congrFun (hx g) i
  rw [← det_blockDiagonal]
  refine det_mem_fitt (x := fun t : ι × I => a (v t.2) t.1) ?_ _ ?_
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    have key : ∀ z ∈ Z, ∀ j, a z j ∈ Submodule.span R (Set.range fun t : ι × I => a (v t.2) t.1) := by
      intro z hz j
      rcases hcov z hz with hz | ⟨i, g, rfl⟩
      · obtain ⟨S, g, e⟩ := hareg z hz
        rw [e, h0, m0]; exact zero_mem _
      · rw [← sub_eq_zero.mp ((ha _ (hv i) g).symm.trans (h0 g))]
        exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)
    rintro _ ⟨⟨z, z'⟩, j, rfl⟩
    by_cases hz : z ∈ Z ∧ z' ∈ Z
    · rw [eq_sub_of_add_eq (hb.add z hz.1 z' hz.2 z₀ hz₀)]
      exact sub_mem (key z hz.1 j) (key z' hz.2 j)
    · rw [hb.zero z z' hz]; exact zero_mem _
  · rintro ⟨j, i⟩
    have : mvec (D i) (a (v i)) = 0 := by
      refine Submodule.span_induction (p := fun m _ => mvec m (a (v i)) = 0) ?_ ?_ ?_ ?_ (hD i)
      · rintro _ ⟨g, hg, rfl⟩; rw [← ha' _ (hv i) g hg, h0]
      · ext; simp [mvec]
      · intro x y _ _ hx hy
        ext j
        simpa [mvec, add_smul, Finset.sum_add_distrib] using congrFun (congrArg₂ (· + ·) hx hy) j
      · intro S x _ hx; rw [smul_eq_mul, matVec_mul, hx, m0]
    simpa [Fintype.sum_prod_type, blockDiagonal_apply, mvec] using congrFun this j

end ArtinSoluble.R.Nine
