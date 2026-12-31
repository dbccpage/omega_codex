import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
set_option autoImplicit false
open scoped NumberField
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem Module

noncomputable section
namespace ArtinGaloisProofs.UnitRankBound

theorem lattice_step {K : Type} [Field K] [NumberField K] (V : Set (𝓞 K)ˣ) (d : ℕ)
    (hd : Set.finrank ℝ (logEmbedding K '' (Additive.ofMul '' V)) ≤ d) :
    ∃ (m : ℕ) (u : Fin m → (𝓞 K)ˣ), m ≤ d ∧
      ∀ x ∈ V, ∃ (N : ℕ) (e : Fin m → ℤ), 0 < N ∧ x ^ N = ∏ i, u i ^ e i := by
  classical
  set s : Set (logSpace K) := logEmbedding K '' (Additive.ofMul '' V) with hs
  have hsub : Submodule.span ℤ s ≤ unitLattice K := by
    rw [Submodule.span_le]
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, Submodule.mem_top, rfl⟩
  have : DiscreteTopology (Submodule.span ℤ s) := by
    let i : Submodule.span ℤ s → unitLattice K := fun y => ⟨y.1, hsub y.2⟩
    exact DiscreteTopology.of_continuous_injective (f := i)
      (Continuous.subtype_mk continuous_subtype_val _)
      (fun a b h => Subtype.ext (by simpa [i] using congrArg Subtype.val h))
  have hrank := Real.finrank_eq_int_finrank_of_discrete (s := s) inferInstance
  let b := Module.finBasis ℤ (Submodule.span ℤ s)
  have hu : ∀ i, ∃ u : (𝓞 K)ˣ, logEmbedding K (Additive.ofMul u) = (b i : logSpace K) := by
    intro i
    obtain ⟨y, -, hy⟩ := hsub (b i).2
    exact ⟨y.toMul, hy⟩
  choose u hu using hu
  refine ⟨_, u, ?_, ?_⟩
  · have : Set.finrank ℤ s = finrank ℤ (Submodule.span ℤ s) := rfl
    omega
  · intro x hx
    have hxs : logEmbedding K (Additive.ofMul x) ∈ Submodule.span ℤ s :=
      Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hsum := congrArg Subtype.val (b.sum_repr ⟨_, hxs⟩)
    set c := b.repr ⟨_, hxs⟩
    set z : (𝓞 K)ˣ := x * (∏ i, u i ^ c i)⁻¹ with hz
    have hz0 : logEmbedding K (Additive.ofMul z) = 0 := by
      rw [hz, ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_prod, map_sum]
      simp only [ofMul_zpow, map_zsmul, hu]
      have h2 : (logEmbedding K) (Additive.ofMul x) = ∑ i, c i • (b i : logSpace K) := by
        rw [Submodule.coe_sum] at hsum
        simpa using hsum.symm
      rw [h2, add_neg_cancel]
    have hzt : z ∈ torsion K := logEmbedding_eq_zero_iff.mp hz0
    obtain ⟨N, hN, hzN⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hzt)
    refine ⟨N, fun i => N * c i, hN, ?_⟩
    have hx' : x = z * ∏ i, u i ^ c i := by rw [hz]; group
    rw [hx', mul_pow, hzN, one_mul, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]


theorem rank_bound {K : Type} [Field K] [NumberField K] (V : Set (𝓞 K)ˣ)
    (R : Finset (InfinitePlace K))
    (h : ∀ w : InfinitePlace K, ∃ r ∈ R, ∃ ε : ℝ, ∀ x ∈ V,
      Real.log (w ((x : 𝓞 K) : K)) = ε * Real.log (r ((x : 𝓞 K) : K))) :
    Set.finrank ℝ (logEmbedding K '' (Additive.ofMul '' V)) ≤ R.card := by
  classical
  choose r hr ε hε using h
  let φ : (R → ℝ) →ₗ[ℝ] logSpace K :=
    { toFun := fun c w => (w.1.mult : ℝ) * (ε w.1 * c ⟨r w.1, hr w.1⟩)
      map_add' := by intro a b; ext w; simp; ring
      map_smul' := by intro a b; ext w; simp; ring }
  have hsub : logEmbedding K '' (Additive.ofMul '' V) ⊆ LinearMap.range φ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun q => Real.log (q.1 ((x : 𝓞 K) : K)), ?_⟩
    ext w
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, logEmbedding_component]
    rw [hε w.1 x hx]
  calc Set.finrank ℝ (logEmbedding K '' (Additive.ofMul '' V))
      ≤ finrank ℝ (LinearMap.range φ) :=
        Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    _ ≤ finrank ℝ (R → ℝ) := LinearMap.finrank_range_le φ
    _ = R.card := by simp

theorem comb {α : Type} [Fintype α] (f g : α → α) (hf : ∀ a, f (f a) = a)
    (hg : ∀ a, g (g a) = a) (hfg : ∀ a, f (g a) = g (f a)) (h1 : ∀ a, f a ≠ a)
    (h2 : ∀ a, f (g a) ≠ a) (a1 : α) (h3 : g a1 ≠ a1) :
    ∃ R : Finset α, 2 * R.card < Fintype.card α ∧
      ∀ a, ∃ r ∈ R, a = r ∨ a = f r ∨ a = g r ∨ a = f (g r) := by
  classical
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  let orb : α → Finset α := fun a => {a, f a, g a, f (g a)}
  have mem_orb : ∀ a, a ∈ orb a := fun a => by simp [orb]
  have orb_eq : ∀ a b, b ∈ orb a → orb b = orb a := by
    intro a b hb
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> ext y <;> simp [orb, hf, hg, hfg] <;> tauto
  let r : α → α := fun a => (orb a).min' ⟨a, mem_orb a⟩
  have r_mem : ∀ a, r a ∈ orb a := fun a => Finset.min'_mem _ _
  have r_eq : ∀ a b, b ∈ orb a → r b = r a := by
    intro a b hb
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.min'_le _ _ ?_)
    · rw [orb_eq a b hb]; exact r_mem a
    · rw [← orb_eq a b hb]; exact r_mem b
  have rr : ∀ a, r (r a) = r a := fun a => r_eq a (r a) (r_mem a)
  have cov : ∀ a, a ∈ orb (r a) := fun a => by rw [orb_eq a (r a) (r_mem a)]; exact mem_orb a
  have fmem : ∀ a, f a ∈ orb a := fun a => by simp [orb]
  have gmem : ∀ a, g a ∈ orb a := fun a => by simp [orb]
  have fgmem : ∀ a, f (g a) ∈ orb a := fun a => by simp [orb]
  have finj : Function.Injective f := Function.Involutive.injective hf
  set R := Finset.univ.image r with hRdef
  have inR : ∀ y, y ∈ R → r y = y := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact rr a
  have hdisj : Disjoint R (R.image f) := by
    rw [Finset.disjoint_left]
    intro y hyR hyf
    obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp hyf
    have e1 := inR _ hyR
    rw [r_eq b (f b) (fmem b), inR b hbR] at e1
    exact h1 b e1.symm
  have key : ∀ b ∈ orb a1, g b ≠ b := by
    intro b hb
    simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> intro hb
    · exact h3 hb
    all_goals
      apply h3
      first
      | (have := congrArg f hb; simp only [hf, hg, hfg] at this
         first | exact this | exact this.symm)
      | (have := congrArg g hb; simp only [hf, hg, hfg] at this
         first | exact this | exact this.symm)
  set t := g (r a1) with ht
  have tR : t ∉ R := by
    intro htR
    have e1 := inR t htR
    rw [ht, r_eq (r a1) _ (gmem _), rr] at e1
    exact key (r a1) (r_mem a1) e1.symm
  have tf : t ∉ R.image f := by
    intro htf
    obtain ⟨b, hbR, hb⟩ := Finset.mem_image.mp htf
    have hb' : b = f (g (r a1)) := by rw [ht] at hb; rw [← hb, hf]
    have e1 := inR b hbR
    rw [hb', r_eq (r a1) _ (fgmem _), rr] at e1
    exact h2 (r a1) e1.symm
  refine ⟨R, ?_, fun a => ⟨r a, Finset.mem_image_of_mem r (Finset.mem_univ a), ?_⟩⟩
  · have hc := Finset.card_le_univ (insert t (R ∪ R.image f))
    rw [Finset.card_insert_of_notMem (by simp [tR, tf]), Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ finj] at hc
    omega
  · have := cov a
    simpa [orb] using this


theorem log_inv_place {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : (𝓞 K)ˣ)
    (y : K) (h : y * ((x : 𝓞 K) : K) = 1) :
    Real.log (w y) = -Real.log (w ((x : 𝓞 K) : K)) := by
  have hb : w ((x : 𝓞 K) : K) ≠ 0 := (Units.pos_at_place x w).ne'
  have hw : w y * w ((x : 𝓞 K) : K) = 1 := by rw [← map_mul, h, map_one]
  have ha : w y ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have := Real.log_mul ha hb
  rw [hw, Real.log_one] at this
  linarith

theorem main {K : Type} [Field K] [NumberField K] (σ τ : K ≃+* K) (cx : IsTotallyComplex K)
    (s2 : ∀ x, σ (σ x) = x) (t2 : ∀ x, τ (τ x) = x) (cm : ∀ x, σ (τ x) = τ (σ x))
    (ns : ∀ w : InfinitePlace K, ∃ x, w (σ x) ≠ w x)
    (nst : ∀ w : InfinitePlace K, ∃ x, w (σ (τ x)) ≠ w x)
    (nt : ∃ (w : InfinitePlace K) (x : K), w (τ x) ≠ w x) :
    ∃ (m : ℕ) (u : Fin m → (𝓞 K)ˣ), 4 * m < Module.finrank ℚ K ∧
      ∀ x : (𝓞 K)ˣ, σ ((x : 𝓞 K) : K) * ((x : 𝓞 K) : K) = 1 →
        τ ((x : 𝓞 K) : K) = ((x : 𝓞 K) : K) →
          ∃ (N : ℕ) (e : Fin m → ℤ), 0 < N ∧ x ^ N = ∏ i, u i ^ e i := by
  classical
  let f : InfinitePlace K → InfinitePlace K := fun w => w.comap (σ : K →+* K)
  let g : InfinitePlace K → InfinitePlace K := fun w => w.comap (τ : K →+* K)
  have hfa : ∀ w x, f w x = w (σ x) := fun w x => InfinitePlace.comap_apply _ _ _
  have hga : ∀ w x, g w x = w (τ x) := fun w x => InfinitePlace.comap_apply _ _ _
  have hf : ∀ w, f (f w) = w := fun w => InfinitePlace.ext _ _ fun x => by rw [hfa, hfa, s2]
  have hg : ∀ w, g (g w) = w := fun w => InfinitePlace.ext _ _ fun x => by rw [hga, hga, t2]
  have hfg : ∀ w, f (g w) = g (f w) :=
    fun w => InfinitePlace.ext _ _ fun x => by rw [hfa, hga, hga, hfa, cm]
  have h1 : ∀ w, f w ≠ w := by
    intro w h
    obtain ⟨x, hx⟩ := ns w
    exact hx (by rw [← hfa, h])
  have h2 : ∀ w, f (g w) ≠ w := by
    intro w h
    obtain ⟨x, hx⟩ := nst w
    exact hx (by rw [cm, ← hga, ← hfa, h])
  obtain ⟨w1, x1, hx1⟩ := nt
  have h3 : g w1 ≠ w1 := by
    intro h
    exact hx1 (by rw [← hga, h])
  obtain ⟨R, hR, hcov⟩ := comb f g hf hg hfg h1 h2 w1 h3
  let V : Set (𝓞 K)ˣ := {x | σ ((x : 𝓞 K) : K) * ((x : 𝓞 K) : K) = 1 ∧
    τ ((x : 𝓞 K) : K) = ((x : 𝓞 K) : K)}
  have hlog : ∀ w : InfinitePlace K, ∃ r ∈ R, ∃ ε : ℝ, ∀ x ∈ V,
      Real.log (w ((x : 𝓞 K) : K)) = ε * Real.log (r ((x : 𝓞 K) : K)) := by
    intro w
    obtain ⟨r, hr, h⟩ := hcov w
    refine ⟨r, hr, ?_⟩
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨1, fun x _ => by ring⟩
    · refine ⟨-1, fun x hx => ?_⟩
      rw [hfa, log_inv_place r x _ hx.1]; ring
    · refine ⟨1, fun x hx => ?_⟩
      rw [hga, hx.2]; ring
    · refine ⟨-1, fun x hx => ?_⟩
      have e : σ ((x : 𝓞 K) : K) * ((x : 𝓞 K) : K) = 1 := hx.1
      rw [hfa, hga, ← cm, hx.2, log_inv_place r x _ e]; ring
  obtain ⟨m, u, hm, hu⟩ := lattice_step V R.card (rank_bound V R hlog)
  refine ⟨m, u, ?_, fun x e1 e2 => hu x ⟨e1, e2⟩⟩
  have hfin := @IsTotallyComplex.finrank K _ _ cx
  have hcard := @InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K _ _
  have hreal := @IsTotallyComplex.nrRealPlaces_eq_zero K _ _ cx
  omega

end ArtinGaloisProofs.UnitRankBound
