import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.CongruenceSubgroupMeans
noncomputable section
namespace ArtinSoluble.L.Multivectors.LocalComponents
open Filter Topology Submodule
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (Λ : Line K N)

theorem exists_sum {X : Type} {F : GL (Fin N) K → X} (h : IsLocallyConstant F) : ∃ (I : Type) (_ : Fintype I) (k : I → Λ.J) (n : ℕ),
    ∀ {M : Type} [AddCommGroup M] [Module ℂ_[p] M] (φ : X → M), Λ.mean (fun g => φ (F g)) = ∑ i, (n * Λ.ϰ (k i) : ℂ_[p])⁻¹ • φ (F (k i)) := by
  have := Periodic.of_locConst (Λ.smooth.prodMk (h.comp_continuous continuous_subtype_val))
  let U := periods fun k : Λ.J => (Λ.ϰ k, (F ∘ Subtype.val) k)
  have : Fintype (Λ.J ⧸ U) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨_, this, Quotient.out, U.index, fun φ => ?_⟩
  rw [Line.mean, avg_eq (U := U) fun u m g => congrArg (fun x : ℂ_[p]ˣ × X => x.1.1⁻¹ • φ x.2) (m g)]
  simp only [Finset.smul_sum, mul_inv, mul_smul]

variable {𝕜 H G : Type} [Field 𝕜] [AddCommGroup H] [Module 𝕜 H] [Group G]

def orb (ρ : Representation 𝕜 G H) (y : H) : Submodule 𝕜 H := span 𝕜 (.range (ρ · y))

theorem mem_orb (ρ : Representation 𝕜 G H) (g y) : ρ g y ∈ orb ρ y := subset_span ⟨g, rfl⟩

theorem orb_le {ρ : Representation 𝕜 G H} {y} (S : Submodule 𝕜 H) (h : ∀ g, ρ g y ∈ S) : orb ρ y ≤ S := span_le.2 (Set.range_subset_iff.2 h)

variable (ι : 𝕜 →+* ℂ_[p]) (ρ : Representation 𝕜 (GL (Fin N) K) H) (η : Fin N → Kˣ →* ℂ_[p]ˣ) {ω : GL (Fin N) K → ℂ_[p]}

structure IsMult : Prop where
  rat : ∀ i u, (η i u : ℂ_[p]) ∈ ι.fieldRange
  smooth : ∀ h, IsLocallyConstant (ρ · h)
  gen : ∀ y ≠ 0, ∀ S : Submodule 𝕜 H, (∀ A : H →ₗ[𝕜] H, (∀ g h, ρ g (A h) = A (ρ g h)) → ∀ b, A (ρ b y) ∈ S) → ∀ h, h ∈ S
  vec : ∀ f : GL (Fin N) K → 𝕜, InPrincipalSeries η (fun g => ι (f g)) → ∃ (y : H) (ev : H →ₗ[𝕜] 𝕜), (∀ g, ev (ρ g y) = f g) ∧ ∀ z ∈ orb ρ y, z ≠ 0 → y ∈ orb ρ z

structure IsIdem (e : H →ₗ[𝕜] H) : Prop where
  mem : ∀ h, e h ∈ orb ρ h
  mean : ∀ (ξ : H →ₛₗ[ι] ℂ_[p]) h, Λ.mean (fun k => ξ (ρ k h)) = ξ (e h)

theorem sep {x y : H} (h : ∀ ξ : H →ₛₗ[ι] ℂ_[p], ξ x = ξ y) : x = y :=
  Module.eval_apply_injective 𝕜 (LinearMap.ext fun μ => ι.injective (h (ι.toSemilinearMap.comp μ)))

theorem nebentypus_mem_range [IsAlgClosed 𝕜] (k) : ∃ c, ι c = Λ.ϰ k := by
  let := ι.toAlgebra
  obtain ⟨n, n0, e⟩ := (finite_powers.1 (Λ.smooth.range_finite.subset (by rintro _ ⟨n, rfl⟩; exact ⟨k ^ n, map_pow Λ.ϰ k n⟩) :
    (Submonoid.powers (Λ.ϰ k) : Set ℂ_[p]ˣ).Finite)).exists_pow_eq_one
  exact minpoly.mem_range_of_degree_eq_one 𝕜 _ (IsAlgClosed.degree_eq_one_of_irreducible 𝕜 (minpoly.irreducible
    (.of_pow n0 (by rw [← Units.val_pow_eq_pow_val, e]; exact isIntegral_one))))

variable {ρ η}

theorem exists_idem [IsAlgClosed 𝕜] (sm : ∀ h, IsLocallyConstant (ρ · h)) : ∃ e, IsIdem Λ ι ρ e := by
  choose c hc using nebentypus_mem_range Λ ι
  have this h : ∃ z ∈ orb ρ h, ∀ ξ : H →ₛₗ[ι] ℂ_[p], Λ.mean (fun k => ξ (ρ k h)) = ξ z := by
    obtain ⟨I, _, k, n, e⟩ := exists_sum Λ (sm h)
    exact ⟨∑ i, (n * c (k i))⁻¹ • ρ (k i) h, sum_mem fun i _ => smul_mem _ _ (mem_orb _ _ _), fun ξ => (e ξ).trans (by simp [hc])⟩
  choose e m he using this
  refine ⟨⟨⟨e, fun x y => sep ι fun ξ => ?_⟩, fun a x => sep ι fun ξ => ?_⟩, m, fun _ _ => he _ _⟩
  · obtain ⟨I, _, k, n, E⟩ := exists_sum Λ ((sm x).prodMk (sm y))
    simp only [← he, map_add]
    rw [E fun z => ξ z.1 + ξ z.2, E fun z => ξ z.1, E fun z => ξ z.2]
    simp only [smul_add, Finset.sum_add_distrib]
  · exact (he _ ξ).symm.trans (by simpa using he x (ι a • ξ))

variable {Λ ι} {e : H →ₗ[𝕜] H}

theorem IsIdem.comm (he : IsIdem Λ ι ρ e) {A : H →ₗ[𝕜] H} (c : ∀ g h, ρ g (A h) = A (ρ g h)) (h) : e (A h) = A (e h) :=
  sep ι fun ξ => (he.mean _ _).symm.trans (by simpa [c] using he.mean (ξ.comp A) h)

variable [IsAlgClosed 𝕜] (M : IsMult ι ρ η) (sph : Λ.IsSph η ω)
include M sph

theorem IsMult.exists_line (he : IsIdem Λ ι ρ e) : ∃ (y : H) (μ : H →ₗ[𝕜] 𝕜), μ y = 1 ∧ (∀ g, ι (μ (ρ g y)) = ω g) ∧
    (∀ g, e (ρ g y) = μ (ρ g y) • y) ∧ (∀ (k : Λ.J) c, ι c = Λ.ϰ k → ρ k y = c • y) ∧ ∀ z ∈ orb ρ y, (∀ g, μ (ρ g z) = 0) → z = 0 := by
  obtain ⟨f, hf, ⟨x, f1⟩, un, mean⟩ := sph.line
  obtain ⟨f, rfl⟩ : ∃ f₀ : _ → 𝕜, (fun g => ι (f₀ g)) = f := by
    let := ι.toAlgebra
    obtain ⟨ℓ, l1⟩ := Module.Projective.exists_dual_eq_one 𝕜 (one_ne_zero (α := ℂ_[p]))
    have l {c} (h : c ∈ ι.fieldRange) (z) : ι (ℓ (c * z)) = c * ι (ℓ z) := by
      obtain ⟨c, rfl⟩ := h; exact (congrArg ι (ℓ.map_smul c z)).trans (ι.map_mul _ _)
    obtain ⟨a, h⟩ := un (fun g => ι (ℓ (f g))) ⟨⟨hf.smooth.imp fun c h y m => congrArg (fun f g => ι (ℓ (f g))) (h y m), fun b d u g => by
      rw [hf.left b d u]; exact l (prod_mem fun k _ => mul_mem (pow_mem (zpow_mem (natCast_mem _ _) _) _) (M.rat _ _)) _⟩,
      fun g k => by rw [hf.right]; exact l (nebentypus_mem_range Λ ι k) _⟩
    obtain rfl : 1 = a := by simpa [f1, l1] using congrFun h x
    exact ⟨_, h.trans (one_smul _ _)⟩
  dsimp only at f1 mean
  obtain ⟨y, ev, hy, irr⟩ := M.vec f hf.toInPrincipalSeries
  have hy' a g : ev (ρ a (ρ g y)) = f (a * g) := by simp [← hy]
  have det (μ : H →ₗ[𝕜] 𝕜) (n : ι (μ y) = 1) z (m : z ∈ orb ρ y) (h : ∀ g, μ (ρ g z) = 0) : z = 0 := by_contra fun z0 => by
    simp [show μ y = 0 from orb_le μ.ker h (irr z m z0)] at n
  have inj {z} {c : 𝕜} (m : z ∈ orb ρ y) (h : ∀ g, ι (ev (ρ g z)) = ι c * ι (f g)) : z = c • y :=
    sub_eq_zero.1 <| det (ev ∘ₗ ρ x) (by simpa only [LinearMap.comp_apply, hy]) _ (sub_mem m (smul_mem _ _ (by simpa using mem_orb ρ 1 y)))
      fun g => ι.injective (by simpa [hy', sub_eq_zero] using h (x * g))
  have key a g : ι (ev (ρ a (e (ρ g y)))) = ω g * ι (f a) :=
    (he.mean (ι.toSemilinearMap.comp (ev ∘ₗ ρ a)) _).symm.trans (.trans (by simp [← hy]) (mean a g))
  have om g : ι ((ev ∘ₗ ρ x ∘ₗ e) (ρ g y)) = ω g := (key x g).trans (by rw [f1, mul_one])
  have right : ∀ g (k : Λ.J), ι (f (g * k)) = Λ.ϰ k * ι (f g) := hf.right
  have one : ι ((ev ∘ₗ ρ x ∘ₗ e) y) = 1 := by
    have : ω 1 = 1 := by simpa [Line.mean, right, f1] using (mean x 1).symm
    rw [← this, ← om, ρ.map_one]; rfl
  exact ⟨y, _, ι.injective (one.trans ι.map_one.symm), om,
    fun g => inj (orb_le _ (fun a => by simpa using mem_orb ρ (a * g) y) (he.mem _)) fun a => by rw [key, om],
    fun k c h => inj (mem_orb _ _ _) fun g => by rw [hy', right, h], det _ one⟩

theorem IsMult.follows (ξ : H →ₛₗ[ι] ℂ_[p]) (h : H) (s) : Follows s ω fun g => Λ.mean fun k => ξ (ρ (onSide s g k) h) := by
  classical
  obtain ⟨e, he⟩ := exists_idem Λ ι M.smooth
  obtain ⟨y, μ, one, om, ey, -, det⟩ := M.exists_line sph he
  have gen := M.gen y (by rintro rfl; simp at one)
  intro x hx
  cases s
  · have key (ξ : H →ₛₗ[ι] ℂ_[p]) : ∑ g ∈ x.support, x g * ξ (ρ g y) = 0 := by
      let := ι.toAlgebra
      let β := Module.Free.chooseBasis 𝕜 ℂ_[p]
      have : ∑ g ∈ x.support, x g ⊗ₜ[𝕜] ρ g y = 0 := by
        refine (TensorProduct.equivFinsuppOfBasisLeft β).map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
        simp only [map_sum, Finsupp.finset_sum_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
        refine det _ (sum_mem fun g _ => smul_mem _ _ (mem_orb _ _ _)) fun a => ?_
        have : ∑ g ∈ x.support, μ (ρ (a * g) y) • x g = 0 :=
          (Finset.sum_congr rfl fun g _ => (mul_comm (ι _) _).trans (congrArg _ (om _))).trans (hx a)
        simpa [mul_comm] using congrArg (β.coord i) this
      simpa using congrArg (TensorProduct.lift ((LinearMap.mul 𝕜 ℂ_[p]).compl₂ (⟨⟨ξ, ξ.map_add⟩, ξ.map_smulₛₗ⟩ : H →ₗ[𝕜] ℂ_[p]))) this
    have m g : Λ.mean (fun k => ξ (ρ g (ρ k h))) = _ := he.mean (ξ.comp (ρ g)) h
    simpa [m, comb, Finsupp.sum] using gen (∑ g ∈ x.support, x g • ξ.comp (ρ g ∘ₗ e)).ker
      (fun A c b => by simpa [he.comm c, c, ey] using key (ι (μ (ρ b y)) • ξ.comp A)) h
  · simpa [he.mean, comb, Finsupp.sum] using gen (∑ g ∈ x.support, x g • ξ.comp (e ∘ₗ ρ g)).ker (fun A c b => by
      have m g : ξ (e (ρ g (A (ρ b y)))) = ω (g * b) * ξ (A y) := by
        rw [c, he.comm c, ← Module.End.mul_apply (ρ g), ← map_mul, ey, A.map_smul, ξ.map_smulₛₗ, om]; rfl
      have : ∑ g ∈ x.support, x g * ω (g * b) = 0 := hx b
      simp [m, ← mul_assoc, ← Finset.sum_mul, this]) h

theorem IsMult.exists_eigen {x : H} (x0 : x ≠ 0) : ∃ z ∈ orb ρ x, z ≠ 0 ∧ ∀ (k : Λ.J) c, ι c = Λ.ϰ k → ρ k z = c • z := by
  obtain ⟨e, he⟩ := exists_idem Λ ι M.smooth
  obtain ⟨y, μ, one, -, ey, eig, -⟩ := M.exists_line sph he
  have y0 : y ≠ 0 := by rintro rfl; simp at one
  obtain ⟨g, ne⟩ : ∃ g, e (ρ g x) ≠ 0 := by
    by_contra! n
    have : e y = 0 := M.gen x x0 e.ker (fun A c b => by simp [he.comm c, n]) y
    exact y0 (by simpa [this, one] using (ey 1).symm)
  exact ⟨_, orb_le _ (fun a => by simpa using mem_orb ρ (a * g) x) (he.mem _), ne, fun k a h =>
    M.gen y y0 (LinearMap.eqLocus (ρ k ∘ₗ e) (a • e)) (fun A c b => by simp [he.comm c, c, ey, eig k a h, smul_comm a]) _⟩

end ArtinSoluble.L.Multivectors.LocalComponents
