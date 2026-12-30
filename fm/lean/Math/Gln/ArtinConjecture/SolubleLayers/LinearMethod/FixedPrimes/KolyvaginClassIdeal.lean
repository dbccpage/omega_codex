import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.StrictSelmerComplexFree
namespace ArtinSoluble.L.Fix
open Lines Matrix Function Selmer IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {E : ImagQuad p} {S Z : Set (Place p)} {A R ι ν : Type} [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ν] [DecidableEq ν]
  {W : MatRep K.toSubgroup ν R} {Q : ι → Marked p} {ℓ : ι → ν → R} {Θ c : R} {κ : ι → K.toSubgroup → ν → R} {g₀ : K.toSubgroup}

local notation "𝕜" => ResidueField R

theorem eq_top_of_forms {M : Type} [AddCommGroup M] [Module R M] [Module.Finite R M] (N : Submodule R M)
    (h : ∀ μ : M →ₗ[R] 𝕜, (∀ x ∈ N, μ x = 0) → ∀ x, μ x = 0) : N = ⊤ := by
  refine (eq_top_or_exists_le_coatom N).resolve_right fun ⟨P, hP, le⟩ => ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hP)
  obtain rfl := eq_maximalIdeal hI
  have k (x) : e (P.mkQ x) = 0 ↔ x ∈ P := by simp
  exact hP.1 (eq_top_iff.2 fun x _ => (k x).1 (h (e.toLinearMap ∘ₗ P.mkQ) (fun x hx => (k x).2 (le hx)) x))

variable (hL : W.Lined A E S Z Q ℓ) (hQ : Rigid A (W.base (ResidueField R)) S Q fun i => algebraMap R (ResidueField R) ∘ ℓ i)
  (hc : W g₀ = c • 1) (hu : IsUnit (c - 1))

theorem IsKolyvaginClasses.smul (h : IsKolyvaginClasses A W S Q ℓ Θ κ) (a : R) : IsKolyvaginClasses A W S Q ℓ (a * Θ) fun i => a • κ i :=
  ⟨fun i => Submodule.smul_mem _ _ (h.mem i), fun i j => by rw [map_smul, Pi.smul_apply, h.s]; simp, fun z hz => by
    simpa only [smul_sub, Finset.smul_sum, smul_smul, mul_comm] using Submodule.smul_mem _ a (h.strict z hz)⟩

include hc hu

theorem IsKolyvaginClasses.strict_eq (h : IsKolyvaginClasses A W S Q ℓ Θ κ) (h0 : ∀ i, κ i g₀ = 0) {z} (hz : z ∈ W.selmerCocyclesTrivialOn A (S ∪ primes K Q) S) :
    ∃ u : R, ∑ i, sf K.toSubgroup Q ℓ z (.inl i) • κ i = Θ • (z - cobd W.lin (u • z g₀)) := by
  obtain ⟨x, hx⟩ := h.strict z hz
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have : Θ • u • z g₀ = x := funext fun n => by
    have := congrFun₂ hx g₀ n
    simp [hc, h0, smul_mulVec] at this ⊢
    linear_combination x n * hu - u * this
  exact ⟨u, by rw [smul_sub, ← map_smul, this, hx, sub_sub_cancel]⟩

include hL

theorem IsKolyvaginClasses.normal (h : IsKolyvaginClasses A W S Q ℓ Θ κ) :
    ∃ κ', IsKolyvaginClasses A W S Q ℓ Θ κ' ∧ (∀ i, κ' i g₀ = 0) ∧ ∀ i, sf K.toSubgroup Q ℓ (κ' i) = sf K.toSubgroup Q ℓ (κ i) := by
  obtain ⟨u, hu⟩ := hu.exists_left_inv
  have e (x) : sf K.toSubgroup Q ℓ (cobd W.lin x) = 0 := by
    ext (i | i) <;> simp [Bundle.ρ_τ hL, dotProduct_mulVec, Bundle.ℓ_φ hL]
  refine ⟨fun i => κ i - cobd W.lin (u • κ i g₀), ⟨fun i => sub_mem (h.mem i) ((hL.rep.mono Set.subset_union_left).cobd _),
    fun i j => by rw [map_sub, e, sub_zero, h.s], fun z hz => ?_⟩, fun i => funext fun n => ?_, fun i => by rw [map_sub, e, sub_zero]⟩
  · simp only [smul_sub, Finset.sum_sub_distrib, ← sub_add]
    exact add_mem (h.strict z hz) (sum_mem fun i _ => Submodule.smul_mem _ _ ⟨_, rfl⟩)
  · simp [hc, smul_mulVec]
    linear_combination -κ i g₀ n * hu

include hQ

theorem IsKolyvaginClasses.content (h : IsKolyvaginClasses A W S Q ℓ Θ κ) (h0 : ∀ i, κ i g₀ = 0) {J : Ideal R} (hΘ : Θ ∈ J)
    (hf : ∀ i, sf K.toSubgroup Q ℓ (κ i) (.inr i) ∈ J) (i g n) : κ i g n ∈ J := by
  let M : Submodule R R := .span R (⋃ i, ⋃ n, Set.range fun g => κ i g n)
  have : Module.Finite R M := Module.Finite.iff_fg.2 <| by
    simp only [M, Submodule.span_iUnion]
    refine Submodule.fg_iSup _ fun i => Submodule.fg_iSup _ fun n => ?_
    obtain ⟨s, hs⟩ := ((h.mem i).cont.apply n).fg_span
    exact ⟨s, by rw [← Submodule.span_span_of_tower A, hs, Submodule.span_span_of_tower]⟩
  let k (i g n) : M := ⟨κ i g n, Submodule.subset_span (Set.mem_iUnion₂.2 ⟨i, n, g, rfl⟩)⟩
  refine (eq_top_of_forms (Submodule.comap M.subtype J) fun μ hμ => ?_).ge (Submodule.mem_top (x := k i g n))
  let y (i g n) : 𝕜 := μ (k i g n)
  have sum {σ : Type} [Fintype σ] (a : σ → R) (x : σ → M) (hx : ∑ j, a j * x j ∈ J) : ∑ j, algebraMap R 𝕜 (a j) * μ (x j) = 0 := by
    simpa only [map_sum, map_smul, Algebra.smul_def] using hμ (∑ j, a j • x j) (by simpa using hx)
  have hk (i) : IsContCocycle A (W.tensor M) (inertiaOff K (S ∪ primes K Q)) (k i) :=
    ⟨fun g g' => funext fun n => Subtype.ext (by simpa [k, mvec, mulVec, dotProduct] using congrFun ((h.mem i).mul g g') n),
      .pi fun n => .of_injective (M.subtype.restrictScalars A) Subtype.val_injective ((h.mem i).cont.apply n),
      fun g hg => funext fun n => Subtype.ext (congrFun ((h.mem i).unr g hg) n)⟩
  have hy : IsKolyvaginClasses A (W.base 𝕜) S Q (fun i => algebraMap R 𝕜 ∘ ℓ i) 0 y := by
    refine ⟨fun i => isContCocycle_base.2 ((hk i).map ((μ.restrictScalars A).compLeft ν) fun g x => funext (map_matVec μ _ _)),
      fun i j => ?_, fun z hz => ?_⟩
    · rw [ite_self]
      refine sum (ℓ j) (k i _) (show sf K.toSubgroup Q ℓ (κ i) (.inl j) ∈ J from ?_)
      rw [h.s]; split_ifs; exacts [hΘ, J.zero_mem]
    · obtain ⟨z, hz', rfl⟩ := lift_class hL hQ z hz
      obtain ⟨u, e⟩ := h.strict_eq hc hu h0 hz'
      refine ⟨0, funext₂ fun g n => ?_⟩
      have e := congrFun₂ e g n
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      have := sum (fun i => sf K.toSubgroup Q ℓ z (.inl i)) (fun i => k i g n) (e ▸ J.mul_mem_right _ hΘ)
      rw [map_zero]
      simpa [RingHom.map_dotProduct, red, y] using this
  have y0 (i) : y i = 0 := by
    obtain ⟨x, hx⟩ := hQ.unique y hy (fun i => sum (ℓ i) (k i _) (hf i)) i
    suffices x = 0 by rw [← hx, this, map_zero]
    funext n
    have e := (congrFun₂ hx g₀ n).trans (hμ _ (by simp [k, h0]))
    have : W.base 𝕜 g₀ = residue R c • 1 := by simp [hc, smul_one_eq_diagonal]
    rw [cobd_apply, MatRep.lin_apply, this] at e
    exact (hu.map (residue R)).mul_right_eq_zero.1 (by simpa [smul_mulVec, sub_mul] using e)
  refine fun x => (Submodule.span_le (p := LinearMap.ker μ)).2 ?_ (Submodule.span_span_coe_preimage.ge (Submodule.mem_top (x := x)))
  rintro ⟨x, _⟩ hx
  obtain ⟨i, n, g, rfl : _ = x⟩ := Set.mem_iUnion₂.1 hx
  exact congrFun₂ (y0 i) g n

theorem IsKolyvaginClasses.cancel {d θ : R} (h : IsKolyvaginClasses A W S Q ℓ (d * θ) κ) (hd : d ∈ nonZeroDivisors R)
    (hf : ∀ i, d ∣ sf K.toSubgroup Q ℓ (κ i) (.inr i)) :
    ∃ κ', IsKolyvaginClasses A W S Q ℓ θ κ' ∧ ∀ i, d • sf K.toSubgroup Q ℓ (κ' i) = sf K.toSubgroup Q ℓ (κ i) := by
  obtain ⟨κ₁, h, h0, e⟩ := h.normal hL hc hu
  choose k hk using fun i g n => Ideal.mem_span_singleton.1 (h.content hL hQ hc hu h0
    (Ideal.mem_span_singleton.2 (dvd_mul_right d θ)) (fun i => Ideal.mem_span_singleton.2 (e i ▸ hf i)) i g n)
  obtain rfl : κ₁ = fun i => d • k i := funext₃ hk
  have i0 : Injective (d • · : R → R) := fun a b => (mul_cancel_left_mem_nonZeroDivisors hd).1
  have i1 : Injective (d • · : (ν → R) → ν → R) := i0.comp_left
  have i2 : Injective (d • · : (K.toSubgroup → ν → R) → _ → ν → R) := i1.comp_left
  refine ⟨k, ⟨fun i => ⟨fun g g' => i1 ?_, .of_injective (d • LinearMap.id : (ν → R) →ₗ[A] ν → R) i1 (h.mem i).cont, fun g hg => i1 ?_⟩,
    fun i j => i0 ?_, fun z hz => ?_⟩, fun i => by rw [← e, map_smul]⟩
  · simpa only [Pi.smul_apply, map_smul, smul_add] using (h.mem i).mul g g'
  · simpa only [Pi.smul_apply, smul_zero] using (h.mem i).unr g hg
  · simpa using h.s i j
  · obtain ⟨u, e⟩ := h.strict_eq hc hu h0 hz
    simp only [smul_comm _ d, ← Finset.smul_sum, mul_smul] at e
    exact ⟨θ • u • z g₀, by rw [i2 e, smul_sub, sub_sub_cancel, map_smul]⟩

theorem IsKolyvaginClasses.kills (h : IsKolyvaginClasses A W S Q ℓ Θ κ) {z : Place p} (hz : z ∈ S) (hp : z ∉ pPlaces p) {τ : K.toSubgroup} (hτ : τ • z = z)
    {X : R} (hX : X ∈ nonZeroDivisors R) (hW : W τ = (1 + X) • 1) (hloc : ∀ k ∈ W.cocycles A (S ∪ primes K Q), ∀ n, X ∣ k τ n)
    (I : Ideal R) {e : ν → R} (he : ∀ g : K.toSubgroup, g • z = z → ∀ n, (W g *ᵥ e) n - e n ∈ I) (n : ν) : Θ * e n ∈ I := by
  obtain ⟨κ, h, h0, -⟩ := h.normal hL hc hu
  obtain ⟨y, hy, yI, e', ee, ye⟩ := exists_strict hL hQ I hz hp he
  obtain ⟨u, k⟩ := h.strict_eq hc hu h0 hy
  choose w hw using fun i => hloc _ (h.mem i) n
  have hs (i) : sf K.toSubgroup Q ℓ y (.inl i) ∈ I := I.sum_mem fun n _ => I.mul_mem_left _ (yI _ n)
  generalize sf K.toSubgroup Q ℓ y = s at *
  have k := congrFun₂ k τ n
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hw, ye τ hτ, cobd_apply, MatRep.lin_apply, hW, smul_mulVec,
    one_mulVec, mul_left_comm (s _) X, ← Finset.mul_sum] at k
  have : Θ * e n = ∑ i, s (.inl i) * w i + Θ * u * y g₀ n - Θ * (e' n - e n) :=
    (mul_cancel_left_mem_nonZeroDivisors hX).1 (by linear_combination -k)
  exact this ▸ sub_mem (add_mem (I.sum_mem fun i _ => I.mul_mem_right _ (hs i)) (I.mul_mem_left _ (yI _ _))) (I.mul_mem_left _ (ee n))

end ArtinSoluble.L.Fix
