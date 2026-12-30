import Mathlib
namespace ArtinSoluble.TorusCoord
variable {p : ℕ} [hp : Fact p.Prime]

theorem smul_mem_of_isClosed {M : Type*} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [ContinuousSMul ℤ_[p] M] (H : AddSubgroup M) (hH : IsClosed (H : Set M)) (a : ℤ_[p]) {x : M}
    (hx : x ∈ H) : a • x ∈ H := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => a • x ∈ H) a
    (hH.preimage (f := fun a : ℤ_[p] => a • x) (by fun_prop)) fun n => ?_
  rw [Nat.cast_smul_eq_nsmul]; exact H.nsmul_mem hx n

theorem exists_form {n : ℕ} (H : Submodule ℤ_[p] (Fin n → ℤ_[p])) (h : H ≠ ⊤) :
    ∃ (f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p]), (∀ x ∈ H, (p : ℤ_[p]) ∣ f x) ∧ ∃ y, f y = 1 := by
  classical
  obtain ⟨m, bM, bN, f, a, snf⟩ := H.smithNormalForm (Pi.basisFun ℤ_[p] (Fin n))
  obtain ⟨i, hi⟩ : ∃ i, bM i ∉ H := by
    by_contra! hc
    exact h (top_unique (bM.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hc)))
  refine ⟨bM.coord i, fun x hx => ?_, bM i, by simp⟩
  have := congrArg Subtype.val (bN.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at this
  rw [← this, map_sum]
  refine Finset.dvd_sum fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  refine Dvd.dvd.mul_left ?_ _
  rw [snf, map_smul, smul_eq_mul]
  by_cases hk : f k = i
  · refine Dvd.dvd.mul_right ?_ _
    rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
    intro hu
    apply hi
    rw [← hk, ← Submodule.smul_mem_iff_of_isUnit H hu, ← snf]
    exact (bN k).2
  · simp [hk]

theorem exists_coord {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (M : Submodule ℤ_[p] (G → ℤ_[p])) [Module.Finite ℤ_[p] M]
    (hc : ∀ a ∈ M, Continuous a) (ha : ∀ a ∈ M, ∀ g h, a (g * h) = a g + a h)
    (hs : ∀ a, (p : ℤ_[p]) • a ∈ M → a ∈ M) :
    ∃ (n : ℕ) (γ : G → Fin n → ℤ_[p]), Function.Surjective γ ∧ (∀ i, (fun g => γ g i) ∈ M) ∧
      ∀ a ∈ M, ∃ c : Fin n → ℤ_[p], ∀ g, a g = ∑ i, c i * γ g i := by
  classical
  have : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis ℤ_[p] M
  set n := Module.finrank ℤ_[p] M
  let γ : G → Fin n → ℤ_[p] := fun g i => (b i).1 g
  refine ⟨n, γ, ?_, fun i => (b i).2, fun a h => ⟨b.repr ⟨a, h⟩, fun g => ?_⟩⟩
  swap
  · have := congrFun (congrArg Subtype.val (b.sum_repr ⟨a, h⟩)) g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at this
    exact this.symm
  let γ' : Additive G →+ (Fin n → ℤ_[p]) :=
    AddMonoidHom.mk' (fun g => γ g.toMul) fun g h => funext fun i => ha _ (b i).2 _ _
  have hcl : IsClosed (γ'.range : Set (Fin n → ℤ_[p])) :=
    (isCompact_range (f := γ) (continuous_pi fun i => hc _ (b i).2)).isClosed
  let H : Submodule ℤ_[p] (Fin n → ℤ_[p]) :=
    { γ'.range with smul_mem' := fun a x hx => smul_mem_of_isClosed γ'.range hcl a hx }
  suffices H = ⊤ from fun x => (this ▸ Submodule.mem_top : x ∈ H)
  by_contra hne
  obtain ⟨f, hf, y, hy⟩ := exists_form H hne
  choose a haa using fun g => hf (γ g) ⟨Additive.ofMul g, rfl⟩
  let c : Fin n → ℤ_[p] := fun i => f fun j => if i = j then 1 else 0
  have e : (p : ℤ_[p]) • a = ((∑ i, c i • b i : M) : G → ℤ_[p]) := by
    ext g
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← haa, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hM := hs a (e ▸ Subtype.prop _)
  have e' : (p : ℤ_[p]) • (⟨a, hM⟩ : M) = ∑ i, c i • b i := Subtype.ext e
  have hd : ∀ i, (p : ℤ_[p]) ∣ c i := fun i => by
    have := congrFun (b.repr_sum_self c) i
    rw [← e', map_smul] at this
    exact ⟨_, this.symm⟩
  have : (p : ℤ_[p]) ∣ 1 := by
    rw [← hy, LinearMap.pi_apply_eq_sum_univ]
    exact Finset.dvd_sum fun i _ => (hd i).mul_left _
  exact PadicInt.prime_p.not_dvd_one this

theorem isUnit_two (h2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  have : IsUnit ((2 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out Nat.prime_two).2 h2
  simpa using this

theorem toZMod_eq_iff {x y : ℤ_[p]} : PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

open Polynomial in
theorem exists_sqrt (h2 : p ≠ 2) {u : ℤ_[p]} (hu : PadicInt.toZMod u = 1) :
    ∃ s : ℤ_[p], s ^ 2 = u ∧ PadicInt.toZMod s = 1 := by
  have h1 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.1 (isUnit_two h2)
  have hd : aeval (1 : ℤ_[p]) (derivative (X ^ 2 - C u : ℤ_[p][X])) = 2 := by simp; norm_num
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (p := p) (F := (X ^ 2 - C u : ℤ_[p][X])) (a := 1) (by
    rw [hd, h1]
    simpa using (toZMod_eq_iff (x := 1) (y := u)).1 (by simp [hu]))
  rw [hd, h1] at hz1
  exact ⟨z, by simpa [sub_eq_zero] using hz, by simpa using toZMod_eq_iff.2 hz1⟩

theorem norm_sq_sub_sq (h2 : p ≠ 2) {s t : ℤ_[p]} (hs : PadicInt.toZMod s = 1)
    (ht : PadicInt.toZMod t = 1) : ‖s ^ 2 - t ^ 2‖ = ‖s - t‖ := by
  have h1 : ‖(2 : ℤ_[p])‖ = 1 := PadicInt.isUnit_iff.1 (isUnit_two h2)
  have : ‖s + t‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have a := (toZMod_eq_iff (x := s + t) (y := 0)).2 (by simpa using h)
    have b := (toZMod_eq_iff (x := (2 : ℤ_[p])) (y := 0)).1 (by
      rw [← a, map_add, hs, ht, map_ofNat]; norm_num)
    simp [h1] at b
  rw [sq_sub_sq, norm_mul, this, one_mul]

theorem sqrt_unique (h2 : p ≠ 2) {s t : ℤ_[p]} (hs : PadicInt.toZMod s = 1)
    (ht : PadicInt.toZMod t = 1) (h : s ^ 2 = t ^ 2) : s = t := by
  have := norm_sq_sub_sq h2 hs ht
  rw [h, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_eq_zero.1 this.symm)

theorem exists_sqrt_hom (h2 : p ≠ 2) {G : Type*} [Group G] [TopologicalSpace G] (e : G →* ℤ_[p]ˣ)
    (hc : Continuous e) (h1 : ∀ g, PadicInt.toZMod (e g : ℤ_[p]) = 1) :
    ∃ s : G →* ℤ_[p]ˣ, (∀ g, s g ^ 2 = e g) ∧ (∀ g, PadicInt.toZMod (s g : ℤ_[p]) = 1) ∧
      Continuous fun g => (s g : ℤ_[p]) := by
  choose s hs hs1 using fun g => exists_sqrt h2 (h1 g)
  let s' : G →* ℤ_[p] :=
    { toFun := s
      map_one' := sqrt_unique h2 (hs1 _) (by simp) (by simp [hs])
      map_mul' := fun g h => sqrt_unique h2 (hs1 _) (by simp [hs1]) (by simp [hs, mul_pow]) }
  refine ⟨s'.toHomUnits, fun g => Units.ext (hs g), hs1, ?_⟩
  have hc' := Units.continuous_val.comp hc
  rw [continuous_iff_continuousAt] at hc' ⊢
  intro g
  have := hc' g
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero] at this ⊢
  refine this.congr fun h => ?_
  simp only [Function.comp, ← hs]
  exact norm_sq_sub_sq h2 (hs1 _) (hs1 _)

end ArtinSoluble.TorusCoord
