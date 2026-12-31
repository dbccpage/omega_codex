import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Transitivity.LongPaths

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Module Submodule Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V U J : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [Fintype J] {n : ℕ}
section
variable {N : Set (V → V)} {ψ χ : Pt p V} {v : V → ℂ_[p]} {T : End ℂ_[p] (V → ℂ_[p])} {k : V → V}
omit [IsTopologicalGroup V]
theorem ps_zk' {ψ : Pt p V} (c : Continuous k) (m : ∀ a b, k (a * b) = k a * k b) (f : ∀ y, ψ (k y) = ψ y) {d} (h : d ∈ ContinuousTwistedCocycles ψ) : d ∘ k ∈ ContinuousTwistedCocycles ψ :=
  mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 h).1.comp c, fun a b => by simp [m, (mem_continuousTwistedCocycles_iff₂.1 h).2, f]⟩
theorem sum_mapDomain_smul_comp (b : (V → V) →₀ ℂ_[p]) (f : (V → V) → V → V) (d : V → ℂ_[p]) : ((b.mapDomain f).sum fun k a => a • d ∘ k) = b.sum fun k a => a • d ∘ f k :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])
theorem ps_md' (b : (V → V) →₀ ℂ_[p]) (f : (V → V) → V → V) (g : (V → V) → ℂ_[p]) : ((b.mapDomain f).sum fun k a => a * g k) = b.sum fun k a => a * g (f k) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])
theorem support_mapDomain_subset_of_maps {b : (V → V) →₀ ℂ_[p]} {f : (V → V) → V → V} (h : ↑b.support ⊆ N) (m : ∀ l ∈ N, f l ∈ N) : ↑(b.mapDomain f).support ⊆ N := fun l q => by
  obtain ⟨l, a, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support q)
  exact m l (h a)
theorem ps_sc (b : (V → V) →₀ ℂ_[p]) (d : V → ℂ_[p]) (k : V → V) : (b.sum fun l a => a • d ∘ (l ∘ k)) = (b.sum fun l a => a • d ∘ l) ∘ k := funext fun y => by simp [Finsupp.sum]
theorem funLeft_comp_mem_directionSteps (m : ∀ l ∈ N, l ∘ k ∈ N) (h : T ∈ DirectionSteps N ψ χ v) : LinearMap.funLeft _ _ k ∘ₗ T ∈ DirectionSteps N ψ χ v := by
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := h
  exact ⟨b.mapDomain (· ∘ k), ⟨⟨support_mapDomain_subset_of_maps b1 m, fun c z => by rw [sum_mapDomain_smul_comp, ps_sc, show (b.sum fun l a => a • c ∘ l) = 0 from b2 c z]; rfl⟩, fun v a c z x y => (ps_md' b _ fun l => v (l x) * c (l y)).trans (b3 v a c z _ _)⟩,
    fun c z s r => by rw [sum_mapDomain_smul_comp, ps_sc, ← b4 c z s r]; rfl⟩
theorem comp_funLeft_mem_directionSteps (m : ∀ l ∈ N, k ∘ l ∈ N) (c : Continuous k) (u : ∀ a b, k (a * b) = k a * k b) (f : ∀ y, ψ (k y) = ψ y) (g : ∀ y, χ (k y) = χ y) (h : T ∈ DirectionSteps N ψ χ (v ∘ k)) : T ∘ₗ LinearMap.funLeft _ _ k ∈ DirectionSteps N ψ χ v := by
  obtain ⟨b, ⟨⟨b1, b2⟩, b3⟩, b4⟩ := h
  exact ⟨b.mapDomain (k ∘ ·), ⟨⟨support_mapDomain_subset_of_maps b1 m, fun d z => by rw [sum_mapDomain_smul_comp]; exact b2 (d ∘ k) (ps_zk' (ψ := ψ * χ) c u (fun y => congrArg₂ (· * ·) (f y) (g y)) z)⟩, fun v a d z x y => (ps_md' b _ fun l => v (l x) * d (l y)).trans (b3 (v ∘ k) (ps_zk' c u f a) (d ∘ k) (ps_zk' c u g z) x y)⟩,
    fun d z s r => by rw [sum_mapDomain_smul_comp]; exact b4 (d ∘ k) (ps_zk' c u g z) (s ∘ k) ⟨r.1.comp c, fun a b => by simp [u, r.2, f, g]⟩⟩
theorem ps_bd [IsTopologicalGroup V] (f : ∀ l ∈ N, ∀ y, χ (l y) = χ y) (c : Continuous χ) {o} (n : χ o ≠ 1) (z : v ∈ ContinuousTwistedCocycles ψ) (h : T ∈ DirectionSteps N ψ χ v) : T (⇑χ - 1) = 0 := by
  obtain ⟨b, ⟨⟨b1, -⟩, b3⟩, b4⟩ := h
  rw [b4 _ (ps_s1.2 χ c) (v * χ) ⟨(mem_continuousTwistedCocycles_iff₂.1 z).1.mul c, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 z).2]; ring⟩]
  refine funext fun y => mul_left_cancel₀ (sub_ne_zero.2 n) (.trans ?_ ((congrArg (χ y * ·) (b3 v z _ (ps_s1.2 χ c) y o)).trans (by simp)))
  simp only [Finsupp.sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l m => by simp [f l (b1 m)]; ring
end
variable {O K : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] [Group K] {j : O →* U} {o : O} {κ : U → O} {ψ χ ω : Pt p U} {v c : U → ℂ_[p]}
variable (j o κ ω) in
def psX : (O → ℂ_[p]) →ₗ[ℂ_[p]] U → ℂ_[p] := LinearMap.pi fun y => ω y • LinearMap.proj (κ y) - LinearMap.proj o
variable (hκ : ∀ y, j (κ y) = y⁻¹ * j o * y)
include hκ
omit [IsTopologicalGroup U] [TopologicalSpace O] [IsTopologicalGroup O]
theorem ps_x (z : c ∈ ContinuousTwistedCocycles ω) : psX o κ ω (c ∘ j) = (ω (j o) - 1) • c := funext fun y => by
  have a := (mem_continuousTwistedCocycles_iff₂.1 z).2 y (j (κ y))
  rw [hκ, ← mul_assoc, mul_inv_cancel_left, (mem_continuousTwistedCocycles_iff₂.1 z).2, ← hκ] at a
  show ω y * c (j (κ y)) - c (j o) = (ω (j o) - 1) * c y
  linear_combination -a
theorem ps_xi (n : ω (j o) ≠ 1) (z : c ∈ ContinuousTwistedCocycles ω) (h : c ∘ j = 0) : c = 0 := (smul_eq_zero.1 ((ps_x hκ z).symm.trans (by rw [h, map_zero]))).resolve_left (sub_ne_zero.2 n)
theorem ps_up [TopologicalSpace O] (r : K →* MulAut U) (r' : K →* MulAut O) (e : ∀ k y, j (r' k y) = r k (j y)) (hr : ∀ k, Continuous (r k) ∧ ∀ φ : Pt p U, Continuous φ → ∀ y, φ (r k y) = φ y) (cj : Continuous j)
    (cψ : Continuous ψ) (cχ : Continuous χ) (n : ψ (j o) ≠ 1) (n' : χ (j o) ≠ 1) (z : v ∈ ContinuousTwistedCocycles ψ) (z' : c ∈ ContinuousTwistedCocycles χ) (s : ∃ s, IsCupProductPrimitive₂ ψ χ v c s) {T} (h : T ∈ DirectionSteps (Set.range fun k => ⇑(r' k)) (ψ.comp j) (χ.comp j) (v ∘ j)) :
    ∃ d ∈ ContinuousTwistedCocycles (ψ * χ), T (c ∘ j) = d ∘ j := by
  obtain ⟨b, ⟨⟨b1, -⟩, b3⟩, b4⟩ := h
  obtain ⟨s, s1, s2⟩ := s
  choose q hq using fun l : b.support => b1 l.2
  have zj : ∀ {φ : Pt p U} {d}, d ∈ ContinuousTwistedCocycles φ → d ∘ j ∈ ContinuousTwistedCocycles (φ.comp j) := fun h => mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 h).1.comp cj, fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 h).2]⟩
  have zk : ∀ {φ : Pt p U} {d} (l), Continuous φ → d ∈ ContinuousTwistedCocycles φ → d ∘ r (q l) ∈ ContinuousTwistedCocycles φ := fun l a => ps_zk' (hr _).1 (map_mul _) ((hr _).2 _ a)
  have F : ∀ x y, ∑ l, b l.1 * (v (r (q l) x) * c (r (q l) y)) = 0 := fun x y => by
    have := ps_xi hκ n' (sum_mem (t := Finset.univ) fun l _ => smul_mem _ (b l.1 * v (r (q l) x)) (zk l cχ z')) (funext fun y => by
      have := ps_xi hκ n (sum_mem (t := Finset.univ) fun l _ => smul_mem _ (b l.1 * c (r (q l) (j y))) (zk l cψ z)) (funext fun x => by
        have := b3 _ (zj z) _ (zj z') x y
        rw [Finsupp.sum, ← Finset.sum_coe_sort] at this
        simpa [← hq, e, mul_assoc, mul_comm, mul_left_comm] using this)
      simpa [mul_assoc, mul_comm, mul_left_comm] using congrFun this x)
    simpa [mul_assoc] using congrFun this y
  refine ⟨∑ l, b l.1 • s ∘ r (q l), mem_continuousTwistedCocycles_iff₂.2 ⟨?_, fun x y => ?_⟩, ?_⟩
  · exact (continuous_finsetSum Finset.univ fun l _ => (s1.comp (hr (q l)).1).const_smul (b l.1)).congr fun y => by simp
  · have := F x y
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_mul, s2, (hr _).2 _ cψ, (hr _).2 _ cχ, smul_eq_mul, MonoidHom.mul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero (χ x), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [b4 _ (zj z') (s ∘ j) ⟨s1.comp cj, fun a b => by simp [s2]⟩, Finsupp.sum, ← Finset.sum_coe_sort]
  exact funext fun y => by simp [← hq, e]
end ProPGrothendieck.VirtuallySolubleAction
