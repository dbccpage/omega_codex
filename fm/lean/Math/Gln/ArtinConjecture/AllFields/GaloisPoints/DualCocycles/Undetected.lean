import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.PoitouTate
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev}

section
variable {A k V : Type} [CommRing A] [Field k] [Algebra A k] [AddCommGroup V] [Module k V] {X : F.G →* MatrixVectorAlgebra n k} {D : F.G → MatrixVectorAlgebra n k →ₗ[k] k}

variable (A S) in
structure IsCls (θ : F.G → k) : Prop where
  cont : IsCont A θ
  conj : ∀ g h, θ (g * h) = θ (h * g)
  unr : ∀ g, ∀ h ∈ inertiaOff F.G S.set, θ (g * h) = θ g

theorem IsCo.isCls (h : IsCo A S X D) (hu : ∀ g ∈ inertiaOff F.G S.set, X g = 1) {c} (hc : ∀ a, c * a = a * c) : IsCls S A fun g => D g c :=
  ⟨h.cont c, fun g g' => by simp only [h.mul, hc, add_comm], fun g g' a => by simp [h.mul, hu g' a, h.unr g' a]⟩

variable [IsCNL A] (hs : Submodule.span k (Set.range fun g : F.ε.ker => X g) = ⊤)
include hs

theorem exists_quot : ∃ γ : F.G, ∀ D : F.G → MatrixVectorAlgebra n k →ₗ[k] k, IsCo A S X D → (∀ g, F.ε g = 1 → D g = 0) →
    (∀ i, D γ (X γ⁻¹ * .e i i) = 0) → ∀ g, D g = 0 := by
  refine (exists_gamma F).imp fun γ H D h hΓ h0 => ?_
  have h1 (a) : D 1 a = 0 := by rw [hΓ 1 (map_one _)]; rfl
  refine H ⟨⟨⟨{g | D g = 0}, fun {g g'} (a : D g = 0) (c : D g' = 0) => LinearMap.ext (by simp [h.mul, a, c])⟩, LinearMap.ext h1⟩,
    fun {g} (a : D g = 0) => LinearMap.ext fun c => by simpa [a, h1, X_inv'] using (h.mul g⁻¹ g (X g⁻¹ * c)).symm⟩ ?_ ?_ hΓ
  · show IsClosed {g | D g = 0}
    simp only [LinearMap.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun c => (h.cont c).isClosed_zero
  let f := D γ ∘ₗ .mulLeft k (X γ⁻¹)
  have : f = 0 := MatrixVectorAlgebra.trace_ext (fun a => LinearMap.congr_fun (f := f ∘ₗ .mulLeft k a) (g := f ∘ₗ .mulRight k a) <|
    LinearMap.ext_on_range hs fun ⟨g, (hg : F.ε g = 1)⟩ => by
      have := h.mul γ (γ⁻¹ * (g * γ)) (X γ⁻¹ * a)
      rw [mul_inv_cancel_left, hΓ (γ⁻¹ * (g * γ)) (by simp [hg]), h.mul, hΓ g hg] at this
      simpa [f, mul_assoc, X_inv'] using this) h0
  exact LinearMap.ext fun c => by simpa [f, X_inv'] using LinearMap.congr_fun this (X γ * c)

theorem finrank_co (D : F.G → V →ₗ[k] MatrixVectorAlgebra n k →ₗ[k] k) (h : ∀ y, IsCo A S X fun g => D g y) (inj : ∀ y, (∀ g, D g y = 0) → y = 0)
    (h1 : ∀ y g, F.ε g = 1 → D g y 1 = 0) (hz : ∀ j y g, F.ε g = 1 → D g y (.z j) = 0) : finrank k V ≤ (n + 1) ^ 2 + n := by
  obtain ⟨γ, hγ⟩ := exists_quot (A := A) (S := S) hs
  obtain ⟨s, e⟩ := (Finsupp.linearCombination k fun g : F.ε.ker => X g).exists_rightInverse_of_surjective
    ((Finsupp.range_linearCombination _).trans hs)
  have sk (y) (g g' : F.ε.ker) : D g y (X g') = -D g' y (X g) := by
    have := (h y).mul g g' 1
    rw [mul_one, one_mul, h1 y (g * g') (g * g').2] at this
    linear_combination -this
  obtain ⟨ω, hω⟩ : ∃ ω : V →ₗ[k] MatrixVectorAlgebra n k →ₗ[k] MatrixVectorAlgebra n k →ₗ[k] k, ∀ y a (g : F.ε.ker), ω y a (X g) = -D g y a := by
    refine ⟨((Finsupp.linearCombination k fun g : F.ε.ker => D g) ∘ₗ s).flip, fun y a g => ?_⟩
    conv_rhs => rw [← show _ = a from LinearMap.congr_fun e a]
    simp [Finsupp.linearCombination_apply, Finsupp.sum, sk y _ g]
  have ωX (y) (g : F.ε.ker) : ω y (X g) = D g y := LinearMap.ext_on_range hs fun g' => (hω ..).trans (sk ..).symm
  let f (i l : Fin (n + 1)) : V →ₗ[k] k := if i = l then (D γ).flip (X γ⁻¹ * .e i i) else (ω.flip (.e i i)).flip (.e i l)
  refine (LinearMap.finrank_le_finrank_of_injective (f := .prod (.pi fun a : Fin (n + 1) × Fin (n + 1) => f a.1 a.2)
    (.pi fun j : Fin n => (ω.flip (.e j.succ j.castSucc)).flip (.e j.castSucc j.succ))) ?_).trans (by simp [sq])
  refine (injective_iff_map_eq_zero _).2 fun y e => ?_
  have f0 (i l) : f i l y = 0 := congrFun (congrArg Prod.fst e) (i, l)
  have : ω y = 0 := by
    have ker {c} (H : ∀ g, F.ε g = 1 → D g y c = 0) (a) : ω y a c = 0 :=
      LinearMap.congr_fun (f := (ω y).flip c) (g := 0) (LinearMap.ext_on_range hs fun g => by simpa [ωX] using H g g.2) a
    refine MatrixVectorAlgebra.cyclic_ext (fun a a' c => ?_) (ker (h1 y)) (fun a c => MatrixVectorAlgebra.mem_of_z (W := LinearMap.ker (ω y a)) fun j => ker (hz j y) a)
      (fun i l a => by simpa [f, a] using f0 i l) (congrFun (congrArg Prod.snd e))
    refine LinearMap.congr_fun₂ (f := (LinearMap.mul k _).compr₂ ((ω y).flip c))
      (g := (ω y).compl₂ (.mulRight k c) + ((ω y).compl₂ (.mulLeft k c)).flip)
      (LinearMap.ext_on_range hs fun g => LinearMap.ext_on_range hs fun g' => ?_) a a'
    have : ω y (X g * X g') = D (g * g') y := by rw [← map_mul]; exact ωX y (g * g')
    simp [this, ωX, (h y).mul]
  exact inj y (hγ _ (h y) (fun g hg => (ωX y ⟨g, hg⟩).symm.trans (by simp [this])) fun i => by simpa [f] using f0 i i)
end

theorem eventually_good {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {V : Type} [AddCommGroup V] [Module z.k V]
    [FiniteDimensional z.k V] (Θ : F.G → V →ₗ[z.k] z.k) (h : ∀ y, IsCls S (Y n b S) fun g => Θ g y) :
    ∀ᶠ T in big F, ∀ y, (∀ w ∈ T.primes, z.pt.Good w S → Θ (frob w) y = 0) → ∀ g, F.ε g = 1 → Θ g y = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule z.k V, ∀ y, y ∈ N ↔ ∀ g, F.ε g = 1 → Θ g y = 0 :=
    ⟨⨅ (g) (_ : F.ε g = 1), LinearMap.ker (Θ g), by simp⟩
  obtain ⟨C, hC⟩ := N.exists_isCompl
  obtain ⟨t, d⟩ := dense_regular h0 hs
  refine (eventually_detects (S := S) (fun g => ⨅ _ : Function.Injective fun i => z.pt.χ i g, LinearMap.ker (Θ g ∘ₗ C.subtype))
    fun y hy => ?_).mono fun T H y hy => ?_
  · have o := (h y).cont.isOpen_ne 0
    refine ⟨_, ⟨t.isOpen.inter o, fun g a c => ⟨t.conj g a.1 c, ?_⟩, fun g a c hc => ⟨t.level g a.1 c hc, ((h y).unr g c hc).trans_ne a.2⟩, ?_⟩,
      fun g a _ m => a.2 ((Submodule.mem_iInf _).1 m a.1)⟩
    · rw [Set.mem_setOf, (h y).conj, inv_mul_cancel_left]; exact a.2
    obtain ⟨g, a, c⟩ : ∃ g, F.ε g = 1 ∧ Θ g y ≠ 0 := by
      by_contra! H
      exact hy (Subtype.ext (Submodule.disjoint_def.1 hC.1 _ ((hN _).2 H) y.2))
    obtain ⟨g, a, c⟩ := mem_closure_iff.1 (d a) _ o c
    exact ⟨g, ⟨c.1, a⟩, c.2⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top.ge (Submodule.mem_top (x := y)))
  obtain rfl : c = 0 := congrArg Subtype.val <| H ⟨c, hc⟩ fun w m f => (Submodule.mem_iInf _).2 fun i => by
    simpa [(hN a).1 ha (frob w) (f.deep.2 ⟨frob_mem w, (frob w).2⟩)] using hy w m ⟨f, i⟩
  rwa [add_zero, ← hN]

end ArtinAllFields.Gal.Det
