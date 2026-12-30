import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Purity₂.BoundaryIdentity
open Chars
variable {p : ℕ} [hp : Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

variable (p) in
abbrev Tor (n : ℕ) : Type := Multiplicative (Fin n → ℤ_[p])

theorem exists_torus (X : Set G) : ∃ (n : ℕ) (π : G →ₜ* Tor p n), (∀ g ∈ X, π g = 1) ∧
    ∀ {H : Type} [CommGroup H] [TopologicalSpace H] [T1Space H] [IsMulTorsionFree H] (f : G →ₜ* H), (∀ g ∈ X, f g = 1) →
      ∃ f' : Tor p n →ₜ* H, f'.comp π = f := by
  let N := (Subgroup.closure X).topologicalClosure
  have : IsClosed (N : Set G) := isClosed_closure
  obtain ⟨n, q, s, hs, hq⟩ := IsFiniteZpModule.exists_torus (p := p) (G ⧸ N)
  refine ⟨n, q.comp ⟨QuotientGroup.mk' N, continuous_quot_mk⟩, fun g hg => ?_, fun {H} _ _ _ _ f hf => ?_⟩
  · change q (g : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff g).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg)), map_one]
  let F : G ⧸ N →ₜ* H := ⟨QuotientGroup.lift _ f.toMonoidHom (Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 hf) ((isClosed_singleton (x := 1)).preimage f.continuous)), continuous_quot_lift _ f.continuous⟩
  refine ⟨F.comp s, ContinuousMonoidHom.ext fun g => ?_⟩
  have := (F.toMonoidHom.isOfFinOrder ((hq (s (q g) / g)).2 (by simp [hs]))).eq_one'
  rwa [map_div, div_eq_one] at this

variable [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]

variable (C) in
theorem bDense_cone {n : ℕ} (y : Tor p n →ₜ* Multiplicative ℤ_[p]) :
    BDense {ξ | ∃ (θ : Chars (Multiplicative ℤ_[p]) C) (y' : _), IsOfFinOrder θ ∧ θ ≠ 1 ∧ ξ = θ.comp (y * y' ^ p)} := by
  obtain ⟨ζ⟩ := Roots.nonempty (p := p) (C := C)
  have p0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  let θ (k : ℕ) : Chars (Multiplicative ℤ_[p]) C := ζ.e.comp ⟨.mk' (fun a => .ofAdd ((a.toAdd : ℚ_[p]) / p ^ k)) (by simp [add_div]),
    continuous_ofAdd.comp ((continuous_subtype_val.comp continuous_toAdd).div_const _)⟩
  have val k a : θ k a = ζ.e (.ofAdd ((a.toAdd : ℚ_[p]) / p ^ k)) := rfl
  have pw k j a : θ (k + j) a ^ p ^ j = θ k a := by
    rw [val, val, ← map_pow, ← ofAdd_nsmul]; congr 2; simp [pow_add]; field_simp
  have prim k : IsPrimitiveRoot (θ k (.ofAdd 1) : C) (p ^ k) := ζ.isPrimitiveRoot (by simp)
  have one a : θ 0 a = 1 := (ζ.ker _).2 (by simpa using PadicInt.norm_le_one a.toAdd)
  clear_value θ
  obtain ⟨r, r0, r1, hr⟩ := exists_ball (p := p) (θ 1)
  refine .of_cosets (p := p) r0 r1 fun V => ?_
  obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_mem (p := p) V
  refine ⟨⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) _ k⟩, by rintro _ ⟨g, rfl⟩; exact hk g, (θ (1 + k)).comp y, ?_, fun ξ hξ => ?_⟩
  · rintro _ ⟨g, rfl⟩
    change ‖(θ _ (y (g ^ _)) : C) - 1‖ ≤ r
    rw [map_pow, map_pow, pw]; exact hr _ trivial
  have h g : (ξ g : C) ^ p ^ k = 1 := by simpa using congrArg Units.val (hξ _ ⟨g, rfl⟩)
  choose m _ hm using fun g => (prim k).eq_pow_of_pow_eq_one (h g)
  obtain ⟨y', hy⟩ := IsFiniteZpModule.exists_lift (p := p) fun i : Fin n => Multiplicative.ofAdd (1 : ℤ_[p]) ^ m (.ofAdd (Pi.single i 1))
  have e : (θ k).comp y' = ξ := IsFiniteZpModule.pi_ext fun i => Units.ext (by simpa [hy] using hm _)
  refine ⟨θ (1 + k), y', (isOfFinOrder_iff (p := p)).2 ⟨1 + k, ContinuousMonoidHom.ext fun a => ?_⟩, fun e => ?_,
    ContinuousMonoidHom.ext fun g => ?_⟩
  · simpa [one] using pw 0 (1 + k) a
  · exact (prim (1 + k)).ne_one (Nat.one_lt_pow (by omega) hp.1.one_lt) (by simp [e])
  · subst e; simp [add_comm 1 k, ← pw k 1]

theorem along_zero {E : Edge p G} (hD : E.D = ⊤) {f : Chars G C → C} (hf : E.HolNear f) {δ μ : Chars G C} (ζ : Roots p C)
    (ker : ∀ g, E.ℓ g = 1 → μ g = 1) (inf : ¬ IsOfFinOrder (μ E.γ))
    (h : E.Far fun n η => ∀ k : ℕ, η = δ * μ ^ k → f (E.θ ζ n * η) = 0) : ∀ᶠ χ in E.along δ, f χ = 0 := by
  obtain ⟨r, r0, r1, hr⟩ := exists_ball (p := p) μ
  have b (k : ℕ) : μ ^ k ∈ ball C E.D r := ball_anti (Set.subset_univ _) (pow_mem_ball r1 hr k)
  obtain ⟨n, ev, h, s, t⟩ := (Nat.frequently_even.and_eventually ((h.translate δ r r1).and ((E.tendsto_θ_mul ζ δ).eventually
    ((E.eventually_mul_ball (hf.hasSum hD) r1).and ((E.tendsto_norm_t C).eventually (lt_mem_nhds r1)))))).exists
  refine (hf.along_eq_zero_iff hD).2 (congrFun (Laurent.strassmann_circle (r0.trans t) ?_))
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => E.t (E.θ ζ n * δ * μ ^ k)) (fun i j e => ?_) fun k => ⟨?_, ?_⟩
  · exact injective_pow_iff_not_isOfFinOrder.2 inf (Units.ext (by simpa [Edge.t] using e))
  · exact E.norm_t_mul ((b k _ E.γ_mem).trans_lt t)
  have e := E.lcoeff_congr (χ := E.θ ζ n * δ * μ ^ k) (δ := δ) (fun g hg => by simp [ker g hg, E.θ_eq_one ζ n hg]) f
  have z := h ev _ (b k) k rfl
  rw [← mul_assoc] at z
  simpa only [e, z] using s _ (b k)

theorem scaled_zero {E : Edge p G} (hD : E.D = ⊤) {ι τ : Type} {f : τ × ι → Chars G C → C} (hf : ∀ b, E.OverFun (f b))
    (P : MvPolynomial (τ × ι) C) {μ : Chars G C} (ζ : Roots p C) (ker : ∀ g, E.ℓ g = 1 → μ g = 1) (inf : ¬ IsOfFinOrder (μ E.γ))
    {X : Set (Chars G C)} (hX : BDense X) (δ : Chars G C)
    (h : E.Far fun n η => ∀ ξ ∈ X, ∀ k : ℕ, η = δ * ξ * μ ^ k → ∀ s : τ → C, P.eval (fun b => s b.1 * f b (E.θ ζ n * η)) = 0) :
    ∀ᶠ χ in E.near C, ∀ s : τ → C, P.eval (fun b => s b.1 * f b χ) = 0 := by
  let R : Subalgebra C (Chars G C → C) :=
    { carrier := {f | E.OverFun f}, mul_mem' := Edge.OverFun.mul, add_mem' := Edge.OverFun.add, algebraMap_mem' := Edge.OverFun.const }
  let Q : MvPolynomial τ R := P.eval₂ (MvPolynomial.C.comp (algebraMap C R)) fun b => .X b.1 * .C ⟨f b, hf b⟩
  have key χ : (∀ s : τ → C, P.eval (fun b => s b.1 * f b χ) = 0) ↔ ∀ m, (Q.coeff m).1 χ = 0 := by
    let e : R →+* C := (Pi.evalRingHom _ χ).comp R.val.toRingHom
    have (s : τ → C) : P.eval (fun b => s b.1 * f b χ) = (Q.map e).eval s := by
      rw [← RingHom.comp_apply, MvPolynomial.eval₂_comp_left]
      change P.eval₂ _ _ = _
      congr 1 <;> ext <;> simp [e]
    have k := (MvPolynomial.funext_iff (p := Q.map e) (q := 0)).symm.trans MvPolynomial.ext_iff
    simp only [← this, map_zero, MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at k
    exact k
  have z m : ∀ᶠ χ in E.near C, (Q.coeff m).1 χ = 0 := by
    refine Edge.OverFun.eq_zero_of_along (Q.coeff m).2 (hX.translate δ fun χ hχ => Set.mem_image_of_mem _ hχ) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact along_zero hD (Q.coeff m).2.1 ζ ker inf (h.mono fun n η _ h k e => (key _).1 (h ξ hξ k e) m)
  filter_upwards [Q.support.eventually_all.2 fun m _ => z m] with χ h
  refine (key χ).2 fun m => ?_
  by_cases e : Q.coeff m = 0
  · rw [e]; rfl
  · exact h m (MvPolynomial.mem_support_iff.2 e)

end ArtinSoluble.L.Purity₂.BoundaryIdentity
