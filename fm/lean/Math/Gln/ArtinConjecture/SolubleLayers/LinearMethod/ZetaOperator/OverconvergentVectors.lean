import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarOnePlace
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
noncomputable section
namespace ArtinSoluble.L.Op.BoundaryVectorOperator
open Filter Topology Function IsLocalRing C.Rec Loc Vec Vec.CoefficientExtension₂ Bdry
variable {p : ℕ} [hp : Fact p.Prime] {α P G H Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G}
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {E' : Edge p H} {φ : G →ₜ* H}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {ι : Λ →+* ℂ_[p]}

theorem exists_transfer (𝔈 : Curve p) {K : PField p} [FiniteDimensional ℚ_[p] K] {S₀ : Site K E} (U : S₀.IsUniv) (S : Site K E') (η₀ : ℤ_[p]ˣ)
    (hS : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E'.ℓ (S.π u)).toAdd = ((η₀ : ℤ_[p]) : ℚ_[p]) * logNorm (u : K)) {ν : Chars Kˣ ℂ_[p]}
    (pro : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(ν u : ℂ_[p]) - 1‖ < 1) : ∃ (φ : G →ₜ* H) (ν₀ : Chars G ℂ_[p]), E.IsHom E' φ ∧ (∀ g, ∃ u, ν u = ν₀ g) ∧
      ∀ P : Pt K × Chars G ℂ_[p] → Prop, (∀ᶠ y in S₀.far 𝔈 ℂ_[p], P y) →
        E'.Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = E'.θ ζ n * δ → ∀ ψ, ψ = ν * χ.comp S.π → Loc.IsAlg ψ → ∃ η, P (⟨n, η, ψ⟩, ν₀ * χ.comp φ) := by
  obtain ⟨φ, hφ, eφ⟩ := U.exists_hom S
  obtain ⟨ν₀, l⟩ := Multivectors.FarAux.exists_lifts U pro
  refine ⟨φ, ν₀, hφ, fun g => by obtain ⟨u, k, rfl⟩ := U.exists_unit g; exact ⟨u, Units.ext (l u k).symm⟩,
    fun P val => ((S₀.far_of 1 (by simpa using U.ℓ_π) val).affine ν₀ hφ.mem).mono fun n δ _ h ζ χ eχ ψ eψ o => ?_⟩
  obtain ⟨η, hη⟩ := exists_unit_roots 𝔈 ζ
  obtain ⟨z, hz⟩ := CoefficientExtension₂.exists_roots 𝔈 (η * η₀)
  have e : E.θ z n = (E'.θ ζ n).comp φ := ContinuousMonoidHom.ext fun g => Units.ext <| by
    obtain ⟨u, hu, rfl⟩ := U.exists_unit g
    show _ = (E'.θ ζ n (φ (S₀.π u)) : ℂ_[p])
    rw [eφ u hu, Edge.θ_apply, Edge.θ_apply, hz, hη, hS u hu, U.ℓ_π u hu]
    exact congrArg (ex 𝔈) (by push_cast; ring)
  replace e : E.θ z n * (ν₀ * δ.comp φ) = ν₀ * χ.comp φ := by rw [mul_left_comm, e, eχ]; rfl
  replace h := h z _ hz ψ o
  rw [e] at h
  exact ⟨_, h fun u hu => by show (ν₀ (S₀.π u) : ℂ_[p]) * χ (φ (S₀.π u)) = _; rw [l u hu, eφ u hu, eψ]; rfl⟩

theorem ev_null {x} (h : x ∈ nulls α Λ E) : ∀ᶠ c in atTop, Bdry.Null c x ∧ ∀ a, (x a).Over c c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨m, k⟩ := h.1
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop m] with n a b using ⟨null_mono h a, fun i => (k i).mono a b⟩

variable (hι : IsPoint ι)
include hι

theorem exists_prod [Fintype P] {β : P → Type} (f : α → ∀ v, β v) (inj : f.Injective) {x : ∀ v, β v → E.𝔸 Λ} (h : ∀ v, x v ∈ nulls _ Λ E) :
    ∃ y ∈ nulls α Λ E, ∀ᶠ χ in E.near ℂ_[p], ∀ a, E.val ι (y a) χ = ∏ v, E.val ι (x v (f a v)) χ := by
  classical
  obtain ⟨c, h⟩ := (eventually_all.2 fun v => ev_null (h v)).exists
  have o (s : Finset P) : ∃ m, ∀ a, (∏ v ∈ s, x v (f a v)).Over c m := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, fun _ => over_one⟩
    | cons v s _ ih => simp only [Finset.prod_cons]; exact ⟨_, fun a => ((h v).2 _).mul (ih.choose_spec a)⟩
  choose m o using o
  refine ⟨_, ⟨c, ⟨_, o .univ⟩, fun j => ?_⟩, (E.eventually_conv hι c).mono fun χ (k : Bdry.Conv ..) a => ?_⟩
  · refine ((Set.Finite.pi fun v => (h v).1.2 (j + m {v}ᶜ)).preimage inj.injOn).subset fun a n v _ (k : Bdry.Over ..) => n ?_
    obtain ⟨y, hy, e⟩ := (o {v}ᶜ a).exists_eq
    rw [Set.mem_setOf_eq, Fintype.prod_eq_mul_prod_compl v, e]
    convert k.mul hy using 1; ring
  induction (.univ : Finset P) using Finset.cons_induction with
  | empty => exact k.val_one
  | cons v s _ ih => rw [Finset.prod_cons, Finset.prod_cons, ← ih]; exact k.val_mul ((h v).2 _) (o s a)

theorem exists_map {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [PComplete p O] (hφ : E.IsHom E' φ) (j : O →+* Λ) [IsLocalHom j]
    {x} (h : x ∈ nulls α O E) : ∃ y ∈ nulls α Λ E', ∀ᶠ χ in E'.near ℂ_[p], ∀ a, E'.val ι (y a) χ = E.val (ι.comp j) (x a) (χ.comp φ) := by
  obtain ⟨c, h, k⟩ := (ev_null h).exists
  exact ⟨_, Edge.null_map j hφ h, (E.val_map_uniform hι hφ j c).mono fun χ e a => e _ _ (k a)⟩

variable [IsAdicComplete (maximalIdeal Λ) Λ]

theorem exists_affine (hφ : E.IsHom E' φ) (j : Z2 p →+* Λ) (hj : ι.comp j = inc) (ν : Chars G ℂ_[p]) (η : G →* Λˣ)
    (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ∀ g, ι (η g) = ν g) {x} (h : x ∈ nulls α (Z2 p) E) :
    ∃ y ∈ nulls α Λ E', ∀ᶠ χ in E'.near ℂ_[p], ∀ a, E'.val ι (y a) χ = E.val inc (x a) (ν * χ.comp φ) := by
  let _ := j.toAlgebra
  have : IsLocalHom j := inferInstanceAs (IsLocalHom (algebraMap (Z2 p) Λ))
  obtain ⟨y, h, v1⟩ := exists_map hι (E := E) (E' := E) (φ := .id G) ⟨fun _ h => h, fun _ _ => Iff.rfl⟩ j h
  obtain ⟨c, h, k⟩ := (ev_null h).exists
  obtain ⟨d, m, H⟩ := (E.extends_twist η hη).small (Ideal.le_radical ((Submodule.sub_mem_iff_left _
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))).1 (Ideal.mem_sup_right (E.twist₀_sub_mem η hη _)))) c
  obtain ⟨n, hn⟩ := (E.extends_twist η hη).exists_over
  obtain ⟨z, hz, v2⟩ := exists_map hι hφ (.id Λ) (x := fun a => E.twist η hη (y a))
    ⟨max d (n * (c + 1)), ⟨_, fun i => (hn _ _ _ (k i)).mono (le_max_right _ _) le_rfl⟩,
      fun j => (h.2 (m * j)).mono fun i hi => (H j _ hi).mono (le_max_left _ _) le_rfl⟩
  refine ⟨z, hz, ?_⟩
  filter_upwards [(hφ.tendsto_affine ν).eventually v1, v2, (hφ.tendsto ℂ_[p]).eventually (E.val_twist_uniform hι η hη ν e c)] with χ v1 v2 v3 a
  rw [v2, ι.comp_id, v3 _ _ (k a), v1, hj, show ∀ χ : Chars G ℂ_[p], χ.comp (.id G) = χ from fun _ => rfl]

theorem pairing [Finite P] {a : P → α → E.𝔸 Λ} (h : ∀ j, a j ∈ nulls α Λ E) : ∃ c m, ∃ U ∈ E.near ℂ_[p],
    ∀ (I : Type) [Fintype I] (j : I → P) (g : I → G) (x : I → α → Λ), ∃ Θ : E.𝔸 Λ, Θ.Over c m ∧
      ∀ χ ∈ U, E.val ι Θ χ = ∑ i, χ (g i) * ∑' α, ι (x i α) * E.val ι (a (j i) α) χ := by
  obtain ⟨c, h⟩ := (eventually_all.2 fun v => ev_null (h v)).exists
  refine ⟨c, c, _, E.eventually_conv hι c, fun I _ j g x => ?_⟩
  let r (i α) : Iwasawa Λ G := Iwasawa.of Λ (g i) * algebraMap Λ _ (x i α)
  choose y _ l using fun i => ((h (j i)).1.mul_left (m := 0) fun α => over_algebraMap (r i α)).exists_sum
  have t (i α) := ((h (j i)).2 α).smul (r i α)
  have o (i) : (y i).Over c c := (l i).over (.of_forall fun s => .sum s fun α _ => t i α)
  refine ⟨∑ i, y i, .sum _ fun i _ => o i, fun χ (k : Bdry.Conv ..) => (k.val_sum _ fun i _ => o i).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [← tsum_mul_left]
  refine (HasSum.tsum_eq (L := .unconditional _) ((k.tendsto (o i) (l i)).congr fun s => ?_)).symm
  rw [k.val_sum s fun α _ => t i α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [k.val_mul (over_algebraMap (m := 0) _) ((h _).2 α), k.val_algebraMap]
  refine .trans (congrArg (· * _) (((hι.evHom χ).map_mul _ _).trans ?_)) (mul_assoc _ _ _)
  exact congrArg₂ _ (ev_of ι _ χ) (ev_algebraMap ι _ χ)

end ArtinSoluble.L.Op.BoundaryVectorOperator
