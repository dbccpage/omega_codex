import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Extension.ExistentiallyClosed
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters
noncomputable section
namespace ArtinSoluble.L.Multivectors.MultivectorExtension
open Filter Topology Chars
variable {p : ℕ} [Fact p.Prime] {k C G H : Type} [NontriviallyNormedField k] [NormedField C] [NormedAlgebra k C]
  [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] {x : (C → k) → Chars G k} {χ : Chars G C} {r s : ℝ}

variable (x χ) in
def IsTwistLimit : Prop := ∀ g, IsScalarLimit (fun ρ => (x ρ g : k)) (χ g : C)

variable (x) in
def Null (X : Set (Chars G k)) : Prop := ∀ h : Chars G k → k, Approx X h → ¬ Tendsto (fun ρ => h (x ρ)) (retr k C) (𝓝 0) →
  ∃ ψ ∈ X, h ψ ≠ 0 ∧ ∀ g : Chars G k → k, Approx X g → Tendsto (fun ρ => g (x ρ)) (retr k C) (𝓝 0) → g ψ = 0

theorem Null.affine {X U} (h : Null x X) (hX : Affinoid X) (ν : Chars H k) (φ : H →ₜ* G) (m : ∀ ψ ∈ X, ν * ψ.comp φ ∈ (U : Set _)) :
    Null (fun ρ => ν * (x ρ).comp φ) U := fun _ a n =>
  let ⟨ψ, hψ, ne, z⟩ := h _ (a.affine hX ν φ m) n
  ⟨_, m ψ hψ, ne, fun _ a => z _ (a.affine hX ν φ m)⟩

theorem IsTwistLimit.affine (h : IsTwistLimit x χ) (ν : Chars H k) (φ : H →ₜ* G) :
    IsTwistLimit (fun ρ => ν * (x ρ).comp φ) (Chars.map (algebraMap k C) (norm_algebraMap' C) ν * χ.comp φ) := fun g => by
  have := (IsScalarLimit.const (ν g : k)).mul (h (φ g)); exact this

theorem IsTwistLimit.t (h : IsTwistLimit x χ) (E : Edge p G) : IsScalarLimit (fun ρ => E.t (x ρ)) (E.t χ) := (h _).sub .one

variable [IsFiniteZpModule p G] [IsUltrametricDist k] [IsUltrametricDist C] [NormedAlgebra ℚ_[p] k]

theorem IsTwistLimit.mem_ball {D : Set G} (h : IsTwistLimit x χ) (m : χ ∈ ball C D r) (lt : r < s) (s0 : 0 ≤ s) (s1 : s < 1) (_ : IsFiniteZpModule p G := by assumption) :
    ∀ᶠ ρ in retr k C, x ρ ∈ ball k D s := by
  obtain ⟨t, sub, gen⟩ := IsFiniteZpModule.exists_finset (p := p) D
  filter_upwards [t.eventually_all.2 fun g hg => ((h g).sub .one).norm.eventually_le_const ((m g (sub hg)).trans_lt lt)] with ρ l
  exact ball_anti gen ((ball_closure s0 s1).ge l)

theorem IsTwistLimit.mem_near {E : Edge p G} {c : ℕ} (h : IsTwistLimit x χ) (m : χ ∈ E.nearSet C (c + 2)) : ∀ᶠ ρ in retr k C, x ρ ∈ E.nearSet k (c + 1) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] k C
  obtain ⟨s, a, b⟩ := exists_between (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (E.t_ne_zero m)) (E.norm_t_lt χ) (c + 1).lt_succ_self)
  filter_upwards [h.mem_ball (p := p) (D := {d ∈ E.D | E.ℓ d = 1}) (fun d l => m.2 d l.1 l.2) a (le_trans (by positivity) a.le) (b.trans (E.pow_t_lt χ _)),
    ((h.t E).norm.pow _).eventually_const_le b] with ρ u v
  exact ⟨m.1.trans (a.le.trans v), fun d a b => (u d ⟨a, b⟩).trans v⟩

variable [IsAlgClosed k]

theorem exists_θ (E : Edge p G) (ζ : Roots p C) : ∃ ζ' : Roots p k, ∀ n, Chars.map (algebraMap k C) (norm_algebraMap' C) (E.θ ζ' n) = E.θ ζ n := by
  obtain ⟨e, he⟩ := exists_map_eq (algebraMap k C) (norm_algebraMap' C) (χ := ζ.e) fun g => by
    obtain ⟨n, h⟩ := ζ.exists_pow_eq_one g.toAdd
    have i : IsIntegral k (ζ.e g : C) := .of_pow (pow_pos (Fact.out : p.Prime).pos n) (h.symm ▸ isIntegral_one : IsIntegral k ((ζ.e (.ofAdd g.toAdd) : C) ^ p ^ n))
    exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible i))
  refine ⟨⟨e, fun x => ?_⟩, fun n => ext_val fun g => ?_⟩
  · simp [← ζ.ker, ← he, Units.ext_iff, -Units.val_eq_one]
  · simp [Edge.θ_apply, ← he]

variable (C) in
theorem far_lift {E : Edge p G} {P : ℕ → Chars G k → Prop} (h : E.Far fun n δ => ∀ ζ χ, χ = E.θ ζ n * δ → P n χ) :
    E.Far fun n (δ : Chars G C) => ∀ ζ x, IsTwistLimit x (E.θ ζ n * δ) → ∀ᶠ ρ in retr k C, P n (x ρ) := fun r r1 => by
  obtain ⟨s, a, s1⟩ := exists_between (max_lt r1 one_pos)
  rw [max_lt_iff] at a
  filter_upwards [h s s1] with n h ev δ m ζ x l
  obtain ⟨ζ', e⟩ := exists_θ (k := k) E ζ
  have := l.affine (E.θ ζ' n)⁻¹ (.id G)
  rw [map_inv, e, show (E.θ ζ n)⁻¹ * (E.θ ζ n * δ).comp (.id G) = δ from inv_mul_cancel_left (E.θ ζ n) δ] at this
  exact (this.mem_ball (p := p) m a.1 a.2.le s1).mono fun ρ m => h ev _ m ζ' _ (mul_inv_cancel_left _ (x ρ)).symm

variable [CompleteSpace k]
include p

theorem null_ball [IsMulTorsionFree G] {ϖ : k} (h0 : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1) (m : ∀ ρ, x ρ ∈ ball k .univ ‖ϖ‖) : Null x (ball k .univ ‖ϖ‖) := by
  intro h a n
  have aff := affinoid_ball (G := G) (C := k) h1
  let I : Ideal (tateAlg (ball k (.univ : Set G) ‖ϖ‖)) :=
    { carrier := {f | Tendsto (fun ρ => f.1 ⟨_, m ρ⟩) (retr k C) (𝓝 0)}
      zero_mem' := tendsto_const_nhds
      add_mem' a b := by simpa using Tendsto.add a b
      smul_mem' c f h := by
        obtain ⟨F, a, rfl⟩ := Tate.exists_res aff c
        exact isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ((a.unif.bdd aff.unif).imp fun _ h ρ => h _ (m ρ))) h }
  by_contra! no
  obtain ⟨j, t⟩ := tateAlg.mem_radical h0 h1 (I := I) (f := Tate.res a) fun ψ z => by_contra fun ne =>
    let ⟨g, a, t, ne⟩ := no ψ ψ.2 ne; ne (z (Tate.res a) t)
  refine n (NormedAddGroup.tendsto_nhds_zero.2 fun ε e => (NormedAddGroup.tendsto_nhds_zero.1 t _ (pow_pos e j)).mono fun ρ l => ?_)
  exact lt_of_pow_lt_pow_left₀ j e.le (by rwa [← norm_pow])

theorem isTwistLimit_of_dense {X} (hX : Affinoid X) (m : ∀ ρ, x ρ ∈ X) {D : Set G} (d : Dense (Subgroup.closure D : Set G))
    (h : ∀ g ∈ D, IsScalarLimit (fun ρ => (x ρ g : k)) (χ g : C)) : IsTwistLimit x χ := by
  replace h (g) (hg : g ∈ Subgroup.closure D) : IsScalarLimit (fun ρ => (x ρ g : k)) (χ g : C) := by
    induction hg using Subgroup.closure_induction with
    | mem g m => exact h g m
    | one => simpa using IsScalarLimit.one
    | mul _ _ _ _ a b => simpa using a.mul b
    | inv _ _ a => simpa using a.inv (Units.ne_zero _)
  unfold IsTwistLimit IsScalarLimit
  refine fun g => NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  obtain ⟨g', hg, a, b⟩ := d.inter_nhds_nonempty ((((continuous_const_mul g⁻¹).tendsto' g 1 (by simp)).eventually (hX.equi _ (half_pos e))).and
    ((continuous_val χ).tendsto g (Metric.ball_mem_nhds _ (half_pos e))))
  filter_upwards [((h g' hg).sub (.self (χ g : C))).norm.eventually_le_const (mem_ball_iff_norm.1 b)] with ρ l
  refine (sub_le (b := (x ρ g : k) * ((x ρ (g⁻¹ * g') : k) - 1)) l ?_ (by simp [mul_sub])).trans_lt (half_lt_self e)
  rw [norm_mul, Chars.norm_eq_one, one_mul]; exact a _ (m ρ)

variable (k χ) in
structure Lift where
  x : (C → k) → Chars G k
  X : Set (Chars G k)
  lim : IsTwistLimit x χ
  aff : Affinoid X
  mem : ∀ ρ, x ρ ∈ X
  null : Null x X
  same : ∀ ψ ∈ X, ∀ g c, algebraMap k C c = χ g → ψ g = c

variable (k χ) in
theorem nonempty_lift : Nonempty (Lift k χ) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] k C
  obtain ⟨N, mem⟩ : ∃ N : Subgroup G, ∀ g, g ∈ N ↔ (χ g : C) ∈ (algebraMap k C).fieldRange :=
    ⟨{ carrier := {g | (χ g : C) ∈ (algebraMap k C).fieldRange}
       one_mem' := ⟨1, by simp⟩
       mul_mem' := fun ⟨a, h⟩ ⟨b, l⟩ => ⟨a * b, by simp [h, l]⟩
       inv_mem' := fun ⟨a, h⟩ => ⟨a⁻¹, by simp [h]⟩ }, fun _ => .rfl⟩
  have cl : IsClosed (N : Set G) := by
    convert (algebraMap_isometry k C).isClosedEmbedding.isClosed_range.preimage (continuous_val χ); exact Set.ext mem
  have := IsFiniteZpModule.subgroup (p := p) N cl
  have : IsMulTorsionFree (G ⧸ N) := .of_not_isOfFinOrder fun g ne f => ne <| by
    induction g using QuotientGroup.induction_on with | _ g =>
    obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
    obtain ⟨c, e⟩ := (mem _).1 ((QuotientGroup.eq_one_iff (g ^ n)).1 e)
    have i : IsIntegral k (χ g : C) := .of_pow n0 (by simpa [e] using isIntegral_algebraMap (A := C) (x := c))
    rw [QuotientGroup.eq_one_iff, mem]
    exact minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible i))
  obtain ⟨ν, hν⟩ : ∃ ν : Chars G k, ∀ g ∈ N, algebraMap k C (ν g) = χ g := by
    let i : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩
    obtain ⟨μ, e⟩ := exists_map_eq (algebraMap k C) (norm_algebraMap' C) (χ := χ.comp i) fun g => (mem g).1 g.2
    obtain ⟨ν, rfl, -⟩ := exists_extend_of_injective (p := p) (φ := i) Subtype.val_injective μ
    exact ⟨ν, fun g m => congrArg (fun χ : Chars N C => (χ ⟨g, m⟩ : C)) e⟩
  let π : G →ₜ* G ⧸ N := ⟨QuotientGroup.mk' N, QuotientGroup.continuous_mk⟩
  obtain ⟨ξ, e⟩ := Chars.exists_descend (φ := π) (QuotientGroup.mk'_surjective N) (χ / Chars.map (algebraMap k C) (norm_algebraMap' C) ν)
    fun g h => by rw [Chars.div_apply, div_eq_one]; exact Units.ext (hν g ((QuotientGroup.eq_one_iff g).1 h)).symm
  obtain ⟨r, r0, r1, hξ⟩ := exists_ball (p := p) ξ
  obtain ⟨s, rs, s1⟩ := exists_between r1
  obtain ⟨_, ⟨ϖ0, ϖ1, ϖ, rfl⟩, le⟩ := Tate.exists_isRad p k s1
  obtain ⟨n, b, hb⟩ := exists_torusBasis (p := p) (G ⧸ N)
  have this (ρ : C → k) : ∃ y ∈ ball k .univ ‖ϖ‖, (∀ i, ‖ρ (ξ (b i)) - 1‖ ≤ ‖ϖ‖) → ∀ i, (y (b i) : k) = ρ (ξ (b i)) := by
    by_cases h : ∀ i, ‖ρ (ξ (b i)) - 1‖ ≤ ‖ϖ‖
    · obtain ⟨y, e, m⟩ := exists_of_free hb.free _ fun i => (h i).trans_lt ϖ1
      exact ⟨y, m _ ϖ0.le h, fun _ => e⟩
    · exact ⟨1, one_mem_ball ϖ0.le, h.elim⟩
  choose y m hy using this
  have aff := affinoid_ball (p := p) (G := G ⧸ N) (C := k) ϖ1
  have l : IsTwistLimit y ξ := isTwistLimit_of_dense (p := p) aff m hb.dense (Set.forall_mem_range.2 fun i => (IsScalarLimit.self _).congr
    ((eventually_all.2 fun i => ((IsScalarLimit.self _).sub .one).norm.eventually_le_const ((hξ (b i) trivial).trans_lt (rs.trans_le le))).mono
      fun ρ h => (hy ρ h i).symm))
  replace l := l.affine ν π
  rw [e, mul_div_cancel] at l
  refine ⟨_, _, l, aff.affine ν π, fun ρ => ⟨_, m ρ, rfl⟩, (null_ball (p := p) (norm_pos_iff.1 ϖ0) ϖ1 m).affine aff ν π fun _ m => ⟨_, m, rfl⟩, ?_⟩
  rintro _ ⟨ψ, -, rfl⟩ g c h
  have m := (mem g).2 ⟨c, h⟩
  simp [show π g = 1 from (QuotientGroup.eq_one_iff g).2 m, (algebraMap k C).injective (h.trans (hν g m).symm)]

end ArtinSoluble.L.Multivectors.MultivectorExtension
