import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix MvPowerSeries ProPGrothendieck.IR
open scoped MvPowerSeries.WithPiTopology
theorem matrix_bilin_eq_sum_single {S : Type} [CommRing S] {r : ℕ} (γ : Matrix (Fin r) (Fin r) S →ₗ[S] Matrix (Fin r) (Fin r) S →ₗ[S] S) (u v) :
    γ u v = ∑ t : (Fin r × Fin r) × Fin r × Fin r, γ (single t.1.1 t.1.2 1) (single t.2.1 t.2.2 1) * (u t.1.1 t.1.2 * v t.2.1 t.2.2) := by
  have e : ∀ u : Matrix (Fin r) (Fin r) S, u = ∑ t : Fin r × Fin r, u t.1 t.2 • single t.1 t.2 1 := fun u => by
    rw [Fintype.sum_prod_type]; simpa using matrix_eq_sum_single u
  conv_lhs => rw [e u, e v]
  rw [Fintype.sum_prod_type (α₁ := Fin r × Fin r), LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun t' _ => by rw [map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul]; ring
variable {p : ℕ} [Fact p.Prime] {I K N : Type} [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] [Group N] {r : ℕ} (ρ : N →* Matrix (Fin r) (Fin r) K)
  {d : K} (a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (d0 : d ≠ 0) (ha : ∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order)
include d0 ha in
theorem adjoint_coefficient_const_of_descends [TopologicalSpace N] [IsTopologicalGroup N] (ca : ∀ k, Continuous (a · k)) (M : Subgroup N) [nM : M.Normal]
    (z : ∀ φ : N → ℂ_[p], Continuous φ → (∀ m ∈ M, φ m = 0) → (∀ g h, φ (g * h) = φ g + φ h) → φ = 0) (B : Matrix (Fin r) (Fin r) K →ₗ[K] Matrix (Fin r) (Fin r) K →ₗ[K] K)
    (hb : ∀ h, ∀ m ∈ M, B (ρ (h * m)) (ρ (h * m)⁻¹) = B (ρ h) (ρ h⁻¹)) (g : N) : B (ρ g) (ρ g⁻¹) = B (ρ 1) (ρ 1⁻¹) := by
  classical
  let μ : Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p]) →+* Matrix (Fin r) (Fin r) K := (algebraMap _ K).mapMatrix
  have inj : Function.Injective μ := map_injective (IsFractionRing.injective _ K)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (MvPowerSeries I ℚ_[p])) fun t : (Fin r × Fin r) × Fin r × Fin r => B (single t.1.1 t.1.2 1) (single t.2.1 t.2.2 1)
  choose y hy using hc
  have c0 : algebraMap _ K c.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
  obtain ⟨β, hβ⟩ : ∃ β : Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p]) →ₗ[MvPowerSeries I ℚ_[p]] Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p]) →ₗ[MvPowerSeries I ℚ_[p]] MvPowerSeries I ℚ_[p],
      ∀ u v, algebraMap _ K (β u v) = algebraMap _ K c.1 * B (μ u) (μ v) := by
    refine ⟨LinearMap.mk₂ _ (fun u v => ∑ t, y t * (u t.1.1 t.1.2 * v t.2.1 t.2.2)) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (fun _ _ _ => ?_), fun u v => ?_⟩
    · simp only [Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
    · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
    rw [LinearMap.mk₂_apply, map_sum, matrix_bilin_eq_sum_single B, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_mul, map_mul, hy, Algebra.smul_def, mul_assoc]; rfl
  clear hy
  generalize algebraMap _ K c.1 = c at c0 hβ
  have h1 : ∀ u k, μ (a u k) = d • (ρ u - 1) ^ k := fun u k => (ha u k).1.symm
  let α (u) := a u 1 + a u 0
  have h2 : ∀ u, μ (α u) = d • ρ u := fun u => by rw [map_add, h1, h1, ← smul_add]; simp
  have e1 : ∀ g h x x', ρ h * μ x = μ x' → α (g * h) * x = α g * x' := fun g h x x' o => inj (by simp only [map_mul, h2, ← o, smul_mul_assoc, mul_assoc])
  have e2 : ∀ g h x x', μ x * ρ h⁻¹ = μ x' → x * α (g * h)⁻¹ = x' * α g⁻¹ := fun g h x x' o => inj (by simp only [map_mul, h2, ← o, _root_.mul_inv_rev, mul_smul_comm, mul_assoc])
  have f0 : ∀ g, algebraMap _ K (β (α g * a 1 0) (a 1 0 * α g⁻¹)) = c * d ^ 4 * B (ρ g) (ρ g⁻¹) := fun g => by
    simp only [hβ, map_mul μ, h1, h2, pow_zero, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have key : β (α g * a 1 0) (a 1 0 * α g⁻¹) = β (α 1 * a 1 0) (a 1 0 * α 1⁻¹) := MvPowerSeries.ext fun s => (algebraMap ℚ_[p] ℂ_[p]).injective <| by
    let Φ (x x' : Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (g : N) := algebraMap ℚ_[p] ℂ_[p] (coeff s (β (α g * x) (x' * α g⁻¹)))
    let w (t : ((Fin r × Fin r) × Fin r × Fin r) × Finset.HasAntidiagonal.antidiagonal s) (g : N) := algebraMap ℚ_[p] ℂ_[p] (coeff t.2.1.2 (α g t.1.1.1 t.1.1.2 * α g⁻¹ t.1.2.1 t.1.2.2))
    have cα : Continuous α := (ca 1).add (ca 0)
    have ex : ∀ x x', ∃ q : _ → ℂ_[p], Φ x x' = ∑ t, q t • w t := fun x x' => ⟨fun t => algebraMap ℚ_[p] ℂ_[p] (coeff t.2.1.1 (β (single t.1.1.1 t.1.1.2 1 * x) (x' * single t.1.2.1 t.1.2.2 1))), funext fun u => by
      have := matrix_bilin_eq_sum_single (β.compl₁₂ (LinearMap.mulRight _ x) (LinearMap.mulLeft _ x')) (α u) (α u⁻¹)
      simp only [LinearMap.compl₁₂_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] at this
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      simp only [Φ, w, this, map_sum, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [coeff_mul, map_sum, ← Finset.sum_coe_sort]
      simp only [map_mul]⟩
    have cΦ : ∀ x x', Continuous (Φ x x') := fun x x' => by
      obtain ⟨q, e⟩ := ex x x'
      rw [e, Finset.sum_fn]
      exact continuous_finsetSum _ fun t _ => ((continuous_algebraMap _ _).comp ((WithPiTopology.continuous_coeff _ _).comp ((cα.matrix_elem _ _).mul ((cα.comp continuous_inv).matrix_elem _ _)))).const_smul _
    have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range w)
    refine apply_eq_apply_one_of_unipotent_translates (Φ (a 1 0) (a 1 0)) (Submodule.span ℂ_[p] (Set.range w))
      ⟨⟨⟨{φ | Continuous φ ∧ ∀ m ∈ M, φ m = 0}, fun u v => ⟨u.1.add v.1, fun m o => by simp [u.2 m o, v.2 m o]⟩⟩, continuous_const, fun _ _ => rfl⟩, fun t φ u => ⟨u.1.const_smul t, fun m o => by simp [u.2 m o]⟩⟩
      (fun h => ?_) (s.degree + 1) (fun h => ⟨fun m n => Φ (a h m) (a h⁻¹ n), congrArg₂ Φ (inj (by simp [h1])) (inj (by simp [h1])), fun m n u => ?_, fun m n o => funext fun u => ?_⟩) (fun h => ⟨?_, fun m o => ?_⟩) (fun φ o => z φ o.1 o.2) g
    · obtain ⟨q, e⟩ := ex (α h) (α h⁻¹)
      rw [show (fun u => Φ (a 1 0) (a 1 0) (u * h)) = Φ (α h) (α h⁻¹) from funext fun u => by
        simp only [Φ, e1 u h (a 1 0) (α h) (by simp [h1, h2]), e2 u h (a 1 0) (α h⁻¹) (by simp [h1, h2])], e]
      exact sum_mem fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · have a1 := e1 u h (a h m) (a h m + a h (m + 1)) (by rw [map_add, h1, h1, pow_succ', mul_smul_comm, ← smul_add]; congr 1; noncomm_ring)
      have a2 := e2 u h (a h⁻¹ n) (a h⁻¹ n + a h⁻¹ (n + 1)) (by rw [map_add, h1, h1, pow_succ, smul_mul_assoc, ← smul_add]; congr 1; noncomm_ring)
      simp only [Φ, a1, a2, mul_add, add_mul, map_add, LinearMap.add_apply]
      ring
    · have a1 := add_le_order_matrix_mul (x := α u) (m := 0) (fun _ _ => zero_le) (ha h m).2
      have a2 := add_le_order_matrix_mul (y := α u⁻¹) (n := 0) (ha h⁻¹ n).2 fun _ _ => zero_le
      show algebraMap _ _ (coeff s _) = 0
      rw [matrix_bilin_eq_sum_single, map_sum, Finset.sum_eq_zero fun t _ => coeff_of_lt_order (lt_of_lt_of_le ?_ ((le_add_left ((add_le_add (a1 _ _) (a2 _ _)).trans le_order_mul)).trans le_order_mul)), map_zero]
      exact_mod_cast (by omega : s.degree < 0 + m + (n + 0))
    · exact ((cΦ _ _).comp (continuous_mul_const h)).sub continuous_const
    · have : β (α (m * h) * a 1 0) (a 1 0 * α (m * h)⁻¹) = β (α h * a 1 0) (a 1 0 * α h⁻¹) := IsFractionRing.injective _ K (by
        rw [f0, f0, show m * h = h * (h⁻¹ * m * h) by group, hb h _ (nM.conj_mem' m o h)])
      show Φ _ _ (m * h) - Φ _ _ h = 0
      simp only [Φ, this, sub_self]
  have k := congrArg (algebraMap _ K) key
  rw [f0, f0] at k
  exact mul_left_cancel₀ (mul_ne_zero c0 (pow_ne_zero 4 d0)) k
theorem auxMarkingOrReciprocity_holds : NormalSubgroupsSpanOnConstituents := by
  intro p _ I K L N _ _ _ _ _ _ _ r s ρ d a M φ _ d0 ha sp0 hM
  have : CharZero K := (RingHom.charZero_iff ((algebraMap (MvPowerSeries I ℚ_[p]) K).comp MvPowerSeries.C).injective).1 inferInstance
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).1 inferInstance
  let η : N →* Matrix (Fin s) (Fin s) L := (φ : _ →* _).comp (ρ.codRestrict (Algebra.adjoin K (Set.range ρ)) fun g => Algebra.subset_adjoin ⟨g, rfl⟩)
  have sp : Submodule.span L (Set.range η) = ⊤ := by
    have e : Subalgebra.toSubmodule (Algebra.adjoin L (Set.range η)) = Submodule.span L (Set.range η) := by
      rw [Algebra.adjoin_eq_span]
      exact congrArg (fun T : Submonoid _ => Submodule.span L (T : Set (Matrix (Fin s) (Fin s) L))) (Submonoid.closure_eq (MonoidHom.mrange η))
    refine top_unique (sp0.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨⟨x, m⟩, rfl⟩
    refine e.le (show _ ∈ Algebra.adjoin L (Set.range η) from ?_)
    induction m using Algebra.adjoin_induction with
    | mem x o => obtain ⟨g, rfl⟩ := o; exact Algebra.subset_adjoin ⟨g, rfl⟩
    | algebraMap c => exact (φ.commutes c).symm ▸ IsScalarTower.algebraMap_apply K L (Matrix (Fin s) (Fin s) L) c ▸ Subalgebra.algebraMap_mem _ _
    | add x y m m' u v => exact (map_add φ ⟨x, m⟩ ⟨y, m'⟩).symm ▸ add_mem u v
    | mul x y m m' u v => exact (map_mul φ ⟨x, m⟩ ⟨y, m'⟩).symm ▸ mul_mem u v
  refine top_unique (le_trans (ge_of_eq (?_ : Submodule.span L (η '' M) = ⊤)) (Submodule.span_mono (by rintro _ ⟨m, o, rfl⟩; exact ⟨_, ⟨m, o, rfl⟩, rfl⟩)))
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := Subalgebra.toSubmodule (Algebra.adjoin K (Set.range ρ))) φ.toLinearMap
  replace hψ : ∀ g, ψ (ρ g) = η g := fun g => LinearMap.congr_fun hψ ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩
  clear_value η
  have cen : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ι : G →* N), (∀ k, Continuous fun g => a (ι g) k) → ∀ (M : Subgroup G) [M.Normal],
      (∀ φ : G → ℂ_[p], Continuous φ → (∀ m ∈ M, φ m = 0) → (∀ g h, φ (g * h) = φ g + φ h) → φ = 0) → ∀ b, (∀ m ∈ M, η.comp ι m * b = b * η.comp ι m) → ∀ g, η.comp ι g * b = b * η.comp ι g := fun ι ca M _ z b hb g => by
    have h' : ∀ g, ψ (ρ.comp ι g) = η.comp ι g := fun g => hψ _
    generalize η.comp ι = θ at hb h' ⊢
    have : θ g * b * θ g⁻¹ - b = 0 := (Module.forall_dual_apply_eq_zero_iff K _).1 fun l => by
      have := adjoint_coefficient_const_of_descends (ρ.comp ι) (a ∘ ι) d0 (fun u => ha _) ca M z (((LinearMap.mul K _).compl₁₂ (LinearMap.mulRight K b ∘ₗ ψ) ψ).compr₂ l) (fun h m o => by
        show l (ψ _ * b * ψ _) = l (ψ _ * b * ψ _)
        rw [h', h', h', h', map_mul θ, mul_assoc _ (θ m), hb m o, mul_assoc, mul_assoc, ← map_mul θ, _root_.mul_inv_rev, mul_inv_cancel_left, mul_assoc]) g
      change l (ψ _ * b * ψ _) = l (ψ _ * b * ψ _) at this
      rw [h', h', h', h', inv_one, map_one, one_mul, mul_one] at this
      rw [map_sub, this, sub_self]
    conv_rhs => rw [← sub_eq_zero.1 this, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have tf : ∀ {G : Type} [Group G] (φ : G → ℂ_[p]), (∀ g h, φ (g * h) = φ g + φ h) → ∃ ψ : G →* Multiplicative ℂ_[p], (∀ g, ψ g = 1 ↔ φ g = 0) ∧ ∀ g n, 0 < n → φ (g ^ n) = 0 → φ g = 0 := fun φ h =>
    ⟨.mk' φ h, fun _ => .rfl, fun g n o e => (smul_eq_zero.1 ((map_pow (MonoidHom.mk' (M := _) (G := Multiplicative ℂ_[p]) φ h) g n).symm.trans e : n • φ g = 0)).resolve_left o.ne'⟩
  obtain rfl | r0 := Nat.eq_zero_or_pos s
  · exact Subsingleton.elim _ _
  have ab : ∀ {G : Type} [Group G] (ι : G →* N), Submodule.span L (Set.range (η.comp ι)) = ⊤ → Submodule.span L (η.comp ι '' commutator G) = ⊤ := fun {G} _ ι s' => span_image_commutator_eq_top _ s' fun M _ o => by
    let _ : TopologicalSpace G := ⊥
    have : DiscreteTopology G := ⟨rfl⟩
    exact cen ι (fun _ => continuous_of_discreteTopology) M fun φ _ k h => funext fun g => (tf φ h).choose_spec.2 g s r0 (k _ (o g))
  obtain (rfl | ⟨_, _, _, e, τ, cτ, rfl, ca⟩) := hM
  · exact ab (.id N) sp
  obtain ⟨H, ⟨cl, ke, s1⟩, mn⟩ := exists_closed_subgroup_pow_mem τ cτ (fun H => IsClosed (H : Set N) ∧ τ.ker ≤ H ∧ Submodule.span L (η '' H) = ⊤) ⟨isClosed_univ, le_top, by rw [Subgroup.coe_top, Set.image_univ, sp]⟩
  have s' : Submodule.span L (Set.range (η.comp H.subtype)) = ⊤ := by rw [← s1, Set.image_eq_range]; rfl
  refine span_image_normal_eq_top_of_scalar_centralizer η sp _ fun b hb => eq_zero_of_commute_of_trace_eq_zero _ s' (cen H.subtype (fun k => (ca k).comp continuous_subtype_val) (τ.ker.subgroupOf H) (fun φ c k h => funext fun g => ?_) b fun m o => hb m o)
  obtain ⟨ψ, u, v⟩ := tf φ h
  have c1 : IsClosed (ψ.ker.map H.subtype : Set N) := cl.isClosedMap_subtype_val _ (by
    rw [show (ψ.ker : Set H) = φ ⁻¹' {0} from Set.ext u]; exact isClosed_singleton.preimage c)
  have c2 : τ.ker ≤ ψ.ker.map H.subtype := fun m o => ⟨⟨m, ke o⟩, (u _).2 (k _ o), rfl⟩
  obtain ⟨n, n0, t, o, w⟩ := mn _ (H.map_subtype_le _) ⟨c1, c2, top_unique ((ab _ s').ge.trans (Submodule.span_mono (by
    rintro _ ⟨m, o, rfl⟩
    exact ⟨m, ⟨m, Abelianization.commutator_subset_ker ψ o, rfl⟩, rfl⟩)))⟩ c1 c2 g g.2
  exact v g n n0 ((Subtype.ext w : t = g ^ n) ▸ (u t).1 o)
end ProPGrothendieck.VirtuallySolubleAction
