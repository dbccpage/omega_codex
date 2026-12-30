import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.Conjugation
import Gln.AnabelianGeometry.Foundations.PadicGroups.CentralElement.ApproximationNearIdentity
noncomputable section
open Filter Topology
namespace PadicSections.G.FunctionFieldLanglands

theorem commutator_mem_of_closure_sup_zpowers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (G₀ : Subgroup G) [G₀.Normal] (F : G) (hc : IsClosed (G₀ : Set G))
    (hd : (G₀ ⊔ Subgroup.zpowers F).topologicalClosure = ⊤) (a b : G) : a * b * a⁻¹ * b⁻¹ ∈ G₀ := by
  have e : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ G₀ ↔ (a : G ⧸ G₀) * b = b * a := fun a b => by
    rw [← QuotientGroup.eq_one_iff]
    simp [mul_inv_eq_iff_eq_mul]
  have h : ∀ b : G, (F : G ⧸ G₀) * b = b * F → ∀ a : G, (a : G ⧸ G₀) * b = b * a := by
    intro b hb a
    let C := (Subgroup.centralizer {(b : G ⧸ G₀)}).comap (QuotientGroup.mk' G₀)
    have hm : ∀ a, a ∈ C ↔ (a : G ⧸ G₀) * b = b * a := fun a => Subgroup.mem_centralizer_singleton_iff
    have h1 : IsClosed (C : Set G) := by
      have : (C : Set G) = (fun a => a * b * a⁻¹ * b⁻¹) ⁻¹' G₀ :=
        Set.ext fun a => (hm a).trans (e a b).symm
      rw [this]
      exact hc.preimage (by fun_prop)
    have h2 := Subgroup.topologicalClosure_minimal (G₀ ⊔ Subgroup.zpowers F) (t := C)
      (sup_le (fun x hx => (hm x).2 (by rw [(QuotientGroup.eq_one_iff x).2 hx]; simp))
        (Subgroup.zpowers_le.2 ((hm F).2 hb))) h1
    rw [hd] at h2
    exact (hm a).1 (h2 trivial)
  exact (e a b).2 (h b (h F rfl b).symm a)

def ImageMulCentralizer {G B : Type} [Group G] [Monoid B] (π : G →* Bˣ) (H : Subgroup G) : Submonoid B where
  carrier := {b | ∃ g ∈ H, ∃ s : Bˣ, (∀ g, Commute s (π g)) ∧ b = ↑(π g * s)}
  one_mem' := ⟨1, H.one_mem, 1, fun _ => Commute.one_left _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, s, hs, rfl⟩ ⟨h, hh, t, ht, rfl⟩
    refine ⟨_, H.mul_mem hg hh, s * t, fun g => (hs g).mul_left (ht g), ?_⟩
    rw [← Units.val_mul, (hs h).mul_mul_mul_comm, map_mul]

theorem exists_pow_mul_mem_center_image {r : ℕ} [Fact r.Prime] {B : Type} [NormedRing B] [NormedAlgebra ℚ_[r] B]
    [FiniteDimensional ℚ_[r] B] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (G₀ : Subgroup G) [G₀.Normal] (F : G) (hc : IsClosed (G₀ : Set G))
    (hd : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ G₀) (π : G →* Bˣ) (hπ : Continuous fun g => (π g).val)
    (hP : ∀ b : B, (∀ g, b * π g * b = 0) → b = 0) :
    ∃ n, 1 ≤ n ∧ ∃ g ∈ G₀, ∀ h, Commute (π (F ^ n * g)) (π h) := by
  have : CompleteSpace B := FiniteDimensional.complete ℚ_[r] B
  have hle : ImageMulCentralizer π G₀ ≤ ImageMulCentralizer π ⊤ := fun _ ⟨g, _, h⟩ => ⟨g, trivial, h⟩
  have hu : ∀ g ∈ ImageMulCentralizer π ⊤, IsUnit g := by
    rintro _ ⟨g, -, s, -, rfl⟩
    exact Units.isUnit _
  have hm : ∀ g, (π g).val ∈ ImageMulCentralizer π ⊤ := fun g =>
    ⟨g, trivial, 1, fun _ => Commute.one_left _, by simp⟩
  have hcm : ∀ a ∈ ImageMulCentralizer π ⊤, ∀ g ∈ ImageMulCentralizer π ⊤,
      a * g * Ring.inverse a * Ring.inverse g ∈ ImageMulCentralizer π G₀ := by
    rintro _ ⟨g, -, s, hs, rfl⟩ _ ⟨h, -, t, ht, rfl⟩
    refine ⟨_, hd g h, s * t * s⁻¹ * t⁻¹, fun x =>
      (((hs x).mul_left (ht x)).mul_left (hs x).inv_left).mul_left (ht x).inv_left, ?_⟩
    rw [Ring.inverse_unit, Ring.inverse_unit, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
      (hs g).symm.mul_inv, (ht h).symm.mul_inv, (hs h).mul_mul_mul_comm, ← map_inv, ← map_inv,
      ((hs _).mul_left (ht _)).mul_mul_mul_comm,
      (((hs _).mul_left (ht _)).mul_left (hs _).inv_left).mul_mul_mul_comm,
      map_mul, map_mul, map_mul]
  have hL := le_of_commutator_mem_of_conj_sub_mem (k := ℚ_[r]) ((Units.coeHom B).comp π) hP
    (TangentSubmodule r (ImageMulCentralizer π ⊤)) (TangentSubmodule r (ImageMulCentralizer π G₀))
    (fun X ⟨Y, hY, ht⟩ => ⟨Y, fun m => hle (hY m), ht⟩) (lie_mem_tangentSubmodule _ _ hu hcm)
    (fun g X hX => by
      have := conj_sub_mem_tangentSubmodule _ _ hu hcm _ (hm g) X hX
      rwa [Ring.inverse_unit, ← map_inv] at this)
    (fun X hX => mem_tangentVectorSet_of_frequently _ X fun ε hε => by
      have h1 : Tendsto (fun m => 1 + (r : ℚ_[r]) ^ m • X) atTop (𝓝 1) := by
        simpa using ((tendsto_padic_prime_pow_zero (r := r)).smul_const X).const_add (1 : B)
      refine ((h1.eventually (Units.isOpen.mem_nhds isUnit_one)).mono ?_).frequently
      rintro m ⟨s, hs⟩
      refine ⟨X, ⟨1, G₀.one_mem, s, fun g => ?_, by simp [hs]⟩, by simpa using hε⟩
      have h2 : (π g).val * X * (π g⁻¹).val = X := hX g
      rw [map_inv, Units.mul_inv_eq_iff_eq_mul] at h2
      rw [← Commute.units_val_iff, hs]
      exact (Commute.one_left _).add_left (Commute.smul_left h2.symm _))
  obtain ⟨δ, hδ, H⟩ := exists_norm_mul_sub_one_le_half_pow _ _ hle hL
  let C : Subgroup G := (Subgroup.centralizer (Set.range π)).comap π
  have h1 : ∀ g, ‖(π g).val - 1‖ < δ → g ∈ C ⊔ G₀ := by
    intro g hg
    choose x hx hn using H _ (hm g) hg
    choose y hy s hs e using hx
    have t1 : Tendsto (fun n => (π g).val * x n) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hn ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul ‖(π g).val - 1‖
    have hk : IsCompact ((fun y => (π (g * y)⁻¹).val) '' (G₀ : Set G)) :=
      hc.isCompact.image (hπ.comp (by fun_prop))
    obtain ⟨_, ⟨z, hz, rfl⟩, φ, hφ, t2⟩ := hk.tendsto_subseq fun n => ⟨y n, hy n, rfl⟩
    have t3 := t2.mul (t1.comp hφ.tendsto_atTop)
    rw [mul_one] at t3
    have t4 : Tendsto (fun n => (s (φ n)).val) atTop (𝓝 (π (g * z)⁻¹).val) := by
      refine t3.congr fun n => ?_
      simp [e, mul_assoc]
    have hC : (g * z)⁻¹ ∈ C := by
      rintro _ ⟨h, rfl⟩
      apply Units.ext
      refine tendsto_nhds_unique (t4.const_mul (π h).val) ((t4.mul_const (π h).val).congr fun n => ?_)
      exact congrArg Units.val (hs _ h).eq
    simpa using Subgroup.mul_mem_sup (C.inv_mem hC) (G₀.inv_mem hz)
  have h2 : IsOpen ((C ⊔ G₀ : Subgroup G) : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset
      ((isOpen_lt (hπ.sub continuous_const).norm continuous_const).mem_nhds (by simpa using hδ)) h1)
  have := Subgroup.quotient_finite_of_isOpen _ h2
  obtain ⟨n, hn, -, h3⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := C ⊔ G₀)) F
  obtain ⟨c, hc, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 h3
  refine ⟨n, hn, z⁻¹, G₀.inv_mem hz, fun h => ?_⟩
  rw [← e, mul_inv_cancel_right]
  exact (hc _ ⟨h, rfl⟩).symm
end PadicSections.G.FunctionFieldLanglands
