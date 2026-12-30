import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Fibres
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Bd Topology

variable {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] {B : Subgroup Y} {T : ℕ → Subgroup Y}

theorem exists_sep (t : Ind.Tower T) (cl : IsClosed (B : Set Y)) {Δ : Subgroup Y} [Finite Δ]
    (fr : ∀ g ∈ Δ, ∀ a : Y, a⁻¹ * g * a ∈ B → g = 1) (a : Y) :
    ∃ U, IsClopen U ∧ Sat B U ∧ a ∈ U ∧ ∀ g ∈ Δ, g ≠ 1 → ∀ x ∈ U, g * x ∉ U := by
  have ev (g : Δ) : ∀ᶠ q : Y × Y in 𝓝 (1, 1), (g : Y) ≠ 1 → a⁻¹ * q.1⁻¹ * g * q.2 * a ∉ B := by
    by_cases hg : (g : Y) = 1
    · exact Filter.Eventually.of_forall fun _ h => absurd hg h
    have c : Continuous fun q : Y × Y => a⁻¹ * q.1⁻¹ * g * q.2 * a := by fun_prop
    have : a⁻¹ * ((1, 1) : Y × Y).1⁻¹ * g * ((1, 1) : Y × Y).2 * a ∉ (B : Set Y) := by
      simpa using fun h => hg (fr g g.2 a h)
    exact (c.continuousAt.eventually (cl.isOpen_compl.mem_nhds this)).mono fun _ h _ => h
  obtain ⟨W1, h1, W2, h2, hW⟩ := mem_nhds_prod_iff.1 (Filter.eventually_all.2 ev)
  let W := W1 ∩ W2
  let V := {x : Y | ∃ u ∈ W, ∃ b ∈ B, x = u * a * b}
  have hV : V ∈ 𝓝 a := by
    have : {x | x * a⁻¹ ∈ W} ∈ 𝓝 a :=
      (continuous_mul_const a⁻¹).continuousAt.preimage_mem_nhds (by rw [mul_inv_cancel]; exact Filter.inter_mem h1 h2)
    exact Filter.mem_of_superset this fun x hx => ⟨_, hx, 1, one_mem _, by simp⟩
  have sV : Sat B V := fun x b hb =>
    ⟨fun ⟨u, hu, c, hc, e⟩ => ⟨u, hu, c * b⁻¹, mul_mem hc (inv_mem hb), by rw [← mul_assoc, ← e]; group⟩,
      fun ⟨u, hu, c, hc, e⟩ => ⟨u, hu, c * b, mul_mem hc hb, by rw [e]; group⟩⟩
  obtain ⟨U, cU, sU, aU, UV⟩ := separate t hV sV
  refine ⟨U, cU, sU, aU, fun g hg g1 x hx hgx => ?_⟩
  obtain ⟨u, hu, b, hb, rfl⟩ := UV hx
  obtain ⟨u', hu', b', hb', e⟩ := UV hgx
  refine hW (Set.mk_mem_prod hu'.1 hu.2) ⟨g, hg⟩ g1 ?_
  have : a⁻¹ * u'⁻¹ * g * u * a = b' * b⁻¹ :=
    calc a⁻¹ * u'⁻¹ * g * u * a = a⁻¹ * u'⁻¹ * (g * (u * a * b)) * b⁻¹ := by group
      _ = a⁻¹ * u'⁻¹ * (u' * a * b') * b⁻¹ := by rw [e]
      _ = b' * b⁻¹ := by group
  change a⁻¹ * u'⁻¹ * g * u * a ∈ B
  rw [this]; exact mul_mem hb' (inv_mem hb)

def orb (Δ : Subgroup Y) (A : Set Y) : Set Y := {x | ∃ g ∈ Δ, g * x ∈ A}

omit [TopologicalSpace Y] [IsTopologicalGroup Y] in
theorem orb_inv {Δ : Subgroup Y} {A : Set Y} {g : Y} (hg : g ∈ Δ) (x : Y) : g * x ∈ orb Δ A ↔ x ∈ orb Δ A :=
  ⟨fun ⟨h, hh, m⟩ => ⟨h * g, mul_mem hh hg, by rwa [mul_assoc]⟩,
    fun ⟨h, hh, m⟩ => ⟨h * g⁻¹, mul_mem hh (inv_mem hg), by rwa [mul_assoc, inv_mul_cancel_left]⟩⟩

theorem isClopen_orb {Δ : Subgroup Y} [Finite Δ] {A : Set Y} (h : IsClopen A) : IsClopen (orb Δ A) := by
  have : orb Δ A = ⋃ g : Δ, (fun x => (g : Y) * x) ⁻¹' A := Set.ext fun x => by simp [orb]
  rw [this]
  exact isClopen_iUnion_of_finite fun g => h.preimage (continuous_const_mul _)

theorem sat_orb {Δ : Subgroup Y} {A : Set Y} (h : Sat B A) : Sat B (orb Δ A) := fun x b hb => by
  show (∃ g ∈ Δ, g * (x * b) ∈ A) ↔ ∃ g ∈ Δ, g * x ∈ A
  exact exists_congr fun g => and_congr_right fun _ => by rw [← mul_assoc]; exact h _ b hb

theorem exists_fund {Δ : Subgroup Y} [Finite Δ] {m : ℕ} (U : Fin m → Set Y) (cU : ∀ k, IsClopen (U k)) (sU : ∀ k, Sat B (U k))
    (dU : ∀ k, ∀ g ∈ Δ, g ≠ 1 → ∀ x ∈ U k, g * x ∉ U k) :
    ∃ D O : Set Y, IsClopen D ∧ Sat B D ∧ IsClopen O ∧ Sat B O ∧ (∀ k, U k ⊆ O) ∧ (∀ g ∈ Δ, ∀ x, g * x ∈ O ↔ x ∈ O) ∧
      ∀ x, (x ∈ O → ∃ g ∈ Δ, g * x ∈ D ∧ ∀ g' ∈ Δ, g' * x ∈ D → g' = g) ∧ (x ∉ O → ∀ g ∈ Δ, g * x ∉ D) := by
  classical
  let D := ⋃ k, (U k \ ⋃ j, ⋃ (_ : j < k), orb Δ (U j))
  let O := ⋃ k, orb Δ (U k)
  have oO (g) (hg : g ∈ Δ) (x : Y) : g * x ∈ O ↔ x ∈ O := by simp only [O, Set.mem_iUnion, orb_inv hg]
  have DO {x} (hx : x ∈ D) : ∃ k, x ∈ U k ∧ ∀ j < k, x ∉ orb Δ (U j) := by
    obtain ⟨k, hk, hn⟩ := Set.mem_iUnion.1 hx
    exact ⟨k, hk, fun j l m => hn (Set.mem_iUnion₂.2 ⟨j, l, m⟩)⟩
  refine ⟨D, O, ?_, ?_, isClopen_iUnion_of_finite fun k => isClopen_orb (cU k), fun x b hb => ?_,
    fun k x hx => Set.mem_iUnion.2 ⟨k, 1, one_mem _, by rwa [one_mul]⟩, oO, fun x => ⟨fun hx => ?_, fun hx g hg m => ?_⟩⟩
  · exact isClopen_iUnion_of_finite fun k => (cU k).diff (isClopen_iUnion_of_finite fun j =>
      isClopen_iUnion_of_finite fun _ => isClopen_orb (cU j))
  · intro x b hb
    simp only [D, Set.mem_iUnion, Set.mem_sdiff, not_exists]
    exact exists_congr fun k => and_congr (sU k x b hb) (forall_congr' fun j => forall_congr' fun _ => not_congr (sat_orb (sU j) x b hb))
  · simp only [O, Set.mem_iUnion]
    exact exists_congr fun k => sat_orb (sU k) x b hb
  ·
    have ne : (Finset.univ.filter fun k => x ∈ orb Δ (U k)).Nonempty := by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    set k := (Finset.univ.filter fun k => x ∈ orb Δ (U k)).min' ne with hk
    have hkx : x ∈ orb Δ (U k) := (Finset.mem_filter.1 (Finset.min'_mem _ ne)).2
    have mn (j) (l : j < k) : x ∉ orb Δ (U j) := fun m => (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, m⟩)).not_gt l
    obtain ⟨g, hg, hgx⟩ := hkx
    refine ⟨g, hg, Set.mem_iUnion.2 ⟨k, hgx, fun m => ?_⟩, fun g' hg' m' => ?_⟩
    · obtain ⟨j, l, mj⟩ := Set.mem_iUnion₂.1 m
      exact mn j l ((orb_inv hg x).1 mj)
    · obtain ⟨k', hk', hn'⟩ := DO m'
      have kk : k' = k := by
        rcases lt_trichotomy k' k with l | e | l
        · exact absurd ((orb_inv hg' x).1 ⟨1, one_mem _, by rwa [one_mul]⟩) (mn k' l)
        · exact e
        · exact absurd ((orb_inv hg' x).2 ⟨g, hg, hgx⟩) (hn' k l)
      rw [kk] at hk'
      by_contra ne'
      refine dU k (g' * g⁻¹) (mul_mem hg' (inv_mem hg)) (fun e => ne' (mul_inv_eq_one.1 e)) _ hgx ?_
      rwa [mul_assoc, inv_mul_cancel_left]
  · obtain ⟨k, hk, -⟩ := DO m
    exact hx (Set.mem_iUnion.2 ⟨k, (orb_inv hg x).1 ⟨1, one_mem _, by rwa [one_mul]⟩⟩)

end ArtinAllFieldsProofs.FineGroupModule
