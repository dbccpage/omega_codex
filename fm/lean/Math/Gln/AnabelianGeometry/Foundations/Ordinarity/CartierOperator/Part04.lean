import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.CyclicCoverNewForms

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem root_pow_eq_pow_mul_algebraMap_inv {F E : Type u} [Field F] [Field E] [Algebra F E] (y : E) (f : F)
    (l j j' e q : ℕ) (hpow : y ^ l = algebraMap F E f) (hf : f ≠ 0) (hq : q * j' = j + e * l) :
    y ^ j = (y ^ j') ^ q * algebraMap F E ((f ^ e)⁻¹) := by
  have hf' : algebraMap F E f ≠ 0 := (map_ne_zero _).2 hf
  have h1 : (y ^ j') ^ q = y ^ j * (algebraMap F E f) ^ e := by
    rw [← pow_mul, mul_comm j' q, hq, pow_add, mul_comm e l, pow_mul, hpow]
  rw [map_inv₀, map_pow, h1, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hf'), mul_one]

theorem cyclicCover_function_ne {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l : ℕ} (V : HPlace k F) (t : F)
    (ht : IsUnif V t) (c : CycCov (k := k) (F := F) l E) : c.f ≠ 0 := by
  intro h0
  have h := c.div V t ht
  rw [h0, map_zero] at h
  exact zpow_ne_zero _ (Voc_unif_ne_zero V ht) h.symm

theorem cartier_const_smul {k E : Type u} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] {q : ℕ}
    (hq : q.Prime) {C : KaehlerDifferential k E →+ KaehlerDifferential k E}
    (hC : IsCartier (k := k) (F := E) q C) (a : k) (x : KaehlerDifferential k E) :
    ∃ b : k, C (a • x) = b • C x := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hq.pos
  refine ⟨b, ?_⟩
  rw [← hb, ← algebraMap_smul E (b ^ q) x, map_pow, hC.semi, algebraMap_smul]

theorem cyclicCoverNewForms_gen {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l q : ℕ} (c : CycCov (k := k) (F := F) l E)
    (C : KaehlerDifferential k E →+ KaehlerDifferential k E) (hC : IsCartier (k := k) (F := E) q C)
    (CF : KaehlerDifferential k F →+ KaehlerDifferential k F)
    (hPC : ∀ ω, C (pull E ω) = pull E (CF ω)) (hf : c.f ≠ 0) (j j' e : ℕ)
    (hq : q * j' = j + e * l) (η : KaehlerDifferential k F) :
    C (c.y ^ j • pull E η) = c.y ^ j' • pull E (CF ((c.f ^ e)⁻¹ • η)) := by
  rw [root_pow_eq_pow_mul_algebraMap_inv c.y c.f l j j' e q c.pow hf hq, mul_smul, algebraMap_smul,
    ← LinearMap.map_smul, hC.semi, hPC]

theorem cyclicCoverNewForms_mem {k F E : Type u} [Field k] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] {l q : ℕ} (c : CycCov (k := k) (F := F) l E)
    (hMul : BoundedPoleFormsMulOn k F) (hSpan : BoundedPoleFormsSpanEqOn k F) (hf : c.f ≠ 0) (j j' e : ℕ)
    (hq : q * j' = j + e * l) (η : KaehlerDifferential k F) (hη : FormIn ((j : ℤ) • c.D) η) :
    (c.f ^ e)⁻¹ • η ∈ BoundedPoleForms k F ((q : ℤ) • ((j' : ℤ) • c.D)) := by
  have h1 := hMul c.f c.D l e j hf c.div η ((hSpan _ η).2 hη)
  have h2 : (((j + e * l : ℕ) : ℤ) • c.D) = (q : ℤ) • ((j' : ℤ) • c.D) := by
    rw [smul_smul]
    congr 1
    exact_mod_cast hq.symm
  rw [h2] at h1
  exact h1

theorem cartierKeepsNewFormPartImplication_holds (q : ℕ) : CartierKeepsNewFormPartImplication.{u} q := by
  intro hPl hCD hCH hPC hPI hMul hDec hSpan k F E _ _ _ _ _ _ _ _ _ hq hF hE l hl hcop c J hJ hJq C hC
  obtain ⟨V, t, ht⟩ := hPl k F hq hF
  obtain ⟨CF, hCF⟩ := hCD k F hq hF V t ht
  have hf : c.f ≠ 0 := cyclicCover_function_ne V t ht c
  have hPC' : ∀ ω, C (pull E ω) = pull E (CF ω) := hPC k F E hq hF hE CF C hCF hC
  have hex : ∀ j, ∃ j', j ∈ J → j' ∈ J ∧ q * j' % l = j := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨j', hj', h⟩ := hJq j hj
      exact ⟨j', fun _ => ⟨hj', h⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose jp hjp using hex
  have hqj : ∀ j ∈ J, q * jp j = j + (q * jp j / l) * l := by
    intro j hj
    have h := Nat.mod_add_div (q * jp j) l
    rw [(hjp j hj).2, mul_comm l] at h
    exact h.symm
  have hgen : ∀ j ∈ J, ∀ η, FormIn ((j : ℤ) • c.D) η →
      C (c.y ^ j • pull E η) = c.y ^ (jp j) • pull E (CF ((c.f ^ (q * jp j / l))⁻¹ • η)) ∧
      (c.f ^ (q * jp j / l))⁻¹ • η ∈ BoundedPoleForms k F ((q : ℤ) • ((jp j : ℤ) • c.D)) :=
    fun j hj η hη => ⟨cyclicCoverNewForms_gen c C hC CF hPC' hf j (jp j) _ (hqj j hj) η,
      cyclicCoverNewForms_mem c (hMul k F hq hF) (hSpan k F hq hF) hf j (jp j) _ (hqj j hj) η hη⟩
  constructor
  · intro ω hω
    induction hω using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, hj, η, hη, rfl⟩ := hx
      rw [(hgen j hj η hη).1]
      refine Submodule.subset_span ⟨jp j, (hjp j hj).1, _, ?_, rfl⟩
      exact (hSpan k F hq hF _ _).1 (hCH k F hq hF CF hCF _ _ (hgen j hj η hη).2)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      obtain ⟨b, hb⟩ := cartier_const_smul hq hC a x
      rw [hb]; exact Submodule.smul_mem _ _ hx
  · intro hinj ω hω hCω
    obtain ⟨η, hη, rfl⟩ := hDec k F E hq hF hE l c J ω hω
    let ξ : ℕ → KaehlerDifferential k F := fun j => (c.f ^ (q * jp j / l))⁻¹ • η j
    have hC' : C (∑ j ∈ J, c.y ^ j • pull E (η j)) = ∑ j ∈ J, c.y ^ (jp j) • pull E (CF (ξ j)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j hj => (hgen j hj (η j) (hη j)).1
    rw [hC'] at hCω
    let θ : ℕ → KaehlerDifferential k F := fun i => ∑ j ∈ J with jp j = i, CF (ξ j)
    have hθ : ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) = 0 := by
      rw [← hCω, ← Finset.sum_fiberwise_of_maps_to (g := jp) (t := Finset.range l)
        (fun j hj => Finset.mem_range.2 (hJ _ (hjp j hj).1).2)
        (fun j => c.y ^ (jp j) • pull E (CF (ξ j)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
    have hθ0 := hPI k F E hq hF hE l hl hcop c θ hθ
    have hone : ∀ j ∈ J, θ (jp j) = CF (ξ j) := by
      intro j hj
      refine Finset.sum_eq_single_of_mem j (Finset.mem_filter.2 ⟨hj, rfl⟩) fun b hb hbj => ?_
      obtain ⟨hbJ, hbe⟩ := Finset.mem_filter.1 hb
      have e1 := (hjp b hbJ).2
      rw [hbe] at e1
      exact absurd (e1.symm.trans (hjp j hj).2) hbj
    have hη0 : ∀ j ∈ J, η j = 0 := by
      intro j hj
      have h1 : CF (ξ j) = 0 := by rw [← hone j hj]; exact hθ0 _ (hJ _ (hjp j hj).1).2
      have h2 := hinj CF hCF (jp j) (hjp j hj).1 (ξ j) (hgen j hj (η j) (hη j)).2 h1
      have hfe : c.f ^ (q * jp j / l) ≠ 0 := pow_ne_zero _ hf
      rwa [smul_eq_zero, or_iff_right (inv_ne_zero hfe)] at h2
    exact Finset.sum_eq_zero fun j hj => by rw [hη0 j hj, map_zero, smul_zero]

end Z
end PadicSections
