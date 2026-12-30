import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.OrbitLineBundles
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Polynomial Act

section
variable {G W J : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace W] [Fintype J]
  (a : Act G W) (χ : J → G →* Circle)

theorem cont_rot {t : W → J → Circle} {v : W → Sph J} (ht : ∀ j, Continuous fun w => t w j) (hv : Continuous v) :
    Continuous fun w => rot (t w) (v w) :=
  (continuous_pi fun j => (continuous_subtype_val.comp (ht j)).mul (cont_coord ⟨v, hv⟩ j)).subtype_mk _

def pb : Act (G × Circle) (W × Sph J) where
  act g y := (a.act g.1 y.1, rot (fun j => g.2 * (χ j g.1)⁻¹) y.2)
  one y := by ext <;> simp [rot]
  mul g h y := by ext <;> simp [rot]; ring
  cont := (a.cont.comp (continuous_fst.prodMap continuous_fst)).prodMk (cont_rot (fun j => by
    have : Continuous (χ j) := continuous_of_discreteTopology
    fun_prop) (by fun_prop))

def face (S : Finset J) : Act (G × Circle) {y : W × Sph J // ∀ j ∈ S, y.2.1 j = 0} where
  act g y := ⟨(pb a χ).act g y, fun j hj => by simp [pb, rot, y.2 j hj]⟩
  one y := by simp
  mul g h y := by simp
  cont := ((pb a χ).cont.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _

instance [CompactSpace W] (S : Finset J) : CompactSpace {y : W × Sph J // ∀ j ∈ S, y.2.1 j = 0} := by
  refine (isCompact_iff_compactSpace (s := {y : W × Sph J | ∀ j ∈ S, y.2.1 j = 0})).1 (IsClosed.isCompact ?_)
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (cont_coord .snd j) continuous_const

def incl (S : Finset J) : Hom (face a χ S) (pb a χ) := ⟨Subtype.val, id, fun _ _ => rfl, by fun_prop⟩
def base : Hom (pb a χ) a := ⟨Prod.fst, Prod.fst, fun _ _ => rfl, by fun_prop⟩

theorem has_taut (h : ∀ j, a.Has (χ j)) : (pb a χ).Has Prod.snd := by
  choose ι _ v hv using h
  refine ⟨Σ j, ι j, inferInstance, ⟨fun y => ⟨fun i => y.2.1 i.1 * (v i.1 y.1).1 i.2, ?_⟩, ?_⟩, fun g y => ?_⟩
  · rw [dotProduct, Fintype.sum_sigma]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) y.2.2
    refine Eq.trans ?_ ((congrArg _ (v i y.1).2).trans (mul_one _))
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  · exact (continuous_pi fun i : Σ j, ι j => (cont_coord .snd i.1).mul (cont_coord (v i.1) i.2).fst').subtype_mk _
  · ext i
    have := (χ i.1 g.1).coe_ne_zero
    show ((pb a χ).act g y).2.1 i.1 * (v i.1 (a.act g.1 y.1)).1 i.2 = g.2 * (y.2.1 i.1 * (v i.1 y.1).1 i.2)
    simp [pb, rot, hv i.1 _ _]; field_simp

variable [DecidableEq J]

def sec (j : J) : Hom a (pb a χ) := ⟨fun w => (w, ⟨Pi.single j 1, by simp⟩), fun g => (g, χ j g),
  fun g w => Prod.ext rfl (by ext i; by_cases h : i = j <;> simp [pb, rot, h]), by fun_prop⟩

def sectionToFace {S : Finset J} {j : J} (h : j ∉ S) : Hom a (face a χ S) :=
  ⟨fun w => ⟨(sec a χ j).F w, fun i hi => by simp [sec, ne_of_mem_of_not_mem hi h]⟩, (sec a χ j).φ,
    fun g w => Subtype.ext ((sec a χ j).comm g w), (sec a χ j).cont.subtype_mk _⟩

def faceInsertInclusion (S : Finset J) (j : J) : Hom (face a χ (insert j S)) (face a χ S) :=
  ⟨fun y => ⟨y.1, fun i hi => y.2 i (by simp [hi])⟩, id, fun _ _ => rfl, by fun_prop⟩

variable [Finite G] [CompactSpace W] [T2Space W] (h : ∀ j, a.Has (χ j))
include h

theorem newton_step {S : Finset J} {j : J} (hj : j ∉ S) (η : K (face a χ S).Orb) :
    pull (incl a χ (insert j S)).map ((pb a χ).line Prod.snd - pull (base a χ).map (a.line (χ j))) ∣
      pull (faceInsertInclusion a χ S j).map η - pull (incl a χ (insert j S)).map (pull (base a χ).map (pull (sectionToFace a χ hj).map η)) := by
  have h₁ := (h j).comap (base a χ)
  have h₂ := ((has_taut a χ h).mul h₁.inv)
  have h₃ := (h₁.mul h₁.inv).2
  rw [mul_inv_cancel, line_one] at h₃
  rw [pull_pull, pull_pull]
  refine dvd_trans ?_ ((h₂.1.comap (incl a χ (insert j S))).dvd_sub _ _ (fun s => (face a χ S).π ⟨(s.2.2.1.1,
    ⟨(√(1 - s.1) : ℂ) • s.2.2.1.2.1 + ((√s.1 : ℂ) * s.2.1) • Pi.single j 1, ?_⟩), fun i hi => ?_⟩) ?_ ?_ ?_ ?_ η)
  · rw [← h₂.1.pull_line, ← map_one (pull (incl a χ (insert j S)).map), ← map_sub, (h j).pull_line, h₂.2, h₃, ← sub_mul]
    exact _root_.map_dvd _ (dvd_mul_right _ _)
  · obtain ⟨t, u, y⟩ := s
    have e₁ : (√(1 - t) : ℂ) ^ 2 = 1 - (t : ℝ) := by exact_mod_cast Real.sq_sqrt (sub_nonneg.2 t.2.2)
    have e₂ : (√t : ℂ) ^ 2 = (t : ℝ) := by exact_mod_cast Real.sq_sqrt t.2.1
    have := u.coe_ne_zero
    simp [y.1.2.2, y.2 j (by simp), conj_circle]
    field_simp
    linear_combination e₁ + e₂
  · simp [s.2.2.2 i (by simp [hi]), ne_of_mem_of_not_mem hi hj]
  · fun_prop
  · refine fun t u y g => (π_eq _).2 ⟨g, Subtype.ext (Prod.ext rfl ?_)⟩
    ext i
    by_cases h : i = j <;> simp [face, pb, rot, h, incl, base, y.2 j (by simp)] <;> ring
  · exact fun s => congrArg (face a χ S).π (by simp [faceInsertInclusion])
  · refine fun s => ((π_eq (face a χ S) (y := (sectionToFace a χ hj).F s.2.1.1)).2 ⟨(1, s.1), ?_⟩).symm
    ext <;> simp [face, pb, rot, sectionToFace, sec]

theorem newton (ξ : K (pb a χ).Orb) (S : Finset J) : ∃ f : (K a.Orb)[X],
    (∀ j ∈ S, pull (sec a χ j).map ξ = f.eval (a.line (χ j))) ∧
    pull (incl a χ S).map (∏ j ∈ S, ((pb a χ).line Prod.snd - pull (base a χ).map (a.line (χ j)))) ∣
      pull (incl a χ S).map (ξ - f.eval₂ (pull (base a χ).map) ((pb a χ).line Prod.snd)) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j S hj ih =>
    obtain ⟨f, hf, η, hη⟩ := ih
    refine ⟨f + (∏ i ∈ S, (X - C (a.line (χ i)))) * C (pull (sectionToFace a χ hj).map η), ?_, ?_⟩
    · simp only [Finset.forall_mem_insert, eval_add, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
      refine ⟨?_, fun i hi => by rw [Finset.prod_eq_zero hi (sub_self _), hf i hi, zero_mul, add_zero]⟩
      have e₁ x : pull (sec a χ j).map (pull (base a χ).map x) = x := by
        rw [pull_pull, show (base a χ).map.comp (sec a χ j).map = .id _ from a.ext fun _ => rfl, pull_id]
      have e₂ : pull (sec a χ j).map ((pb a χ).line Prod.snd) = a.line (χ j) := (has_taut a χ h).pull_line _
      have := congrArg (pull (sectionToFace a χ hj).map) hη
      rw [map_mul, pull_pull, pull_pull, show (incl a χ S).map.comp (sectionToFace a χ hj).map = (sec a χ j).map from a.ext fun _ => rfl,
        map_sub, hom_eval₂, show (pull (sec a χ j).map).comp (pull (base a χ).map) = .id _ from RingHom.ext e₁] at this
      simp only [map_prod, map_sub, e₁, e₂, eval₂_id] at this
      linear_combination this
    · obtain ⟨θ, hθ⟩ := newton_step a χ h hj η
      have := congrArg (pull (faceInsertInclusion a χ S j).map) hη
      rw [map_mul, pull_pull, pull_pull,
        show (incl a χ S).map.comp (faceInsertInclusion a χ S j).map = (incl a χ _).map from Act.ext _ fun _ => rfl, map_sub] at this
      refine ⟨θ, ?_⟩
      simp only [Finset.prod_insert hj, eval₂_add, eval₂_mul, eval₂_finset_prod, eval₂_sub, eval₂_X, eval₂_C]
      rw [map_sub, map_add, ← sub_sub, this, map_mul, ← mul_sub, hθ, map_mul]; ring
end

theorem thom {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (r : J → C(X, ℝ)) (ℓ : J → K X) (ε : ℝ)
    (h : ∀ (j) (Z : Type) [TopologicalSpace Z] (f : C(Z, X)), (∀ z, ε ≤ r j (f z)) → pull f (ℓ j) = 0) (S : Finset J)
    (Θ : K {x // ∀ j ∈ S, r j x ≤ ε}) :
    ∃ ξ : K X, pull ⟨Subtype.val, continuous_subtype_val⟩ ξ = pull ⟨Subtype.val, continuous_subtype_val⟩ (∏ j ∈ S, ℓ j) * Θ := by
  classical
  have hc (S : Finset J) : CompactSpace {x // ∀ j ∈ S, r j x ≤ ε} := by
    refine (isCompact_iff_compactSpace (s := {x | ∀ j ∈ S, r j x ≤ ε})).1 (IsClosed.isCompact ?_)
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le (r j).2 continuous_const
  induction S using Finset.induction with
  | empty =>
    refine ⟨pull (Y := {x // ∀ j ∈ (∅ : Finset J), r j x ≤ ε}) ⟨fun x => ⟨x, by simp⟩, continuous_id.subtype_mk (by simp)⟩ Θ, ?_⟩
    rw [pull_pull, Finset.prod_empty, map_one, one_mul]
    exact pull_id Θ
  | insert j S hj ih =>
    let i : C({x // ∀ k ∈ insert j S, r k x ≤ ε}, {x // ∀ k ∈ S, r k x ≤ ε}) :=
      ⟨fun x => ⟨x.1, fun k hk => x.2 k (by simp [hk])⟩, by fun_prop⟩
    obtain ⟨η, hη, -⟩ := extend_zero i (fun x y e => Subtype.ext (Subtype.mk.inj e)) (B := {x | ε ≤ r j x})
      (isClosed_le continuous_const (by fun_prop))
      (fun x hx => ⟨⟨x, (Finset.forall_mem_insert _ _ _).2 ⟨le_of_not_ge hx, x.2⟩⟩, rfl⟩)
      (pull ⟨Subtype.val, continuous_subtype_val⟩ (ℓ j) * Θ) (by
        rw [map_mul, pull_pull, h j, zero_mul]
        exact fun z => z.2)
    obtain ⟨ξ, hξ⟩ := ih η
    have := congrArg (pull i) hξ
    rw [map_mul, pull_pull, pull_pull, hη, mul_left_comm] at this
    exact ⟨ξ, by rw [Finset.prod_insert hj, map_mul, mul_assoc]; exact this⟩

end ArtinAllFields.ComplexKTheory.IndexCongruence
