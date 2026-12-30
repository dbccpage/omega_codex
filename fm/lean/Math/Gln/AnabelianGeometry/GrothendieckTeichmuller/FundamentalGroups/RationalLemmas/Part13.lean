import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part12

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem g2_one : G2 1 := fun i j => by simp
theorem intCast_two_mul_eq_smul_intVector (t : Fin 2 → ℤ) : (fun k => ((2 * t k : ℤ) : ℝ)) = (2 : ℝ) • rv t := by
  ext k; simp [rv]
theorem dk_one {K : Type} (x y : X K) (u : K) (s : ℤˣ) (t : Fin 2 → ℤ) :
    IsDeckRelated x y 1 (Function.update 1 u s) (Function.update 0 u t) ↔ (y.1.1 = x.1.1 ∧
      ∀ i ≠ u, y.1.2 i = x.1.2 i) ∧ y.1.2 u = ((s : ℤ) : ℝ) • x.1.2 u + (2 : ℝ) • rv t := by
  simp only [IsDeckRelated, one_smul, rm_one_matrix, intCast_two_mul_eq_smul_intVector]
  have z : rv 0 = 0 := by ext; simp [rv]
  constructor
  · rintro ⟨-, a, b⟩
    exact ⟨⟨a.symm, fun i n => by simpa [n, z] using b i⟩, by simpa using b u⟩
  · rintro ⟨⟨a, b⟩, c⟩
    refine ⟨g2_one, a.symm, fun i => ?_⟩
    by_cases n : i = u
    · subst n; simpa using c
    · simpa [n, z] using b i n

theorem exists_fb_deck_map_preserving_w (k0 : K0) (e : El) {K : Type} [Finite K] (x : X K) (u : K) (s : ℤˣ)
    (t : Fin 2 → ℤ) : ∃ h : C(MovingPointFibre x u, MovingPointFibre x u),
    (∀ y, (h y).1.1.2 u = ((s : ℤ) : ℝ) • y.1.1.2 u + (2 : ℝ) • rv t) ∧
    ∀ g, e.w (profinitePathMap (fb x u) (profinitePathMap h g)) = e.w (profinitePathMap (fb x u) g) := by
  obtain ⟨h, h1, h2⟩ := (k0 e K).1 1 (Function.update 1 u s) (Function.update 0 u t) g2_one
  simp only [dk_one] at h1
  refine ⟨⟨fun y => ⟨h y.1, (h1 _).1.1.trans y.2.1, fun i n => ((h1 _).1.2 i n).trans (y.2.2 i n)⟩,
    by fun_prop⟩, fun y => (h1 _).2, fun g => ?_⟩
  simp only [El.w, ← profinitePathMap_comp]
  congr 2
  ext1 y
  exact DFunLike.congr_fun h2 y.1

theorem fb_ext {K : Type} {x : X K} {u : K} {y z : MovingPointFibre x u} (h : y.1.1.2 u = z.1.1.2 u) : y = z :=
  (k1_emb x u).injective (congrArg _ h)

theorem pathConnectedSpace_fb (k1 : K1) (df : DiscreteSetFilling) (e : El) {K : Type} [Finite K] (x : X K) (u : K) :
    PathConnectedSpace (MovingPointFibre x u) :=
  (df _ _ _ _ (.id _) (k1 e K x u).1 (k1 e K x u).1 (fun _ => rfl) (k1 e K x u).2.1).1

theorem secondRationalLemma_of_discreteSetFilling (_L : BaseFacts) (k0 : K0) (k1 : K1) (df : DiscreteSetFilling) : K2 := by
  intro e K _ x u
  have := pathConnectedSpace_fb k1 df e x u
  refine ⟨fun s t => ?_, ?_, ?_⟩
  · obtain ⟨h, h1, -⟩ := exists_fb_deck_map_preserving_w k0 e x u s t
    exact ⟨_, h (fb0 x u), PathConnectedSpace.somePath _ _, h1 _, rfl⟩
  · rintro s t _ ⟨y, p, hy, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [gmap_cls_eq_cls_map, El.w]
      refine (e.auxiliaryActionDatum K x y.1 _ _ _ _ u ((dk_one x y.1 u s t).2 ⟨y.2, hy⟩)).trans ?_
      simp only [Function.update_self, oo]
      congr 1
      · simp
      · ext1 k; simp [zv]
    · obtain ⟨h, h1, h2⟩ := exists_fb_deck_map_preserving_w k0 e x u s (-((s : ℤ) • t))
      refine ⟨h (fb0 x u), (p.symm.map h.continuous).cast (fb_ext ?_) rfl, h1 _, ?_⟩
      · rw [h1, hy]
        ext k
        rcases Int.units_eq_one_or s with rfl | rfl <;> simp [rv, fb0]
      · rw [cls_cast, ← gmap_cls_eq_cls_map, h2, cls_symm, map_inv, El.w, El.w, map_inv]
    · rintro s' t' _ ⟨y', p', hy', rfl⟩
      obtain ⟨h, h1, h2⟩ := exists_fb_deck_map_preserving_w k0 e x u s' t'
      refine ⟨h y, p'.trans ((p.map h.continuous).cast (fb_ext (hy'.trans (h1 (fb0 x u)).symm)) rfl), ?_, ?_⟩
      · rw [h1, hy]
        ext k
        simp [rv]; ring
      · rw [cls_trans, cls_cast, ← gmap_cls_eq_cls_map, map_mul, ← h2 (cls p)]
        exact (map_mul (profinitePathMap _) _ _).symm
  · obtain ⟨-, -, a, l, n, -, hl, nl, B, lf, -⟩ := k1 e K x u
    have w : ∀ g, e.w (profinitePathMap (fb x u) g) = profinitePathMap n (profinitePathMap l g) := fun g => by
      rw [El.w, ← profinitePathMap_comp, ← profinitePathMap_comp, nl]
    have np : ∀ y : MovingPointFibre x u, ¬ Pole (y.1.1.2 u) := fun y => not_pole (y.1.2.1 u)
    refine (B (fb0 x u)).image_eq.symm.trans (Set.Subset.antisymm ?_ (closure_minimal ?_
      ((P.compact _ _).image (profinitePathMap n).continuous).isClosed))
    · refine Set.image_subset_iff.2 (P.ind (isClosed_closure.preimage (profinitePathMap n).continuous)
        fun γ => subset_closure ?_)
      obtain ⟨y, p, hp⟩ := lf _ _ γ
      have e1 : profinitePathMap n (cls γ) = e.w (profinitePathMap (fb x u) (cls p)) := by
        rw [w, gmap_cls_eq_cls_map l]; exact congrArg _ (cls_congr _ _ fun s => (hp s).symm)
      have e2 := congrArg Subtype.val (hp 1)
      rw [p.target, γ.target, hl, hl] at e2
      rcases (e.pillowcaseCoordinate₂.eq_iff _ _ _ (np y) (np _)).1 e2 with h | h <;> choose t ht using h
      · refine ⟨1, t, y, p, funext fun k => ?_, e1⟩
        have := ht k
        simp [rv, fb0] at this ⊢; linarith
      · refine ⟨-1, t, y, p, funext fun k => ?_, e1⟩
        have := ht k
        simp [rv, fb0] at this ⊢; linarith
    · rintro _ ⟨s, t, y, p, hy, rfl⟩
      have e2 : l y = l (fb0 x u) := Subtype.ext (by
        rw [hl, hl, e.pillowcaseCoordinate₂.eq_iff _ _ _ (np y) (np _), hy]
        rcases Int.units_eq_one_or s with rfl | rfl
        · exact Or.inl fun k => ⟨t k, by simp [rv, fb0]⟩
        · exact Or.inr fun k => ⟨t k, by simp [rv, fb0]⟩)
      have := P.map l (cls_mem p)
      rw [e2] at this
      exact ⟨_, this, (w _).symm⟩

end PadicSections.GrothendieckTeichmullerTheory.R
