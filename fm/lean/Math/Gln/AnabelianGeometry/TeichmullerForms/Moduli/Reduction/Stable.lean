import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Semistable
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Contraction
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Reduction.Morse

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
open Rigidity WithZero Nodal Finset Series
open scoped Polynomial

variable {k G : Type} {n g : ℕ} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] [Unique G]

theorem exists_stable_cover {E : Type} [CommRing E] [Algebra k E] [IsFunctionRing k E] [MulSemiringAction G E]
    [SMulCommClass G k E] {X : Gluing k E} (hX : X.IsStable G g) {s : Finset (Point k E)} (hs : ∀ P ∈ X.branches, P ∉ s)
    (large : ∀ c : Component k E, 2 * genus k c.F + #(c.part X.branches) + 2 ≤ #(c.part s)) (hn : #s = n) :
    ∃ (j : Coordinate k G n E) (W : Cover G n k) (Δ : k[X]),
      univ.map j.pole = s ∧ j.x ∈ nodalSpace X s 1 ∧ X.Models j W Δ ∧ W.IsStable g Δ := by
  classical
  have one (γ : G) : γ = 1 := Subsingleton.elim ..
  obtain ⟨x, hx, val, simple⟩ := exists_isSimplyBranched hs large G
  have nx := isNonconstant_of_poles (fun c => card_pos.1 (by have := large c; omega)) val
  obtain ⟨p, rfl⟩ := Function.Embedding.exists_of_card_eq_finset (α := G × Fin n) (s := s) (by simp [hn])
  obtain ⟨j, rfl, rfl⟩ := Coordinate.exists_pole_eq nx (fun γ => by simp [one γ]) p (fun γ i => by simp [one γ])
    (fun i => val _ (mem_map_of_mem _ (mem_univ i)))
    fun P h => (Finset.mem_map.1 (not_imp_comm.1 ((mem_space_empty.1 hx.1).2 P) h)).imp fun _ => And.right
  have adm : X.IsAdmissible G :=
    ⟨fun γ P => by simp [one γ], fun _ _ γ _ => one γ, fun P h γ => by simpa [one γ] using ((X.mem_branches P).1 h).symm⟩
  obtain ⟨W, hW⟩ := X.exists_presents j adm.partner_smul simple.regular
  obtain ⟨Δ, hΔ⟩ := simple.exists_isBranchPolynomial adm
  have M : X.Models j W Δ := ⟨hW, adm, simple, hΔ⟩
  refine ⟨j, W, Δ, rfl, hx, M, M.isStable hX (eq_bot_iff.2 fun _ h => ?_)⟩
  obtain ⟨f, rfl⟩ := j.expand.mem_range.1 (hW.range_eq.ge (W.dualizing_le_fractions h.1.1))
  suffices f = 0 by simp [this]
  refine eq_zero_of_degree_neg (fun c => canonicalDivisor k (c.restrict j.x) - divisorOn (univ.map j.pole) X.branches 1 c)
    (fun c => ?_) fun P => ?_
  · have := large c
    rw [map_sub, degree_canonicalDivisor (nx c), degree_divisorOn]
    omega
  rw [Finsupp.sub_apply, divisorOn_apply]
  change f ∈ P.stalk (P.ordDiff j.x - bound _ _ 1 P)
  by_cases hP : P ∈ univ.map j.pole
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hP
    exact Point.mem_of_le ((j.mem_stalk_pole i f _).2 (h.2 i)) (by rw [j.ordDiff_pole, bound]; split_ifs <;> omega)
  · exact Point.mem_of_le (hW.mem_dualizing.1 h.1.1 P ((x_mem_stalk_iff j).2 hP)).1
      (by rw [Gluing.canonical, bound]; split_ifs <;> omega)

theorem exists_presentation_of_unique (hg : 2 ≤ g) (C : GaloisCurve k g G) (hn : 2 * g + 3 ≤ n) :
    ∃ W : Cover G n k, W.IsSmooth g ∧ Nonempty (C.Presentation W) := by
  let c := Component.ofHom (.id k C.F) Function.surjective_id
  have eq (d) : c = d := Component.eq_of_restrict fun f h => by
    rw [show f = 0 from Component.restrict_ofHom_eq_zero.1 h, map_zero]
  have gen (d : Component k C.F) : genus k d.F = g :=
    eq d ▸ (genus_eq_of_equiv (Component.equivOfHom ..)).trans (by simpa using C.genus_eq)
  let X : Gluing k C.F := ⟨id, fun _ => rfl, ∅, by simp⟩
  have deg (d) : X.degree d = 2 * g - 2 := by simp [Gluing.degree, gen, Gluing.branchesOn, X]
  have : Infinite (Point k C.F) := .of_injective (Point.mk c) fun _ _ => by simp
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (Point k C.F) n
  obtain ⟨j, W, Δ, -, -, M, h⟩ := exists_stable_cover (G := G) (g := g) (X := X)
    ⟨⟨⟨c⟩, fun t ⟨d, h⟩ _ => Set.eq_univ_of_forall fun d' => by rwa [← eq d', eq d]⟩, fun d => by rw [deg]; omega, by
      rw [Fintype.sum_eq_single c fun d h => (h (eq d).symm).elim, deg]; simp⟩ (fun _ h => (notMem_empty _ h).elim)
    (fun d => by
      classical
      rw [gen, card_part, card_part, filter_true_of_mem (s := s) fun P _ => (eq _).symm.trans (eq d)]
      simp only [X, filter_empty, card_empty]; omega) hs
  exact ⟨W, ⟨Δ, h, M.separable_iff.2 rfl⟩, ⟨j.expand, j.expand_smul, M.range_eq⟩⟩

theorem exists_stable_model_of_unique {T : Trait k} (hg : 2 ≤ g) (C : GaloisCurve T.K g G) :
    ∃ (n : ℕ) (W : Cover G n T.O) (Δ : T.O[X]), W.IsStable g Δ ∧ (Δ.map (algebraMap T.O T.K)).Separable ∧
      Nonempty (C.Presentation (W.map (algebraMap T.O T.K))) := by
  have one (γ : G) : γ = 1 := Subsingleton.elim ..
  have gen : genus T.K C.F = g := by simpa using C.genus_eq
  obtain ⟨_, _, _, _, ⟨M⟩⟩ := exists_semistable T C.F
  obtain ⟨E, _, _, _, M, X, hX, pos⟩ := M.exists_stable (gen.symm ▸ hg)
  let _ : MulSemiringAction G E := .compHom E (1 : G →* RingAut E)
  have : SMulCommClass G k E := ⟨fun _ _ _ => rfl⟩
  have large (c : Component k E) : 2 * genus k c.F + #(c.part X.branches) + 2 ≤ #(c.part M.poles) := by
    have : _ + (#(c.part X.branches) : ℤ) ≤ _ := (single_le_sum (fun d _ => (pos d).le) (mem_univ c)).trans hX.sum_degree.le
    have := M.large c
    omega
  have lift {m} (hm : 0 < m) := hX.reduction_eq m fun c =>
    (Nat.le_of_add_right_le (large c)).trans (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨n, hn⟩ : ∃ n, #M.poles = n := ⟨_, rfl⟩
  obtain ⟨j, W₀, Δ₀, poles, hj, X₀, stable⟩ :=
    exists_stable_cover (G := G) (g := g) ⟨hX.isConnected, pos, by simp [hX.sum_degree, gen]⟩ hX.notMem large hn
  have mem (i) : j.pole i ∈ M.poles := poles ▸ mem_map_of_mem _ (mem_univ i)
  have centres (v) : (∃ P ∈ M.poles, M.centre P = v) ↔ ∃ i, M.centre (j.pole i) = v := by
    simp [← poles, -Prod.exists]
  obtain ⟨x, hx, rx⟩ := (lift one_pos).ge hj
  rw [M.mem_sections] at hx
  obtain ⟨N, rfl, hp⟩ := NormalCover.exists_pole_eq (x := x) stable.pos (fun γ : G => by simp [one γ])
    ⟨fun i => M.centre (j.pole i), fun i l h => j.pole.injective (M.injOn (mem i) (mem l) h)⟩ (fun γ i => by simp [one γ])
    (fun i => (hx.1 _ (mem i)).antisymm ((j.valuation_pole i).ge.trans (M.valuation_le rx (mem i))))
    fun v h => (centres v).1 (hx.2 v h)
  replace hp (i) : M.centre (j.pole i) = N.pole i := by rw [hp]; rfl
  have spec {f f₀} (r : M.Reduces f f₀) (i) : T.Specializes (sheet i (N.expand f)) (sheet i (j.expand f₀)) := by
    obtain ⟨φ, ψ, hφ, hψ, H⟩ := M.exists_expansions _ (mem i)
    exact Trait.Specializes.change (hp i ▸ hφ) (N.isExpansion i) hψ (isExpansion_coordinate j i) (by simp [N.expand_x])
      (by simp [j.expand_x]) (by simpa using sub_algebraMap_ne_zero N.transcendental 0)
      (by simpa using j.isNonconstant.isUnit_aeval Polynomial.X_ne_zero) (H _ _ rx) (H _ _ r)
  have ring (f) : N.expand f ∈ N.cover.ring ↔ ∀ v : Place T.K C.F, f ∉ v.ring → ∃ P ∈ M.poles, M.centre P = v := by
    simp only [N.mem_ring, centres, hp, N.x_mem_ring_iff]
    exact forall_congr' fun _ => not_imp_comm
  have ring₀ (f) : j.expand f ∈ W₀.ring ↔ ∀ P ∉ M.poles, f ∈ X.regular P := by
    simp only [X₀.mem_ring, x_mem_stalk_iff, poles]
  obtain ⟨W, hW, rfl⟩ := exists_cover_of_specializes N.cover W₀ (fun f hf h₀ => by
    obtain ⟨f, rfl⟩ := N.expand.mem_range.1 (N.range_eq.ge (N.cover.dualizing_le_fractions (N.cover.ring_le_dualizing hf)))
    obtain ⟨c, f₀, ne, r⟩ := M.exists_reduces f (fun e => h₀ (by simp [e])) ((ring f).1 hf)
    obtain ⟨m, hm⟩ := exists_mem_space (M.regular r)
    exact ⟨c, _, (ring₀ _).2 ((mem_nodalSpace_iff_regular hX.notMem).1 (mem_nodalSpace.2 ⟨hm, hX.eval_partner r⟩)).2,
      (map_ne_zero_iff _ j.injective).2 ne, map_smul N.expand c f ▸ spec r⟩) <| by
    filter_upwards [Filter.eventually_gt_atTop 0] with m hm f₀ hf deg
    obtain ⟨f₀, rfl⟩ := j.expand.mem_range.1 (X₀.range_eq.ge (W₀.dualizing_le_fractions (W₀.ring_le_dualizing hf)))
    obtain ⟨f, h, r⟩ := (lift hm).ge ((mem_nodalSpace_iff_regular hX.notMem).2
      ⟨poles ▸ forall_mem_map.2 fun i _ => (j.mem_stalk_pole i f₀ m).2 (deg i), (ring₀ _).1 hf⟩)
    rw [M.mem_sections] at h
    exact ⟨_, (ring f).2 h.2, fun i => (N.isExpansion i).le_exp_iff.1 (hp i ▸ h.1 _ (mem i)), spec r⟩
  let _ : Algebra ℚ T.O := ((algebraMap k T.O).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨Δ, h⟩ := Cover.exists_isStable_of_isLocalHom _ stable
  exact ⟨n, W, Δ, h, N.separable (hW ▸ h.map _), ⟨N.expand, N.expand_smul, hW ▸ N.range_eq⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.StableReduction
