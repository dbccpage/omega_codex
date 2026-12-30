import Gln.GaussianModel.AllRanks.Families.Product.ConvexSets

noncomputable section

namespace Grand.ParametrisedFamilies

open Set Filter Topology Pointwise Toric

variable {E E' R M : Type} [AddCommGroup E] [AddCommGroup E'] [Ring R] [AddCommGroup M] [Module R M]

def pair (P : Val E → ℝ) (P' : Val E' → ℝ) (G : Val (E × E')) : ℝ := P (G.comp (.inl E E')) + P' (G.comp (.inr E E'))

structure IsProduct (Γ : (Val (E × E') → ℝ) → Submodule R M) (H : Val E → ℝ) (H' : Val E' → ℝ) : Prop where
  polytope : IsPolytope H
  polytope' : IsPolytope H'
  absorbs (u) : ∃ c > 0, ∀ G : Val (E × E'), G u ≤ c * pair H H' G
  mono : Monotone Γ
  cover {P} {t : ℝ} : IsPolytope P → 0 < t → Γ P ≤ ⨆ u ∈ points P, Γ (lin u + t • pair H H')
  pure {P P'} {u : E × E'} : IsPolytope P → IsPolytope P' → u.1 = 0 ∨ u.2 = 0 → Γ (pair P P' + seg u) ⊓ Γ (pair P P' + seg (-u)) ≤ Γ (pair P P')
  stairs {P Q P' Q'} : IsPolytope P → IsPolytope Q → IsPolytope P' → IsPolytope Q' → P ≤ Q → P' ≤ Q' → Γ (pair P Q') ⊓ Γ (pair Q P') ≤ Γ (pair P P')

variable {Γ : (Val (E × E') → ℝ) → Submodule R M} {H P Q : Val E → ℝ} {H' P' Q' : Val E' → ℝ} {O : Set E} {O' : Set E'} {t : ℝ} {u : E × E'} {x : M}

theorem val_prod (G : Val (E × E')) (u : E × E') : G u = G (u.1, 0) + G (0, u.2) := by simp [← map_add]

def Inside (P : Val E → ℝ) (O : Set E) : Prop := IsPolytope P ∧ points P ⊆ O

variable (Γ H H') in
def ball (t : ℝ) (u : E × E') : Submodule R M := ⨆ s : {s : ℚ // 0 ≤ s ∧ s < t}, Γ (lin u + (s : ℝ) • pair H H')

theorem le_ball {s : ℚ} (a : 0 ≤ s) (b : s < t) : Γ (lin u + (s : ℝ) • pair H H') ≤ ball Γ H H' t u := le_iSup_of_le ⟨s, a, b⟩ le_rfl

theorem IsProduct.nonneg (h : IsProduct Γ H H') (G) : 0 ≤ pair H H' G := (h.absorbs 0).elim fun _ l => by simpa [l.1] using l.2 G

theorem IsProduct.grow (h : IsProduct Γ H H') {r s : ℚ} {j k : ℕ} (a : P ≤ Q) (b : P' ≤ Q') (c : r ≤ s) (d : j ≤ k) :
    Γ (pair (P + (r : ℝ) • H) (P' + (r : ℝ) • H') + seg (j • u)) ≤ Γ (pair (Q + (s : ℝ) • H) (Q' + (s : ℝ) • H') + seg (k • u)) := by
  refine h.mono (add_le_add (fun G => ?_) (by rw [seg_nsmul, seg_nsmul]; exact nsmul_le_nsmul_left (seg_nonneg u) d))
  have := mul_le_mul_of_nonneg_right (Rat.cast_le.2 c) (h.nonneg G)
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith [a (G.comp (.inl E E')), b (G.comp (.inr E E'))]

variable [Module ℚ E] [Module ℚ E']

theorem Inside.sup (c : Convex ℚ O) (p : Inside P O) (q : Inside Q O) : Inside (P ⊔ Q) O := by
  classical
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p.1
  obtain ⟨t, a', b'⟩ := isPolytope_iff.1 q.1
  refine ⟨p.1.sup q.1, (points_eq (s := s ∪ t) ?_ fun G => ?_).le.trans (convexHull_min (by simpa using ⟨.trans a p.2, .trans a' q.2⟩) c)⟩
  · exact Finset.forall_mem_union.2 ⟨fun φ m G => le_max_of_le_left (a φ m G), fun φ m G => le_max_of_le_right (a' φ m G)⟩
  · rcases le_total (P G) (Q G) with l | l
    exacts [(b' G).imp (by simp +contextual [l]), (b G).imp (by simp +contextual [l])]

namespace IsProduct

variable (h : IsProduct Γ H H')
include h

theorem mem_box (c : Convex ℚ O) (c' : Convex ℚ O') (m : x ∈ total (ball Γ H H') t (O ×ˢ O' + ray u)) : x = 0 ∨ ∃ (s : ℚ) (P P' : _) (k : ℕ),
    0 ≤ s ∧ s < t ∧ Inside P O ∧ Inside P' O' ∧ x ∈ Γ (pair (P + (s : ℝ) • H) (P' + (s : ℝ) • H') + seg (k • u)) := by
  rw [total, iSup_subtype'] at m
  unfold ball at m
  rw [iSup_prod'] at m
  induction m using Submodule.iSup_induction' with
  | zero => exact .inl rfl
  | add x y _ _ a b =>
    obtain rfl | a := a; · rwa [zero_add]
    obtain rfl | ⟨s, Q, Q', k, -, hs, q, q', b⟩ := b; · exact .inr (by rwa [add_zero])
    obtain ⟨r, P, P', j, z, hr, p, p', a⟩ := a
    exact .inr ⟨r ⊔ s, _, _, j ⊔ k, by simp [z], by simp [hr, hs], p.sup c q, p'.sup c' q',
      add_mem (h.grow le_sup_left le_sup_left le_sup_left le_sup_left a) (h.grow le_sup_right le_sup_right le_sup_right le_sup_right b)⟩
  | mem i x m =>
    obtain ⟨⟨_, v, hv, _, ⟨q, hq, rfl⟩, rfl⟩, s, a, b⟩ := i
    obtain ⟨k, l⟩ := exists_nat_ge (q : ℝ)
    refine .inr ⟨s, lin v.1, lin v.2, k, a, b, by simpa [Inside] using hv.1, by simpa [Inside] using hv.2, h.mono (fun G => ?_) m⟩
    have : q * G u ≤ k * seg u G := (mul_le_mul_of_nonneg_left (le_max_left ..) (Rat.cast_nonneg.2 hq)).trans (mul_le_mul_of_nonneg_right l (le_max_right ..))
    simp only [pair, seg_nsmul, Pi.add_apply, Pi.smul_apply, lin_apply, map_add, Val.map_rat]
    simp; linarith [val_prod G v]

theorem box_le {s : ℚ} (a : 0 ≤ s) (b : s < t) (p : Inside P O) (p' : Inside P' O') :
    Γ (pair (P + (s : ℝ) • H) (P' + (s : ℝ) • H')) ≤ total (ball Γ H H') t (O ×ˢ O') := by
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn b
  have k := h.polytope.ratCast_smul a
  have k' := h.polytope'.ratCast_smul a
  refine (h.cover (((p.1.add k).comp _).fun_add ((p'.1.add k').comp _)) (sub_pos.2 lo)).trans (iSup₂_le fun u m => ?_)
  obtain ⟨φ, hφ, ψ, hψ, e⟩ := (Set.ext_iff.1 (points_add p.1 k) u.1).1 fun G => by simpa [p'.1.toric.map_zero, h.polytope'.toric.map_zero] using m (G.coprod 0)
  obtain ⟨φ', hφ', ψ', hψ', e'⟩ := (Set.ext_iff.1 (points_add p'.1 k') u.2).1 fun G => by simpa [p.1.toric.map_zero, h.polytope.toric.map_zero] using m (.coprod 0 G)
  refine (h.mono fun G => ?_).trans ((le_ball (a.trans (Rat.cast_le.1 lo.le)) hi).trans (le_total_of_mem (u := (φ, φ')) ⟨p.2 hφ, p'.2 hφ'⟩))
  obtain rfl : (φ, φ') + (ψ, ψ') = u := Prod.ext e e'
  have A := hψ (G.comp (.inl E E'))
  have B := hψ' (G.comp (.inr E E'))
  rw [map_add]
  simp [pair] at A B ⊢
  linarith [val_prod G (ψ, ψ')]

theorem varies {ι : Type} [Fintype ι] (b : Module.Basis ι ℚ (E × E')) : Varies (ball Γ H H') b.coord where
  lower {t u x} m := by
    induction m using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
    | mem s x m => exact (lt_mem_nhds s.2.2).mono fun _ l => le_ball s.2.1 l m
  near {s t} l := by
    choose c pos le using h.absorbs
    obtain ⟨ε, p, lt⟩ := exists_pos_rat_lt (sub_pos.2 l)
    obtain ⟨δ', p', small⟩ := exists_pos_mul_lt (Rat.cast_pos.2 p) (∑ i, (c (b i) + c (-b i)))
    obtain ⟨δ, q, less⟩ := exists_pos_rat_lt p'
    refine ⟨δ, q, fun u v near => iSup_le fun r => (h.mono fun G => ?_).trans (le_ball (add_nonneg r.2.1 p.le) (by push_cast; linarith [r.2.2]))⟩
    have : G (u - v) ≤ (∑ i, (c (b i) + c (-b i))) * δ' * pair H H' G := by
      rw [← b.sum_repr (u - v), map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [Val.map_rat, abs_mul, mul_comm _ δ', mul_assoc]
      refine mul_le_mul (le_trans (by exact_mod_cast near i) less.le) (abs_le.2 ?_) (abs_nonneg _) p'.le
      constructor <;> nlinarith [le (b i) G, le (-b i) G, map_neg G (b i), pos (b i), pos (-b i), h.nonneg G]
    simp only [Pi.add_apply, Pi.smul_apply, lin_apply, smul_eq_mul, Rat.cast_add]
    linarith [map_sub G u v, mul_le_mul_of_nonneg_right small.le (h.nonneg G)]

theorem exact [Module.Finite ℚ E] [Module.Finite ℚ E'] {Λ : Val (E × E') → ℝ} (p : IsPolytope Λ) (u : E × E') (pos : 0 < t) :
    Γ (Λ + seg u) ⊓ Γ (Λ + seg (-u)) ≤ Γ (Λ + t • pair H H') ∧
      Γ (Λ + seg u + seg (-u)) ≤ Γ (Λ + seg u + t • pair H H') ⊔ Γ (Λ + seg (-u) + t • pair H H') := by
  have into {Λ} (p : IsPolytope Λ) : Γ Λ ≤ total (ball Γ H H') t (points Λ) :=
    (exists_pos_rat_lt pos).elim fun s l => (h.cover p (Rat.cast_pos.2 l.1)).trans (iSup₂_mono fun _ _ => le_ball l.1.le l.2)
  have out (Λ) : total (ball Γ H H') t (points Λ) ≤ Γ (Λ + t • pair H H') :=
    iSup₂_le fun _ m => iSup_le fun s => h.mono (add_le_add m fun G => mul_le_mul_of_nonneg_right s.2.2.le (h.nonneg G))
  have mem {Λ u v} (p : IsPolytope (E := E × E') Λ) : v ∈ points (Λ + seg u) ↔ ∃ a ∈ points Λ, ∃ q ∈ Icc (0 : ℚ) 1, a + q • u = v := by
    simp only [points_add p (isPolytope_seg u), Set.mem_add, mem_points_seg, exists_exists_and_eq_and]
  constructor
  · refine (inf_le_inf (into (by fun_prop)) (into (by fun_prop))).trans
      ((Stairs.inf_le (fun t O O' c c' x m => ?_) (h.varies (Module.finBasis ℚ _)) (fun t O O' u c c' pure x m => ?_) ⟨convex_points Λ, ?_⟩).trans (out Λ))
    · obtain rfl | ⟨r, P, P', j, z, hr, p, p', a⟩ := h.mem_box (u := 0) c convex_univ (total_mono (subset_add_left _ zero_mem_ray) m.1); · simp
      obtain rfl | ⟨s, Q, Q', k, -, hs, q, q', b⟩ := h.mem_box (u := 0) convex_univ c' (total_mono (subset_add_left _ zero_mem_ray) m.2); · simp
      have z : 0 ≤ r ⊔ s := by simp [z]
      have K := h.polytope.ratCast_smul z
      have K' := h.polytope'.ratCast_smul z
      have A := h.grow le_rfl (le_sup_left (b := Q')) (le_max_left r s) le_rfl a
      have B := h.grow (le_sup_right (a := P)) le_rfl (le_max_right r s) le_rfl b
      rw [smul_zero, show seg (0 : E × E') = 0 by ext; simp [seg], add_zero] at A B
      exact h.box_le z (by simp [hr, hs]) p q' (h.stairs (p.1.add K) ((p.1.sup q.1).add K) (q'.1.add K') ((p'.1.sup q'.1).add K') (by simp) (by simp) ⟨A, B⟩)
    · obtain rfl | ⟨r, P, P', j, z, hr, p, p', a⟩ := h.mem_box c c' m.1; · simp
      obtain rfl | ⟨s, Q, Q', k, -, hs, q, q', b⟩ := h.mem_box c c' m.2; · simp
      have z : 0 ≤ r ⊔ s := by simp [z]
      exact h.box_le z (by simp [hr, hs]) (p.sup c q) (p'.sup c' q') <| h.pure (u := (j ⊔ k) • u) ((p.1.sup q.1).add (h.polytope.ratCast_smul z))
        ((p'.1.sup q'.1).add (h.polytope'.ratCast_smul z)) (pure.imp (by simp +contextual) (by simp +contextual))
        ⟨h.grow le_sup_left le_sup_left le_sup_left le_sup_left a, smul_neg (j ⊔ k) u ▸ h.grow le_sup_right le_sup_right le_sup_right le_sup_right b⟩
    · simp only [mem p]
      rintro _ ⟨a, ha, α, hα, rfl⟩ _ ⟨b, hb, β, hβ, rfl⟩
      obtain ⟨q, r, hq, hr, s, e⟩ := Icc_subset_segment (𝕜 := ℚ) ⟨neg_nonpos.2 hα.1, hβ.1⟩
      obtain rfl := eq_sub_of_add_eq' s
      refine ⟨q, ⟨hq, sub_nonneg.1 hr⟩, ?_⟩
      convert convex_points Λ ha hb hq hr s using 1
      simp only [smul_eq_mul] at e
      linear_combination (norm := module) -e • u
  · refine (into (by fun_prop)).trans ((total_mono fun v => ?_).trans (total_union.le.trans (sup_le_sup (out _) (out _))))
    simp only [mem_union, mem (p.add (isPolytope_seg u)), mem p]
    rintro ⟨_, ⟨a, ha, α, ⟨_, _⟩, rfl⟩, β, ⟨_, _⟩, rfl⟩
    exact (le_total β α).imp (fun l => ⟨a, ha, α - β, ⟨by linarith, by linarith⟩, by module⟩) fun l => ⟨a, ha, β - α, ⟨by linarith, by linarith⟩, by module⟩

end IsProduct

end Grand.ParametrisedFamilies
