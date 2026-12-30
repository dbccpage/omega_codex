import Gln.GaussianModel.AllRanks.Families.TopDegree.InjectiveSection

noncomputable section

namespace Grand.ParametrisedFamilies

open Finset Toric Filter Topology Blocks
open Chow (of ch)

variable {k E R M : Type} [Field k] [AddCommGroup E] {𝒜 : ToricAlg E} [Algebra k 𝒜.A] [Ring R] [AddCommGroup M] [Module R M] [Module 𝒜.A M]
  [SMulCommClass 𝒜.A R M] [Module ℚ M] {V : Blocks} {Γ : (Val E → ℝ) → Submodule R M} {u : V.ι ⊕ V.β → E}
  {Λ Λ' : Val (E × V.Lat) → ℝ} {P Q H : Val E → ℝ} {𝔤 : QuaternionForms.Gauge R} {d : ℕ} {Y : Numbers E d} {J : Finset V.β} {b c : V.β}

variable (𝒜) in
abbrev within (Z : Set ((Val E → ℝ) × 𝒜.A)) (D : Val E → ℝ) := AddSubgroup.closure {z | ∃ s ∈ Z, ∃ b ∈ full 𝒜.sec (D - s.1), s.2 * b = z}

theorem vanishes_cancel {Z} {x q : 𝒜.A} (cen : ∀ s ∈ insert (P, x) Z, Commute s.2 q) (m : q ∈ full 𝒜.sec Q) (v : 𝒜.Vanishes H (insert (P, x) Z) 0 1)
    (w : x * q ∈ within 𝒜 Z (Q + P)) : 𝒜.Vanishes H Z Q q := by
  obtain ⟨D, n, p, fan, v⟩ := v
  refine ⟨D, n, p, fan, fun φ le => ?_⟩
  rw [(𝒜.central φ q).eq, ← mul_one (𝒜.unit φ)]
  refine (AddSubgroup.closure_le ((within 𝒜 Z (D + Q)).comap (.mulLeft q))).2 ?_ (v φ le)
  rintro _ ⟨s, z, b, hb, rfl⟩
  change q * _ ∈ within 𝒜 Z (D + Q)
  rw [← mul_assoc, ← (cen s z).eq]
  rcases z with rfl | z
  · refine (AddSubgroup.closure_le ((within 𝒜 Z (D + Q)).comap (.mulRight b))).2 ?_ w
    rintro _ ⟨s, z, c, hc, rfl⟩
    exact AddSubgroup.subset_closure ⟨s, z, _, full_mono (N := 𝒜.sec) (le_of_eq (by abel)) (𝒜.mul_mem_full hc hb), (mul_assoc ..).symm⟩
  · exact AddSubgroup.subset_closure ⟨s, z, _, full_mono (N := 𝒜.sec) (le_of_eq (by abel)) (𝒜.mul_mem_full m hb), (mul_assoc ..).symm⟩

namespace Solves

variable (h : Solves k 𝒜 𝔤 Γ Y)
include h

theorem exists_section (new : c ∉ insert b J) {f} (m : f ∈ torus Γ Λ) (ne : f ∉ V.ideal R M J) (sol : V.rel R M b f ∈ partly Γ J Λ') :
    ∃ a ∈ torus 𝒜.sec Λ, V.rel ℚ 𝒜.A b a ∈ partly 𝒜.sec J Λ' ∧ ∃ y, (∀ j, 0 < y j) ∧ IsUnit (eval (point (insert c J) y) a) := by
  obtain ⟨f, m, ne, g, hg, sol⟩ : ∃ f ∈ torus Γ Λ, f ∉ V.ideal R M (insert c J) ∧ ∃ g ∈ torus Γ Λ', V.rel R M b f - g ∈ V.ideal R M J := by
    obtain ⟨n, ne⟩ := exists_filter_notMem ne c
    obtain ⟨g, hg, i, hi, e⟩ := Submodule.mem_sup.1 sol
    have comm {a} (m : a ∈ insert b J) (f) : V.rel R M a (.filter (· (.inr c) = n) f) = (V.rel R M a f).filter (· (.inr c) = n) := by
      have : ∀ i ∈ V.terms a, .inr c ≠ i := by rintro _ t rfl; exact new ((show c = a by simpa [terms] using t) ▸ m)
      ext; simp +contextual [rel_apply, Finsupp.filter_apply, this]
    refine ⟨_, filter_mem_torus _ m, ne, _, filter_mem_torus (· (.inr c) = n) hg, ?_⟩
    rw [comm (mem_insert_self ..), ← e, Finsupp.filter_add, add_sub_cancel_left]
    exact ideal_induction hi (by simp [Finsupp.filter_zero]) (by simp +contextual [add_mem]) fun a j f => comm (mem_insert_of_mem j) f ▸ rel_mem j _
  obtain ⟨y, pos, ne⟩ := exists_eval_ne ne
  let ξ : f.support ⊕ g.support → M := Sum.elim (f ·) (g ·)
  let v (z : V.ι ⊕ V.β → ℚ) (r s : ℚ) : f.support ⊕ g.support → ℚ := Sum.elim (fun m => r * ∏ j, z j ^ m.1 j) fun m => s * ∏ j, z j ^ m.1 j
  have val {M : Type} [AddCommGroup M] [Module ℚ M] (x : f.support ⊕ g.support → M) (z r s) : ∑ i, v z r s i • x i =
      r • eval z (∑ m : f.support, .single m (x (.inl m))) + s • eval z (∑ m : g.support, .single m (x (.inr m))) := by
    simp only [v, Fintype.sum_sum_type, map_sum, eval_single, smul_sum, Sum.elim_inl, Sum.elim_inr, mul_smul]
  have self (f : V.Lat →₀ M) : ∑ m : f.support, .single m (f m) = f := (sum_coe_sort ..).trans f.sum_single
  obtain ⟨t, span⟩ := IsNoetherian.noetherian (Fintype.linearCombination ℚ ξ).ker
  obtain ⟨x, hx, eq, unit⟩ := h.unit (fun i : t => i.1) (v (point (insert c J) y) 1 0) (D := Sum.elim (slice Λ ·) (slice Λ' ·)) (ξ := ξ) (by
    rintro (i | i)
    · simpa [onSlice_of_mem (mem_shadow_of_ne m (Finsupp.mem_support_iff.1 i.2)), ξ] using mem_torus.1 m i
    · simpa [onSlice_of_mem (mem_shadow_of_ne hg (Finsupp.mem_support_iff.1 i.2)), ξ] using mem_torus.1 hg i)
    (fun i => span.le (Submodule.subset_span i.2)) (by rw [val]; simpa only [ξ, Sum.elim_inl, self, one_smul, zero_smul, add_zero])
  refine ⟨∑ m : f.support, .single m (x (.inl m)), sum_mem fun i _ => single_mem_torus ?_, Submodule.mem_sup.2
    ⟨∑ m : g.support, .single m (x (.inr m)), sum_mem fun i _ => single_mem_torus ?_, _, mem_ideal_of_eval pos (.of_forall fun z p => ?_), add_sub_cancel ..⟩,
    y, pos, by rwa [val, one_smul, zero_smul, add_zero] at unit⟩
  · rw [onSlice_of_mem (mem_shadow_of_ne m (Finsupp.mem_support_iff.1 i.2))]; exact hx (.inl i)
  · rw [onSlice_of_mem (mem_shadow_of_ne hg (Finsupp.mem_support_iff.1 i.2))]; exact hx (.inr i)
  have le : _ ≤ (Fintype.linearCombination ℚ x).ker := span.ge.trans (Submodule.span_le.2 fun i m => eq ⟨i, m⟩)
  have := eval_eq_zero p sol
  rw [map_sub, eval_rel (point_pos p), sub_eq_add_neg, ← neg_one_smul ℚ] at this ⊢
  rw [← val]
  exact le ((val ξ ..).trans (by simpa only [ξ, Sum.elim_inl, Sum.elim_inr, self]))

variable [Module ℚ E]

theorem exists_laurent (card : #J + 1 = d) (q : IsPolytope (Q - ∑ b ∈ J, system u b))
    (lt : Y.num (of (system u b) * ∏ b ∈ J, of (system u b)) < Y.num (∏ b ∈ J, (1 - ch (-system u b))) + Y.num (of Q * ∏ b ∈ J, of (system u b))) :
    ∃ Λ, IsPolytope (Λ - ∑ b ∈ J, V.simplex E b) ∧ bar u Λ = Q ∧
      ∃ f ∈ torus Γ Λ, V.rel R M b f ∈ partly Γ J (Λ + lin (0, Pi.single (.inr b) 1)) ∧ f ∉ V.ideal R M J := by
  contrapose! lt
  obtain ⟨B, p, rfl⟩ : ∃ B, IsPolytope (B - ∑ b ∈ J, V.simplex E b) ∧ bar u B = Q :=
    ⟨left _ (Q - ∑ b ∈ J, system u b) + ∑ b ∈ J, V.simplex E b, by simpa using isPolytope_left q, by simp⟩
  have r : IsPolytope B := by simpa using p.add (.sum (s := J) fun b _ => isPolytope_simplex b)
  have y := isPolytope_simplex (E := E) b
  let x : E × V.Lat := (0, Pi.single (.inr b) 1)
  obtain ⟨f, t⟩ := h.tendsto u card.ge p
  obtain ⟨f', t'⟩ := h.tendsto u card.ge (sub_add_eq_add_sub B .. ▸ p.add (isPolytope_lin x))
  obtain ⟨f'', t''⟩ := h.tendsto u card.ge (sub_add_eq_add_sub B .. ▸ p.add y)
  rw [map_add, Chow.of_add (isPolytope_bar u r).toric (isPolytope_bar u (by fun_prop)).toric] at t' t''
  rw [show of (bar u (lin x)) = 0 from Chow.of_unit _, add_zero] at t'
  rw [add_mul, map_add] at t''
  suffices _ by linarith [le_of_tendsto_of_tendsto' (t.add t') t'' this]
  intro n
  have c := isPolytope_cube u 0 n
  rw [← add_div, ← ENNReal.toReal_add (f n) (f' n)]
  refine div_le_div_of_nonneg_right (ENNReal.toReal_mono (f'' n) ?_) (by positivity)
  specialize lt (B + cube u 0 n) (sub_add_eq_add_sub B .. ▸ p.add c) (by simp)
  rw [add_right_comm B (lin x), add_right_comm B (V.simplex E b)]
  replace r := r.add c
  generalize B + cube u 0 n = Λ at lt r
  rw [← 𝔤.sup_self (torus Γ (Λ + V.simplex E b)), ← 𝔤.add_of_le (sup_le_sup_right (h.exact.torus.mono (r.add (isPolytope_lin x)) (r.add y)
    (add_le_add le_rfl (le_simplex (by simp [terms])))) (V.ideal R M J)) le_sup_right, 𝔤.sup_self (torus Γ (Λ + lin x))]
  refine add_le_add (le_trans ?_ (𝔤.mono_left (X := (torus Γ Λ).map (V.rel R M b)) ?_)) le_rfl
  · rw [𝔤.map_left, ← 𝔤.self_inf _ (.comap ..)]
    exact 𝔤.anti_right fun f m => lt f m.1 m.2
  · rintro _ ⟨f, m, rfl⟩; exact rel_mem_partly h.exact r (Submodule.mem_sup_left m)

variable [Uncountable k]

theorem eventually_divides (card : #J + 1 = d) {w : V.β} (nb : b ∉ J) (nc : c ∉ insert b J) (nw : w ∉ insert c J) (eb : system u b = P) (ec : system u c = P)
    (ew : system u w = Q) (q : IsPolytope (Q - ∑ b ∈ J, system u b)) (fp : IsPolytope (H - P)) (fq : IsPolytope (H - Q))
    (lt : Y.num (of P * ∏ b ∈ J, of (system u b)) < Y.num (∏ b ∈ J, (1 - ch (-system u b))) + Y.num (of Q * ∏ b ∈ J, of (system u b))) :
    ∀ᶠ l in generic _ kˣ, 𝒜.Divides H ((fun b => (system u b, member 𝒜 u l b)) '' J) P Q := by
  obtain ⟨Λ, p, e, f, m, sol, ne⟩ := h.exists_laurent card q (eb ▸ lt)
  obtain ⟨a, ha, sol, y, pos, unit⟩ := h.exists_section nc m ne sol
  have r : IsPolytope Λ := by simpa using p.add (.sum (s := J) fun b _ => isPolytope_simplex b)
  have key {b} (n : b ∉ J) {Λ a} (p : IsPolytope Λ) (m : a ∈ torus 𝒜.sec Λ) (y) (pos unit) (f : IsPolytope (H - bar u Λ)) (g : IsPolytope (H - system u b)) :=
    h.eventually_vanishes (u := u) (H := H) (n := 3) (y := y) ((card_insert_of_notMem n).trans card) p m pos unit
      (by convert (f.add g).add (fq.add q) using 1; rw [sum_insert n]; abel)
  let x : V.Lat →₀ 𝒜.A := .single (Pi.single (.inr b) 1) 1
  have one : 1 ∈ 𝒜.sec 0 := by simpa using h.scalar 1
  have hx : x ∈ torus 𝒜.sec (V.simplex E b) := h.ring.exact.single_mem (isPolytope_simplex b) .zero
    (fun G w => by simpa using le_simplex (b := b) (j := .inr b) (by simp [terms]) (G.coprod w)) one
  have hy : V.rel ℚ 𝒜.A c (.single 0 1) ∈ torus 𝒜.sec (V.simplex E c) := by
    simpa [partly, ideal] using rel_mem_partly (b := c) (J := ∅) h.ring.exact .zero (Submodule.mem_sup_left (h.ring.exact.single_mem (m := 0) .zero .zero (by simp) one))
  have ux (J) : IsUnit (eval (point J 1) x) := by
    rw [eval_single, ← Algebra.algebraMap_eq_smul_one]
    exact (prod_pos fun j _ => zpow_pos (point_pos (by simp) j) _).ne'.isUnit.map _
  let z : V.ι ⊕ V.β → ℚ := Sum.elim 1 fun b => #(V.block b) + 1
  have pz : ∀ j, 0 < z j := by simp [z, Nat.cast_add_one_pos]
  have out : c ∉ insert w J := by clear * - nc nw; grind
  replace nw := mt mem_insert_of_mem nw
  filter_upwards [key nw (isPolytope_simplex b) hx 1 (by simp) (ux _) (by rwa [← system, eb]) (ew ▸ fq),
    key nb (isPolytope_simplex b) hx 1 (by simp) (ux _) (by rwa [← system, eb]) (eb ▸ fp),
    key nw (isPolytope_simplex c) hy z pz (by rw [eval_rel (point_pos pz)]; simp [point, out, z]) (by rwa [← system, ec]) (ew ▸ fq),
    key (mt mem_insert_of_mem nc) r ha y pos unit (e ▸ fq) (ec ▸ fp)] with l A B C D
  simp only [coe_insert, Set.image_insert_eq, ← member_eq, eb, ec, ew, e] at A B C D
  rw [Set.insert_comm] at A B C
  have cen : special ℚ 𝒜.A 𝒜 u l x ∈ 𝒜.cen P := ⟨eb ▸ h.ring.special_mem (isPolytope_simplex b) hx, by simp [x, commute_char]⟩
  have hq := e ▸ h.ring.special_mem (u := u) (l := l) r ha
  refine ⟨_, cen, _, ec ▸ h.member_mem, _, ew ▸ h.member_mem, _, hq, A, C, vanishes_cancel ?_ (le_full (N := 𝒜.sec) (e ▸ isPolytope_bar u r) le_rfl hq) B ?_, D⟩
  · rintro _ (rfl | rfl | ⟨b, -, rfl⟩)
    exacts [h.member_mem.2 _, cen.2 _, h.member_mem.2 _]
  obtain ⟨g, hg, i, hi, sum⟩ := Submodule.mem_sup.1 sol
  have y := isPolytope_simplex (E := E) b
  rw [← smul_eq_mul, ← special_rel, ← sum, map_add]
  refine add_mem (AddSubgroup.subset_closure ⟨_, .inl rfl, _, le_full (N := 𝒜.sec) (isPolytope_bar u r) (by simp [e])
    (h.ring.special_mem (l := l) r (h.ring.exact.shift_mem (n := -Pi.single (.inr b) 1) (by fun_prop) r
      (fun G => by simp [add_assoc, ← map_add, ← Prod.zero_eq_mk]) hg)), ?_⟩) ?_
  · simpa [x] using (special_shift (𝒜 := 𝒜) (R := ℚ) (u := u) (l := l) (f := shift ℚ _ (-Pi.single (.inr b) 1) g) (Pi.single (.inr b) 1)).symm
  have := mem_sup_rel (Λ := Λ + V.simplex E b) h.ring.exact (by convert p.add y using 1; ext; simp [left]; ring) (eq_sub_of_add_eq' sum ▸ sub_mem
    (by simpa [partly, ideal] using rel_mem_partly (b := b) (J := ∅) h.ring.exact r (Submodule.mem_sup_left ha))
    (h.ring.exact.torus.mono (by fun_prop) (r.add y) (add_le_add le_rfl (le_simplex (by simp [terms]))) hg)) hi
  rw [Finset.sup_eq_iSup, Submodule.mem_iSup_finset_iff_exists_sum] at this
  obtain ⟨v, rfl⟩ := this
  refine map_sum (special ℚ 𝒜.A 𝒜 u l) _ J ▸ sum_mem fun c j => ?_
  obtain ⟨f, m, eq⟩ := (v c).2
  have : IsPolytope (Λ + V.simplex E b - V.simplex E c) := by
    convert (p.add y).add (.sum (s := J.erase c) fun b _ => isPolytope_simplex b) using 1; rw [sum_erase_eq_sub j]; abel
  exact AddSubgroup.subset_closure ⟨_, .inr ⟨c, j, rfl⟩, _, le_full (N := 𝒜.sec) (isPolytope_bar u this) (by simp [e, eb])
    (h.ring.special_mem (l := l) this m), by rw [← eq, special_rel, smul_eq_mul]⟩

end Solves

end Grand.ParametrisedFamilies
