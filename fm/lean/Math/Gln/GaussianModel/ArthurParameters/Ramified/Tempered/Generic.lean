import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.AdjointAutomorphisms
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.WeakContainment

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char Disc InCell)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
variable {π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H} {ρ : G.points (v.adicCompletion E) →* H' ≃ₗᵢ[ℂ] H'} {f ω : H} {V : Submodule ℂ H} {w : H →ₗ[ℂ] ℂ}
attribute [local irreducible] IwahoriSubgroup₂ loc affineWeylLift

theorem blind_alcove_of_blind_one (fix : ∀ α : C.Root, ¬α.Pos → ∀ c ∈ (disc v).pow 1, π (root G α c) ω = ω)
    (move : ∀ i, ∃ u ∈ wall G v (-Node.aff (.inl i)), ∃ z ≠ 1, ∀ y, ⟪ω, π u y⟫_ℂ = z * ⟪ω, y⟫_ℂ) (h : BlindOrthogonalToIwahoriFixedTranslate π ω 1) (w) : BlindOrthogonalToIwahoriFixedTranslate π ω (affineWeylLift G v w) := by
  induction w using AffWeyl.induction with
  | one => simpa using h.mul (loc_eq_one.1 loc_affineWeylLift)
  | step w s p ih =>
  by_cases! cone : ∃ i, ¬((w * s.refl)⁻¹ • Node.aff (C := C) (.inl i)).Pos
  · obtain ⟨i, n⟩ := cone
    obtain ⟨u, m, z, ne, e⟩ := move i
    generalize w * s.refl = x at n
    intro f k
    have := k ((affineWeylLift G v x)⁻¹ * u * affineWeylLift G v x) (wall_le (AffRoot.neg_pos.2 n) ((conj_mem_wall (w := x)).1 (by simpa [mul_assoc] using m)))
    exact eq_zero_of_mul_eq_self_left ne ((e _).symm.trans (congrArg _ (by simpa using congr(π (affineWeylLift G v x) $this))))
  refine ih.step p ?_
  rintro _ ⟨c, m, rfl⟩
  suffices ¬(w • s.aff).root.Pos from fix _ this c ((disc v).pow_anti (p.resolve_right (this ·.2)) m)
  intro q
  have n : ¬((w * s.refl)⁻¹ • w • s.aff).Pos := by simp [mul_smul]
  generalize (w * s.refl)⁻¹ = x, w • s.aff = a at n cone p q
  have : (x • (⟨a.root, 0⟩ : C.AffRoot)).Pos := by
    obtain ⟨M, e⟩ := AffRoot.exists_height C
    obtain ⟨ν, e⟩ : ∃ ν, ∀ α, (x • (⟨α, 0⟩ : C.AffRoot)).Pos ↔ 0 < α.wt ⬝ᵥ ν := ⟨x.lin⁻¹.co (M • x.shift + C.reg), fun a => by rw [e, ← Weyl.wt_dot, dotProduct_add, dotProduct_smul]; simp⟩
    exact (e _).2 (cone_pos (fun i => (e (C.simple i)).1 (cone i)) q.mem_cone a.root.wt_ne_zero)
  simp only [AffRoot.Pos, AffRoot.smul_level, AffRoot.smul_root] at this n p; grind only

variable (π V w) in
def Scales (u : G.points K) (z : ℂ) : Prop := ∀ f ∈ V, w (π u f) = z * w f

variable (stable : ∀ g, ∀ f ∈ V, π g f ∈ V) (le : V ≤ smooth π) (mem : f ∈ V) (ne : w f ≠ 0)
section
include stable le mem ne

theorem steinberg_of_scales (dense : ∀ ω, (∀ g, BlindOrthogonalToIwahoriFixedTranslate π ω g) → ω = 0)
    (fix : ∀ α : C.Root, ¬α.Pos → ∀ c, ∃ z, Scales π V w (root G α c) z ∧ (c ∈ (disc v).pow 1 → z = 1))
    (move : ∀ i, ∃ u ∈ wall G v (-Node.aff (.inl i)), ∃ z ≠ 1, Scales π V w u z) : ∃ ξ ∈ V, ξ ≠ 0 ∧ IsSteinberg π ξ := by
  have sm {f} (m : f ∈ V) : Unitary.IsSmooth π f := le m
  have neg {α : C.Root} : 0 < α.wt ⬝ᵥ -C.reg ↔ ¬α.Pos := by rw [← Root.neg_pos]; simp [Root.Pos]
  let U := Subgroup.closure {u : G.points K | ∃ α : C.Root, ¬α.Pos ∧ ∃ c, root G α c = u}
  let J (k : ℕ) := (IwahoriSubgroup₂ G v).comap (twist G (coweight v (-k) 1))
  have big {α : C.Root} (n : ¬α.Pos) {j : ℤ} {k : ℕ} (le : 1 ≤ j + k) {c} (m : c ∈ (disc v).pow j) : root G α c ∈ U ⊓ J k := by
    refine ⟨Subgroup.subset_closure ⟨α, n, c, rfl⟩, wall_le (.inl ?_) (twist_mem_wall (a := ⟨α, j⟩) _ _ ⟨c, m, rfl⟩)⟩
    have : KatoIdentity.coef C α.wt ⬝ᵥ C.A *ᵥ C.reg < 0 := by simpa [dotProduct_mulVec, KatoIdentity.coef_root] using neg.2 n
    rw [show C.A *ᵥ C.reg = fun _ => C.A.det from funext C.A_reg, dotProduct, ← Finset.sum_mul] at this
    have := neg_of_mul_neg_left this C.finite.det_pos.le
    simp [Tempered.move, value, dotProduct, ← Finset.sum_mul]; nlinarith
  have unip {u} (m : u ∈ U) : (∃ z, Scales π V w u z) ∧ ∀ᶠ k in atTop, u ∈ J k := by
    have gen {α : C.Root} (n : ¬α.Pos) (c : K) : (∃ z, Scales π V w (root G α c) z) ∧ ∀ᶠ k in atTop, root G α c ∈ J k := ⟨(fix α n c).imp fun _ => And.left,
      let ⟨j, m⟩ := (disc v).exists_mem_pow c; eventually_atTop.2 ⟨(1 - j).toNat, fun k _ => (Subgroup.mem_inf.1 (big (j := j) (k := k) n (by omega) m)).2⟩⟩
    induction m using Subgroup.closure_induction'' with
    | mem _ m => obtain ⟨α, n, c, rfl⟩ := m; exact gen n c
    | inv_mem _ m => obtain ⟨α, n, c, rfl⟩ := m; exact (show root G α (-c) = (root G α c)⁻¹ from Subtype.ext (G.x_neg ..)) ▸ gen n _
    | one => exact ⟨⟨1, by simp [Scales]⟩, by simp⟩
    | mul x y _ _ p q =>
      obtain ⟨⟨⟨a, e⟩, p⟩, ⟨b, e'⟩, q⟩ := And.intro p q
      exact ⟨⟨a * b, fun f m => by rw [← rep_mul, e _ (stable y f m), e' f m, mul_assoc]⟩, (p.and q).mono fun _ h => mul_mem h.1 h.2⟩
  obtain ⟨S, fin, blind⟩ := exists_finite_blindOrthogonalToIwahoriFixedTranslate (π := π) (N := (stab π f ⊓ IwahoriSubgroup₂ G v :)) ((IsOpen.inter (sm mem) isOpen_iwahoriSubgroup).mem_nhds (one_mem (stab π f ⊓ IwahoriSubgroup₂ G v)))
  obtain ⟨k, pos, cover⟩ := ((eventually_gt_atTop 0).and (q := fun k => ∀ y ∈ S, ∀ g, loc g = y → ∃ u ∈ U ⊓ J k, ∃ x, ∃ i ∈ IwahoriSubgroup₂ G v, g = u * affineWeylLift G v x * i) <|
    fin.eventually_all.2 fun y _ => by
      obtain ⟨R, -, h⟩ := exists_reps (G := G) (v := v) y
      have ex (g : G.points K) : ∃ u ∈ U, ∃ x, ∃ i ∈ IwahoriSubgroup₂ G v, g = u * affineWeylLift G v x * i := by
        have has {a : C.AffRoot} (n : ¬a.root.Pos) : G.HasRoot (disc v) (U.map (Subgroup.subtype _)) a :=
          fun c => ⟨0, _, Subgroup.subset_closure ⟨_, n, _, rfl⟩, (G.affineRootSL2_upper ..).symm⟩
        obtain ⟨x, _, ⟨u, m, rfl⟩, _, q, e⟩ := G.exists_inCell (disc v) (fun a => (em' a.root.Pos).imp has fun p => has (by simpa)) (mem_scheme g)
        obtain ⟨i, p, rfl⟩ := exists_mem_iwahoriSubgroup_coe_eq q
        unfold affineWeylLift; exact ⟨u, m, x, i, p, Subtype.ext e⟩
      choose u m x i p e using ex
      filter_upwards [R.eventually_all.2 fun r _ => (unip (m r)).2] with k big g l
      obtain ⟨r, a, j, b, rfl⟩ := h g l
      exact ⟨u r, ⟨m r, big r a⟩, x r, _, mul_mem (p r) b, by rw [← mul_assoc, ← e]⟩).exists
  have compact : IsCompact (J k : Set (G.points K)) := (isCompact_iwahoriSubgroup.image (continuous_twist (χ := (coweight v (-k) 1)⁻¹))).of_isClosed_subset
    (isCompact_iwahoriSubgroup.isClosed.preimage continuous_twist) fun x m => ⟨_, m, by simp⟩
  let X := Submodule.span ℂ ((π · f) '' (U ⊓ J k :))
  have := FiniteDimensional.span_of_finite ℂ ((finite_translates (sm mem) compact).subset (Set.image_mono (s := (U ⊓ J k :)) fun _ => And.right))
  have sub : X ≤ V := Submodule.span_le.2 (Set.image_subset_iff.2 fun g _ => stable g f mem)
  have keep {u} (m : u ∈ U ⊓ J k) : X ≤ X.comap (op π u).1 :=
    Submodule.span_le.2 (Set.image_subset_iff.2 fun g p => Submodule.subset_span ⟨_, mul_mem m p, (rep_mul ..).symm⟩)
  obtain ⟨ω, m, e⟩ : ∃ ω ∈ X, ∀ y ∈ X, ⟪ω, y⟫_ℂ = w y :=
    let ⟨ω, e⟩ := (InnerProductSpace.toDual ℂ X).surjective (w ∘ₗ X.subtype).toContinuousLinearMap; ⟨ω, ω.2, fun y m => congr($e ⟨y, m⟩)⟩
  have scale {u z} (p : u ∈ U ⊓ J k) (h : Scales π V w u z) (y) : ⟪ω, π u y⟫_ℂ = z * ⟪ω, y⟫_ℂ := by
    obtain ⟨a, q, b, r, rfl⟩ := X.exists_add_mem_mem_orthogonal y
    have := inner_rep π u⁻¹ ω b
    rw [inv_inv, r (π u⁻¹ ω) (keep (inv_mem p) m)] at this
    rw [map_add, inner_add_right, inner_add_right, e (π u a) (keep p q), h a (sub q), e a q, r ω m, ← this]; simp
  replace move (i) : ∃ u ∈ wall G v (-Node.aff (.inl i)), ∃ z ≠ 1, ∀ y, ⟪ω, π u y⟫_ℂ = z * ⟪ω, y⟫_ℂ := by
    obtain ⟨_, ⟨c, m, rfl⟩, z, ne, h⟩ := move i
    exact ⟨_, ⟨c, m, rfl⟩, z, ne, scale (big (by simp [Node.aff]) (by simp [Node.aff]; omega) m) h⟩
  refine ⟨proj π (IwahoriSubgroup₂ G v) ω, ?_, fun z => ne ?_, isSteinberg_iff.2 ⟨proj_mem _ _ _, fun i => ?_⟩⟩
  · let Y := Submodule.span ℂ ((π · ω) '' IwahoriSubgroup₂ G v)
    have := FiniteDimensional.span_of_finite ℂ (finite_translates (sm (sub m)) isCompact_iwahoriSubgroup)
    exact (Submodule.span_le.2 (Set.image_subset_iff.2 fun g _ => stable g _ (sub m)) : Y ≤ V)
      (proj_mem_convex Y.closed_of_finiteDimensional (Y.restrictScalars ℝ).convex fun k m => Submodule.subset_span ⟨k, m, rfl⟩)
  · have all := blind_alcove_of_blind_one (ω := ω) (fun α n c m => ext_inner_right ℂ ((π (root G α c)).surjective.forall.2 fun y => by
      obtain ⟨z, h, e⟩ := fix α n c
      simp [scale (big n (by omega) m) h, e m])) move fun f m => by rw [map_one, ← proj_eq_self.2 m]; exact (inner_proj ..).symm.trans (by simp [z])
    rw [← e f (Submodule.subset_span ⟨1, one_mem _, by simp⟩), ← (proj_eq_self (π := π) (I := stab π f ⊓ IwahoriSubgroup₂ G v) (x := f)).2 fun _ => And.left, ← inner_proj,
      dense _ (blind _ (proj_mem π _ ω) fun g l y fix => ?_), inner_zero_left]
    rw [← Submodule.mem_orthogonal_singleton_iff_inner_left]
    refine proj_mem_convex (Submodule.isClosed_orthogonal _) ((ℂ ∙ π g y)ᗮ.restrictScalars ℝ).convex fun k m => Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
    obtain ⟨u, p, x, i, q, e⟩ := cover _ l (k⁻¹ * g) (mul_loc (inv_mem m.2))
    obtain ⟨z, h⟩ := (unip p.1).1
    rw [inner_rep, rep_mul, e, mul_assoc, ← rep_mul, scale p h, (all x).mul q y fix, mul_zero]
  obtain ⟨u, m, z, ne, e⟩ := move i
  have fix := around_mem (s := .inl i) (proj_mem π (IwahoriSubgroup₂ G v) ω)
  refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
  nth_rw 1 [around_apply]; generalize around π _ _ = y at fix
  rw [sum_inner]; refine Finset.sum_eq_zero fun o _ => ?_
  rw [inner_rep, side, fix _ (inv_mem (panel_element_mem_parahoric _)), inner_proj, proj_eq_self.2 fun k m => fix k (Subgroup.mem_sup_left m)]
  obtain ⟨c, k⟩ := mem_wall.1 m
  exact eq_zero_of_mul_eq_self_left ne (by rw [← e, fix u (Subgroup.mem_sup_right ⟨_, Subtype.ext ((G.affineRootSL2_lower ..).trans k)⟩)])

end

variable (C) in
theorem exists_longest : ∃ w : C.Weyl, (∀ α : C.Root, ¬α.Pos → (w • α).Pos) ∧ ∀ i, ∃ j, w • -C.simple i = C.simple j := by
  obtain ⟨w, h⟩ := C.isRegular_reg.neg.exists_weyl
  have flip (α : C.Root) (p : α.Pos) : ¬(w • α).Pos := by have := h α p; simp [Root.Pos] at this ⊢; omega
  refine ⟨w, fun α n => by simpa using flip (-α) (by simpa), fun i => ?_⟩
  obtain ⟨j, p⟩ : ∃ j, 0 < (w • -C.simple i).co j := (Pi.lt_def.1 ((Root.pos_iff_co.1 (by simpa using flip _ (simple_pos i))).lt_of_ne' (Root.co_ne_zero _))).2
  have back (j) : 0 ≤ -w⁻¹.co (Pi.single j 1) := by
    simpa using (Root.pos_iff_co (α := -(w⁻¹ • C.simple j))).1 (Root.neg_pos.2 fun p => flip _ p (by simp))
  have le : (-(w⁻¹ • C.simple j)).co ≤ (C.simple i).co := by
    have pos : 0 ≤ (w • -C.simple i).co - Pi.single j 1 := fun k => by
      have := Root.pos_iff_co (α := w • -C.simple i) |>.1 (by simpa using flip _ (simple_pos i)) k
      by_cases e : k = j <;> simp [e] at this p ⊢ <;> omega
    have mono (ν : ι → ℤ) (p : 0 ≤ ν) : 0 ≤ -w⁻¹.co ν := by
      rw [pi_eq_sum_univ' ν, map_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun k _ => by rw [map_smul, ← _root_.smul_neg]; exact smul_nonneg (p k) (back k)
    simpa [neg_le_iff_add_nonneg'] using mono _ pos
  have low : 0 ≤ (-(w⁻¹ • C.simple j)).co := by simpa using back j
  have zero (k) (ne : k ≠ i) : (-(w⁻¹ • C.simple j)).co k ≤ 0 := (le k).trans (by simp [ne])
  obtain ⟨k, q⟩ := (Pi.lt_def.1 (low.lt_of_ne' (Root.co_ne_zero _))).2
  obtain rfl : k = i := by_contra fun ne => (zero k ne).not_gt q
  exact ⟨j, by rw [← Root.eq_simple q zero]; simp⟩

include stable le mem ne in
theorem exists_steinberg (dense : ∀ ω, (∀ g, BlindOrthogonalToIwahoriFixedTranslate π ω g) → ω = 0) {ψ : ι → AddChar K ℂ} (nontrivial : ∀ i, ψ i ≠ 1)
    (h : ∀ α : C.Root, α.Pos → ∀ c, Scales π V w (root G α c) (∏ i, ψ i (if α = C.simple i then c else 0))) :
    ∃ χ g, ∃ ξ ∈ V, ξ ≠ 0 ∧ IsSteinberg (π.comp (auto G χ g)) ξ := by
  have simple (i c) : Scales π V w (root G (C.simple i) c) (ψ i c) := by simpa [C.simple_injective.eq_iff, apply_ite] using h _ (simple_pos i) c
  have ex (i) : ∃ b, (∃ c ∈ (disc v).pow b, ψ i c ≠ 1) ∧ ∀ k, (∃ c ∈ (disc v).pow k, ψ i c ≠ 1) → k ≤ b := by
    obtain ⟨c, n⟩ := AddChar.ne_one_iff.1 (nontrivial i)
    obtain ⟨M, -, small⟩ := exists_level (IsOpen.mem_nhds (s := (stab π f : Set (G.points K))) (le mem) (one_mem (stab π f)))
    refine Int.exists_greatest_of_bdd ⟨M, fun k ⟨c, m, n⟩ => not_lt.1 fun lt => ne (eq_zero_of_mul_eq_self_left n ?_)⟩ (((disc v).exists_mem_pow c).imp fun _ m => ⟨c, m, n⟩)
    rw [← simple i c f mem, show π (root G _ c) f = f by simpa using! small c ((disc v).pow_anti lt.le m) (C.simple i) 1 (one_mem _)]
  choose b ex max using ex
  obtain ⟨y, pos, perm⟩ := exists_longest C
  have turn {α k u} (m : u ∈ wall G v ⟨α, k⟩) : auto G (coweight v b 1) (affineWeylLift G v ⟨0, y⟩) u ∈ wall G v ⟨y • α, value b (y • α) + k⟩ := by
    simpa [move, auto_apply] using twist_mem_wall b 1 ((conj_mem_wall (w := ⟨0, y⟩)).2 m)
  refine ⟨coweight v b 1, affineWeylLift G v ⟨0, y⟩, steinberg_of_scales (fun _ => stable _) (fun f m => IsOpen.preimage continuous_auto (le m)) mem ne
    (fun ω h => dense ω (blind_of_blind_comp_adjointAut h)) (fun α n c => ?_) fun i => ?_⟩
  · obtain ⟨k, m, one⟩ : ∃ k, c ∈ (disc v).pow k ∧ (c ∈ (disc v).pow 1 → k = 1) := by
      by_cases m : c ∈ (disc v).pow 1
      exacts [⟨1, m, fun _ => rfl⟩, by simpa [m] using (disc v).exists_mem_pow c]
    obtain ⟨d, m, e⟩ := turn (α := α) ⟨c, m, rfl⟩
    refine ⟨_, fun f p => (congrArg (w <| π · f) e.symm).trans (h _ (pos α n) d f p), fun p => Finset.prod_eq_one fun i _ => ?_⟩
    split_ifs with e
    · by_contra n; simpa [e, one p] using max i _ ⟨d, m, n⟩
    · simp
  obtain ⟨j, e⟩ := perm i
  obtain ⟨c, m, n⟩ := ex j
  obtain ⟨u, k⟩ := auto_surjective (χ := coweight v b 1) (g := affineWeylLift G v ⟨0, y⟩) (root G (C.simple j) c)
  refine ⟨u, (conj_mem_wall (w := ⟨0, y⟩)).1 ?_, _, n, fun f p => (congrArg (w <| π · f) k).trans (simple j c f p)⟩
  convert twist_mem_wall (G := G) (a := ⟨C.simple j, b j⟩) (-b) 1 ⟨c, m, rfl⟩ using 2
  · exact AffRoot.ext e (by simp [move, Node.aff])
  · rw [← k, auto_apply, twist_twist, show coweight v (-b) 1 * coweight v b 1 = 1 from funext (by simp [coweight]), twist_one]

theorem exists_decay {c N} (h : Decays ρ c N) (weak : Weak ρ (cf π f)) (s : IsSteinberg π f) (ne : f ≠ 0) : ∃ ξ ∈ translates π f, ξ ≠ 0 ∧
    ∀ x, √v.asIdeal.absNorm ^ (loc x).length * ‖cf π ξ x‖ ≤ c * (1 + (loc x).length) ^ N * ‖ξ‖ ^ 2 := by
  have := KatoIdentity.finitary_of_compact (G.integral v) (IwahoriSubgroup₂ G v) (G.isCompact_integral v) le_rfl isOpen_iwahoriSubgroup
  let S := KatoIdentity.orb (G.integral v) ((1 : G.points K) : _ ⧸ IwahoriSubgroup₂ G v)
  refine ⟨∑ a ∈ S, ⟪π a.out f, f⟫_ℂ • π a.out f, sum_mem fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun z => ?_, fun x => ?_⟩
  · have := congr(⟪$z, f⟫_ℂ)
    simp only [sum_inner, inner_smul_left, Complex.conj_mul', inner_zero_left] at this; norm_cast at this
    simpa [KatoIdentity.rep_out s.fixed, ne] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 this (1 : G.points K) (KatoIdentity.mem_orb.2 ⟨1, one_mem _, one_smul ..⟩)
  have st {y} (m : y ∈ fixed ρ (IwahoriSubgroup₂ G v)) : IsSteinberg ρ (∑ a ∈ S, ⟪π a.out f, f⟫_ℂ • ρ a.out y) := by
    simpa using s.transport (ρ := ρ) (∑ a ∈ S, (innerₛₗ ℂ (π a.out f)).smulRight (ρ a.out y)) fun k p => by
      simp only [LinearMap.sum_apply, map_sum]
      refine Finset.sum_equiv (MulAction.toPerm k) (fun a => ?_) (QuotientGroup.forall_mk.2 fun a _ => by simp [KatoIdentity.rep_out m, KatoIdentity.rep_out s.fixed])
      simp only [S, KatoIdentity.mem_orb]
      exact ⟨fun ⟨l, q, e⟩ => ⟨_, mul_mem p q, e ▸ mul_smul ..⟩, fun ⟨l, q, e⟩ => ⟨_, mul_mem (inv_mem p) q, by rw [mul_smul, e]; exact inv_smul_smul ..⟩⟩
  have one {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G.points K →* H ≃ₗᵢ[ℂ] H) (f) : ‖f‖ ^ 2 = (cf π f 1).re := by simp [cf, ← Complex.ofReal_pow]
  rw [one π]
  refine (isClosed_le (f := fun z : ℂ × ℂ => √v.asIdeal.absNorm ^ (loc x).length * ‖z.1‖) (g := fun z => c * (1 + (loc x).length) ^ N * z.2.re)
    (by fun_prop) (by fun_prop)).closure_subset (a := (_, _)) (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨J, _, y, m, near⟩ := weak.exists_near isCompact_iwahoriSubgroup s.fixed S (⟪π ·.out f, f⟫_ℂ) (·.out) (Set.toFinite {x, 1}).isCompact (half_pos pos)
  let φ (g) := ∑ j, cf ρ (∑ a ∈ S, ⟪π a.out f, f⟫_ℂ • ρ a.out (y j)) g
  refine ⟨(φ x, φ 1), ?_, (max_le ((dist_eq_norm ..).trans_le (near x (by simp))) ((dist_eq_norm ..).trans_le (near 1 (by simp)))).trans_lt (half_lt_self pos)⟩
  simp only [φ, Set.mem_ofPred_eq, Complex.re_sum, ← one]; grw [norm_sum_le, Finset.mul_sum, Finset.mul_sum]
  unfold loc; exact Finset.sum_le_sum fun j _ => h _ (st (m j)) x

end ArthurParameters.Ramified.Tempered
