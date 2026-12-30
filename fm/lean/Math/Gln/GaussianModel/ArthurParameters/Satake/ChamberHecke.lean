import Gln.GaussianModel.ArthurParameters.Satake.HeckeTranspose
import Gln.GaussianModel.ArthurParameters.TraceBound.RationalChambers

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open Chevalley _root_.ArthurParameters.Bound
open scoped MatrixGroups
variable {ι n O K X : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing O] [Field K] [Algebra O K] [AddCommGroup X] [Module ℂ X]
  {C : Cartan ι} {G : Chevalley C n} {D : Disc O K} [D.IsField] [Finite (O ⧸ Ideal.span {D.t})] {s : C.Node} {x y z : Chamber G D}

variable (D) in
abbrev residues : ℕ := Nat.card (O ⧸ Ideal.span {D.t})

theorem near_trans (p : Bound.Near s x y) (r : Bound.Near s y z) : Bound.Near s x z := by
  obtain ⟨g, a, rfl, rfl⟩ := p; obtain ⟨b, rfl⟩ := near_iff.1 r; exact ⟨g, a * b, rfl, by simp [mul_assoc]⟩

theorem heckeOperator_apply_of_const_on_panel {f : Chamber G D → X} {g : G.points K} {c} (h : ∀ m : SL(2, O), ¬D.t ∣ m 1 0 → f ↑(g * rationalAffineRootSL2 G D s m) = c) : hop s f g = f g + (residues D : ℂ) • c := by
  have := Fintype.ofFinite (O ⧸ Ideal.span {D.t})
  rw [heckeOperator_eq_sum₂ (a := Quotient.out) s (J := O ⧸ Ideal.span {D.t}) (by convert Function.bijective_id; exact funext Quotient.out_eq), Fintype.sum_option,
    Finset.sum_congr rfl fun a _ => h _ ((D.isUnit_iff).1 (by simp [toward, SL2.upper, SL2.weyl]))]
  simp [toward, Nat.cast_smul_eq_nsmul]

theorem mem_scheme (g : G.points K) : g.1 ∈ G.scheme K := G.scheme_eq_points.ge g.2

def place : Chamber G D → C.AffWeyl := Quotient.lift (G.pos D ·.1) fun a b h => by
  simpa using (G.pos_mul_I D (mem_scheme a) (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h))).symm

theorem place_up (h : Bound.Near s x y) (ne : y ≠ x) (p : (place x • s.aff).Pos) : place y = place x * s.refl := by
  obtain ⟨g, a, rfl, rfl⟩ := h
  exact G.pos_up D s (mem_scheme g) p fun d => ne (by simpa using (chamber_mul_panel_eq_iff_dvd (g := g) (s := s) (a := a) (b := 1)).2 (by simpa using d))

theorem exists_around : ∃ S : Finset (Chamber G D), (∀ y, y ∈ S ↔ (place y).shift = 0) ∧ ∀ f : Chamber G D → X, around (hop ·) f (1 : G.points K) = ∑ y ∈ S, f y := by
  classical
  have key {l w} (h : Rises l w) : ∃ S : Finset (Chamber G D), (∀ y, y ∈ S ↔ place y = fin w) ∧
      ∀ f : Chamber G D → X, (l.map fun i => hop (G := G) (D := D) (H := X) (.inl i) - 1).prod f (1 : G.points K) = ∑ y ∈ S, f y := by
    induction h with
    | nil => exact ⟨{↑(1 : G.points K)}, QuotientGroup.forall_mk.2 fun g => by
        rw [map_one]; exact .trans (by simp [QuotientGroup.eq, Subgroup.mem_subgroupOf]) (G.pos_eq_one D (mem_scheme g)).symm, by simp⟩
    | @step l w i p _ ih =>
      obtain ⟨S, mem, e⟩ := ih
      have p := (fin_step w i).2.2 p
      refine ⟨S.biUnion fun x => (finite_near (.inl i) x).toFinset.erase x, QuotientGroup.forall_mk.2 fun g => ?_, fun f => ?_⟩
      · simp only [Finset.mem_biUnion, mem, Finset.mem_erase, Set.Finite.mem_toFinset, (fin_step ..).1]
        refine ⟨fun ⟨x, e, ne, h⟩ => e ▸ place_up h ne (e ▸ p), fun e => ?_⟩
        obtain ⟨h, k⟩ := G.exists_pos_mul D (.inl i) (mem_scheme g)
        have k : place (↑(g * rationalAffineRootSL2 G D (.inl i) h) : Chamber G D) = fin w := k.trans (by simp [show G.pos D g.1 = _ from e, mul_assoc])
        exact ⟨_, k, fun z => by simpa using congr($(mul_eq_left.1 (e.symm.trans (z ▸ k))).length), .symm ⟨g, h, rfl, rfl⟩⟩
      rw [List.map_append, List.prod_append, Module.End.mul_apply, e, Finset.sum_biUnion fun x a y b ne => Finset.disjoint_left.2 fun z c d => ?_]
      · exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_erase_eq_sub (by simpa using ⟨x.out, 1, by simp, by simp⟩)]; simp [heckeOperator_apply₂]
      simp [mem] at a b c d
      simpa using congr($(left_eq_mul.1 (b ▸ a ▸ place_up (near_trans c.2 d.2.symm) ne.symm (a ▸ p) :)).length)
  choose S mem e using fun w => key (rises w)
  refine ⟨Finset.univ.biUnion S, by simp [mem, AffWeyl.ext_iff, fin], fun f => ?_⟩
  rw [Finset.sum_biUnion fun v _ w _ ne => Finset.disjoint_left.2 fun z a b => ne congr($(((mem ..).1 a).symm.trans ((mem ..).1 b)).lin)]
  simp only [around, LinearMap.sum_apply, Finset.sum_apply, e]

theorem heckeOperator_eq_periodic {f : Chamber G D → ℂ} {φ : C.AffWeyl → ℂ} (h : ∀ w (g : G.points K), G.InCell D (G.U K C.reg) w g → f g = φ w) (w) (g : G.points K)
    (c : G.InCell D (G.U K C.reg) w g) : hop s f g = periodic (residues D) s φ w := by
  have up (w) (g : G.points K) (c : G.InCell D (G.U K C.reg) w g) (p : (w • s.aff).root.Pos) : hop s f g = φ w + residues D * φ (w * s.refl) :=
    h w g c ▸ heckeOperator_apply_of_const_on_panel fun m u => h _ _ (c.up s (fun _ => ⟨0, by rw [affineRootSL2_upper]; exact G.x_mem_U _ _ p _⟩) u)
  rw [periodic_apply]; split_ifs with p
  · exact up w g c p
  obtain ⟨u, hu, i, hi, e⟩ := c
  obtain ⟨z, k⟩ := G.affLift_mul_weyl D s.aff w
  let g' := g * (⟨i, G.scheme_eq_points.le hi.1⟩ : G.points K)⁻¹
  have near : Bound.Near s (g : Chamber G D) _ := ⟨g', SL2.weyl, (QuotientGroup.mk_mul_of_mem g (inv_mem (Subgroup.mem_subgroupOf.2 (by exact hi)))).symm, rfl⟩
  convert up (w * s.refl) (g' * rationalAffineRootSL2 G D s SL2.weyl) ⟨u, hu, _, G.affTorus_mem D z, by simp [g', e, coe_panel_eq_affSL, mul_assoc, k]⟩ (by simpa [mul_smul] using p) using 1
  · simp only [heckeOperator_apply₂]; congr 1; ext; simpa using ⟨near_trans near.symm, near_trans near⟩
  · simp [mul_assoc, add_comm]

theorem eq_of_orbits {A Y : Type} [Group A] [MulAction A Y] (f : Y → X) (h : ∀ y, ∑ᶠ x ∈ MulAction.orbit A y, f x = 0) (c : Y →₀ ℂ) (inv : ∀ (a : A) y, c (a • y) = c y) :
    c.linearCombination ℂ f = 0 := by
  classical
  refine Finset.sum_cancels_of_partition_cancels (MulAction.orbitRel A Y) fun y m => .trans ?_ (smul_eq_zero_of_right (c y) (h y))
  rw [show MulAction.orbit A y = ↑(c.support.filter (MulAction.orbitRel A Y · y)) from Set.ext fun x => by
    simpa [MulAction.orbitRel_apply] using fun ⟨a, e⟩ => by simpa [← e, inv] using m, finsum_mem_coe_finset, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x m => by obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 m).2; simp [inv]

theorem panel_mem_hyperspecial (i m) : (rationalAffineRootSL2 G D (.inl i) m).1 ∈ G.hyper D := G.hyper_eq D ▸ ⟨G.sl (C.simple i) m, G.sl_mem _ _, by simp [coe_panel_eq_affSL, affineRootSL2, Node.aff, map_sl]⟩

theorem exists_kernel {J : Subgroup (G.points K)} (hJ : ∀ k, k ∈ J ↔ k.1 ∈ G.hyper D) (u : List C.Node) : ∃ c : G.points K ⧸ J →₀ ℂ, (∀ (k : J) y, c (k • y) = c y) ∧
    ∀ {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : Chamber G D → Y) (γ : G.points K) (L : (G.points K ⧸ J →₀ ℂ) →ₗ[ℂ] Y), (∀ x : G.points K, F ↑(γ * x) = L (.single x 1)) →
      around (hop ·) ((u.map (hop ·)).prod F) γ = L c := by
  let δ (y : Chamber G D) : G.points K ⧸ J →₀ ℂ := .single (Subgroup.quotientMapOfLE (fun k h => (hJ k).2 (G.I_le_hyper D h)) y) 1
  have univ {Y : Type} [AddCommGroup Y] [Module ℂ Y] (F : Chamber G D → Y) (γ : G.points K) (L : _ →ₗ[ℂ] Y) (h : ∀ x : G.points K, F ↑(γ * x) = L (.single x 1)) :
      around (hop ·) ((u.map (hop ·)).prod F) γ = L (around (hop ·) ((u.map (hop ·)).prod δ) (1 : G.points K)) := by
    simpa using keeps_around (B := (hop ·)) (B' := (hop ·)) (f := F) (f' := δ) (fun a b => ∀ y, a (γ • y) = L (b y)) (by simp +contextual) (fun s a b p x => by
      simp only [heckeOperator_apply₂, map_sum, ← p]
      exact (Finset.sum_equiv (MulAction.toPerm γ) (fun y => by simpa using ⟨(·.smul _), fun h => by simpa using h.smul γ⁻¹⟩) fun _ _ => rfl).symm)
      (QuotientGroup.forall_mk.2 h) u (1 : G.points K)
  have inv (k : J) : (around (hop ·) ((u.map (hop ·)).prod δ) (1 : G.points K)).mapDomain (k • ·) = around (hop ·) ((u.map (hop ·)).prod δ) (1 : G.points K) := by
    have eq (y) : ((u.map (hop ·)).prod δ y).mapDomain (k • ·) = (u.map (hop ·)).prod δ (k.1 • y) := by
      clear univ
      induction u generalizing y with
      | nil => obtain ⟨y⟩ := y; exact Finsupp.mapDomain_single
      | cons s u ih =>
        simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, heckeOperator_apply₂, Finsupp.mapDomain_finsetSum, ih]
        exact Finset.sum_equiv (MulAction.toPerm k.1) (fun y => by simpa using ⟨(·.smul _), fun h => by simpa using h.smul k.1⁻¹⟩) fun _ _ => rfl
    obtain ⟨S, mem, e⟩ := exists_around (G := G) (D := D) (X := G.points K ⧸ J →₀ ℂ)
    simp only [e, Finsupp.mapDomain_finsetSum, eq]
    refine Finset.sum_equiv (MulAction.toPerm k.1) (QuotientGroup.forall_mk.2 fun y => ?_) fun _ _ => rfl
    obtain ⟨w, e⟩ := G.shift_hyper_mul D (mem_scheme y) ((hJ k).1 k.2)
    rw [mem, mem]; exact w.co.map_eq_zero_iff.symm.trans e.congr_left.symm
  exact ⟨_, fun k y => by nth_rw 1 [← inv k]; exact Finsupp.mapDomain_apply_of_injective (MulAction.injective k) .., univ⟩

theorem isForm_of_hecke {J : Subgroup (G.points K)} (hJ : ∀ k, k ∈ J ↔ k.1 ∈ G.hyper D) (fin : ∀ x : _ ⧸ J, (MulAction.orbit J x).Finite) {g} {W : G.points K → ℂ}
    (right : ∀ x, ∀ k ∈ J, W (x * k) = W x) (val : ∀ w (x : G.points K), G.InCell D (G.U K C.reg) w x → W x = shiftCharacter (residues D) g w) {ρ : Representation ℂ (G.points K) X} {ξ}
    (fixed : ∀ k ∈ J, ρ k ξ = ξ) (hecke : ∀ x : _ ⧸ J, ∑ᶠ y ∈ MulAction.orbit J x, ρ y.out ξ = (∑ᶠ y ∈ MulAction.orbit J x, W y.out) • ξ)
    {f : Chamber G D → X} (e : ∀ x : G.points K, f x = ρ x ξ) : IsForm (residues D) g (hop ·) f := by
  refine ⟨fun i => funext (QuotientGroup.forall_mk.2 fun x => (heckeOperator_apply_of_const_on_panel (c := f x) fun m _ => ?_).trans (by simp [add_smul])), fun u => ?_⟩
  · simp [e, fixed (rationalAffineRootSL2 G D (.inl i) m) ((hJ _).2 (panel_mem_hyperspecial i m))]
  obtain ⟨c, inv, univ⟩ := exists_kernel hJ u
  have out (x : G.points K) : ρ (x : _ ⧸ J).out ξ = ρ x ξ ∧ W (x : _ ⧸ J).out = W x := by obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul J x; simp [e, fixed, right]
  have out' (x : G.points K) : W (x : Chamber G D).out = W x := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul ((G.I D).subgroupOf _) x; rw [e, right _ _ ((hJ _).2 (G.I_le_hyper D k.2))]
  refine funext (QuotientGroup.forall_mk.2 fun γ => ?_)
  rw [← keeps_around (B := (hop ·)) (B' := periodic (residues D)) (f := fun y : Chamber G D => W y.out) (fun a b => ∀ w (g : G.points K), G.InCell D (G.U K C.reg) w g → a g = b w)
    (fun _ _ _ _ p r w g c => by simp [p w g c, r w g c]) (fun _ _ _ => heckeOperator_eq_periodic) (by simpa only [out'] using val) u 1 1 ⟨1, one_mem _, _, inv_mem (G.affLift_one D), by simp⟩,
    univ (W ·.out) 1 (Finsupp.linearCombination ℂ (W ·.out)) (by simp [out, out']), univ f γ (ρ γ ∘ₗ Finsupp.linearCombination ℂ (ρ ·.out ξ)) (by simp [e, out])]
  rw [Pi.smul_apply, e, ← map_smul]; refine congrArg (ρ γ) (sub_eq_zero.1 ?_)
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_sub, Finset.sum_smul, mul_smul] using eq_of_orbits (A := J) (fun y : _ ⧸ J => ρ y.out ξ - W y.out • ξ)
    (fun y => by rw [finsum_mem_sub_distrib _ _ (fin y), hecke, finsum_mem_eq_finite_toFinset_sum _ (fin y), finsum_mem_eq_finite_toFinset_sum _ (fin y), Finset.sum_smul, sub_self]) c inv

theorem inner_heckeOperator_symm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ρ : Representation ℂ (G.points K) H} (unitary : ∀ x y, ‖ρ x y‖ = ‖y‖)
    (a b : equivariant D (.id _) ρ) : inner ℂ (a.1 (1 : G.points K)) (hop s b.1 (1 : G.points K)) = inner ℂ (hop s a.1 (1 : G.points K)) (b.1 (1 : G.points K)) := by
  have := Fintype.ofFinite (O ⧸ Ideal.span {D.t})
  simp only [heckeOperator_eq_sum₂ (a := Quotient.out) s (J := O ⧸ Ideal.span {D.t}) (D := D) (by convert Function.bijective_id; exact funext Quotient.out_eq), inner_sum, sum_inner]
  congr! 1 with c
  obtain ⟨m, p, r⟩ : ∃ m, (↑(1 * rationalAffineRootSL2 G D s m) : Chamber G D) = ↑(1 * rationalAffineRootSL2 G D s (toward (c.map Quotient.out))) ∧
      (↑(1 * rationalAffineRootSL2 G D s (m * toward (c.map Quotient.out))) : Chamber G D) = ↑(1 * rationalAffineRootSL2 G D s 1) := by
    simp only [chamber_mul_panel_eq_iff_dvd]
    obtain _ | c := c
    exacts [⟨1, by simp [toward]⟩, ⟨SL2.upper c.out * SL2.weyl * SL2.upper (-c.out), by simp [toward, SL2.upper, SL2.weyl]⟩]
  simp only [one_mul, map_mul, map_one] at p r
  refine (LinearIsometry.inner_map_map ⟨ρ (rationalAffineRootSL2 G D s m), unitary _⟩ _ _).symm.trans (congrArg₂ _ ((a.2 _ _).symm.trans ?_) ((b.2 _ _).symm.trans ?_)) <;> simp [p, r]

end ArthurParameters.Satake
