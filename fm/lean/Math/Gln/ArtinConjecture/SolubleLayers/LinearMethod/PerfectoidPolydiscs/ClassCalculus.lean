import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.LocalCochainCalculus
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
variable {φ ψ : AlexanderSpanierDeRhamCochain p R} {k l : ℤ} {x : Pt p R} {r : ℝ}

theorem AlexanderSpanierDeRhamCochain.cocycle_rim (r : ℝ) (a : R) : deRhamComplex.Cocycle Z 1 (AlexanderSpanierDeRhamCochain.radialCocycle r a) :=
  ⟨zero_add (1 : ℤ) ▸ deg_D (deg_ind _), fun _ _ => reg_D (reg_step _), fun x _ => by show D (D _) ∈ _; rw [D_D]; exact zero_mem _⟩

theorem AlexanderSpanierDeRhamCochain.top_cocycle (h : 0 < r) (a : R) : deRhamComplex.Cocycle Z 2 (AlexanderSpanierDeRhamCochain.top r a) := by
  have c := cocycle_rim (Z := Z) r a
  rw [show (2 : ℤ) = 1 + (0 + (0 + 1)) from rfl]
  refine ⟨deg_mul c.deg (deg_mul (deg_fn (.inv (r / 2) a)) (deg_D (deg_fn (.X a)))), fun x hx => ?_, fun x _ => ?_⟩
  · by_cases e : x a = r
    · exact reg_mul (c.reg x hx) (reg_mul (reg_inv (by linarith)) (reg_D (reg_var a)))
    · exact reg_of_null (null_mul (rim_mem_null_of_ne e) _)
  · show D (_ * _) ∈ _
    rw [D_mul c.deg, radialCocycle, D_D, D_dlog]; simp

theorem isSoft_deRham : (deRhamComplex : Cx (Pt p R) _).IsSoft where
  d_d := AlexanderSpanierDeRhamCochain.D_D
  deg_neg _ _ := eq_bot_iff.2 fun _ h => AlexanderSpanierCochain₃.ext fun x l => (Form.deg_neg (by omega)).le (h.2 x l)
  d_deg _ _ := AlexanderSpanierDeRhamCochain.deg_D
  d_reg _ _ := AlexanderSpanierDeRhamCochain.reg_D
  d_null _ _ := AlexanderSpanierDeRhamCochain.null_D
  le _ _ := AlexanderSpanierDeRhamCochain.reg_of_null
  isOpen_reg _ _ d := isOpen_iff_mem_nhds.2 fun _ h => AlexanderSpanierCochain₃.eventually_loc d h tendsto_id fun _ => Calc.eventually_mem_analyticForms
  isOpen_null _ _ d := isOpen_iff_mem_nhds.2 fun _ h => AlexanderSpanierCochain₃.eventually_loc d h tendsto_id fun _ => Calc.null_open
  cut_deg A k _ h := zero_add k ▸ AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_ind A) h
  cut_reg _ _ _ := AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step _)
  cut_null _ _ _ := AlexanderSpanierDeRhamCochain.mul_null _
  cut_out _ _ _ h := AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.null_ind (not_frequently.1 (mt mem_closure_iff_frequently.2 h))) _
  cut_compl A a := show AlexanderSpanierDeRhamCochain.step _ * a + AlexanderSpanierDeRhamCochain.step _ * a = a by rw [← add_mul, ← map_add, Set.indicator_self_add_compl, map_one, one_mul]

attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc

set_option maxHeartbeats 800000 in
theorem isSoft_weighted {r : Pt p R → ℝ} (h : ∀ x, 0 ≤ r x) (hr : LowerSemicontinuous r) : (weighted r).IsSoft where
  d_d := isSoft_deRham.d_d
  deg_neg := isSoft_deRham.deg_neg
  d_deg := isSoft_deRham.d_deg
  d_reg := isSoft_deRham.d_reg
  isOpen_reg := isSoft_deRham.isOpen_reg
  cut_deg := isSoft_deRham.cut_deg
  cut_reg := isSoft_deRham.cut_reg
  cut_compl := isSoft_deRham.cut_compl
  d_null _ _ := AlexanderSpanierDeRhamCochain.small_D
  le _ _ := AlexanderSpanierDeRhamCochain.reg_of_small
  isOpen_null _ _ d := isOpen_iff_mem_nhds.2 fun x hx =>
      AlexanderSpanierCochain₃.eventually_loc (G := x.analyticForms ⊓ x.smallForms (r x)) (N := fun y : Pt p R => y.analyticForms ⊓ y.smallForms (r y)) (y := fun y => y) d hx tendsto_id fun a ha => by
    obtain ⟨s, -, l, b⟩ := Calc.le_of_small (h x) ha.2
    filter_upwards [Calc.eventually_mem_analyticForms ha.1, (Pt.isOpen_near _).mem_nhds b, eventually_imp_distrib_left.2 fun s0 => hr x s (l s0)] with y a b c
    exact ⟨a, Calc.small_of_le b c⟩
  cut_null A x φ a := by
    have := (AlexanderSpanierDeRhamCochain.bdd_mul_small (r := r x) (ψ := φ) (AlexanderSpanierDeRhamCochain.bdd_ind (x := x) A) a one_pos (h x)).1
    rwa [one_mul] at this
  cut_out A x a h := AlexanderSpanierDeRhamCochain.small_of_null (isSoft_deRham.cut_out A x a h)

theorem isSoft_small (h : 0 ≤ r) : (small r : Cx (Pt p R) _).IsSoft := isSoft_weighted (fun _ => h) lowerSemicontinuous_const

namespace Calc
variable {N N' : Pt p R → AddSubgroup (AlexanderSpanierDeRhamCochain p R)}

abbrev th (N : Pt p R → AddSubgroup (AlexanderSpanierDeRhamCochain p R)) : Cx (Pt p R) (AlexanderSpanierDeRhamCochain p R) := { deRhamComplex with null := N }

theorem mono (H : ∀ x ∈ Z, N x ≤ N' x) : ((th N).Closed Z k φ → (th N').Closed Z k φ) ∧ ((th N).Exact Z k φ → (th N').Exact Z k φ) :=
  have c {k φ} : (th N).Chain Z k φ → (th N').Chain Z k φ := fun ⟨d, r, K, s, c, n⟩ => ⟨d, r, K, s, c, fun x h => H x h.1 (n x h)⟩
  ⟨fun h => ⟨c h.1, fun x a => H x a (h.2 x a)⟩, fun ⟨d, b, h, n⟩ => ⟨d, b, c h, fun x a => H x a (n x a)⟩⟩

theorem map {N' : Pt p S → AddSubgroup (AlexanderSpanierDeRhamCochain p S)} (hf : IsProper f Z' Z) (H : ∀ y ∈ Z', ∀ φ ∈ N (y.comap f), AlexanderSpanierDeRhamCochain.map f φ ∈ N' y) :
    ((th N).Closed Z k φ → (th N').Closed Z' k (AlexanderSpanierDeRhamCochain.map f φ)) ∧ ((th N).Exact Z k φ → (th N').Exact Z' k (AlexanderSpanierDeRhamCochain.map f φ)) := by
  have c {k φ} : (th N).Chain Z k φ → (th N').Chain Z' k (AlexanderSpanierDeRhamCochain.map f φ) := fun ⟨d, r, K, s, c, n⟩ =>
    ⟨AlexanderSpanierDeRhamCochain.deg_map d, fun _ h => AlexanderSpanierDeRhamCochain.reg_map (r _ (hf.1 h)), _, Set.inter_subset_left, hf.2 K s c, fun x h => H x h.1 _ (n _ ⟨hf.1 h.1, fun m => h.2 ⟨h.1, m⟩⟩)⟩
  refine ⟨fun h => ⟨c h.1, fun x a => ?_⟩, fun ⟨d, b, h, n⟩ => ⟨AlexanderSpanierDeRhamCochain.deg_map d, _, c h, fun x a => ?_⟩⟩
  · show AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [AlexanderSpanierDeRhamCochain.D_map]; exact H x a _ (h.2 _ (hf.1 a))
  · show _ - AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [AlexanderSpanierDeRhamCochain.D_map, ← map_sub]; exact H x a _ (n _ (hf.1 a))

theorem sign_mem {G : AddSubgroup (AlexanderSpanierDeRhamCochain p R)} (h : φ ∈ G) (k : ℤ) : (-1 : ℂ_[p]) ^ k • φ ∈ G := by
  rcases k.even_or_odd with e | e <;> simpa [e.neg_one_zpow]

theorem mul (d : φ ∈ deRhamComplex.deg k) (r : ∀ x ∈ Z, φ ∈ deRhamComplex.reg x) (H : ∀ x ∈ Z, ∀ ψ ∈ N x, φ * ψ ∈ N' x) (HD : ∀ x ∈ Z, ∀ ψ ∈ deRhamComplex.reg x, AlexanderSpanierDeRhamCochain.D φ * ψ ∈ N' x) :
    ((th N).Closed Z l ψ → (th N').Closed Z (k + l) (φ * ψ)) ∧ ((th N).Exact Z l ψ → (th N').Exact Z (k + l) (φ * ψ)) := by
  have c (j : ℤ) {l ψ} : (th N).Chain Z l ψ → (th N').Chain Z (k + l) ((-1 : ℂ_[p]) ^ j • (φ * ψ)) := fun ⟨d', r', K, s, c, n⟩ =>
    ⟨sign_mem (AlexanderSpanierDeRhamCochain.deg_mul d d') j, fun x h => sign_mem (AlexanderSpanierDeRhamCochain.reg_mul (r x h) (r' x h)) j, K, s, c, fun x h => sign_mem (H x h.1 _ (n x h)) j⟩
  refine ⟨fun h => ⟨by simpa using c 0 h.1, fun x a => ?_⟩, fun ⟨d', b, h, n⟩ => ⟨AlexanderSpanierDeRhamCochain.deg_mul d d', _, add_sub_assoc k l 1 ▸ c k h, fun x a => ?_⟩⟩
  · show AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [AlexanderSpanierDeRhamCochain.D_mul d]; exact add_mem (HD x a _ (h.reg x a)) (sign_mem (H x a _ (h.2 x a)) k)
  · show _ - AlexanderSpanierDeRhamCochain.D _ ∈ _
    rw [map_smul, AlexanderSpanierDeRhamCochain.D_mul d, smul_add, smul_smul, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_smul, sub_add_eq_sub_sub_swap, ← mul_sub]
    exact sub_mem (H x a _ (n x a)) (sign_mem (HD x a _ (h.reg x a)) k)

theorem bdd_mul {r s : Pt p R → ℝ} (c : (small 0).Cocycle Z k φ) (H : ∀ x ∈ Z, 0 ≤ r x ∧ ∃ B > 0, φ ∈ AlexanderSpanierDeRhamCochain.bdd x B ∧ B * r x ≤ s x) :
    ((weighted r).Closed Z l ψ → (weighted s).Closed Z (k + l) (φ * ψ)) ∧ ((weighted r).Exact Z l ψ → (weighted s).Exact Z (k + l) (φ * ψ)) := by
  refine mul c.deg c.reg ?_ ?_ <;> intro x hx ψ h <;> obtain ⟨r0, B, b0, b, l⟩ := H x hx
  · exact AlexanderSpanierDeRhamCochain.small_mono (AlexanderSpanierDeRhamCochain.bdd_mul_small b h b0 r0).1 (by positivity) l
  · exact AlexanderSpanierDeRhamCochain.small_mono (AlexanderSpanierDeRhamCochain.reg_mul_small h (c.closed x hx)).2 le_rfl (le_trans (by positivity) l)

end Calc

theorem AlexanderSpanierDeRhamCochain.const_cocycle (c : ℂ_[p]) : deRhamComplex.Cocycle Z 0 (AlexanderSpanierDeRhamCochain.step fun _ => c) :=
  ⟨deg_step Set.finite_range_const, fun _ _ => reg_step _, fun _ _ => null_D_step (.of_forall fun _ => rfl)⟩
theorem AlexanderSpanierDeRhamCochain.fn_cocycle {F : CylinderFunction ℂ_[p] R} (h : ∀ x ∈ Z, x.IsAnalyticNear F) : (small 0).Cocycle Z 0 (AlexanderSpanierDeRhamCochain.fn F) :=
  ⟨deg_fn F, fun x a => reg_fn (h x a), fun x a => small_D_fn (h x a)⟩

namespace Cx
theorem Closed.map (h : deRhamComplex.Closed Z k φ) (hf : IsProper f Z' Z) : deRhamComplex.Closed Z' k (AlexanderSpanierDeRhamCochain.map f φ) := (Calc.map hf fun _ _ _ => AlexanderSpanierDeRhamCochain.null_map).1 h
theorem Exact.map (h : deRhamComplex.Exact Z k φ) (hf : IsProper f Z' Z) : deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map f φ) := (Calc.map hf fun _ _ _ => AlexanderSpanierDeRhamCochain.null_map).2 h
theorem Cocycle.map (h : deRhamComplex.Cocycle Z k φ) (hf : Set.MapsTo (Pt.comap f) Z' Z) : deRhamComplex.Cocycle Z' k (AlexanderSpanierDeRhamCochain.map f φ) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_map h.1, fun _ a => AlexanderSpanierDeRhamCochain.reg_map (h.2 _ (hf a)), fun _ a => by show AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [AlexanderSpanierDeRhamCochain.D_map]; exact AlexanderSpanierDeRhamCochain.null_map (h.3 _ (hf a))⟩
theorem Cocycle.mul (h : deRhamComplex.Cocycle Z k φ) (h' : deRhamComplex.Cocycle Z l ψ) : deRhamComplex.Cocycle Z (k + l) (φ * ψ) :=
  ⟨AlexanderSpanierDeRhamCochain.deg_mul h.1 h'.1, fun x a => AlexanderSpanierDeRhamCochain.reg_mul (h.2 x a) (h'.2 x a), fun x a => by
    show AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [AlexanderSpanierDeRhamCochain.D_mul h.1]; exact add_mem (AlexanderSpanierDeRhamCochain.null_mul (h.3 x a) _) (AlexanderSpanierDeRhamCochain.null_smul (AlexanderSpanierDeRhamCochain.mul_null _ (h'.3 x a)) _)⟩
theorem Cocycle.mul_closed (h : deRhamComplex.Cocycle Z k φ) (h' : deRhamComplex.Closed Z l ψ) : deRhamComplex.Closed Z (k + l) (φ * ψ) :=
  (Calc.mul h.1 h.2 (fun _ _ _ => AlexanderSpanierDeRhamCochain.mul_null _) fun x a _ _ => AlexanderSpanierDeRhamCochain.null_mul (h.3 x a) _).1 h'
theorem Cocycle.mul_exact (h : deRhamComplex.Cocycle Z k φ) (h' : deRhamComplex.Exact Z l ψ) : deRhamComplex.Exact Z (k + l) (φ * ψ) :=
  (Calc.mul h.1 h.2 (fun _ _ _ => AlexanderSpanierDeRhamCochain.mul_null _) fun x a _ _ => AlexanderSpanierDeRhamCochain.null_mul (h.3 x a) _).2 h'
theorem Closed.smul (h : deRhamComplex.Closed Z k φ) (c : ℂ_[p]) : deRhamComplex.Closed Z k (c • φ) := by simpa [AlexanderSpanierDeRhamCochain.step_const_mul] using (AlexanderSpanierDeRhamCochain.const_cocycle c).mul_closed h
theorem Exact.smul (h : deRhamComplex.Exact Z k φ) (c : ℂ_[p]) : deRhamComplex.Exact Z k (c • φ) := by simpa [AlexanderSpanierDeRhamCochain.step_const_mul] using (AlexanderSpanierDeRhamCochain.const_cocycle c).mul_exact h

theorem Cocycle.comm (h : deRhamComplex.Cocycle Z k φ) (h' : deRhamComplex.Cocycle Z l ψ) (hK : ∃ K ⊆ Z, IsCompact K ∧ ∀ x ∈ Z \ K, φ ∈ deRhamComplex.null x ∨ ψ ∈ deRhamComplex.null x) :
    deRhamComplex.Exact Z (k + l) (φ * ψ - (-1 : ℂ_[p]) ^ (k * l) • (ψ * φ)) := by
  have n {k l x} {φ ψ : AlexanderSpanierDeRhamCochain p R} (h : φ ∈ deRhamComplex.null x ∨ ψ ∈ deRhamComplex.null x) : AlexanderSpanierCochain₃.cup k l φ ψ ∈ deRhamComplex.null x :=
    h.elim (AlexanderSpanierCochain₃.loc_cup Calc.mul_null · (AlexanderSpanierCochain₃.loc_top _)) (AlexanderSpanierCochain₃.loc_cup Calc.null_mul (AlexanderSpanierCochain₃.loc_top _))
  obtain ⟨K, s, c, H⟩ := hK
  refine ⟨sub_mem (AlexanderSpanierDeRhamCochain.deg_mul h.1 h'.1) (AlexanderSpanierDeRhamCochain.deg_smul (add_comm l k ▸ AlexanderSpanierDeRhamCochain.deg_mul h'.1 h.1) _), AlexanderSpanierCochain₃.cup k l φ ψ,
    ⟨AlexanderSpanierCochain₃.deg_cup h.1 h'.1, fun x a => AlexanderSpanierCochain₃.loc_cup Calc.isSignStableMul_analyticForms (h.2 x a) (h'.2 x a), K, s, c, fun x a => n (H x a)⟩, fun x a => ?_⟩
  show _ - AlexanderSpanierCochain₃.tot _ ∈ _
  rw [AlexanderSpanierCochain₃.Hom.tot_cup h.1.2 h'.1.2, sub_sub_cancel]
  exact add_mem (n (.inl (h.3 x a))) (AlexanderSpanierDeRhamCochain.null_smul (n (.inr (h'.3 x a))) _)

theorem Closed.toWeighted (h : deRhamComplex.Closed Z k φ) (r : Pt p R → ℝ) : (weighted r).Closed Z k φ := (Calc.mono fun _ _ _ => AlexanderSpanierDeRhamCochain.small_of_null).1 h
theorem Exact.toWeighted (h : deRhamComplex.Exact Z k φ) (r : Pt p R → ℝ) : (weighted r).Exact Z k φ := (Calc.mono fun _ _ _ => AlexanderSpanierDeRhamCochain.small_of_null).2 h
theorem Cocycle.toWeighted (h : deRhamComplex.Cocycle Z k φ) (r : Pt p R → ℝ) : (weighted r).Cocycle Z k φ := ⟨h.1, h.2, fun x a => AlexanderSpanierDeRhamCochain.small_of_null (h.3 x a)⟩

section
variable {r s : Pt p R → ℝ}
theorem Closed.closed_weighted_mono (h : (weighted r).Closed Z k φ) (H : ∀ x ∈ Z, 0 ≤ r x ∧ r x ≤ s x) : (weighted s).Closed Z k φ :=
  (Calc.mono fun x a _ h => AlexanderSpanierDeRhamCochain.small_mono h (H x a).1 (H x a).2).1 h
theorem Exact.exact_weighted_mono (h : (weighted r).Exact Z k φ) (H : ∀ x ∈ Z, 0 ≤ r x ∧ r x ≤ s x) : (weighted s).Exact Z k φ :=
  (Calc.mono fun x a _ h => AlexanderSpanierDeRhamCochain.small_mono h (H x a).1 (H x a).2).2 h
theorem Closed.closed_weighted_map (h : (weighted r).Closed Z k φ) (hf : IsProper f Z' Z) : (weighted fun y => r (y.comap f)).Closed Z' k (AlexanderSpanierDeRhamCochain.map f φ) :=
  (Calc.map (N := (weighted r).null) hf fun _ _ _ => AlexanderSpanierDeRhamCochain.small_map).1 h
theorem Exact.exact_weighted_map (h : (weighted r).Exact Z k φ) (hf : IsProper f Z' Z) : (weighted fun y => r (y.comap f)).Exact Z' k (AlexanderSpanierDeRhamCochain.map f φ) :=
  (Calc.map (N := (weighted r).null) hf fun _ _ _ => AlexanderSpanierDeRhamCochain.small_map).2 h
theorem Closed.weighted_smul (h : (weighted r).Closed Z k φ) {c : ℂ_[p]} (c0 : c ≠ 0) (H : ∀ x ∈ Z, 0 ≤ r x ∧ ‖c‖ * r x ≤ s x) : (weighted s).Closed Z k (c • φ) := by
  simpa [AlexanderSpanierDeRhamCochain.step_const_mul] using (Calc.bdd_mul ((AlexanderSpanierDeRhamCochain.const_cocycle c).toWeighted _) fun x a => ⟨(H x a).1, ‖c‖, by simpa, AlexanderSpanierDeRhamCochain.bdd_step (by simp), (H x a).2⟩).1 h
theorem Exact.weighted_smul (h : (weighted r).Exact Z k φ) {c : ℂ_[p]} (c0 : c ≠ 0) (H : ∀ x ∈ Z, 0 ≤ r x ∧ ‖c‖ * r x ≤ s x) : (weighted s).Exact Z k (c • φ) := by
  simpa [AlexanderSpanierDeRhamCochain.step_const_mul] using (Calc.bdd_mul ((AlexanderSpanierDeRhamCochain.const_cocycle c).toWeighted _) fun x a => ⟨(H x a).1, ‖c‖, by simpa, AlexanderSpanierDeRhamCochain.bdd_step (by simp), (H x a).2⟩).2 h
end
theorem Cocycle.mul_closed₀ (h : (small 0).Cocycle Z k φ) (h' : (small 0).Closed Z l ψ) : (small 0).Closed Z (k + l) (φ * ψ) :=
  (Calc.mul h.1 h.2 (fun x a _ n => (AlexanderSpanierDeRhamCochain.reg_mul_small (h.2 x a) n).1) fun x a _ r => (AlexanderSpanierDeRhamCochain.reg_mul_small r (h.3 x a)).2).1 h'
theorem Cocycle.mul_exact₀ (h : (small 0).Cocycle Z k φ) (h' : (small 0).Exact Z l ψ) : (small 0).Exact Z (k + l) (φ * ψ) :=
  (Calc.mul h.1 h.2 (fun x a _ n => (AlexanderSpanierDeRhamCochain.reg_mul_small (h.2 x a) n).1) fun x a _ r => (AlexanderSpanierDeRhamCochain.reg_mul_small r (h.3 x a)).2).2 h'
end Cx

theorem Calc.exact_point (G : Pt p R → AddSubgroup (Form ℂ_[p] R)) (h : (th fun x => AlexanderSpanierCochain₃.loc x (G x)).Closed {x} k φ) :
    (th fun x => AlexanderSpanierCochain₃.loc x (G x)).Exact {x} k (φ - AlexanderSpanierDeRhamCochain.form (φ.val x [])) :=
  ⟨sub_mem h.deg (AlexanderSpanierDeRhamCochain.deg_form (AlexanderSpanierCochain₃.Hom.nil h.deg.2 x)), AlexanderSpanierCochain₃.cone x φ,
    ⟨AlexanderSpanierCochain₃.deg_cone h.deg x, forall_eq.2 (AlexanderSpanierCochain₃.loc_cone (h.reg x rfl)), _, le_rfl, isCompact_singleton, fun _ h => (h.2 h.1).elim⟩,
    forall_eq.2 (by show _ - AlexanderSpanierDeRhamCochain.D _ ∈ _; rw [← AlexanderSpanierDeRhamCochain.cone_D]; exact AlexanderSpanierCochain₃.loc_cone (h.closed x rfl))⟩

theorem AlexanderSpanierDeRhamCochain.exact_point (h : deRhamComplex.Closed {x} k φ) : deRhamComplex.Exact {x} k (φ - AlexanderSpanierDeRhamCochain.form (φ.val x [])) := Calc.exact_point _ h

end ArtinSoluble.L.BerkovichSpaces
