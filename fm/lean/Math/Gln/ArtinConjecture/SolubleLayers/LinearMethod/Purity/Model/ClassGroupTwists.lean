import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C]
  [IsUltrametricDist C] [CompleteSpace C] {D : Setting p} {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p} {O : Fam.Coef p} {ι : O.WW →+* C}
  {L : LimitField p} {M : Subgroup (𝔾 p)} {S F : Set (Place p)} {χ χ' ψ : 𝔾 p → Cˣ} {b : Bool} {χ₀ ψ₀ : Chars (Cl L.toSubgroup S) C}

namespace ClassGroupTwists
open IsUltrametricDist

theorem norm_eq {x : C} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by simpa [h.le] using norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by simpa using h.ne)

variable (C) in
def near {r : ℝ} (pos : 0 < r) (le : r ≤ 1) : OpenSubgroup Cˣ where
  carrier := {x | ‖x.1 - 1‖ < r}
  one_mem' := by simpa
  mul_mem' {a b} (x : _ < r) (y : _ < r) := by
    rw [Set.mem_setOf, show (a * b).1 - 1 = a * (b - 1) + (a - 1) by push_cast; ring]
    exact (norm_add_le_max ..).trans_lt (max_lt (by rwa [norm_mul, norm_eq (x.trans_le le), one_mul]) x)
  inv_mem' {a} (x : _ < r) := show ‖a⁻¹.1 - 1‖ < r by
    rwa [show a⁻¹.1 - 1 = (1 - a.1) / a by simp [sub_div], norm_div, norm_eq (x.trans_le le), div_one, norm_sub_rev]
  isOpen' := isOpen_lt (f := fun x : Cˣ => ‖x.1 - 1‖) (by fun_prop) continuous_const

theorem descend (χ : L.toSubgroup →ₜ* Cˣ) (sm : ∀ g, ‖(χ g).1 - 1‖ < 1) (u : ∀ w ∉ S, ∀ g : L.toSubgroup, g.1 ∈ w.I → χ g = 1) :
    ∃ F : Chars (Cl L.toSubgroup S) C, ∀ g, χ g = F (toCl _ S g) := by
  let A := χ.toMonoidHom.range
  obtain ⟨r, r1, rp, le⟩ : ∃ r < 1, ‖(p : C)‖ ≤ r ∧ ∀ a : A, ‖a.1.1 - 1‖ ≤ r := by
    obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (f := fun g => ‖(χ g).1 - 1‖) (by fun_prop)
    refine ⟨_, max_lt ?_ (sm g), le_max_left _ _, ?_⟩
    · rw [← map_natCast (algebraMap ℂ_[p] _), norm_algebraMap']; exact Z.WittSubring.norm_p
    · rintro ⟨_, x, rfl⟩; exact le_max_of_le_right (m (Set.mem_univ x))
  have pw : ∀ (n : ℕ) (a : A), ‖(a ^ p ^ n).1.1 - 1‖ ≤ r ^ n := fun n a => by
    induction n with
    | zero => exact (le _).trans (by simpa using r1.le)
    | succ n ih =>
      rw [pow_succ, pow_mul, pow_succ']
      generalize a ^ p ^ n = b at ih
      push_cast; rw [← geom_sum_mul]
      refine norm_mul_le_of_le ?_ ih
      simpa using (norm_add_le_max _ _).trans (max_le (norm_sum_le_of_forall_le_of_nonneg (s := .range p) ((norm_nonneg _).trans rp) fun i _ => le (b ^ i)) rp)
  obtain ⟨F, e⟩ := Cl.exists_lift (S := S) (A := A) (fun a n => by
    have pos : 0 < ‖a.1.1 - 1‖ := by simpa [sub_eq_zero] using n
    exact ⟨(near C pos ((le a).trans r1.le)).comap A.subtype continuous_subtype_val, lt_irrefl ‖a.1.1 - 1‖,
      (exists_pow_lt_of_lt_one pos r1).imp fun n l b => (pw n b).trans_lt l⟩)
    ⟨χ.toMonoidHom.rangeRestrict, χ.continuous.subtype_mk _⟩ fun w n g m => Subtype.ext (u w n g m)
  exact ⟨.comp ⟨A.subtype, continuous_subtype_val⟩ F, fun g => congrArg Subtype.val (e g).symm⟩

variable (le : L ≤ D.K)

theorem cp_res_br_eq_sign (g : L.toSubgroup) : Blk.cp p C (Fam.Ch.res (Fam.br D b) le g) = ((cond b (D.ω g) 1 : ℤˣ) : ℤ) := by
  change Blk.cp p C (Fam.br D b ⟨g, le g.2⟩) = _
  cases b <;> simp [Fam.branchCharacter_true]

variable (C b) in
def brC : L.toSubgroup →ₜ* Cˣ := .comp ⟨Units.map (Blk.cp p C).toMonoidHom, .units_map _ (Blk.isHom_scalarMap p C).cont⟩ (Fam.Ch.res (Fam.br D b) le)

theorem coe_branchCharacter (g : L.toSubgroup) : (brC C b le g : C) = ((cond b (D.ω g) 1 : ℤˣ) : ℤ) := cp_res_br_eq_sign le g

include le in
theorem not_both (h : IsTwistOnBranch D χ false χ₀) (k : IsTwistOnBranch D χ true ψ₀) : False := by
  have := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  refine Bool.noConfusion (k.branch fun a m => D.mem_Kω.2 ⟨le m, (Int.units_eq_one_or _).resolve_right fun q => ?_⟩)
  obtain ⟨n, e⟩ := Cl.exists_pow_mem ((near C (r := min ‖(-1 - 1 : C)‖ 1) (by norm_num) (min_le_right ..)).comap (χ₀ / ψ₀).toMonoidHom (χ₀ / ψ₀).continuous)
  have e : ‖((χ₀ / ψ₀) (toCl L.toSubgroup S ⟨a, m⟩ ^ p ^ n)).1 - 1‖ < _ := e _
  have v : ((χ₀ / ψ₀) (toCl L.toSubgroup S ⟨a, m⟩)).1 = -1 :=
    (Units.val_div_eq_div_val (χ₀ _) (ψ₀ _)).trans (div_eq_of_eq_mul (Units.ne_zero _) (by simpa [q] using (h.eq ⟨a, m⟩).symm.trans (k.eq ⟨a, m⟩)))
  rw [map_pow, Units.val_pow_eq_pow_val, v, ((Fact.out : p.Prime).odd_of_ne_two D.B.odd).pow.neg_one_pow] at e
  exact e.not_ge (min_le_left ..)

end ClassGroupTwists

theorem IsTwistOnBranch.unique (le : L ≤ D.K) {b'} (h : IsTwistOnBranch D χ b χ₀) (k : IsTwistOnBranch D χ b' ψ₀) : b = b' ∧ χ₀ = ψ₀ := by
  obtain rfl : b = b' := by cases b <;> cases b'; exacts [rfl, (ClassGroupTwists.not_both le h k).elim, (ClassGroupTwists.not_both le k h).elim, rfl]
  exact ⟨rfl, Chars.ext_val ((toCl_surjective _ _).forall.2 fun g =>
    mul_left_cancel₀ ((ClassGroupTwists.coe_branchCharacter le g).symm.trans_ne (Units.ne_zero _)) ((h.eq g).symm.trans (k.eq g)))⟩

theorem exists_cl (h : IsChar L.toSubgroup χ) (co : ContinuousOn χ L.toSubgroup) (sm : ∀ g ∈ L, ‖(χ g : C) - 1‖ < 1)
    (u : ∀ w ∉ S, ∀ g ∈ w.I, g ∈ L → χ g = 1) : ∃ χ₀ : Chars (Cl L.toSubgroup S) C, ∀ g : L.toSubgroup, χ g = χ₀ (toCl _ S g) :=
  ClassGroupTwists.descend ⟨.mk' (fun g : L.toSubgroup => χ g.1) fun a b => h a a.2 b b.2, co.restrict⟩ (fun g => sm g g.2) fun w n g m => u w n g m g.2

theorem exists_cl_hom {κ : Type} {y : 𝔾 p → κ → ℤ_[p]} (h : IsHom L.toSubgroup S y) :
    ∃ π : Cl L.toSubgroup S →ₜ* Multiplicative (κ → ℤ_[p]), ∀ g : L.toSubgroup, .ofAdd (y g) = π (toCl _ S g) := by
  refine (Cl.exists_lift (S := S) (A := Multiplicative (κ → ℤ_[p])) (fun a n => ?_)
    (⟨.mk' (fun g : L.toSubgroup => Multiplicative.ofAdd (y g.1)) fun a b => h.add a a.2 b b.2, h.cont.restrict⟩ : L.toSubgroup →ₜ* _) fun w n g m => h.unr w n g m g.2).imp fun _ e g => (e g).symm
  obtain ⟨i, n : a.toAdd i ≠ 0⟩ := Function.ne_iff.1 n
  have pos := norm_pos_iff.2 n
  let U := (IsUltrametricDist.ball_openAddSubgroup ℤ_[p] pos).comap (Pi.evalAddMonoidHom (fun _ : κ => ℤ_[p]) i) (continuous_apply i)
  refine ⟨⟨U.toAddSubgroup.toSubgroup, U.isOpen⟩, fun m => lt_irrefl ‖a.toAdd i‖ (mem_ball_zero_iff.1 m), (PadicInt.exists_pow_neg_lt p pos).imp fun k l x => ?_⟩
  exact mem_ball_zero_iff.2 (((PadicInt.norm_le_pow_iff_mem_span_pow (p ^ k • x.toAdd i) k).2 (by simp [Ideal.mem_span_singleton])).trans_lt l)

theorem exists_cl_toral (B : Base p) (h : Toral L.toSubgroup S F ψ) : ∃ ψ₀ : Chars (Cl L.toSubgroup S) C,
    (∀ g : L.toSubgroup, ψ g = ψ₀ (toCl _ S g)) ∧ ∀ v : B.PrimesAboveP L, B.place v.emb ∈ F → ψ₀.comp (Multivectors.localToClassGroup B L S v) = 1 := by
  obtain ⟨_, _, y, θ, h, t, rfl⟩ := h
  obtain ⟨π, e⟩ := exists_cl_hom h
  refine ⟨θ.comp π, fun g => congrArg θ (e g), fun v m => ContinuousMonoidHom.ext fun u => ?_⟩
  change θ (π (B.comp v.emb (toCl _ S) u)) = 1
  rw [B.comp_apply, ← e, t _ m (B.loc L v.emb (art _ u)) (B.mem_D.2 ⟨_, rfl⟩) (Subtype.prop _)]; exact map_one θ

theorem IsTwistOnBranch.mul (h : IsTwistOnBranch D χ b χ₀) (k : ∀ g : L.toSubgroup, ψ g = ψ₀ (toCl _ S g)) : IsTwistOnBranch D (χ * ψ) b (χ₀ * ψ₀) :=
  ⟨h.1, fun g => by simp [h.eq, k, mul_assoc]⟩

namespace Point
variable (P : Point V 𝔏 ι)

theorem exists_field (h : P.Ok M) : ∃ L : LimitField p, L.toSubgroup = M := ⟨⟨M, P.isOpen h⟩, rfl⟩

theorem exists_is (h : P.Twist L.toSubgroup S χ) : ∃ (b : _) (χ₀ : Chars (Cl L.toSubgroup S) C), IsTwistOnBranch D χ b χ₀ := by
  by_cases sm : ∀ g ∈ L, ‖(χ g : C) - 1‖ < 1
  · exact ⟨false, (exists_cl h.isChar h.cont sm h.unr).imp fun _ e => ⟨fun _ => rfl, by simp [e]⟩⟩
  simp only [not_forall] at sm
  obtain ⟨a, m, n⟩ := sm
  have le := P.le h.ok
  replace sm (g) (m : g ∈ L) (e : D.ω g = 1) := h.small g m (P.Kω_eq ▸ D.mem_Kω.2 ⟨le m, e⟩)
  have ha := (Int.units_eq_one_or _).resolve_left (mt (sm a m) n)
  obtain ⟨ψ, e⟩ : ∃ ψ : L.toSubgroup →ₜ* Cˣ, ∀ g, (ψ g : C) = (D.ω g : ℤ) * χ g :=
    ⟨ClassGroupTwists.brC C true le * ⟨.mk' (fun g : L.toSubgroup => χ g.1) fun a b => h.isChar a a.2 b b.2, h.cont.restrict⟩, fun g => congrArg (· * (χ g : C)) (ClassGroupTwists.coe_branchCharacter (b := true) le g)⟩
  have one (g : L.toSubgroup) (q : D.ω g = 1) : ‖(ψ g).1 - 1‖ < 1 := by simpa [e, q] using sm g g.2 q
  have neg : ‖(ψ ⟨a, m⟩).1 - 1‖ < 1 := by
    have := sm _ (mul_mem m m) (by simp [ha])
    rw [h.isChar a m a m, Units.val_mul, mul_self_sub_one, norm_mul] at this
    rw [norm_sub_rev]; simpa [e, ha, add_comm] using (le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 n)).trans_lt this
  obtain ⟨χ₀, k⟩ := ClassGroupTwists.descend (S := S) ψ (fun g => (Int.units_eq_one_or _).elim (one g) fun q =>
    ((ClassGroupTwists.near C one_pos le_rfl).toSubgroup.mul_mem_cancel_right (y := ψ g) neg).1 (by
      have := one (g * ⟨a, m⟩) (by simp [q, ha]); rwa [map_mul] at this))
    fun w n g i => Units.ext (by simp [e, h.unr w n g i g.2, (D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram w ⟨i, D.K_le_F (le g.2)⟩))).2])
  exact ⟨true, χ₀, fun l => (n (sm a m (D.mem_Kω.1 (l m)).2)).elim, fun g => by rcases Int.units_eq_one_or (D.ω g) with q | q <;> simp [← k, e, q]⟩

theorem mv_wide (h : P.Twist L.toSubgroup S χ) (b) : Multivectors.Wide D.B D.pR (Fam.Ch.res (Fam.br D b) (P.le h.ok)) S :=
  { P.wide h.ok h.level (P.S₀_eq.ge.trans h.sub) h.wide with unr := fun w n _ m => Fam.br_unramifiedOutside D b S w n _ m }

theorem isBlk_blk (h : P.Ok L.toSubgroup) (k : IsTwistOnBranch D χ b χ₀) : P.c.IsBlk χ (P.blk h b χ₀) := by
  obtain ⟨ψ, e⟩ : ∃ ψ : L.toSubgroup →ₜ* Cˣ, ∀ g, ψ g = χ g :=
    ⟨ClassGroupTwists.brC C b (P.le h) * χ₀.comp (toCl _ S), fun g => Units.ext (by rw [k.eq, ← ClassGroupTwists.coe_branchCharacter (P.le h)]; rfl)⟩
  refine ⟨P.le h, fun a x b y => by simpa only [e, Subgroup.coe_mul] using map_mul ψ ⟨a, x⟩ ⟨b, y⟩, continuousOn_iff_continuous_restrict.2 (ψ.continuous.congr e), fun v i w => Units.ext ?_⟩
  rw [← ((P.isBlk h).eq v i w).trans (mul_one _), Units.val_mul, show (χ (D.B.dec v.emb (Blk.gal w.1)) : C) = _ from k.eq (D.B.loc L v.emb (Blk.weilToGalois w)),
    ← ClassGroupTwists.cp_res_br_eq_sign (P.le h)]
  simp [Multivectors.base, Base.comp, Blk.onUnits_recip]
  ring

theorem z_eq (h : P.Ok L.toSubgroup) (k : IsTwistOnBranch D χ b χ₀) : P.z L.toSubgroup S χ = P.form h b χ₀ := by
  refine Classical.epsilon_spec (p := fun f => ∀ N : LimitField p, N.toSubgroup = L → ∀ h b (χ₀ : Chars (Cl N.toSubgroup S) C), IsTwistOnBranch D χ b χ₀ → f = P.form h b χ₀)
    ⟨P.form h b χ₀, fun N e _ _ _ l => ?_⟩ L rfl h b χ₀ k
  obtain rfl := OpenSubgroup.toSubgroup_injective e
  obtain ⟨rfl, rfl⟩ := k.unique (P.le h) l
  rfl

theorem z_congr (h : ∀ g ∈ M, χ g = χ' g) : P.z M S χ = P.z M S χ' := by
  refine congrArg Classical.epsilon (funext fun f => propext (forall₂_congr fun L e => forall₃_congr fun _ b χ₀ => imp_congr_left ?_))
  constructor <;> exact fun k => ⟨k.1, fun g => by rw [← k.eq, h g (e.le g.2)]⟩

theorem isForm (h : P.Twist M S χ) : P.E.pre.IsForm M χ (P.z M S χ) := by
  obtain ⟨L, rfl⟩ := P.exists_field h.ok
  obtain ⟨b, χ₀, k⟩ := P.exists_is h
  have := P.isOver h.ok
  have := Fact.mk h.level
  rw [P.z_eq h.ok k]; unfold form; split_ifs
  · exact P.E.isForm (P.isBlk_blk h.ok k) (((P.mv h.ok b).analytic S (P.mv_wide h b)).alt _ _)
  · exact P.E.isForm (P.isBlk_blk h.ok k) (z := 0) fun _ _ _ _ _ _ _ => rfl

end Point
end ArtinSoluble.L.Purity₂.Mod
