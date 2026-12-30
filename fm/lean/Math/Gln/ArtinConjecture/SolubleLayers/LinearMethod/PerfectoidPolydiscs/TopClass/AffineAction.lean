import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.PerfectoidPolydiscs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.NewtonDominantTerm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
namespace Top
open Loc
variable {ι κ ν X Y V : Type} [Fintype ι] [Fintype κ] [Fintype ν] {D : Disc p ι X} {E : Disc p κ Y} {r : ℝ} {c c' : ℂ_[p]}

theorem pull_comp [Nonempty Y] [Nonempty V] {F : Disc p ν V} {u v} (hu : D.IsMor E ⊤ u) (hv : E.IsMor F ⊤ v) :
    (Hol.pull D E u).comp (Hol.pull E F v) = Hol.pull D F fun x => v (u x) :=
  AlgHom.ext fun _ => Hol.ext fun _ => ((Hol.ev_pull hu _ _).trans (Hol.ev_pull hv _ _)).trans (Hol.ev_pull (hv.comp hu) _ _).symm

theorem pull_id [Nonempty X] : Hol.pull D D (fun x => x) = .id _ _ := AlgHom.ext fun _ => Hol.ext fun _ => Hol.ev_pull Disc.isMor_id _ _

theorem proper_pull [Nonempty X] [Nonempty Y] {u v} (hu : D.IsMor E ⊤ u) (hv : E.IsMor D ⊤ v) (e : ∀ x, v (u x) = x) :
    IsProper (Hol.pull D E u) (spec D) (spec E) := by
  refine ⟨Hol.mapsTo_pull hu, fun V le c => ?_⟩
  convert (c.image (Pt.continuous_comap (Hol.pull E D v))).inter_right (c.isClosed.preimage (Pt.continuous_comap (Hol.pull D E u))) using 1
  exact Set.ext fun x => and_congr_left fun m => ⟨fun _ => ⟨_, m, by simp [Pt.comap_comap, pull_comp hu hv, e, pull_id]⟩,
    fun m => ((Hol.mapsTo_pull hv).mono_left le).image_subset m⟩

theorem proper_above {V W} (h : IsProper f Z' Z) (le : V ⊆ Z) (e : W = above f Z' V) : IsProper f W V :=
  e ▸ ⟨fun _ => And.right, fun K a => by simpa only [above, inter_assoc, ← preimage_inter, inter_eq_right.2 a] using h.2 K (a.trans le)⟩

section
variable [Nonempty X] {w : X → X}
variable (D) in
abbrev Deg (w : X → X) (c : ℂ_[p]) : Prop := deRhamComplex.Exact (spec D) (2 * Fintype.card ι) (AlexanderSpanierDeRhamCochain.map (Hol.pull D D w) (AlexanderSpanierDeRhamCochain.topOf D) - c • AlexanderSpanierDeRhamCochain.topOf D)

theorem Deg.unique (h : Deg D w c) (h' : Deg D w c') : c = c' := by_contra fun ne => not_exact D (by
  simpa only [sub_sub_sub_cancel_left, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 ne)] using (h'.sub h).smul (c - c')⁻¹)

theorem exists_deg {G : Type} [Group G] (a : G → X → X) (mor : ∀ g, D.IsMor D ⊤ (a g)) (one : ∀ x, a 1 x = x) (mul : ∀ g h x, a (g * h) x = a g (a h x)) :
    ∃ χ : G →* ℂ_[p], ∀ g, Deg D (a g) (χ g) := by
  have pr (g) := proper_pull (mor g) (mor g⁻¹) (by simp [← mul, one])
  choose χ h using fun g => span D ((closed D).map (pr g))
  refine ⟨⟨⟨χ, Deg.unique (h 1) (by simpa [Deg, funext one, pull_id] using Cx.Exact.zero)⟩, fun g k => Deg.unique (h _) ?_⟩, h⟩
  simpa [AlexanderSpanierDeRhamCochain.map_map, pull_comp (mor _) (mor _), ← mul, smul_sub, smul_smul] using ((h g).map (pr k)).add ((h k).smul (χ g))

theorem Deg.family [Nonempty Y] {m m' : Y × X → X} {y} (h : Deg D (fun x => m (y, x)) c) (hm : (E.prod D).IsMor D ⊤ m) (hm' : (E.prod D).IsMor D ⊤ m')
    (inv : ∀ z, m' (z.1, m z) = z.2) (hr : r ∈ Ioo 0 1) (hy : E.rad y ≤ r) :
    deRhamComplex.Exact (above (Hol.pull _ E Prod.fst) (spec (E.prod D)) (ball E r)) (2 * Fintype.card ι)
      (AlexanderSpanierDeRhamCochain.map (Hol.pull _ D m) (AlexanderSpanierDeRhamCochain.topOf D) - c • AlexanderSpanierDeRhamCochain.map (Hol.pull _ D Prod.snd) (AlexanderSpanierDeRhamCochain.topOf D)) := by
  set W := above (Hol.pull _ E Prod.fst) (spec (E.prod D)) (ball E r)
  have iso := isIso_prod E D
  have fst : (E.prod D).IsMor E ⊤ Prod.fst := Disc.isMor_fst
  have le : times (ball E r) (spec D) ⊆ times (spec E) (spec D) := fun _ m => ⟨BerkovichPoints.mem_spec.2 ⟨r, hr, m.1⟩, m.2⟩
  have e : W = above (Algebra.TensorProduct.productMap (Hol.pull _ E Prod.fst) (Hol.pull _ D Prod.snd)) (spec _) (times (ball E r) (spec D)) :=
    Set.ext fun x => and_congr_right fun m => by simp [times, Pt.comap_comap, Hol.mapsTo_pull Disc.isMor_snd m]
  have b := bij_top D (fun _ _ => ⟨_, subset_rfl, isCompact_ball E hr.2, self_mem_nhdsWithin⟩)
    ⟨proper_above iso.1 le e, e ▸ iso.bij.subset_right le, fun x m => iso.dense x m.1⟩ 0
  rw [zero_add] at b
  have Φ := fst.prod hm
  obtain ⟨φ, cl, q⟩ := b.3 _ ((b.1 1 (closed_of (A := univ) one_cocycle (by simpa using isCompact_ball E hr.2) (by simp))).map
    (proper_above (V := W) (W := W) (proper_pull Φ (fst.prod hm') fun z => Prod.ext rfl (inv z)) inter_subset_left
      (Set.ext fun x => and_congr_right fun m => by simp [W, above, Pt.comap_comap, pull_comp Φ fst, Hol.mapsTo_pull Φ m])))
  obtain ⟨d, z⟩ := ball_const E hr cl
  have q := q.add ((b.2 _ (isSoft_deRham.closed z)).2 z)
  simp only [map_one, one_mul, map_sub, sub_mul, map_smul, smul_mul_assoc, sub_add_sub_cancel, AlexanderSpanierDeRhamCochain.map_map, pull_comp Φ Disc.isMor_snd] at q
  have cy : D.IsMor E ⊤ fun _ => y := fun i a => Disc.const_mem (c := E.T y i a) (Subring.mem_top _)
  have j : D.IsMor (E.prod D) ⊤ (y, ·) := cy.prod Disc.isMor_id
  have := q.map (proper_above (V := W) (proper_pull j Disc.isMor_snd fun _ => rfl) inter_subset_left (left_eq_inter.2 fun x m => ⟨Hol.mapsTo_pull j m, fun a B l => by
    rw [Pt.comap_comap, pull_comp j fst, Pt.comap_apply, show Hol.pull D E (fun _ => y) a = algebraMap _ _ (Hol.ev E y a) from
      Hol.ext fun _ => by simp [Hol.ev_pull cy], x.const]
    exact l y hy⟩))
  rw [map_sub, map_smul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, pull_comp j hm, pull_comp j Disc.isMor_snd, pull_id, AlexanderSpanierDeRhamCochain.map_id] at this
  rwa [h.unique this]

theorem topOf_unit (D : Disc p Unit X) : AlexanderSpanierDeRhamCochain.topOf D = AlexanderSpanierDeRhamCochain.top (1 / 2) (Hol.coord D () 1) := by simp [AlexanderSpanierDeRhamCochain.topOf, AlexanderSpanierDeRhamCochain.prod]

theorem deg_of_near {D : Disc p Unit X} (pr : IsProper (Hol.pull D D w) (spec D) (spec D)) (hr : r ∈ Ioo 0 1) {m n : ℕ} (m0 : m ≠ 0) (n0 : n ≠ 0)
    (same : ∀ x ∈ spec D, x (Hol.pull D D w (Hol.coord D () 1)) = x (Hol.coord D () 1) ^ n)
    (H : ∀ x ∈ spec D, x (Hol.coord D () 1) = r → x (Hol.pull D D w (Hol.coord D () 1) ^ m - c • Hol.coord D () 1 ^ (m * n)) <
      x (Hol.pull D D w (Hol.coord D () 1) ^ m)) : Deg D w n := by
  have rad {r} (hr : r ∈ Ioo 0 1) : deRhamComplex.Exact (spec D) 2 (AlexanderSpanierDeRhamCochain.top r (Hol.coord D () 1) - AlexanderSpanierDeRhamCochain.topOf D) := by simpa [AlexanderSpanierDeRhamCochain.prod] using radius D fun _ => hr
  have e := top_near (Z := spec D) (a := Hol.pull D D w (Hol.coord D () 1)) (b := Hol.coord D () 1) (pow_pos hr.1 n) hr.1 (fun x m => by
    rw [same x m]; simp only [cmp, cmpUsing, pow_lt_pow_iff_left₀ (x.nonneg _) hr.1.le n0, pow_lt_pow_iff_left₀ hr.1.le (x.nonneg _) n0]) H
  have e := (exact_ball D e hr fun _ m _ => le_of_eq m).smul (m : ℂ_[p])⁻¹
  rw [Nat.cast_mul, mul_smul, ← smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)] at e
  have e := (e.add ((rad hr).smul n)).sub ((rad (r := r ^ n) ⟨pow_pos hr.1 n, pow_lt_one₀ hr.1.le hr.2 n0⟩).map pr)
  rw [smul_sub, sub_add_sub_cancel, map_sub, AlexanderSpanierDeRhamCochain.map_top, sub_sub_sub_cancel_left] at e
  exact e
end

variable (𝔈 : Curve p)
theorem mor_smul (a : Q2 p) : 𝔈.D.IsMor 𝔈.D ⊤ (a • ·) := (𝔈.smul_mor a).mono le_top

theorem deg_unit {a : Q2 p} (h : ‖a‖ = 1) : Deg 𝔈.D (a • ·) (1 : ℕ) := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (h ▸ one_ne_zero)
  have le {a : Q2 p} (h : ‖a‖ = 1) {x} (m : x ∈ spec 𝔈.D) : x (Hol.pull _ _ (a • ·) (Hol.coord 𝔈.D () 1)) ≤ x (Hol.coord _ () 1) := by
    refine le_of_not_gt fun l => ?_
    obtain ⟨ρ, u, v⟩ := exists_between l; have pos := (x.nonneg _).trans_lt u
    refine v.not_ge (BerkovichPoints.mem_ball ⟨pos, v.trans (BerkovichPoints.coord_lt (Hol.mapsTo_pull (mor_smul 𝔈 a) m) ())⟩ m (fun _ => u.le) _ _ fun y l => ?_)
    rw [Hol.ev_pull (mor_smul 𝔈 a), BerkovichPoints.ev_coord]; exact (BerkovichPoints.rad_le pos.le).1 ((𝔈.rad_smul a y h.le).trans l) ()
  obtain ⟨ρ, hρ, e, c, e0, c0, B, lt, dom⟩ := DeterminantResidueClass.Tr.exists_dominant 𝔈 true le_rfl one_pos
  obtain ⟨j, m, q⟩ := e.2
  have pw : Hol.coord 𝔈.D () 1 ^ m = Hol.coord 𝔈.D () e ^ p ^ j := Hol.ext fun x => by
    simp only [map_pow, BerkovichPoints.ev_coord, ← AddChar.map_nsmul_eq_pow]; exact congrArg _ (Subtype.ext (show (m : ℚ) * 1 = (p ^ j : ℕ) * e.1 by simp [← q, mul_comm]))
  refine deg_of_near (c := e2 true a ^ p ^ j) (m := m) (proper_pull (mor_smul 𝔈 a) (mor_smul 𝔈 _) (inv_smul_smul₀ a0)) hρ
    (by rintro rfl; simp [e0, NeZero.ne p] at q) one_ne_zero (fun x m => ?_) fun x m v => ?_
  · have := le (a := a⁻¹) (by rw [norm_inv, h, inv_one]) (Hol.mapsTo_pull (mor_smul 𝔈 a) m)
    simp only [Pt.comap_apply, ← AlgHom.comp_apply, pull_comp (mor_smul 𝔈 _) (mor_smul 𝔈 _), inv_smul_smul₀ a0, pull_id] at this
    rw [pow_one]; exact (le h m).antisymm this
  rw [mul_one, ← map_pow, pw, map_pow (Hol.pull _ _ _), ← smul_pow]
  refine (DeterminantResidueClass.Tr.near_pow x ?_).2 _
  have n1 := (LF.norm_emb (e2 true) a).trans h
  rw [x.smul, n1, one_mul, show x (Hol.coord 𝔈.D () e) = x (Hol.coord 𝔈.D () 1) ^ (e.1 : ℝ) from PerfectoidKunneth.val_char (BerkovichPoints.coordChar 𝔈.D ()) x e, v,
    ← mul_lt_mul_iff_right₀ (norm_pos_iff.2 c0), ← x.smul]
  refine (BerkovichPoints.mem_ball hρ m (fun _ => v.le) _ B fun y l => ?_).trans_lt lt
  refine AnalyticGerms₂.sub_le ((norm_mul_le_of_le n1.le (dom y l)).trans (one_mul B).le) (dom _ ((𝔈.rad_smul a y h.le).trans l)) ?_
  simp only [map_smul, map_sub, Hol.ev_pull (mor_smul 𝔈 a), BerkovichPoints.ev_coord, Curve.coord, 𝔈.q_smul, smul_eq_mul]; ring

theorem deg_smul {a : Q2 p} {n : ℤ} (h : ‖a‖ = (p : ℝ) ^ (-n)) : Deg 𝔈.D (a • ·) ((p : ℂ_[p]) ^ (2 * n)) := by
  obtain ⟨χ, hχ⟩ := exists_deg (fun (a : (Q2 p)ˣ) x => a.1 • x) (fun _ => mor_smul 𝔈 _) (one_smul (Q2 p)) fun a b => mul_smul a.1 b.1
  have p0 := LF.p_ne p (Q2 p)
  have ne := zpow_ne_zero (-n) (NeZero.ne (p : ℝ))
  lift a to (Q2 p)ˣ using (norm_ne_zero_iff.1 (h ▸ ne)).isUnit
  have e : Hol.pull 𝔈.D _ ((p : Q2 p) • ·) (Hol.coord 𝔈.D () 1) = Hol.coord _ () 1 ^ p ^ 2 := Hol.ext fun x => by
    rw [Hol.ev_pull (mor_smul 𝔈 _), map_pow, BerkovichPoints.ev_coord, BerkovichPoints.ev_coord, Nat.cast_smul_eq_nsmul, 𝔈.T_p]
  have hp := (hχ (.mk0 _ p0)).unique (deg_of_near (c := 1) (proper_pull (mor_smul 𝔈 p) (mor_smul 𝔈 _) (inv_smul_smul₀ p0)) half one_ne_zero (NeZero.ne (p ^ 2))
    (by simp [e]) (by simp +contextual [e]))
  have := (hχ (a / .mk0 _ p0 ^ n)).unique (deg_unit 𝔈 (by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_div, norm_zpow, LF.norm_p, h, inv_zpow', div_self ne]))
  rw [map_div, map_zpow, hp, Nat.cast_one, Nat.cast_pow] at this
  rw [zpow_mul, zpow_ofNat, ← eq_of_div_eq_one this]; exact hχ a

variable [DecidableEq κ] {A : Matrix κ κ (Q2 p)} {n : ℤ}
theorem mor_lin (A : Matrix κ κ (Q2 p)) : (𝔈.disc κ).IsMor (𝔈.disc κ) ⊤ (𝔈.lin A) := (𝔈.isMor_lin A).mono le_top
theorem mor_eval (i : κ) : (𝔈.disc κ).IsMor 𝔈.D ⊤ (· i) := fun _ a => Disc.T_mem (D := 𝔈.disc κ) i a

theorem deg_diagonal {a : κ → Q2 p} {c : κ → ℂ_[p]} (h : ∀ i, Deg 𝔈.D (a i • ·) (c i)) : Deg (𝔈.disc κ) (𝔈.lin (.diagonal a)) (∏ i, c i) := by
  rw [Deg]; nth_rw 1 [AlexanderSpanierDeRhamCochain.topOf, Top.map_prod]
  refine of_factors _ fun i => ?_
  obtain ⟨K, le, cp, e⟩ := ExactIn.of_exact (h i); obtain ⟨ρ, l, b⟩ := BerkovichPoints.exists_radius cp le
  rw [show Hol.coord (𝔈.disc κ) i 1 = Hol.pull _ _ (· i) (Hol.coord 𝔈.D () 1) from Hol.ext fun _ => by rw [Hol.ev_pull (mor_eval 𝔈 i), BerkovichPoints.ev_coord, BerkovichPoints.ev_coord]; rfl]
  refine ⟨ρ, l.2, (congrArg _ ?_).mp ((e.map (Hol.mapsTo_pull (mor_eval 𝔈 i))).mono fun x m => (b _ m.2 ()).le)⟩
  simp only [topOf_unit, map_sub, map_smul, AlexanderSpanierDeRhamCochain.map_top, ← AlgHom.comp_apply (Hol.pull _ _ _), pull_comp (mor_eval 𝔈 i) (mor_smul 𝔈 _),
    pull_comp (mor_lin 𝔈 _) (mor_eval 𝔈 i), LocalModelAction.lin_diagonal]

theorem deg_lin (hA : ‖A.det‖ = (p : ℝ) ^ (-n)) : Deg (𝔈.disc κ) (𝔈.lin A) ((p : ℂ_[p]) ^ (2 * n)) := by
  obtain ⟨χ, hχ⟩ := exists_deg (fun a : GL κ (Q2 p) => 𝔈.lin a.1) (fun _ => mor_lin 𝔈 _) (congrFun (LocalModelAction.lin_one 𝔈)) fun a b => 𝔈.lin_mul a.1 b.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Nat.Prime.one_lt Fact.out)
  let P (A) := ∃ (g : GL κ (Q2 p)) (n : ℤ), g.1 = A ∧ ‖A.det‖ = (p : ℝ) ^ (-n) ∧ χ g = p ^ (2 * n)
  suffices P A by
    obtain ⟨g, m, rfl, a, b⟩ := this
    rw [neg_injective ((zpow_right_strictMono₀ p1).injective (hA.symm.trans a)), ← b]; exact hχ g
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P A (norm_pos_iff.1 (hA ▸ by positivity)) (fun a ne => ?_) (fun ⟨i, j, ne, c⟩ => ?_) ?_
  · choose n hn using fun i => neg_surjective.exists.1 <| Q2.exists_norm (Finset.prod_ne_zero_iff.1 (Matrix.det_diagonal (d := a) ▸ ne) i (Finset.mem_univ _))
    have sum {K : Type} [Field K] [CharZero K] (n : κ → ℤ) : (p : K) ^ ∑ i, n i = ∏ i, (p : K) ^ n i := by
      induction (Finset.univ : Finset κ) using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add₀ (NeZero.ne _), ih]
    refine ⟨.mkOfDetNeZero _ ne, ∑ i, n i, rfl, by simp only [Matrix.det_diagonal, norm_prod, hn, ← Finset.sum_neg_distrib, sum], (hχ _).unique ?_⟩
    rw [Finset.mul_sum, sum]; exact deg_diagonal 𝔈 fun i => deg_smul 𝔈 (hn i)
  · let T : GL κ (Q2 p) := .mkOfDetNeZero (.transvection i j c) (by simp [ne])
    let d : GL κ (Q2 p) := .mkOfDetNeZero (.diagonal fun k => if k = i then 2 else 1) (by simp)
    have : T * T * d = d * T := Units.ext (by
      change Matrix.transvection i j c * .transvection i j c * .diagonal _ = .diagonal _ * .transvection i j c
      rw [Matrix.transvection_mul_transvection_same i j ne]
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      clear * - ne; grind)
    have := congrArg χ this
    rw [mul_assoc, map_mul, map_mul χ d, mul_comm (χ d), ← map_mul χ T d, ((Group.isUnit _).map χ).mul_eq_right] at this
    exact ⟨T, 0, rfl, by simp [ne], by simpa⟩
  rintro _ _ - - ⟨g, m, rfl, a, b⟩ ⟨h, n, rfl, c, d⟩
  exact ⟨g * h, m + n, rfl, by rw [Matrix.det_mul, norm_mul, a, c, neg_add, zpow_add₀ (NeZero.ne _)], by rw [map_mul, b, d, mul_add, zpow_add₀ (NeZero.ne _)]⟩

theorem mor_add {u v} (hu : D.IsMor (𝔈.disc κ) ⊤ u) (hv : D.IsMor (𝔈.disc κ) ⊤ v) : D.IsMor (𝔈.disc κ) ⊤ fun x => u x + v x :=
  fun i => (𝔈.add_mor.mono le_top).comp (((mor_eval 𝔈 i).comp hu).prod ((mor_eval 𝔈 i).comp hv)) ()

variable (D) in
theorem affine {u v} (hu : D.IsMor (𝔈.disc κ) ⊤ u) (hv : D.IsMor (𝔈.disc κ) ⊤ v) (hA : ‖A.det‖ = (p : ℝ) ^ (-n)) (hr : r ∈ Ioo 0 1) : ∃ ρ ∈ Ioo 0 1,
    ExactIn (above (Hol.pull D _ v) (spec D) (ball (𝔈.disc κ) r)) (Pt.comap (Hol.pull D _ u) ⁻¹' ball (𝔈.disc κ) ρ) (2 * Fintype.card κ)
      (AlexanderSpanierDeRhamCochain.map (Hol.pull D _ fun x => 𝔈.lin A (u x) + v x) (AlexanderSpanierDeRhamCochain.topOf (𝔈.disc κ)) -
        (p : ℂ_[p]) ^ (2 * n) • AlexanderSpanierDeRhamCochain.map (Hol.pull D _ u) (AlexanderSpanierDeRhamCochain.topOf (𝔈.disc κ))) := by
  have fst : ((𝔈.disc κ).prod (𝔈.disc κ)).IsMor _ ⊤ _ := Disc.isMor_fst
  have snd : ((𝔈.disc κ).prod (𝔈.disc κ)).IsMor _ ⊤ _ := Disc.isMor_snd
  have hm := mor_add 𝔈 ((mor_lin 𝔈 A).comp snd) fst
  obtain ⟨K, le, cp, e⟩ := ExactIn.of_exact (Deg.family (y := 0) (c := (p : ℂ_[p]) ^ (2 * n)) (by simpa using deg_lin 𝔈 hA) hm
    ((mor_lin 𝔈 A⁻¹).comp (mor_add 𝔈 snd ((mor_lin 𝔈 (.diagonal fun _ => -1)).comp fst))) (fun z => by
      have : 𝔈.lin (.diagonal fun _ => -1) z.1 = -z.1 := funext (by simp [LocalModelAction.lin_diagonal])
      simp only [Function.comp, this, add_neg_cancel_right, ← 𝔈.lin_mul, A.nonsing_inv_mul (norm_ne_zero_iff.1 (hA ▸ zpow_ne_zero _ (NeZero.ne _))).isUnit, LocalModelAction.lin_one, id])
    hr ((BerkovichPoints.rad_le hr.1.le).2 fun _ => (BerkovichPoints.rad_le (D := 𝔈.D) (x := 0) hr.1.le).1 (by simpa [← 𝔈.norm_toPt] using hr.1.le) ()))
  obtain ⟨ρ, l, b⟩ := BerkovichPoints.exists_ball (cp.image (Pt.continuous_comap _)) ((Hol.mapsTo_pull snd).mono_left (le.trans inter_subset_left)).image_subset
  have j := hv.prod hu
  have := e.map (Z' := above (Hol.pull D _ v) (spec D) (ball (𝔈.disc κ) r)) fun x m => ⟨Hol.mapsTo_pull j m.1, by rw [mem_preimage, Pt.comap_comap, pull_comp j fst]; exact m.2⟩
  rw [map_sub, map_smul, AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.map_map, pull_comp j hm, pull_comp j snd] at this
  exact ⟨ρ, l, this.mono fun x m => b ⟨_, m.2, by rw [Pt.comap_comap, pull_comp j snd]⟩⟩
end Top
end ArtinSoluble.L.BerkovichSpaces
