import Gln.GaussianModel.AllRanks.Base.Thick
import Gln.GaussianModel.AllRanks.Theta.DivisorProperties
import Gln.GaussianModel.MaassForms.Curve.Ideals.Lengths

noncomputable section

namespace Grand.Jets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass

variable {Ω L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {Λ a b : ℝ}

def both (X : Ω.Sub ι) (Y : Ω.Sub κ) : Ω.Sub (ι × κ) := X.left κ ⊔ Y.right ι

def corank₂ [Ranked Ω] (X : Ω.Sub ι) : ℝ := Nat.card ι - rk X

theorem corank_nonneg₂ [Ranked Ω] (X : Ω.Sub ι) : 0 ≤ corank₂ X := sub_nonneg.2 (rk_le_card X)

theorem corank_le_card [Ranked Ω] (X : Ω.Sub ι) : corank₂ X ≤ Nat.card ι := sub_le_self _ (rk_nonneg X)

theorem corank_comap_le [Ranked Ω] (X : Ω.Sub ι) (f : Mat κ ι) : corank₂ (X.comap f) ≤ corank₂ X := by
  rw [corank₂, rk_comap, sub_sub_cancel, exc, corank₂]; exact sub_le_sub_right (rk_le_card _) _

theorem both_mem {Q : Class Ω} {X : Ω.Sub ι} {Y : Ω.Sub κ} (x : Q X) (y : Q Y) : Q (both X Y) := by unfold both; in_class

theorem both_comm (X : Ω.Sub ι) (Y : Ω.Sub κ) : both X Y = (both Y X).reindex (.prodComm κ ι) := by
  rw [both, both, reindex_sup, sup_comm]; congr 1 <;> ext <;> simp

section
variable [Tensor Ω] {X X' : Ω.Sub ι} {Y Y' : Ω.Sub κ}

theorem corank_both_eq_mul (i : Indep X Y) : corank₂ (both X Y) = corank₂ X * corank₂ Y := by simp [corank₂, both, rk_left_sup_right i]

theorem dist_both (i : Indep X Y) (j : Indep X' Y) : dist (both X Y) (both X' Y) = dist X X' * corank₂ Y := by
  simpa [both, corank₂, sup_comm] using dist_layer_tens (Y := ⊤) .top_right i .top_right j le_top

theorem both_inf (i : Indep X Y) (j : Indep X' Y) : both (X ⊓ X') Y = both X Y ⊓ both X' Y := by
  simpa [both, sup_comm] using layer_tens_inf (Y := ⊤) .top_right i .top_right j le_top

end

section
variable [World L] {X : L.Sub ι} {Y : L.Sub κ}

theorem deg_zero' (X : L.Sub ι) : deg (fun _ => 0) X = -ht X := by rw [deg, Degrees.vol_zero, zero_sub]

theorem ht_both (x : Bdl X) (y : Bdl Y) (i : Indep X Y) : ht (both X Y) = corank₂ Y * ht X + corank₂ X * ht Y := by
  obtain ⟨S, o, o'⟩ := i
  have h := (World.slopes_tens (fun _ => 0) (fun _ => 0) o (Class.top _) o' (Class.top _) x (Class.top _) y (Class.top _) le_top le_top).1
  rw [World.deg_tens (fun _ => 0) (fun _ => 0) o (Class.top _) x (Class.top _), World.deg_tens (fun _ => 0) (fun _ => 0) (Class.top _) o' (Class.top _) y,
    World.deg_tens (fun _ => 0) (fun _ => 0) o o' x y] at h
  simp only [add_zero, deg_zero', tens_top, top_tens, rk_top, Degrees.ht_top] at h
  unfold both corank₂; linarith

theorem tiltHt_both_le (p : 0 ≤ Λ) (i : Indep X Y) : tiltHt Λ (both X Y) ≤ 2 * corank₂ Y * tiltHt Λ X + corank₂ X * tiltHt Λ Y := by
  obtain ⟨S, o, o'⟩ := i
  obtain ⟨A, a, oA, e⟩ := exists_tiltHt' p X
  obtain ⟨B, b, oB, f⟩ := exists_tiltHt' p Y
  have i := On.indep_compl (oA _ o) (oB _ o'); have j := On.indep_compl o (oB _ o')
  have d := dist_triangle (both A B) (both X B) (both X Y)
  rw [dist_both i j, both_comm X B] at d; nth_rw 2 [both_comm X Y] at d
  rw [dist_reindex, dist_both j.symm (On.indep_compl o o').symm] at d
  refine (tiltHt_le p (both_mem a b) _).trans ?_
  have t := tiltHt_le_dist p (Class.top Neutral) Y
  rw [dist_comm, dist_of_le le_top, rk_top, ← corank₂, ← f] at t
  have r : corank₂ A ≤ corank₂ X + dist A X := by unfold corank₂; linarith [(abs_le.1 (abs_rk_sub_le A X)).1]
  have s : corank₂ B ≤ corank₂ Y + dist B Y := by unfold corank₂; linarith [(abs_le.1 (abs_rk_sub_le B Y)).1]
  have nA := Degrees.ht_nonneg a; have nB := Degrees.ht_nonneg b
  have u : ht A * dist B Y ≤ ht A * corank₂ Y := by
    obtain rfl | q := p.eq_or_lt
    · simp [show ht A = 0 by simpa using e]
    exact mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by linarith) q) nA
  rw [ht_both a b i, ← e, ← f]
  linarith [mul_le_mul_of_nonneg_left d p, mul_le_mul_of_nonneg_left r nB, mul_le_mul_of_nonneg_left s (add_nonneg nA (mul_nonneg p (dist_nonneg (x := A) (y := X)))),
    mul_le_mul_of_nonneg_left t (dist_nonneg (x := A) (y := X))]

theorem tiltHt_comap_le (p : 0 ≤ Λ) (X : L.Sub ι) (f : Mat κ ι) : tiltHt Λ (X.comap f) ≤ tiltHt Λ X := Theta.tiltHt_le_of_size p (·.comap f)

theorem tiltHt_exact (p : 0 ≤ Λ) (X : L.Sub (ι ⊕ κ)) : tiltHt Λ (X.map .fst) + tiltHt Λ (X.comap .inr) ≤ tiltHt Λ X := by
  obtain ⟨B, b, -, e⟩ := exists_tiltHt' p X
  obtain ⟨t, ε, x, y⟩ := HasSize.exact (X := X) ⟨B, b, le_rfl, le_rfl⟩ .fst
  have x := (x.comap .inr).tiltHt_le p
  rw [show (X ⊓ ker .fst).comap .inr = X.comap .inr by ext; simp [funext_iff]] at x
  linarith [y.tiltHt_le p]

end

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {A B : Ω.Sub ι} {R : Ω.Sub κ}

theorem degree_both (x : v.Subbundle₃ B) (y : v.Subbundle₃ R) (i : Indep B R) : v.ht (both B R) = corank₂ R * v.ht B + corank₂ B * v.ht R := by
  obtain ⟨W⟩ := Theta.nonempty_bridge v.rational_base
  obtain ⟨X, rfl⟩ := W.field_iff.1 x.1; obtain ⟨Y, rfl⟩ := W.field_iff.1 y.1
  simpa [← W.ht_eq, both, corank₂] using ht_both (W.bdl_iff.1 x) (W.bdl_iff.1 y) (by simpa [Indep] using i)

theorem target_both (x : TargetLe v B a) (y : TargetLe v R b) (i : Indep B R) : TargetLe v (both B R) (a + b) := by
  obtain ⟨W⟩ := Theta.nonempty_bridge v.rational_base
  have k {ι : Type} [Finite ι] {X : W.L.Sub ι} {a} (h : TargetLe v (W.j X) a) : SlopesLe (fun _ => 0) X ⊤ a := fun Z z l _ => by
    simpa [W.ht_eq, deg_zero', neg_add_eq_sub] using h.le (W.bdl_iff.2 z) (W.j.mono l)
  refine ⟨both_mem x.bdl y.bdl, fun Z z l => ?_⟩
  obtain ⟨X, rfl⟩ := W.field_iff.1 x.bdl.1; obtain ⟨Y, rfl⟩ := W.field_iff.1 y.bdl.1; obtain ⟨Z, rfl⟩ := W.field_iff.1 z.1
  obtain ⟨S, o, o'⟩ := i
  have e : both (W.j X) (W.j Y) = W.j (X.tens ⊤ ⊔ tens ⊤ Y) := by simp [both]
  have := (World.slopes_tens (fun _ => 0) (fun _ => 0) (W.j.on_iff.1 o) (Class.top _) (W.j.on_iff.1 o') (Class.top _) (W.bdl_iff.1 x.bdl) (Class.top _)
    (W.bdl_iff.1 y.bdl) (Class.top _) le_top le_top).2 a b (k x) (k y) Z (W.bdl_iff.1 z) (W.j.le_iff.1 (e ▸ l)) (by simp)
  simp only [add_zero, deg_zero'] at this
  rw [e, W.ht_eq, W.ht_eq, Emb.rk_eq, Emb.rk_eq]; linarith

theorem target_comap (x : TargetLe v B a) (f : Mat κ ι) : TargetLe v (B.comap f) a := by
  refine ⟨Class.comap _ x.bdl, fun Z z l => ?_⟩
  have m := Class.map _ (f := f) z
  have h := x.le (Class.sup _ m x.bdl) le_sup_right
  rw [← exc, Ideals.excess_map_eq_excess_comap₅, excess_of_ge₂ l] at h
  have c := v.ht_comap_le (Class.inf _ m x.bdl) f
  rw [Lin.Sub.comap_inf, inf_eq_right.2 (l.trans (map_le_iff.1 le_rfl))] at c
  linarith [v.ht_sup_inf m x.bdl, v.ht_exact z f, v.ht_nonneg (Class.inf _ z (Class.comap _ (f := f) (Class.bot _)))]

theorem exists_target (f : v.field A) (p : 0 ≤ a) :
    ∃ Y, TargetLe v Y a ∧ (∀ S, On S A → On S Y) ∧ ∀ B, v.Subbundle₃ B → v.ht Y + a * dist Y A ≤ v.ht B + a * dist B A := by
  obtain ⟨W⟩ := Theta.nonempty_bridge v.rational_base
  obtain ⟨X, rfl⟩ := W.field_iff.1 f
  obtain ⟨Y, y, o, e⟩ := exists_tiltHt' p X
  have k (B) (b : v.Subbundle₃ B) : v.ht (W.j Y) + a * dist (W.j Y) (W.j X) ≤ v.ht B + a * dist B (W.j X) := by
    obtain ⟨Z, rfl⟩ := W.field_iff.1 b.1
    simpa [W.ht_eq, e] using tiltHt_le p (W.bdl_iff.1 b) X
  refine ⟨_, ⟨W.bdl_iff.2 y, fun B b l => ?_⟩, by simpa using o, k⟩
  rw [← dist_of_le l, dist_comm]
  linarith [k B b, mul_le_mul_of_nonneg_left (dist_triangle B (W.j Y) (W.j X)) p]

variable {H : General v L}

theorem le_both (x : H.Le (H.tilt Λ B) a) (y : H.Le (H.tilt Λ R) b) (p : 0 ≤ Λ) (f : v.field B) (g : v.field R) (i : Indep B R) :
    H.Le (H.tilt Λ (both B R)) (2 * corank₂ R * a + corank₂ B * b) := by
  refine ((x.mul (mul_nonneg zero_le_two (corank_nonneg₂ R))).add (y.mul (corank_nonneg₂ B))).mono (H.rational.mono fun z r => ?_)
  have c := v.const_val r f; have d := v.const_val r g
  have := tiltHt_both_le (X := H.emb _) (Y := H.emb _) p (H.emb.toPPoint.indep c d ((v.val z).indep f g i))
  rw [corank₂, corank₂, H.emb.rk_eq c, H.emb.rk_eq d, (v.val z).rk_eq f, (v.val z).rk_eq g] at this
  rwa [General.tilt, both, (v.val z).map_left_sup_right f g i, H.emb.map_sup (Class.left _ c) (Class.right _ d), H.emb.map_left c, H.emb.map_right d]

theorem le_comap (x : H.Le (H.tilt Λ B) a) (p : 0 ≤ Λ) (f : v.field B) (g : Mat κ ι) : H.Le (H.tilt Λ (B.comap g)) a :=
  General.le_of_near (Class.comap _ f) p x (v.tendsto_val_comap f g) fun _ r =>
    ⟨Class.comap _ (v.const_val r f), by rw [H.emb.map_comap g (v.const_val r f)]; exact tiltHt_comap_le p ..⟩

theorem le_move (x : H.Le (H.tilt Λ A) a) (p : 0 ≤ Λ) (f : v.field A) (g : v.field B) : H.Le (H.tilt Λ B) (a + Λ * dist B A) :=
  (x.add_const _).mono <| H.rational.mono fun z r => (tiltHt_le_add p _ _).trans <| add_le_add le_rfl <|
    mul_le_mul_of_nonneg_left ((H.emb.dist_eq (v.const_val r g) (v.const_val r f)).trans_le ((v.val z).dist_le g f)) p

end Grand.Jets
