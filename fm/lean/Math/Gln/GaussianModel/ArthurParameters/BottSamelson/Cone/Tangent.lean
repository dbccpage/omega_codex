import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PluckerWeights

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop
open scoped LaurentSeries
variable {w : List C.Node} (k : Type) [Field k] {j : ℕ} {m m' : Gal R} {v : C.AffWeyl}

theorem exists_chamber_inv_mul_mem_iwahori (m : Gal R) {h} (mem : (G.chamber w m j)⁻¹ * h * G.chamber w m j ∈ G.I (loop R)) :
    ∃ m', ∀ i ≤ w.length, (G.chamber w m' i)⁻¹ * ((if i < j then 1 else h) * G.chamber w m i) ∈ G.I (loop R) := by
  refine G.exists_gallery _ (by cases j <;> simp_all) fun i l => ⟨(m i).map PowerSeries.C, ?_⟩
  have e : G.chamber w m i * G.affineRootSL2 (loop R) w[i].aff ((m i).map PowerSeries.C) = G.chamber w m (i + 1) := (G.chamber_succ w m l).symm
  rw [mul_assoc _ (G.chamber w m i), e]
  obtain rfl | ne := eq_or_ne j (i + 1)
  exacts [⟨_, mem, by simp [mul_assoc]⟩, ⟨1, one_mem _, by simp [show i + 1 < j ↔ i < j by omega]⟩]

theorem exists_move {g} (l : j ≤ w.length) (p : G.InCell (loop R) (G.I (loop R)) v (G.chamber w m j)) (q : G.InCell (loop R) (G.I (loop R)) v g) :
    ∃ m', (G.chamber w m' j)⁻¹ * g ∈ G.I (loop R) ∧ ∃ h ∈ G.I (loop R), ∀ i ≤ w.length, (G.chamber w m' i)⁻¹ * (h * G.chamber w m i) ∈ G.I (loop R) := by
  obtain ⟨⟨a, ha, b, hb, e⟩, c, hc, d, hd, rfl⟩ := And.intro p q
  obtain ⟨m', h⟩ := G.exists_chamber_inv_mul_mem_iwahori (w := w) (j := 0) m (h := c * a⁻¹) (by simpa using mul_mem hc (inv_mem ha))
  exact ⟨m', by simpa [e, mul_assoc] using mul_mem (h j l) (mul_mem (inv_mem hb) hd), _, mul_mem hc (inv_mem ha), h⟩

theorem map_mem_I_loop (f : R →+* S) {g} (h : g ∈ G.I (loop R)) : GeneralLinearGroup.map (Loop.map f) g ∈ G.I (loop S) := (Loop.maps f).mem_group G h

theorem finite_path (w : List C.Node) (j) : (Set.range (path w · j)).Finite := by
  induction j with
  | zero => simp [path]
  | succ j ih => exact (ih.mul (Set.toFinite {w[j]?.elim 1 Node.refl, 1})).subset (Set.range_subset_iff.2 fun e => Set.mul_mem_mul ⟨e, rfl⟩ (by split_ifs <;> simp))

theorem exists_sweep (l : j ≤ w.length) {e} (pos : path w e j = v) : ∃ m : Gal (MvPolynomial (Fin v.length) k), ∀ g, G.InCell (loop k) (G.I (loop k)) v g →
    ∃ φ : MvPolynomial (Fin v.length) k →ₐ[k] k, (G.chamber w (m.map (φ : _ →+* k)) j)⁻¹ * g ∈ G.I (loop k) := by
  classical
  obtain ⟨u, prod, len⟩ := v.exists_reduced
  have take (j) : path u (fun _ => true) j = ((u.take j).map Node.refl).prod := by
    induction j with
    | zero => rfl
    | succ j ih => rw [path, ih, List.take_add_one]; cases u[j]? <;> simp [-List.map_take]
  replace prod : path u (fun _ => true) u.length = v := by rw [take, List.take_length, prod]
  rw [← len]
  let c (i) : MvPolynomial (Fin u.length) k := if h : IsFree u (fun _ => true) i then .X ⟨i, h.1⟩ else 0
  obtain ⟨m, h, -⟩ := G.exists_move l (pos ▸ G.inCell_chart w e (c := 0) (by simp) l) (prod ▸ G.inCell_chart u _ (c := c) (by simp +contextual [c]) le_rfl)
  refine ⟨m, fun g cell => ?_⟩
  obtain ⟨m', last, i, mem, all⟩ := G.exists_move le_rfl (prod ▸ G.inCell_chart u _ (c := 0) (by simp) le_rfl) cell
  obtain ⟨x, z, same⟩ := (G.retracts_iff u (fun _ => true) (m := m')).1 fun a l => by
    rw [← G.pos_mul_I _ (G.chamber_mem _ _ _) (all a l), mul_inv_cancel_left, G.pos_I_mul _ (G.chamber_mem _ _ _) mem]
    exact G.retracts_chart u _ (by simp) a l
  refine ⟨MvPolynomial.aeval (x ·), ?_⟩
  have := G.map_mem_I_loop (MvPolynomial.aeval (R := k) fun i : Fin u.length => x i : _ →+* k) h
  rw [map_mul, map_inv, map_chamber, map_chamber, map_chart, show (fun j => (MvPolynomial.aeval (R := k) fun i : Fin u.length => x i : _ →+* k) (c j)) =
    fun j => if IsFree u (fun _ => true) j then x j else 0 from funext fun j => by by_cases h : IsFree u (fun _ => true) j <;> simp [c, h],
    G.chamber_congr (w := u) (m' := chart (fun _ => true) x) fun i l => ⟨rfl, by by_cases h : IsFree u (fun _ => true) i <;> simp [chart, h, z i l]⟩] at this
  simpa [mul_assoc] using mul_mem (mul_mem this (same _ le_rfl)) last

theorem loopCoord_eq_zero {a : C.AffRoot} (neg : ¬a.Pos) {g} (h : g ∈ G.I (loop R)) : G.loopCoord a g = 0 := by
  refine mem_pow.1 (G.coord_mem a.root (H := (loop R).pow (if 0 ≤ a.root.wt ⬝ᵥ C.reg then 0 else 1)) fun x y e => e ▸ (G.mem_I_iff.1 h).2 x y) _ ?_
  obtain ⟨M, p⟩ := AffRoot.exists_height C
  have := (p _).1 (AffRoot.neg_pos.2 neg)
  obtain l | e := (not_lt.1 (not_or.1 neg).1).lt_or_eq
  · omega
  · simp [e] at this; omega

section
variable {ε : R →+* S} (sq : ∀ x y, ε x = 0 → ε y = 0 → x * y = 0)
include sq

theorem exists_small {B : Type} [DecidableEq B] {a : B → C.AffRoot} (inj : a.Injective) {t : B → R} (z : ∀ b, ε (t b) = 0) {H : Subgroup (GL n R⸨X⸩)}
    (mem : ∀ b c, G.affineRootSL2 (loop R) (a b) (SL2.upper c) ∈ H) (s : Finset B) :
    ∃ q ∈ H, GeneralLinearGroup.map (Loop.map ε) q = 1 ∧ ∀ b, G.loopCoord (a b) q = if b ∈ s then t b else 0 := by
  have one (α) : G.coord α (1 : Matrix n n R⸨X⸩) = 0 := by simpa using G.coord_x α (0 : R⸨X⸩)
  have small {x y : R⸨X⸩} (p : Loop.map ε x = 0) (q : Loop.map ε y = 0) : x * y = 0 := by
    ext i; exact Finset.sum_eq_zero fun i _ => sq _ _ congr(($p).coeff i.1) congr(($q).coeff i.2)
  induction s using Finset.induction with
  | empty => exact ⟨1, one_mem _, map_one _, by simp [loopCoord, one]⟩
  | insert c s no ih =>
    obtain ⟨q, h, e, co⟩ := ih
    have x : G.x (a c).root (.single (a c).level (t c)) ∈ H := by simpa [affineRootSL2_upper, τ_zpow] using mem c (.C (t c))
    refine ⟨_, mul_mem x h, by simp [e, map_x, z], fun b => ?_⟩
    have lin := G.x_sub_one (a c).root (.single (a c).level (t c) : R⸨X⸩)
    simp only [pow_add, pow_two, small (x := .single (a c).level (t c)) (y := .single (a c).level (t c)) (by simp [z]) (by simp [z]), mul_zero, zero_smul,
      Finset.sum_const_zero, add_zero] at lin
    have : ((G.x (a c).root (.single (a c).level (t c))).1 - 1) * (q.1 - 1) = 0 := by
      rw [lin, smul_mul_assoc, ← mul_smul_comm]
      refine mul_eq_zero_of_right _ (Matrix.ext fun x y => small (by simp [z]) ?_)
      simpa [sub_eq_zero, one_apply] using congr(($e).1 x y)
    rw [mul_sub, mul_one, sub_eq_zero, sub_mul, one_mul, sub_eq_iff_eq_add, lin] at this
    rw [loopCoord, Units.val_mul, this, map_add, HahnSeries.coeff_add, ← loopCoord, co, map_smul, coord_E]
    obtain rfl | ne := eq_or_ne b c
    · simp [no]
    by_cases r : (a c).root = (a b).root
    · simp [ne, r, show (a b).level ≠ (a c).level from fun l => ne (inj (AffRoot.ext r.symm l))]
    · simp [ne, r]

end

variable [Algebra k R]

theorem exists_deformation (l : j ≤ w.length) {g} (cell : G.InCell (loop k) (G.I (loop k)) v g) {ε : R →ₐ[k] k} (sq : ∀ x y, ε x = 0 → ε y = 0 → x * y = 0)
    {t : v.inversions → R} (z : ∀ b, ε (t b) = 0) :
    ∃ h, (∀ J : Ideal R, GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk J)) h ∈ G.I (loop (R ⧸ J)) → ∀ b, t b ∈ J) ∧
      ∀ m : Gal k, g⁻¹ * G.chamber w m j ∈ G.I (loop k) → G.last w m ∈ G.I (loop k) →
        ∃ m' : Gal R, G.SameChambers w (m'.map (ε : R →+* k)) m w.length ∧ (G.last w m')⁻¹ * h ∈ G.I (loop R) := by
  classical
  have := v.finite_inversions.fintype
  obtain ⟨q, mem, one, co⟩ := G.exists_small (ε := (ε : R →+* k)) sq ((MulAction.injective v).comp Subtype.val_injective) z
    (H := (G.I (loop R)).comap (MulAut.conj (G.affLift (loop R) v)⁻¹).toMonoidHom) (fun b c => by
      obtain ⟨u, e⟩ := G.affLift_mul_upper (loop R) b.1 v
      replace e := e (u⁻¹ * c)
      rw [u.mul_inv_cancel_left] at e
      simpa [mul_assoc, ← e] using G.proUnipotentIwahori_le _ (G.upper_mem_proUnipotentIwahori (loop R) b.2.1 (u⁻¹ * c))) .univ
  obtain ⟨a, ha, b, hb, rfl⟩ := cell
  have ha' := G.map_mem_I_loop (algebraMap k R) ha
  let a' := GeneralLinearGroup.map (Loop.map (algebraMap k R)) a
  refine ⟨a' * q * a'⁻¹, fun J h b => ?_, fun m mid last => ?_⟩
  · have p := G.map_mem_I_loop (Ideal.Quotient.mk J) ha'
    have := G.loopCoord_eq_zero b.2.2 (g := .map (Loop.map (Ideal.Quotient.mk J)) q) (by simpa [a', mul_assoc] using mul_mem (mul_mem (inv_mem p) h) p)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← this, ← (co b).trans (ite_eq_left (Finset.mem_univ b))]
    exact congr(($(G.map_coord (v • b.1).root (X := q.1) (Loop.map (Ideal.Quotient.mk J)))).coeff (v • b.1).level)
  have p := G.map_mem_I_loop (algebraMap k R) (mul_mem hb mid)
  obtain ⟨m', h⟩ := G.exists_chamber_inv_mul_mem_iwahori (w := w) (j := j) (m.map (algebraMap k R)) (h := a' * q * a'⁻¹) <| by
    simpa [a', mul_assoc, map_chamber, (Loop.maps (algebraMap k R)).affLift] using mul_mem (mul_mem (inv_mem p) mem) p
  have back : (m.map (algebraMap k R)).map (ε : R →+* k) = m := by funext j; ext; simp
  refine ⟨m', fun i l => ?_, ?_⟩
  · have := G.map_mem_I_loop (ε : R →+* k) (h i l)
    split_ifs at this <;> simpa [map_chamber, back, one] using this
  · simpa [l.not_gt, map_chamber, mul_assoc] using mul_mem (h _ le_rfl) (inv_mem (G.map_mem_I_loop (algebraMap k R) last))

theorem wedge_of_mem (h : (G.chamber w m' j)⁻¹ * G.chamber w m j ∈ G.I (loop R)) : ∃ c, ∀ S, value m (G.wedge w k j S) = value m' (G.wedge w k j S) * c := by
  choose c e using fun b => G.plucker_of_le k (m' := m') (w := w) (j := j) (b := b) (m := m) (by simpa using (G.lattice_mul b (G.chamber w m' j) h).le)
  exact ⟨∏ b, c b, by simp [wedge, e, Finset.prod_mul_distrib]⟩

theorem mem_of_wedge {m m' : Gal k} {c} (h : ∀ S, value m (G.wedge w k j S) = c * value m' (G.wedge w k j S)) : (G.chamber w m' j)⁻¹ * G.chamber w m j ∈ G.I (loop k) := by
  obtain ⟨S, ne⟩ := G.exists_wedge w k j m ⊥
  refine G.mem_I_of_lattice (mul_mem (inv_mem (G.chamber_mem _ _ _)) (G.chamber_mem _ _ _)) fun b => ?_
  obtain ⟨r, e⟩ : ∃ r, ∀ s, G.wedge w k j (Function.update S b s) = G.plucker w k j b s * r := ⟨∏ a ∈ {b}ᶜ, G.plucker w k j a (S a), fun s => by
    rw [wedge, Fintype.prod_eq_mul_prod_compl b, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun a ne => by rw [Function.update_of_ne (by simpa using ne)])⟩
  rw [← Function.update_eq_self b S, e, map_mul] at ne
  refine G.lattice_le_of_plucker k (c := c * value m' r / value m r) fun s => ?_
  have := h (Function.update S b s)
  rw [e, map_mul, map_mul] at this
  rw [← mul_div_assoc, eq_div_iff (right_ne_zero_of_mul ne), this]; ring

end ArthurParameters.Chevalley
