import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Walls.Reflection
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Walls.Orthogonality
set_option autoImplicit false
open Filter Topology MonoidAlgebra
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
namespace Wall
variable {n : ℕ}
theorem nx (D : BasedRingWithPoints n) (r : D.A) : D.ip (D.x * r) r ≤ n * D.ip r r := by
  have := D.nn (n • (r * D.s r) - D.x * (r * D.s r)) fun y m => by
    rw [map_sub, map_sub, map_nsmul, map_nsmul, map_mul _ D.x, map_mul _ (y.1 D.x), Rho.pt_sq m, nsmul_eq_mul, ← sub_mul, Complex.re_mul_ofReal, Complex.sub_re, (D.pt y m).1]
    exact mul_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans (by simpa using tr_le y.2))) (by positivity)
  simp only [map_sub, map_nsmul, Finsupp.sub_apply, Finsupp.smul_apply] at this
  rw [Br.ip, Br.ip, Br.ε, Br.ε, mul_assoc, ← nsmul_eq_mul]; exact sub_nonneg.1 this
theorem nrm {p q : Fin n} (pq : p ≠ q) {D : BasedRingWithPoints n} {J : WeightLattice n → D.A} {v : WeightLattice n} (vv : v p = v q) {g : ℤ} (X : ∀ a, ∀ᶠ t : ℕ in atTop, D.x * J (t • v + a) = ∑ i, J (t • v + (a + e1 i)))
    (Y : ∀ a, ∀ᶠ t : ℕ in atTop, D.s D.x * J (t • v + a) = ∑ i, J (t • v + (a - e1 i))) (O : ∀ a c, ¬DiffersByRootMultiple p q a c → ∀ᶠ t : ℕ in atTop, D.ip (J (t • v + a)) (J (t • v + c)) = 0)
    (Z : ∀ a c : WeightLattice n, g ≤ a p - a q → g ≤ c p - c q → ∀ᶠ t : ℕ in atTop, D.ip (J (t • v + a)) (J (t • v + c)) = if a = c then 1 else 0) :
    ∃ m, ∀ a : WeightLattice n, a p - a q ≤ m → ∀ᶠ t : ℕ in atTop, D.ip (J (t • v + a)) (J (t • v + a)) = 1 := by
  obtain ⟨β, hβ⟩ : ∃ β : WeightLattice n → WeightLattice n → ℕ → ℤ, ∀ a c t, β a c t = D.ip (J (t • v + a)) (J (t • v + c)) - if a = c then 1 else 0 := ⟨_, fun _ _ _ => rfl⟩
  have c0 : ∀ a c, ¬DiffersByRootMultiple p q a c → β a c =ᶠ[atTop] 0 := fun a c h => (O a c h).mono fun t e => by rw [hβ, e, if_neg fun y => h (by rw [y]; exact ⟨fun _ _ _ => rfl, rfl⟩)]; rfl
  have z0 : ∀ a c : WeightLattice n, g ≤ a p - a q → g ≤ c p - c q → β a c =ᶠ[atTop] 0 := fun a c h k => (Z a c h k).mono fun t e => by rw [hβ, e, sub_self]; rfl
  have I : ∀ κ a c, β (a + κ) (c + κ ∘ Equiv.swap p q) =ᶠ[atTop] β a c := fun κ a c => Germ.coe_eq.1 (inv pq (β := fun a c => Germ.coeAddHom atTop (β a c))
    (fun a c => congrArg _ (funext fun t => by simp only [hβ, D.basedInner_comm₂ (J (_ + a)), eq_comm])) (fun a c => by
      rw [← map_sum, ← map_sum]
      refine Germ.coe_eq.2 (((X a).and (Y c)).mono fun t e => ?_)
      simp only [Finset.sum_apply, hβ, Finset.sum_sub_distrib, eq_sub_iff_add_eq, sub_add_cancel, D.basedInner_comm₂ (J (_ + a)), ← D.ip_finset_sum_left, ← e.1, ← e.2]
      rw [D.basedInner_mul_left, D.basedInner_comm₂]) (fun a c h => Germ.coe_eq.2 (c0 a c h)) (fun a c h k => Germ.coe_eq.2 (z0 a c h k)) κ a c)
  choose b hb using fun κ => eventuallyConst_iff_exists_eventuallyEq.1 (eventuallyConst_atTop_nat.2 (eventually_atTop.1 ((I v κ 0).mono fun t e => show β κ 0 (t + 1) = β κ 0 t by
    rw [← e, hβ, hβ, comp_swap_eq_of_wall vv, succ_nsmul, add_assoc, add_assoc, add_comm v, add_comm v, if_congr (add_left_inj v) rfl rfl])))
  have B : ∀ a c, β a c =ᶠ[atTop] fun _ => b (a - c ∘ Equiv.swap p q) := fun a c => by
    have := I (c ∘ Equiv.swap p q) (a - c ∘ Equiv.swap p q) 0
    rw [sub_add_cancel, zero_add, show (c ∘ Equiv.swap p q) ∘ Equiv.swap p q = c by ext; simp] at this
    exact this.trans (hb _)
  have Q : ∀ f f', ∀ᶠ t : ℕ in atTop, D.ipH (shA J (t • v) f) (shA J (t • v) f') = LimitForm₅ p q b f f' := fun f f' =>
    laurent_induction (p := fun f => ∀ᶠ t : ℕ in atTop, D.ipH (shA J (t • v) f) (shA J (t • v) f') = LimitForm₅ p q b f f') (fun a =>
      laurent_induction (p := fun f' => ∀ᶠ t : ℕ in atTop, D.ipH (shA J (t • v) (tm a)) (shA J (t • v) f') = LimitForm₅ p q b (tm a) f') (fun c => (B a c).mono fun t e => by rw [shiftAction_monomial, shiftAction_monomial, Qf_tm_tm_eq_ite_add, ← show _ = b _ from e, hβ, add_sub_cancel]; rfl)
        (fun _ _ x y => (x.and y).mono fun t e => by simp only [map_add, e]) (fun _ _ x => x.mono fun t e => by simp only [map_zsmul, e]) f')
      (fun _ _ x y => (x.and y).mono fun t e => by simp only [map_add, AddMonoidHom.add_apply, e]) (fun _ _ x => x.mono fun t e => by simp only [map_zsmul, AddMonoidHom.zsmul_apply, e]) f
  have P := laurent_induction (p := fun f => ∀ᶠ t : ℕ in atTop, shA J (t • v) ((∑ i, tm (e1 i)) * f) = D.x * shA J (t • v) f) (fun a => (X a).mono fun t e => by simp only [Finset.sum_mul, map_sum, ← monomial_add_weight, shiftAction_monomial, e, add_comm a])
    (fun _ _ x y => (x.and y).mono fun t e => by simp only [mul_add, map_add, e]) fun _ _ x => x.mono fun t e => by simp only [mul_smul_comm, map_zsmul, e]
  obtain ⟨m, h⟩ := fin pq (b := b) (fun a c h => let ⟨_, e⟩ := ((B a c).symm.trans (c0 a c h)).exists; e) (fun a h => let ⟨_, e⟩ := ((B a a).symm.trans (z0 a a h h)).exists; e)
    (fun f => let ⟨_, e⟩ := (Q f f).exists; e ▸ D.basedInner_self_nonneg₂ _) fun f => let ⟨_, e, e', y⟩ := ((Q f f).and ((Q ((∑ i, tm (e1 i)) * f) f).and (P f))).exists; by rw [← e, ← e', y]; exact nx D _
  exact ⟨m, fun a x => (B a a).mono fun t e => by rw [hβ, h a x, if_pos rfl] at e; exact sub_eq_zero.1 e⟩
theorem wall : BasedRingWallCase := fun n D L R _ σ g₀ hB i k e r g => by
  obtain ⟨v, vv, vc, v1, v2⟩ := geo σ e
  have pq : σ i ≠ σ k := σ.injective.ne fun y => by subst y; omega
  generalize σ i = p, σ k = q at *
  obtain ⟨g₁, F⟩ := R.far (e := 1 / (8 * (n ^ 2 + 1))) (by positivity)
  have l4 : (4 * (n ^ 2 * (1 / (8 * (n ^ 2 + 1)))) : ℝ) < 1 := by rw [mul_one_div, mul_div_assoc', div_lt_one (by positivity)]; nlinarith [sq_nonneg (n : ℝ)]
  have l2 : (2 * (1 / (8 * (n ^ 2 + 1))) : ℝ) < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; nlinarith [sq_nonneg (n : ℝ)]
  obtain ⟨g₂, T⟩ := top L
  obtain ⟨G, h0, h1, h2⟩ : ∃ G, g₀ ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G := ⟨max g₀ (max g₁ g₂), by omega⟩
  obtain ⟨J, J0, JX⟩ := ext pq (D.x * ·) G L.J
  have gp : ∀ (t : ℕ) a, (t • v + a) p - (t • v + a) q = a p - a q := fun t a => by simp [vv]
  have ch : ∀ a : WeightLattice n, G ≤ a p - a q → ∀ᶠ t : ℕ in atTop, t • v + a ∈ L.BlockWeights₅ ∩ DeepChamber σ g₁ ∧ J (t • v + a) = L.J (t • v + a) := fun a h =>
    ((v1 a _ (h0.trans h)).and (v1 a _ (h1.trans h))).mono fun t y => ⟨⟨hB y.1, y.2⟩, J0 _ (gp t a ▸ h)⟩
  have nb : ∀ j, -1 ≤ e1 j p - e1 j q ∧ e1 j p - e1 j q ≤ 1 := fun j => by simp only [e1, Pi.single_apply]; split_ifs <;> omega
  have X : ∀ a, ∀ᶠ t : ℕ in atTop, D.x * J (t • v + a) = ∑ i, J (t • v + (a + e1 i)) := fun a => (le_or_gt (a p - a q) G).elim (fun h => .of_forall fun t => by simp only [← add_assoc]; exact JX _ (gp t a ▸ h)) fun h =>
    ((ch a h.le).and (eventually_all.2 fun j => ch (a + e1 j) (by have := nb j; simp only [Pi.add_apply]; omega))).mono fun t y => by
      simp only [y.1.2, fun j => (y.2 j).2]; simpa only [add_assoc] using F.xr l4 y.1.1 fun j => add_assoc (t • v) a _ ▸ (y.2 j).1
  have Y : ∀ a, ∀ᶠ t : ℕ in atTop, D.s D.x * J (t • v + a) = ∑ i, J (t • v + (a - e1 i)) := fun a => (uq pq (x := D.x) (E := fun a t => D.s D.x * J (t • v + a) - ∑ i, J (t • v + (a - e1 i))) (D := G + 1)
    (fun a => ((X a).and (eventually_all.2 fun j => X (a - e1 j))).mono fun t y => by
      rw [mul_sub, mul_left_comm, y.1, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm]; simp only [y.2, add_sub_right_comm]) (fun a h =>
    ((ch a (by omega)).and (eventually_all.2 fun j => ch (a - e1 j) (by have := nb j; simp only [Pi.sub_apply]; omega))).mono fun t y => by
      simp only [y.1.2, fun j => (y.2 j).2]; simpa only [add_sub_assoc, sub_eq_zero] using F.yr l4 y.1.1 fun j => add_sub_assoc (t • v) a _ ▸ (y.2 j).1) a).mono fun _ => sub_eq_zero.1
  have P := uq pq (x := L.Ψ D.x) (E := fun a t => L.Ψ (J (t • v + a)) - L.j (tm (t • v + a))) (fun a => (X a).mono fun t y => by
    rw [mul_sub, ← map_mul, y, L.jx, map_sum, Finset.sum_sub_distrib]; simp only [add_assoc]) fun a h => (ch a h).mono fun t y => by rw [y.2, Br.Lat.pJ y.1.1, sub_self]
  obtain ⟨m, N⟩ := nrm pq vv X Y (fun a c h => by
    obtain ⟨θ, l⟩ := not_forall.1 (mt (vc a c) h)
    obtain ⟨H, c₀, st, tp⟩ := T v θ
    refine ort pq (K := fun a t => J (t • v + a)) vv st (c := fun t => lv v θ (t • v) + c₀) X Y (fun a h => ((ch a h).and ((tp σ a).and (v1 a _ (h2.trans h)))).mono fun t y u z => ?_) a c l
    have x := Br.Lat.pJ y.1.1.1
    rw [y.2.1 y.2.2 u, map_add, add_left_comm, add_assoc]
    obtain ⟨w, s | s⟩ := Br.Lat.bJ y.1.1.1 <;> rw [y.1.2, s] at z <;> rw [← x, s, show u = w by simpa [Finsupp.single_apply, eq_comm] using z] <;> simp) fun a c h l =>
    ((ch a h).and (ch c l)).mono fun t y => by rw [y.1.2, y.2.2, F.ort l2 y.1.1 y.2.1, if_congr (add_right_inj _) rfl rfl]
  obtain ⟨M, m1, m2⟩ : ∃ M : ℤ, M + 2 * r ≤ m ∧ M + 2 * r ≤ -g := ⟨min m (-g) - 2 * r, by omega⟩
  have gb : ∀ a ∈ Fintype.piFinset fun _ : Fin n => Finset.Icc (-r : ℤ) r, (M • e1 p + a : WeightLattice n) p - (M • e1 p + a : WeightLattice n) q ≤ M + 2 * r := fun a h => by
    have := Fintype.mem_piFinset.1 h p; have := Fintype.mem_piFinset.1 h q
    simp only [Finset.mem_Icc] at *; simp [e1, pq.symm]; omega
  obtain ⟨t, y⟩ := ((eventually_all_finset _).2 fun a h => (P _).and ((N _ ((gb a h).trans m1)).and (v2 _ _ ((gb a h).trans m2)))).exists
  refine ⟨t • v + M • e1 p, fun a h => ?_⟩
  obtain ⟨x, z, c⟩ := y (a - (t • v + M • e1 p)) (Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (abs_le.1 (h j)))
  rw [← add_assoc, add_sub_cancel] at x z c
  obtain ⟨u, s⟩ := D.eq_basis_or_neg_of_inner_self_eq_one₂ z
  exact ⟨⟨u, s.imp (fun s => by rw [← s, sub_eq_zero.1 x]) fun s => by rw [← sub_eq_zero.1 x, s, map_neg, neg_neg]⟩, c⟩
end Wall
end UnramifiedPlaces.BasedRingRigidity
