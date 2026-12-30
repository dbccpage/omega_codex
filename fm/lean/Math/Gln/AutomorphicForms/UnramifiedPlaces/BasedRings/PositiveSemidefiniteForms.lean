import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
def IsSymmPosSemidef {M : Type} [AddCommGroup M] (Q : M →+ M →+ ℝ) : Prop := (∀ a b, Q a b = Q b a) ∧ ∀ a, 0 ≤ Q a a
section
variable {M : Type} [AddCommGroup M] {Q : M →+ M →+ ℝ} (h : IsSymmPosSemidef Q) (a b : M)
include h
theorem IsSymmPosSemidef.am : 2 * |Q a b| ≤ Q a a + Q b b := by
  have := h.2 (a + b); have := h.2 (a - b); have := h.1 a b
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply] at *
  cases abs_cases (Q a b) <;> linarith
theorem IsSymmPosSemidef.sub : Q (a - b) (a - b) ≤ 2 * Q a a + 2 * Q b b := by
  have := h.2 (a + b)
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply] at *; linarith
theorem IsSymmPosSemidef.sum {J : Type} {s : Finset J} {f : J → M} {e : ℝ} (k : ∀ i ∈ s, Q (f i) (f i) ≤ e) : Q (∑ i ∈ s, f i) (∑ i ∈ s, f i) ≤ s.card ^ 2 * e := by
  simp only [map_sum, AddMonoidHom.finsetSum_apply]
  exact (Finset.sum_le_card_nsmul _ _ _ fun i u => Finset.sum_le_card_nsmul _ _ e fun j v => by linarith [h.am (f j) (f i), k i u, k j v, le_abs_self (Q (f j) (f i))]).trans_eq (by simp [sq, mul_assoc])
theorem IsSymmPosSemidef.cs : Q a b ^ 2 ≤ Q a a * Q b b := by
  have : ∀ t : ℝ, 0 ≤ Q a a * (t * t) + 2 * Q a b * t + Q b b := fun t => Rat.denseRange_cast.induction_on t (isClosed_le continuous_const (by fun_prop)) fun q => by
    have k := h.2 (q.num • a + (q.den : ℤ) • b)
    have d : (0 : ℝ) < q.den := by exact_mod_cast q.pos
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, h.1 b a, Int.cast_natCast] at k
    rw [Rat.cast_def]
    exact (div_nonneg k (sq_nonneg (q.den : ℝ))).trans_eq (by field_simp; ring)
  have := discrim_le_zero this
  rw [discrim] at this; linarith
end
namespace Br
variable (B : Br)
theorem ipb (v : B.A) (u : B.E) : B.ip v (B.b u) = B.b.repr v u :=
  LinearMap.congr_fun (B.b.ext fun w => (B.ort w u).trans (by simp [Finsupp.single_apply]) : B.b.coord B.o ∘ₗ LinearMap.mulRight ℤ (B.s (B.b u)) = B.b.coord u) v
theorem ss (v : B.A) : B.s (B.s v) = v := LinearMap.congr_fun (B.b.ext fun u => by
  obtain ⟨w, h⟩ := B.du u
  obtain ⟨z, k⟩ := B.du w
  have := B.ort w w
  rw [k, mul_comm, ← h, B.ort, if_pos rfl] at this
  exact (congrArg B.s h).trans (k.trans (congrArg B.b (by simpa using this))) : (B.s.comp B.s).toAddMonoidHom.toIntLinearMap = .id) v
def ipH : B.A →+ B.A →+ ℤ := (AddMonoidHom.mul.compl₂ B.s.toAddMonoidHom).compr₂ (B.b.coord B.o).toAddMonoidHom
theorem innerHom_eq_inner (v w : B.A) : B.ipH v w = B.ip v w := rfl
theorem innerProductStructure (v w : B.A) : B.ip v w = ∑ u ∈ (B.b.repr w).support, B.b.repr v u * B.b.repr w u := by
  conv_lhs => rw [← B.b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum, ← innerHom_eq_inner, map_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [map_zsmul, innerHom_eq_inner, ipb, smul_eq_mul, mul_comm]
theorem ipc (v w : B.A) : B.ip v w = B.ip w v := LinearMap.congr_fun (B.b.ext fun u => by
  change B.ip (B.b u) w = B.ip w (B.b u)
  rw [ipb, innerProductStructure]; simp [Finsupp.single_apply]; exact Eq.symm : (B.ipH.flip w).toIntLinearMap = (B.ipH w).toIntLinearMap) v
theorem inner_mul_left_eq_star (r v w : B.A) : B.ip (r * v) w = B.ip v (B.s r * w) := by rw [ip, ip, map_mul, ss, mul_left_comm, mul_assoc]
theorem eq_zero_of_ip_self_lt_one {v : B.A} (h : B.ip v v < 1) : v = 0 := B.b.repr.map_eq_zero_iff.1 (Finsupp.ext fun u => by_contra fun k => h.not_ge (by
  rw [innerProductStructure]; exact (Int.add_one_le_of_lt (mul_self_pos.2 k)).trans (Finset.single_le_sum (f := fun u => B.b.repr v u * B.b.repr v u) (fun _ _ => mul_self_nonneg _) (Finsupp.mem_support_iff.2 k))))
variable {B} (L : B.Lat n)
theorem Lat.j_psi_mul (r : B.A) (f : WeightLaurentPolynomials n) : L.j (L.Ψ r * f) = L.Ψ r * L.j f := by
  refine mul_left_cancel₀ (a := van n) (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun k m e => ?_) ?_
  · have := congrArg (·.coeff (e1 i)) (sub_eq_zero.1 e)
    simp [tv, coeff_monomial_weight, e1] at this
    simpa [(Finset.mem_Ioi.1 m).ne] using congrFun this i
  · rw [mul_left_comm, L.hj, L.hj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by rw [mul_left_comm, map_mul, L.inv r w.1 w.2, mul_smul_comm]
theorem Lat.px : L.Ψ B.x = ∑ i, tm (e1 i) := by rw [L.gn.1, es, Multiset.esymm, Multiset.powersetCard_one]; simp [tv, e1, List.sum_ofFn]
theorem Lat.jx (a : WeightLattice n) : L.Ψ B.x * L.j (tm a) = ∑ i, L.j (tm (a + e1 i)) := by rw [← L.j_psi_mul, mul_comm]; simp only [L.px, Finset.mul_sum, map_sum, monomial_add_weight]
theorem Lat.jy (a : WeightLattice n) : L.Ψ (B.s B.x) * L.j (tm a) = ∑ i, L.j (tm (a - e1 i)) := by
  rw [← L.j_psi_mul]; simp only [L.gn.2.1, L.px, Finset.sum_mul, map_sum, sub_eq_neg_add, monomial_add_weight, bar_monomial₂]
theorem Lat.exJ (a : WeightLattice n) : ∃ r, a ∈ L.BlockWeights₅ → L.Ψ r = L.j (tm a) ∧ ∃ u, r = B.b u ∨ r = -B.b u := by
  by_cases h : a ∈ L.BlockWeights₅
  · obtain ⟨u, h | h⟩ := h
    exacts [⟨_, fun _ => ⟨h, u, .inl rfl⟩⟩, ⟨_, fun _ => ⟨by rw [map_neg, h, neg_neg], u, .inr rfl⟩⟩]
  · exact ⟨0, fun k => absurd k h⟩
def Lat.J (a : WeightLattice n) : B.A := (L.exJ a).choose
variable {L} {a : WeightLattice n}
theorem Lat.pJ (h : a ∈ L.BlockWeights₅) : L.Ψ (L.J a) = L.j (tm a) := ((L.exJ a).choose_spec h).1
theorem Lat.bJ (h : a ∈ L.BlockWeights₅) : ∃ u, L.J a = B.b u ∨ L.J a = -B.b u := ((L.exJ a).choose_spec h).2
theorem Lat.inner_blockElement_self (h : a ∈ L.BlockWeights₅) : B.ip (L.J a) (L.J a) = 1 := by obtain ⟨u, e | e⟩ := Lat.bJ h <;> simp [e, ← innerHom_eq_inner] <;> simp [innerHom_eq_inner, ipb]
end Br
namespace Rho
variable {D : BasedRingWithPoints n} {L : D.Lat n} (R : Rho D L)
def G : WeightLaurentPolynomials n →+ WeightLaurentPolynomials n →+ ℝ := (AddMonoidHom.mul.compl₂ bar.toAddMonoidHom).compr₂ R.ρ
def N1 : D.A →+ D.A →+ ℝ := D.ipH.compr₂ (Int.castAddHom ℝ) - (R.G.comp L.Ψ.toAddMonoidHom).compl₂ L.Ψ.toAddMonoidHom
theorem G_eq (f g : WeightLaurentPolynomials n) : R.G f g = R.ρ (f * bar g) := rfl
theorem N1_eq (r t : D.A) : R.N1 r t = D.ip r t - R.G (L.Ψ r) (L.Ψ t) := rfl
theorem N1_eq' (r t : D.A) : R.N1 r t = D.ε (r * D.s t) - R.ρ (L.Ψ (r * D.s t)) := by rw [map_mul, L.gn.2.1]; rfl
theorem pG : IsSymmPosSemidef R.G := ⟨fun f g => by rw [G_eq, G_eq, ← R.sym, map_mul, bar_bar, mul_comm], fun f => by
  obtain ⟨c, p, h⟩ := R.lb
  by_cases e : f = 0
  exacts [by simp [e], p.le.trans (h f e)]⟩
theorem pt_sq {p} (m : p ∈ D.Pt) (r : D.A) : tr (p.1 (r * D.s r)) = (‖tr (p.1 r)‖ ^ 2 : ℝ) := by rw [map_mul, (D.pt p m).2.1, map_mul, tr_neg, Complex.mul_conj', Complex.ofReal_pow]
theorem pN : IsSymmPosSemidef R.N1 := ⟨fun r t => by rw [N1_eq, N1_eq, D.ipc, R.pG.1], fun r => by
  rw [N1_eq']; exact sub_nonneg.2 (R.dom _ fun p m => by rw [pt_sq m, Complex.ofReal_re]; positivity)⟩
theorem N1_mul {t : D.A} {c : ℕ} (h : ∀ p ∈ D.Pt, ‖tr (p.1 t)‖ ≤ c) (r : D.A) : R.N1 (t * r) (t * r) ≤ c ^ 2 * R.N1 r r := by
  have := R.dom ((c ^ 2 : ℕ) • (r * D.s r) - t * r * D.s (t * r)) fun p m => by
    rw [map_sub, map_sub, map_nsmul, map_nsmul, pt_sq m, pt_sq m, map_mul, map_mul, norm_mul, mul_pow, nsmul_eq_mul]
    norm_cast; push_cast
    exact sub_nonneg.2 (by gcongr; exact h p m)
  simp only [N1_eq', Br.ε, map_sub, map_nsmul, Finsupp.sub_apply, Finsupp.smul_apply] at this ⊢
  simp only [nsmul_eq_mul] at this; push_cast at this; linarith
theorem N1_x (r : D.A) : R.N1 (D.x * r) (D.x * r) ≤ n ^ 2 * R.N1 r r := R.N1_mul (fun p m => (D.pt p m).1 ▸ tr_le _) r
theorem N1_y (r : D.A) : R.N1 (D.s D.x * r) (D.s D.x * r) ≤ n ^ 2 * R.N1 r r := R.N1_mul (fun p m => by rw [(D.pt p m).2.1, (D.pt p m).1, adams_pointSum]; exact tr_le _) r
theorem form_unitary_mul {ω : D.A} (h : ω * D.s ω = 1) (r t : D.A) : R.N1 (ω * r) (ω * t) = R.N1 r t := by rw [N1_eq', N1_eq', map_mul D.s, mul_mul_mul_comm, h, one_mul]
def Far (e : ℝ) (g : ℤ) : Prop := ∀ σ, ∀ a ∈ DeepChamber σ g, ∀ c ∈ DeepChamber σ g, |R.G (L.j (tm a)) (L.j (tm c)) - if a = c then 1 else 0| ≤ e
theorem far {e : ℝ} (p : 0 < e) : ∃ g : ℕ, R.Far e g := by
  have q : (0 : ℝ) < Fintype.card L.W := by exact_mod_cast Fintype.card_pos
  obtain ⟨g, hg⟩ := ((Set.finite_iUnion fun w => Metric.tendsto_nhds.1 (R.u0 w) _ (div_pos p q)).image fun v => Finset.univ.sup fun i => (v i).natAbs).bddAbove
  refine ⟨g + 1, fun σ a m c k => ?_⟩
  rw [G_eq, R.gram, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1), R.u1, Pi.single_apply, if_congr (show a - c ∘ (1 : L.W).1.symm = 0 ↔ a = c from sub_eq_zero) rfl rfl, add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (e / Fintype.card L.W) fun w u => le_of_lt (by_contra fun z => ?_)).trans ?_)
  · have b := fun i => (Finset.le_sup (f := fun i => ((a - c ∘ w.1.symm) i).natAbs) (Finset.mem_univ i)).trans (hg ⟨_, Set.mem_iUnion.2 ⟨w, by simpa using z⟩, rfl⟩)
    refine Finset.ne_of_mem_erase u (Subtype.ext (inv_eq_one.1 (conj_eq_one_iff.1 ((Equiv.Perm.monotone_iff (σ⁻¹ * w.1⁻¹ * σ⁻¹⁻¹)).1 (monotone_iff_forall_lt.2 fun i j l => not_lt.1 fun y => ?_)))))
    have := m i j l; have := k _ _ y; have := b (σ i); have := b (σ j)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply, Pi.sub_apply, Function.comp_apply] at *
    omega
  · rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ q, mul_comm]; gcongr; exact Finset.card_le_univ _
variable {R} {e : ℝ} {g : ℤ} (F : R.Far e g) {σ : CoordinatePermutations n} {a c : WeightLattice n}
include F
theorem Far.N (h : a ∈ L.BlockWeights₅) (k : a ∈ DeepChamber σ g) : R.N1 (L.J a) (L.J a) ≤ e := by
  have := F σ a k a k
  rw [N1_eq, Br.Lat.inner_blockElement_self h, Br.Lat.pJ h]; rw [if_pos rfl, abs_le] at this; push_cast; linarith
theorem Far.pair {I K : Type} {s : Finset I} {t : Finset K} {a : I → WeightLattice n} {c : K → WeightLattice n} {r r' : D.A} {d : ℝ} (h : L.Ψ r = ∑ i ∈ s, L.j (tm (a i))) (h' : L.Ψ r' = ∑ i ∈ t, L.j (tm (c i)))
    (k : ∀ i ∈ s, a i ∈ DeepChamber σ g) (k' : ∀ i ∈ t, c i ∈ DeepChamber σ g) (m : R.N1 r r ≤ d) (m' : R.N1 r' r' ≤ d) (l : d + s.card * (t.card * e) < 1) : D.ip r r' = ∑ i ∈ s, ∑ j ∈ t, if a i = c j then 1 else 0 := by
  have x := R.pN.am r r'
  have y := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j v => F σ _ (k i u) _ (k' j v)))
  rw [N1_eq R r r', h, h', map_sum R.G, AddMonoidHom.finsetSum_apply] at x
  simp only [map_sum, Finset.sum_sub_distrib, nsmul_eq_mul] at x y
  refine sub_eq_zero.1 (Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 ?_))
  push_cast
  exact (abs_sub_le _ _ _).trans_lt ((add_le_add (by linarith) y).trans_lt l)
theorem Far.ort (l : 2 * e < 1) (h : a ∈ L.BlockWeights₅ ∩ DeepChamber σ g) (k : c ∈ L.BlockWeights₅ ∩ DeepChamber σ g) : D.ip (L.J a) (L.J c) = if a = c then 1 else 0 := by
  simpa using F.pair (s := {()}) (t := {()}) (a := fun _ => a) (c := fun _ => c) (by simp [Br.Lat.pJ h.1]) (by simp [Br.Lat.pJ k.1]) (fun _ _ => h.2) (fun _ _ => k.2) (F.N h.1 h.2) (F.N k.1 k.2) (by simpa [two_mul] using l)
omit F in
theorem uniq (R : Rho D L) {r t : D.A} (h : L.Ψ r = L.Ψ t) (l : 2 * R.N1 r r + 2 * R.N1 t t < 1) : r = t := sub_eq_zero.1 (D.eq_zero_of_ip_self_lt_one (by
  have := (R.pN.sub r t).trans_lt l
  rw [N1_eq, map_sub L.Ψ, h, sub_self, map_zero, sub_zero] at this; exact_mod_cast this))
theorem Far.rule {t : D.A} {f : Fin n → WeightLattice n} (x : ∀ r, R.N1 (t * r) (t * r) ≤ n ^ 2 * R.N1 r r) (y : L.Ψ t * L.j (tm a) = ∑ i, L.j (tm (f i))) (l : 4 * (n ^ 2 * e) < 1)
    (h : a ∈ L.BlockWeights₅ ∩ DeepChamber σ g) (k : ∀ i, f i ∈ L.BlockWeights₅ ∩ DeepChamber σ g) : t * L.J a = ∑ i, L.J (f i) := R.uniq (by simp only [map_mul, map_sum, Br.Lat.pJ h.1, y, Br.Lat.pJ (k _).1]) (by
  have := R.pN.sum (s := Finset.univ) fun i _ => F.N (k i).1 (k i).2
  have := (x _).trans (mul_le_mul_of_nonneg_left (F.N h.1 h.2) (sq_nonneg _))
  rw [Finset.card_fin] at *; linarith)
theorem Far.xr (l : 4 * (n ^ 2 * e) < 1) (h : a ∈ L.BlockWeights₅ ∩ DeepChamber σ g) (k : ∀ i, a + e1 i ∈ L.BlockWeights₅ ∩ DeepChamber σ g) : D.x * L.J a = ∑ i, L.J (a + e1 i) := F.rule R.N1_x (L.jx a) l h k
theorem Far.yr (l : 4 * (n ^ 2 * e) < 1) (h : a ∈ L.BlockWeights₅ ∩ DeepChamber σ g) (k : ∀ i, a - e1 i ∈ L.BlockWeights₅ ∩ DeepChamber σ g) : D.s D.x * L.J a = ∑ i, L.J (a - e1 i) := F.rule R.N1_y (L.jy a) l h k
theorem Far.omega_mul_blockElement {ω : D.A} (o : ω * D.s ω = 1) (o' : L.Ψ ω = tm 1) (l : 4 * e < 1) (h : a ∈ L.BlockWeights₅ ∩ DeepChamber σ g) (k : a + 1 ∈ L.BlockWeights₅) : ω * L.J a = L.J (a + 1) :=
  R.uniq (by rw [map_mul, Br.Lat.pJ h.1, Br.Lat.pJ k, ← L.j_psi_mul, o', monomial_add_weight, mul_comm]) (by
    have := F.N h.1 h.2
    have := F.N (σ := σ) k fun i j m => by have := h.2 i j m; simp only [Pi.add_apply, Pi.one_apply]; omega
    rw [R.form_unitary_mul o]; linarith)
end Rho
end UnramifiedPlaces.BasedRingRigidity
