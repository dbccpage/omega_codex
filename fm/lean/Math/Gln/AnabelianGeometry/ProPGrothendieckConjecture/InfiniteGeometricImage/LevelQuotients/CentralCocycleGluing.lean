import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions MulAction
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
section
variable {D X A : Type} [Group D] [MulAction D X] [Group A]
structure CentralCocycle (D X A : Type) [Group D] [MulAction D X] [Group A] where
  ω : D → D → X → A
  ce : ∀ g h x a, a * ω g h x = ω g h x * a
  o1 : ∀ g x, ω 1 g x = 1
  o2 : ∀ g x, ω g 1 x = 1
  co : ∀ g h k x, ω g h x * ω (g * h) k x = ω h k (g⁻¹ • x) * ω g (h * k) x
def CentralCocycle.P (_ : CentralCocycle D X A) := (X → A) × D
variable (C : CentralCocycle D X A)
instance : Group C.P where
  mul a b := (fun x => a.1 x * b.1 (a.2⁻¹ • x) * C.ω a.2 b.2 x, a.2 * b.2)
  one := (1, 1)
  inv a := (fun x => (C.ω a.2⁻¹ a.2 x)⁻¹ * (a.1 (a.2 • x))⁻¹, a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun x => show a.1 x * b.1 (a.2⁻¹ • x) * C.ω a.2 b.2 x * c.1 ((a.2 * b.2)⁻¹ • x) * C.ω (a.2 * b.2) c.2 x =
    a.1 x * (b.1 (a.2⁻¹ • x) * c.1 (b.2⁻¹ • a.2⁻¹ • x) * C.ω b.2 c.2 (a.2⁻¹ • x)) * C.ω a.2 (b.2 * c.2) x by
      rw [mul_inv_rev, mul_smul, mul_assoc _ (C.ω a.2 b.2 x), ← C.ce, ← mul_assoc, mul_assoc _ (C.ω a.2 b.2 x), C.co]; simp only [mul_assoc]) (mul_assoc a.2 _ _)
  one_mul a := Prod.ext (funext fun x => show 1 * a.1 ((1 : D)⁻¹ • x) * C.ω 1 a.2 x = _ by simp [C.o1]) (one_mul a.2)
  mul_one a := Prod.ext (funext fun x => show a.1 x * 1 * C.ω a.2 1 x = _ by simp [C.o2]) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun x => show (C.ω a.2⁻¹ a.2 x)⁻¹ * (a.1 (a.2 • x))⁻¹ * a.1 (a.2⁻¹⁻¹ • x) * C.ω a.2⁻¹ a.2 x = 1 by simp) (inv_mul_cancel a.2)
end
theorem tendsto_pow_prime_pow_one_of_proP {p : ℕ} {A : Type} [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (h : ProP p A) (a : A) : Tendsto (fun n : ℕ => a ^ p ^ n) atTop (𝓝 1) := fun U u => by
  obtain ⟨N, n1, n2, n3⟩ := V.exists_open_normal_subset₂ isOpen_interior (mem_interior_iff_mem_nhds.2 u)
  obtain ⟨e, k⟩ := h N n1 n2
  exact (eventually_ge_atTop e).mono fun n l => interior_subset (n3 (show a ^ p ^ n ∈ N by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, ← k]; exact pow_mem (N.pow_index_mem a) _))
theorem proP_multiplicative_padicInt₃ {p : ℕ} [Fact p.Prime] : ProP p (Multiplicative ℤ_[p]) := fun N o _ => by
  have := N.quotient_finite_of_isOpen o
  refine IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ?_
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const z.toAdd
  rw [zero_mul] at this
  exact (this.eventually_mem (o.mem_nhds (one_mem N))).exists.imp fun n m => (QuotientGroup.eq_one_iff (z ^ p ^ n)).2 (by convert (m : Multiplicative.ofAdd _ ∈ N); rw [← Nat.cast_pow, ← nsmul_eq_mul]; rfl)
theorem gl_up {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) {X A : Type} [MulAction M.Y.Q X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul M.Y.Q X] [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (pr : ProP p A) (C : CentralCocycle M.Y.Q X A)
    (c : ∀ x, Continuous fun z : _ × _ => C.ω z.1 z.2 x) (u : M.Q → X → A) (b : _ → X → A) (cu : Continuous u) (u1 : ∀ g h x, u (g * h) x = u g x * u h ((M.i g)⁻¹ • x) * C.ω (M.i g) (M.i h) x)
    (u2 : ∀ g h x, C.ω (M.i' g) (M.i' h) x = 1) (b0 : b M.o = 1) (b1 : ∀ k x, u (M.x k) x * b k ((M.i (M.x k))⁻¹ • x) * C.ω (M.i (M.x k)) (M.t k) x = b k x * C.ω (M.t k) (M.i' (M.x k)) x) :
    ∃ H : M.Y.Q → X → A, Continuous H ∧ (∀ g h x, H (g * h) x = H g x * H h (g⁻¹ • x) * C.ω g h x) ∧ (∀ z, H (M.i z) = u z ∧ H (M.i' z) = 1) ∧ ∀ k, H (M.t k) = b k := by
  obtain ⟨d1, -, d2, d3, -, -, -, d4, d5, d6, -⟩ := M.dbl
  let _ : TopologicalSpace C.P := instTopologicalSpaceProd
  have : CompactSpace C.P := inferInstanceAs (CompactSpace (_ × _))
  have : T2Space C.P := inferInstanceAs (T2Space (_ × _))
  have : TotallyDisconnectedSpace C.P := inferInstanceAs (TotallyDisconnectedSpace (_ × _))
  have ev : Continuous fun z : (X → A) × X => z.1 z.2 := continuous_prod_of_discrete_right.2 continuous_apply
  have : IsTopologicalGroup C.P :=
    { continuous_mul := .prodMk (continuous_pi fun x => (((continuous_apply x).comp continuous_fst.fst).mul (ev.comp (continuous_snd.fst.prodMk (continuous_fst.snd.inv.smul continuous_const)))).mul
        ((c x).comp (continuous_fst.snd.prodMk continuous_snd.snd))) (continuous_fst.snd.mul continuous_snd.snd)
      continuous_inv := .prodMk (continuous_pi fun x => ((c x).comp (continuous_snd.inv.prodMk continuous_snd)).inv.mul (ev.comp (continuous_fst.prodMk (continuous_snd.smul continuous_const))).inv) continuous_snd.inv }
  let π : C.P →* M.Y.Q := .mk' Prod.snd fun _ _ => rfl
  let j : (X → A) →* C.P := .mk' (·, 1) fun a a' => Prod.ext (funext fun x => show _ = a x * a' ((1 : M.Y.Q)⁻¹ • x) * C.ω 1 1 x by simp [C.o1]) (one_mul 1).symm
  have P : ProP p C.P := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ?_
    obtain ⟨e, k⟩ := d1 (N.map π) (isOpenMap_snd _ o) (n.map π Prod.snd_surjective)
    obtain ⟨y, m, w⟩ := @Subgroup.pow_index_mem _ _ _ (n.map π Prod.snd_surjective) z.2
    have q : j (y⁻¹ * z ^ p ^ e).1 = y⁻¹ * z ^ p ^ e := Prod.ext rfl (show 1 = π (y⁻¹ * z ^ p ^ e) by rw [map_mul, map_inv, w, k, map_pow]; exact (inv_mul_cancel _).symm)
    obtain ⟨s, r⟩ := ((((Continuous.prodMk_left (1 : M.Y.Q)).tendsto 1).comp (tendsto_pi_nhds.2 fun x => tendsto_pow_prime_pow_one_of_proP pr ((y⁻¹ * z ^ p ^ e).1 x))).eventually_mem (o.mem_nhds (one_mem N))).exists
    have := (QuotientGroup.eq_one_iff _).2 (show j (_ ^ p ^ s) ∈ N from r)
    rw [map_pow, q, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem m), one_mul, QuotientGroup.mk_pow, ← pow_mul, ← pow_add] at this
    exact ⟨_, this⟩
  obtain ⟨h, ⟨h1, h2, h3, h4⟩, -⟩ := d6 C.P P (.mk' (fun z => (u z, M.i z)) fun g h => Prod.ext (funext (u1 g h)) (map_mul M.i g h))
    (.mk' (fun z => (1, M.i' z)) fun g h => Prod.ext (funext fun x => show 1 = 1 * 1 * _ by simp [u2]) (map_mul M.i' g h)) (fun k => (b k, M.t k)) (cu.prodMk d2) (continuous_const.prodMk d3) (Prod.ext b0 d4)
    fun k => eq_mul_inv_of_mul_eq (Prod.ext (funext fun x => (b1 k x).trans (congrArg (· * _) (mul_one _).symm)) (mul_eq_of_eq_mul_inv (d5 k)))
  have : π.comp h = .id _ := (d6 _ d1 M.i M.i' M.t d2 d3 d4 d5).unique ⟨continuous_snd.comp h1, fun z => congrArg π (h2 z), fun z => congrArg π (h3 z), fun z => congrArg π (h4 z)⟩ ⟨continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have e : ∀ g, (h g).2 = g := DFunLike.congr_fun this
  exact ⟨fun g => (h g).1, continuous_fst.comp h1, fun g k x => (congrFun (congrArg Prod.fst (map_mul h g k)) x).trans (show _ * (h k).1 ((h g).2⁻¹ • x) * C.ω (h g).2 (h k).2 x = _ by rw [e, e]),
    fun z => ⟨congrArg Prod.fst (h2 z), congrArg Prod.fst (h3 z)⟩, fun k => congrArg Prod.fst (h4 k)⟩
theorem primitive_surfaceRelation_eq_sum {G R : Type} [Group G] [CommRing R] {f m H : G → R} (a1 : ∀ x y, f (x * y) = f x + f y) (a3 : ∀ x y, H (x * y) = H x + H y + f x * m y) {h} (a b : Fin h → G) :
    H (ProPGrothendieck.rel a b) = ∑ i, (f (a i) * m (b i) - f (b i) * m (a i)) := by
  have k : ∀ x y, f (x * y * x⁻¹ * y⁻¹) = 0 ∧ H (x * y * x⁻¹ * y⁻¹) = f x * m y - f y * m x := fun x y => by
    have i := a1 (x * y * x⁻¹ * y⁻¹) (y * x)
    have j := a3 (x * y * x⁻¹ * y⁻¹) (y * x)
    rw [show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group] at i j
    have : f (x * y * x⁻¹ * y⁻¹) = 0 := by linear_combination a1 x y - i - a1 y x
    exact ⟨this, by rw [this] at j; linear_combination a3 x y - j - a3 y x⟩
  unfold ProPGrothendieck.rel
  induction h with
  | zero => simpa using (k 1 1).2
  | succ h ih => rw [List.ofFn_succ, List.prod_cons, a3, (k _ _).1, (k _ _).2, ih, Fin.sum_univ_succ, zero_mul, add_zero]
theorem gl_holds {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) (l : MarkedLevel M) (W : Subgroup M.Y.Q) [W.Normal] (o : IsOpen (W : Set M.Y.Q)) (e : W.comap M.i = l.O.toSubgroup) : ∃ ρ : W →* l.Y.Q, Continuous ρ ∧
    (∀ (u : l.O.toSubgroup) (w : W), w.1 = M.i u → ρ w = l.q u) ∧ (∀ d z (w : W), (∀ q, d * M.i q ∉ W) → w.1 = d * M.i z * d⁻¹ → ρ w = 1) ∧ ∀ (f : l.Y.Q → ℤ_[p]) (m : M.Y.Q → ℤ_[p]), IsZeroExtendedHom ⊤ f → IsZeroExtendedHom W m → (∀ z, m (M.i z) = 0) →
      ∀ h (a b : Fin h → W), ProPGrothendieck.rel a b = 1 → ∑ i, (f (ρ (a i)) * m (b i) - f (ρ (b i)) * m (a i)) = 0 := by
  have := QuotientGroup.discreteTopology o
  have : MeasureValuedCocycles.Pf l.Y.Q := {}
  have ci := M.dbl.2.2.1
  let S : M.Y.Q ⧸ W → Prop := fun x => ∃ z, (M.i z : M.Y.Q ⧸ W) = x
  have S1 : ∀ z x, S x → S (M.i z • x) := by rintro z _ ⟨y, rfl⟩; exact ⟨z * y, by rw [map_mul]; rfl⟩
  have S2 : ∀ z x, S ((M.i z)⁻¹ • x) ↔ S x := fun z x => ⟨fun h => by simpa using S1 z _ h, map_inv M.i z ▸ S1 _ x⟩
  have : ∀ y : M.Q, ∃ σ : _ → M.Q, ∀ x, S x → (M.i (σ x) : M.Y.Q ⧸ W) = x ∧ σ ((M.i y)⁻¹ • x) * (σ x)⁻¹ ∈ Subgroup.zpowers y := fun y => by
    let R := orbitRel ((Subgroup.zpowers y).map M.i) (M.Y.Q ⧸ W)
    choose! s hs using fun x (h : S x) => h
    choose g g1 g2 using fun x => (Quotient.mk_out' (s₁ := R) x).elim fun ⟨_, g, a, rfl⟩ b => (⟨g, a, b⟩ : ∃ g ∈ Subgroup.zpowers y, M.i g • x = (Quotient.mk'' x : Quotient R).out)
    refine ⟨fun x => (g x)⁻¹ * s (Quotient.mk'' x : Quotient R).out, fun x h => ⟨?_, ?_⟩⟩
    · rw [map_mul, map_inv]
      exact inv_smul_eq_iff.2 ((hs _ (g2 x ▸ S1 _ x h)).trans (g2 x).symm)
    · beta_reduce
      rw [show (Quotient.mk'' ((M.i y)⁻¹ • x) : Quotient R) = Quotient.mk'' x from Quotient.sound' ⟨(⟨_, y, Subgroup.mem_zpowers y, rfl⟩ : Subgroup.map _ _)⁻¹, rfl⟩]
      simpa [mul_assoc] using mul_mem (inv_mem (g1 _)) (g1 x)
  choose σ hσ using fun k => this (M.x k)
  have mO : ∀ k k' g x, S x → (σ k x)⁻¹ * g * σ k' ((M.i g)⁻¹ • x) ∈ l.O.toSubgroup := fun k k' g x h => e.le (show M.i _ ∈ W by
    rw [mul_assoc, map_mul, map_inv, map_mul, ← QuotientGroup.eq, (hσ k x h).1]
    exact ((congrArg (M.i g • ·) (hσ k' _ ((S2 g x).2 h)).1).trans (smul_inv_smul _ _)).symm)
  let v k k' g x := if h : S x then l.q ⟨_, mO k k' g x h⟩ else 1
  have v1 : ∀ k k' k'' g h x, v k k'' (g * h) x = v k k' g x * v k' k'' h ((M.i g)⁻¹ • x) := fun k k' k'' g h x => by
    by_cases s : S x
    · simp only [v, dif_pos s, dif_pos ((S2 g x).2 s), ← map_mul l.q]
      exact congrArg _ (Subtype.ext (by simp [mul_assoc, mul_smul]))
    · simp only [v, dif_neg s, dif_neg (mt (S2 g x).1 s), one_mul]
  have v2 : ∀ k x, v k k (M.x k) x = 1 := fun k x => dite_eq_right_iff.2 fun s => l.ker.ge (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 ⟨_, .inr ⟨k, (σ k x)⁻¹, rfl⟩, subset_closure
    ((mul_mem (Subgroup.mem_zpowers _) (hσ k x s).2).imp fun n w => by simp only [conj_zpow, w]; simp [mul_assoc])⟩)
  obtain ⟨c, c1, c2, c3, c4⟩ := gl_up M (C.proP_surfaceGroup l.Y) ⟨1, by simp, by simp, by simp, by simp⟩ (fun _ => continuous_const) (v M.o M.o) (fun k => v M.o k 1) (continuous_pi fun x => by
      by_cases s : S x
      · simp only [v, dif_pos s]
        exact l.con.comp (((continuous_const_mul _).mul ((continuous_of_discreteTopology (f := σ M.o)).comp (ci.inv.smul continuous_const))).subtype_mk fun g => mO _ _ g x s)
      · simp only [v, dif_neg s]; exact continuous_const) (fun g h x => (v1 _ _ _ g h x).trans (mul_one _).symm) (fun _ _ _ => rfl) (funext fun x => by simpa using v1 M.o M.o M.o 1 1 x)
    fun k x => congrArg (· * 1) ((v1 _ _ _ _ _ _).symm.trans <| show v M.o k (M.x k * 1) x = v M.o k 1 x by rw [mul_one, ← one_mul (M.x k), v1 _ k, v2, mul_one])
  replace c2 : ∀ g h x, c (g * h) x = c g x * c h (g⁻¹ • x) := fun g h x => (c2 g h x).trans (mul_one _)
  have c0 : ∀ x, c 1 x = 1 := fun x => by simpa using c2 1 1 x
  have fx : ∀ w ∈ W, w⁻¹ • (1 : M.Y.Q ⧸ W) = 1 := fun w m => (QuotientGroup.eq_one_iff _).2 (mul_mem (inv_mem m) (one_mem W))
  have s1 : S 1 := ⟨1, by simp⟩
  let r : l.O.toSubgroup := ⟨σ M.o 1, e.le ((QuotientGroup.eq_one_iff (M.i _)).1 (hσ M.o _ s1).1)⟩
  refine ⟨(MulAut.conj (l.q r)).toMonoidHom.comp (.mk' (fun w => c w 1) fun x y => (c2 x y 1).trans (by rw [fx _ x.2])), show Continuous fun w : W => l.q r * c w 1 * (l.q r)⁻¹ by fun_prop, fun u w k => ?_, fun d z w n k => ?_,
    fun f m hf hm m0 h a b k => ?_⟩
  · show l.q r * c w 1 * (l.q r)⁻¹ = _
    simp only [k, (c3 _).1, v, dif_pos s1, ← map_inv l.q, ← map_mul l.q]
    exact congrArg _ (Subtype.ext (by simp [r, fx _ (k ▸ w.2), mul_assoc]))
  · have := c2 w d 1
    rw [fx _ w.2, k, inv_mul_cancel_right, c2, (c3 z).1, show v _ _ z _ = 1 from dif_neg fun ⟨q, t⟩ => n q (by simpa using QuotientGroup.eq.1 t.symm), mul_one, right_eq_mul, ← k] at this
    exact (map_eq_one_iff _ (MulAut.conj _).injective).2 this
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  have fa := fun x y => hf.2.2 x trivial y trivial
  have f1 : f 1 = 0 := by simpa using fa 1 1
  let s x : M.Y.Q := if S x then M.i (σ M.o x) else x.out
  have s2 : ∀ x, (s x : M.Y.Q ⧸ W) = x := fun x => by by_cases t : S x <;> simp [s, t, hσ]
  have s3 : ∀ g x, (s x)⁻¹ * g * s (g⁻¹ • x) ∈ W := fun g x => by rw [mul_assoc, ← QuotientGroup.eq, s2]; exact ((congrArg (g • ·) (s2 _)).trans (smul_inv_smul _ _)).symm
  let μ g x := m ((s x)⁻¹ * g * s (g⁻¹ • x))
  have μ1 : ∀ g h x, μ (g * h) x = μ g x + μ h (g⁻¹ • x) := fun g h x => Eq.trans (congrArg m (by simp [mul_assoc, mul_smul])) (hm.2.2 _ (s3 g x) _ (s3 h _))
  have μ0 : ∀ x, μ 1 x = 0 := fun x => by simpa using μ1 1 1 x
  have μ2 : ∀ k g z x, f (v M.o k g x) * μ (M.i z) ((M.i g)⁻¹ • x) = 0 := fun k g z x => by
    by_cases t : S x
    · simp only [μ, s, S2, t, if_true]; rw [← map_inv M.i (σ _ _), ← map_mul, ← map_mul, m0, mul_zero]
    · simp only [v, dif_neg t, f1, zero_mul]
  have cμ : Continuous fun z : M.Y.Q × _ => μ z.1 z.2 := have : Continuous s := continuous_of_discreteTopology; hm.1.comp (by fun_prop)
  obtain ⟨H, -, H1, -⟩ := gl_up M (A := Multiplicative ℤ_[p]) proP_multiplicative_padicInt₃ ⟨fun g h x => .ofAdd (f (c g x) * μ h (g⁻¹ • x)), fun _ _ _ _ => mul_comm _ _, by simp [c0, f1], by simp [μ0], fun g h k x => by
      simp only [← ofAdd_add, c2, fa, μ1, mul_inv_rev, mul_smul]; congr 1; ring⟩ (fun x => (hf.1.comp ((continuous_apply x).comp (c1.comp continuous_fst))).mul (cμ.comp (continuous_snd.prodMk (continuous_fst.inv.smul continuous_const))))
    1 (fun k x => .ofAdd (f (c (M.t k) x) * μ (M.t k) x)) continuous_const (fun g h x => by simp [(c3 g).1, μ2]) (fun g h x => by simp [(c3 g).2, f1]) (funext fun x => by simp [M.dbl.2.2.2.2.2.2.2.1, μ0]) fun k x => by
      have t := mul_eq_of_eq_mul_inv (M.dbl.2.2.2.2.2.2.2.2.1 k)
      have i := congrArg (fun g => f (c g x)) t
      have j := congrArg (μ · x) t
      have q := μ2 k 1 (M.x k) x
      simp only [c2, fa, μ1, (c3 _).2, Pi.one_apply, f1, map_one, inv_one, one_smul, ← c4] at i j q
      simp only [Pi.one_apply, one_mul, ← ofAdd_add]
      congr 1
      linear_combination μ (M.t k) ((M.i (M.x k))⁻¹ • x) * i + f (c (M.t k) x) * j - q
  have w1 : s 1 ∈ W := (QuotientGroup.eq_one_iff _).1 (s2 1)
  have := fun h => primitive_surfaceRelation_eq_sum (h := h) (f := fun w : W => f (l.q r * c w 1 * (l.q r)⁻¹)) (m := fun w => m w) (H := fun w => (H w 1).toAdd) (fun x y => by rw [← fa, Subgroup.coe_mul, c2, fx _ x.2]; congr 1; group) (fun x y => by
    have i := fa (l.q r * c x 1 * (l.q r)⁻¹) (l.q r)
    have j := hm.2.2 _ w1 _ (s3 y 1)
    rw [inv_mul_cancel_right, fa, add_comm, add_left_inj] at i
    rw [fx _ y.2, mul_assoc, mul_inv_cancel_left, hm.2.2 _ y.2 _ w1, add_comm, add_right_inj, ← mul_assoc] at j
    rw [← i, j, Subgroup.coe_mul, H1, fx _ x.2]
    simp only [toAdd_mul, toAdd_ofAdd, μ, fx _ x.2, fx _ y.2])
  exact (this h a b).symm.trans (k ▸ this 0 Fin.elim0 Fin.elim0)
end ProPGrothendieck.SO.M
