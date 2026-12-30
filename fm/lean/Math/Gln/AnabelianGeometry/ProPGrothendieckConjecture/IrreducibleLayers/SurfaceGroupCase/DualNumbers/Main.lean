import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.LogarithmFixedFunctional
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.DualNumbers.FirstOrderVanishing

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions DualNumber TrivSqZeroExt ProPGrothendieck.SurfaceGroupOuterActions.C MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm mu)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {N O : Subgroup X.Q}
theorem mem_of_action_mem (s : IsOpenActionStableSubgroup N) (u : X.E) {q} (h : X.κ u q ∈ N) : q ∈ N := by simpa using s.2 u⁻¹ _ h
theorem additive_comp_action (s : IsOpenActionStableSubgroup N) (u : X.E) {f : X.F} (h : IsZeroExtendedHom N f) : IsZeroExtendedHom N (f ∘ X.κ u) :=
  ⟨h.1.comp (continuous_kappa_apply₅ u), fun _ m => h.2.1 _ (mt (mem_of_action_mem s u) m), fun a m b n => (congrArg f (map_mul _ a b)).trans (h.2.2 _ (s.2 u a m) _ (s.2 u b n))⟩
theorem classTwoFunction_fixed_by_prime_power (dp : DepthOfPowerClasses) (s : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup N) {y : X.Q} (m : y ∈ N) {e : X.E} (z : LogKillsPowerClasses y e) : ∃ k, ∀ f a b a' b' : X.F, isClassTwoFunction N f a b a' b' →
    (∀ (j : ℕ) w, w = X.κ (e ^ j) y → a w = 0 ∧ b w = 0 ∧ a' w = 0 ∧ b' w = 0) → f (X.κ (e ^ p ^ k) y) = f y := by
  have t := St_of_Cr s
  obtain ⟨k, hk⟩ := fixed_by_prime_power_of_log_eq_zero t e y
  refine ⟨k, fun f a b a' b' q h => hk f (polynomial_three_of_isClassTwoFunction s.1 q) fun j => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h j _ rfl
  generalize e ^ j = u at h1 h2 h3 h4
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := q
  have q : isClassTwoFunction N (f ∘ X.κ u) _ _ _ _ := ⟨additive_comp_action t u q1, additive_comp_action t u q2, additive_comp_action t u q3, additive_comp_action t u q4, q5.comp (continuous_kappa_apply₅ u), fun _ m => q6 _ (mt (mem_of_action_mem t u) m),
    fun a m b n => (congrArg f (map_mul _ a b)).trans (q7 _ (t.2 u a m) _ (t.2 u b n))⟩
  exact dp p X N y e _ 2 ![b ∘ X.κ u, b' ∘ X.κ u] ![a ∘ X.κ u, a' ∘ X.κ u] s m z (polynomial_three_of_isClassTwoFunction s.1 q) (Fin.forall_fin_two.2 ⟨⟨q.2.1, q.1, h2, h1⟩, q.2.2.2.1, q.2.2.1, h4, h3⟩)
    fun a m b n => (q.2.2.2.2.2.2 a m b n).trans (by simp [add_assoc])
theorem exists_additive_zmod_ker_le_character_ker (o : IsOpen (O : Set X.Q)) (ψ : O →* ℂ_[p]) (c : Continuous ψ) {n : ℕ} (h : ∀ v, ψ v ^ p ^ n = 1) : ∃ f : X.Q → ZMod (p ^ n), IsZeroExtendedHom O f ∧ ∀ v : O, f v = 0 → ψ v = 1 := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have z' := z.isUnit_unit (NeZero.ne _)
  let i := z'.zmodEquivZPowers
  let t : O →* Subgroup.zpowers _ := ψ.toHomUnits.codRestrict _ fun v => z'.zpowers_eq.ge (Units.ext (by simpa using h v))
  have l : IsLocallyConstant t := (IsLocallyConstant.iff_isOpen_fiber_apply.2 fun v => by
    have f : ({x : ℂ_[p] | x ^ p ^ n = 1} \ {ψ v}).Finite := ((Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.subset fun x m => (Polynomial.mem_nthRoots (NeZero.pos _)).2 m).sdiff
    convert (f.isClosed.preimage c).isOpen_compl
    ext w
    simp [h, t, Subtype.ext_iff, Units.ext_iff])
  obtain ⟨f, a, b⟩ := exists_extension_of_continuous_additive₂ o (f := fun v => i.symm (.ofMul (t v))) (l.comp fun s => i.symm (.ofMul s)).continuous fun u v => by simp
  refine ⟨f, a, fun v e => ?_⟩
  rw [b, map_eq_zero_iff _ i.symm.injective] at e
  exact congrArg (fun s => (s.toMul.1 : ℂ_[p])) e
theorem exists_continuous_extension_by_zero₂ (o : IsOpen (N : Set X.Q)) (h : N ≤ O) {g : O → ℂ_[p]} (c : Continuous g) : ∃ f : X.F, Continuous f ∧ (∀ q ∉ N, f q = 0) ∧ ∀ v : O, v.1 ∈ N → f v = g v := by
  classical
  refine ⟨fun y => if m : y ∈ N then g ⟨y, h m⟩ else 0, continuous_iff_continuousAt.2 fun y => ?_, fun x h => dif_neg h, fun y m => dif_pos m⟩
  by_cases m : y ∈ N
  · exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ((c.comp (continuous_inclusion h)).congr fun z => (dif_pos (c := z.1 ∈ N) (t := fun m => g ⟨z, h m⟩) z.2).symm)) (o.mem_nhds m)
  · exact ContinuousOn.continuousAt (continuousOn_const.congr fun z hz => dif_neg hz) ((N.isClosed_of_isOpen o).isOpen_compl.mem_nhds m)
theorem fixedClassGivesDirection_of (fx : FX) (jm : SurfaceCohomologyMatrixStatement) (ly : AbelianTowerOverLayer) (dp : DepthOfPowerClasses) : FixedClassGivesDirection := by
  rintro p _ X G - hj hk O h x χ y l hO hx hD hF Ψ cΨ - ⟨ty, n, hn⟩ e2 k hT A γ hA e
  obtain ⟨f1, f2, f3, -⟩ := layer_statement_on_frame fx hj hk hO hx
  obtain ⟨⟨J, t, δ, jt⟩, j2⟩ := layer_statement_on_frame jm hj hk hO hx k hT
  obtain ⟨-, kb, -⟩ := layer_statement_on_frame (surfaceFoxMatrixProducts_of fx) hj hk hO hx
  obtain ⟨⟨u, hu, k1⟩, k2⟩ := as_to.1 hT
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO.1).isCompact
  let ψ : O →* ℂ_[p] := ⟨⟨fun v => (Ψ v⁻¹).fst, by simp⟩, fun a b => by simp [mul_comm]⟩
  have cψ : Continuous ψ := TrivSqZeroExt.continuous_fst.comp (cΨ.comp continuous_inv)
  have e1 : ∀ v, (Ψ v).fst * ψ v = 1 := fun v => (fst_mul _ _).symm.trans (by rw [← map_mul]; simp)
  have ψy : ψ y ≠ 1 := fun a => ty (by simpa [a] using e1 y)
  obtain ⟨ev, cev, rfl⟩ := f3 Ψ cΨ
  obtain ⟨ev', cev', w⟩ := f3 ((inlHom _ _).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp cψ)
  let E := (fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev'
  have cE : Continuous E := TrivSqZeroExt.continuous_fst.comp cev'
  have hE : ψ = E.toMonoidHom.comp χ := MonoidHom.ext fun v => (congrArg fst (DFunLike.congr_fun w v) :).symm
  have Eχ : ∀ v, ψ v = E (χ v) := DFunLike.congr_fun hE
  have EX : E ∘ MvPowerSeries.X = fun i => ψ (x i) - 1 := funext fun i => by simp [Eχ, hx.2.2.2]
  obtain ⟨i, hi⟩ : ∃ i, E (MvPowerSeries.X i) ≠ 0 := by
    by_contra! a
    obtain ⟨α, -, b⟩ := f1 y
    exact ψy (by simpa [a, Eχ, sub_eq_zero] using congrArg E b.symm)
  obtain ⟨b'⟩ := (j2 J t δ jt _ E ψ cE hE ⟨i, hi.isUnit⟩).1
  obtain ⟨b⟩ := (j2 J t δ jt _ ev _ cev rfl ⟨i, isUnit_iff_isUnit_fst.2 (Ne.isUnit fun a => hi ((congrFun EX i).trans (by simpa [hx.2.2.2, a, sub_eq_zero] using e1 (x i))))⟩).1
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at e
  have ck : Continuous k := continuous_induced_rng.2 (((continuous_kappa_apply₅ u).comp continuous_subtype_val).congr fun y => (k1 y).symm)
  have mk : ∀ u v, k (u * v) = k u * k v := fun u v => Subtype.ext (by simp [k1])
  have ek : ∀ v, χ (k v * v⁻¹) = 1 := fun v => (kb _).2.1.2 fun l cl => by simp [k2 l cl]
  have kψ : ∀ v, ψ (k v) = ψ v := fun v => by rw [← inv_mul_cancel_right (k v) v, map_mul, Eχ, ek, map_one, one_mul]
  have ho : ∀ f : X.F, IsZeroExtendedHom O f → isContinuousAdditiveMap fun v : O => f v := fun f a => ⟨a.1.comp continuous_subtype_val, fun u v => a.2.2 _ u.2 _ v.2⟩
  have ka : ∀ m : O → ℂ_[p], isContinuousAdditiveMap m → (∀ v, m (k v) = m v) ∧ mu ((fun v : O => l v) ∘ x) (m ∘ x) = m y := fun m a => by
    obtain ⟨f, c, d⟩ := exists_extension_of_continuous_additive₂ hO.1 a.1 a.2
    exact ⟨fun v => by rw [← inv_mul_cancel_right (k v) v, a.2, ← d, (kb _).2.2.1 (ek v) f c, zero_add], by simpa only [d, Function.comp_def] using hD.2 f c⟩
  obtain ⟨m₀, hm, m0⟩ : ∃ m : X.F, IsZeroExtendedHom O m ∧ m y ≠ 0 := by
    by_contra! a
    exact ψy (by rw [Eχ, (kb y).2.2.2 a, map_one])
  have z : LogKillsPowerClasses y.1 u := by
    simpa using hF u hu (fun f a => funext fun q => by
      by_cases m : q ∈ O
      · exact (congrArg f (k1 ⟨q, m⟩).symm).trans ((ka _ (ho f a)).1 ⟨q, m⟩)
      · exact (a.2.1 _ (mt (mem_of_action_mem (St_of_Cr hO) u) m)).trans (a.2.1 q m).symm) 1 (one_mem _) fun f _ => by simp
  obtain ⟨c, hc⟩ := ly p X O hO
  obtain ⟨N, n1, n2, -⟩ := hc n
  obtain ⟨θ, θ1, θ2⟩ := exists_additive_zmod_ker_le_character_ker hO.1 ψ cψ fun v => hn v⁻¹
  have ψN : ∀ v : O, v.1 ∈ N → ψ v = 1 := fun v m => θ2 v (((n1 _).1 m).2 θ θ1)
  have pw : ∀ (B : Type) [AddCommGroup B] (f : O → B), (∀ u v, f (u * v) = f u + f v) → ∀ v, f (v ^ p ^ n) = p ^ n • f v := fun B _ f a v =>
    map_pow (MonoidHom.mk' (M := O) (G := Multiplicative B) f a) v _
  have yN : ∀ v : O, (v ^ p ^ n).1 ∈ N := fun v => (n1 _).2 ⟨Subtype.prop _, fun f a => (pw _ (fun v : O => f v) (fun u v => a.2.2 _ u.2 _ v.2) v).trans (by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])⟩
  obtain ⟨K, hK⟩ := classTwoFunction_fixed_by_prime_power dp n2 (yN y) (e := u) fun O' i f a c => by rw [Subgroup.coe_pow, ← pow_mul, ← pow_add]; exact z O' _ f a c
  have kj : ∀ j v, (k^[j] v).1 = X.κ (u ^ j) v := fun j v => by
    induction j with
    | zero => simp
    | succ j i => rw [Function.iterate_succ_apply', k1, i, pow_succ', map_mul]; rfl
  have kp : ∀ j, k^[j] (y ^ p ^ n) = k^[j] y ^ p ^ n := fun j => Subtype.ext (by simp [kj])
  have ky : ∀ j, ψ (k^[j] y) - 1 ≠ 0 := fun j => sub_ne_zero.2 ((congrFun (Function.iterate_invariant (funext kψ) j) y).trans_ne ψy)
  have v1 : ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ j, c (k^[j] (y ^ p ^ n)) = 0 := fun c m j => by
    have := congrArg c (pow_mul_comm' (k^[j] y) (p ^ n))
    rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, (continuous_and_cocycle_of_mem_Zc₂ m).2, ψN _ (yN _), ← kp] at this
    exact mul_left_cancel₀ (ky j) (by linear_combination -this)
  have v2 : ∀ a, isContinuousRightCocycle ψ a → ∀ j, a (k^[j] (y ^ p ^ n)) = 0 := fun c m j => by
    have := congrArg c (pow_mul_comm' (k^[j] y) (p ^ n))
    rw [m.2, m.2, ψN _ (yN _), ← kp] at this
    exact mul_left_cancel₀ (ky j) (by linear_combination this)
  let Φ : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ((p : ℂ_[p]) ^ K * p ^ n)⁻¹ • ∑ j ∈ Finset.range (p ^ K), .proj (k^[j] (y ^ p ^ n))
  have hΦ : ∀ f, Φ f = ((p : ℂ_[p]) ^ K * p ^ n)⁻¹ * ∑ j ∈ Finset.range (p ^ K), f (k^[j] (y ^ p ^ n)) := fun f => by simp [Φ]
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine snd_eq_zero_of_det_trace_on_cohomology (proP_of_isOpen_subgroup₅ X.pro hO.1) hx.2.1 cψ (fun w a => hE ▸ (f2 _ E cE w).1 (EX ▸ a)) (ho l hD.1) (ho _ hm) ((ka _ (ho _ hm)).2.trans_ne m0) e1 e2 ck mk kψ (ka _ (ho l hD.1)).1 (ka _ (ho _ hm)).1
    Φ (fun m a => ?_) (fun c a => by simp [hΦ, v1 c a]) (fun c a => by simp [hΦ, v2 c a]) (fun f a a' r r' c s c' s' cf hf => ?_) b b' A hA γ e
  · have : ∀ j v, m (k^[j] v) = m v := fun j => congrFun (Function.iterate_invariant (funext (ka m a).1) j)
    simp only [hΦ, this, pw _ m a.2, (ka m a).2]
    simp
    field_simp
  have NO : N ≤ O := fun _ m => ((n1 _).1 m).1
  have ex : ∀ g : O → ℂ_[p], Continuous g → (∀ a b : O, a.1 ∈ N → b.1 ∈ N → g (a * b) = g a + g b) → ∃ f, IsZeroExtendedHom N f ∧ ∀ v : O, v.1 ∈ N → f v = g v := fun g a b => by
    obtain ⟨f, c, d, e⟩ := exists_continuous_extension_by_zero₂ n2.1 NO a
    exact ⟨f, ⟨c, d, fun s i t j => (e (⟨s, NO i⟩ * ⟨t, NO j⟩) (mul_mem i j)).trans (by rw [b _ _ i j, ← e _ i, ← e _ j])⟩, e⟩
  have x1 := fun c (m : c ∈ ContinuousTwistedCocycles ψ) => ex c (continuous_and_cocycle_of_mem_Zc₂ m).1 fun a b i _ => by rw [(continuous_and_cocycle_of_mem_Zc₂ m).2, ψN a i, one_mul]
  have x2 := fun c (m : isContinuousRightCocycle ψ c) => ex c m.1 fun a b _ i => by rw [m.2, ψN b i, mul_one, add_comm]
  obtain ⟨A1, a1, a2⟩ := x2 a r
  obtain ⟨A2, b1, b2⟩ := x2 a' r'
  obtain ⟨C1, c1, c2⟩ := x1 c s
  obtain ⟨C2, d1, d2⟩ := x1 c' s'
  obtain ⟨F, g1, g2, g3⟩ := exists_continuous_extension_by_zero₂ n2.1 NO cf
  have kN : ∀ j, (k^[j] (y ^ p ^ n)).1 ∈ N := fun j => kp j ▸ yN _
  have := hK F A1 C1 A2 C2 ⟨a1, c1, b1, d1, g1, g2, fun s i t j => (g3 (⟨s, NO i⟩ * ⟨t, NO j⟩) (mul_mem i j)).trans (by
    rw [hf, ← g3 _ i, ← g3 _ j, ← a2 _ i, ← b2 _ i, ← c2 _ j, ← d2 _ j, ← add_assoc])⟩ fun j w o => by
      rw [o, ← kj, a2 _ (kN j), b2 _ (kN j), c2 _ (kN j), d2 _ (kN j)]; exact ⟨v2 _ r j, v1 _ s j, v2 _ r' j, v1 _ s' j⟩
  rw [← kj, g3 _ (kN _), g3 _ (yN _)] at this
  have o := (Finset.sum_range_succ' (fun j => f (k^[j] (y ^ p ^ n))) (p ^ K)).symm.trans (Finset.sum_range_succ _ _)
  simp only [this, Function.iterate_succ_apply', Function.iterate_zero_apply, add_left_inj] at o
  rw [hΦ, hΦ, ← o]; rfl
end ProPGrothendieck.IR
