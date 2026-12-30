import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.SimpleLines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.MultiplierTheorem
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer

namespace ProPGrothendieck.SO.N
open Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup MulAut ProPGrothendieck.SO.SurfaceGraphMultiplier
open ProPGrothendieck.SO.U (Og)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem multiplier_unique₂ {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} {w : ℤ_[p]} (h : HasMultiplier₂ φ v) (h' : ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) φ w) : w = v := by
  obtain ⟨f, g, cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have a := h.2 f g cf cg
  have b : om p (φ ∘ Y.a) (φ ∘ Y.b) f g = w * om p Y.a Y.b f g := h' (fun z => (f z).toAdd) (fun z => (g z).toAdd) ⟨(continuous_toAdd.comp cf).continuousOn, fun x _ y _ => by simp⟩
    ⟨(continuous_toAdd.comp cg).continuousOn, fun x _ y _ => by simp⟩
  rw [o, mul_one] at a b
  exact b.symm.trans a
theorem maxCyc_eq_of_common_element {c c' d : Y.Q} (m : MaxCyc c) (m' : MaxCyc c') (d1 : d ≠ 1) (h : d ∈ Cyc c) (h' : d ∈ Cyc c') : Cyc c' = Cyc c := by
  have cm : d ∈ Subgroup.centralizer {c'} := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 rfl)) (Set.isClosed_centralizer _) h'
  have e : c' * d * c'⁻¹ = d := by rw [← Subgroup.mem_centralizer_singleton_iff.1 cm, mul_inv_cancel_right]
  have k := cyc_le_cyc_of_mem ((malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.1 c c' d m d1 h (e.symm ▸ h))
  exact le_antisymm k (m'.2 _ k)
theorem n_im {φ : MulAut Y.Q} (h : Continuous φ) {c : Y.Q} (m : MaxCyc c) : MaxCyc (φ c) :=
  maxCyc_map_of_continuous_inverse φ.toMonoidHom φ⁻¹.toMonoidHom h (C.continuous_inv_mulAut_of_t2 h) (fun y => by simp) (fun y => by simp) m
theorem exists_pow_preserves_graph_of_permutes_edges (fu : PowersKeepFlags) {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} (gd : G.Good p (nl _) Y.g) (rg : G.Rig) {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} (h : HasMultiplier₂ φ v)
    (h1 : ∀ e, ∃ e', ConjCyc (G.c e') (φ (G.c e))) (h2 : ∀ e', ∃ e, ConjCyc (G.c e') (φ (G.c e))) : ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (φ ^ (N * j)) (v ^ (N * j)) G := by
  have hP : SecondMomentDistributions.ProP p Y.Q := C.proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨w, I, nb⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G φ hP hM hM gd gd h.1 h1 h2
  obtain rfl : w = v := Units.ext (multiplier_unique₂ h (nodal_link_theorem p Y.odd _ _ _ _ k G φ w I hP hM gd h.1 nb))
  exact fu p Y.Q k 0 Y.g G (nl _) Y.odd hP gd rg φ w I h.1 nb
theorem conjCyc_pow_apply₂ {ψ : MulAut Y.Q} (h : Continuous ψ) {c : Y.Q} (e : ConjCyc c (ψ c)) (j : ℕ) : ConjCyc c ((ψ ^ j) c) := by
  induction j with
  | zero => exact conjCyc_refl₂ _
  | succ j i => rw [pow_succ']; exact conjCyc_trans e (conjCyc_map ψ.toMonoidHom h i)
theorem n_one (fu : PowersKeepFlags) {S : Set Y.Q} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} (gd : G.Good p (nl _) Y.g) (rg : G.Rig) (n1 : 1 ∉ S) (hc : ∀ c, M.tbR S c ↔ ∃ e, ConjCyc (G.c e) c) {φ : MulAut Y.Q} {v : ℤ_[p]ˣ} (h : HasMultiplier₂ φ v)
    (hk : (∀ a ∈ S, φ a ∈ S) ∨ ∀ a ∈ S, ∃ N ≠ (0 : ℕ), ∃ g, (φ ^ N) a ∈ Cyc (g * a * g⁻¹)) : ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (φ ^ (N * j)) (v ^ (N * j)) G := by
  have rt : ∀ e, M.tbR S (G.c e) := fun e => (hc _).2 ⟨e, conjCyc_refl₂ _⟩
  obtain H | H := hk
  · have f : ∀ e, ∃ e', ConjCyc (G.c e') (φ (G.c e)) := fun e => by
      obtain ⟨m, a, as, ac⟩ := rt e
      exact (hc _).1 ⟨n_im h.1 m, φ a, H a as, map_mem_cyc_map φ.toMonoidHom h.1 ac⟩
    choose σ hσ using f
    have inj : Function.Injective σ := fun e e' q => by
      by_contra n
      have := conjCyc_map φ⁻¹.toMonoidHom (C.continuous_inv_mulAut_of_t2 h.1) (conjCyc_trans (conjCyc_symm₂ (hσ e)) (q ▸ hσ e'))
      exact gd.2.1.2 e e' n (by simpa using this)
    exact exists_pow_preserves_graph_of_permutes_edges fu gd rg h (fun e => ⟨_, hσ e⟩) fun e' => by
      obtain ⟨e, rfl⟩ := Finite.injective_iff_surjective.1 inj e'
      exact ⟨e, hσ e⟩
  · have f : ∀ e, ∃ N ≠ (0 : ℕ), ConjCyc (G.c e) ((φ ^ N) (G.c e)) := fun e => by
      obtain ⟨m, a, as, ac⟩ := rt e
      obtain ⟨N, n0, g, hg⟩ := H a as
      have cN := C.continuous_coe_pow h.1 N
      exact ⟨N, n0, g, maxCyc_eq_of_common_element (maxCyc_conj_of_maxCyc g m) (n_im cN m) (fun q => n1 (by rwa [(map_eq_one_iff _ (φ ^ N).injective).1 q] at as))
        (cyc_le_cyc_of_mem (conj_mem_cyc_conj_of_mem₂ g ac) hg) (map_mem_cyc_map (φ ^ N).toMonoidHom cN ac)⟩
    choose N n0 hN using f
    have g : ∀ e, ConjCyc (G.c e) ((φ ^ ∏ e, N e) (G.c e)) := fun e => by
      obtain ⟨j, hj⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ e)
      rw [hj, pow_mul]
      exact conjCyc_pow_apply₂ (C.continuous_coe_pow h.1 _) (hN e) j
    obtain ⟨B, b0, hB⟩ := exists_pow_preserves_graph_of_permutes_edges fu gd rg (C.hasMultiplier_pow h (∏ e, N e)) (fun e => ⟨e, g e⟩) fun e => ⟨e, g e⟩
    exact ⟨(∏ e, N e) * B, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun e _ => n0 e) b0, fun j => by rw [mul_assoc, pow_mul φ, pow_mul v]; exact hB j⟩
open ProPGrothendieck.SO.U ProPGrothendieck.SO.C in
theorem n_core {I O} (h : IsIntersectionPairingFamily I) (c : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O) {S : MulAut Y.Q} {u v w : ℤ_[p]ˣ} (hm : HasMultiplier₂ S u) (ew : w * w = u * v) (nv : ∀ r ≠ 0, v ^ r ≠ 1) {x y c₁ c₂ : Y.Q} (wx : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x w (c₁ * S x * c₁⁻¹)) (wy : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y w (c₂ * S y * c₂⁻¹)) (n : ℕ) (g : Y.Q) :
    I O (x ^ n) (g * y ^ n * g⁻¹) = 0 := by
  have o := c.1
  obtain ⟨φ, hφ⟩ : ∃ φ : Y.Q → Y.Q, ∀ g, φ g = c₁ * S g * c₂⁻¹ := ⟨_, fun _ => rfl⟩
  have st : ∀ g, I O (x ^ n) (g * y ^ n * g⁻¹) = v * I O (x ^ n) (φ g * y ^ n * (φ g)⁻¹) := fun g => by
    have hk : HasMultiplier₂ (conj c₁ * S) u := by simpa using multiplier_Hm_mul (hasMultiplier_conj_one c₁) hm
    have e := (h O o).2.2.1 _ _ hk (Ke_of_Cr c hk.1) (x ^ n) (g * y ^ n * g⁻¹)
    have b := pairing_padicPow_both h o wx (padicPower_conj (φ g) wy) n
    rw [_root_.conj_pow (a := φ g) (b := y)] at b
    have e1 : (conj c₁ * S) (x ^ n) = (c₁ * S x * c₁⁻¹) ^ n := by simp only [MulAut.mul_apply, MulAut.conj_apply, map_pow, _root_.conj_pow]
    have e2 : (conj c₁ * S) (g * y ^ n * g⁻¹) = (φ g * (c₂ * S y * c₂⁻¹) * (φ g)⁻¹) ^ n := by
      simp only [hφ, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_pow, map_inv, _root_.conj_pow]; group
    rw [e1, e2, b, ← mul_assoc w.1, ← Units.val_mul, ew, Units.val_mul, mul_assoc] at e
    exact (mul_left_cancel₀ u.ne_zero e).symm
  have it : ∀ r g, I O (x ^ n) (g * y ^ n * g⁻¹) = (v : ℤ_[p]) ^ r * I O (x ^ n) (φ^[r] g * y ^ n * (φ^[r] g)⁻¹) := fun r => by
    induction r with
    | zero => intro g; simp
    | succ r ih => intro g; rw [st g, ih (φ g), Function.iterate_succ_apply, pow_succ']; ring
  have key : ∀ r d, d ≠ 0 → ((φ^[r] g : Y.Q) : Y.Q ⧸ O) = (φ^[r + d] g : Y.Q) → I O (x ^ n) (g * y ^ n * g⁻¹) = 0 := fun r d nd eq => by
    have m := QuotientGroup.eq.1 eq
    have e1 := it r g
    have e2 := it (r + d) g
    generalize φ^[r] g = A at m e1
    generalize φ^[r + d] g = B at m e2
    have jj : I O (x ^ n) (B * y ^ n * B⁻¹) = I O (x ^ n) (A * y ^ n * A⁻¹) := by
      rw [← pairing_conj_right_of_mem h o (c.2 (conj A) (hasMultiplier_conj_one A).1 _ m) (x ^ n) (A * y ^ n * A⁻¹)]
      congr 1; simp only [MulAut.conj_apply]; group
    rw [jj] at e2
    have t := e1.symm.trans e2
    rw [pow_add, mul_assoc ((v : ℤ_[p]) ^ r)] at t
    replace t := mul_left_cancel₀ (pow_ne_zero r v.ne_zero) t
    have z : ((v : ℤ_[p]) ^ d - 1) * I O (x ^ n) (A * y ^ n * A⁻¹) = 0 := by rw [sub_mul, one_mul, ← t, sub_self]
    rcases mul_eq_zero.1 z with z | z
    · exact (nv d nd (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one]; exact sub_eq_zero.1 z))).elim
    · rw [e1, z, mul_zero]
  have : Finite (Y.Q ⧸ O) := O.quotient_finite_of_isOpen o
  obtain ⟨r₁, r₂, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun r : ℕ => ((φ^[r] g : Y.Q) : Y.Q ⧸ O)
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    exact key r₁ (d + 1) d.succ_ne_zero eq
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    exact key r₂ (d + 1) d.succ_ne_zero eq.symm
theorem n_inj {y w : Y.Q} {u v : ℤ_[p]} (n : y ≠ 1) (a : MarkedGraphOfGroups.IsPadicPower₄ p y u w) (b : MarkedGraphOfGroups.IsPadicPower₄ p y v w) : u = v := by_contra fun z => by
  have z := sub_ne_zero.2 z
  have := padicPower_trans (padicPower_add₂ a (padicPower_neg₂ b)) (u' := ((PadicInt.unitCoeff z)⁻¹ : ℤ_[p]ˣ)) (v := 1) ⟨1, continuous_const, by simp, rfl⟩
  obtain ⟨e, c, rfl, -⟩ := a
  refine n (D.surfaceGroup_eq_one_of_pow_eq_one (pow_ne_zero (u - v).valuation hp.out.ne_zero) (padicPower_unique ⟨e, c, rfl, ?_⟩ this))
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ← sub_eq_add_neg, (Units.mul_inv_eq_iff_eq_mul _).2 ((PadicInt.unitCoeff_spec z).trans (mul_comm _ _)), Nat.cast_pow]
theorem padicPower_mulAut_pow {s : MulAut Y.Q} (c : Continuous s) {a} {v : ℤ_[p]ˣ} (h : MarkedGraphOfGroups.IsPadicPower₄ p a v (s a)) (n : ℕ) : MarkedGraphOfGroups.IsPadicPower₄ p a (v ^ n : ℤ_[p]ˣ) ((s ^ n) a) :=
  n.rec (by simpa using padicPower_one_self h) fun n i => by rw [pow_succ', pow_succ', Units.val_mul]; exact padicPower_trans h (padicPower_map s.toMonoidHom c i)
theorem orthogonal_conj_conj {a b : Y.Q} (h : Og a b) (f g) : Og (f * a * f⁻¹) (g * b * g⁻¹) := fun O c t n => by
  obtain ⟨I, k⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  rw [_root_.conj_pow, _root_.conj_pow]
  simpa [U.pairing_zero_iff k c.1, mul_assoc] using ((k O c.1).2.2.1 _ _ (C.hasMultiplier_conj_one f) (C.Ke_of_Cr c (C.hasMultiplier_conj_one f).1) _ _).trans (mul_eq_zero_of_right _ ((U.pairing_zero_iff k c.1).1 (h O c (f⁻¹ * t * g) n)))
theorem s0_holds : S0 := by
  intro p _ Y s u v a a1 hm w o
  replace o : Og a a := o.elim id fun o O c g n => (U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y).elim fun I k => (U.pairing_zero_iff k c.1).2 (n_core k c hm (v := v ^ 2 / u) (by rw [mul_div_cancel, sq])
    (fun r r0 e => o (isOfFinOrder_iff_pow_eq_one.2 ⟨r, r0.bot_lt, e⟩)) (c₁ := 1) (c₂ := 1) (by simpa using w) (by simpa using w) n g)
  have n1 : 1 ∉ Set.range fun g => g * a * g⁻¹ := by simpa using a1
  obtain ⟨k, G, k0, gd, rg, hc⟩ := M.exists_graphOfGroups_edges_roots (Set.range_nonempty _) n1 (by rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩; exact orthogonal_conj_conj o f g) (by rintro t _ ⟨g, rfl⟩; exact ⟨t * g, by simp [mul_assoc]⟩)
  obtain ⟨N, N0, kp⟩ := n_one powersKeepFlags_holds gd rg n1 hc hm (.inr (by rintro _ ⟨g, rfl⟩; exact ⟨1, one_ne_zero, s g * g⁻¹, by simpa [mul_assoc] using power_mem_aux (padicPower_conj (s g) w)⟩))
  obtain ⟨m, _, ⟨g, rfl⟩, ac⟩ := (hc _).2 ⟨⟨0, k0⟩, conjCyc_refl₂ _⟩
  obtain ⟨f, b⟩ := exists_Pw_conj_of_Kp (mul_one N ▸ kp 1) ⟨0, k0⟩
  replace b := as_ex (C.proP_surfaceGroup Y) (conj f⁻¹ * s ^ N).toMonoidHom ((C.hasMultiplier_conj_one _).1.comp (C.continuous_coe_pow hm.1 N)) (u := (u ^ N : ℤ_[p]ˣ)) (by simpa using b) ac
  have d := padicPower_conj g (padicPower_mulAut_pow hm.1 w N)
  rw [show (conj f⁻¹ * s ^ N).toMonoidHom _ = (f⁻¹ * (s ^ N) g * g⁻¹) * (g * (s ^ N) a * g⁻¹) * (f⁻¹ * (s ^ N) g * g⁻¹)⁻¹ by simp [mul_assoc]] at b
  have dm := cyc_le_cyc_of_mem ac (power_mem_aux d)
  have cm : ∀ {x y : Y.Q}, x * y = y * x → ∀ z ∈ Cyc x, y * z = z * y := fun e z h => (Subgroup.mem_centralizer_singleton_iff.1
    (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 e)) (Set.isClosed_centralizer _) h)).symm
  rw [← cm (cm rfl _ dm) _ ((malnormal_main p Y.Q Y.g _ _ (C.proP_surfaceGroup Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.1 _ _ _ m (by simpa using a1) dm (cyc_le_cyc_of_mem ac (power_mem_aux b))), mul_inv_cancel_right] at b
  exact isOfFinOrder_div_of_pow_div_pow N0 (by rw [Units.ext (n_inj (by simpa using a1) d b), div_self']; exact .one)
end ProPGrothendieck.SO.N
