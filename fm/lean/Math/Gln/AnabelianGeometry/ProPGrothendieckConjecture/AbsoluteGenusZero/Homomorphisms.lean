import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative PadicInt Polynomial
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d : Cusp₂ S} {κ : CuspidalAut S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
theorem cusp_continuous [IsTopologicalGroup P] (a : Cusp₂ S) : Continuous a.1 := by
  obtain ⟨i, q, h⟩ := a.2
  rw [funext h]
  exact (continuous_const.mul ((S.c i).continuous.comp continuous_ofAdd)).mul continuous_const
theorem IsCuspCharacter.cj (s : IsCuspCharacter O e ψ) {y z} (m : y ∈ O) (n : z ∈ O) : ψ (y * z * y⁻¹) = ψ z := by
  rw [s.2.1 _ (mul_mem m n) _ (inv_mem m), s.2.1 _ m _ n, s.inv m]; ring
theorem CuspidalAut.PreservesLayerAndCuspClasses.mem (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) {z} (m : z ∈ O) : κ.1.1 z ∈ O := h.1 ▸ ⟨z, m, rfl⟩
variable (K : LayerProperties S O) (x1 : κ.1.2.1 = 1)
include K x1
theorem LayerProperties.bg {x} (i : κ.1.2.2 c = x • c) : κ.1.1 (gn O c) = x * gn O c * x⁻¹ := by
  obtain ⟨k, g, -⟩ := K.cusp c
  rw [g, κ.2.2.2, i, x1, Units.val_one, one_mul]; rfl
theorem LayerProperties.inv (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (s : IsCuspCharacter O e ψ) {z} (m : z ∈ O) : ψ (κ.1.1 z) = ψ z := K.un e (ψ ∘ κ.1.1) ψ ⟨s.1.comp κ.2.1.continuousOn fun _ => h.mem,
  fun x m y n => by simp only [Function.comp, map_mul, s.2.1 _ (h.mem m) _ (h.mem n)], fun a => by
    obtain ⟨x, m, i⟩ := h.2 a
    rw [Function.comp, K.bg x1 i, s.cj m (K.gm a), s.2.2]⟩ s z m
theorem eq_on_cusp_translators_of_scalar_action [IsTopologicalGroup P] (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (s : IsCuspCharacter O e ψ) {T : Finset (Cusp₂ S)} (t : IsCuspTransversal O T) {m : ℕ} {θ : ℂ_[p]} (pr : IsPrimitiveRoot θ (p ^ m)) {f : P → ℂ_[p]} (fc : ContinuousOn f O)
    (fm : ∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + θ ^ (ψ y).appr m * f z) (f0 : ∀ a ∈ T, (p : ℤ_[p]) ^ m ∣ e a → f (gn O a) = 0) (c0 : f (gn O c) = 0) (d0 : f (gn O d) = 0) (nc : ¬ (p : ℤ_[p]) ^ m ∣ e c) (nd : ¬ (p : ℤ_[p]) ^ m ∣ e d)
    (sc : ∃ X, ∀ l, CappedCoveringEigenspace O S ψ m θ l → ∀ z ∈ O, (p : ℤ_[p]) ^ m ∣ ψ z → l (κ.1.1 z) = X * l z) {x y} (mx : x ∈ O) (my : y ∈ O) (i : κ.1.2.2 c = x • c) (j : κ.1.2.2 d = y • d) : f x = f y := by
  have w1 := primitiveRoot_pow_appr_eq_one_iff₃ pr
  have cj : ∀ y ∈ O, ∀ z ∈ O, f (y * z * y⁻¹) = (1 - θ ^ (ψ z).appr m) * f y + θ ^ (ψ y).appr m * f z := fun y u z v => by
    have := fm _ (mul_mem (mul_mem u v) (inv_mem u)) y u
    rw [inv_mul_cancel_right, s.cj u v, fm y u z v] at this
    linear_combination -this
  have f1 : f 1 = 0 := by simpa [(w1 _).2 (s.one ▸ dvd_zero _)] using fm 1 O.one_mem 1 O.one_mem
  obtain ⟨X, sc⟩ := sc
  replace sc := sc f (by
    rintro _ rfl
    have q : ∀ y ∈ O, ∀ z ∈ {z | z ∈ O ∧ (p : ℤ_[p]) ^ m ∣ ψ z}, f (y * z * y⁻¹) = θ ^ (ψ y).appr m * f z := fun y u z v => by rw [cj y u z v.1, (w1 _).2 v.2, sub_self, zero_mul, zero_add]
    refine ⟨fc.mono fun _ => And.left, fun y u z v => by rw [fm y u.1 z v.1, (w1 _).2 u.2, one_mul], fun a τ v => ?_, q⟩
    obtain ⟨a, ⟨u, y, n, rfl⟩, -⟩ := t a
    have o : a.1 τ ∈ O := ((O.mul_mem_cancel_right (inv_mem n)).trans (O.mul_mem_cancel_left n)).1 v.1
    have o' : (p : ℤ_[p]) ^ m ∣ ψ (a.1 τ) := s.cj n o ▸ v.2
    refine (q y n _ ⟨o, o'⟩).trans (mul_eq_zero_of_right _ ?_)
    obtain ⟨k, g, cm, -⟩ := K.cusp a
    by_cases l : (p : ℤ_[p]) ^ m ∣ e a
    · obtain ⟨τ, rfl⟩ := (cm _).1 o
      have z := fun τ => (cm _).2 (dvd_mul_right _ τ)
      refine congrFun (denseRange_natCast.equalizer (fc.comp_continuous ((cusp_continuous a).comp (continuous_const_mul _)) z) (continuous_const (y := 0)) (funext fun n => ?_)) τ
      show f (a.1 (p ^ k * n)) = 0
      induction n with
      | zero => rwa [Nat.cast_zero, mul_zero, left_eq_mul.1 ((congrArg a.1 (add_zero 0).symm).trans (cusp_map_add a 0 0))]
      | succ n ih => rw [Nat.cast_succ, mul_add_one, cusp_map_add, ← g, fm _ (z _) _ (K.gm a), ih, f0 a u l, mul_zero, add_zero]
    · have := q _ (K.gm a) _ ⟨o, o'⟩
      rw [s.2.2, g, ← cusp_map_add, add_comm, cusp_map_add, mul_inv_cancel_right] at this
      exact (mul_left_eq_self₀.1 this.symm).resolve_left (mt (w1 _).1 l))
  have δ : ∀ y ∈ O, ∀ z ∈ O, f (κ.1.1 (y * z)) - X * f (y * z) = f (κ.1.1 y) - X * f y + θ ^ (ψ y).appr m * (f (κ.1.1 z) - X * f z) := fun y u z v => by
    rw [map_mul, fm _ (h.mem u) _ (h.mem v), fm y u z v, K.inv x1 h s u]; ring
  have u := K.gm c
  have v := K.gm d
  have n := mul_mem (mul_mem u v) (inv_mem (mul_mem v u))
  have n' : (p : ℤ_[p]) ^ m ∣ _ := (show ψ _ = 0 by rw [s.2.1 _ (mul_mem u v) _ (inv_mem (mul_mem v u)), s.inv (mul_mem v u), s.2.1 _ u _ v, s.2.1 _ v _ u]; ring : ψ (gn O c * gn O d * (gn O d * gn O c)⁻¹) = 0) ▸ dvd_zero _
  have := δ _ n _ (mul_mem v u)
  rw [inv_mul_cancel_right, sc _ n n', (w1 _).2 n', δ _ u _ v, δ _ v _ u, K.bg x1 i, K.bg x1 j, cj _ mx _ u, cj _ my _ v, c0, d0, s.2.2, s.2.2] at this
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.2 (mt (w1 _).1 nc)) (sub_ne_zero.2 (mt (w1 _).1 nd))) (by linear_combination this)
theorem cuspCharacter_eq_of_isContinuousActionFixing [IsTopologicalGroup P] (h : CuspidalAut.PreservesLayerAndCuspClasses κ O) (s : IsCuspCharacter O e ψ) {T : Finset (Cusp₂ S)} (t : IsCuspTransversal O T) (ma : a ∈ T) (mb : b ∈ T.erase a) (mc : c ∈ T.erase a) (md : d ∈ T.erase a) (cb : c ≠ b) (db : d ≠ b)
    (n : ∀ z ∈ ({a, b, c, d} : Finset (Cusp₂ S)), e z ≠ 0) (sc : CuspidalAut.IsEventuallyScalar κ O ψ) {x y} (mx : x ∈ O) (my : y ∈ O) (i : κ.1.2.2 c = x • c) (j : κ.1.2.2 d = y • d) : ps O b a x = ps O b a y := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (sc.and ((Filter.eventually_all_finset _).2 fun z u => (Filter.eventually_gt_atTop (e z).valuation).mono fun m l q =>
    l.not_ge ((mem_span_pow_iff_le_valuation _ (n z u) m).1 (Ideal.mem_span_singleton.2 q))))
  refine sub_eq_zero.1 (ext_of_toZModPow.1 fun k => ?_)
  rw [map_zero, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨Φ, fc, fm, f0⟩ := exists_shift_cocycle_with_values (K.free T t a ma) s.1 s.2.1 (m + k) fun z => if z.1 = b then 1 else 0
  let ι : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp Coe.ringHom
  have ic : Continuous ι := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have q : ∀ z ∈ O, ∑ i, Φ z i = ps O b a z := fun z u => by
    rw [K.span t (ψ := fun z => ∑ i, Φ z i) ⟨continuousOn_finsetSum _ fun i _ => fc i, fun y u z v => by
      simp only [fm y u z v, Finset.sum_add_distrib]; exact congrArg _ ((Equiv.subRight _).sum_comp (Φ z)), fun _ => rfl⟩ a u, ← Finset.add_sum_erase _ _ ma, K.self .rfl u, mul_zero, zero_add,
      Finset.sum_eq_single_of_mem b mb fun z v w => by simp [f0 ⟨z, v⟩, w]]
    simp [f0 ⟨b, mb⟩]
  have := pow_dvd_eval_one_of_primitiveRoots_vanish ι ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective) (∑ i, C (Φ x i - Φ y i) * X ^ i.val) m k fun n l l' θ pr => by
    have z : ∀ z ∈ T.erase a, z ≠ b → ∑ i, ι (Φ (gn O z) i) * θ ^ i.val = 0 := fun z v w => by simp [f0 ⟨z, v⟩, w]
    have g := (hm n l).2
    have := eq_on_cusp_translators_of_scalar_action K x1 h s t pr (f := fun z => ∑ i, ι (Φ z i) * θ ^ i.val) (continuousOn_finsetSum _ fun i _ => (ic.comp_continuousOn (fc i)).mul continuousOn_const) (fun y u z v => by
      simp only [fm y u z v, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ← pow_toZModPow_val_eq_pow_appr pr.pow_eq_one l']
      refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (toZModPow _ (ψ y))) _ _ fun i => ?_).symm
      rw [Equiv.coe_addRight, add_sub_cancel_right, ZMod.val_add, ← pow_eq_pow_mod _ ((pr.pow_eq_one_iff_dvd _).2 (pow_dvd_pow p l')), pow_add θ]; ring)
      (fun w u v => z w (Finset.mem_erase.2 ⟨fun f => g w (by simp [f]) v, u⟩) fun f => g w (by simp [f]) v) (z c mc cb) (z d md db) (g c (by simp)) (g d (by simp)) ((hm n l).1 θ pr) mx my i j
    simpa [eval₂_finsetSum, sub_mul, sub_eq_zero] using this
  simpa [eval_finsetSum, q x mx, q y my] using this
end
theorem scalarTrivialFirstOrder_of_layersGenusZero (ly : LayersGenusZero) : ScalarTrivialFirstOrder := by
  intro p _ n P _ _ _ S O κ e ψ a b c d l x1 h s t t' ea eb ec ed sc x mx y my i j
  obtain ⟨⟨-, T, -, v, -⟩, K, -⟩ := ly p n P S O l
  obtain ⟨a', ⟨ma, ca⟩, -⟩ := v a
  obtain ⟨b', ⟨mb, cb⟩, -⟩ := v b
  have w : ∀ c x, ThreeDistinctCuspClasses O a b c → e c ≠ 0 → x ∈ O → κ.1.2.2 c = x • c → ∃ c' ∈ T.erase b', c' ≠ a' ∧ e c' ≠ 0 ∧ ∃ z ∈ O, κ.1.2.2 c' = z • c' ∧ ps O a b x = ps O a' b' z := fun c x t ec mx i => by
    obtain ⟨c', ⟨mc, cc⟩, -⟩ := v c
    obtain ⟨z, u, rfl⟩ := id cc
    have q := K.ps a' b'
    exact ⟨c', Finset.mem_erase.2 ⟨fun f => t.2.2 (cb.iff.2 (f ▸ cc)), mc⟩, fun f => t.2.1 (ca.iff.2 (f ▸ cc)), K.cls s cc ▸ ec, _, mul_mem (inv_mem (h.mem u)) (mul_mem mx u),
      by rw [mul_smul, mul_smul, ← i, CuspidalAut.smul, inv_smul_smul], by rw [ps_congr ca cb, q.2.1 _ (inv_mem (h.mem u)) _ (mul_mem mx u), q.2.1 _ mx _ u, q.inv (h.mem u), K.inv x1 h q u]; ring⟩
  obtain ⟨c', c1, c2, c3, x', c4, c5, c6⟩ := w c x t ec mx i
  obtain ⟨d', d1, d2, d3, y', d4, d5, d6⟩ := w d y t' ed my j
  rw [c6, d6]
  exact cuspCharacter_eq_of_isContinuousActionFixing K x1 h s v mb (Finset.mem_erase.2 ⟨fun f => t.1 (cb.iff.2 (f ▸ ca)), ma⟩) c1 d1 c2 d2 (by simp [← K.cls s ca, ← K.cls s cb, ea, eb, c3, d3]) sc c4 d4 c5 d5
end ProPGrothendieck.AbsoluteGenusZero
