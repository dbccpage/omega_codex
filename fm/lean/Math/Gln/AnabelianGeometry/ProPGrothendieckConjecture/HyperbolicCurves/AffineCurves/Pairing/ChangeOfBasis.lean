import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Pairing.CongruenceSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.Reduction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SenTheoryCharts Matrix
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {ψ c c' : Q → ℂ_[p]}
theorem character_mul_character_inv_of_cocycle (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u} (hu : u ∈ O) : ψ u * ψ u⁻¹ = 1 := by
  rw [← (H.2.2.2 u hu _ (inv_mem hu)).1, mul_inv_cancel, H.2.2.1]
theorem rank_eq_of_isFreeProPOn {m m' : ℕ} {x : Fin m → Q} {z : Fin m' → Q} (h : Fr p O x) (k : Fr p O z) : m = m' := by
  have : ∀ {m} {x : Fin m → Q}, Fr p O x → Nat.card {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t} = p ^ m := by
    rintro m x ⟨-, -, z, -, h⟩
    have h := h (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp))
    rw [Nat.card_eq_of_bijective (fun t => t.1 ∘ z) ⟨fun s t e => Subtype.ext ((h _).unique ⟨s.2, e⟩ ⟨t.2, rfl⟩),
      fun a => (h a).exists.elim fun t ht => ⟨⟨t, ht.1⟩, ht.2⟩⟩]
    simp
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le ((this h).symm.trans (this k))
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_he_of_zc_of_zc_inv {m : ℕ} {x : Fin m → Q} (h : Fr p O x) (hψ : ∀ i, ‖ψ (x i) - 1‖ < 1) (H : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (H' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ⁻¹ c') : ∃ e, HeisenbergCochainCondition O ψ c c' e := by
  classical
  obtain ⟨ho, hp, x, ex, hs⟩ := h
  obtain rfl := funext ex
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen ho).isCompact
  have hD := dense_closure_range_of_proP hs fun U => by
    obtain ⟨e, he⟩ := hp ⟨U.toSubgroup.map O.subtype, ho.isOpenMap_subtype_val _ U.isOpen⟩
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 (he ▸ Dvd.intro _ (Subgroup.index_map_subtype U.toSubgroup).symm : U.toSubgroup.index ∣ p ^ e)
    exact ⟨k, hk⟩
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (1 + ‖fun i => (c' (x i) * ψ (x i), c (x i))‖)⁻¹) (by positivity)
  have tb : ∀ s : ℂ_[p], ‖s‖ ≤ ‖fun i => (c' (x i) * ψ (x i), c (x i))‖ → ‖t * s‖ < 1 := fun s hs => by
    rw [lt_inv_comm₀ t0 (by positivity), ← one_div, lt_div_iff₀' t0] at t1
    rw [norm_mul]; nlinarith
  let F : O → ℂ_[p] → Matrix (Fin 3) (Fin 3) ℂ_[p] := fun u e => !![1, t * (c' u * ψ u), e; 0, ψ u, t * c u; 0, 0, 1]
  have fm : ∀ u v e e', F u e * F v e' = F (u * v) (e + e' + t ^ 2 * (c' u * ψ u * c v)) := fun u v e e' => by
    have k := H.2.2.2 u u.2 v v.2
    have k' := (H'.2.2.2 u u.2 v v.2).2
    have n := left_ne_zero_of_mul_eq_one (character_mul_character_inv_of_cocycle H u.2)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, k.1, k.2, k'] <;> field_simp <;> ring
  have f1 : F 1 0 = 1 := by simp [F, twistedCocycle_apply_one₂ H, twistedCocycle_apply_one₂ H', H.2.2.1, Matrix.one_fin_three]
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [padicComplex_norm_prime₆]; exact inv_lt_one_of_one_lt₀ rw_p1
  obtain ⟨ρ, r1, r2⟩ := exists_continuous_hom_of_near_one (R := Mx (Fin 3) ℂ_[p]) (Mx.one_le norm_one.le) (((Mx.le_iff _ (norm_nonneg _)).2 fun i j => by
      change ‖(p : Matrix (Fin 3) (Fin 3) ℂ_[p]) i j‖ ≤ _
      rw [Matrix.natCast_apply]; split_ifs <;> simp).trans_lt p1) hs hD (fun i => F (x i) 0)
    ((pi_norm_lt_iff one_pos).2 fun k => (Matrix.norm_lt_iff one_pos).2 fun i j => by
      have := norm_le_pi_norm (fun i => (c' (x i) * ψ (x i), c (x i))) k
      have a := tb _ ((norm_fst_le _).trans this)
      have b := tb _ ((norm_snd_le _).trans this)
      change ‖(F (x k) 0 - 1) i j‖ < 1
      fin_cases i <;> fin_cases j <;> simp [F, a, b, hψ, -norm_mul])
  let ρ' : O →* Matrix (Fin 3) (Fin 3) ℂ_[p] := ρ
  have r3 : Continuous ρ' := r1
  have ee : ∀ u e, ρ' u = F u e → ρ' u = F u (ρ' u 0 2) := fun u e k => by rw [k]; rfl
  have key : ∀ u, ρ' u = F u (ρ' u 0 2) := fun u => by
    have a1 : Continuous fun u : O => ψ u := H.1.domRestrict
    have a2 : Continuous fun u : O => c u := H.2.1.domRestrict
    have a3 : Continuous fun u : O => c' u := H'.2.1.domRestrict
    refine closure_minimal (t := {u | ρ' u = F u (ρ' u 0 2)}) (fun b hb => ?_) (isClosed_eq r3 (continuous_matrix fun i j => ?_)) (hD u)
    · induction hb using Subgroup.closure_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ee _ 0 (congrFun r2 i)
      | one => exact ee _ 0 (by rw [f1, map_one])
      | mul y z _ _ a b => exact ee _ _ (by rw [map_mul, a, b, fm])
      | inv y _ a =>
        refine ee _ (-ρ' y 0 2 - t ^ 2 * (c' y * ψ y * c (y⁻¹ : O))) (left_inv_eq_right_inv (a := ρ' y) (by rw [← map_mul, inv_mul_cancel, map_one]) ?_)
        nth_rewrite 1 [a]
        rw [fm, mul_inv_cancel, ← f1]; congr 1; ring
    · fin_cases i <;> fin_cases j
      exacts [continuous_const, (a3.mul a1).const_mul t, r3.matrix_elem 0 2, continuous_const, a1, a2.const_mul t, continuous_const, continuous_const, continuous_const]
  refine ⟨fun u => if h : u ∈ O then ρ' ⟨u, h⟩ 0 2 / t ^ 2 else 0, H, H', ?_, fun u hu v hv => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((r3.matrix_elem 0 2).div_const (t ^ 2)).congr fun u => by simp [Set.domRestrict]
  · have := ρ'.map_mul ⟨u, hu⟩ ⟨v, hv⟩
    rw [key ⟨u, hu⟩, key ⟨v, hv⟩, fm] at this
    have n := norm_pos_iff.1 t0
    simp only [dif_pos hu, dif_pos hv, dif_pos (mul_mem hu hv)]
    rw [show ρ' ⟨u * v, mul_mem hu hv⟩ 0 2 = _ from congrFun (congrFun this 0) 2]
    simp only [F, of_apply, cons_val', cons_val, cons_val_zero]
    field_simp
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem exists_dc_inv (ψ : CharacterSpace₂ p O) : ∃ φ : CharacterSpace₂ p O, φ.1 = ψ.1⁻¹ ∧ ∀ u, φ.1 u = ψ.1 u⁻¹ := by
  have H := ψ.2.1
  refine ⟨⟨ψ.1⁻¹, ⟨H.1.inv₀ fun u hu => left_ne_zero_of_mul_eq_one (character_mul_character_inv_of_cocycle H hu), H.2.1, by simp [H.2.2.1], fun a ha b hb => by
    simp [(H.2.2.2 a ha b hb).1, mul_comm]⟩, fun u hu => by simp [ψ.2.2 u hu]⟩, rfl, fun u => ?_⟩
  by_cases hu : u ∈ O
  · exact (eq_inv_of_mul_eq_one_right (character_mul_character_inv_of_cocycle H hu)).symm
  · simp [ψ.2.2 u hu, ψ.2.2 u⁻¹ (by simpa using hu)]
theorem cocycle_change_of_basis [T2Space Q] (ec' : CharactersCocyclesFromValues) (wa : RingLawsAndGerms) (fx : FX) (hp : p ≠ 2) {r m : ℕ} {x : Fin (r + 1) → Q} {z : Fin m → Q} (hr : 1 ≤ r) (hx : Fr p O x) (hz : Fr p O z) :
    ∃ P P' : Matrix (Fin (r + 1)) (Fin m) (AnalyticFunctionAlgebra₂ p O), ∀ ψ : CharacterSpace₂ p O, (∀ w, ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c ∧ c ∘ z = w) ∧
      (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → c ∘ x = P.map (·.1 ψ) *ᵥ (c ∘ z)) ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1⁻¹ c → c ∘ x = P'.map (·.1 ψ) *ᵥ (c ∘ z) := by
  obtain rfl := rank_eq_of_isFreeProPOn hx hz
  have E := (ec' p Q O r z hp hr hz).2.2.2.1
  have xo : ∀ j, x j ∈ O := fun j => by obtain ⟨-, -, y, e, -⟩ := hx; exact e j ▸ (y j).2
  have W : ∀ j s l, IsBoundedHom O l → IsAnalyticAlongLineWithGrowth l 0 fun ψ : CharacterSpace₂ p O => ec O z ψ.1 (Pi.single s 1) (x j) := fun j s l hl => ⟨1, fun n => by
    obtain ⟨k, a, f, N, -, -, h⟩ := fx p Q O r z hp hr hz l s n hl
    refine ⟨k, a, f (x j), _, 1, pow_lt_pow_right₀ rw_p1 n.lt_succ_self, (h _ (xo j)).1, fun t ψ o => ⟨((h _ (xo j)).2.2 t ψ o).2, ?_⟩⟩
    simpa [Pi.norm_single] using (E ψ.1 (Pi.single s 1) ψ.2.1).2.2.1 _ (xo j)⟩
  choose i i1 i2 using exists_dc_inv (p := p) (O := O)
  have L : ∀ (ψ : CharacterSpace₂ p O) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → ∀ j, c (x j) = ∑ s, ec O z ψ.1 (Pi.single s 1) (x j) * c (z s) := fun ψ c hc j => by
    have : ∀ S : Finset _, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (∑ s ∈ S, c (z s) • ec O z ψ.1 (Pi.single s 1)) := fun S => by
      induction S using Finset.induction_on with
      | empty => exact ψ.2.1
      | insert s S hs ih => rw [Finset.sum_insert hs]; exact twistedCocycle_smul_add (E _ _ ψ.2.1).1 ih _
    have k := (E ψ.1 (c ∘ z) ψ.2.1).2.2.2
    rw [(k _ _ hc rfl rfl).2 (xo j), ← (k _ _ (this Finset.univ) rfl (funext fun s => by
      simp [show ∀ a, ec O z ψ.1 (Pi.single a 1) (z s) = _ from fun a => congrFun (E ψ.1 _ ψ.2.1).2.1 s, Pi.single_apply])).2 (xo j)]
    simp [mul_comm]
  refine ⟨.of fun j s => ⟨_, Algebra.subset_adjoin (W j s)⟩, .of fun j s => ⟨(fun ψ : CharacterSpace₂ p O => ec O z ψ.1 (Pi.single s 1) (x j)) ∘ i, Algebra.subset_adjoin fun l hl => ?_⟩,
    fun ψ => ⟨fun w => ⟨_, (E _ w ψ.2.1).1, (E _ w ψ.2.1).2.1⟩, fun c hc => funext (L ψ c hc), fun c hc => funext (L (i ψ) c (i1 ψ ▸ hc))⟩⟩
  have hl' : IsBoundedHom O (-l) := ⟨by simpa using twistedCocycle_smul_add hl.1 (twistedCocycle_character_sub_one hl.1) (-1), fun u hu => by simpa using hl.2 u hu⟩
  simpa using (((wa p Q O r x hp hr hx).2 _ hl').2 0 _ (W j s _ hl')).2.1 i i2
end ProPGrothendieck.HyperbolicCurves
