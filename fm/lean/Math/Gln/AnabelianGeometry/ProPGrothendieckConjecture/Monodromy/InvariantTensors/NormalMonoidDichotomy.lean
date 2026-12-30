import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.RankAtConePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.InvariantTensors.NormalMonoidStatement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.K
open Matrix Finset Module
theorem slot_condition_of_coordinates {R n m : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m] {ρ d : n → R} {P : Matrix n m R} {Q D δ} {f : R} (o : f ≠ 0) (e : CoordinatesToTensorSlots ρ d P Q *ᵥ D = f • δ) (p : d ᵥ* P = 0) (q : Q *ᵥ ρ = 0) : IsSlotTensor ρ d ![true, false, true, false] δ := ⟨f, o, by
  rw [← e, mulVec_eq_sum]
  refine sum_mem fun s _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨![Pᵀ (s 0), Q (s 1), Pᵀ (s 2), Q (s 3)], fun x => ?_, funext fun s' => (show CoordinatesToTensorSlots _ _ _ _ s' s = ∏ x, ![WedgeMatrix₂ ρ * P, WedgeMatrix₂ d * Qᵀ, WedgeMatrix₂ ρ * P, WedgeMatrix₂ d * Qᵀ] x (s' x) (s x) from rfl).trans (prod_congr rfl fun x _ => ?_)⟩) <;> fin_cases x
  exacts [congrFun p _, (dotProduct_comm ..).trans (congrFun q _), congrFun p _, (dotProduct_comm ..).trans (congrFun q _), congrFun (wm_mulVec_eq_wg ρ (Pᵀ (s 0))) _, congrFun (wm_mulVec_eq_wg d (Q (s 1))) _, congrFun (wm_mulVec_eq_wg ρ (Pᵀ (s 2))) _, congrFun (wm_mulVec_eq_wg d (Q (s 3))) _]⟩
set_option maxHeartbeats 400000 in
theorem s1_holds : S1 := by
  intro k R I n _ _ _ _ _ _ _ _ _ φ ω a ρ d iφ w w' la ⟨u₁, v₁, ni⟩ z h G N l n1 n2 g1 sm c4
  obtain ⟨i, j, ij, xi, xj⟩ : ∃ i j, i ≠ j ∧ a v₁ i ≠ 0 ∧ (a v₁ ᵥ* ω) j ≠ 0 := by
    by_contra! c
    obtain ⟨i, p⟩ := Function.ne_iff.1 (la.ne_zero v₁)
    refine la.ne_zero v₁ (eq_zero_of_vecMul_eq_zero w' (funext fun j => (em (i = j)).elim (fun e => e ▸ (mul_eq_zero.1 ?_).resolve_right p) (c i j · p)))
    exact (Fintype.sum_eq_single i fun j o => mul_eq_zero_of_left (c i j o.symm p) _).symm.trans (show a v₁ ᵥ* ω ⬝ᵥ a v₁ = 0 by simpa [sa, ← vecMul_vecMul] using dotProduct_eq_zero_of_skew (a := of a) w true (Pi.single v₁ 1))
  obtain ⟨m, _, _, c, ci, hc, cm⟩ : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (c : m → n), c.Injective ∧ (∀ r, r ∉ Set.range c ↔ r = i ∨ r = j) ∧ Fintype.card m = Fintype.card n - 2 :=
    ⟨{r // ¬ (r = i ∨ r = j)}, _, inferInstance, (↑), Subtype.val_injective, fun r => by rw [Subtype.range_coe_subtype, Set.mem_setOf, not_not], by rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq_or_eq_of_ne ij]⟩
  have : Nonempty m := Fintype.card_pos_iff.1 (by
    have := la.fintype_card_le_finrank.trans_eq (finrank_fintype_fun_eq_card k)
    exact Nat.pos_of_ne_zero fun o => by simp [show Fintype.card I - 2 = 0 by omega] at l)
  rw [← cm] at l
  obtain ⟨r, r1, r2⟩ := lp_one (h i).1
  obtain ⟨r', r3, r4⟩ := lp_one (h j).2
  have r0 : (r * r').constantCoeff ≠ 0 := fun o => mul_ne_zero xi xj (by simpa [r2, r4] using congrArg (MvPolynomial.eval (Pi.single v₁ 1)) o)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ i * d j := ⟨_, rfl⟩
  have rκ : gr (φ κ) = .X ^ 2 * (r * r') := by rw [hκ, map_mul, map_mul, r1, r3]; ring
  have X0 := PowerSeries.X_ne_zero (R := MvPolynomial I k)
  have κ0 : κ ≠ 0 := fun o => mul_ne_zero (pow_ne_zero 2 X0) (fun o : r * r' = 0 => r0 (by rw [o, map_zero])) (by rw [← rκ, o, map_zero, map_zero])
  have := (MvPowerSeries.constantCoeff.comp φ).charZero
  let K := FractionRing R
  let ι := algebraMap R K
  have iι : Function.Injective ι := IsFractionRing.injective R K
  have ne {x} (o : x ≠ 0) : ι x ≠ 0 := (map_ne_zero_iff ι iι).2 o
  have := charZero_of_injective_algebraMap iι
  have dt (x y : n → R) : ι ∘ x ⬝ᵥ ι ∘ y = 0 ↔ x ⬝ᵥ y = 0 := by rw [← ι.map_dotProduct, map_eq_zero_iff ι iι]
  have k0 : ι κ = (ι ∘ ρ) i * (ι ∘ d) j := hκ ▸ map_mul ..
  have F := isSubquotientCoordinates_of_ne_zero ij ci hc ((dt ..).2 z) (k0 ▸ ne κ0)
  rw [← k0] at F
  let σ (g : G) : RingAut K := IsFractionRing.ringEquivOfRingEquiv g.1.1
  have hσ (g x) : σ g (ι x) = ι (g.1.1 x) := IsFractionRing.ringEquivOfRingEquiv_algebraMap ..
  have mv {A B : Type} [Fintype B] (M : Matrix A B R) (v) : M.map ι *ᵥ (ι ∘ v) = ι ∘ (M *ᵥ v) := funext fun _ => (ι.map_mulVec ..).symm
  have sm' {A : Type} (x : R) (v : A → R) : ι ∘ (x • v) = ι x • ι ∘ v := funext fun _ => map_mul ..
  have ke {τ τ' b u u'} (e : ∀ x, τ' (ι x) = ι (τ x)) (o : PreservesLinesSemilinearly ρ d τ b u u') : PreservesLinesSemilinearly (ι ∘ ρ) (ι ∘ d) τ' (b.map ι) (ι u) (ι u') :=
    ⟨by rw [← sm', ← o.1, ← mv]; exact congrArg _ (funext fun _ => e _), funext fun s => (ι.map_vecMul ..).symm.trans ((congrArg ι (congrFun o.2 s)).trans ((map_mul ..).trans (congrArg _ (e _).symm)))⟩
  have em' (b) : en (ι ∘ ρ) (ι ∘ d) (b.map ι) = ι ∘ en ρ d b := funext fun s => by simp [en, wg]
  have im : en (ι ∘ ρ) (ι ∘ d) '' ((·.map ι) '' N) = (ι ∘ ·) '' (en ρ d '' N) := by simp only [Set.image_image, em']
  have o1 := Matrix.map_one (n := n) ι ι.map_zero ι.map_one
  have cl {A : Type} [Finite A] (v : A → K) : ∃ q ≠ 0, ∃ w, ι ∘ w = ι q • v := by
    obtain ⟨q, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
    choose w e using e
    exact ⟨q, nonZeroDivisors.coe_ne_zero q, w, funext fun s => (e s).trans (Algebra.smul_def ..)⟩
  generalize hP : (SelectionMatrix₃ K c j * WedgeMatrix₂ (ι ∘ d))ᵀ = P, hQ : (ι κ)⁻¹ • (SelectionMatrix₃ K c i * WedgeMatrix₂ (ι ∘ ρ)) = Q at F
  have pq (v : m → K) : ∃ q ≠ 0, ∃ w, d ⬝ᵥ w = 0 ∧ Q *ᵥ (ι ∘ w) = ι q • v := (cl (P *ᵥ v)).imp fun q => .imp_right (.imp fun w e => ⟨by rw [← dt, e, dotProduct_smul, dotProduct_mulVec, F.2.2.1, zero_dotProduct, smul_zero], by rw [e, mulVec_smul, mulVec_mulVec, F.1, one_mulVec]⟩)
  obtain ⟨D, al, iv, fi⟩ := span_or_scalar_of_invariant_tensor F (fun o => ne κ0 (by rw [k0, o]; simp)) (fun o => ne κ0 (by rw [k0, o]; simp)) (σ := σ) (J := fun g => Units.map ι.mapMatrix.toMonoidHom g.1.2.1) (u := fun g => ι g.1.2.2.1) (u' := fun g => ι g.1.2.2.2) (N := (·.map ι) '' N)
    (by rw [im, ← o1, em']; exact ⟨_, n1, rfl⟩) (Set.forall_mem_image.2 fun b o => ⟨let ⟨_, _, e⟩ := (n2 b o).1; ⟨_, _, ke (fun _ => rfl) e⟩, Set.forall_mem_image.2 fun b' o' => by rw [im, ← Matrix.map_mul, em']; exact ⟨_, (n2 b o).2 b' o', rfl⟩⟩)
    (fun g => ⟨ke (hσ g) (g1 _ g.2).1, by
      rw [im, ← (g1 _ g.2).2, Set.image_image, Set.image_image]
      refine Set.image_congr fun b _ => .trans (congrArg _ ?_) (em' _)
      rw [Matrix.map_mul, Matrix.map_mul, show (b.map ι).map (σ g) = (b.map g.1.1).map ι from Matrix.ext fun _ _ => hσ ..]; rfl⟩) fun W e => by
    refine (sm ⟨⟨⟨{w | d ⬝ᵥ w = 0 ∧ Q *ᵥ (ι ∘ w) ∈ W}, fun {x y} p q => ⟨by rw [dotProduct_add, p.1, q.1, add_zero], by rw [show ι ∘ (x + y) = ι ∘ x + ι ∘ y from funext fun _ => map_add .., mulVec_add]; exact W.add_mem p.2 q.2⟩⟩, dotProduct_zero _,
      by rw [show ι ∘ (0 : n → R) = 0 from funext fun _ => map_zero _, mulVec_zero]; exact W.zero_mem⟩, fun x w p => ⟨by rw [dotProduct_smul, p.1, smul_zero], by rw [sm', mulVec_smul]; exact W.smul_mem _ p.2⟩⟩
      ⟨⟨z, F.2.1 ▸ W.zero_mem⟩, fun w => ⟨And.left, fun f o p => ⟨(smul_eq_zero.1 ((dotProduct_smul ..).symm.trans p.1)).resolve_left o, (W.smul_mem_iff (ne o)).1 (by rw [← mulVec_smul, ← sm']; exact p.2)⟩⟩⟩
      fun g o w p => ⟨by rw [dotProduct_mulVec, (g1 g o).1.2, smul_dotProduct, show g.1 ∘ d ⬝ᵥ g.1 ∘ w = 0 from (g.1.toRingHom.map_dotProduct ..).symm.trans (by rw [p.1, map_zero]), smul_zero],
        by rw [← mv, show ι ∘ g.1 ∘ w = σ ⟨g, o⟩ ∘ ι ∘ w from funext fun _ => (hσ ⟨g, o⟩ _).symm]; exact e ⟨g, o⟩ _ ((dt ..).2 p.1) p.2⟩).imp (fun t => eq_bot_iff.2 fun v p => ?_) fun t => eq_top_iff.2 fun v _ => ?_ <;> obtain ⟨q, q0, w, w1, w2⟩ := pq v
    · refine (smul_eq_zero.1 (w2.symm.trans ?_)).resolve_left (ne q0)
      rw [← hQ, smul_mulVec, ← mulVec_mulVec, ← wedgeMatrix_map, mv, wm_mulVec_eq_wg, t w ⟨w1, w2 ▸ W.smul_mem _ p⟩, show ι ∘ (0 : n × n → R) = 0 from funext fun _ => map_zero _, mulVec_zero, smul_zero]
    exact (W.smul_mem_iff (ne q0)).1 (w2 ▸ (t w w1).2)
  obtain ⟨q, q0, D', e⟩ := cl D
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  obtain ⟨f, δ, pv, fδ⟩ : ∃ (f : R) (δ : _), IsPrimitiveVector₂ δ ∧ CoordinatesToTensorSlots ρ d (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ D' = f • δ := let ⟨δ, p, q⟩ := extract_gcd (CoordinatesToTensorSlots ρ d (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ D') ⟨fun _ => (i, i), mem_univ _⟩
    ⟨_, δ, fun x o => isUnit_of_dvd_one (q ▸ dvd_gcd fun s _ => o s), funext fun s => p s (mem_univ _)⟩
  have sS {A B : Type} [CommRing A] [CommRing B] (ε : A →+* B) (i) : (SelectionMatrix₃ _ c i).map ε = SelectionMatrix₃ _ c i := Matrix.ext fun _ _ => by simp [SelectionMatrix₃, apply_ite ε]
  have sT {A B : Type} [CommRing A] [CommRing B] (ε : A →+* B) (t) : ε ∘ (tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ t) = tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ (ε ∘ t) := (map_tn_mulVec ..).trans (congrArg (tn · *ᵥ (ε ∘ t)) (funext fun x => by fin_cases x <;> exact sS ..))
  have e1 : f • tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ δ = κ ^ 4 • D' := by
    have a1 := (Matrix.mul_assoc ..).symm.trans (transpose_mul_eq_smul_one_sub_vecMulVec ij ci hc z).1
    have a2 := (Matrix.mul_assoc ..).symm.trans (transpose_mul_eq_smul_one_sub_vecMulVec ij.symm ci (fun r => (hc r).trans or_comm) ((dotProduct_comm ..).trans z)).1
    rw [mul_comm (d j)] at a2
    rw [← mulVec_smul, ← fδ, mulVec_mulVec, CoordinatesToTensorSlots, kroneckerFamily_mul₂, ← Fin.prod_const, ← one_mulVec (_ • _), mulVec_smul, ← smul_mulVec, ← kroneckerFamily_one₂, prod_smul_tn, hκ]
    exact congrArg (tn · *ᵥ D') (funext fun x => by fin_cases x; exacts [a1, a2, a1, a2])
  have f0 : f ≠ 0 := fun o => by
    obtain rfl : D' = 0 := (smul_eq_zero.1 (e1.symm.trans (o ▸ zero_smul ..))).resolve_left (pow_ne_zero _ κ0)
    obtain rfl : D = 0 := (smul_eq_zero.1 (e.symm.trans (funext fun _ => map_zero _))).resolve_left (ne q0)
    simpa using al.2 _ (.inl rfl)
  have q1 := mul_ne_zero (pow_ne_zero 2 κ0) q0
  have sl : IsSlotTensor ρ d ![true, false, true, false] δ := slot_condition_of_coordinates f0 fδ (by rw [vecMul_transpose, ← mulVec_mulVec, wm_mulVec_self, mulVec_zero]) (by rw [← mulVec_mulVec, wm_mulVec_self, mulVec_zero])
  have e2 : ι f • ι ∘ δ = ι (κ ^ 2 * q) • CoordinatesToTensorSlots (ι ∘ ρ) (ι ∘ d) P Q *ᵥ D := by
    rw [← sm', ← fδ, CoordinatesToTensorSlots, map_tn_mulVec, e, mulVec_smul, map_mul, mul_comm, mul_smul, ← smul_mulVec (ι (κ ^ 2)), show ι (κ ^ 2) = ∏ x, ![1, ι κ, 1, ι κ] x by simp [Fin.prod_univ_four, sq], CoordinatesToTensorSlots, prod_smul_tn]
    exact congrArg (ι q • tn · *ᵥ D) (funext fun x => by fin_cases x <;> simp [← hP, ← hQ, Matrix.map_mul, wedgeMatrix_map, transpose_map, sS, ne κ0])
  have or := (c4 _ δ f _ rfl f0 q1 pv sl fun g o => funext fun s => iι (by
    have a1 := congrFun (iv ⟨g, o⟩) s
    have a2 : ι (g.1 f) • ι ∘ g.1 ∘ δ = ι (g.1 (κ ^ 2 * q)) • σ ⟨g, o⟩ ∘ (CoordinatesToTensorSlots (ι ∘ ρ) (ι ∘ d) P Q *ᵥ D) := funext fun s => by simpa only [Pi.smul_apply, smul_eq_mul, map_mul (σ _), hσ, Function.comp] using congrArg (σ ⟨g, o⟩) (congrFun e2 s)
    have a3 := congrArg (fun t => ((ac ![true, false, true, false] g.2.1).map ι *ᵥ t) s) a2
    rw [show ∀ y : Fin 4 → Bool, ac y (Units.map ι.mapMatrix.toMonoidHom g.2.1) = (ac y g.2.1).map ι from fun y => Matrix.ext fun _ _ => by
      simp only [ac, map_apply, of_apply, map_prod, map_mul]; exact prod_congr rfl fun x _ => by cases y x <;> rfl] at a1
    have a4 := congrFun e2 s
    simp only [mulVec_smul, mv, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul ι, map_pow ι] at a1 a3 a4 ⊢
    linear_combination ι g.2.2.2 ^ 2 * (ι κ ^ 2 * ι q) * a3 + ι (g.1 (κ ^ 2 * q)) * (ι κ ^ 2 * ι q) * a1 - ι g.2.2.1 ^ 2 * ι (g.1 (κ ^ 2 * q)) * a4)).2
  obtain ⟨E, hE⟩ := ENat.ne_top_iff_exists.1 (mt MvPowerSeries.order_eq_top_iff.1 ((map_ne_zero_iff φ iφ).2 f0))
  obtain ⟨f', f1, f2⟩ := exists_grading_eq_X_pow_mul hE.le
  obtain ⟨q', q2, q3⟩ := exists_grading_eq_X_pow_mul (hE.trans or).le
  have o4 := chainDegreesNonneg_holds k R I n φ ω a ρ d iφ w w' la ⟨_, _, ni⟩ z h _ _ δ sl
  choose t t1 t2 using fun s => exists_grading_eq_X_pow_mul (o4.trans (iInf_le _ s))
  have c0 : (of a * ω) *ᵥ (Pi.single v₁ 1 ᵥ* of a) ≠ 0 := fun c => ni (by rw [single_one_vecMul] at c; exact congrFun c u₁)
  obtain ⟨ξ, p1, p2, -⟩ := pt_ex (mul_ne_zero (f2 ▸ lp_ne hE.symm) (mul_ne_zero (pow_ne_zero 2 r0) (q3 ▸ lp_ne (hE.trans or).symm))) c0 c0
  let ε := (MvPolynomial.eval ξ).comp PowerSeries.constantCoeff
  replace p1 : ε f' ≠ 0 ∧ ε ((r * r') ^ 2 * q') ≠ 0 := by simpa only [ε, map_mul, map_pow, mul_ne_zero_iff, RingHom.comp_apply] using p1
  have p3 : sa ω (of a) true ξ i * sa ω (of a) false ξ j ≠ 0 := fun o => p1.2 (by rw [map_mul, map_pow, map_mul, show ε r * ε r' = 0 from (congrArg₂ _ (r2 ξ) (r4 ξ)).trans o]; simp)
  let L := FractionRing (PowerSeries (MvPolynomial I k))
  let ψ := algebraMap (PowerSeries (MvPolynomial I k)) L
  have iψ : Function.Injective ψ := IsFractionRing.injective _ L
  let χ : K →+* L := IsFractionRing.lift (g := ψ.comp (gr.comp φ)) (iψ.comp (gr_in.comp iφ))
  have f3 : ψ f' ≠ 0 := (map_ne_zero_iff ψ iψ).2 fun o => p1.1 (o ▸ map_zero ε)
  generalize hT : tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ t = T
  have e3 : ψ ∘ T = (ψ ((r * r') ^ 2 * q') / ψ f') • χ ∘ D := funext fun s => by
    have a1 := congrArg χ (congrFun e s)
    have a2 := congrArg (ψ.comp (gr.comp φ)) (congrFun e1 s)
    have a3 := congrArg ψ (congrFun (sT (gr.comp φ) δ) s)
    rw [show gr.comp φ ∘ δ = (.X ^ 4 : PowerSeries (MvPolynomial I k)) • t from funext t1, mulVec_smul, hT] at a3
    have a4 := congrArg ψ q2
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, RingHom.comp_apply, show ∀ x, χ (ι x) = ψ (gr (φ x)) from fun x => IsFractionRing.lift_algebraMap .., f1, rκ] at a1 a2 a3 a4 ⊢
    rw [a1, a3] at a2
    rw [div_mul_eq_mul_div, eq_div_iff f3]
    exact mul_left_cancel₀ (pow_ne_zero (E + 4) ((map_ne_zero_iff ψ iψ).2 X0)) (by linear_combination a2 + ψ .X ^ 4 * (ψ r * ψ r') ^ 2 * χ (D s) * a4)
  have al' : IsAlgebraProjector 1 1 ((ε f' / ε ((r * r') ^ 2 * q')) • ε ∘ T) := scaledAlgebra_isContinuousActionFixing ((isAlgebraProjector_map ε).1 ((isAlgebraProjector_map ψ).2 iψ (by rw [e3]; exact scaledAlgebra_isContinuousActionFixing ((isAlgebraProjector_map χ).1 al) _ (by simp) (by rw [map_one, mul_one, one_mul, mul_div_cancel₀ _ f3])))) _ p1.1 (by rw [one_mul, mul_one, div_mul_cancel₀ _ p1.2])
  have e4 : ε ∘ T = tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ fun s => (lp 4 (φ (δ s))).eval ξ := by rw [← hT, sT, show ε ∘ t = _ from funext fun s => congrArg (MvPolynomial.eval ξ) (t2 s)]
  obtain ⟨g, g2, g3⟩ := exists_sq_le_finrank_range_pr_or_ca (a := of a) w w' la (fun s => homogeneousPart_isHomogeneous 4 (φ (δ s))) rfl (gr_sl (a := of a) iφ w' z h sl o4) (x := ξ) (z := Pi.single v₁ 1) (fun o => p2 ((sa_ne w false).1 ((dotProduct_comm ..).trans o))) (inv_ne_zero p3) (isSubquotientCoordinates_of_ne_zero ij ci hc (dotProduct_eq_zero_of_skew w true ξ) p3)
    (by rw [e4]) al' l
  have sε : Function.Surjective ε := fun x => ⟨.C (.C x), by simp [ε]⟩
  obtain ⟨g', g4, g5⟩ : ∃ g' ∈ [pr D, ca D], finrank k (LinearMap.range g) ≤ finrank K (LinearMap.range g') := by
    obtain rfl | rfl := List.mem_pair.1 g2
    exacts [⟨_, .head _, fr_le sε iψ χ (fun s => of fun x y => T ![x, y, s.2, s.1]) fun s => ⟨Matrix.ext fun _ _ => projector_single .., Matrix.ext fun _ _ => (congrFun e3 _).trans (congrArg (_ * χ ·) (projector_single ..).symm)⟩⟩,
      ⟨_, .tail _ (.head _), fr_le sε iψ χ (fun s => of fun x y => T ![x, s.1, s.2, y]) fun s => ⟨Matrix.ext fun _ _ => ca_single_apply .., Matrix.ext fun _ _ => (congrFun e3 _).trans (congrArg (_ * χ ·) (ca_single_apply ..).symm)⟩⟩]
  refine (fi g' g4 (l.trans_le (Nat.mul_le_mul_left _ (g3.trans g5)))).imp (fun t b _ _ o => ?_) fun t b o => ?_
  · obtain ⟨x, p⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ _ (t _ _ _ (ke (fun _ => rfl) o))
    rw [im, em'] at p
    exact ⟨x, nonZeroDivisors.coe_ne_zero x, (Submodule.apply_mem_span_image_iff_mem_span (f := (Algebra.linearMap R K).compLeft _) iι.comp_left).1 (by rw [map_smul]; exact p)⟩
  obtain ⟨x, p⟩ := t _ ⟨b, o, rfl⟩
  obtain ⟨y, y0, x', s⟩ := cl fun _ : Unit => x
  exact ⟨y, x' (), y0, iι.comp_left (by simp only [sm', ← em', o1, p, smul_smul]; exact congrArg (· • _) (congrFun s ()).symm)⟩
end ProPGrothendieck.MonodromyTensorLemmas.K
