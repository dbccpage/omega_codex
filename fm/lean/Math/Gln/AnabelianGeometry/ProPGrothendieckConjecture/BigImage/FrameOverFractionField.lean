import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.FrameTensorReduction

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
open MvPowerSeries in
theorem order_map_mvPowerSeries_of_field_hom {k k' I : Type} [Field k] [Field k'] (ι : k →+* k') (F : MvPowerSeries I k) : (map ι F).order = F.order := by
  exact le_antisymm (le_order fun d h => ι.injective ((coeff_map ..).symm.trans ((coeff_of_lt_order h).trans ι.map_zero.symm))) (le_order fun d h => by rw [coeff_map, coeff_of_lt_order h, map_zero])
set_option maxHeartbeats 800000 in
theorem frameOverFractionField_holds : FrameOverFractionField := by
  intro k₀ R I n _ _ _ _ _ _ _ _ _ φ₀ ω₀ a₀ ρ d iφ₀ w₀ w₀' la₀ ni z h₀ K m Γ _ _ _ _ _ c i j σ₀ J u cd ⟨ij, ci, hc⟩ g1
  have o4 := chainDegreesNonneg_holds k₀ R I n φ₀ ω₀ a₀ ρ d iφ₀ w₀ w₀' la₀ ni z h₀ _ ![true, false, true, false]
  obtain ⟨k, _, _, φ, ω, a, ξ, iφ, w, w', la, h, eo, gen⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (φ : R →+* MvPowerSeries I k) (ω : Matrix n n k) (a : I → n → k) (ξ : I → k), Function.Injective φ ∧ ωᵀ = -ω ∧ ω.det ≠ 0 ∧ LinearIndependent k a ∧
      (∀ l, 2 ≤ (φ (ρ l) - ∑ i, a i l • .X i).order ∧ 2 ≤ (φ (d l) - ∑ i, (a i ᵥ* ω) l • .X i).order) ∧ (∀ x, (φ₀ x).order = (φ x).order) ∧ ∀ x E, lp E (φ x) ≠ 0 → (lp E (φ x)).eval ξ ≠ 0 := by
    let k := FractionRing (MvPolynomial I k₀)
    let ι := algebraMap k₀ k
    refine ⟨k, inferInstance, charZero_of_injective_algebraMap ι.injective, (MvPowerSeries.map ι).comp φ₀, ω₀.map ι, fun i => ι ∘ a₀ i, fun i => algebraMap (MvPolynomial I k₀) k (.X i), fun x y e => iφ₀ (MvPowerSeries.ext fun s => ι.injective (congrArg (MvPowerSeries.coeff s) e)),
      by rw [← transpose_map, w₀, Matrix.map_neg _ ι.map_neg], by rw [← RingHom.mapMatrix_apply, ← ι.map_det]; simpa, linearIndependent_algebraMap_comp_iff.2 la₀, fun l => ⟨(h₀ l).1.trans_eq ((order_map_mvPowerSeries_of_field_hom ι _).symm.trans (congrArg _ ?_)), (h₀ l).2.trans_eq ((order_map_mvPowerSeries_of_field_hom ι _).symm.trans (congrArg _ ?_))⟩,
      fun _ => (order_map_mvPowerSeries_of_field_hom ι _).symm, fun x E o => ?_⟩
    iterate 2 simp [MvPowerSeries.smul_eq_C_mul, ← ι.map_vecMul]
    have : lp E ((MvPowerSeries.map ι).comp φ₀ x) = (lp E (φ₀ x)).map ι := by simp [MonodromyTensorLemmas.K.lp]
    rw [this] at o ⊢
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, show (fun i => algebraMap (MvPolynomial I k₀) k (.X i)) = algebraMap (MvPolynomial I k₀) k ∘ .X from rfl, MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_X_left_apply]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ k)).2 fun z => o (by simp [z])
  simp only [od, eo] at o4 ⊢
  clear eo h₀ ni la₀ w₀' w₀ iφ₀ φ₀
  have su : Function.Surjective (sa ω (of a) true) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [cd])).1 (vecMul_injective_iff.2 la)
  have cc : ∀ {x G} {E : ℕ}, gr (φ x) = .X ^ E * G → G.constantCoeff ≠ 0 → G.constantCoeff.eval ξ ≠ 0 := fun {x G E} e => by
    have := congrArg (PowerSeries.coeff (0 + E)) e
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_zero_eq_constantCoeff, zero_add] at this
    rw [← this, show PowerSeries.coeff E (gr (φ x)) = lp E (φ x) by simp [gr]]; exact gen x E
  obtain ⟨r, r1, r2⟩ := lp_one (h i).1
  obtain ⟨r', r3, r4⟩ := lp_one (h j).2
  have r0 : (r * r').constantCoeff ≠ 0 := by
    obtain ⟨x, e⟩ := su (Pi.single i 1)
    obtain ⟨y, e'⟩ := su (Pi.single j 1 ᵥ* ω⁻¹)
    have e2 : sa ω (of a) false y = Pi.single j 1 := (vecMul_vecMul ..).symm.trans ((congrArg (· ᵥ* ω) e').trans (by rw [vecMul_vecMul, nonsing_inv_mul _ w'.isUnit, vecMul_one]))
    exact (map_mul ..).trans_ne (mul_ne_zero (fun o => by simpa [o] using (r2 x).trans (congrFun e i)) fun o => by simpa [o] using (r4 y).trans (congrFun e2 j))
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ i * d j := ⟨_, rfl⟩
  have rκ : gr (φ κ) = .X ^ 2 * (r * r') := by rw [hκ, map_mul, map_mul, r1, r3]; ring
  have X0 := PowerSeries.X_ne_zero (R := MvPolynomial I k)
  have κ0 : κ ≠ 0 := fun o => mul_ne_zero (pow_ne_zero 2 X0) (fun o : r * r' = 0 => r0 (by rw [o, map_zero])) (by rw [← rκ, o, map_zero, map_zero])
  have := (MvPowerSeries.constantCoeff.comp φ).charZero
  let ι := algebraMap R K
  have iι : Function.Injective ι := IsFractionRing.injective R K
  have ne {x} (o : x ≠ 0) : ι x ≠ 0 := (map_ne_zero_iff ι iι).2 o
  have := charZero_of_injective_algebraMap iι
  have dt (x y : n → R) : ι ∘ x ⬝ᵥ ι ∘ y = 0 ↔ x ⬝ᵥ y = 0 := by rw [← ι.map_dotProduct, map_eq_zero_iff ι iι]
  have k0 : ι κ = (ι ∘ ρ) i * (ι ∘ d) j := hκ ▸ map_mul ..
  have F := isSubquotientCoordinates_of_ne_zero ij ci hc ((dt ..).2 z) (k0 ▸ ne κ0)
  rw [← k0] at F
  let σ (g : Γ) : RingAut K := IsFractionRing.ringEquivOfRingEquiv (σ₀ g)
  have hσ (g x) : σ g (ι x) = ι (σ₀ g x) := IsFractionRing.ringEquivOfRingEquiv_algebraMap ..
  have mv {A B : Type} [Fintype B] (M : Matrix A B R) (v) : M.map ι *ᵥ (ι ∘ v) = ι ∘ (M *ᵥ v) := funext fun _ => (ι.map_mulVec ..).symm
  have sm' {A : Type} (x : R) (v : A → R) : ι ∘ (x • v) = ι x • ι ∘ v := funext fun _ => map_mul ..
  have ke {τ τ' b u u'} (e : ∀ x, τ' (ι x) = ι (τ x)) (o : PreservesLinesSemilinearly ρ d τ b u u') : PreservesLinesSemilinearly (ι ∘ ρ) (ι ∘ d) τ' (b.map ι) (ι u) (ι u') :=
    ⟨by rw [← sm', ← o.1, ← mv]; exact congrArg _ (funext fun _ => e _), funext fun s => (ι.map_vecMul ..).symm.trans ((congrArg ι (congrFun o.2 s)).trans ((map_mul ..).trans (congrArg _ (e _).symm)))⟩
  have cl {A : Type} [Finite A] (v : A → K) : ∃ q ≠ 0, ∃ w, ι ∘ w = ι q • v := by
    obtain ⟨q, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) v
    choose w e using e
    exact ⟨q, nonZeroDivisors.coe_ne_zero q, w, funext fun s => (e s).trans (Algebra.smul_def ..)⟩
  generalize hP : (SelectionMatrix₃ K c j * WedgeMatrix₂ (ι ∘ d))ᵀ = P, hQ : (ι κ)⁻¹ • (SelectionMatrix₃ K c i * WedgeMatrix₂ (ι ∘ ρ)) = Q at F
  have pq (v : m → K) : ∃ q ≠ 0, ∃ w, d ⬝ᵥ w = 0 ∧ Q *ᵥ (ι ∘ w) = ι q • v := (cl (P *ᵥ v)).imp fun q => .imp_right (.imp fun w e => ⟨by rw [← dt, e, dotProduct_smul, dotProduct_mulVec, F.2.2.1, zero_dotProduct, smul_zero], by rw [e, mulVec_smul, mulVec_mulVec, F.1, one_mulVec]⟩)
  choose γ γ1 γ2 γ4 using frame_action_on_two_and_four_tensors F (fun o => ne κ0 (by rw [k0, o]; simp)) (fun o => ne κ0 (by rw [k0, o]; simp)) (σ := σ) (J := fun g => Units.map ι.mapMatrix.toMonoidHom (J g)) (u := fun _ => ι 1) (u' := fun g => ι (u g)) fun g => by exact ke (hσ g) (g1 g)
  have sc {A : Type} (g) (w : A → R) : ι ∘ σ₀ g ∘ w = σ g ∘ ι ∘ w := funext fun _ => (hσ g _).symm
  have am {l} (y : Fin l → Bool) (g) : ac y (Units.map ι.mapMatrix.toMonoidHom (J g)) = (ac y (J g)).map ι := Matrix.ext fun _ _ => by
    simp only [ac, map_apply, of_apply, map_prod, map_mul]; exact prod_congr rfl fun x _ => by cases y x <;> rfl
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid R) := inferInstance
  have gc {l} (v : (Fin l → n × n) → R) : ∃ (f : R) (δ : _), IsPrimitiveVector₂ δ ∧ v = f • δ := let ⟨δ, p, q⟩ := extract_gcd v ⟨fun _ => (i, i), mem_univ _⟩
    ⟨_, δ, fun x o => isUnit_of_dvd_one (q ▸ dvd_gcd fun s _ => o s), funext fun s => p s (mem_univ _)⟩
  have sS {A B : Type} [CommRing A] [CommRing B] (ε : A →+* B) (i) : (SelectionMatrix₃ _ c i).map ε = SelectionMatrix₃ _ c i := Matrix.ext fun _ _ => by simp [SelectionMatrix₃, apply_ite ε]
  have sT {A B : Type} [CommRing A] [CommRing B] (ε : A →+* B) (t) : ε ∘ (tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ t) = tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ (ε ∘ t) := (map_tn_mulVec ..).trans (congrArg (tn · *ᵥ (ε ∘ t)) (funext fun x => by fin_cases x <;> exact sS ..))
  rw [← hκ]
  refine ⟨κ0, fun g => (σ g, γ g), fun g => ⟨hσ g, fun w o q e => ?_⟩, fun sm W e => ?_, fun c4 => ?_, fun ⟨B, B0, hB⟩ => ?_⟩
  · have : ∀ w, q w = Q *ᵥ (ι ∘ w) := fun w => by rw [e, ← hQ, smul_mulVec, ← wedgeMatrix_map, ← sS ι, ← Matrix.map_mul, mv]
    rw [this, this, ← mv, sc]; exact γ1 g _ ((dt ..).2 o)
  · replace e := fun g w z o => (γ1 g w z).symm ▸ e _ ⟨g, rfl⟩ (Q *ᵥ w) o
    refine (sm ⟨⟨⟨{w | d ⬝ᵥ w = 0 ∧ Q *ᵥ (ι ∘ w) ∈ W}, fun {x y} p q => ⟨by rw [dotProduct_add, p.1, q.1, add_zero], by rw [show ι ∘ (x + y) = ι ∘ x + ι ∘ y from funext fun _ => map_add .., mulVec_add]; exact W.add_mem p.2 q.2⟩⟩, dotProduct_zero _,
      by rw [show ι ∘ (0 : n → R) = 0 from funext fun _ => map_zero _, mulVec_zero]; exact W.zero_mem⟩, fun x w p => ⟨by rw [dotProduct_smul, p.1, smul_zero], by rw [sm', mulVec_smul]; exact W.smul_mem _ p.2⟩⟩
      ⟨⟨z, F.2.1 ▸ W.zero_mem⟩, fun w => ⟨And.left, fun f o p => ⟨(smul_eq_zero.1 ((dotProduct_smul ..).symm.trans p.1)).resolve_left o, (W.smul_mem_iff (ne o)).1 (by rw [← mulVec_smul, ← sm']; exact p.2)⟩⟩⟩
      fun g w p => ⟨by rw [dotProduct_mulVec, (g1 g).2, smul_dotProduct, show σ₀ g ∘ d ⬝ᵥ σ₀ g ∘ w = 0 from ((σ₀ g).toRingHom.map_dotProduct ..).symm.trans (by rw [p.1, map_zero]), smul_zero],
        by rw [← mv, show ι ∘ σ₀ g ∘ w = σ g ∘ ι ∘ w from funext fun _ => (hσ g _).symm]; exact e g _ ((dt ..).2 p.1) p.2⟩).imp (fun t => eq_bot_iff.2 fun v p => ?_) fun t => eq_top_iff.2 fun v _ => ?_ <;> obtain ⟨q, q0, w, w1, w2⟩ := pq v
    · refine (smul_eq_zero.1 (w2.symm.trans ?_)).resolve_left (ne q0)
      rw [← hQ, smul_mulVec, ← mulVec_mulVec, ← wedgeMatrix_map, mv, wm_mulVec_eq_wg, t w ⟨w1, w2 ▸ W.smul_mem _ p⟩, show ι ∘ (0 : n × n → R) = 0 from funext fun _ => map_zero _, mulVec_zero, smul_zero]
    exact (W.smul_mem_iff (ne q0)).1 (w2 ▸ (t w w1).2)
  swap
  · obtain ⟨q, q0, D', e⟩ := cl fun s : Fin 2 → m => B (s 0) (s 1)
    obtain ⟨f, δ, pv, fδ⟩ := gc (tn ![WedgeMatrix₂ ρ * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ, WedgeMatrix₂ ρ * (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ] *ᵥ D')
    have e2 : ι f • ι ∘ δ = ι q • tn ![WedgeMatrix₂ (ι ∘ ρ) * P, WedgeMatrix₂ (ι ∘ ρ) * P] *ᵥ fun s => B (s 0) (s 1) := by
      rw [← sm', ← fδ, map_tn_mulVec, e, mulVec_smul]
      exact congrArg (ι q • tn · *ᵥ _) (funext fun x => by fin_cases x <;> simp [← hP, Matrix.map_mul, wedgeMatrix_map, transpose_map, sS])
    have f0 : f ≠ 0 := fun o => by
      have a1 := (Matrix.mul_assoc ..).symm.trans (transpose_mul_eq_smul_one_sub_vecMulVec ij ci hc z).1
      have := congrArg (tn ![SelectionMatrix₃ R c i, SelectionMatrix₃ R c i] *ᵥ ·) fδ
      simp only [o, zero_smul, mulVec_zero, mulVec_mulVec, kroneckerFamily_mul₂] at this
      rw [show (fun x => _) = fun _ : Fin 2 => κ • (1 : Matrix m m R) from funext fun x => by fin_cases x <;> exact hκ ▸ a1, ← prod_smul_tn, kroneckerFamily_one₂, smul_mulVec, one_mulVec, smul_eq_zero, or_iff_right (by simp [κ0])] at this
      exact B0 (Matrix.ext fun x y => by simpa [this, ne q0] using congrFun e ![x, y])
    refine ⟨δ, pv, ⟨f, f0, ?_⟩, fun g => ?_⟩
    · have p : d ᵥ* (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ = 0 := by rw [vecMul_transpose, ← mulVec_mulVec, wm_mulVec_self, mulVec_zero]
      generalize (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ = P' at p fδ
      rw [← fδ, mulVec_eq_sum]
      refine sum_mem fun s _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨fun x => P'ᵀ (s x), fun x => ?_, funext fun s' => (show tn ![WedgeMatrix₂ ρ * P', WedgeMatrix₂ ρ * P'] s' s = ∏ x, ![WedgeMatrix₂ ρ * P', WedgeMatrix₂ ρ * P'] x (s' x) (s x) from rfl).trans (prod_congr rfl fun x _ => ?_)⟩) <;> fin_cases x
      exacts [congrFun p _, congrFun p _, congrFun (wm_mulVec_eq_wg ρ (P'ᵀ (s 0))) _, congrFun (wm_mulVec_eq_wg ρ (P'ᵀ (s 1))) _]
    obtain ⟨x, hx⟩ := hB _ ⟨g, rfl⟩
    obtain ⟨y, y0, x', s⟩ := cl fun _ : Unit => x
    refine ⟨σ₀ g f * q * y, by simp [f0, q0, y0], σ₀ g q * x' () * f, funext fun t => iι ?_⟩
    have a1 := γ2 g fun s => B (s 0) (s 1)
    rw [show tn ![(γ g).1, (γ g).1] *ᵥ (σ g ∘ fun s => B (s 0) (s 1)) = x • fun s => B (s 0) (s 1) from funext fun s => .trans (by
      simp [tn, mulVec, dotProduct, mul_apply, sum_mul, ← (piFinTwoEquiv fun _ => m).symm.sum_comp, Fintype.sum_prod_type_right, mul_right_comm]) (congrFun₂ hx (s 0) (s 1)), am] at a1
    have a2 : ι (σ₀ g f) • ι ∘ σ₀ g ∘ δ = ι (σ₀ g q) • σ g ∘ (_ *ᵥ _) := funext fun s => by simpa only [Pi.smul_apply, smul_eq_mul, map_mul (σ _), hσ, Function.comp] using congrArg (σ g) (congrFun e2 s)
    have a3 := congrArg (fun v => ((ac ![true, true] (J g)).map ι *ᵥ v) t) a2
    have a4 := congrFun e2 t
    have a5 := congrFun s ()
    simp only [mulVec_smul, mv, a1, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul ι, map_one] at a3 a4 a5 ⊢
    linear_combination ι q * ι y * a3 - ι (σ₀ g q) * ι (x' ()) * a4 - ι (σ₀ g q) * ι q * (tn ![WedgeMatrix₂ (ι ∘ ρ) * P, WedgeMatrix₂ (ι ∘ ρ) * P] *ᵥ fun s => B (s 0) (s 1)) t * a5
  let ε := (MvPolynomial.eval ξ).comp PowerSeries.constantCoeff
  have p2 : ε (r * r') ≠ 0 := cc rκ r0
  have p3 : sa ω (of a) true ξ i * sa ω (of a) false ξ j ≠ 0 := fun o => p2 ((map_mul ..).trans ((congrArg₂ _ (r2 ξ) (r4 ξ)).trans o))
  let L := FractionRing (PowerSeries (MvPolynomial I k))
  let ψ := algebraMap (PowerSeries (MvPolynomial I k)) L
  have iψ : Function.Injective ψ := IsFractionRing.injective _ L
  let χ : K →+* L := IsFractionRing.lift (g := ψ.comp (gr.comp φ)) (iψ.comp (gr_in.comp iφ))
  obtain ⟨O, e₀, hO⟩ := exists_subring_extending_specialization iψ ε χ
  obtain ⟨Ω, Ω1, Ω2, hΩ⟩ := quartic_tensor_isFixedByTransvections w w' su rfl (x := ξ) (fun o => p3 (by simp [o])) (inv_ne_zero p3) (isSubquotientCoordinates_of_ne_zero ij ci hc (dotProduct_eq_zero_of_skew w true ξ) p3)
  refine ⟨k, inferInstance, inferInstance, O, e₀, Ω, Ω1, Ω2, fun D iv => ?_⟩
  obtain rfl | D0 := eq_or_ne D 0
  · exact ⟨0, rfl, fun _ _ _ => by rw [show e₀ ∘ (0 : (Fin 4 → m) → O) = 0 from funext fun _ => map_zero _, mulVec_zero], fun _ => rfl⟩
  replace iv := fun g => (γ4 g D).trans (congrArg (_ • _ *ᵥ ·) (iv _ ⟨g, rfl⟩))
  obtain ⟨q, q0, D', e⟩ := cl D
  obtain ⟨f, δ, pv, fδ⟩ := gc (CoordinatesToTensorSlots ρ d (SelectionMatrix₃ R c j * WedgeMatrix₂ d)ᵀ (SelectionMatrix₃ R c i * WedgeMatrix₂ ρ) *ᵥ D')
  have e1 : f • tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ δ = κ ^ 4 • D' := by
    have a1 := (Matrix.mul_assoc ..).symm.trans (transpose_mul_eq_smul_one_sub_vecMulVec ij ci hc z).1
    have a2 := (Matrix.mul_assoc ..).symm.trans (transpose_mul_eq_smul_one_sub_vecMulVec ij.symm ci (fun r => (hc r).trans or_comm) ((dotProduct_comm ..).trans z)).1
    rw [mul_comm (d j)] at a2
    rw [← mulVec_smul, ← fδ, mulVec_mulVec, CoordinatesToTensorSlots, kroneckerFamily_mul₂, ← Fin.prod_const, ← one_mulVec (_ • _), mulVec_smul, ← smul_mulVec, ← kroneckerFamily_one₂, prod_smul_tn, hκ]
    exact congrArg (tn · *ᵥ D') (funext fun x => by fin_cases x; exacts [a1, a2, a1, a2])
  have f0 : f ≠ 0 := fun o => by
    obtain rfl : D' = 0 := (smul_eq_zero.1 (e1.symm.trans (o ▸ zero_smul ..))).resolve_left (pow_ne_zero _ κ0)
    exact D0 <| (smul_eq_zero.1 (e.symm.trans (funext fun _ => map_zero _))).resolve_left (ne q0)
  have q1 := mul_ne_zero (pow_ne_zero 2 κ0) q0
  have sl : IsSlotTensor ρ d ![true, false, true, false] δ := slot_condition_of_coordinates f0 fδ (by rw [vecMul_transpose, ← mulVec_mulVec, wm_mulVec_self, mulVec_zero]) (by rw [← mulVec_mulVec, wm_mulVec_self, mulVec_zero])
  have e2 : ι f • ι ∘ δ = ι (κ ^ 2 * q) • CoordinatesToTensorSlots (ι ∘ ρ) (ι ∘ d) P Q *ᵥ D := by
    rw [← sm', ← fδ, CoordinatesToTensorSlots, map_tn_mulVec, e, mulVec_smul, map_mul, mul_comm, mul_smul, ← smul_mulVec (ι (κ ^ 2)), show ι (κ ^ 2) = ∏ x, ![1, ι κ, 1, ι κ] x by simp [Fin.prod_univ_four, sq], CoordinatesToTensorSlots, prod_smul_tn]
    exact congrArg (ι q • tn · *ᵥ D) (funext fun x => by fin_cases x <;> simp [← hP, ← hQ, Matrix.map_mul, wedgeMatrix_map, transpose_map, sS, ne κ0])
  obtain ⟨o5, or⟩ := c4 _ δ f _ rfl f0 q1 pv sl fun g => funext fun s => iι (by
    have a1 := congrFun (iv g) s
    have a2 : ι (σ₀ g f) • ι ∘ σ₀ g ∘ δ = ι (σ₀ g (κ ^ 2 * q)) • σ g ∘ (CoordinatesToTensorSlots (ι ∘ ρ) (ι ∘ d) P Q *ᵥ D) := funext fun s => by simpa only [Pi.smul_apply, smul_eq_mul, map_mul (σ _), hσ, Function.comp] using congrArg (σ g) (congrFun e2 s)
    have a3 := congrArg (fun t => ((ac ![true, false, true, false] (J g)).map ι *ᵥ t) s) a2
    rw [am] at a1
    have a4 := congrFun e2 s
    simp only [mulVec_smul, mv, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul ι, map_pow ι] at a1 a3 a4 ⊢
    linear_combination ι (u g) ^ 2 * (ι κ ^ 2 * ι q) * a3 + ι (σ₀ g (κ ^ 2 * q)) * (ι κ ^ 2 * ι q) * a1 - ι 1 ^ 2 * ι (σ₀ g (κ ^ 2 * q)) * a4)
  obtain ⟨E, hE⟩ := ENat.ne_top_iff_exists.1 (_root_.mt MvPowerSeries.order_eq_top_iff.1 ((map_ne_zero_iff φ iφ).2 f0))
  obtain ⟨f', f1, f2⟩ := exists_grading_eq_X_pow_mul hE.le
  obtain ⟨q', q2, q3⟩ := exists_grading_eq_X_pow_mul (hE.trans or).le
  replace o4 := o4 δ sl
  choose t t1 t2 using fun s => exists_grading_eq_X_pow_mul (o4.trans (iInf_le _ s))
  have p1 : ε f' ≠ 0 ∧ ε ((r * r') ^ 2 * q') ≠ 0 := ⟨cc f1 (f2 ▸ lp_ne hE.symm), by rw [map_mul, map_pow]; exact mul_ne_zero (pow_ne_zero _ p2) (cc q2 (q3 ▸ lp_ne (hE.trans or).symm))⟩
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
  have e4 : ε ∘ T = tn ![SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j, SelectionMatrix₃ _ c i, SelectionMatrix₃ _ c j] *ᵥ fun s => (lp 4 (φ (δ s))).eval ξ := by rw [← hT, sT, show ε ∘ t = _ from funext fun s => congrArg (MvPolynomial.eval ξ) (t2 s)]
  obtain ⟨tx, t0⟩ := hΩ _ (fun s => homogeneousPart_isHomogeneous 4 (φ (δ s))) (gr_sl (a := of a) iφ w' z h sl o4) _ e4
  choose m₀ hm using fun s => hO (D s) (f' * T s) _ p1.2 (by rw [map_mul ψ f', show ψ (T s) = _ from congrFun e3 s]; simp [mul_comm, ← mul_assoc, mul_div_cancel₀ _ f3, -map_mul])
  have e5 : (e₀ ∘ fun s => ⟨_, m₀ s⟩) = (ε f' / ε ((r * r') ^ 2 * q')) • ε ∘ T := funext fun s => (hm s).trans (by rw [map_mul ε f', mul_div_right_comm]; rfl)
  refine ⟨fun s => ⟨_, m₀ s⟩, rfl, fun v θ o => by rw [e5, mulVec_smul, tx v θ o], fun o => ?_⟩
  obtain ⟨E', l, s, s1, s2⟩ := exists_order_attained (m := 4) o5
  obtain rfl : E' = 4 := l.antisymm (mod_cast o4.trans_eq s1)
  exact (gen _ _ (lp_ne s2) (congrFun (t0 ((smul_eq_zero.1 (e5.symm.trans o)).resolve_left (div_ne_zero p1.1 p1.2))) s)).elim
end ProPGrothendieck.BigImage₂
