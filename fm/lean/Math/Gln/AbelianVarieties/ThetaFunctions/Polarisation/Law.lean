import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.AdditionLaw
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part02
import Gln.AbelianVarieties.ThetaFunctions.AlgebraicTheta.RiemannRelations
import Gln.AbelianVarieties.ThetaFunctions.EmbeddedTorus.Defs
import Gln.AbelianVarieties.ThetaFunctions.Polarisation.Defs

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K ThetaAlgebraization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}
namespace ThetaPolarisationLaw

section
open MvPolynomial WLaw

theorem additionLaws_of_theta {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RationalVectorPair (Fin g) → k} (h : ThetaRelations₂ r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : Supp r θ) : AdditionLaws r (thetaCoordinate₂ (r ^ 2) e θ) := by
  have r0 : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 r0
  have vT : ∀ a (b : ThetaIndex (Fin g) (r ^ 2)), thetaCoordinate₂ (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (pq b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have dv : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have ng : ∀ b : ThetaIndex (Fin g) (r ^ 2), -pq (-b) - pq b ∈ IntegralVectors₂ (Fin g) := fun b => by
    choose f hf using dv
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_integralVectors2_iff_exists_iz.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => T_per h (ng b)
  have vN : ∀ a (b : ThetaIndex (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (pq b) =
      u (-b) * thetaCoordinate₂ (r ^ 2) e θ a (-b) := fun a b => by
    rw [vT, ← hu, neg_neg, ← T_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have rs : ∀ B : RationalVectorPair (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, b1, b2⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_integralVectors2_iff_exists_iz.1 (sq_mem b1)
    obtain ⟨i, h1, -⟩ := exists_sub_pq_mem_and_eq_emod m0 hz
    obtain ⟨v, -, hv⟩ := T_per h h1
    have := hv (r ^ 2 • a)
    rw [← vT, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (e_ne h _) b2 this
  · obtain ⟨b, b1, b2⟩ := hs (pq i - pq j + ∑ s, pq (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → RationalVectorPair (Fin g) := Function.update (fun _ => c) o (pq i - pq j + ∑ s, pq (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using b2
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := riemann_theta_relation₂ h r0 h₀ cd
      (Sum.elim (fun _ => pq j) (Sum.elim (fun _ => -pq i) (Sum.elim γ fun s => -pq (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact smul_pq_mem_integralVectors2 m0 j
        · exact smul_neg (r ^ 2) (pq i) ▸ neg_mem (smul_pq_mem_integralVectors2 m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (smul_pq_mem_integralVectors2 m0 i) (smul_pq_mem_integralVectors2 m0 j))
              (sum_mem fun s _ => smul_pq_mem_integralVectors2 m0 _)) (sq_mem b1)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sq_mem c1
        · exact smul_neg (r ^ 2) (pq (l s)) ▸ neg_mem (smul_pq_mem_integralVectors2 m0 _))
      (by
        convert add_mem b1 (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (pq (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, rs]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, T_neg h,
        Pi.zero_apply, T_zero h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, vN, ← vT] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open ThetaTorsionValues

theorem vq_theta_eq_vec (m : ℕ) (a : RationalVectorPair (Fin g)) :
    thetaCoordinate₂ m (fun t => ex t) (fun a => ThetaSeriesValue Ω (re a)) a = vec m Ω (re a) := by
  funext b
  simp only [thetaCoordinate₂, AnalyticThetaSeries.K.vec, tr]
  congr 2
  · simp [sy, sym, pq, pt, re, dotProduct]
  · ext <;> simp [re, pq, pt]

theorem mem_standardLattice_iff_eq_lat {a : V (Fin g)} : a ∈ StandardLattice₂ g ↔ ∃ l, a = lat l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, lat_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (lat_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [lat]⟩

theorem inj (h : InSiegelHalfSpace₂ Ω) {a a' : V (Fin g)} {c : ℂ} (k : vec 4 Ω a = c • vec 4 Ω a') :
    ∃ l, a = a' + lat l := by
  have k₁ : ∀ x, tr 1 ((4 : ℝ)⁻¹ • lat x) (ThetaSeriesValue Ω) ((4 : ℝ) • a) =
      c * tr 1 ((4 : ℝ)⁻¹ • lat x) (ThetaSeriesValue Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := red (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show ThetaTorsionValues.up (0 : ThetaIndex (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := tr_tr 1 (pt r) (lat l) (ThetaSeriesValue Ω)
    rw [h.tr_lat, tr_smul, show pt r + lat l = (4 : ℝ)⁻¹ • lat x by
      rw [hl, lat_add, lat_smul, smul_add, Int.cast_natCast, pt_eq]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have e3 : tr 1 (pt r) (ThetaSeriesValue Ω) ((4 : ℝ) • a) = c * tr 1 (pt r) (ThetaSeriesValue Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (ex_ne _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, e3, mul_left_comm]
  have k₂ : ∀ x a i, vec 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • lat x) i =
      ex (sym (pt i) ((4 : ℝ)⁻¹ • lat x) : ℝ) * ex (-sym (lat x) a : ℝ) *
        tr 1 ((4 : ℝ)⁻¹ • lat (x + (2 : ℤ) • ThetaTorsionValues.up i)) (ThetaSeriesValue Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [AnalyticThetaSeries.K.vec, tr, tr, pt_eq, lat_add, lat_smul, ← mul_assoc, ← ex_add, ← ex_add]
    congr 2
    · simp only [smul_add, smul_smul, sym_add_left, sym_add_right, sym_smul_left, sym_smul_right]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (lat x) a : ℝ) • vec 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • lat x) =
      (c * ex (sym (lat x) a' : ℝ)) • vec 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • lat x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← ex_add]; simp [ex_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (pt i) ((4 : ℝ)⁻¹ • lat x) : ℝ) * c *
      tr 1 ((4 : ℝ)⁻¹ • lat (x + (2 : ℤ) • ThetaTorsionValues.up i)) (ThetaSeriesValue Ω) ((4 : ℝ) • a')) *
        (z (sym (lat x) a) - z (sym (lat x) a'))
  obtain ⟨l, hl⟩ := h.vec_inj ((eq_inv_smul_iff₀ (ex_ne _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [lat_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • lat l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (lat x) a' : ℝ) * ex (8 * sym a' (lat l) : ℝ) *
      ex (sym (lat x) (lat l) : ℝ) = c * ex (sym (lat x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.vec_lat even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.vec_ne even_two two_ne_zero _) this)
    simp only [← ex_add, sym_add_left, sym_add_right, sym_smul_left, sym_smul_right]
    congr 1
    push_cast
    ring
  have k₅ : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [lat_zero, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, ex_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (ex_ne _) (ex_ne _))] at e1
    obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul_eq_one (r := sym (lat x) (lat l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [sym_lat, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => k₅ (0, -Pi.single i 1)
  choose q hq using fun i => k₅ (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [lat, hp, hq]

end ThetaPolarisationLaw

open ThetaPolarisationLaw

theorem adn_two_vec_four_of_sg (h : InSiegelHalfSpace₂ Ω) : AdditionLaws 2 (vec 4 Ω) := by
  refine ⟨h.vec_ne (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (additionLaws_of_theta (thetaRelations_theta_re h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.vec_ne even_two two_ne_zero (re ((2 : ℚ)⁻¹ • a)))
    rw [← vq_theta_eq_vec, thetaCoordinate₂, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, WLaw.smul_pq_mem_integralVectors2 two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => vec 4 Ω a b := fun b =>
    (h.hol.tr h _).continuous.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_isRat.prod dense_isRat).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (vec 4 Ω x.1) (vec 4 Ω x.2)) P =
      vec 4 Ω (x.1 + x.2) i * vec 4 Ω (x.1 - x.2) i' * ∏ t, vec 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := WAll.re_rat hx
    obtain ⟨y, rfl⟩ := WAll.re_rat hy
    have := p2 x y
    simp only [vq_theta_eq_vec] at this
    rwa [show re (x + y) = re x + re y by ext <;> simp [re],
      show re (x - y) = re x - re y by ext <;> simp [re]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_period_lattice_hvec_four (h : InSiegelHalfSpace₂ Ω) : ∃ Λ, (∀ a, per Ω a ∈ Λ ↔ a ∈ StandardLattice₂ g) ∧
    EmbeddedTorusOver (RingHom.id ℂ) Λ (hvec 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_equiv
  obtain ⟨K, k1, k2⟩ := exists_isCompact_add_lattice (n := Fin g)
  have df : ∀ m, Differentiable ℂ (hvec m Ω) := fun m => differentiableOn_univ.1
    (analyticOnNhd_hvec (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (StandardLattice₂ g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ StandardLattice₂ g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, df 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, k1.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, hvec_per_eq_smul_vec h]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero₂ _)) (h.vec_ne (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_standardLattice_iff_eq_lat, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.vec_eq, k, hvec_per_eq_smul_vec h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, hvec_per_eq_smul_vec h, h.vec_lat (by decide), h.vec_eq, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : ThetaIndex (Fin g) 2 → ThetaIndex (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, pt (D b) = pt b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, hvec 2 Ω ((2 : ℂ) • z) = fun b => hvec 4 Ω z (D b) := fun z => funext fun b => by
      simp only [hvec, e1, smul_smul]
      norm_num
    have d1 := ((df 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (df 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => hvec 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_fderiv_thetaVector_eq_smul (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := k2 a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact mem_standardLattice_iff_eq_lat.2 ⟨l, rfl⟩⟩

end TorusPolarisation.T
