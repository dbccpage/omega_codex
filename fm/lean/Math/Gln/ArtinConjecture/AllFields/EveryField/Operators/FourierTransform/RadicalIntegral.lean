import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.BoundedMatrices
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.FourierTransform₂
open Filter Topology Function Tm
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinAllFields.Ch (GeneralLinearOver)
open ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem of_alg_mem)
open ArtinSoluble.L.Op (away)
variable {K C : Type} [Field K] [NumberField K] [Field C] [CharZero C] {p j a b c N n : ℕ} [hp : Fact p.Prime] [hj : Fact j.Prime] {T T' : Set (Pl K)} {r t : ℚ}
variable {e : AddChar ℚ C} {f : SquareMatrix₁₃ N K → C} {m : ℕ}

variable (j e) in
def ft (f : SquareMatrix₁₃ N K → C) (x : SquareMatrix₁₃ N K) : C := int j (dirs K N N) fun ξ => f ξ * e (pr ξ x)

theorem exists_ne_zero_of_fourierTransform_ne_zero {x} (h : ft j e f x ≠ 0) : ∃ ξ, f ξ ≠ 0 := by contrapose! h; simp only [ft, h, zero_mul, int_zero]

theorem rs_dirs_eq_sum_div_pow (f : Mx K a b → C) : rs j (dirs K a b) m f =
    (∑ c : Matrix (Fin a) (Fin b) _, f (c.map (node j (integralBasis K) m))) / (j ^ m) ^ (a * (b * Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)))) := by
  let E : (Dir K a b → Fin (j ^ (2 * m))) ≃ Matrix (Fin a) (Fin b) (Module.Free.ChooseBasisIndex ℤ (𝓞 K) → Fin (j ^ (2 * m))) :=
    ⟨fun c => .of fun i k d => c (i, k, d), fun c d => c d.1 d.2.1 d.2.2, fun _ => rfl, fun _ => rfl⟩
  rw [rs, ← E.sum_comp, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine congrArg (· / _) (Finset.sum_congr rfl fun c _ => congrArg f ((dirs K a b).ext_elem fun d => ?_))
  rw [repr_node, dirs_repr_eq_integralBasis_repr, Matrix.map_apply, repr_node]; rfl

theorem rs_eq_iterated_rs_fromBlocks (f : SquareMatrix₁₃ (a + b) K → C) : rs j (dirs K _ _) m f = rs j (dirs K a a) m fun A => rs j (dirs K b b) m fun D => rs j (dirs K a b) m fun x =>
    rs j (dirs K b a) m fun z => f (blk (Matrix.fromBlocks A x z D)) := by
  have {X : Type} [Fintype X] (φ : X → K) : ∑ c : SquareMatrix₁₃ (a + b) X, f (c.map φ) =
      ∑ c : SquareMatrix₁₃ a X × SquareMatrix₁₃ b X × Mx X a b × Mx X b a, f (blk ((Matrix.fromBlocks c.1 c.2.2.1 c.2.2.2 c.2.1).map φ)) :=
    let E : SquareMatrix₁₃ a X × SquareMatrix₁₃ b X × Mx X a b × Mx X b a ≃ Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) X :=
      ⟨fun c => .fromBlocks c.1 c.2.2.1 c.2.2.2 c.2.1, fun c => (c.toBlocks₁₁, c.toBlocks₂₂, c.toBlocks₁₂, c.toBlocks₂₁), fun _ => rfl, Matrix.fromBlocks_toBlocks⟩
    (Fintype.sum_equiv (E.trans (Matrix.reindex finSumFinEquiv finSumFinEquiv)) _ _ fun _ => rfl).symm
  simp only [rs_dirs_eq_sum_div_pow, ← Finset.sum_div, div_div, this, Fintype.sum_prod_type, Matrix.fromBlocks_map]
  exact congrArg _ (by ring)

variable (he : ∀ x, e x = 1 ↔ x ∈ IntegralAtPrimeSubring j)
include he

theorem IsSchwartzOfLevel.chr (h : IsSchwartzOfLevel j (dirs K N N) r f) (x) : ∃ t, IsSchwartzOfLevel j (dirs K N N) t fun ξ => f ξ * e (pr ξ x) := by
  obtain ⟨m, h, k⟩ := ((small_pow j).eventually (h.ev.and (small_form j (dirs K N N) (pr x)))).exists
  refine ⟨_, h.1, fun y m ξ => ?_, fun _ z => h.bdd _ (left_ne_zero_of_mul z)⟩
  simp only [h.per y m ξ]
  rw [matrixPairing_comm, map_add, map_smul, e.map_add_eq_mul, smul_eq_mul, (he _).2 (k y m), mul_one, matrixPairing_comm]

theorem IsSchwartzOfLevel.eventually_ft_eq_rs (h : IsSchwartzOfLevel j (dirs K N N) r f) (x) : ∀ᶠ m in atTop, ft j e f x = FourierTransform₂.rs j (dirs K N N) m fun ξ => f ξ * e (pr ξ x) := (h.chr he x).elim fun _ h => h.rs
theorem IsSchwartzOfLevel.hasI_ft_of_sch (h : IsSchwartzOfLevel j (dirs K N N) r f) (x) : HasHaarIntegral j (dirs K N N) (fun ξ => f ξ * e (pr ξ x)) (ft j e f x) := (h.chr he x).elim fun _ h => h.has

variable (K N) in
theorem exists_sch_ft_of_sch (r) : ∃ n : ℕ, ∀ f : _ → C, IsSchwartzOfLevel j (dirs K N N) r f → IsSchwartzOfLevel j (dirs K N N) n (ft j e f) := by
  obtain ⟨m, le, k⟩ := ((small_pow j).eventually ((small_mem j r⁻¹).and (eventually_all.2 fun d => small_O j (dirs K N N) (r⁻¹ • dual (dirs K N N d))))).exists
  refine ⟨j ^ m, fun f h => ?_⟩
  have h' := h.mono (NeZero.ne _) le
  rw [Nat.cast_pow]
  refine ⟨h'.1, fun y hy x => congrArg (int j _) (funext fun ξ => ?_), fun x z => O_dual.2 fun d => (he _).1 ?_⟩
  · by_cases z : f ξ = 0; · simp only [z, zero_mul]
    rw [map_add, e.map_add_eq_mul, (he _).2 (proj_mem₂ (h'.bdd' z) (ball_smul (O_eq.le hy) _) (by rw [mul_one, inv_mul_cancel₀ h'.1])), mul_one]
  have per := h.per _ (k d)
  rw [smul_comm, smul_inv_smul₀ h.1] at per
  refine (mul_eq_right₀ z).1 (((h.hasI_ft_of_sch he x).shift ((j : ℚ) ^ m • dual (dirs K N N d))).unique ?_)
  convert (h.hasI_ft_of_sch he x).mul _ using 2 with ξ
  rw [per, map_add, LinearMap.add_apply, e.map_add_eq_mul, LinearMap.map_smul₂, LinearMap.map_smul₂, matrixPairing_comm (x := x)]; ring

theorem exists_bump (M : ℕ) : ∃ β : Mx K b a → C, (∀ᶠ m in atTop, rs j (dirs K b a) m β = 1) ∧ ∀ F : _ → C, IsSchwartzOfLevel j (dirs K b a) ((j : ℚ) ^ M) F → ∀ z,
    F z * (rs j (dirs K a b) M fun w => e (pr z (dual w))) = F 0 * β z := by
  have q0 := NeZero.ne ((j : ℚ) ^ M)
  let β (z : Mx K b a) : C := if z ∈ ball (wild j K) ((j : ℚ) ^ M) then (j ^ M) ^ Fintype.card (Dir K b a) else 0
  refine ⟨β, ?_, fun F h z => ?_⟩
  · have s : IsSchwartzOfLevel j (dirs K b a) _ β := isSchwartzOfLevel_of_periodic_of_bounded q0 (fun x m y => by simp only [β, add_mem_cancel_right m]) fun x z =>
      ball_le (ite_ne_right_iff.1 z).1 (j ^ M * j ^ M) (by push_cast; field_simp)
    refine s.rs.mono fun m k => k.symm.trans ((hasHaarIntegral_of_hasCosetSum (s := ((j : C) ^ M) ^ Fintype.card (Dir K b a)) q0 (.one 0 fun x => ?_)).eq.trans (by rw [map_pow, md_self_eq, div_self (NeZero.ne _)]))
    simp +contextual only [β, ball_O q0, inv_smul_smul₀ q0, sub_zero, if_true, if_false, implies_true, and_self]
  trans F z * β z; swap
  · simp only [β]; split_ifs with m; exacts [by rw [(h.per' m).eq], by simp]
  by_cases n : F z = 0; · simp only [n, zero_mul]
  have := sum_chars e (q := j ^ (2 * M)) (t := fun d => pr (((j : ℚ) ^ M)⁻¹ • z) (dual (dirs K a b d))) fun d => (he _).2 <| by
    rw [← smul_eq_mul, ← LinearMap.map_smul₂, smul_smul, Nat.cast_pow, two_mul, pow_add, mul_inv_cancel_right₀ q0]; exact O_dual.1 (h.bdd z n) d
  simp only [he, ← O_dual, ← ball_O q0] at this
  simp only [LinearMap.map_smul₂, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv] at this
  simp only [rs, node, map_sum, map_smul, smul_eq_mul, this, β, show Fintype.card (Dir K a b) = Fintype.card (Dir K b a) by simp [mul_left_comm]]
  rw [ite_div, zero_div, ← div_pow, Nat.cast_pow, two_mul, pow_add, mul_self_div_self]

theorem IsSchwartzOfLevel.along {f : SquareMatrix₁₃ (a + b) K → C} (h : IsSchwartzOfLevel j (dirs K _ _) r f) (l) : ∀ᶠ m in atTop,
    md j C (dual₁ K).toLinearMap.det ^ (a * b) * (int j (dirs K a b) fun w => ft j e f (Op.tri l w)) = FourierTransform₂.rs j (dirs K a a) m fun A => FourierTransform₂.rs j (dirs K b b) m fun D =>
      e (pr A l.1) * e (pr D l.2) * int j (dirs K a b) fun x => f (Op.tri (A, D) x) := by
  obtain ⟨n, s⟩ := exists_sch_ft_of_sch K (a + b) he r
  replace s := (s f h).tri l
  obtain ⟨_, s'⟩ := s.comp dual
  obtain ⟨_, g⟩ := h.chr he (Op.tri l 0)
  obtain ⟨M, g, eq⟩ := (((small_pow j).eventually g.ev).and s'.rs).exists
  obtain ⟨β, one, inv⟩ := exists_bump (K := K) (a := a) (b := b) he M
  filter_upwards [one, eventually_all.2 fun c => h.eventually_ft_eq_rs he (Op.tri l (dual (node j (dirs K a b) M c))), eventually_int_eq_riemannSum j C (dirs K a b) r] with m one k ev
  rw [← map_pow, ← det_dual, ← (s.has.comp (dual (K := K) (a := a) (b := b)).isUnit_det'.ne_zero).eq]
  refine eq.trans (.trans (b := FourierTransform₂.rs j (dirs K _ _) m fun ξ => FourierTransform₂.rs j (dirs K a b) M fun w => f ξ * e (pr ξ (Op.tri l (dual w)))) ?_ ?_)
  · simp only [FourierTransform₂.rs, k, ← Finset.sum_div]; rw [Finset.sum_comm, div_right_comm]
  rw [rs_eq_iterated_rs_fromBlocks]
  refine congrArg _ (funext fun A => congrArg _ (funext fun D => ?_))
  rw [ev _ (h.tri _), ← riemannSum_const_mul₂]
  refine congrArg _ (funext fun x => ?_)
  rw [← mul_one (_ * f _), ← one, ← riemannSum_const_mul₂]
  refine congrArg _ (funext fun z => ?_)
  have := inv (fun z => f (blk (.fromBlocks A x z D)) * e (pr (blk (.fromBlocks A x z D)) (Op.tri l 0))) (isSchwartzOfLevel_of_periodic_of_bounded g.1 (fun y m z => by
    simpa only [← map_add blk, Matrix.fromBlocks_add, add_zero] using g.per' (ball_blk.2 ⟨zero_mem _, zero_mem _, m, zero_mem _⟩) (blk (.fromBlocks A x z D)))
    fun z n => (ball_blk.1 (g.bdd' n)).2.2.1) z
  simp only [matrixPairing_fromBlocks_tri, e.map_add_eq_mul, map_zero, zero_add, ← riemannSum_const_mul₂] at this ⊢
  exact (congrArg _ (funext fun w => by ring)).trans (this.trans (by rw [Op.tri]; ring))

end ArtinAllFields.EF.Op.FourierTransform₂
