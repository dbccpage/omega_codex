import Gln.GaussianModel.AllRanks.ThetaLift.Poisson

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {m n N M j k : ℕ} {E ι κ : Type} [Field E] [NumberField E] [Fintype ι] [Fintype κ] {F : (ι → Adele E) → ℂ} {G : (κ → Adele E) → ℂ}
  {Φ : (ι ⊕ κ → Adele E) → ℂ}

theorem bruhat_reindex (b : Bruhat F) (e : ι ≃ κ) : Bruhat fun y : κ → Adele E => F fun i => y (e i) := by
  have r {F : (ι → Adele E) → ℂ} (r : Rapid F) := rapid_comp r (fun y i => y (e i)) (by fun_prop) e.symm (by simp)
  refine .of_eq (r b.1) (r b.2) fun ξ => ?_
  rw [transform, transform, ← integral_reindex e]; simp only [dotProduct, ← e.sum_comp]

theorem exists_transform (b : Bruhat F) : ∃ G, Bruhat G ∧ transform G = F :=
  ⟨_, b.fourier.fourier.fourier, funext fun y => by rw [b.fourier.fourier.inversion, b.inversion, neg_neg]⟩

theorem envelope_mono (d : N ∣ M) (l : j ≤ k) (x : Adele E) : envelope N k x ≤ envelope M j x := by
  rw [envelope]; split_ifs with h
  · rw [envelope, ite_eq_left (integral_of_dvd h d)]; gcongr; simp
  · exact envelope_nonneg

theorem prod_envelope_mono (d : N ∣ M) (l : j ≤ k) (x : ι → Adele E) : ∏ i, envelope N k (x i) ≤ ∏ i, envelope M j (x i) :=
  Finset.prod_le_prod₀ (fun _ _ => envelope_nonneg) fun _ _ => envelope_mono d l _

theorem prod_envelope_le_one (x : ι → Adele E) : ∏ i, envelope N k (x i) ≤ 1 := Finset.prod_le_one₀ (fun _ _ => envelope_nonneg) fun _ _ => envelope_le_one

theorem tsum_enorm_eq {X : Type} {a : X → ℝ} {z} (p : ∀ i, 0 ≤ a i) (h : HasSum (fun i => (a i : ℂ)) z) : ∑' i, ‖(a i : ℂ)‖ₑ = ‖z‖ₑ := by
  simp only [← h.tsum_eq, ← Complex.ofReal_tsum, ← ofReal_norm, Complex.norm_of_nonneg (p _), Complex.norm_of_nonneg (tsum_nonneg p),
    ENNReal.ofReal_tsum_of_nonneg p (Complex.summable_ofReal.1 h.summable)]

theorem rapid_split (r : Rapid Φ) :
    ∃ N ≠ 0, ∀ k, ∃ b, Integrable b ∧ Summable (fun v => b (rat v)) ∧ 0 ≤ b ∧ ∀ x y, ‖Φ (Sum.elim x y)‖ ≤ b y * ∏ i, envelope N k (x i) := by
  obtain ⟨N, ne, h⟩ := r.majorant
  refine ⟨N, ne, fun k => ?_⟩
  obtain ⟨C, p, h⟩ := h (k + (finrank ℚ E + 1))
  have l : finrank ℚ E < k + (finrank ℚ E + 1) := by omega
  have pos (y : κ → Adele E) : 0 ≤ C * ∏ i, envelope N (k + (finrank ℚ E + 1)) (y i) := mul_nonneg p (Finset.prod_nonneg fun _ _ => envelope_nonneg)
  refine ⟨_, (Integrable.fintype_prod fun _ => integrable_envelope ne l).const_mul C, (summable_envelope ne l).mul_left C, pos, fun x y => ?_⟩
  grw [h, Fintype.prod_sum_type, ← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_left (prod_envelope_mono dvd_rfl le_self_add x) (pos y)

theorem rapid_dominated (r : Rapid Φ) : ∃ b, Integrable b ∧ ∀ x y, ‖Φ (Sum.elim x y)‖ ≤ b y := by
  obtain ⟨N, -, h⟩ := rapid_split r
  obtain ⟨b, i, -, p, h⟩ := h 0
  exact ⟨b, i, fun x y => (h x y).trans (mul_le_of_le_one_right (p y) (prod_envelope_le_one x))⟩

theorem rapid_slice (r : Rapid Φ) (y) : Rapid fun x => Φ (Sum.elim x y) :=
  rapid_comp r (Sum.elim · y) (continuous_pi (Sum.rec continuous_apply fun _ => continuous_const)) .inl fun _ _ => rfl

theorem rapid_integral (r : Rapid Φ) : Rapid fun x => ∫ y, Φ (Sum.elim x y) := by
  obtain ⟨N, ne, h⟩ := rapid_split r
  refine .of_envelope ?_ ne fun k => ?_
  · obtain ⟨b, i, h⟩ := rapid_dominated r
    exact continuous_of_dominated (fun x => (r.1.comp (continuous_pi (Sum.rec (fun _ => continuous_const) continuous_apply))).aestronglyMeasurable)
      (fun x => .of_forall (h x)) i (.of_forall fun y => (rapid_slice r y).1)
  · obtain ⟨b, i, -, p, h⟩ := h k
    exact ⟨_, integral_nonneg p, fun x => (norm_integral_le_of_norm_le (i.mul_const _) (.of_forall (h x))).trans_eq (integral_mul_const ..)⟩

theorem transform_elim (r : Rapid Φ) (ξ η) : transform Φ (Sum.elim ξ η) = transform (fun x => transform (fun y => Φ (Sum.elim x y)) η) ξ := by
  have p := volume_measurePreserving_sumPiEquivProdPi_symm fun _ : ι ⊕ κ => Adele E
  refine (p.integral_comp' _).symm.trans ((integral_prod _ (p.integrable_comp_of_integrable (r.rapid_mul_additive_character _).integrable)).trans ?_)
  simp only [transform, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  change Φ (Sum.elim x y) * psi (-(Sum.elim ξ η ⬝ᵥ Sum.elim x y)) = _
  rw [sumElim_dotProduct_sumElim, neg_add_rev, coe_psi_add, ← mul_assoc]

theorem bruhat_integral (b : Bruhat Φ) : Bruhat fun x => ∫ y, Φ (Sum.elim x y) :=
  .of_eq (rapid_integral b.1) (rapid_slice b.2 0) fun ξ => by simp only [transform_elim b.1, transform_zero]

theorem bruhat_slice (b : Bruhat Φ) (y) : Bruhat fun x => Φ (Sum.elim x y) := by
  obtain ⟨Ψ, c, e⟩ := exists_transform (b.translate (Sum.elim 0 y))
  convert (bruhat_integral c).fourier with x
  simpa only [e, transform_zero, ← Sum.elim_add_add, add_zero, zero_add] using transform_elim c.1 x 0

theorem rapid_mul (r : Rapid F) (s : Rapid G) : Rapid fun z : ι ⊕ κ → Adele E => F (z ∘ .inl) * G (z ∘ .inr) := by
  obtain ⟨N, a, u⟩ := r.majorant
  obtain ⟨M, b, v⟩ := s.majorant
  refine .of_envelope ((r.1.comp (by fun_prop)).mul (s.1.comp (by fun_prop))) (mul_ne_zero a b) fun k => ?_
  obtain ⟨C, p, u⟩ := u k
  obtain ⟨D, q, v⟩ := v k
  refine ⟨C * D, mul_nonneg p q, fun z => ?_⟩
  rw [Fintype.prod_sum_type, mul_mul_mul_comm]
  exact norm_mul_le_of_le ((u _).trans (mul_le_mul_of_nonneg_left (prod_envelope_mono (dvd_mul_right N M) le_rfl _) p))
    ((v _).trans (mul_le_mul_of_nonneg_left (prod_envelope_mono (dvd_mul_left M N) le_rfl _) q))

theorem transform_mul (r : Rapid F) (s : Rapid G) (z) :
    transform (fun z : ι ⊕ κ → Adele E => F (z ∘ .inl) * G (z ∘ .inr)) z = transform F (z ∘ .inl) * transform G (z ∘ .inr) := by
  nth_rw 1 [← Sum.elim_comp_inl_inr z, transform_elim (rapid_mul r s)]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, transform_const_mul]; simp only [mul_comm _ (transform G _), transform_const_mul]

theorem bruhat_mul (a : Bruhat F) (b : Bruhat G) : Bruhat fun z : ι ⊕ κ → Adele E => F (z ∘ .inl) * G (z ∘ .inr) :=
  .of_eq (rapid_mul a.1 b.1) (rapid_mul a.2 b.2) (transform_mul a.1 b.1)

variable {R : Type} (o : Fin (n + 1))

def stack (v : Fin n → R) (X : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin n) R := o.insertNth (α := fun _ => Fin n → R) v X

section
variable {o} {v w : Fin n → R} {X X' : Matrix (Fin n) (Fin n) R} {Y : Matrix (Fin (n + 1)) (Fin n) R}

@[simp] theorem stack_same : stack o v X o = v := by simp [stack]

@[simp] theorem stack_succAbove (i) : stack o v X (o.succAbove i) = X i := by simp [stack]

@[simp] theorem stack_succ (i : Fin n) : stack 0 v X i.succ = X i := stack_succAbove (o := 0) i

@[simp] theorem stack_castSucc (i : Fin n) : stack (.last n) v X i.castSucc = X i := by rw [← Fin.succAbove_last, stack_succAbove]

theorem eq_stack : Y = stack o v X ↔ Y o = v ∧ ∀ i, Y (o.succAbove i) = X i := funext_iff.trans (by simp [Fin.forall_iff_succAbove o])

theorem stack_inj : stack o v X = stack o w X' ↔ v = w ∧ X = X' := by simp only [eq_stack, stack_same, stack_succAbove]; exact and_congr_right' funext_iff.symm

variable (o Y) in
theorem exists_stack : ∃ v X, Y = stack o v X := ⟨Y o, fun i => Y (o.succAbove i), eq_stack.2 ⟨rfl, fun _ => rfl⟩⟩

@[simp] theorem stack_zero [Zero R] : stack (R := R) o 0 0 = 0 := by rw [eq_comm, eq_stack]; exact ⟨rfl, fun _ => rfl⟩

theorem stack_mul [CommRing R] : stack o v X * X' = stack o (v ᵥ* X') (X * X') := by simp [eq_stack, mul_apply_eq_vecMul]

theorem rationalMatrix_stack (v : Fin n → E) (X) : rationalMatrix (stack o v X) = stack o (rat v) (rationalMatrix X) := by simp [eq_stack, funext_iff, rationalMatrix_apply]

end

def splitRow : Fin (n + 1) × Fin n ≃ Fin n × Fin n ⊕ Fin n where
  toFun p := stack o Sum.inr (of fun i j => .inl (i, j)) p.1 p.2
  invFun := Sum.elim (fun p => (o.succAbove p.1, p.2)) fun j => (o, j)
  left_inv := fun ⟨i, j⟩ => by cases i using o.succAboveCases <;> simp
  right_inv := by rintro (_ | _) <;> simp

theorem of_splitRow (z : Fin n × Fin n ⊕ Fin n → R) : of (fun p => z (splitRow o p)).curry = stack o (z ∘ .inr) (of (z ∘ .inl).curry) := by
  simp [eq_stack, funext_iff, splitRow]

variable {Φ : Mat (n + 1) n E → ℂ}

theorem isBruhat_stack : IsBruhat Φ ↔ Bruhat fun z : Fin n × Fin n ⊕ Fin n → Adele E => Φ (stack o (z ∘ .inr) (of (z ∘ .inl).curry)) := by
  simp only [← of_splitRow]
  exact ⟨fun b => bruhat_reindex b (splitRow o), fun b => by simpa [IsBruhat] using bruhat_reindex b (splitRow o).symm⟩

theorem IsBruhat.slice (b : IsBruhat Φ) (v) : IsBruhat fun X => Φ (stack o v X) := bruhat_slice ((isBruhat_stack o).1 b) v

protected theorem IsBruhat.integral (b : IsBruhat Φ) : IsBruhat fun X => ∫ v, Φ (stack o v X) := bruhat_integral ((isBruhat_stack o).1 b)

theorem exists_balanced {F : Mat n n E → ℂ} {G : (Fin n → Adele E) → ℂ} (a : IsBruhat F) (b : Bruhat G) (p : F 0 = 0) (q : transform G 0 = 0) :
    ∃ Φ : Mat (n + 1) n E → ℂ, IsBalanced Φ ∧ ∀ v X, Φ (stack o v X) = F X * G v := by
  obtain ⟨Φ, e⟩ : ∃ Φ : Mat (n + 1) n E → ℂ, ∀ v X, Φ (stack o v X) = F X * G v := ⟨fun Y => F (fun i => Y (o.succAbove i)) * G (Y o), by simp⟩
  refine ⟨Φ, ⟨?_, by rw [← stack_zero (o := o), e, p, zero_mul], (transform_zero _).trans ?_⟩, e⟩
  · simpa only [isBruhat_stack o, e] using bruhat_mul a b
  · rw [← integral_reindex (splitRow o), ← transform_zero]; simp only [of_splitRow, e]
    exact (transform_mul a.1 b.1 0).trans (mul_eq_zero_of_right _ q)

end Grand.Edge
