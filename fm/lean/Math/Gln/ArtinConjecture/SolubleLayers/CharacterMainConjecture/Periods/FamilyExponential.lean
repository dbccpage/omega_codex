import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂.HolExp
open Filter Topology Finset
open PadicHodge (Qp Γ Ainf BdRPlus BdR σA σD aD)
open PadicHodge.G (fD xiBdRPlus)
open scoped TensorProduct Nat
variable (p : ℕ) [hp : Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℤ_[p] R] [CommRing S] [Algebra ℤ_[p] S]

theorem fac_dvd (n : ℕ) : (n ! : ℤ_[p]) ∣ p ^ n := by
  obtain ⟨a, d, nd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p hp.out.ne_one
  have u : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 nd))
  rw [e, Nat.cast_mul, u.mul_right_dvd, Nat.cast_pow]
  exact pow_dvd_pow _ (((padicValNat_dvd_iff_le n.factorial_ne_zero).1 ⟨d, e⟩).trans (padicValNat_factorial_le p n))

def co (n : ℕ) : ℤ_[p] := (fac_dvd p n).choose
theorem co_spec (n : ℕ) : n ! * co p n = p ^ n := (fac_dvd p n).choose_spec.symm

def part (N : ℕ) (Y : R) : R := ∑ n ∈ range N, co p n • Y ^ n * p ^ n

variable {p}

theorem map_part (f : R →ₐ[ℤ_[p]] S) (N Y) : f (part p N Y) = part p N (f Y) := by simp [part]
theorem part_one (Y : R) : part p 1 Y = 1 := by simp [part, show co p 0 = 1 by simpa using co_spec p 0]

theorem part_sub (N) (Y Z : R) : Y - Z ∣ part p N Y - part p N Z := by
  simp only [part, ← sum_sub_distrib, Algebra.smul_def, ← sub_mul, ← mul_sub]
  exact dvd_sum fun n _ => ((sub_dvd_pow_sub_pow _ _ n).mul_left _).mul_right _

theorem part_add (N) (Y Z : R) : (p : R) ^ N ∣ part p N (Y + Z) - part p N Y * part p N Z := by
  let F := fun Y : R => PowerSeries.mk fun n => co p n • Y ^ n
  have e : ∀ Y, part p N Y = (PowerSeries.trunc N (F Y)).eval (p : R) := fun Y => by
    rw [Polynomial.eval, PowerSeries.eval₂_trunc_eq_sum_range]; simp [F, part]
  have m : F (Y + Z) = F Y * F Z := PowerSeries.ext fun n => by
    simp only [F, PowerSeries.coeff_mul, PowerSeries.coeff_mk, (Commute.all Y Z).add_pow', smul_sum]
    refine sum_congr rfl fun ⟨a, b⟩ h => ?_
    obtain rfl := mem_antidiagonal.1 h
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul]
    congr 1
    have c := co_spec p (a + b)
    rw [pow_add, ← co_spec p a, ← co_spec p b, ← Nat.add_choose_mul_factorial_mul_factorial, ← Nat.choose_symm_add] at c
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (mul_ne_zero a.factorial_ne_zero b.factorial_ne_zero)) (by push_cast at c ⊢; linear_combination c)
  rw [e, e, e, m, ← Polynomial.eval_mul, ← Polynomial.eval_sub, ← Polynomial.eval_X_pow]
  refine Polynomial.eval_dvd (Polynomial.X_pow_dvd_iff.2 fun d l => ?_)
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos l, ← Polynomial.coeff_coe, Polynomial.coe_mul,
    PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ l, sub_self]

variable (p) in
def IsExp (Y X : R) : Prop := ∀ N, ∃ w, X = part p N Y + p ^ N * w

theorem IsExp.map {Y X : R} (h : IsExp p Y X) (f : R →ₐ[ℤ_[p]] S) : IsExp p (f Y) (f X) := fun N =>
  (h N).elim fun w e => ⟨f w, by simp [e, map_part]⟩

theorem IsExp.mul {Y X Y' X' : R} (h : IsExp p Y X) (k : IsExp p Y' X') : IsExp p (Y + Y') (X * X') := fun N => by
  obtain ⟨a, e⟩ := h N
  obtain ⟨b, f⟩ := k N
  obtain ⟨c, g⟩ := part_add (p := p) N Y Y'
  exact ⟨a * X' + b * part p N Y - c, by linear_combination X' * e + part p N Y * f - g⟩

theorem exists_isExp {A J : Type} [CommRing A] [Fintype J] (c : IsPrecomplete (.span {(p : A)}) A) (f : J → A →+ R)
    (o : ∀ x, ∃ a : J → A, ∑ j, f j (a j) = x) (Y : R) : ∃ X, IsExp p Y X := by
  choose a ha using fun n => o (co p n • Y ^ n)
  have := fun j => c.prec (f := fun N => ∑ n ∈ range N, p ^ n • a n j)
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  choose L w e using fun j => this j fun {m n} l => dvd_sub_comm.1 (by
    rw [← sum_Ico_eq_sub _ l]
    exact dvd_sum fun i h => by simpa using (pow_dvd_pow (p : A) (mem_Ico.1 h).1).mul_right _)
  refine ⟨∑ j, f j (L j), fun N => ⟨-∑ j, f j (w j N), ?_⟩⟩
  have := Fintype.sum_congr _ _ fun j => congrArg (f j) (e j N)
  simp only [← Nat.cast_pow, ← nsmul_eq_mul, map_sub, map_sum, map_nsmul, sum_sub_distrib] at this
  rw [sum_comm] at this
  simp only [← smul_sum, ha] at this
  simp only [nsmul_eq_mul', Nat.cast_pow] at this
  rw [part]; linear_combination -this

theorem IsExp.congr {J : Type} [Fintype J] (ψ : R →+* BdRPlus p) (b : J → BdRPlus p) (o : ∀ x, ∃ a : J → Ainf p, ψ x = ∑ j, b j * aD p (a j))
    {Y X Y' X' : R} (h : IsExp p Y X) (h' : IsExp p Y' X') {k : ℕ} (d : xiBdRPlus p ^ k ∣ ψ (Y - Y')) : xiBdRPlus p ^ k ∣ ψ (X - X') := by
  choose c r t e using fun j => PadicHodge.G.D_bdd (b j) k
  obtain ⟨C, l⟩ := Finite.exists_le c
  have u : IsUnit (p : BdRPlus p) := (PadicHodge.G.D_unit _).2 (by simp [hp.out.ne_zero])
  obtain ⟨d, hd⟩ := d
  rw [← (u.pow C).dvd_mul_left]
  suffices ∀ m : ℕ, ∃ r d, p ^ C * ψ (X - X') = p ^ m * aD p r + xiBdRPlus p ^ k * d from ArtinSoluble.C.Rec.ReciprocityPeriods.dvd_of_mem this
  intro N
  obtain ⟨w, f⟩ := h N
  obtain ⟨w', f'⟩ := h' N
  obtain ⟨v, g⟩ := part_sub (p := p) N Y Y'
  obtain ⟨r, t, e⟩ : ∃ r t, p ^ C * ψ (w - w') = aD p r + xiBdRPlus p ^ k * t := by
    obtain ⟨a, ha⟩ := o (w - w')
    refine ⟨∑ j, p ^ (C - c j) * r j * a j, ∑ j, p ^ (C - c j) * t j * aD p (a j), ?_⟩
    simp only [ha, map_sum, mul_sum, ← sum_add_distrib, map_mul, map_pow, map_natCast]
    exact sum_congr rfl fun j _ => by rw [← pow_sub_mul_pow _ (l j)]; linear_combination p ^ (C - c j) * aD p (a j) * e j
  refine ⟨r, p ^ N * t + p ^ C * d * ψ v, ?_⟩
  rw [show X - X' = (Y - Y') * v + p ^ N * (w - w') by linear_combination f - f' + g, map_add, map_mul, map_mul, hd, map_pow, map_natCast]
  linear_combination p ^ N * e

variable (p) in
abbrev QpbarTensorAinf : Type := Qp p ⊗[ℤ_[p]] Ainf p

def tensorAinfToDeRham₂ : QpbarTensorAinf p →ₐ[Qp p] BdRScalarExtension p := Algebra.TensorProduct.map (.id _ _) ai
@[simp] theorem toBE_tmul_eq_tmul_ai (a : Qp p) (r : Ainf p) : tensorAinfToDeRham₂ (a ⊗ₜ r) = a ⊗ₜ ai r := rfl

theorem fil_dvd {x : BdRPlus p} {k : ℕ} : PadicHodge.W.dD p x ∈ Fil p k ↔ xiBdRPlus p ^ k ∣ x := by
  rw [← (PadicHodge.Z.associated_tBdRPlus_xi (p := p)).pow_pow.dvd_iff_dvd_left]
  exact ⟨fun ⟨_, y, e, _⟩ => ⟨y, PadicHodge.W.dD_injective (by rw [e, tt_nat, map_mul, map_pow])⟩, fun ⟨y, e⟩ => ⟨_, y, by rw [e, tt_nat, map_mul, map_pow], rfl⟩⟩

variable {σ : Type} [Fintype σ]

structure Spec (ℓ : σ → Qp p) (Y X : QpbarTensorAinf p) : Prop where
  le : ∀ (F : QpbarTensorAinf p →ₗ[Qp p] ℂ_[p]) C, (∀ r, ‖F (1 ⊗ₜ r)‖ ≤ C) → ∀ N, ‖F X - F (part p N Y)‖ ≤ ‖(p : Qp p)‖ ^ N * C
  mul : ∀ (s t : Γ p) (v : σ → ℤ_[p]) u (k : ℕ), Tendsto (part p · (∑ i, v i • ℓ i)) atTop (𝓝 u) →
    al (∑ i, v i • ℓ i) + cp t (tensorAinfToDeRham₂ Y) - cp s (tensorAinfToDeRham₂ Y) ∈ Fil p k → al u * cp t (tensorAinfToDeRham₂ X) - cp s (tensorAinfToDeRham₂ X) ∈ Fil p k

set_option maxHeartbeats 600000 in
theorem exists_spec' [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R] (f : R →ₐ[ℤ_[p]] Qp p) (f1 : ∀ a, ‖f a‖ ≤ 1) (ℓ : σ → R) (r : σ → Ainf p) :
    ∃ X, Spec (fun i => f (ℓ i)) (∑ i, f (ℓ i) ⊗ₜ r i) X := by
  have b := Module.finBasis ℤ_[p] R
  have o : ∀ x : R ⊗[ℤ_[p]] Ainf p, ∃ a : _ → Ainf p, ∑ j, b j ⊗ₜ a j = x := fun x =>
    (TensorProduct.eq_repr_basis_left b x).elim fun a e => ⟨a, by rw [← e, Finsupp.sum_fintype]; simp⟩
  obtain ⟨j, hj⟩ : ∃ j : R ⊗[ℤ_[p]] Ainf p →ₐ[ℤ_[p]] QpbarTensorAinf p, ∀ a r, j (a ⊗ₜ r) = f a ⊗ₜ r := ⟨Algebra.TensorProduct.map f (.id _ _), fun _ _ => rfl⟩
  simp only [← hj, ← map_sum]
  generalize ∑ i, ℓ i ⊗ₜ[ℤ_[p]] r i = Y
  obtain ⟨X, h⟩ := exists_isExp (p := p) inferInstance (fun j => (TensorProduct.mk ℤ_[p] R (Ainf p) (b j)).toAddMonoidHom) o Y
  refine ⟨j X, fun F C l N => ?_, fun s t v u k => ?_⟩
  · obtain ⟨w, e⟩ := h N
    rw [e, ← Nat.cast_pow, ← nsmul_eq_mul, map_add, map_add, map_part, add_sub_cancel_left, map_nsmul, map_nsmul,
      ← Nat.cast_smul_eq_nsmul (Qp p), norm_smul, Nat.cast_pow, norm_pow]
    gcongr
    clear e
    induction w with
    | zero => simpa using l 0
    | add _ _ a b => rw [map_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | tmul a r =>
      rw [hj, TensorProduct.tmul_eq_smul_one_tmul, map_smul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (f1 a)).trans (l r)
  simp only [← map_smul f, ← map_sum f]
  generalize ∑ i, v i • ℓ i = y
  intro lim
  obtain ⟨x, hx⟩ := exists_isExp (p := p) (A := ℤ_[p]) (PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance)
    (fun j => (LinearMap.toSpanSingleton ℤ_[p] R (b j)).toAddMonoidHom) (fun x => ⟨_, b.sum_repr x⟩) y
  obtain rfl : u = f x := tendsto_nhds_unique lim (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun N => by
    obtain ⟨w, e⟩ := hx N
    simpa [e, map_part] using mul_le_of_le_one_right (pow_nonneg (norm_nonneg (p : Qp p)) N) (f1 w))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Log.norm_p_lt (p := p)))))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R ⊗[ℤ_[p]] Ainf p →+* BdRPlus p, ∀ a r, ψ (a ⊗ₜ r) = fD p (f a) * aD p r :=
    letI : Algebra ℤ_[p] (BdRPlus p) := ((aD p).comp (algebraMap _ _)).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (R := ℤ_[p]) (.comp ⟨fD p, PadicHodge.G.algClosureToBdRPlus_padicInt⟩ f) ⟨aD p, fun _ => rfl⟩).toRingHom, fun _ _ => rfl⟩
  have c : ∀ t x, cp t (tensorAinfToDeRham₂ (j x)) = PadicHodge.W.dD p (ψ (Algebra.TensorProduct.map (.id ℤ_[p] R) (σA t) x)) := fun t x => by
    induction x with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | tmul a r => rw [hj, toBE_tmul_eq_tmul_ai, component_tmul, galois_ainf_image, Algebra.TensorProduct.map_tmul, hψ, map_mul, dD_fD_eq_al, ai_eq_dD_aD, AlgHom.id_apply]
  have a : ∀ x, al (f x) = PadicHodge.W.dD p (ψ (x ⊗ₜ 1)) := fun x => by rw [hψ, map_one, mul_one, dD_fD_eq_al]
  simp only [c, a, ← map_add, ← map_mul, ← map_sub, fil_dvd]
  exact ((hx.map Algebra.TensorProduct.includeLeft).mul (h.map _)).congr ψ (fun j => fD p (f (b j)))
    (fun x => (o x).imp fun a e => by simp only [← e, map_sum, hψ]) (h.map _)

theorem exists_spec {ℓ : σ → Qp p} (h : ∀ i, ‖ℓ i‖ ≤ 1) (r : σ → Ainf p) : ∃ X, Spec ℓ (∑ i, ℓ i ⊗ₜ r i) X :=
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := .range ℓ) fun x _ => Algebra.IsIntegral.isIntegral x
  exists_spec' (PadicHodge.OE (.adjoin ℚ_[p] (.range ℓ))).val (fun a => a.2.2) (fun i => ⟨ℓ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩, h i⟩) r

end ArtinSoluble.P.DeRhamPeriods₂.HolExp
