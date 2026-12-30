import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
noncomputable section
open Set Module
open scoped Real ComplexOrder NNReal
namespace ArtinSoluble.Z.K.CechAcyclicity
variable {J I I' : Type} [Fintype J] {v : Valuation ℂ ℝ≥0} {D : AddSubgroup (J → ℂ)} {L L' : Submodule ℤ (J → ℂ)}
  {H H' H'' : Matrix J J ℂ} {y : AddChar L ℂ} {f g G : (J → ℂ) → ℂ} {x z : J → ℂ}

def NormalisedThetaFunctions₂ (L : Submodule ℤ (J → ℂ)) (y : AddChar L ℂ) (H : Matrix J J ℂ) : Submodule ℂ ((J → ℂ) → ℂ) where
  carrier := {f | (∃ θ, (∀ z, AnalyticAt ℂ θ z) ∧ ∀ z, f z = normalisedValue H θ z) ∧
    ∀ (a : L) z, f (z + a) = Complex.exp (π * (herm H z a - herm H a z) / 2) * (y a * f z)}
  zero_mem' := ⟨⟨0, fun _ => analyticAt_const, by simp [normalisedValue]⟩, by simp⟩
  add_mem' := fun ⟨⟨θ, h, e⟩, p⟩ ⟨⟨θ', h', e'⟩, p'⟩ =>
    ⟨⟨θ + θ', fun z => (h z).add (h' z), by simp [e, e', normalizedValue_add_apply]⟩, fun a z => by simp only [Pi.add_apply, p, p']; ring⟩
  smul_mem' := fun c _ ⟨⟨θ, h, e⟩, p⟩ => ⟨⟨c • θ, fun z => analyticAt_const.mul (h z), by simp [e, normalisedValue_smul]⟩,
    fun a z => by simp only [Pi.smul_apply, p, smul_eq_mul]; ring⟩

theorem normalizedValue_mem_Nm {θ} (h : θ ∈ theta L H) : normalisedValue H θ ∈ NormalisedThetaFunctions₂ L 1 H := ⟨⟨θ, h.1, fun _ => rfl⟩, fun a z => by
  simp only [normalisedValue, theta_add_period h a.2, AddChar.one_apply, one_mul, ← mul_assoc, ← Complex.exp_add, herm_add_left,
    herm_add_right]
  congr 2; ring⟩

theorem exists_theta (h : f ∈ NormalisedThetaFunctions₂ L 1 H) : ∃ θ ∈ theta L H, normalisedValue H θ = f := by
  obtain ⟨⟨θ, h, e⟩, p⟩ := h
  refine ⟨θ, ⟨h, fun a ha => funext fun z => ?_⟩, (funext e).symm⟩
  rw [shift_apply, Th.eq_exp_mul_normalizedValue H θ z, Th.eq_exp_mul_normalizedValue H θ (z + a), ← e, ← e, p ⟨a, ha⟩]
  simp only [AddChar.one_apply, one_mul, ← mul_assoc, ← Complex.exp_add, herm_add_left, herm_add_right]
  congr 2; ring

theorem finiteDimensional_normalisedTheta (h : IsPol L H) : FiniteDimensional ℂ (NormalisedThetaFunctions₂ L 1 H) :=
  have := h.finite
  Submodule.finiteDimensional_of_le (S₂ := (theta L H).map (LinearMap.mulLeft ℂ fun x => Complex.exp (-(π * herm H x x / 2))))
    fun _ hf => exists_theta hf

structure Triv (y : AddChar L ℂ) (L' : Submodule ℤ (J → ℂ)) : Prop where
  lat : IsLat L'
  le : L' ≤ L
  one : ∀ a : L, a.1 ∈ L' → y a = 1

theorem Triv.nm (t : Triv y L') : NormalisedThetaFunctions₂ L y H ≤ NormalisedThetaFunctions₂ L' 1 H := fun _ h =>
  ⟨h.1, fun a z => (h.2 ⟨a, t.le a.2⟩ z).trans (by rw [t.one _ a.2]; rfl)⟩

theorem Triv.triv (t : Triv y L') : Triv (1 : AddChar L ℂ) L' := ⟨t.lat, t.le, fun _ _ => rfl⟩

theorem mul_mem_normalisedTheta : f ∈ NormalisedThetaFunctions₂ L 1 H → g ∈ NormalisedThetaFunctions₂ L y H' → H + H' = H'' → f * g ∈ NormalisedThetaFunctions₂ L y H'' := by
  rintro ⟨⟨θ, h, e⟩, p⟩ ⟨⟨θ', h', e'⟩, p'⟩ rfl
  refine ⟨⟨θ * θ', fun z => (h z).mul (h' z), by simp [e, e', normalisedValue_mul]⟩, fun a z => ?_⟩
  simp only [Pi.mul_apply, p, p', herm_add, AddChar.one_apply]
  rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf

theorem mul_add_sub_mem_normalisedTheta : f ∈ NormalisedThetaFunctions₂ L y H → g ∈ NormalisedThetaFunctions₂ L 1 H → ∀ x, (fun z => f (z + x) * g (z - x)) ∈ NormalisedThetaFunctions₂ L y (2 • H) := by
  rintro ⟨⟨θ, h, e⟩, p⟩ ⟨⟨θ', h', e'⟩, p'⟩ x
  rw [two_smul]
  refine ⟨⟨shift H x θ * shift H (-x) θ', fun z => (Th.analytic_shift h z).mul (Th.analytic_shift h' z), fun z => ?_⟩,
    fun a z => ?_⟩
  · simp only [e, e', normalisedValue, Pi.mul_apply, shift_apply, sub_eq_add_neg, mul_mul_mul_comm _ (θ (z + x))]
    simp only [← mul_assoc, ← Complex.exp_add]; congr 3; simp; ring
  · simp only [sub_eq_add_neg, add_right_comm z a.1, p, p', AddChar.one_apply, one_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add, mul_assoc (y a)]; congr 2; simp; ring

theorem comp_zsmul_mem_normalisedTheta : f ∈ NormalisedThetaFunctions₂ L 1 H → ∀ k : ℤ, (fun z => f (k • z)) ∈ NormalisedThetaFunctions₂ L 1 ((k * k) • H) := by
  rintro ⟨⟨θ, h, e⟩, p⟩ k
  have c (a b) : herm ((k * k) • H) a b = herm H (k • a) (k • b) := by
    simp only [← Int.cast_smul_eq_zsmul ℂ, herm_smul, herm_smul_left, herm_smul_right]; simp [mul_assoc]
  refine ⟨⟨fun z => θ (k • z), fun z => (h _).comp ((k • ContinuousLinearMap.id ℂ (J → ℂ)).analyticAt z),
    fun z => by simp only [e, normalisedValue, c]⟩, fun a z => ?_⟩
  simp only [c, smul_add]; exact p (k • a) _

theorem mul_add_sub_mem_normalisedTheta_right (hf : f ∈ NormalisedThetaFunctions₂ L y H) (hg : g ∈ NormalisedThetaFunctions₂ L 1 H) (z) : (fun x => f (z + x) * g (z - x)) ∈ NormalisedThetaFunctions₂ L y (2 • H) := by
  simpa only [add_comm, neg_sub] using mul_add_sub_mem_normalisedTheta hf (g := fun z => g (-z)) (by simpa using comp_zsmul_mem_normalisedTheta hg (-1)) z

variable (v D L y H) in
def IntegralThetaSubgroup : AddSubgroup ((J → ℂ) → ℂ) where
  carrier := {f | f ∈ NormalisedThetaFunctions₂ L y H ∧ ∀ x ∈ D, v (f x) ≤ 1}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun x hx => v.map_add_le (h.2 x hx) (h'.2 x hx)⟩
  neg_mem' h := ⟨neg_mem h.1, by simpa using h.2⟩

theorem v_mul {a b : ℂ} (h : v a ≤ 1) (h' : v b ≤ 1) : v (a * b) ≤ 1 := v.integer.mul_mem h h'

theorem v_ne {a : ℂ} (h : v a = 1) : a ≠ 0 := by rintro rfl; simp at h

theorem in_cast (h : f ∈ IntegralThetaSubgroup v D L H y) (e : H = H') : f ∈ IntegralThetaSubgroup v D L H' y := e ▸ h

theorem in_smul {c : ℂ} (hc : v c ≤ 1) (h : f ∈ IntegralThetaSubgroup v D L H y) : c • f ∈ IntegralThetaSubgroup v D L H y :=
  ⟨Submodule.smul_mem _ _ h.1, fun x hx => v_mul hc (h.2 x hx)⟩

theorem in_mul (h : f ∈ IntegralThetaSubgroup v D L H 1) (h' : g ∈ IntegralThetaSubgroup v D L H' y) (e : H + H' = H'') : f * g ∈ IntegralThetaSubgroup v D L H'' y :=
  ⟨mul_mem_normalisedTheta h.1 h'.1 e, fun x hx => v_mul (h.2 x hx) (h'.2 x hx)⟩

theorem in_one : 1 ∈ IntegralThetaSubgroup v D L 0 1 := ⟨⟨⟨1, fun _ => analyticAt_const, by simp [normalisedValue]⟩, by simp⟩, by simp⟩

theorem in_pow (h : f ∈ IntegralThetaSubgroup v D L H 1) (m : ℕ) : f ^ m ∈ IntegralThetaSubgroup v D L (m • H) 1 := by
  induction m with
  | zero => simpa using in_one
  | succ m ih => rw [pow_succ]; exact in_mul ih h (succ_nsmul _ _).symm

theorem in_two (h : f ∈ IntegralThetaSubgroup v D L H 1) : (fun z => f (z + z)) ∈ IntegralThetaSubgroup v D L (4 • H) 1 :=
  in_cast (H := (2 * 2 : ℤ) • H) ⟨by simpa only [two_smul] using comp_zsmul_mem_normalisedTheta h.1 2, fun _ hx => h.2 _ (add_mem hx hx)⟩ (by module)

variable (v D L) in
structure Ch where
  H : Matrix J J ℂ
  f : (J → ℂ) → ℂ
  pol : IsPol L H
  mem : f ∈ IntegralThetaSubgroup v D L H 1

def Ch.pow (c : Ch v D L) {m : ℕ} (hm : m ≠ 0) : Ch v D L := ⟨_, _, c.pol.nsmul hm, in_pow c.mem m⟩

def Ch.down (c : Ch v D L) (t : Triv y L') : Ch v D L' := ⟨c.H, c.f, c.pol.mono t.lat t.le, t.triv.nm c.mem.1, c.mem.2⟩

variable (v D) in
structure Covers (θ : I → (J → ℂ) → ℂ) : Prop where
  gen : ∀ z, ∃ i, θ i z ≠ 0
  tube : ∀ x ∈ D, ∃ i, v (θ i x) = 1

omit [Fintype J] in
theorem Covers.pow {θ : I → (J → ℂ) → ℂ} (h : Covers v D θ) (m : ℕ) : Covers v D fun i => θ i ^ m :=
  ⟨fun z => (h.gen z).imp fun _ h => pow_ne_zero m h, fun x hx => (h.tube x hx).imp fun _ h => by simp [h]⟩

def ChartIdealDegree [Fintype I] (d : I → Ch v D L) (H : Matrix J J ℂ) : AddSubmonoid ((J → ℂ) → ℂ) where
  carrier := {f | ∃ g : I → (J → ℂ) → ℂ, (∀ i, g i ∈ IntegralThetaSubgroup v D L (H - (d i).H) 1) ∧ ∀ z, f z = ∑ i, g i z * (d i).f z}
  zero_mem' := ⟨0, fun _ => zero_mem _, by simp⟩
  add_mem' := fun ⟨g, h, e⟩ ⟨g', h', e'⟩ => ⟨g + g', fun i => add_mem (h i) (h' i), by simp [e, e', add_mul, Finset.sum_add_distrib]⟩

variable (v D L) in
structure Good : Prop where
  max : ∀ {H f} (c : Ch v D L), IsPol L H → f ∈ NormalisedThetaFunctions₂ L 1 H → f ≠ 0 → (∃ x ∈ D, v (c.f x) = 1) →
    ∃ x ∈ D, v (c.f x) = 1 ∧ f x ≠ 0 ∧ ∀ z ∈ D, v (f z) ≤ v (f x)
  unit : ∀ {H}, IsPol L H → ∀ x ∈ D, ∃ f ∈ IntegralThetaSubgroup v D L (2 • H) 1, v (f x) = 1
  normal : ∀ {H}, IsPol L H → ∀ S : AddSubmonoid ((J → ℂ) → ℂ),
    (∀ f ∈ IntegralThetaSubgroup v D L (8 • H) 1, ∀ g ∈ IntegralThetaSubgroup v D L (8 • H) 1, f * g ∈ S) → ∀ f ∈ IntegralThetaSubgroup v D L (16 • H) 1, f ∈ S
  null : ∀ {I : Type} [Fintype I] (d : I → Ch v D L), (Covers v D fun i => (d i).f) → ∀ c : Ch v D L,
    ∃ m : ℕ, c.f ^ m ∈ ChartIdealDegree d (m • c.H)
  reg : ∀ (c : Ch v D L) {G}, IsReg L {z | c.f z ≠ 0} G → (∀ x ∈ D, v (c.f x) = 1 → v (G x) ≤ 1) →
    ∃ m : ℕ, ∃ f ∈ IntegralThetaSubgroup v D L (m • c.H) 1, ∀ z, c.f z ≠ 0 → G z = f z / c.f z ^ m

theorem Good.basis (h : Good v D L) (c : Ch v D L) (hc : ∃ x ∈ D, v (c.f x) = 1) (hH : IsPol L H)
    (W : Submodule ℂ ((J → ℂ) → ℂ)) (hW : W ≤ NormalisedThetaFunctions₂ L 1 H) : ∃ (s : Finset (J → ℂ)) (b : (J → ℂ) → (J → ℂ) → ℂ),
      (∀ x ∈ s, x ∈ D ∧ v (c.f x) = 1) ∧ (∀ x, b x ∈ W ∧ ∀ z ∈ D, v (b x z) ≤ 1) ∧
      (∀ x ∈ s, ∀ z ∈ s, b x z = if x = z then 1 else 0) ∧ ∀ f ∈ W, ∀ z, f z = ∑ x ∈ s, f x * b x z := by
  have := finiteDimensional_normalisedTheta hH
  induction hn : finrank ℂ W using Nat.strong_induction_on generalizing W with | _ n ih
  have := Submodule.finiteDimensional_of_le hW
  rcases eq_or_ne W ⊥ with rfl | h0
  · exact ⟨∅, 0, by simp⟩
  obtain ⟨f, hf, x, hx, f1, fi⟩ : ∃ f ∈ W, ∃ x, (x ∈ D ∧ v (c.f x) = 1) ∧ f x = 1 ∧ ∀ z ∈ D, v (f z) ≤ 1 := by
    obtain ⟨f, hf, f0⟩ := W.ne_bot_iff.1 h0
    obtain ⟨x, hx, u, f0, m⟩ := h.max c hH (hW hf) f0 hc
    exact ⟨(f x)⁻¹ • f, W.smul_mem _ hf, x, ⟨hx, u⟩, by simp [f0], fun z hz => by
      simpa using inv_mul_le_one_of_le₀ (m z hz) (by positivity)⟩
  obtain ⟨s, b, hs, hb, hd, he⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt
    (inf_lt_left.2 fun e : W ≤ LinearMap.ker (LinearMap.proj x) => one_ne_zero (f1.symm.trans (e hf)))) _ (inf_le_left.trans hW) rfl
  have b0 (u) : b u x = 0 := (hb u).1.2
  have hn : x ∉ s := fun m => by simpa [b0] using hd x m x m
  have ne (u) (hu : u ∈ s) : u ≠ x := ne_of_mem_of_not_mem hu hn
  refine ⟨insert x s, fun u => if u = x then f - ∑ u ∈ s, f u • b u else b u, by simpa [hx] using hs, fun u => ?_, ?_,
    fun g hg z => ?_⟩
  · dsimp only; split_ifs
    · exact ⟨sub_mem hf (sum_mem fun u _ => W.smul_mem _ (hb u).1.1), fun z hz => v.map_sub_le (fi z hz) (by
        rw [Finset.sum_apply]; exact v.map_sum_le fun u hu => v_mul (fi u (hs u hu).1) ((hb u).2 z hz))⟩
    · exact ⟨(hb u).1.1, (hb u).2⟩
  · simp only [Finset.forall_mem_insert]
    refine ⟨⟨by simp [b0, f1], fun z hz => ?_⟩, fun u hu => by simpa [ne u hu, b0] using hd u hu⟩
    simp +contextual [(ne z hz).symm, hd, hz]
  · have := he (g - g x • f) ⟨sub_mem hg (W.smul_mem _ hf), by simp [f1]⟩ z
    rw [Finset.sum_insert hn, Finset.sum_congr rfl (g := fun u => g u * b u z) fun u hu => by simp [ne u hu]]
    simp only [if_true, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum] at this ⊢
    linear_combination this

theorem exists_unit_term {T : Type} {s : Finset T} {a b : T → ℂ} (ha : ∀ i ∈ s, v (a i) ≤ 1) (hb : ∀ i, v (b i) ≤ 1)
    (h : v (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, v (b i) = 1 := by
  by_contra! n
  exact (v.map_sum_lt one_ne_zero fun i hi => by
    rw [map_mul]; exact (mul_le_of_le_one_left (by positivity) (ha i hi)).trans_lt ((hb i).lt_of_ne (n i hi))).ne h

theorem Good.gens (h : Good v D L) (hH : IsPol L H) : ∃ (s : Finset (J → ℂ)) (b : (J → ℂ) → (J → ℂ) → ℂ),
    (∀ x ∈ s, x ∈ D) ∧ (∀ x, b x ∈ IntegralThetaSubgroup v D L H 1) ∧ ∀ f ∈ NormalisedThetaFunctions₂ L 1 H, ∀ z, f z = ∑ x ∈ s, f x * b x z := by
  obtain ⟨f, hf, u⟩ := h.unit hH 0 D.zero_mem
  obtain ⟨s, b, hs, hb, -, he⟩ := h.basis ⟨_, f, hH.nsmul two_ne_zero, hf⟩ ⟨0, D.zero_mem, u⟩ hH _ le_rfl
  exact ⟨s, b, fun x hx => (hs x hx).1, hb, he⟩

theorem Good.exists_cover (h : Good v D L) (hH : IsPol L H) :
    ∃ (I : Type) (_ : Fintype I) (b : I → (J → ℂ) → ℂ), (∀ i, b i ∈ IntegralThetaSubgroup v D L (2 • H) 1) ∧ Covers v D b := by
  obtain ⟨s, b, hs, hb, he⟩ := h.gens (hH.nsmul two_ne_zero)
  refine ⟨s, inferInstance, fun i => b i, fun i => hb i, fun z => ?_, fun x hx => ?_⟩
  · obtain ⟨θ, hθ, n⟩ := (hH.nsmul two_ne_zero).exists_ne_zero z
    obtain ⟨i, hi, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((he _ (normalizedValue_mem_Nm hθ) z).symm.trans_ne (mt Th.normalizedValue_eq_zero_iff.1 n))
    exact ⟨⟨i, hi⟩, right_ne_zero_of_mul n⟩
  · obtain ⟨f, hf, u⟩ := h.unit hH x hx
    rw [he f hf.1] at u
    obtain ⟨i, hi, u⟩ := exists_unit_term (fun i hi => hf.2 i (hs i hi)) (fun i => (hb i).2 x hx) u
    exact ⟨⟨i, hi⟩, u⟩

theorem Good.strong (h : Good v D L) [Fintype I] (d : I → Ch v D L) (hd : Covers v D fun i => (d i).f) (hH : IsPol L H) (m : ℕ) :
    ∃ M > m, ∀ f ∈ IntegralThetaSubgroup v D L (M • H) 1, f ∈ ChartIdealDegree d (M • H) := by
  let R (n : ℕ) : Submodule v.integer ((J → ℂ) → ℂ) := ⟨(IntegralThetaSubgroup v D L (n • 8 • H) 1).toAddSubmonoid, fun c _ h => in_smul c.2 h⟩
  let S (n : ℕ) : Submodule v.integer ((J → ℂ) → ℂ) := ⟨ChartIdealDegree d (n • 8 • H), fun c f ⟨g, h, e⟩ =>
    ⟨fun i => c.1 • g i, fun i => in_smul c.2 (h i), fun z => by
      show c.1 * f z = _; simp [e, Finset.mul_sum, mul_assoc]⟩⟩
  have RS (n) : R 1 * S n ≤ S (n + 1) := Submodule.mul_le.2 fun a ha f ⟨g, h, e⟩ =>
    ⟨fun i => a * g i, fun i => in_mul ha (h i) (by module), by simp [e, Finset.mul_sum, mul_assoc]⟩
  have up {A B n} (hA : A ≤ R 1) (hB : B ≤ S n) (k) : A ^ k * B ≤ S (n + k) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ', mul_assoc]; exact (mul_le_mul' hA ih).trans (RS _)
  have mono {A n k} (hA : A ≤ R 1) (e : A ^ n ≤ S n) (le : n ≤ k) : A ^ k ≤ S k := by
    obtain ⟨k, rfl⟩ := exists_add_of_le le; rw [pow_add, mul_comm]; exact up hA e k
  obtain ⟨s, b, hs, hb, he⟩ := h.gens (hH.nsmul (m := 8) (by simp))
  obtain ⟨-, n, hn⟩ := Finset.sup_induction (s := s) (f := fun x => Submodule.span v.integer {b x})
    (p := fun A => A ≤ R 1 ∧ ∃ n, A ^ n ≤ S n) ⟨bot_le, 1, by simp⟩ (fun A ⟨hA, n, e⟩ B ⟨hB, n', e'⟩ => ⟨sup_le hA hB, n + n', by
      rw [← Submodule.add_eq_sup, (Commute.all A B).add_pow']
      refine Finset.sum_induction _ (· ≤ S _) (fun _ _ => sup_le) bot_le fun ⟨i, j⟩ hi => ?_
      have hi : i + j = n + n' := by simpa using hi
      rw [nsmul_eq_self (Nat.choose_ne_zero (by omega)), ← hi]
      rcases le_or_gt n i with l | l
      · rw [mul_comm]; exact up hB (mono hA e l) j
      · rw [add_comm]; exact up hA (mono hB e' (by omega)) i⟩) fun x _ =>
      ⟨(Submodule.span_singleton_le_iff_mem _ _).2 (in_cast (hb x) (one_smul _ _).symm),
        (h.null d hd ⟨_, _, hH.nsmul (by simp), hb x⟩).imp fun n e => by
          rw [Submodule.span_pow, Set.singleton_pow, Submodule.span_singleton_le_iff_mem]; exact e⟩
  have R1 : R 1 ≤ s.sup fun x => Submodule.span v.integer {b x} := fun f hf => by
    rw [show f = ∑ x ∈ s, f x • b x from funext fun z => by simpa using he f (in_cast hf (one_smul _ _)).1 z]
    exact sum_mem fun x hx => Finset.le_sup (f := fun x => Submodule.span v.integer {b x}) hx
      (Submodule.mem_span_singleton.2 ⟨⟨f x, hf.2 x (hs x hx)⟩, rfl⟩)
  have N (e) : R (2 ^ e) ≤ R 1 ^ 2 ^ e := by
    induction e with
    | zero => simp
    | succ e ih =>
      intro f hf
      rw [pow_succ, pow_mul, sq]
      exact h.normal (hH.nsmul (m := 2 ^ e) (by simp)) (R 1 ^ 2 ^ e * R 1 ^ 2 ^ e).toAddSubmonoid
        (fun f hf g hg => Submodule.mul_mem_mul (ih (in_cast hf (smul_comm _ _ _))) (ih (in_cast hg (smul_comm _ _ _)))) f
        (in_cast hf (by module))
  have := (n + m).lt_two_pow_self
  refine ⟨2 ^ (n + m) * 8, by omega, ?_⟩
  rw [mul_smul]
  exact fun f hf => mono le_rfl ((pow_le_pow_left' R1 n).trans hn) (by omega) (N _ hf)

end ArtinSoluble.Z.K.CechAcyclicity
