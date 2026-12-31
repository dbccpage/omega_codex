import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarPartsDefs
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
variable {J J' : Type} [Fintype J] [Fintype J'] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ}
  {θ θ' G G' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {a b x y z : J → ℂ}

@[simp] theorem herm_add_left : herm H (a + b) z = herm H a z + herm H b z := by simp [herm]
@[simp] theorem herm_add_right : herm H z (a + b) = herm H z a + herm H z b := by simp [herm, mulVec_add]
@[simp] theorem herm_neg_left : herm H (-a) z = -herm H a z := by simp [herm]
@[simp] theorem herm_neg_right : herm H z (-a) = -herm H z a := by simp [herm, mulVec_neg]
@[simp] theorem herm_zero_left : herm H 0 z = 0 := by simp [herm]
@[simp] theorem herm_zero_right : herm H z 0 = 0 := by simp [herm]
@[simp] theorem herm_smul_left (c : ℂ) : herm H (c • a) z = c * herm H a z := by simp [herm]
@[simp] theorem herm_smul_right (c : ℂ) : herm H z (c • a) = star c * herm H z a := by simp [herm, mulVec_smul]
@[simp] theorem herm_add : herm (H + H') a z = herm H a z + herm H' a z := by simp [herm, add_mulVec]
@[simp] theorem herm_zero : herm 0 a z = 0 := by simp [herm]
@[simp] theorem herm_smul (c : ℂ) : herm (c • H) a z = c * herm H a z := by simp [herm, smul_mulVec]
theorem herm_nsmul (m : ℕ) : herm (m • H) a z = m * herm H a z := by rw [← Nat.cast_smul_eq_nsmul ℂ, herm_smul]
theorem herm_nsmul_left (m : ℕ) : herm H (m • a) z = m * herm H a z := by rw [← Nat.cast_smul_eq_nsmul ℂ, herm_smul_left]
theorem herm_nsmul_right (m : ℕ) : herm H z (m • a) = m * herm H z a := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, herm_smul_right, star_natCast]

theorem herm_swap (h : H.IsHermitian) (a b : J → ℂ) : herm H b a = star (herm H a b) := by
  simp only [herm, dotProduct, mulVec, Finset.mul_sum, star_sum, star_mul', Pi.star_apply, star_star, h.apply]
  rw [Finset.sum_comm]; congr! 2; ring

def pullbackHermitianForm (A : Matrix J J' ℂ) (H : Matrix J J ℂ) : Matrix J' J' ℂ := Aᵀ * H * Aᵀᴴ

@[simp] theorem herm_pullbackHermitianForm (A : Matrix J J' ℂ) (z w : J' → ℂ) : herm (pullbackHermitianForm A H) z w = herm H (A *ᵥ z) (A *ᵥ w) := by
  rw [herm, herm, pullbackHermitianForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← star_vecMul,
    vecMul_transpose]

theorem posDef_pullbackHermitianForm {A : Matrix J J' ℂ} (hA : Function.Injective A.mulVec) (h : H.PosDef) : (pullbackHermitianForm A H).PosDef :=
  h.mul_mul_conjTranspose_same fun x y e => hA (by simpa only [vecMul_transpose] using e)

theorem mem_tors (h : x ∈ L) : x ∈ tors L := ⟨1, one_ne_zero, by simpa⟩
theorem tors_mono (h : L ≤ L') : tors L ⊆ tors L' := fun _ ⟨m, hm, e⟩ => ⟨m, hm, h e⟩
theorem add_mem_tors : x ∈ tors L → y ∈ tors L → x + y ∈ tors L := fun ⟨m, hm, e⟩ ⟨m', hm', e'⟩ =>
  ⟨m' * m, mul_ne_zero hm' hm, by
    rw [smul_add, mul_smul, mul_comm, mul_smul]; exact add_mem (nsmul_mem e _) (nsmul_mem e' _)⟩
theorem neg_mem_tors : x ∈ tors L → -x ∈ tors L := fun ⟨m, hm, e⟩ => ⟨m, hm, by rw [smul_neg]; exact neg_mem e⟩
theorem tors_inf : tors (L ⊓ L') = tors L ∩ tors L' :=
  (subset_inter (tors_mono inf_le_left) (tors_mono inf_le_right)).antisymm fun x ⟨⟨m, hm, e⟩, m', hm', e'⟩ =>
    ⟨m' * m, mul_ne_zero hm' hm, by rw [mul_smul]; exact nsmul_mem e _, by rw [mul_comm, mul_smul]; exact nsmul_mem e' _⟩

theorem IsLat.fg (h : IsLat L) : L.FG := have := h.discrete; Module.Finite.iff_fg.1 inferInstance

theorem exists_nsmul_le (h : L.FG) (hs : (L : Set (J → ℂ)) ⊆ tors L') : ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ L, m • a ∈ L' := by
  classical
  obtain ⟨s, rfl⟩ := h
  choose! m hm e using fun x (hx : x ∈ s) => hs (Submodule.subset_span hx)
  refine ⟨∏ x ∈ s, m x, Finset.prod_ne_zero_iff.2 hm, fun a ha => ?_⟩
  induction ha using Submodule.span_induction with
  | mem x hx => rw [← Finset.prod_erase_mul _ _ hx, mul_smul]; exact nsmul_mem (e x hx) _
  | zero => simp
  | add x y _ _ h h' => rw [smul_add]; exact add_mem h h'
  | smul c x _ h => rw [smul_comm]; exact L'.smul_mem _ h

theorem IsLat.exists_nsmul (h : IsLat L) (e : tors L = tors L') : ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ L, m • a ∈ L' :=
  exists_nsmul_le h.fg fun _ hx => e ▸ mem_tors hx

theorem IsLat.of_nsmul (h : IsLat L) {m : ℕ} (hm : m ≠ 0) (h1 : ∀ a ∈ L', m • a ∈ L) (h2 : (L : Set (J → ℂ)) ⊆ tors L') :
    IsLat L' where
  discrete := have := h.discrete
    .of_continuous_injective (f := fun a : L' => (⟨m • a.1, h1 _ a.2⟩ : L)) (by fun_prop)
      fun a b e => Subtype.ext (nsmul_right_injective hm (congrArg Subtype.val e))
  span := top_unique <| h.span ▸ Submodule.span_le.2 fun x hx => by
    obtain ⟨r, hr, e⟩ := h2 hx
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hr : (r : ℝ) ≠ 0)).1 (Submodule.subset_span ?_)
    rwa [Nat.cast_smul_eq_nsmul]

theorem IsLat.inf (h : IsLat L) (e : tors L = tors L') : IsLat (L ⊓ L') :=
  h.of_nsmul one_ne_zero (fun a ha => by simpa using ha.1) fun x hx => by rw [tors_inf, ← e, inter_self]; exact mem_tors hx

theorem IsPol.mono (h : IsPol L H) (hl : IsLat L') (le : L' ≤ L) : IsPol L' H :=
  ⟨hl, h.pos, fun a ha b hb => h.even a (le ha) b (le hb)⟩

theorem IsPol.add (h : IsPol L H) (h' : IsPol L H') : IsPol L (H + H') :=
  ⟨h.lat, h.pos.add h'.pos, fun a ha b hb => by
    obtain ⟨m, e⟩ := h.even a ha b hb; obtain ⟨m', e'⟩ := h'.even a ha b hb
    exact ⟨m + m', by simp [e, e', mul_add]⟩⟩

theorem IsPol.nsmul (h : IsPol L H) {m : ℕ} (hm : m ≠ 0) : IsPol L (m • H) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  induction m with
  | zero => simpa
  | succ m ih => rw [succ_nsmul]; exact (ih (by simp)).add h

theorem IsPol.exists_nsmul (h : IsPol L H) (hl : IsLat L') (e : tors L' = tors L) : ∃ m : ℕ, m ≠ 0 ∧ IsPol L' (m • H) := by
  obtain ⟨m, hm, hs⟩ := hl.exists_nsmul e
  refine ⟨m * m, by positivity, hl, (h.nsmul (by positivity)).pos, fun a ha b hb => ?_⟩
  simpa only [herm_nsmul, herm_nsmul_left, herm_nsmul_right, Nat.cast_mul, mul_assoc] using h.even _ (hs a ha) _ (hs b hb)

theorem shift_apply : shift H a θ z = Complex.exp (-(π * herm H z a + π * herm H a a / 2)) * θ (z + a) := rfl

theorem theta_add_period (h : θ ∈ theta L H) (ha : a ∈ L) (z : J → ℂ) :
    θ (z + a) = Complex.exp (π * herm H z a + π * herm H a a / 2) * θ z := by
  conv_rhs => rw [← h.2 a ha, shift_apply, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem shift_mul : shift (H + H') a (θ * θ') = shift H a θ * shift H' a θ' := by
  ext z; simp only [shift_apply, Pi.mul_apply, herm_add]; rw [mul_mul_mul_comm, ← Complex.exp_add]; ring_nf

theorem normalizedValue_eq_shift_zero : normalisedValue H θ x = shift H x θ 0 := by simp [normalisedValue, shift_apply]
theorem normalisedValue_mul : normalisedValue (H + H') (θ * θ') x = normalisedValue H θ x * normalisedValue H' θ' x := by simp [normalizedValue_eq_shift_zero, shift_mul]
theorem normalizedValue_add_apply : normalisedValue H (θ + θ') x = normalisedValue H θ x + normalisedValue H θ' x := mul_add _ _ _
theorem normalisedValue_smul (c : ℂ) : normalisedValue H (c • θ) x = c * normalisedValue H θ x := mul_left_comm _ _ _
theorem normalizedValue_div : normalisedValue H θ x / normalisedValue H θ' x = θ x / θ' x := mul_div_mul_left _ _ (Complex.exp_ne_zero _)
theorem normalisedValue_pow (m : ℕ) : normalisedValue (m • H) (θ ^ m) x = normalisedValue H θ x ^ m := by
  induction m with
  | zero => simp [normalisedValue]
  | succ m ih => rw [succ_nsmul, pow_succ, normalisedValue_mul, ih, pow_succ]

def phase (H : Matrix J J ℂ) (a b : J → ℂ) : ℂ := Complex.exp (-(π * (herm H a b).im * Complex.I))

theorem shift_shift (h : H.IsHermitian) : shift H a (shift H b θ) = phase H a b • shift H (a + b) θ := by
  ext z
  simp only [shift_apply, Pi.smul_apply, smul_eq_mul, phase, ← mul_assoc, ← Complex.exp_add, add_assoc z, herm_add_left,
    herm_add_right, herm_swap h a b, Complex.star_def]
  have := Complex.sub_conj (herm H a b); push_cast at this
  congr 2; linear_combination (-π / 2) * this

theorem normalizedValue_shift (h : H.IsHermitian) : normalisedValue H (shift H a θ) x = phase H x a * normalisedValue H θ (x + a) := by
  simp [normalizedValue_eq_shift_zero, shift_shift h]

theorem IsPol.phase_eq_one (h : IsPol L H) (ha : a ∈ L) (hb : b ∈ L) : phase H a b = 1 := by
  obtain ⟨m, e⟩ := h.even a ha b hb
  exact Complex.exp_eq_one_iff.2 ⟨-m, by rw [e]; push_cast; ring⟩

theorem IsPol.phase_order (h : IsPol L H) : a ∈ tors L → b ∈ tors L → IsOfFinOrder (phase H a b) := by
  rintro ⟨m, hm, e⟩ ⟨m', hm', e'⟩
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m * m', by positivity, ?_⟩
  rw [← h.phase_eq_one e e', phase, phase, ← Complex.exp_nat_mul, herm_nsmul_left, herm_nsmul_right]
  congr 1; simp; ring

theorem one_mem_theta : 1 ∈ theta L 0 := ⟨fun _ => analyticAt_const, fun a _ => by ext; simp [shift_apply]⟩

theorem mul_mem_theta (h : θ ∈ theta L H) (h' : θ' ∈ theta L H') : θ * θ' ∈ theta L (H + H') :=
  ⟨fun z => (h.1 z).mul (h'.1 z), fun a ha => by rw [shift_mul, h.2 a ha, h'.2 a ha]⟩

theorem pow_mem_theta (h : θ ∈ theta L H) (m : ℕ) : θ ^ m ∈ theta L (m • H) := by
  induction m with
  | zero => simpa using one_mem_theta
  | succ m ih => rw [succ_nsmul, pow_succ]; exact mul_mem_theta ih h

theorem theta_anti (le : L' ≤ L) : theta L H ≤ theta L' H := fun _ h => ⟨h.1, fun a ha => h.2 a (le ha)⟩

theorem comp_mem_theta (h : θ ∈ theta L H) (A : Matrix J J' ℂ) {L' : Submodule ℤ (J' → ℂ)} (hA : ∀ a ∈ L', A *ᵥ a ∈ L) :
    (fun z => θ (A *ᵥ z)) ∈ theta L' (pullbackHermitianForm A H) :=
  ⟨fun z => (h.1 _).comp (A.mulVecLin.toContinuousLinearMap.analyticAt z), fun a ha => funext fun z => by
    simpa only [shift_apply, herm_pullbackHermitianForm, mulVec_add] using congrFun (h.2 _ (hA a ha)) (A *ᵥ z)⟩

theorem normalizedValue_comp_mulVec (A : Matrix J J' ℂ) (x : J' → ℂ) : normalisedValue (pullbackHermitianForm A H) (fun z => θ (A *ᵥ z)) x = normalisedValue H θ (A *ᵥ x) := by
  simp [normalisedValue]

theorem IsAff.inter : IsAff L U → IsAff L U' → IsAff L (U ∩ U') := by
  rintro ⟨H, h, θ, m, rfl⟩ ⟨H', h', θ', m', rfl⟩
  exact ⟨_, h.add h', _, mul_mem_theta m m', by ext; simp⟩

theorem IsAff.isOpen : IsAff L U → IsOpen U := by
  rintro ⟨H, h, θ, m, rfl⟩
  exact isOpen_ne_fun (continuous_iff_continuousAt.2 fun z => (m.1 z).continuousAt) continuous_const

theorem IsAff.add_mem_iff (h : IsAff L U) (ha : a ∈ L) : z + a ∈ U ↔ z ∈ U := by
  obtain ⟨H, h, θ, m, rfl⟩ := h; simp [theta_add_period m ha]

theorem IsAff.mono (h : IsAff L U) (hl : IsLat L') (le : L' ≤ L) : IsAff L' U :=
  let ⟨H, h, θ, m, e⟩ := h; ⟨H, h.mono hl le, θ, theta_anti le m, e⟩

theorem IsAff.isReg_const (h : IsAff L U) (c : ℂ) : IsReg L U fun _ => c := by
  obtain ⟨H, h, θ, m, rfl⟩ := h
  exact ⟨H, h, θ, m, c • θ, Submodule.smul_mem _ _ m, fun z (hz : θ z ≠ 0) => ⟨hz, by simp [hz]⟩⟩

theorem IsReg.subset (h : IsReg L U G) (le : U' ⊆ U) : IsReg L U' G :=
  let ⟨H, h, θ, m, θ', m', e⟩ := h; ⟨H, h, θ, m, θ', m', fun z hz => e z (le hz)⟩

theorem IsReg.mono (h : IsReg L U G) (hl : IsLat L') (le : L' ≤ L) : IsReg L' U G :=
  let ⟨H, h, θ, m, θ', m', e⟩ := h; ⟨H, h.mono hl le, θ, theta_anti le m, θ', theta_anti le m', e⟩

theorem IsReg.congr (h : IsReg L U G) (eq : EqOn G G' U) : IsReg L U G' :=
  let ⟨H, h, θ, m, θ', m', e⟩ := h; ⟨H, h, θ, m, θ', m', fun z hz => eq hz ▸ e z hz⟩

theorem IsReg.mul : IsReg L U G → IsReg L U G' → IsReg L U (G * G') := by
  rintro ⟨H, h, a, ha, b, hb, e⟩ ⟨H', h', a', ha', b', hb', e'⟩
  exact ⟨_, h.add h', _, mul_mem_theta ha ha', _, mul_mem_theta hb hb', fun z hz => by simp [e z hz, e' z hz, div_mul_div_comm]⟩

theorem IsReg.add : IsReg L U G → IsReg L U G' → IsReg L U (G + G') := by
  rintro ⟨H, h, a, ha, b, hb, e⟩ ⟨H', h', a', ha', b', hb', e'⟩
  exact ⟨_, h.add h', _, mul_mem_theta ha ha', _, add_mem (mul_mem_theta hb ha') (mul_mem_theta ha hb'),
    fun z hz => by simp [e z hz, e' z hz, div_add_div]⟩

theorem IsReg.smul (c : ℂ) : IsReg L U G → IsReg L U (c • G) := fun ⟨H, h, a, ha, b, hb, e⟩ =>
  ⟨H, h, a, ha, c • b, Submodule.smul_mem _ _ hb, fun z hz => by simp [e z hz, mul_div_assoc]⟩

theorem IsReg.inv (h : IsReg L U G) (h0 : ∀ z ∈ U, G z ≠ 0) : IsReg L U G⁻¹ :=
  let ⟨H, h, a, ha, b, hb, e⟩ := h; ⟨H, h, b, hb, a, ha, fun z hz => by simpa [e z hz] using h0 z hz⟩

theorem IsReg.periodic (h : IsReg L U G) (ha : a ∈ L) (hz : z ∈ U) (hz' : z + a ∈ U) : G (z + a) = G z := by
  obtain ⟨H, h, θ, m, θ', m', e⟩ := h
  rw [(e _ hz).2, (e _ hz').2, theta_add_period m ha, theta_add_period m' ha, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

theorem IsReg.analyticAt (h : IsReg L U G) (hz : U ∈ 𝓝 z) : AnalyticAt ℂ G z :=
  let ⟨_, _, _, m, _, m', e⟩ := h
  ((m'.1 z).div (m.1 z) (e z (mem_of_mem_nhds hz)).1).congr (mem_of_superset hz fun w hw => (e w hw).2.symm)

theorem IsAff.mem_regRing (h : IsAff L U) {g : U → ℂ} : g ∈ regRing L U ↔ ∃ G, IsReg L U G ∧ (fun z : U => G z) = g := by
  refine ⟨fun hg => ?_, fun hg => Algebra.subset_adjoin hg⟩
  induction hg using Algebra.adjoin_induction with
  | mem _ hx => exact hx
  | algebraMap c => exact ⟨_, h.isReg_const c, rfl⟩
  | add _ _ _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.add b, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.mul b, rfl⟩

theorem natAlg_anti {M : Set (J → ℂ)} (le : U' ⊆ U) : natAlg M U ≤ natAlg M U' :=
  Algebra.adjoin_mono fun _ ⟨L, e, h⟩ =>
    ⟨L, e, h.imp (·.subset le) fun ⟨H, h, θ, m, v, e⟩ => ⟨H, h, θ, m, v, fun z hz => e z (le hz)⟩⟩

theorem IsReg.mem_natAlg {M : Set (J → ℂ)} (h : IsReg L U G) (e : tors L = M) : G ∈ natAlg M U :=
  Algebra.subset_adjoin ⟨L, e, .inl h⟩

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem IsPol.norm_phase (h : IsPol L H) (ha : a ∈ tors L) (hb : b ∈ tors L) : ‖ι (phase H a b)‖ = 1 :=
  (ι.toMonoidHom.isOfFinOrder (h.phase_order ha hb)).norm_eq_one

theorem IsPol.norm_normalizedValue_add_lattice (h : IsPol L H) (hθ : θ ∈ theta L H) (hx : x ∈ tors L) (ha : a ∈ L) :
    ‖ι (normalisedValue H θ (x + a))‖ = ‖ι (normalisedValue H θ x)‖ := by
  conv_rhs => rw [← hθ.2 a ha, normalizedValue_shift h.pos.1, map_mul, norm_mul, h.norm_phase hx (mem_tors ha), one_mul]

theorem IsInt.mul (h : IsInt ι L H θ) (h' : IsInt ι L H' θ') : IsInt ι L (H + H') (θ * θ') :=
  ⟨mul_mem_theta h.mem h'.mem, fun x hx => by rw [normalisedValue_mul]; exact (complexPadicIntegers ι).mul_mem (h.le x hx) (h'.le x hx)⟩

theorem IsInt.add (h : IsInt ι L H θ) (h' : IsInt ι L H θ') : IsInt ι L H (θ + θ') :=
  ⟨add_mem h.mem h'.mem, fun x hx => by rw [normalizedValue_add_apply]; exact (complexPadicIntegers ι).add_mem (h.le x hx) (h'.le x hx)⟩

theorem IsInt.smul (h : IsInt ι L H θ) {c : ℂ} (hc : ‖ι c‖ ≤ 1) : IsInt ι L H (c • θ) :=
  ⟨Submodule.smul_mem _ _ h.mem, fun x hx => by rw [normalisedValue_smul]; exact (complexPadicIntegers ι).mul_mem hc (h.le x hx)⟩

theorem IsInt.pow (h : IsInt ι L H θ) (m : ℕ) : IsInt ι L (m • H) (θ ^ m) :=
  ⟨pow_mem_theta h.mem m, fun x hx => by rw [normalisedValue_pow]; exact (complexPadicIntegers ι).pow_mem (h.le x hx) m⟩

theorem IsInt.comp (h : IsInt ι L H θ) (A : Matrix J J' ℂ) {L' : Submodule ℤ (J' → ℂ)} (hA : ∀ a ∈ L', A *ᵥ a ∈ L) :
    IsInt ι L' (pullbackHermitianForm A H) fun z => θ (A *ᵥ z) :=
  ⟨comp_mem_theta h.mem A hA, fun x ⟨m, hm, e⟩ => by rw [normalizedValue_comp_mulVec]; exact h.le _ ⟨m, hm, by rw [← mulVec_smul]; exact hA _ e⟩⟩

namespace Chart
variable (c c' : Chart ι L)

theorem isAff : IsAff L c.gen := ⟨c.H, c.pol, c.θ, c.int.mem, rfl⟩

theorem tube_subset_gen : c.tube ⊆ c.gen := fun x h e => by simpa [normalisedValue, e] using h.2

theorem add_mem_tube (hx : x ∈ c.tube) (ha : a ∈ L) : x + a ∈ c.tube :=
  ⟨add_mem_tors hx.1 (mem_tors ha), (c.pol.norm_normalizedValue_add_lattice c.int.mem hx.1 ha).trans hx.2⟩

def mul : Chart ι L := ⟨c.H + c'.H, c.θ * c'.θ, c.pol.add c'.pol, c.int.mul c'.int⟩

@[simp] theorem gen_mul : (c.mul c').gen = c.gen ∩ c'.gen := by ext; simp [gen, mul]

@[simp] theorem tube_mul : (c.mul c').tube = c.tube ∩ c'.tube := by
  ext x; simp only [tube, mul, normalisedValue_mul, map_mul, norm_mul, mem_inter_iff, mem_setOf_eq]
  refine ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, h'⟩ => ⟨h.1, by rw [h.2, h'.2, one_mul]⟩⟩
  have := c.int.le x h; have := c'.int.le x h
  have := norm_nonneg (ι (normalisedValue c.H c.θ x)); have := norm_nonneg (ι (normalisedValue c'.H c'.θ x))
  exact ⟨⟨h, by nlinarith⟩, h, by nlinarith⟩

def down (hl : IsLat L') (le : L' ≤ L) : Chart ι L' :=
  ⟨c.H, c.θ, c.pol.mono hl le, theta_anti le c.int.mem, fun x hx => c.int.le x (tors_mono le hx)⟩

@[simp] theorem gen_down (hl : IsLat L') (le : L' ≤ L) : (c.down hl le).gen = c.gen := rfl

theorem tube_down (hl : IsLat L') (le : L' ≤ L) (e : tors L' = tors L) : (c.down hl le).tube = c.tube := by
  simp only [tube, down, e]

def comap (A : Matrix J J' ℂ) (hi : Function.Injective A.mulVec) {L' : Submodule ℤ (J' → ℂ)} (hl : IsLat L')
    (hA : ∀ a ∈ L', A *ᵥ a ∈ L) : Chart ι L' :=
  ⟨pullbackHermitianForm A c.H, fun z => c.θ (A *ᵥ z), ⟨hl, posDef_pullbackHermitianForm hi c.pol.pos, fun a ha b hb => by
    rw [herm_pullbackHermitianForm]; exact c.pol.even _ (hA a ha) _ (hA b hb)⟩, c.int.comp A hA⟩

theorem isFn_const {a : ℂ} (ha : ‖ι a‖ ≤ 1) : c.IsFn fun _ => a := ⟨0, _, (c.int.pow 0).smul ha, by simp⟩

variable {c}

theorem IsFn.mul : c.IsFn G → c.IsFn G' → c.IsFn (G * G') := fun ⟨m, a, h, e⟩ ⟨m', a', h', e'⟩ =>
  ⟨m + m', a * a', add_smul m m' c.H ▸ h.mul h', fun z hz => by simp [e z hz, e' z hz, div_mul_div_comm, pow_add]⟩

theorem IsFn.add : c.IsFn G → c.IsFn G' → c.IsFn (G + G') := fun ⟨m, a, h, e⟩ ⟨m', a', h', e'⟩ =>
  ⟨m + m', _, add_smul m m' c.H ▸ (h.mul (c.int.pow m')).add ((c.int.pow m).mul h'), fun z hz => by
    simp [e z hz, e' z hz, div_add_div _ _ (pow_ne_zero m hz) (pow_ne_zero m' hz), pow_add]⟩

theorem IsFn.isReg : c.IsFn G → IsReg L c.gen G := fun ⟨m, a, h, e⟩ =>
  ⟨_, c.pol.nsmul m.succ_ne_zero, _, (c.int.pow _).mem, a * c.θ, succ_nsmul c.H m ▸ (h.mul c.int).mem, fun z hz =>
    ⟨pow_ne_zero (m + 1) hz, by simp [e z hz, pow_succ, mul_div_mul_right _ _ hz]⟩⟩

theorem IsFn.norm_le (h : c.IsFn G) (hx : x ∈ c.tube) : ‖ι (G x)‖ ≤ 1 := by
  obtain ⟨m, a, h, e⟩ := h
  rw [e x (c.tube_subset_gen hx), ← Pi.pow_apply, ← normalizedValue_div (H := m • c.H), normalisedValue_pow]
  simpa [hx.2] using h.le x hx.1

end Chart
end ArtinSoluble.Z.K
