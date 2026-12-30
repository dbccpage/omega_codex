import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.TateTwists
noncomputable section
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights PadicHodge.G
open PadicHodge hiding io
open PadicHodge.W (dD dD_injective sD_d sD_mul)
variable {p : ℕ} [hp : Fact p.Prime] {s g : Γ p} {n m : ℤ} {x y : BdR p} {Ω Ω' : ℂ_[p]}

attribute [instance 2000] PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraPadicIntAinf

def al : Qp p →+* BdR p := (algebraMap (BdRPlus p) _).comp (fD p)
theorem dD_fD_eq_al (a : Qp p) : dD p (fD p a) = al a := rfl
@[simp] theorem galois_al (g : Γ p) (a : Qp p) : σD g (al a) = al (g a) := PadicHodge.W.fZ_σ g a
theorem al_algebraMap_padicInt (a : ℤ_[p]) : al (algebraMap _ _ a) = algebraMap _ (BdR p) a := (PadicHodge.W.fZ p).commutes a

theorem isUnit_t : IsUnit (dD p (PadicHodge.Z.tD p)) := (PadicHodge.Z.associated_tBdRPlus_xi.map (dD p)).isUnit_iff.2 PadicHodge.W.isUnit_dD_xB
variable (p) in
def tt (n : ℤ) : BdR p := (isUnit_t.unit ^ n : (BdR p)ˣ)
theorem tt_add (n m : ℤ) : tt p (n + m) = tt p n * tt p m := by simp only [tt, zpow_add, Units.val_mul]
theorem tt_nat (k : ℕ) : tt p k = dD p (PadicHodge.Z.tD p) ^ k := by simp [tt]
@[simp] theorem tt_zero : tt p 0 = 1 := by simp [tt]
theorem tt_one : tt p 1 = dD p (PadicHodge.Z.tD p) := by simp [tt]
theorem tt_neg (n : ℤ) : tt p (-n) * tt p n = 1 := by rw [← tt_add, neg_add_cancel, tt_zero]
theorem tt_ne (n : ℤ) : tt p n ≠ 0 := Units.ne_zero _
theorem σ_tt (g : Γ p) (n : ℤ) : σD g (tt p n) = al ((epsL g : Qp p) ^ n) * tt p n := by
  have : Units.map (σD g : BdR p →* BdR p) isUnit_t.unit = Units.map (al (p := p) : Qp p →* BdR p) (epsL g) * isUnit_t.unit :=
    Units.ext ((sD_d g _).trans (by rw [PadicHodge.Z.galois_tBdRPlus_eq_cyclotomic_mul, map_mul]; rfl))
  have := congrArg (· ^ n) this
  simp only [mul_zpow, ← map_zpow] at this
  rw [← Units.val_zpow_eq_zpow_val]; exact congrArg Units.val this

def HasLeadingTerm₂ (n : ℤ) (x : BdR p) (Ω : ℂ_[p]) : Prop := ∃ y, x = tt p n * dD p y ∧ thD p y = Ω

theorem hasLeadingTerm_zero : HasLeadingTerm₂ n (0 : BdR p) 0 := ⟨0, by simp, by simp⟩
theorem leadingTerm_zero_dD (y : BdRPlus p) : HasLeadingTerm₂ 0 (dD p y) (thD p y) := ⟨y, by simp, rfl⟩
theorem leadingTerm_zero_al (a : Qp p) : HasLeadingTerm₂ 0 (al a) (toPadicComplex₂ a) := ⟨fD p a, by simp [dD_fD_eq_al], thetaBdR_algClosureToBdRPlus a⟩
theorem leadingTerm_tt_one (n : ℤ) : HasLeadingTerm₂ n (tt p n) 1 := ⟨1, by simp, by simp⟩
theorem exists_leadingTerm (n : ℤ) (Ω : ℂ_[p]) : ∃ x, HasLeadingTerm₂ n x Ω := let ⟨y, h⟩ := thetaBdR_surjective Ω; ⟨_, y, rfl, h⟩
theorem HasLeadingTerm₂.add : HasLeadingTerm₂ n x Ω → HasLeadingTerm₂ n y Ω' → HasLeadingTerm₂ n (x + y) (Ω + Ω') := by
  rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a + b, by rw [map_add, mul_add], map_add ..⟩
theorem HasLeadingTerm₂.sub : HasLeadingTerm₂ n x Ω → HasLeadingTerm₂ n y Ω' → HasLeadingTerm₂ n (x - y) (Ω - Ω') := by
  rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, by rw [map_sub, mul_sub], map_sub ..⟩
theorem HasLeadingTerm₂.mul : HasLeadingTerm₂ n x Ω → HasLeadingTerm₂ m y Ω' → HasLeadingTerm₂ (n + m) (x * y) (Ω * Ω') := by
  rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, by rw [map_mul, tt_add, mul_mul_mul_comm], map_mul ..⟩
theorem HasLeadingTerm₂.smul (h : HasLeadingTerm₂ n x Ω) (a : Qp p) : HasLeadingTerm₂ n (al a * x) (toPadicComplex₂ a * Ω) := by simpa using (leadingTerm_zero_al a).mul h
theorem HasLeadingTerm₂.σ (h : HasLeadingTerm₂ n x Ω) (g : Γ p) : HasLeadingTerm₂ n (σD g x) (toPadicComplex₂ ((epsL g : Qp p) ^ n) * σC g Ω) := by
  obtain ⟨a, rfl, rfl⟩ := h
  rw [map_mul, σ_tt, sD_d, mul_assoc]; exact .smul ⟨_, rfl, thetaBdR_galois g a⟩ _
theorem HasLeadingTerm₂.unique : HasLeadingTerm₂ n x Ω → HasLeadingTerm₂ n x Ω' → Ω = Ω' := by
  rintro ⟨a, rfl, rfl⟩ ⟨b, e, rfl⟩; rw [dD_injective (mul_left_cancel₀ (tt_ne n) e)]
theorem HasLeadingTerm₂.ne (h : HasLeadingTerm₂ n x Ω) (h0 : Ω ≠ 0) : x ≠ 0 := fun e => h0 (h.unique (e ▸ hasLeadingTerm_zero))
theorem HasLeadingTerm₂.inv (h : HasLeadingTerm₂ n x Ω) (h0 : Ω ≠ 0) : ∃ y, y * x = 1 ∧ HasLeadingTerm₂ (-n) y Ω⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  obtain ⟨u, rfl⟩ := (PadicHodge.G.D_unit a).2 h0
  exact ⟨tt p (-n) * dD p ↑u⁻¹, by rw [mul_mul_mul_comm, tt_neg, ← map_mul]; simp, _, rfl, by simp⟩

theorem exists_hasLeadingTerm_ne_zero (h : x ≠ 0) : ∃ n Ω, HasLeadingTerm₂ n x Ω ∧ Ω ≠ 0 := by
  obtain ⟨u, hu⟩ := PadicHodge.Z.associated_tBdRPlus_xi (p := p)
  obtain ⟨k, y, e⟩ := (D_loc (p := p)).surj (xiBdRPlus p) x
  obtain ⟨l, v, rfl⟩ := D_fac (x := y) fun y0 => h
    ((PadicHodge.W.isUnit_dD_xB.pow k).mul_left_eq_zero.1 (e.trans (by simp [y0])))
  have X : ∀ k : ℕ, HasLeadingTerm₂ k (dD p (xiBdRPlus p) ^ k) (thD p ↑(u ^ k)) := fun k => ⟨_, by simp [← hu, tt_nat, mul_pow], rfl⟩
  have N := fun u : (BdRPlus p)ˣ => (PadicHodge.G.D_unit _).1 u.isUnit
  obtain ⟨i, hi, I⟩ := (X k).inv (N _)
  have := I.mul ((X l).mul (leadingTerm_zero_dD v.1))
  rw [← map_pow, ← map_mul, ← e, mul_left_comm, hi, mul_one] at this
  exact ⟨_, _, this, mul_ne_zero (inv_ne_zero (N _)) (mul_ne_zero (N _) (N _))⟩

variable (p) in
def Fil (n : ℤ) : AddSubgroup (BdR p) where
  carrier := {x | ∃ Ω, HasLeadingTerm₂ n x Ω}
  zero_mem' := ⟨0, hasLeadingTerm_zero⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  neg_mem' {x} := fun ⟨_, a⟩ => ⟨_, zero_sub x ▸ hasLeadingTerm_zero.sub a⟩

theorem HasLeadingTerm₂.mem (h : HasLeadingTerm₂ n x Ω) : x ∈ Fil p n := ⟨_, h⟩
theorem mem_Bplus : x ∈ Bplus p ↔ x ∈ Fil p 0 :=
  ⟨fun ⟨y, e⟩ => e ▸ (leadingTerm_zero_dD y).mem, fun ⟨_, y, e, _⟩ => ⟨y, by simp [e]⟩⟩
theorem fil_mul : x ∈ Fil p n → y ∈ Fil p m → x * y ∈ Fil p (n + m) := fun ⟨_, a⟩ ⟨_, b⟩ => (a.mul b).mem
theorem fil_smul (a : Qp p) : x ∈ Fil p n → al a * x ∈ Fil p n := fun ⟨_, h⟩ => (h.smul a).mem
theorem fil_smul_iff {a : Qp p} (h : a ≠ 0) : al a * x ∈ Fil p n ↔ x ∈ Fil p n :=
  ⟨fun k => by simpa [← mul_assoc, ← map_mul, h] using fil_smul a⁻¹ k, fil_smul a⟩
theorem fil_σ (g : Γ p) : x ∈ Fil p n → σD g x ∈ Fil p n := fun ⟨_, h⟩ => (h.σ g).mem
theorem fil_succ : x ∈ Fil p (n + 1) ↔ HasLeadingTerm₂ n x 0 := by
  constructor
  · rintro ⟨_, y, rfl, -⟩; exact ⟨PadicHodge.Z.tD p * y, by rw [tt_add, tt_one, map_mul, mul_assoc], by simp [PadicHodge.Z.th_t]⟩
  · rintro ⟨y, rfl, h⟩
    obtain ⟨y, rfl⟩ := PadicHodge.Z.t_dvd h
    exact ⟨_, y, by rw [tt_add, tt_one, map_mul, mul_assoc], rfl⟩
theorem fil_le (h : x ∈ Fil p n) (l : m ≤ n) : x ∈ Fil p m :=
  antitone_int_of_succ_le (f := Fil p) (fun _ _ h => (fil_succ.1 h).mem) l h
theorem HasLeadingTerm₂.le (h : HasLeadingTerm₂ n x Ω) (h0 : Ω ≠ 0) (k : x ∈ Fil p m) : m ≤ n :=
  not_lt.1 fun l => h0 (h.unique (fil_succ.1 (fil_le k l)))
theorem HasLeadingTerm₂.congr (h : HasLeadingTerm₂ n x Ω) (k : y - x ∈ Fil p m) (l : n < m) : HasLeadingTerm₂ n y Ω := by
  simpa using h.add (fil_succ.1 (fil_le k l))
theorem fil_sep (h : ∀ k : ℕ, x ∈ Fil p (n + k)) : x = 0 := by
  by_contra h0
  obtain ⟨m, Ω, a, b⟩ := exists_hasLeadingTerm_ne_zero h0
  have := a.le b (h (m - n + 1).toNat); omega
theorem exists_fil (x : BdR p) : ∃ k : ℕ, x ∈ Fil p (-k) := by
  by_cases h0 : x = 0
  · exact ⟨0, h0 ▸ zero_mem _⟩
  obtain ⟨m, Ω, a, b⟩ := exists_hasLeadingTerm_ne_zero h0
  exact ⟨m.natAbs, fil_le a.mem (by omega)⟩

@[simp] theorem σD_one (x : BdR p) : σD 1 x = x := by
  obtain ⟨k, _, y, rfl, -⟩ := exists_fil x
  simp [σ_tt, sD_d, σDp_one, char_one (isChar_eps (p := p) (H := ⊤))]
theorem galois_deRham_conj (s g : Γ p) (x : BdR p) : σD (cj s g) (σD s x) = σD s (σD g x) := by
  rw [← sD_mul, ← sD_mul, cj, inv_mul_cancel_right]
@[simp] theorem σD_inv (s : Γ p) (x : BdR p) : σD s (σD s⁻¹ x) = x := by rw [← sD_mul, mul_inv_cancel, σD_one]

theorem fil_lim {P : ℕ → BdR p → Prop} (h0 : P 0 0) (h : ∀ k x, P k x → ∃ u ∈ Fil p (n + k), P (k + 1) (x + u)) :
    ∃ L ∈ Fil p n, ∀ k, ∃ x, P k x ∧ x - L ∈ Fil p (n + k) := by
  have : ∀ k y, P k (tt p n * dD p y) → ∃ u, P (k + 1) (tt p n * dD p (y + PadicHodge.Z.tD p ^ k * u)) := fun k y a => by
    obtain ⟨_, ⟨_, u, rfl, -⟩, b⟩ := h k _ a
    exact ⟨u, by simpa [tt_add, tt_nat, mul_add, mul_assoc] using b⟩
  choose! f hf using this
  let y : ℕ → BdRPlus p := Nat.rec 0 fun k y => y + PadicHodge.Z.tD p ^ k * f k y
  have M : ∀ (k : ℕ) (a b : BdRPlus p), a ≡ b [SMOD (Ideal.span {xiBdRPlus p} ^ k • ⊤ : Ideal (BdRPlus p))] ↔ PadicHodge.Z.tD p ^ k ∣ a - b := fun k a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      PadicHodge.Z.associated_tBdRPlus_xi.pow_pow.dvd_iff_dvd_left]
  obtain ⟨L, hL⟩ := (bdRPlus_isAdicComplete_span_xi (p := p)).prec' y ((AdicCompletion.isAdicCauchy_iff _ _ y).2 fun k =>
    .symm ((M ..).2 ⟨_, add_sub_cancel_left ..⟩))
  refine ⟨_, ⟨_, L, rfl, rfl⟩, fun k => ⟨tt p n * dD p (y k), ?_, ?_⟩⟩
  · induction k with
    | zero => simpa [y] using h0
    | succ k ih => exact hf k _ ih
  · obtain ⟨c, e⟩ := (M ..).1 (hL k)
    exact ⟨_, c, by rw [← mul_sub, ← map_sub, e]; simp [tt_add, tt_nat, mul_assoc], rfl⟩

inductive DeRhamContinuousOn (S : Set (Γ p)) : (Γ p → BdR p) → Prop
  | const (x : BdR p) : DeRhamContinuousOn S fun _ => x
  | orbit (s : Γ p) (x : BdR p) : DeRhamContinuousOn S fun g => σD (cj s g) x
  | of {f} : ContinuousOnInFiniteExtension S f → DeRhamContinuousOn S fun g => al (f g)
  | add {v w} : DeRhamContinuousOn S v → DeRhamContinuousOn S w → DeRhamContinuousOn S fun g => v g + w g
  | mul {v w} : DeRhamContinuousOn S v → DeRhamContinuousOn S w → DeRhamContinuousOn S fun g => v g * w g

variable {S S' : Set (Γ p)} {v w : Γ p → BdR p}

theorem DeRhamContinuousOn.sub (a : DeRhamContinuousOn S v) (b : DeRhamContinuousOn S w) : DeRhamContinuousOn S fun g => v g - w g := by
  simpa [sub_eq_add_neg] using a.add ((const (-1)).mul b)
theorem DeRhamContinuousOn.mono (a : DeRhamContinuousOn S w) (l : S' ⊆ S) : DeRhamContinuousOn S' w := by
  induction a with
  | const x => exact .const x
  | orbit s x => exact .orbit s x
  | of h => exact .of (h.mono l)
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
theorem DeRhamContinuousOn.bdd (a : DeRhamContinuousOn S w) : ∃ n, ∀ g, w g ∈ Fil p n := by
  induction a with
  | const x => exact ⟨_, fun _ => (exists_fil x).choose_spec⟩
  | orbit s x => exact ⟨_, fun _ => fil_σ _ (exists_fil x).choose_spec⟩
  | of h => exact ⟨_, fun _ => (leadingTerm_zero_al _).mem⟩
  | add _ _ a b => exact ⟨_, fun g => add_mem (fil_le (a.choose_spec g) (min_le_left _ b.choose)) (fil_le (b.choose_spec g) (min_le_right ..))⟩
  | mul _ _ a b => exact ⟨_, fun g => fil_mul (a.choose_spec g) (b.choose_spec g)⟩

theorem DeRhamContinuousOn.lead (a : DeRhamContinuousOn S w) {c : Γ p → ℂ_[p]} (h : ∀ g ∈ S, HasLeadingTerm₂ n (w g) (c g)) : ContinuousOn c S := by
  obtain ⟨Λ, _, _, _, _, _, σ, I, cr, θ, ℓ, A, -, D, -, -, -, -, pt⟩ := PhiModuleTheory.T.familyRingsAndPointsExist_holds p ℤ_[p] coef_padicInt₂
  obtain ⟨ev, eL, e1, e2, -, e3, -⟩ := pt ⊥ (Algebra.ofId _ _) 1 inferInstance
  have := D.ring
  have F : ∀ {f}, ContinuousOnInFiniteExtension S f → ContinuousOn (fun g => jD p ℤ_[p] (fD p (f g))) S := fun {f} h => by
    obtain ⟨U, o, hU⟩ := ex_open h.2
    have fx : ∀ g ∈ S, PhiModuleTheory.T.Fxd σ U (algebraMap ℂ_[p] Λ (toPadicComplex₂ (f g))) := fun g hg u hu => by
      rw [A.alg, galois_toCp_comm, hU u hu g hg]
    refine (D.lc U o _ S fx (((continuous_algebraMap ℂ_[p] Λ).comp (continuous_algebraMap (Qp p) ℂ_[p])).comp_continuousOn h.1)).congr
      fun g hg => sub_eq_zero.1 (D.uq U o _ (fun u hu => ?_) ?_)
    · rw [map_sub, (D.sec U o _ (fx g hg)).2 u hu]; congr 1; exact (D.τj u _).trans (by rw [hU u hu g hg]; rfl)
    · rw [map_sub, (D.sec U o _ (fx g hg)).1]; exact sub_eq_zero.2 (D.θj _)
  let Q (w : Γ p → BdR p) (k : ℤ) := ∃ y : Γ p → BdRPlus p, ContinuousOn (fun g => jD p ℤ_[p] (y g)) S ∧ ∀ g, w g = tt p k * dD p (y g)
  have low : ∀ {w k l}, Q w k → l ≤ k → Q w l := by
    rintro w k l ⟨y, c, e⟩ le
    obtain ⟨d, rfl⟩ := Int.le.dest le
    exact ⟨fun g => PadicHodge.Z.tD p ^ d * y g, by simpa only [map_mul] using continuousOn_const.fun_mul c, by simp [e, tt_add, tt_nat, mul_assoc]⟩
  obtain ⟨k, q⟩ : ∃ k, Q w k := by
    clear h
    induction a with
    | const x => obtain ⟨k, _, y, e, -⟩ := exists_fil x; exact ⟨_, fun _ => y, continuousOn_const, fun _ => e⟩
    | orbit s x =>
      obtain ⟨k, _, y, rfl, -⟩ := exists_fil x
      refine ⟨-k, fun g => fD p ((epsL ^ (-k : ℤ) : Γ p → (Qp p)ˣ) g) * σDp (cj s g) y, ?_, fun g => ?_⟩
      · simp only [map_mul, ← jσ]
        exact (F ((continuousOnInFiniteExtension_char (H := ⊤) isOpen_univ (char_zpow isChar_eps _)).mono fun _ _ => trivial)).mul
          ((D.cont _).comp (continuous_galois_conj s)).continuousOn
      · simp only [map_mul, σ_tt, sD_d, cyclotomic_conj₂, dD_fD_eq_al, Pi.pow_apply, Units.val_zpow_eq_zpow_val]; ring
    | of h => exact ⟨0, _, F h, by simp [dD_fD_eq_al]⟩
    | add _ _ a b =>
      obtain ⟨⟨k, a⟩, l, b⟩ := And.intro a b
      obtain ⟨y, c, e⟩ := low a (min_le_left k l)
      obtain ⟨y', c', e'⟩ := low b (min_le_right k l)
      exact ⟨min k l, fun g => y g + y' g, by simpa only [map_add] using c.fun_add c', by simp [e, e', mul_add]⟩
    | mul _ _ a b =>
      obtain ⟨⟨k, y, c, e⟩, l, y', c', e'⟩ := And.intro a b
      exact ⟨k + l, fun g => y g * y' g, by simpa only [map_mul] using c.fun_mul c', fun g => by
        simp only [e, e', tt_add, map_mul]; ring⟩
  obtain ⟨y, cy, e⟩ := low q (min_le_left k n)
  obtain ⟨d, hd⟩ := Int.le.dest (min_le_right k n)
  choose! f hf hc using h
  refine ((AddMonoidHomClass.continuous_of_bound eL 1 (by simpa using e3)).comp_continuousOn
    (D.div d (fun g => jD p _ (f g)) S (cy.congr fun g hg => ?_))).congr fun g hg => ?_
  · have : y g = PadicHodge.Z.tD p ^ d * f g := dD_injective (mul_left_cancel₀ (tt_ne (min k n)) (by
      rw [← e, map_mul, map_pow, ← tt_nat, ← mul_assoc, ← tt_add, hd, hf g hg]))
    simp only [this, map_mul, map_pow]
    rw [PadicHodge.Z.tD, PadicHodge.Z.jD_iota_eq_io, PadicHodge.coe_bmaxToDeRham_eq_iota, PadicHodge.W.tD, (ex_t (p := p) PadicHodge.max drs).choose_spec.2.2 _ coef_padicInt₂]
  · rw [Function.comp_apply, ← e1, e2, hc g hg]

end ArtinSoluble.P.DeRhamPeriods₂
