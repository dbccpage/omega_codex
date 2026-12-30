import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.Cochain
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃ Filter

abbrev T : Type := AddCircle (1 : ℚ)

theorem floor_eq {x : ℚ} (h : (x : T) = 0) : (⌊x⌋ : ℚ) = x := by
  obtain ⟨k, rfl⟩ := (AddCircle.coe_eq_zero_iff _).1 h; simp

def unit (n : ℕ) : T := ((1 / n : ℚ) : T)

theorem order_unit {n : ℕ} (hn : 0 < n) : addOrderOf (unit n) = n :=
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  AddCircle.addOrderOf_period_div hn

theorem nsmul_unit (j n : ℕ) : j • unit n = ((j / n : ℚ) : T) := by
  rw [unit, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div]

theorem unit_inj {n i j : ℕ} (hn : 0 < n) : i • unit n = j • unit n ↔ i % n = j % n := by
  rw [nsmul_inj_mod, order_unit hn]

theorem exists_unit {n : ℕ} (hn : 0 < n) {t : T} (h : n • t = 0) : ∃ j < n, j • unit n = t := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  simpa [nsmul_unit] using (AddCircle.nsmul_eq_zero_iff hn).1 h

structure IsChar (H : Subgroup GQ) (χ : GQ → T) : Prop where
  sm : IsContinuousCochain1 χ
  mul : ∀ g ∈ H, ∀ h ∈ H, χ (g * h) = χ g + χ h

def Fix (H : Subgroup GQ) (a : Gm) : Prop := ∀ g ∈ H, g • a = a

variable {H N : Subgroup GQ} {χ : GQ → T} {c : GQ → GQ → Gm} {a b : Gm} {g h σ : GQ} {n : ℕ}

theorem Fix.mono (f : Fix H a) (l : N ≤ H) : Fix N a := fun g hg => f g (l hg)
theorem Fix.sub (f : Fix H a) (f' : Fix H b) : Fix H (a - b) := fun g hg => by rw [smul_sub, f g hg, f' g hg]
theorem Fix.spread (f : Fix H a) : ∀ᶠ W : OpenNormalSubgroup GQ in atBot, Fix (H ⊔ W.toSubgroup) a :=
  spread1 (a.sm.comp (· = a)) f

namespace IsChar
variable (x : IsChar H χ)
include x
theorem mono (l : N ≤ H) : IsChar N χ := ⟨x.sm, fun g hg h hh => x.mul g (l hg) h (l hh)⟩
def hom : H →* Multiplicative T := MonoidHom.mk' (fun g => .ofAdd (χ g)) fun g h => x.mul g g.2 h h.2
theorem one : χ 1 = 0 := x.hom.map_one
theorem inv (hg : g ∈ H) : χ g⁻¹ = -χ g := x.hom.map_inv ⟨g, hg⟩
theorem pow (hg : g ∈ H) (j : ℕ) : χ (g ^ j) = j • χ g := x.hom.map_pow ⟨g, hg⟩ j
def ker : Subgroup GQ where
  carrier := {g | g ∈ H ∧ χ g = 0}
  one_mem' := ⟨H.one_mem, x.one⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by rw [x.mul _ a.1 _ b.1, a.2, b.2, add_zero]⟩
  inv_mem' a := ⟨inv_mem a.1, by rw [x.inv a.1, a.2, neg_zero]⟩
theorem ker_le : x.ker ≤ H := fun _ h => h.1
theorem mem_ker (hg : g ∈ H) (hh : h ∈ H) (e : χ h = χ g) : g⁻¹ * h ∈ x.ker :=
  ⟨mul_mem (inv_mem hg) hh, by rw [x.mul _ (inv_mem hg) _ hh, x.inv hg, e, neg_add_cancel]⟩
theorem conj_ker (g) (hg : g ∈ H) (h) (hh : h ∈ x.ker) : g⁻¹ * (h * g) ∈ x.ker :=
  x.mem_ker hg (mul_mem hh.1 hg) (by rw [x.mul _ hh.1 _ hg, hh.2, zero_add])
theorem le_ker : ∃ W : OpenNormalSubgroup GQ, H ⊓ W.toSubgroup ≤ x.ker :=
  x.sm.imp fun _ h g hg => ⟨hg.1, by simpa [x.one] using h 1 g hg.2⟩
theorem spread : ∀ᶠ W : OpenNormalSubgroup GQ in atBot, IsChar (H ⊔ W.toSubgroup) χ :=
  (spread2 (x.sm.mul.comp₂ (x.sm.fst.comp₂ x.sm.snd (· + ·)) Eq) x.mul).mono fun _ h => ⟨x.sm, h⟩
end IsChar

structure Gen (H : Subgroup GQ) (χ : GQ → T) (n : ℕ) (σ : GQ) : Prop extends IsChar H χ where
  pos : 0 < n
  mem : σ ∈ H
  val : χ σ = unit n
  kill : ∀ g ∈ H, n • χ g = 0

theorem IsChar.exists_gen (x : IsChar H χ) : ∃ n σ, Gen H χ n σ := by
  have : Finite x.hom.range := (x.sm.isLocallyConstant.range_finite.image Multiplicative.ofAdd).subset
    (t := x.hom.range) fun _ ⟨g, e⟩ => ⟨_, ⟨g, rfl⟩, e⟩
  have h0 : 0 < Nat.card x.hom.range := Nat.card_pos
  have hk : ∀ t : x.hom.range, Nat.card x.hom.range • t.1.toAdd = 0 := fun t => congrArg Subtype.val (pow_card_eq_one' (x := t))
  choose j hj e using fun t => exists_unit h0 (hk t)
  obtain ⟨t, ht⟩ := (Function.Injective.bijective_of_nat_card_le (f := fun t => (⟨j t, hj t⟩ : Fin _))
    (fun s t h => Subtype.ext (Multiplicative.toAdd.injective (by rw [← e, ← e, Fin.mk.inj h]))) (by simp)).2
    ⟨1 % _, Nat.mod_lt _ h0⟩
  obtain ⟨σ, hσ⟩ := t.2
  refine ⟨_, σ, x, h0, σ.2, (congrArg Multiplicative.toAdd hσ).trans ?_, fun g hg => hk ⟨_, ⟨g, hg⟩, rfl⟩⟩
  rw [← e, Fin.mk.inj ht, (unit_inj h0).2 (Nat.mod_mod 1 _), one_smul]

def sym (χ : GQ → T) (a : Gm) (g h : GQ) : Gm := ⌊(χ g).out + (χ h).out - (χ (g * h)).out⌋ • a

theorem sym_sub : sym χ (a - b) = sym χ a - sym χ b := by funext g h; exact smul_sub _ _ _

theorem coh_sym (f : Fix H a) {X : GQ → ℚ} (s : IsContinuousCochain1 X) (e : ∀ g ∈ H, (X g : T) = χ g)
    (hc : ∀ g ∈ H, ∀ h ∈ H, ∃ k : ℤ, k = X g + X h - X (g * h) ∧ c g h = k • a) : Coh H c (sym χ a) := by
  refine ⟨_, s.comp fun x => ⌊x - (x : T).out⌋ • a, fun g hg h hh => ?_⟩
  obtain ⟨k, hk, ec⟩ := hc g hg h hh
  simp only [Pi.sub_apply, ec, sym, d1, map_zsmul, ← e g hg, ← e h hh, ← e _ (mul_mem hg hh)]
  rw [act_apply, f g hg, ← sub_smul, ← sub_smul, ← add_smul]
  congr 1
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [floor_eq (by simpa using (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := X g + X h - X (g * h))).2 ⟨k, by simpa⟩),
    floor_eq (by simp), floor_eq (by simp), floor_eq (by simp), hk]
  ring

theorem sym_nsmul (x : IsChar H χ) (f : Fix H a) (j : ℕ) {ψ : GQ → T} (e : ∀ g ∈ H, j • χ g = ψ g) :
    Coh H (sym χ (j • a)) (sym ψ a) := by
  refine coh_sym f (x.sm.comp fun t => j • t.out) (fun g hg => by rw [AddCircle.coe_nsmul, ← e g hg]; simp)
    fun g hg h hh => ⟨⌊(χ g).out + (χ h).out - (χ (g * h)).out⌋ * j, ?_, by simp [sym, mul_smul]⟩
  rw [Int.cast_mul, floor_eq (by simp [x.mul g hg h hh])]; simp; ring

theorem coh_carry (f : Fix H a) (hn : 0 < n) {i : GQ → ℕ} (s : IsContinuousCochain1 i) (e : ∀ g ∈ H, i g • unit n = χ g)
    (hm : ∀ g ∈ H, ∀ h ∈ H, i (g * h) = (i g + i h) % n) : Coh H (fun g h => ((i g + i h) / n) • a) (sym χ a) := by
  refine coh_sym f (s.comp fun j => (j / n : ℚ)) (fun g hg => by rw [← e g hg, nsmul_unit])
    fun g hg h hh => ⟨((i g + i h) / n : ℕ), ?_, (natCast_zsmul _ _).symm⟩
  rw [Int.cast_natCast, hm g hg h hh, ← add_div, ← sub_div, eq_div_iff (by positivity), eq_sub_iff_add_eq]
  exact_mod_cast Nat.div_add_mod' _ _

theorem Gen.index (x : Gen H χ n σ) : ∃ i : GQ → ℕ, IsContinuousCochain1 i ∧ (∀ g ∈ H, i g • unit n = χ g) ∧
    (∀ g ∈ H, ∀ h ∈ H, i (g * h) = (i g + i h) % n) ∧ ∀ g ∈ H, ∀ j : ℕ, χ g = j • unit n → i g = j % n := by
  choose! i hi e using fun t : T => exists_unit x.pos (t := t)
  replace e := fun g hg => e _ (x.kill g hg)
  have key : ∀ g ∈ H, ∀ j : ℕ, χ g = j • unit n → i (χ g) = j % n := fun g hg j h => by
    rw [← (unit_inj x.pos).1 ((e g hg).trans h), Nat.mod_eq_of_lt (hi _ (x.kill g hg))]
  exact ⟨_, x.sm.comp i, e, fun g hg h hh => key _ (mul_mem hg hh) _ (by rw [add_smul, e g hg, e h hh, x.mul g hg h hh]), key⟩

theorem Gen.coh_of_seq (x : Gen H χ n σ) (f : Fix H a) (U : ℕ → Gm) (hU : ∀ j, U (n + j) = a + U j)
    (hc : ∀ g ∈ H, ∀ h ∈ H, ∀ j l : ℕ, j • unit n = χ g → l • unit n = χ h → c g h = U (j + l) - (U j + g • U l)) :
    Coh H c (sym χ a) := by
  obtain ⟨i, s, e, hm, -⟩ := x.index
  refine Coh.trans ⟨_, s.comp (-U ·), fun g hg h hh => ?_⟩ (coh_carry f x.pos s e hm)
  have : ∀ q r, U (n * q + r) = q • a + U r := fun q r => by
    induction q with
    | zero => simp
    | succ q ih => rw [succ_nsmul', add_assoc a, ← ih, ← hU]; congr 1; ring
  have := this ((i g + i h) / n) ((i g + i h) % n)
  rw [Nat.div_add_mod] at this
  simp only [Pi.sub_apply, hc g hg h hh _ _ (e g hg) (e h hh), d1, hm g hg h hh, this, act_apply, smul_neg]; abel

theorem Gen.shift (x : Gen H χ n σ) (hg : g ∈ H) {j : ℕ} (e : j • unit n = χ g) (l : ℕ) :
    (σ ^ (j + l))⁻¹ * (g * σ ^ l) ∈ x.ker := x.mem_ker (pow_mem x.mem _) (mul_mem hg (pow_mem x.mem _)) <| by
  rw [x.mul _ hg _ (pow_mem x.mem _), x.pow x.mem, x.pow x.mem, x.val, add_smul, e]

theorem Gen.top (x : Gen H χ n σ) : n • unit n = χ 1 := by rw [← x.val, x.kill _ x.mem, x.one]

theorem IsChar.exists_sym (x : IsChar H χ) (z : Z2 act H c) (b : IsContinuousCoboundary2 act x.ker c) : ∃ a, Fix H a ∧ Coh H c (sym χ a) := by
  obtain ⟨W, hW⟩ := x.le_ker
  obtain ⟨e, z, he, h0, h1⟩ := inflate z x.ker_le x.conj_ker hW b
  obtain ⟨n, σ, y⟩ := x.exists_gen
  have hσ := fun l => pow_mem y.mem l
  obtain ⟨U, key⟩ : ∃ U : ℕ → Gm, ∀ g ∈ H, ∀ j : ℕ, j • unit n = χ g → ∀ l, e g (σ ^ l) = U (j + l) - (U j + g • U l) := by
    refine ⟨fun j => ∑ l ∈ Finset.range j, e (σ ^ l) σ, fun g hg j ej l => ?_⟩
    induction l with
    | zero => simpa using h0 g hg 1 (one_mem _)
    | succ l ih =>
      have hk := y.shift hg ej l
      have := cyc z (hσ (j + l)) hk.1 y.mem
      rw [h1 _ y.mem _ hk, h0 _ (hσ _) _ hk, congr_right z x.ker_le h0 (hσ _) y.mem (x.conj_ker _ y.mem _ hk),
        smul_zero, zero_add, add_zero, mul_inv_cancel_left] at this
      rw [pow_succ, eq_sub_of_add_eq' (cyc z hg (hσ l) y.mem), ih, ← this]
      simp only [← add_assoc, Finset.sum_range_succ, smul_add]; abel
  have hU : ∀ j, U (n + j) = U n + U j := fun j => by
    simpa [h1 _ (hσ j) 1 (one_mem _), sub_eq_zero] using (key 1 H.one_mem n y.top j).symm
  have key' : ∀ g ∈ H, ∀ h ∈ H, ∀ j l : ℕ, j • unit n = χ g → l • unit n = χ h → e g h = U (j + l) - (U j + g • U l) :=
    fun g hg h hh j l ej el =>
      (congr_right z x.ker_le h0 hg (hσ l) (by simpa using y.shift hh el 0)).trans (key g hg j ej l)
  have f : Fix H (U n) := fun g hg => by
    obtain ⟨j, -, ej⟩ := exists_unit y.pos (y.kill g hg)
    have := key' g hg 1 H.one_mem j n ej y.top
    rwa [h0 g hg 1 (one_mem _), add_comm j, hU, eq_comm, sub_eq_zero, add_comm, add_right_inj, eq_comm] at this
  exact ⟨_, f, he.trans (y.coh_of_seq f U hU key')⟩

def IsNorm (H : Subgroup GQ) (χ : GQ → T) (n : ℕ) (σ : GQ) (a : Gm) : Prop :=
  ∃ b : Gm, (∀ g ∈ H, χ g = 0 → g • b = b) ∧ ∑ j ∈ Finset.range n, σ ^ j • b = a

theorem Gen.bd_iff (x : Gen H χ n σ) (f : Fix H a) : IsContinuousCoboundary2 act H (sym χ a) ↔ IsNorm H χ n σ a := by
  constructor
  · intro hb
    obtain ⟨i, s, e, hm, hi⟩ := x.index
    obtain ⟨u, hu, eu⟩ := (coh_carry f x.pos s e hm).bd hb
    have i0 : ∀ g ∈ x.ker, i g = 0 := fun g hg => by simpa using hi g hg.1 0 (by simpa using hg.2)
    have i1 : ∀ g ∈ H, i g / n = 0 := fun g hg => by rw [hi g hg _ (e g hg).symm]; simp
    replace eu : ∀ g ∈ H, ∀ h ∈ H, u (g * h) = g • u h + u g - ((i g + i h) / n) • a := fun g hg h hh => by
      simp only [eu g hg h hh, d1, act_apply]; abel
    obtain ⟨v, v0, ev⟩ : ∃ v : GQ → Gm, (∀ g ∈ x.ker, v g = 0) ∧
        ∀ g ∈ H, ∀ h ∈ H, v (g * h) = g • v h + v g - ((i g + i h) / n) • a := by
      obtain ⟨m, hm⟩ := hilbert90 (H := x.ker) hu fun g hg h hh => by simp [eu g hg.1 h hh.1, i0 g hg, i0 h hh]
      exact ⟨fun g => u g - (g • m - m), fun g hg => sub_eq_zero.2 (hm g hg), fun g hg h hh => by
        simp only [eu g hg h hh, smul_sub, mul_smul]; abel⟩
    refine ⟨v σ + (1 / n) • a, fun g hg h0 => ?_, ?_⟩
    · have hk := x.conj_ker σ x.mem g ⟨hg, h0⟩
      rw [smul_add, smul_comm g (1 / n), f g hg]
      simpa [ev g hg σ x.mem, v0 _ hk, i0 _ hk, v0 g ⟨hg, h0⟩, i0 g ⟨hg, h0⟩] using ev σ x.mem _ hk.1
    have : ∀ j, ∑ l ∈ Finset.range j, σ ^ l • (v σ + (1 / n) • a) = v (σ ^ j) + (j / n) • a := fun j => by
      induction j with
      | zero => simp [v0 1 (one_mem _)]
      | succ j ih =>
        have hj := pow_mem x.mem j
        have : (j + 1) / n = j / n + 1 / n + (j % n + 1 % n) / n := by
          rw [← Nat.mul_add_div x.pos, mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
        rw [Finset.sum_range_succ, ih, pow_succ, ev _ hj _ x.mem, hi _ hj j (by rw [x.pow x.mem, x.val]),
          hi _ x.mem 1 (by simp [x.val]), smul_add, smul_comm _ (1 / n), f _ hj, this, add_smul, add_smul]
        abel
    rw [this, v0 _ ⟨pow_mem x.mem n, by rw [x.pow x.mem, x.kill _ x.mem]⟩, Nat.div_self x.pos]; simp
  · rintro ⟨b, hb, e⟩
    let U := fun j => ∑ l ∈ Finset.range j, σ ^ l • b
    have key : ∀ g ∈ H, ∀ j : ℕ, j • unit n = χ g → ∀ l, U (j + l) = U j + g • U l := fun g hg j ej l => by
      simp only [U, Finset.sum_range_add, Finset.smul_sum, add_right_inj]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := hb _ (x.shift hg ej l).1 (x.shift hg ej l).2
      rwa [mul_smul, inv_smul_eq_iff, mul_smul, eq_comm] at this
    exact (x.coh_of_seq (c := 0) f U (fun j => by rw [key 1 H.one_mem n x.top, one_smul, ← e])
      fun g hg h _ j l ej _ => by simp [key g hg j ej]).symm.bd .zero

def Cx (U : Subgroup GQ) : Prop := ∀ g : GQ, g * Qb.conj * g⁻¹ ∉ U

theorem Cx.mono (h : Cx H) (l : N ≤ H) : Cx N := fun g hg => h g (l hg)

structure Ok (U : Subgroup GQ) (χ : GQ → T) (a : Gm) : Prop where
  isOpen : IsOpen (U : Set GQ)
  char : IsChar U χ
  fix : Fix U a

theorem Ok.mono (o : Ok H χ a) (hN : IsOpen (N : Set GQ)) (l : N ≤ H) : Ok N χ a := ⟨hN, o.char.mono l, o.fix.mono l⟩

structure Symbols where
  s : Subgroup GQ → QPlace → (GQ → T) → Gm → T
  sub {U χ a b} : Ok U χ a → Fix U b → ∀ v, s U v χ (a - b) = s U v χ a - s U v χ b
  nsmul {U χ a} : Ok U χ a → ∀ v (j : ℕ), s U v (j • χ) a = s U v χ (j • a)
  res {U χ a} {U' : Subgroup GQ} : Ok U χ a → IsOpen (U' : Set GQ) → U' ≤ U → ∀ v,
    s U' v χ a = U'.relIndex (v.D ⊓ U) • s U v χ a
  smul {U χ a} : Ok U χ a → ∀ g ∈ U, ∀ v, s U (g • v) χ a = s U v χ a
  finite {U χ a} : Ok U χ a → ∃ n, ∀ v : QPlace, n < v.char → s U v χ a = 0
  sum {U χ a} : Ok U χ a → Cx U → ∀ {ι : Type} [Fintype ι] (v : ι → QPlace), (∀ i j, ∀ g ∈ U, g • v i = v j → i = j) →
    (∀ w, (∀ i, ∀ g ∈ U, g • v i ≠ w) → s U w χ a = 0) → ∑ i, s U (v i) χ a = 0
  range {U : Subgroup GQ} {χ} : IsOpen (U : Set GQ) → IsChar U χ → ∀ v t,
    (∃ a, Fix U a ∧ s U v χ a = t) ↔ ∃ g ∈ v.D ⊓ U, χ g = t
  hasse {U χ a n σ} : Ok U χ a → Cx U → Gen U χ n σ → (∀ v, s U v χ a = 0) → IsNorm U χ n σ a
  norm {U χ a n σ} {v : QPlace} : Ok U χ a → Gen (v.D ⊓ U) χ n σ →
    (IsNorm U χ n σ a → s U v χ a = 0) ∧ (s U v χ a = 0 → IsNorm (v.D ⊓ U) χ n σ a)
  frob {χ : GQ → T} {a : Gm} {v : QPlace} : Ok ⊤ χ a → a.val = v.char → (∀ g ∈ v.I, χ g = 0) → ∀ φ, v.IsFrob φ → s ⊤ v χ a = χ φ⁻¹

end ArtinSoluble.Brauer
