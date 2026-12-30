import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.CyclotomicTower
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃ Filter
variable {p : ℕ} [Fact p.Prime] {H U U' : Subgroup GQ} {c c' : GQ → GQ → Gm} {a : Gm} {χ : GQ → T} {k : ℕ} {v : QPlace}
  {t t' : T} (S : Symbols) (Y : Tower p)

theorem z2_sym (x : IsChar H χ) (f : Fix H a) : Z2 act H (sym χ a) := by
  refine ⟨(x.sm.fst.comp₂ x.sm.snd (·.out + ·.out)).comp₂ x.sm.mul (fun s t => ⌊s - t.out⌋ • a), fun g hg h hh k hk => ?_⟩
  have e := fun g (hg : g ∈ H) h (hh : h ∈ H) => floor_eq (x := (χ g).out + (χ h).out - (χ (g * h)).out) (by simp [x.mul g hg h hh])
  simp only [d2, sym, map_zsmul]
  rw [act_apply, f g hg, ← sub_smul, ← add_smul, ← sub_smul]
  refine smul_eq_zero_of_left (Int.cast_injective (α := ℚ) ?_) _
  push_cast
  rw [e h hh k hk, e g hg h hh, e _ (mul_mem hg hh) k hk, e g hg _ (mul_mem hh hk), mul_assoc]; ring

theorem Symbols.shrink (o : Ok U χ a) (hU : IsOpen (U' : Set GQ)) (l : U' ≤ U) (h : v.D ⊓ U ≤ U') :
    S.s U' v χ a = S.s U v χ a := by rw [S.res o hU l, Subgroup.relIndex_eq_one.2 h, one_smul]

theorem Symbols.eq_zero (o : Ok U χ a) : S.s U v χ a = 0 ↔ IsContinuousCoboundary2 act (v.D ⊓ U) (sym χ a) := by
  obtain ⟨n, σ, y⟩ := (o.char.mono (N := v.D ⊓ U) inf_le_right).exists_gen
  rw [y.bd_iff (o.fix.mono inf_le_right)]
  refine ⟨(S.norm o y).2, fun ⟨b, hb, e⟩ => ?_⟩
  obtain ⟨W, l, h⟩ := ((spread_le (H := v.D ⊓ U) o.isOpen inf_le_right).and
    (spread1 (o.char.sm.comp₂ b.sm (· = 0 → · = b)) hb)).exists
  rw [← S.shrink o (isOpen_sup _ W) l le_sup_left]
  refine (S.norm (o.mono (isOpen_sup _ W) l) ?_).1 ⟨b, h, e⟩
  rwa [le_antisymm (inf_le_inf_left v.D l) (le_inf inf_le_left le_sup_left)]

def HasInv (v : QPlace) (H : Subgroup GQ) (c : GQ → GQ → Gm) (t : T) : Prop :=
  ∃ U m a, Ok U (Y.χ m) a ∧ v.D ⊓ U = H ∧ Coh H c (sym (Y.χ m) a) ∧ S.s U v (Y.χ m) a = t

theorem Ok.nsmul (o : Ok U χ a) (j : ℕ) : Ok U χ (j • a) := ⟨o.isOpen, o.char, fun g hg => by rw [smul_comm, o.fix g hg]⟩

theorem hasInv_sym {m} (o : Ok U (Y.χ m) a) : HasInv S Y v (v.D ⊓ U) (sym (Y.χ m) a) (S.s U v (Y.χ m) a) :=
  ⟨U, m, a, o, rfl, by rw [Coh, sub_self]; exact .zero, rfl⟩

theorem exists_hasInv (hU : IsOpen (U : Set GQ)) (z : Z2 act (v.D ⊓ U) c) (hk : p ^ k • c = 0) :
    ∃ t, HasInv S Y v (v.D ⊓ U) c t := by
  obtain ⟨U₀, h0, cx, l⟩ := exists_open_complex_decomposition_le v
  obtain ⟨m, a, f, e⟩ := Y.exists_sym (H := v.D ⊓ U) S h0 cx (inf_le_left.trans l) (v.isClosed_D.inter (U.isClosed_of_isOpen hU)) z hk
  obtain ⟨W, l, f⟩ := ((spread_le (H := v.D ⊓ U) hU inf_le_right).and f.spread).exists
  exact ⟨_, _, m, a, ⟨isOpen_sup _ W, Y.char _ m, f⟩, le_antisymm (inf_le_inf_left v.D l) (le_inf inf_le_left le_sup_left), e, rfl⟩

namespace HasInv
variable {S Y} (h : HasInv S Y v H c t)
include h

theorem coh (e : Coh H c' c) : HasInv S Y v H c' t := let ⟨U, m, a, o, x, y, z⟩ := h; ⟨U, m, a, o, x, e.trans y, z⟩

theorem eq_zero : t = 0 ↔ IsContinuousCoboundary2 act H c := by
  obtain ⟨U, m, a, o, rfl, e, rfl⟩ := h
  exact (S.eq_zero o).trans ⟨e.bd, e.symm.bd⟩

theorem raise : ∀ᶠ m in atTop, ∃ U a, Ok U (Y.χ m) a ∧ v.D ⊓ U = H ∧ Coh H c (sym (Y.χ m) a) ∧ S.s U v (Y.χ m) a = t := by
  obtain ⟨U, m, a, o, rfl, e, rfl⟩ := h
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have o' : Ok U (Y.χ (m + k)) a := ⟨o.isOpen, Y.char _ _, o.fix⟩
  refine ⟨U, _, o'.nsmul (p ^ k), rfl, e.trans (sym_nsmul (Y.char _ _) (o.fix.mono inf_le_right) _ fun g _ => Y.add m k g).symm, ?_⟩
  rw [← S.nsmul o', show p ^ k • Y.χ (m + k) = _ from funext (Y.add m k)]

theorem sub (h' : HasInv S Y v H c' t') : HasInv S Y v H (c - c') (t - t') := by
  obtain ⟨m, ⟨U, a, o, d, e, rfl⟩, U', a', o', d', e', rfl⟩ := (h.raise.and h'.raise).exists
  have op : IsOpen ((U ⊓ U' : Subgroup GQ) : Set GQ) := o.isOpen.inter o'.isOpen
  have dd : v.D ⊓ (U ⊓ U') = H := by rw [inf_inf_distrib_left, d, d', inf_idem]
  refine ⟨_, m, a - a', ⟨op, Y.char _ _, (o.fix.mono inf_le_left).sub (o'.fix.mono inf_le_right)⟩, dd, ?_, ?_⟩
  · rw [Coh, sym_sub, sub_sub_sub_comm]; exact IsContinuousCoboundary2.sub e e'
  · rw [S.sub (o.mono op inf_le_left) (o'.fix.mono inf_le_right), S.shrink o op inf_le_left ((d.trans dd.symm).trans_le inf_le_right),
      S.shrink o' op inf_le_right ((d'.trans dd.symm).trans_le inf_le_right)]

theorem unique (h' : HasInv S Y v H c t') : t = t' := sub_eq_zero.1 ((h.sub h').eq_zero.2 (by rw [sub_self]; exact .zero))

theorem add (h' : HasInv S Y v H c' t') : HasInv S Y v H (c + c') (t + t') := by simpa using h.sub ((h.sub h).sub h')

theorem nsmul (n : ℕ) : HasInv S Y v H (n • c) (n • t) := by
  induction n with
  | zero => simpa using h.sub h
  | succ n ih => simpa only [succ_nsmul] using ih.add h

theorem res (hU : IsOpen (U' : Set GQ)) : HasInv S Y v (H ⊓ U') c (U'.relIndex H • t) := by
  obtain ⟨U, m, a, o, rfl, e, rfl⟩ := h
  have op : IsOpen ((U ⊓ U' : Subgroup GQ) : Set GQ) := o.isOpen.inter hU
  refine ⟨_, m, a, o.mono op inf_le_left, (inf_assoc ..).symm, IsContinuousCoboundary2.mono e inf_le_left, ?_⟩
  rw [S.res o op inf_le_left, Subgroup.relIndex, Subgroup.relIndex]
  congr 2; ext g; exact and_iff_right g.2.2

end HasInv

theorem hasInv_zero (hU : IsOpen (U : Set GQ)) : HasInv S Y v (v.D ⊓ U) 0 0 := by
  simpa using (hasInv_sym (v := v) (a := 0) S Y ⟨hU, Y.char _ 0, fun _ _ => smul_zero _⟩).nsmul 0

theorem hasInv_surj (hU : IsOpen (U : Set GQ)) (v : QPlace) (ht : p ^ k • t = 0) :
    ∃ c, Z2 act (v.D ⊓ U) c ∧ HasInv S Y v (v.D ⊓ U) c t ∧ ∀ g ∈ v.D ⊓ U, ∀ h ∈ v.D ⊓ U, p ^ k • c g h = 0 := by
  obtain ⟨m, hm⟩ := (Y.big hU k v.char).exists
  obtain ⟨a, f, rfl⟩ := (S.range hU (Y.char _ m) v t).2 (hm v rfl t ht)
  have h := hasInv_sym (v := v) S Y ⟨hU, Y.char _ m, f⟩
  obtain ⟨u, hu, e⟩ := (h.nsmul _).eq_zero.1 ht
  choose r hr using Gm.exists_div (NeZero.pos (p ^ k))
  refine ⟨_, (z2_sym (Y.char _ m) (f.mono inf_le_right)).sub (z2_d (hu.comp r)), h.coh (coh_sub (hu.comp r)).symm, fun g hg h hh => ?_⟩
  simp only [Pi.sub_apply, d1, smul_sub, smul_add, ← map_nsmul, hr]
  exact sub_eq_zero.2 (e g hg h hh)

theorem hasInv_unr (hv : v.char ≠ p) (x : IsChar v.D χ) (hI : ∀ g ∈ v.I, χ g = 0) {φ} (hφ : v.IsFrob φ) (hk : p ^ k • χ φ = 0)
    (ha : a.val = v.char) : HasInv S Y v v.D (sym χ a) (-χ φ) := by
  obtain ⟨m, hm⟩ := (Y.big (U := ⊤) isOpen_univ k v.char).exists
  have y := Y.char v.D m
  obtain ⟨W, f, f'⟩ := (x.sm.ev.and y.sm.ev).exists
  have gen : ∀ g ∈ v.D, ∃ j : ℕ, χ g = j • χ φ ∧ Y.χ m g = j • Y.χ m φ := fun g hg => by
    obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen hg
    use j
    rw [f.eq (b := φ ^ j * i) e, f'.eq (b := φ ^ j * i) e, x.mul _ (pow_mem hφ.mem_D j) _ (v.I_le_D hi),
      y.mul _ (pow_mem hφ.mem_D j) _ (v.I_le_D hi), hI i hi, Y.unr v hv m i hi, x.pow hφ.mem_D, y.pow hφ.mem_D]
    simp
  obtain ⟨d, hd, e⟩ := hm v rfl _ hk
  obtain ⟨j, -, hj⟩ := gen d hd.1
  have o : Ok ⊤ (Y.χ m) a := ⟨isOpen_univ, Y.char _ _, fun g _ => by ext; simp [ha]⟩
  have := (hasInv_sym (v := v) S Y o).nsmul j
  rw [S.frob o ha (Y.unr v hv m) φ hφ, y.inv hφ.mem_D, smul_neg, ← hj, e, inf_top_eq,
    show j • sym (Y.χ m) a = sym (Y.χ m) (j • a) from funext₂ fun _ _ => smul_comm j _ a] at this
  refine this.coh (sym_nsmul y (o.fix.mono le_top) j fun g hg => ?_).symm
  obtain ⟨i, h1, h2⟩ := gen g hg
  rw [h1, h2, smul_comm, ← hj, e]

end ArtinSoluble.Brauer
