import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.Kummer
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Brauer
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {U : Subgroup GQ} {c c' : GQ → GQ → A}
  {v : QPlace} {x x' : A} (S : Symbols) (Y : Tower p)

def InvIs (U : Subgroup GQ) (v : QPlace) (c : GQ → GQ → A) (x : A) : Prop := ∀ f, HasInv S Y v (v.D ⊓ U) (push f c) (f x)

def inv (U : Subgroup GQ) (v : QPlace) : InvMap GQ := fun _ _ c => Classical.epsilon (InvIs S Y U v c)

section
variable {S Y}
theorem InvIs.eq (h : InvIs S Y U v c x) : inv S Y U v A c = x :=
  ext_char fun f => (Classical.epsilon_spec (p := InvIs S Y U v c) ⟨x, h⟩ f).unique (h f)

theorem InvIs.map (h : InvIs S Y U v c x) (j : A →+ A') : InvIs S Y U v (fun g h => j (c g h)) (j x) := fun f => h (f.comp j)

theorem InvIs.zero (hU : IsOpen (U : Set GQ)) : InvIs S Y U v 0 (0 : A) := fun f => by
  unfold push; simp only [Pi.zero_apply, map_zero]; exact hasInv_zero S Y hU

theorem InvIs.add (h : InvIs S Y U v c x) (h' : InvIs S Y U v c' x') : InvIs S Y U v (c + c') (x + x') := fun f => by
  unfold push; simp only [Pi.add_apply, map_add]; exact (h f).add (h' f)

theorem InvIs.of_frac {n : ℕ} [NeZero n] {c} {x : ZMod n} (h : HasInv S Y v (v.D ⊓ U) (push (frac n) c) (frac n x)) :
    InvIs S Y U v c x := fun f => by
  obtain ⟨j, -, e⟩ := exists_unit (NeZero.pos n) (t := f 1) (by rw [← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero])
  have : ∀ y, f y = j • frac n y := ZMod.natCast_zmod_surjective.forall.2 fun i => by
    rw [frac_nat, smul_comm, e, ← map_nsmul, nsmul_one]
  unfold push; simp only [this, map_nsmul]; exact h.nsmul j
end

theorem invIs (hU : IsOpen (U : Set GQ)) (t : IsTorsionKilledByPow p A) (z : Z2 (tw (ratCyclotomicCharacter p) A) (v.D ⊓ U) c) :
    InvIs S Y U v c (inv S Y U v A c) := by
  refine Classical.epsilon_spec (z2_induction t (fun c => ∃ x, InvIs S Y U v c x) ⟨0, .zero hU⟩
    (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) z fun n _ tn j e z _ => ?_)
  obtain ⟨s, h⟩ := exists_hasInv S Y hU (z2_push tn (frac n) z) (kill_push tn.choose_spec _ _)
  obtain ⟨i, -, rfl⟩ := exists_unit (NeZero.pos n) ((h.nsmul n).eq_zero.2 (by rw [kill_push (by simp)]; exact .zero))
  exact ⟨j i, .map (.of_frac (by rwa [frac_nat])) j⟩

theorem isInv (hU : IsOpen (U : Set GQ)) (v : QPlace) : IsInv (ratCyclotomicCharacter p) (v.D ⊓ U) (inv S Y U v) where
  map t _ f _ z := ((invIs S Y hU t z).map f).eq
  eq_zero t _ z := by
    simp only [bd_iff_push t z, ← (invIs S Y hU t z _).eq_zero]
    exact ⟨fun h => by simp [h], fun h => ext_char (by simpa using h)⟩
  surj := by
    rintro A _ ⟨n, hn⟩ x
    obtain ⟨c, z, h, hk⟩ := hasInv_surj S Y hU v (kill_unit (p ^ n))
    choose! l hl using exists_log (p ^ n)
    replace hl := fun g hg h hh => hl _ (hk g hg h hh)
    have z' : Z2 (tw (ratCyclotomicCharacter p) _) (v.D ⊓ U) fun g h => l (c g h) := ⟨z.sm.comp l, fun g hg h hh k hk => ex_frac_inj (by
      simp only [d2, map_sub, map_add, map_zero, ex_tw (.zmod n), hl h hh k hk, hl g hg h hh, hl _ (mul_mem hg hh) k hk,
        hl g hg _ (mul_mem hh hk)]
      exact z.cyc g hg h hh k hk)⟩
    have : InvIs S Y U v (fun g h => l (c g h)) (1 : ℕ) := .of_frac (by
      rw [frac_nat, one_smul]; exact h.coh (IsContinuousCoboundary2.zero.congr fun g hg h hh => sub_eq_zero.2 (hl g hg h hh)))
    exact ⟨_, z'.map (ofOrder _ x (hn x)) fun _ _ => map_pmul (.zmod n) ⟨n, hn⟩ _ _, by rw [(this.map _).eq, ofOrder_nat, one_smul]⟩

theorem global (hU : IsOpen (U : Set GQ)) (cx : Cx U) (t : IsTorsionKilledByPow p A) (z : Z2 (tw (ratCyclotomicCharacter p) A) U c) (f : A →+ T) :
    ∃ χ a, Ok U χ a ∧ Coh U (push f c) (sym χ a) ∧ ∀ v, f (inv S Y U v A c) = S.s U v χ a := by
  obtain ⟨m, a, fa, e⟩ := Y.exists_sym S hU cx le_rfl (U.isClosed_of_isOpen hU) (z2_push t f z) (kill_push t.choose_spec _ _)
  have o : Ok U (Y.χ m) a := ⟨hU, Y.char _ _, fa⟩
  exact ⟨_, a, o, e, fun v => (invIs S Y hU t (z.mono inf_le_right) f).unique ⟨U, m, a, o, rfl, IsContinuousCoboundary2.mono e inf_le_right, rfl⟩⟩

theorem isBrauer : IsBrauer p (inv S Y) where
  loc _ := isInv S Y
  res hU l v _ _ t _ z := InvIs.eq fun f => by
    have := (invIs S Y (Subgroup.isOpen_mono l hU) t z f).res hU
    rwa [inf_assoc, inf_of_le_right l, ← map_nsmul] at this
  tame v hv n χ z hI φ hφ := InvIs.eq <| .of_frac <| by
    have hm : ∀ g ∈ v.D, ∀ h ∈ v.D, χ (g * h) = χ g + χ h := z.cyc
    obtain ⟨y, ey⟩ : ∃ y : Gm, y.val = Qb.root p v.char n := ⟨.mk _ (Qb.root_ne_zero v.char_prime.ne_zero n), rfl⟩
    have ha : (p ^ n • y).val = v.char := by rw [Gm.val_nsmul, ey, Qb.root_pow]
    have h := (hasInv_unr (k := n) (χ := fun g => frac _ (χ g)) S Y hv ⟨z.sm.comp _, fun g hg h hh => by rw [hm g hg h hh, map_add]⟩
      (fun g hg => by rw [hI g hg, map_zero]) hφ (by rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]) ha).coh
      (coh_carry (fun g _ => Gm.ext (by rw [Gm.val_smul, ha, map_natCast])) (NeZero.pos (p ^ n)) (z.sm.comp ZMod.val)
        (fun g _ => by rw [← frac_nat, ZMod.natCast_zmod_val]) fun g hg h hh => by rw [hm g hg h hh, ZMod.val_add])
    have := (h.sub h).sub h
    rw [sub_self, sub_self, zero_sub, zero_sub, neg_neg] at this
    rw [inf_top_eq]
    refine this.coh ⟨_, z.sm.comp (·.val • y), fun g hg h hh => ?_⟩
    have e1 : act g y = ex (frac _ (PadicInt.toZModPow n (Qb.kummer p v.char g))) + y :=
      Gm.ext (by rw [act_apply, Gm.val_smul, Gm.val_add, ex_frac, ey, Qb.kummer_spec])
    have e2 := congrArg (· • y) (Nat.div_add_mod' ((χ g).val + (χ h).val) (p ^ n))
    have e3 : ∀ s : ZMod (p ^ n), s * χ h = (χ h).val • s := fun s => by simp [mul_comm]
    simp only [add_smul, mul_smul] at e2
    simp only [Pi.sub_apply, Pi.neg_apply, push, d1, e3, map_nsmul, e1, smul_add, hm g hg h hh, ZMod.val_add, eq_sub_of_add_eq e2]
    abel
  smul hU cx _ _ t _ z g hg v := ext_char fun f => by
    obtain ⟨χ, a, o, -, e⟩ := global S Y hU cx t z f
    rw [e, e, S.smul o g hg]
  finite {U} hU cx A _ t _ z := by
    refine (z2_induction t (fun c => ∃ n, ∀ v : QPlace, n < v.char → InvIs S Y U v c 0) ⟨0, fun _ _ => .zero hU⟩
      (fun _ _ ⟨n, a⟩ ⟨m, b⟩ => ⟨n + m, fun v hv => by simpa using (a v (by omega)).add (b v (by omega))⟩) z
      fun n _ tn j e z _ => ?_).imp fun n h v hv => (h v hv).eq
    obtain ⟨χ, a, o, -, h⟩ := global S Y hU cx tn z (frac n)
    refine (S.finite o).imp fun m hm v hv => ?_
    have := (invIs (v := v) S Y hU tn (z.mono inf_le_right)).map j
    rwa [(map_eq_zero_iff _ (frac_inj n)).1 ((h v).trans (hm v hv)), map_zero] at this
  sum hU cx _ _ t _ z _ _ v inj h0 := ext_char fun f => by
    obtain ⟨χ, a, o, -, e⟩ := global S Y hU cx t z f
    simp only [map_sum, map_zero, e]
    exact S.sum o cx v inj fun w hw => by rw [← e, h0 w hw, map_zero]
  hasse hU cx _ _ t _ z h0 := (bd_iff_push t z).2 fun f => by
    obtain ⟨χ, a, o, h, e⟩ := global S Y hU cx t z f
    obtain ⟨n, σ, y⟩ := o.char.exists_gen
    exact h.bd ((y.bd_iff o.fix).2 (S.hasse o cx y fun v => by rw [← e, h0, map_zero]))

end ArtinSoluble.Brauer
