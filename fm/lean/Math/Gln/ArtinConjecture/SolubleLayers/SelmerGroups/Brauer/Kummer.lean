import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Brauer.CyclotomicTower
noncomputable section
namespace ArtinSoluble.Brauer
open PoitouTate₃ Function

theorem exists_exp : ∃ e : T →+ Gm, Injective e ∧ ∀ n [NeZero n], (e (unit n)).val = Qb.zeta n := by
  have : ∀ q : ℚ, ∃ a : Gm, Qb.toC a.val = Complex.exp (q * (2 * Real.pi * Complex.I)) := fun q => by
    have : NeZero q.den := ⟨q.den_nz⟩
    refine ⟨.mk (Qb.zeta q.den ^ q.num) (zpow_ne_zero _ ((Qb.zeta_prim _).ne_zero q.den_nz)), ?_⟩
    rw [Gm.val_mk, map_zpow₀, Qb.toComplex_zeta, ← Complex.exp_int_mul, Rat.cast_def]; congr 1; ring
  choose f hf using this
  let F : ℚ →+ Gm := .mk' f fun a b => Gm.ext (Qb.toC.injective (by simp [hf, add_mul, Complex.exp_add]))
  have hk : AddSubgroup.zmultiples 1 = F.ker := by
    ext q
    rw [AddMonoidHom.mem_ker, Gm.ext_iff, ← Qb.toC.injective.eq_iff, show F q = f q from rfl, hf, Gm.val_zero, map_one, Complex.exp_eq_one_iff]
    refine exists_congr fun n => ?_
    rw [mul_left_inj' Complex.two_pi_I_ne_zero, eq_comm]
    simp only [zsmul_one]; norm_cast
  refine ⟨QuotientAddGroup.lift _ F hk.le, (QuotientAddGroup.injective_lift_iff _ _ _).2 hk, fun n _ => Qb.toC.injective ((hf _).trans ?_)⟩
  rw [Qb.toComplex_zeta]; congr 1; push_cast; ring

def ex : T →+ Gm := exists_exp.choose
theorem ex_unit (n : ℕ) [NeZero n] : (ex (unit n)).val = Qb.zeta n := exists_exp.choose_spec.2 n
theorem ex_frac {n : ℕ} [NeZero n] (x : ZMod n) : (ex (frac n x)).val = Qb.zeta n ^ x.val := by
  rw [← ex_unit, ← Gm.val_nsmul, ← map_nsmul, ← frac_nat, ZMod.natCast_zmod_val]
theorem ex_frac_inj {n : ℕ} [NeZero n] {x y : ZMod n} (h : ex (frac n x) = ex (frac n y)) : x = y :=
  frac_inj n (exists_exp.choose_spec.1 h)
theorem exists_log (n : ℕ) [NeZero n] (a : Gm) (h : n • a = 0) : ∃ x, ex (frac n x) = a := by
  obtain ⟨j, -, e⟩ := (Qb.zeta_prim n).eq_pow_of_pow_eq_one (ξ := a.val) (congrArg Gm.val h)
  exact ⟨j, Gm.ext (by rw [frac_nat, map_nsmul, Gm.val_nsmul, ex_unit, e])⟩

variable {p : ℕ} [Fact p.Prime] {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {H : Subgroup GQ} {c : GQ → GQ → A}

theorem ex_tw (t : IsTorsionKilledByPow p A) (f : A →+ T) (g : GQ) (x : A) : ex (f (tw (ratCyclotomicCharacter p) A g x)) = act g (ex (f x)) := by
  obtain ⟨n, h⟩ := t
  rw [tw, pmul_eq h, map_nsmul, map_nsmul]
  refine Gm.ext (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut GQ Qb g) (ex (f x)).val ?_).symm
  rw [← Gm.val_nsmul, ← map_nsmul, ← map_nsmul, h]; simp

def push (f : A →+ T) (c : GQ → GQ → A) (g h : GQ) : Gm := ex (f (c g h))

theorem z2_push (t : IsTorsionKilledByPow p A) (f : A →+ T) (z : Z2 (tw (ratCyclotomicCharacter p) A) H c) : Z2 act H (push f c) :=
  z.map (ex.comp f) fun g _ => ex_tw t f g

theorem kill_push {n : ℕ} (h : ∀ x : A, n • x = 0) (f : A →+ T) (c) : n • push f c = 0 := by
  funext g k; simp only [Pi.smul_apply, push, ← map_nsmul, h, map_zero]; rfl

theorem z2_induction (t : IsTorsionKilledByPow p A) (P : (GQ → GQ → A) → Prop) (h0 : P 0) (add : ∀ c c', P c → P c' → P (c + c'))
    (z : Z2 (tw (ratCyclotomicCharacter p) A) H c)
    (cyc : ∀ n [NeZero n], IsTorsionKilledByPow p (ZMod n) → ∀ (j : ZMod n →+ A) e, Z2 (tw (ratCyclotomicCharacter p) (ZMod n)) H e →
      (∃ f, push f c = push (frac n) e) → P fun g h => j (e g h)) : P c := by
  classical
  obtain ⟨B, _, hB⟩ : ∃ B : AddSubgroup A, Finite B ∧ ∀ g h, c g h ∈ B :=
    ⟨_, t.finite_closure z.sm.finite, fun g h => AddSubgroup.subset_closure ⟨(g, h), rfl⟩⟩
  have zb : Z2 (tw (ratCyclotomicCharacter p) B) H fun g h => ⟨c g h, hB g h⟩ :=
    ⟨z.sm.imp fun W f => rightInvariantTwoCochain_of_quotient fun _ _ _ _ a b => Subtype.ext (f.eq a b), fun g hg h hh k hk => B.subtype_injective (by
      simp only [d2, map_sub, map_add, tw, map_pmul (t.sub B) t]; exact z.cyc g hg h hh k hk)⟩
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' B
  let j := fun i => B.subtype.comp (e.symm.toAddMonoidHom.comp (DirectSum.of _ i))
  let π : ∀ i, B →+ ZMod (n i) := fun i => .mk' (e · i) (by simp)
  rw [show c = ∑ i, fun g h => j i (π i ⟨c g h, hB g h⟩) by
    funext g h
    simp only [Finset.sum_apply, j, π, AddMonoidHom.comp_apply, ← map_sum, AddMonoidHom.mk'_apply, DirectSum.sum_univ_of]; simp]
  refine Finset.sum_induction _ P add h0 fun i _ => ?_
  have : NeZero (n i) := ⟨(hn i).ne_bot⟩
  have ti := t.of_injective (j i) (B.subtype_injective.comp (e.symm.injective.comp (DirectSum.of_injective (β := fun i => ZMod (n i)) i)))
  obtain ⟨f, hf⟩ := CharacterModule.dual_surjective_of_injective B.subtype.toIntLinearMap B.subtype_injective ((frac (n i)).comp (π i))
  exact cyc _ ti _ _ (zb.map (π i) fun _ _ => map_pmul (t.sub B) ti _ _)
    ⟨f, funext₂ fun g h => congrArg ex (DFunLike.congr_fun hf ⟨c g h, hB g h⟩)⟩

theorem bd_iff_push (t : IsTorsionKilledByPow p A) (z : Z2 (tw (ratCyclotomicCharacter p) A) H c) : IsContinuousCoboundary2 (tw (ratCyclotomicCharacter p) A) H c ↔ ∀ f, IsContinuousCoboundary2 act H (push f c) := by
  refine ⟨fun b f => b.map (ex.comp f) fun g _ => ex_tw t f g, fun b => z2_induction t _ .zero (fun _ _ => .add) z ?_⟩
  rintro n _ tn j e - ⟨f, hf⟩
  refine IsContinuousCoboundary2.map (ρ := tw (ratCyclotomicCharacter p) _) ?_ j fun _ _ => map_pmul tn t _ _
  obtain ⟨u, hu, eu⟩ := hf ▸ b f
  obtain ⟨m, hm⟩ := hilbert90 (H := H) (hu.comp (n • ·)) fun g hg h hh => by
    have : n • push (frac n) e g h = 0 := congrFun₂ (kill_push (by simp) _ e) g h
    rwa [eu g hg h hh, d1, sub_add_eq_add_sub, smul_sub, smul_add, ← map_nsmul, sub_eq_zero, eq_comm] at this
  obtain ⟨m, rfl⟩ := m.exists_div (NeZero.pos n)
  choose! l hl using exists_log n
  replace hl := fun g hg => hl (u g - (g • m - m)) (by rw [smul_sub, hm g hg, smul_sub, smul_comm, sub_self])
  refine ⟨_, hu.comp₂ m.sm fun a b => l (a - (b - m)), fun g hg h hh => ex_frac_inj ((eu g hg h hh).trans ?_)⟩
  simp only [d1, map_add, map_sub, ex_tw tn, hl g hg, hl h hh, hl _ (mul_mem hg hh)]
  simp only [act_apply, mul_smul]; abel

theorem ext_char {x y : A} (h : ∀ f : A →+ T, f x = f y) : x = y :=
  sub_eq_zero.1 (CharacterModule.eq_zero_of_character_apply fun f => by rw [map_sub]; exact sub_eq_zero.2 (h f))

end ArtinSoluble.Brauer
