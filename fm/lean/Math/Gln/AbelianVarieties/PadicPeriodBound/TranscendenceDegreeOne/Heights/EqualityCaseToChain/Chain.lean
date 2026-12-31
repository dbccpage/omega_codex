import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.ScalesAndPlaces
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.EndpointAtPrime
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.PiecesLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂ pair)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace FH
theorem cast_mod {N N' M : ℕ} [NeZero N] (h : N' ∣ N) (e : M = N') (z : ZMod N) : ((z.val % M : ℕ) : ZMod N') = ZMod.castHom h (ZMod N') z := by
  rw [e, ZMod.natCast_mod, ZMod.castHom_apply, ZMod.cast_eq_val]
theorem cast_min {N N' : ℕ} (h : N' ∣ N) (z : ZMod N) : ((z.valMinAbs : ℤ) : ZMod N') = ZMod.castHom h (ZMod N') z := by
  rw [← map_intCast (ZMod.castHom h (ZMod N')), ZMod.coe_valMinAbs]
theorem key [Fact l.Prime] {s I ν m μ : ℕ} (hm : m = l ^ s) (hμ : μ = l ^ I) (h : s + I ≤ ν) (z : ZMod (l ^ ν)) (x : ZMod μ) (y : ℤ_[l]) :
    (((z + m • PadicInt.toZModPow ν y * ((x.val : ℤ) : ZMod (l ^ ν))).val % (m * μ) : ℕ) : ZMod (l ^ (s + I))) =
      (z.val % (m * μ) : ℕ) + PadicInt.toZModPow (s + I) ((l : ℤ_[l]) ^ s * y) * x.valMinAbs := by
  subst hm hμ
  have d := pow_dvd_pow l h
  obtain ⟨u, hu⟩ : ((l ^ I : ℕ) : ℤ) ∣ x.val - x.valMinAbs := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by simp)
  have z0 : (l : ZMod (l ^ (s + I))) ^ s * l ^ I = 0 := by rw [← pow_add]; exact_mod_cast ZMod.natCast_self _
  rw [cast_mod d (pow_add ..).symm, cast_mod d (pow_add ..).symm, map_add, map_mul, map_intCast, map_nsmul, ZMod.castHom_apply (PadicInt.toZModPow ν y),
    PadicInt.cast_toZModPow _ _ h, eq_add_of_sub_eq hu, map_mul, map_pow, map_natCast, nsmul_eq_mul]
  push_cast
  linear_combination (PadicInt.toZModPow (s + I) y * u) * z0
theorem exists_fun_eventually_of_eventually_exists₂ {U : Filter ℕ} {B : ℕ → Type} [∀ j, Nonempty (B j)] {P : ∀ j, B j → Prop} (h : ∀ᶠ j in U, ∃ x, P j x) : ∃ f : ∀ j, B j, ∀ᶠ j in U, P j (f j) :=
  ⟨fun j => epsilon (P j), h.mono fun _ => epsilon_spec⟩
theorem at_inj (y : Lt) (J : ℕ) [NeZero J] : Function.Injective (y.at (g := g) (δ := δ) J) := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
theorem col_inj {J J' ϱ : ℕ} [NeZero J'] (h : J * ϱ ≤ J') {y y' : ℕ × Fin ϱ} (a : y.1 < J) (a' : y'.1 < J)
    (e : Fin.ofNat J' (y.2 + ϱ * y.1) = Fin.ofNat J' (y'.2 + ϱ * y'.1)) : y = y' := by
  have b : ∀ y : ℕ × Fin ϱ, y.1 < J → (y.2 + ϱ * y.1) % J' = y.2 + ϱ * y.1 := fun y a => Nat.mod_eq_of_lt (by nlinarith [y.2.2])
  have e : _ % J' = _ % J' := congrArg Fin.val e
  rw [b y a, b y' a'] at e
  have := finProdFinEquiv.injective (a₁ := ((⟨_, a⟩ : Fin J), y.2)) (a₂ := (⟨_, a'⟩, y'.2)) (Fin.ext e)
  exact Prod.ext (congrArg (·.1.1) this) (congrArg (·.2) this)
theorem app_tr {R C S σ : Type} {_ : Fintype R} {_ : DecidableEq R} {_ : Fintype C} {_ : DecidableEq C} {_ : Fintype σ} [CommRing S] {e : σ → R} (h : Function.Injective e) (a : C)
    (v : σ → S) (z : R → S) (ξ : C → S) (x : σ) (t : Aff R C S) (o : t = 1) : (⟨1, t.a * ∑ α, single (e α) a (v α)⟩ : Aff R C S).app z ξ (e x) = z (e x) + v x * ξ a := by
  simp [o, Aff.app, sum_mulVec, single_mulVec, Function.update_apply, h.eq_iff]
variable (c) in
abbrev cl (i j : ℕ) : NameSampleSpace → ZMod (c.μ' j) := coord (c.μ' j) (c.nl j (.inr (Fin.ofNat _ i)))
theorem translation_action_formula (i j : ℕ) (v : (Uz δ).σ g δ → c.Zn j) (ω : NameSampleSpace) : (∀ x, c.LetterResidueMap j ((Uz δ).at _ x) ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 v))).1 ω) =
    c.LetterResidueMap j ((Uz δ).at _ x) ω + v x * (((cl c i j ω).val : ℤ) : c.Zn j)) ∧ ∀ i', cl c i' j ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 v))).1 ω) = cl c i' j ω := by
  have u : IsUnit (trs i 1 v) := (Aff.tr _).isUnit
  have e := c.π_eq j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 v)) ω
  refine ⟨fun x => (congrFun e.1 _).trans ?_, fun i' => JetTheory.Vars.dependsOn_coord _ _ fun a m => e.2 a fun x h => ?_⟩
  · rw [PeriodBoundGradedLattices.unitOrOne₂, dif_pos u, u.unit_spec]
    refine (app_tr (at_inj (Uz δ) (c.J j)) (false, Fin.ofNat _ i) v _ _ x (E.Cx.θ j ((c.eG j).symm 1)) ?_).trans rfl
    rw [E.Cx.θ, Equiv.apply_symm_apply, inv_one, map_one, map_one]
    exact E.tens_one
  · have := c.nl j |>.injective (congrArg Prod.snd ((Finset.mem_singleton.1 (Finset.mem_coe.1 m)).symm.trans h))
    cases this
theorem neg_ex {β a : ℕ} (h : 2 ≤ β) : ∃ r : Ren, Renaming r.1 {nm β a} ∧ variableMap₂ r (coord β a) = fun ω => -coord β a ω := by
  have : NeZero β := ⟨by omega⟩
  have u := JetTheory.Vars.unif_coord_one h a
  obtain ⟨r, x, y, -⟩ := U.shear_on (I := {nm β a}) u (JetTheory.Vars.indep_const u.1) (JetTheory.Vars.dependsOn_coord _ _) (fun _ _ _ => rfl) fun _ => Equiv.neg _
  exact ⟨r, x, y⟩
theorem ent (c : Cx A Φ K l k δ Ax) (R : Type) [Fintype R] {m : ℕ → ℕ} (h : ∀ᶠ j in c.UU, m j ≤ c.ν j) :
    ∀ᶠ j in c.UU, Real.log ((l ^ m j) ^ card R : ℕ) ≤ card R * (3 * c.lam) * c.lg j := by
  filter_upwards [h, c.ν_eq] with j a b
  have := Real.log_le_log (Nat.cast_pos.2 (pow_pos c.std.1.pos _)) (Nat.cast_le.2 ((Nat.pow_le_pow_right c.std.1.pos a).trans b.2.1))
  rw [Nat.cast_pow (c.Q j), Real.log_pow] at this
  rw [Nat.cast_pow, Real.log_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [E.Rc.lg] using this) (Nat.cast_nonneg _)
theorem eventually_levelMap_local_and_entropy_le (c : Cx A Φ K l k δ Ax) (N : ℕ → ℕ) : ∀ᶠ j in c.UU, JetTheory.Loc (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) ∧
    JetTheory.H (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) ≤ card ((Uz δ).σ g δ) * (3 * c.lam) * c.lg j := by
  filter_upwards [ent c ((Uz δ).σ g δ) (.of_forall fun _ => le_rfl)] with j a
  have L : JetTheory.Loc fun ω α => c.LetterResidueMap j ((Uz δ).at _ α) ω := JetTheory.Loc.pi fun _ => ⟨_, JetTheory.Vars.dependsOn_coord _ _⟩
  have f : JetTheory.FunOf (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) fun ω α => c.LetterResidueMap j ((Uz δ).at _ α) ω := fun _ _ e => funext fun α => by simp only [E.Cx.letterCount₂, congrFun e α]
  exact ⟨L.funOf f, (JetTheory.H_mono L f).trans ((U.Sh.H_card L).trans (by simpa using a))⟩

variable (s : Bse c p)
theorem exists_eventually_eq_pow_exponents : ∃ u I : ℕ → ℕ, ∀ᶠ j in c.UU, s.T.n₁ j = l ^ u j ∧ c.μ' j = l ^ (I j + c.J j) ∧ u j + (I j + c.J j) ≤ c.ν j ∧ l ^ c.J j ≤ c.τ j := by
  obtain ⟨C, h⟩ := s.num
  have P := c.std.1
  refine ⟨fun j => Nat.log l (s.T.n₁ j), fun j => Nat.log l (c.μ' j) - c.J j, ?_⟩
  filter_upwards [s.T.dvd, h, (c.J_τ l).le 1, (c.τ_sc 1 (i := 4) (by norm_num)).le 1] with j d h a b
  obtain ⟨u, -, e⟩ := (Nat.dvd_prime_pow P).1 ((Dvd.intro _ rfl).trans d)
  obtain ⟨I, -, e'⟩ := (Nat.dvd_prime_pow P).1 ((Dvd.intro_left _ rfl).trans d)
  have t : l ^ c.J j ≤ c.τ j := by
    rw [one_mul, ← pow_mul, mul_comm, pow_mul] at a
    exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans a
  have : c.J j ≤ I := (Nat.pow_le_pow_iff_right P.one_lt).1 (t.trans (le_trans (by simpa using b)
    ((Nat.le_self_pow (by have := c.pos; omega) _).trans (e' ▸ h.2.2.2.2.1))))
  rw [e, e', ← pow_add, Nat.pow_dvd_pow_iff_le_right P.one_lt] at d
  rw [e, e', Nat.log_pow P.one_lt, Nat.log_pow P.one_lt, Nat.sub_add_cancel this]
  exact ⟨rfl, rfl, d, t⟩
theorem lim {I : ℕ → ℕ} (e : ∀ᶠ j in c.UU, c.μ' j = l ^ (I j + c.J j) ∧ l ^ c.J j ≤ c.τ j) :
    Tendsto (fun j => I j * Real.log l / c.lg j) c.UU (𝓝 (2 * k * s.h.s2)) := by
  obtain ⟨C, h⟩ := s.num
  have z : Tendsto (fun j => Real.log (c.lg j) / c.lg j) c.UU (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp c.tendsto_logScale_atTop₃
  have a := s.s2.1.const_mul (2 * k : ℝ)
  have q : ∀ᶠ j in c.UU, 0 < c.lg j ∧ 2 * k * Real.log (c.sc 4 j) - Real.log (c.lg j) ≤ I j * Real.log l ∧
      I j * Real.log l ≤ 2 * k * Real.log (c.sc 4 j) + 2 * k * C * Real.log (c.lg j) := by
    filter_upwards [e, h, c.tau_le_log_and_log_lt_tau_add_one, c.τ_pos, (c.sc_top (i := 4) (by norm_num)).eventually_gt_atTop 0] with j e h t t' x
    have P := c.std.1.pos
    have t0 : (0 : ℝ) < c.τ j := Nat.cast_pos.2 t'
    have x0 : (0 : ℝ) < c.sc 4 j := Nat.cast_pos.2 x
    have a₁ := Real.log_le_log (by positivity) (Nat.cast_le.2 (e.1 ▸ h.2.2.2.2.1))
    have a₂ := Real.log_le_log (by positivity) (Nat.cast_le.2 (e.1 ▸ h.2.2.2.2.2))
    have a₃ := Real.log_le_log (by positivity) (Nat.cast_le.2 e.2)
    have a₄ := Real.log_le_log t0 t.1
    have a₅ : (0 : ℝ) ≤ c.J j * Real.log l := by positivity
    have a₆ := mul_le_mul_of_nonneg_left a₄ (show (0 : ℝ) ≤ 2 * k * C by positivity)
    push_cast at a₁ a₂ a₃
    rw [Real.log_pow, Real.log_pow] at a₁ a₂
    rw [Real.log_mul x0.ne' (by positivity), Real.log_pow] at a₂
    rw [Real.log_pow] at a₃
    push_cast at a₁ a₂
    exact ⟨t0.trans_le t.1, by linarith, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using a.sub z) (by simpa using a.add (z.const_mul (2 * k * C : ℝ))) (q.mono fun j q => ?_) (q.mono fun j q => ?_)
  · simpa only [sub_div, mul_div_assoc] using div_le_div_of_nonneg_right q.2.1 q.1.le
  · simpa only [add_div, mul_div_assoc] using div_le_div_of_nonneg_right q.2.2 q.1.le
theorem exists_growth_bound_sequence {I : ℕ → ℕ} (e : ∀ᶠ j in c.UU, I j ≤ c.ν j) : ∃ h : ℕ → ℝ, (Bud c.b h ∧ Lil c.b h (s.π.r ·) ∧ ∀ j, (I j + 1) ^ 3 * c.b.H₀ j ≤ h j) ∧
    ∀ᶠ j in c.UU, h j ≤ c.Q₀ j ^ 4 := by
  obtain ⟨C, u, ρ, -, f⟩ := s.fre.1.2.2
  have E := c.E_pos
  have T := (c.κτ_Q₀ 0 (r := 0) (by omega)).top
  have q : ∀ᶠ j in c.UU, max (c.b.H₀ j ^ 2) ((I j + 1) ^ 3 * c.b.H₀ j) ≤ c.Q₀ j := by
    filter_upwards [e, c.ν_eq, c.two_pow, c.H₀_eq, c.τ_top.eventually_ge_atTop (12 * c.lam + 1), (c.κτ_Q₀ (6 + 2 * c.h) (r := 0) (by omega)).le 1] with j e a b d t x
    have : 2 ^ I j ≤ 2 ^ (2 * ((c.τ j + 1) * (3 * c.lam))) := by
      rw [pow_mul, pow_mul]
      exact (Nat.pow_le_pow_left c.std.1.two_le _).trans ((Nat.pow_le_pow_right c.std.1.pos e).trans (a.2.1.trans
        (Nat.pow_le_pow_left (b.2.trans (Nat.pow_le_pow_left (by norm_num) _)) _)))
    have := (Nat.pow_le_pow_iff_right one_lt_two).1 this
    have y : I j + 1 ≤ c.τ j ^ 2 := by nlinarith
    have t' : 0 < c.τ j := by omega
    rw [one_mul, pow_zero, one_mul] at x
    rw [d]
    refine max_le ?_ ?_ <;> norm_cast <;> refine le_trans ?_ x
    · rw [← pow_mul]; exact Nat.pow_le_pow_right t' (by omega)
    · rw [pow_add, show 6 = 2 * 3 from rfl, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left y _) (Nat.pow_le_pow_right t' (by omega))
  refine ⟨_, ⟨fun _ => le_max_left _ _, ?_, fun _ => le_max_right _ _⟩, q.mono fun j q => q.trans (by exact_mod_cast Nat.le_self_pow (by norm_num) _)⟩
  refine squeeze_zero' (.of_forall fun j => div_nonneg (le_max_of_le_left (sq_nonneg _)) (Nat.cast_nonneg _)) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp T))
  filter_upwards [q, f, T.eventually_gt_atTop 0] with j q f t
  have a : c.Q₀ j ≤ u j := ((Nat.le_self_pow (n := 4) (by norm_num) _).trans (Nat.le_self_pow C.succ_ne_zero _)).trans f.2.1
  have b : ((c.Q₀ j * c.Q₀ j : ℕ) : ℝ) ≤ s.π.r j := Nat.cast_le.2 ((Nat.mul_le_mul a (a.trans (Nat.le_add_left _ _))).trans f.2.2.1)
  have t : (0 : ℝ) < c.Q₀ j := Nat.cast_pos.2 t
  refine (div_le_div₀ t.le q (by positivity) b).trans_eq ?_
  simp only [Function.comp]; push_cast; field_simp
theorem uni [Fact l.Prime] {j u I J ϱ m : ℕ} (a : m = l ^ u) (b : c.μ' j = l ^ (I + c.J j)) (d : u + (I + c.J j) ≤ c.ν j) (e : J * ϱ ≤ c.J j) {N : ℕ → ℕ} (f : N j = m * c.μ' j) :
    JetTheory.Unif (pair (fun ω α => ((letterCount₂ (c := c) N (Uz δ) j α ω : ℕ) : ZMod (l ^ (u + (I + c.J j)))))
      fun ω (y : Fin J × Fin ϱ) => (((cl c (y.2 + ϱ * y.1) j ω).valMinAbs : ℤ) : ZMod (l ^ I))) := by
  have P := c.std.1
  have J0 := NeZero.pos (c.J j)
  have t : ∀ x : (Uz δ).σ g δ ⊕ Fin J × Fin ϱ, 2 ≤ x.elim (fun _ => l ^ c.ν j) fun _ => c.μ' j := by
    rintro (x | x)
    · exact Nat.one_lt_pow (by omega) P.one_lt
    · exact b ▸ Nat.one_lt_pow (by omega) P.one_lt
  have : ∀ x : (Uz δ).σ g δ ⊕ Fin J × Fin ϱ, NeZero (x.elim (fun _ => l ^ c.ν j) fun _ => c.μ' j) := fun x => ⟨by have := t x; omega⟩
  have U₀ := U.unif_coords t (l := fun x => c.nl j (x.map ((Uz δ).at _) fun y => Fin.ofNat _ (y.2 + ϱ * y.1))) fun x x' h => by
    have h' := (c.nl j).injective (a₁ := x.map _ _) (a₂ := x'.map _ _) (congrArg Prod.snd h)
    refine Sum.map_injective.2 ⟨at_inj _ _, fun y y' h => ?_⟩ h'
    have := col_inj (y := (y.1, y.2)) (y' := (y'.1, y'.2)) e y.1.2 y'.1.2 h
    exact Prod.ext (Fin.ext (congrArg (·.1) this)) (congrArg (·.2) this)
  have d₁ := pow_dvd_pow l d
  have d₂ : l ^ I ∣ c.μ' j := b ▸ pow_dvd_pow l (Nat.le_add_right _ _)
  choose s₁ h₁ using ZMod.castHom_surjective d₁
  choose s₂ h₂ using ZMod.castHom_surjective d₂
  have := U₀.comp (JetTheory.balanced_hom (AddMonoidHom.mk' (fun x => ((fun α => ZMod.castHom d₁ (ZMod _) (x (.inl α)), fun y => ZMod.castHom d₂ (ZMod _) (x (.inr y))) :
    (_ → ZMod (l ^ (u + (I + c.J j)))) × (_ → ZMod (l ^ I)))) fun _ _ => Prod.ext (funext fun _ => map_add ..) (funext fun _ => map_add ..))
    fun z => ⟨fun x => match x with | .inl α => s₁ (z.1 α) | .inr y => s₂ (z.2 y), Prod.ext (funext fun α => by exact h₁ (z.1 α)) (funext fun y => by exact h₂ (z.2 y))⟩)
  convert this using 1
  exact funext fun ω => Prod.ext (funext fun α => cast_mod d₁ (by rw [f, a, b, ← pow_add]) _) (funext fun y => cast_min d₂ _)
end FH
open FH
theorem chain_holds₂ : ChainFromTieStatement := fun K₀ n g Φ K _ A l k δ Ax _ _ c p _ s _ ϱ T χ kf _ ⟨D, _, cn, bar, um, _, pc, tw⟩ nea eq low mv => by
  obtain ⟨u, I, e⟩ := exists_eventually_eq_pow_exponents s
  have eI : ∀ᶠ j in c.UU, I j ≤ c.ν j := e.mono fun _ e => by omega
  obtain ⟨h, bd, hQ⟩ := exists_growth_bound_sequence s eI
  have lo := kf.par _ _ (eventually_levelMap_local_and_entropy_le c s.T.n₁)
  have hw := kf.hw _ s.N s.dj
  have mem : ∀ y ∈ D, (y ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo) ∈ D := fun y m =>
    cn.box (cn.box m (bar _ lo.1 lo.2.1)) (cn.box (bar _ hw.1 hw.2.1) (bar _ lo.1 lo.2.1))
  refine ⟨{
    R := (Uz δ).σ g δ, Γ := T.Γ, ind := T.ind, t := c.lg, t_top := c.tendsto_logScale_atTop₃, ν := fun j => u j + (I j + c.J j), s := u, I := I
    le := fun a => (c.J_top.eventually_ge_atTop a).mono fun _ _ => by omega
    H_eq := lim s (e.mono fun _ e => ⟨e.2.1, e.2.2.2⟩), h := h, bud := bd
    Z := fun j ω α => (letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω : ℕ)
    X := fun j y ω => (cl c (y.2 + ϱ * y.1) j ω).valMinAbs
    uni := fun J => (e.and (c.J_top.eventually_ge_atTop (J * ϱ))).mono fun j a => by convert uni a.1.1 a.1.2.1 a.1.2.2.1 a.2 (N := s.T.n₁ * c.μ') rfl
    o := fun _ => s.π.o, w := fun _ => s.π.w, ι := fun _ => χ.Λ.I c.F₁, M := fun a => T.M χ a (χ.um χ.Λ), M₀ := T.M χ none (χ.Λ.bar s.T.u)
    near := le_trans (pow_le_pow_left₀ dist_nonneg (((tw none).1.2 _ (mem _ (bar _ s.T.mem.1 s.T.mem.2)) _ (mem _ um)).1.trans_le
      ((dist_box_left _ _ _).trans (dist_box_left _ _ _))) 2) nea.1
    low := fun f => low (fun j x => f j fun α => (x α : ℕ)) _ rfl
    one := fun ch Y a b y => (eq a Y _ ((y.and (ent c (Fin ϱ) eI)).mono fun j x => ⟨x.1.1, (U.Sh.H_card x.1.1).trans (by simpa using x.2)⟩)).2 ch
      (hQ.mono fun j x => (b j).trans x)
    mv := fun J i a => ?_ }⟩
  obtain ⟨α, hα⟩ := exists_fun_eventually_of_eventually_exists₂ (T.vec.mono fun j x => skolem.1 fun σ => x σ a)
  obtain ⟨r, hr⟩ := (e.mono fun j x => neg_ex (a := c.nl j (.inr (Fin.ofNat _ (a + ϱ * i)))) (show 2 ≤ c.μ' j from x.2.1 ▸
    Nat.one_lt_pow (by have := NeZero.pos (c.J j); omega) c.std.1.one_lt)).choice
  have m := mv a (a + ϱ * i) r _ _ ((hr.and hα).mono fun j x => ⟨x.1.1, fun σ => x.2 σ _ _⟩) rfl
  rw [← s.law.op_one (T.M χ a (χ.um χ.Λ)), E.Cx.Pt.Loc.sheetwiseRightProduct] at m
  refine ⟨_, fun _ => 1, _, _, _, s.law.quasiIso_of_unit _ (fun _ => 1) (.of_forall fun _ => ⟨mul_one _, mul_one _⟩), ?_, ?_, ?_, m, ?_⟩
  · refine UltrafilterModuleSystem.AsymptoticMatrixCondition.mx (.of_forall fun j x y q => ?_) (.of_eq (.of_forall fun _ => rfl))
    obtain ⟨q, q₂⟩ := Prod.mk.inj q
    obtain ⟨q, q₁⟩ := Prod.mk.inj q
    rw [q₂] at q
    obtain ⟨q, q₀⟩ := Prod.mk.inj q
    exact Prod.ext (Prod.ext (Prod.ext (by simpa using q) q₀) q₁) q₂
  · exact fun j x y q => by simp only [(equivFin _).injective (Fin.ext q)]
  · rw [s.law.op_one]
    exact ((UltrafilterModuleSystem.directSumLaws_of_laws s.law).ex _ (fun _ x => equivFin _ x) fun _ _ _ q => (equivFin _).injective (Fin.ext q)).1 (pc _ ((tw a).2.1 _ (mem _ um)))
  filter_upwards [e, hr, c.J_top.eventually_ge_atTop ((J + i + 1) * ϱ)] with j e hr hJ x
  have fx : ∀ β y, y ≠ .inr (Fin.ofNat _ (a + ϱ * i)) → ∀ ω, coord β (c.nl j y) ((r j).1.symm ω) = coord β (c.nl j y) ω := fun β y q =>
    congrFun (JetTheory.Renaming.varMove_eq_of_disjoint hr.1 (J := {nm β (c.nl j y)}) (Finset.disjoint_singleton.2 fun z => q ((c.nl j).injective (congrArg Prod.snd z :)).symm) (JetTheory.Vars.dependsOn_coord _ _))
  have t := translation_action_formula (a + ϱ * i) j (s.T.n₁ j • fun x' => PadicInt.toZModPow (c.ν j) (T.Γ a x' + (l : ℤ_[l]) * ∑ a', α j (χ.Λ.sh j x.2.1) a' * T.Γ a' x'))
  refine ⟨⟨α j (χ.Λ.sh j x.2.1), funext fun ω => funext fun x' => Eq.trans ?_ (key e.1 e.2.1 e.2.2.1 _ _ _)⟩, fun y hy => funext fun ω => ?_⟩
  · exact congrArg (fun z : c.Zn j => ((z.val % (s.T.n₁ j * c.μ' j) : ℕ) : ZMod (l ^ (u j + (I j + c.J j))))) ((fx _ _ (by simp) _).trans ((t ω).1 x'))
  · split_ifs with q
    · subst q
      refine (congrArg ZMod.valMinAbs ((congrFun hr.2 _).trans (congrArg _ ((t ω).2 _)))).trans (ZMod.valMinAbs_neg_of_ne_half fun z => ?_)
      have : Odd (c.μ' j) := e.2.1 ▸ c.std.2.1.b_dvd.1.pow
      exact Nat.not_even_iff_odd.2 this ⟨_, z.symm.trans (two_mul _)⟩
    · exact congrArg ZMod.valMinAbs ((fx _ _ (fun z => q (col_inj (y' := (i, a)) hJ (by omega) (by simp) (Sum.inr.inj z))) _).trans ((t ω).2 _))

end TranscendenceDegreeOne.E
