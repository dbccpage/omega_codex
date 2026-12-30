import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.MultipleOfOrder
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.OrdersOfVanishing
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SmallPolynomials
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Pw
open MumfordTateTateForms.LU.S (Tiny Shows zi shiftedRename jt)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace SA
theorem coeff_jet_eq_aeval_hasseDeriv {V S : Type} [CommRing S] (a : V → S) (g : MvPolynomial V ℤ) (α) : (jt a g).coeff α = MvPolynomial.aeval a (MumfordTateTateForms.AS.hd α g) := by
  rw [MumfordTateTateForms.AS.hd, ← AlgHom.coe_toRingHom, ← MvPolynomial.coeff_map, jt]
  refine congrArg (fun P : MvPolynomial V S => P.coeff α) ?_
  induction g using MvPolynomial.induction_on <;> simp [*]
theorem order_statement_holds : OrdStmt := fun K S J V _ _ _ _ d w G x ι s a h e m α l z => by
  have q := h (MvPolynomial V S) (RingHom.ker MvPolynomial.constantCoeff) Empty.elim (fun u => .C (a (ι u)) + .X (ι u) - s (ι u)) (by simp) fun u => by
    rw [(w u).eq_C_of_isEmpty]; simp [RingHom.mem_ker, e, MvPolynomial.algebraMap_apply]
  have t : jt a (shiftedRename Empty.elim ι s G) = MvPolynomial.aeval (Sum.elim (fun i : Empty => algebraMap K (MvPolynomial V S) i.elim + i.elim)
      fun u => .C (a (ι u)) + .X (ι u) - s (ι u)) (zi K G) := by
    clear h q
    induction G using MvPolynomial.induction_on with
    | C a => simp [jt, shiftedRename]
    | add p q a b => simp_all [jt, shiftedRename]
    | mul_X p u b => rcases u with u | u; exacts [u.elim, by simp_all [jt, shiftedRename]]
  have := (MumfordTateTateForms.LU.mem_jetOrderIdeal_iff _ _).1 (MumfordTateTateForms.LU.ker_constantCoeff_pow_jetOrder _ _ _ q) α l
  rw [← t, MvPolynomial.coeff_sub, MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C, if_neg (z rfl).symm, sub_zero] at this
  rw [← coeff_jet_eq_aeval_hasseDeriv, jt, map_mul, ← jt, MvPolynomial.aeval_C, mul_comm, MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C_mul, this, mul_zero]
variable {k n p : ℕ} [Fact p.Prime] {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {K V : Type} [Field K] [NumberField K] [Fintype V]
  {c : Rc A (cF K) k ℛ 𝒞} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {o : Pw io r} {w : FixedPlaceWindow c.g.m o} {ι ν : ExponentialSizeIndexSets c.b} {e : BoxSides c.b (Fin n)} {ψ : PolynomialModuleFamily c.F.L (Fin n) e.ix}
theorem p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
theorem np (L : ℕ) : ‖(p : ℂ_[p]) ^ L‖ = ((p : ℝ) ^ L)⁻¹ := by
  rw [norm_pow, ← inv_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
theorem pk {j} (L : ℕ) : (p : ℂ_[p]) ^ L ∈ o.k j := pow_mem (natCast_mem _ _) _
theorem admissible_scalar {x : ℕ → ℂ_[p]} {m : ℕ → ℕ} (l : Lil c.b (m ·) (r ·)) (h : ∀ᶠ j in c.UU, x j ∈ PadicFieldIntegerSubring (o.k j) ∧ ((p : ℝ) ^ m j)⁻¹ ≤ ‖x j‖) :
    w.S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun j => o.rd j (x j) • 1 :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨.refl _, squeeze_zero' (.of_forall fun j => div_nonneg (sub_nonneg.2 (w.S.rk_le _).1) (ι.pos j).le) (h.mono fun j h => by
    have z : 0 < ‖x j‖ := lt_of_lt_of_le (inv_pos.2 (pow_pos (one_pos.trans_le p1) _)) h.2
    have y : (p : ℂ_[p]) ^ m j / x j ∈ PadicFieldIntegerSubring (o.k j) := mem_admissible_iff.2 ⟨div_mem (pk _) (mem_admissible_iff.1 h.1).1, by rw [norm_div, np, div_le_one z]; exact h.2⟩
    have := w.rk_left (n := m j) (t := o.rd j (x j) • (1 : Matrix (ι.ι j) (ι.ι j) (o.O j))) (j := j) (s := o.rd j (p ^ m j / x j) • 1) (by
      rw [smul_mul_smul_comm, one_mul, ← placeReduction_mul y h.1, div_mul_cancel₀ _ (norm_pos_iff.1 z), placeReduction_prime_pow])
    rw [div_le_iff₀ (ι.pos j)]; linarith) l⟩
theorem rho_eq_reduction_inclusion {j} (x) : o.ρ j x = o.rd j (io x) := (o.ρ_eq j x).trans (placeReduction_eq_projection _).symm
theorem tm (d : w.SmallJetsCondition) {N : ∀ j, (w.wi d).O j} {m : ℕ → ℕ} (l : Lil c.b (fun j => m j * c.sc 2 j) (r ·)) (h : ∀ᶠ j in c.UU, ((p : ℝ) ^ m j)⁻¹ ≤ ‖io (N j)‖) :
    (w.wi d).Tm N := by
  have := admissible_scalar (w := w) (ι := one c.b) (x := fun j => io (N j ^ c.sc 2 j : (w.wi d).O j)) (m := m * c.sc 2) (by simpa using l) (h.mono fun j h => ⟨(N j ^ c.sc 2 j).2, by
    rw [Subring.coe_pow, map_pow, norm_pow, Pi.mul_apply, pow_mul, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) h _⟩)
  simp only [← rho_eq_reduction_inclusion, map_pow] at this; exact this
def rm (o : Pw io r) (j) {I : Type} (N : K) (t : Matrix I I K) : Matrix I I (o.O j) := fun y x => o.rd j (io (N * t y x))
theorem okK {j} {x : K} (h : ‖io x‖ ≤ 1) : io x ∈ PadicFieldIntegerSubring (o.k j) := mem_admissible_iff.2 ⟨(o.fin j).2.2 x, h⟩
theorem int (d : w.SmallJetsCondition) {V : Type} [Fintype V] {N : ∀ j, (w.wi d).O j} {Ψ : PolynomialModuleFamily c.F.L V ν} (t : (w.wi d).Tm N) (h : ∀ᶠ j in c.UU, ∀ u y x, ‖io (N j * Ψ j (.X u) y x)‖ ≤ 1) :
    (w.wi d).Int N Ψ fun u j => rm o j (N j) (Ψ j (.X u)) :=
  ⟨t, h.mono fun j h u => ⟨fun y x => ⟨_, okK (h u y x)⟩, rfl, Matrix.ext fun _ _ => rho_eq_reduction_inclusion _⟩⟩
theorem J_eq (e : Fin n → ℕ) (P : MvPolynomial (Fin n) K) : Vl.J K e P = jm e P := by
  ext y x; rw [Vl.J_apply, jm, ← MvPolynomial.coeff_coe, MvPolynomial.coe_mul, MvPolynomial.coe_monomial]
theorem IsJ.eq (h : IsJ e ψ) (j) (P : MvPolynomial (Fin n) K) : ψ j P = jm (e.e j) P :=
  (DFunLike.congr_fun (MvPolynomial.algHom_ext fun i => by rw [h, J_eq, MvPolynomial.coe_X]) P).trans (J_eq _ P)
theorem ent (h : IsJ e ψ) {V : Type} [Fintype V] (a : ℕ → V → MvPolynomial (Fin n) K) (j u y x) :
    pull a ψ j (.X u) y x = if mon x ≤ mon y then (a j u).coeff (mon y - mon x) else 0 := by simp [pull, IsJ.eq h, X.jacquetMap_equivariant]
theorem sub_lt {e : Fin n → ℕ} (y x : ExponentBox₅ e) (i) : (mon y - mon x) i < e i := (Nat.sub_le _ _).trans_lt (y i).2
theorem ult (x y : ℂ_[p]) {a} (h : ‖x‖ ≤ a) (h' : ‖y‖ ≤ a) : ‖x - y‖ ≤ a := (analyticFunctions_lemma13 _ _).trans (max_le h h')
variable {L : ℕ → ℕ} {W : ℕ → V → MvPowerSeries (Fin n) ℂ_[p]} {a a' : ℕ → V → MvPolynomial (Fin n) K}
theorem le1 {x N : K} {y : ℂ_[p]} {L r : ℕ} (h : ‖io x - y‖ ≤ ((p : ℝ) ^ r)⁻¹) (l : ‖y‖ ≤ p ^ L) (m : ‖io N‖ ≤ ((p : ℝ) ^ L)⁻¹) : ‖io (N * x)‖ ≤ 1 := by
  have := ult _ (-y) (h.trans ((inv_le_one_of_one_le₀ (one_le_pow₀ p1)).trans (one_le_pow₀ p1 (n := L)))) (by rwa [norm_neg])
  rw [sub_neg_eq_add, sub_add_cancel] at this
  rw [map_mul, norm_mul]
  exact (mul_le_mul m this (norm_nonneg _) (by positivity)).trans_eq (inv_mul_cancel₀ (pow_pos (one_pos.trans_le p1) _).ne')
theorem intJ (d : w.SmallJetsCondition) (h : IsJ e ψ) {N : ∀ j, (w.wi d).O j} (t : (w.wi d).Tm N) (m : ∀ᶠ j in c.UU, ‖io (N j)‖ ≤ ((p : ℝ) ^ L j)⁻¹ ∧
    InC io (L j) (W j) ∧ Nr' io (r j) (e.e j) (W j) (a j)) : (w.wi d).Int N (pull a ψ) fun u j => rm o j (N j) (pull a ψ j (.X u)) := int d t (m.mono fun j m u y x => by
  rw [ent h]; split_ifs; exacts [le1 (m.2.2 u _ (sub_lt y x)) (m.2.1 u _).2 m.1, by simp])
theorem reduction_eq_of_near {j} {N x x' : K} {y} (n : ‖io N‖ ≤ 1) (i : ‖io (N * x)‖ ≤ 1) (h : ‖io x - y‖ ≤ ((p : ℝ) ^ r j)⁻¹) (h' : ‖io x' - y‖ ≤ ((p : ℝ) ^ r j)⁻¹) :
    o.rd j (io (N * x')) = o.rd j (io (N * x)) := (residue_eq_of_norm_sub_le (okK i) ((o.fin j).2.2 _) (by
  have := ult _ _ h' h
  rw [sub_sub_sub_cancel_right] at this
  rw [map_mul, map_mul, ← mul_sub, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) n).trans this)).2
abbrev pL (d : w.SmallJetsCondition) (L : ℕ → ℕ) (j) : (w.wi d).O j := p ^ L j
theorem norm_prime_pow_eq_inv (d : w.SmallJetsCondition) (j) : ‖io (pL d L j)‖ = ((p : ℝ) ^ L j)⁻¹ := by
  show ‖io ((p : K) ^ L j)‖ = _
  rw [map_pow, map_natCast, np]
theorem same {h : HullContext c V} (X : h.HullReadingLaws) (d : w.SmallJetsCondition) {N} {Ψ Ψ' : PolynomialModuleFamily c.F.L V ν} {θ θ'} (i : (w.wi d).Int N Ψ θ) (i' : (w.wi d).Int N Ψ' θ') (q : ∀ᶠ j in c.UU, ∀ u, θ u j = θ' u j)
    {𝒯 y} (m : y ∈ h.Eqv 𝒯) : (w.wi d).bar h Ψ' y = (w.wi d).bar h Ψ y := by
  rw [← X.hom _ _ _ Ψ Ψ' N θ θ' (fun _ => 1) 𝒯 i i' .one (q.mono fun j q u => by simp [q u]) y m]
  simp only [one_kronecker_one]; exact (TranscendenceDegreeOne.E.X.lw w.S).op_one _
theorem br {h : HullContext c V} (X : h.HullReadingLaws) (d : w.SmallJetsCondition) (J : IsJ e ψ) (l : Lil c.b (fun j => L j * c.sc 2 j) (r ·)) (m : ∀ᶠ j in c.UU, InC io (L j) (W j) ∧ Nr' io (r j) (e.e j) (W j) (a j)) :
    h.Br w.S.ren ((w.wi d).bar h (pull a ψ)) ∧ ∀ a' 𝒯, (∀ᶠ j in c.UU, Nr' io (r j) (e.e j) (W j) (a' j)) → ∀ y ∈ h.Eqv 𝒯,
      (w.wi d).bar h (pull a' ψ) y = (w.wi d).bar h (pull a ψ) y := by
  have t := tm d (N := pL d L) l (.of_forall fun j => (norm_prime_pow_eq_inv d j).ge)
  have i := intJ d J t (m.mono fun j m => ⟨(norm_prime_pow_eq_inv d j).le, m⟩)
  refine ⟨X.bar (w.wi d) _ _ _ _ i, fun a' 𝒯 m' y => same X d i (intJ d J t ((m.and m').mono fun j m => ⟨(norm_prime_pow_eq_inv d j).le, m.1.1, m.2⟩)) ((m.and m').mono fun j m u => ?_)⟩
  ext y x
  simp only [rm, ent J]; split_ifs
  exacts [(reduction_eq_of_near (mem_admissible_iff.1 (pL d L j).2).2 (le1 (m.1.2 u _ (sub_lt y x)) (m.1.1 u _).2 (norm_prime_pow_eq_inv d j).le) (m.1.2 u _ (sub_lt y x)) (m.2 u _ (sub_lt y x))).symm, rfl]
theorem ex_nr {L r : ℕ} (e : Fin n → ℕ) {W : V → MvPowerSeries (Fin n) ℂ_[p]} (h : InC io L W) : ∃ a, Nr' io r e W a := by
  obtain ⟨_, _, _, -, -, -, q⟩ := MumfordTateTateForms.LU.S.centresMovedIntoField_holds K p io (Fin n) V 0
  obtain ⟨_, _, a, -, -, -, q, -⟩ := q L r 0 (∑ i, e i) e W (fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h
  exact ⟨a, q⟩
theorem ex_J (e : BoxSides c.b (Fin n)) : ∃ ψ, IsJ e ψ := ⟨fun j => Vl.J K (e.e j), fun j i => by rw [J_eq, MvPolynomial.coe_X]⟩
theorem little_of_le_mul {f f' g : ℕ → ℝ} (h : Lil c.b f' g) (C : ℝ) (l : ∀ᶠ j in c.UU, 0 ≤ f j ∧ 0 ≤ g j ∧ f j ≤ C * f' j) : Lil c.b f g :=
  squeeze_zero' (l.mono fun _ l => div_nonneg l.1 l.2.1) (l.mono fun _ l => (div_le_div_of_nonneg_right l.2.2 l.2.1).trans_eq (mul_div_assoc _ _ _)) (by simpa using h.const_mul C)
theorem dp (l : Lil c.b (fun j => max (c.b.H₀ j ^ 2) (c.sc 1 j)) (r ·)) : w.SmallJetsCondition := ⟨fun ι => w.red_iso _ ι (fun _ => le_max_left _ _) l, by
  have := admissible_scalar (w := w) (ι := one c.b) (x := fun j => ((c.sc 2 j).factorial : ℤ)) (m := c.sc 2) (little_of_le_mul l 1 (.of_forall fun j => ⟨by positivity, by positivity, by
    rw [one_mul]; refine le_max_of_le_right (Nat.cast_le.2 ?_)
    rw [Rc.sc, Rc.sc, two_mul, pow_add, ← Nat.div_div_eq_div_mul, one_mul]; exact Nat.div_le_self _ _⟩)) (.of_forall fun j => ⟨intCast_mem _ _, by
    rw [← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', ← zpow_natCast, ← _root_.zpow_neg]
    by_contra! q
    have := (Padic.norm_int_le_pow_iff_dvd _ _).1 q.le
    have z := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1 (Int.natCast_dvd_natCast.1 (by exact_mod_cast this))
    rcases eq_or_ne (c.sc 2 j) 0 with u | u
    · simp [u] at q
    · exact (padicValNat_factorial_lt_of_ne_zero p u).not_ge z⟩)
  simp only [residue_intCast₂] at this; simp only [Int.cast_natCast] at this; exact this⟩
theorem ex_val {x : ℂ_[p]} (h : x ≠ 0) : ∃ m : ℕ, ((p : ℝ) ^ m)⁻¹ ≤ ‖x‖ := by
  obtain ⟨m, l⟩ := pow_unbounded_of_one_lt ‖x‖⁻¹ (Nat.one_lt_cast (α := ℝ).2 (Fact.out : p.Prime).one_lt)
  exact ⟨m, inv_le_of_inv_le₀ (norm_pos_iff.2 h) l.le⟩
theorem auxiliary_statement_holds₇ : AtomsStatement := fun k n p _ _ _ _ _ _ _ _ K V _ _ _ c io r o w h nm hu X S => by
  refine ⟨dp, fun e => ⟨ex_J e, fun _ _ _ => ex_nr _⟩, fun d _ _ _ _ _ => br X d, ?_⟩
  obtain ⟨θ, f, C, f₁, f₂, f₃, q⟩ := MumfordTateTateForms.LU.S.centresMovedIntoField_holds K p io (Fin n) V (2 * k)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, I, -⟩ := MumfordTateTateForms.LU.S.truncatedSeriesMoving_holds K p io
  refine ⟨C, fun d e ψ L s W a σ σ' _ _ B U M g R J l lg fR fg m => ?_⟩
  choose! N ε a' q using fun j => q (L j) (r j) (s j) _ (e.e j) (W j) fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have m := m.mono fun j m => And.intro m (q j m.1)
  let u : ∀ j, 𝓞 K →+* (w.wi d).O j := fun j => (algebraMap (𝓞 K) K).codRestrict _ fun y => okK (I y)
  have ll : ∀ (x : ℕ → ℕ) (C : ℕ), (∀ j, x j ≤ C * ((L j + 1) * (s j + 1))) → Lil c.b (fun j => x j * c.sc 2 j) (r ·) := fun x C h => little_of_le_mul l C (.of_forall fun j =>
    ⟨by positivity, by positivity, by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h j) (by positivity)⟩)
  obtain ⟨b₁, b₂⟩ := br X d J (ll L 1 fun j => by nlinarith [Nat.zero_le (L j * s j)]) (m.mono fun _ m => ⟨m.1.1, m.1.2.1⟩)
  obtain ⟨b₃, -⟩ := br (a := a') X d J (ll L 1 fun j => by nlinarith [Nat.zero_le (L j * s j)]) (m.mono fun _ m => ⟨m.1.1, m.2.2.2.2.1⟩)
  have D : HullContext.DepthCondition k fun _ : σ => 2 * k := fun _ => le_rfl
  have G : c.Gd M.G := by simpa using (nm.gd M 0 (TE.fit_zero M)).1
  obtain ⟨𝒯, T, -⟩ := nm.tw M
  have E := hu.eqv false _ _ 𝒯 D G T
  obtain ⟨m₀, v⟩ := ex_val ((map_ne_zero io).2 (RingOfIntegers.coe_ne_zero_iff.2 f₃))
  have t₁ : (w.wi d).Tm 1 := tm d (ll 0 0 fun _ => by simp) (.of_forall fun _ => by simp)
  have ae : ∀ j (F : Polynomial ℤ), F.aeval (u j θ) = u j (F.aeval θ) := fun j F => Polynomial.aeval_algHom_apply (u j).toIntAlgHom θ F
  have mo : ∀ {s s'} {x : MvPolynomial (Fin n) K}, s ≤ s' → MumfordTateTateForms.LU.S.Szd (θ : K) s x → Szd (θ : K) s' x := fun l ⟨_, a, z⟩ =>
    ⟨_, ⟨a.1.trans l, fun μ => (a.2 μ).trans (pow_le_pow_right₀ one_le_two l)⟩, z⟩
  rw [← b₂ a' 𝒯 (m.mono fun _ m => m.2.2.2.2.1) _ E, ← b₃.ren _ _ E.2.1, hu.ren false _ _ _ _ D G (nm.gd M _ fg).1 (nm.gd M _ fg).2]
  refine S (w.wi d) (Fin n) (Option (Fin n)) σ σ' _ ψ B f (u · θ) (fun j => u j (N j)) a' (fun j i => i.elim (.C (ε j : K)) fun i => .X i ^ e.e j i) U _ _ M g R _ f₁
    (tm d (ll (fun _ => m₀) m₀ fun j => Nat.le_mul_of_pos_right _ (by positivity)) (.of_forall fun j => by rw [ae]; exact v))
    (int d t₁ (.of_forall fun j i y x => ?_)) (intJ d J (tm d (ll (fun j => L j * (s j + 1) + C) (C + 1) fun j => by nlinarith [Nat.zero_le (C * (L j * s j + L j + s j))])
      (m.mono fun _ m => m.2.1)) (m.mono fun _ m => ⟨m.2.2.1, m.1.1, m.2.2.2.2.1⟩)) ⟨t₁, m.mono fun j m i => ?_⟩ le_rfl lg fR (m.mono fun j ⟨m, q⟩ => ?_)
  · rw [J, TranscendenceDegreeOne.E.X.jacquetMap_equivariant, MvPowerSeries.coeff_X]; split_ifs <;> simp
  · rcases i with _ | i
    · refine ⟨u j (ε j) • 1, ?_, ?_⟩
      · ext y x; simp [pull, ← MvPolynomial.algebraMap_eq, algebraMap_matrix_apply, one_apply, u]; split_ifs <;> simp
      · have : o.ρ j (u j (ε j)) = 0 := (o.ρ_eq _ _).trans ((o.ker _ _).2 m.2.2.2.1)
        ext y x; simp [this]
    · refine ⟨0, ?_, by ext; simp⟩
      ext y x
      have := (sub_lt y x i).ne
      simp [ent J, MvPolynomial.coeff_X_pow]
      intro _ z; exact this (by rw [← z]; simp)
  · obtain ⟨-, -, z, z₁, z₂, z₃, z₄⟩ := m
    obtain ⟨-, -, -, -, y₁, y₂, y₃, y₄⟩ := q
    refine ⟨by rw [ae, f₂, map_zero], z₁, z₂, z₃, mo z y₁, fun i => mo z (y₂ i), fun u _ => mo z (y₃ u), fun x x' α l => ?_⟩
    obtain ⟨t, t₁, t₂⟩ := y₄ _ (z₄ x x').1 (by simpa only [show 2 * (2 * k) = 4 * k by ring] using (z₄ x x').2) α l
    exact ⟨t, fun i => mo z (t₁ i), coeff_jet_eq_aeval_hasseDeriv (a' j) _ α ▸ t₂⟩
end SA
end TranscendenceDegreeOne.E
