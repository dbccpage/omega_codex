import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.TameBounds
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.ColumnAtoms

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace Cx
variable {v : Win c.F} {o : BoxSides c.b (Fin n)} {p : ∀ j, c.Lp j} {t : JetMatrix₂ v o} {m u M : ℕ → ℕ} {e : BoxSides c.b c.V} (s : c.NodeClassWithJet)
theorem NodeClassWithJet.isInvariantOnSheets_carrier (hD : DecompositionGroupKeepsClass) (j) : IsInvariantOnSheets (c.X j) s.z s.xθ := fun r a σ => by
  have := (hD K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 _ (c.X j) s.z).1 δ s.e s.cls r a
  rw [NodeClassWithJet.xθ, NodeClassWithJet.xθ, map_mul, mul_comm ((c.X j).χ r), mul_pow, mul_smul, ← tensorProdAction_smul]
  refine congrArg _ ((congrArg _ this.symm).trans ?_)
  rw [← tensorPower_mul₃, ← map_mul, _root_.mul_inv_rev, inv_mul_cancel_right]; rfl
theorem NodeClassWithJet.τ_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (y : TensorCoordinates₂ g δ R) (j σ) : (s.τ v p y j σ).map f = s.τ v p (f ∘ y) j σ := by
  rw [NodeClassWithJet.τ, NodeClassWithJet.τ, ← at_map, ← affineActionMatrix_map, ← permutationMatrix_map f]; ext; exact map_mul f _ _
theorem intertwine_moveMonomialMatrix (h : Cov p) {w Ψ} (i : IsJet s.z o w Ψ) (a : IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t) {m m' : SignedMove} (W b)
    (q : ∀ᶠ j in c.UU, ∀ (S : Type) [CommRing S] B μ (x : TensorCoordinates₂ g δ S), m.sh B μ * (p j).at x = (p j).at x * m'.sh B μ) :
    ∀ᶠ j in c.UU, t j * onM Ψ (moveMonomialMatrix v m W b) j = onM Ψ (moveMonomialMatrix v m' W b) j * t j := by
  obtain ⟨D⟩ := nonempty_jetsOnAllBranches s.mem w
  filter_upwards [(intertwiner_iff s h).1 a, q, (D.jet o).2 Ψ i, h.choose_spec] with j a q r z
  have f : ∀ m, onM Ψ (moveMonomialMatrix v m W b) j = onM (D.mo o) (moveMonomialMatrix v m W b) j := fun m => by rw [onM, onM, r]
  refine mapC_inj ((S₁_unit (o := o) s.mem (FrameProductIndex v) j).mul_left_cancel ?_)
  dsimp only
  rw [f, f, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.2, D.sheet_intertwines_sheetMatrix, Matrix.mul_assoc, Matrix.mul_assoc, a.2, D.sheet_intertwines_sheetMatrix,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← shM_mul, ← shM_mul]
  exact congrArg (· * _) (shM_cg (funext fun σ => hat_cj _ _ _ (z.2 _ _).1 q W b))
omit [Fact l.Prime] in
theorem carrier_dist_property {ι : ExponentialSizeIndexSets c.b} {et r} (E : ScalePairCondition (c := c) et r) {a T : ComplexMatrixFamily ι ι} {t θ : Mat (fun _ => K) ι ι} (W : IsInvertibleWithSmallEntries et a) (tm : Tame et T)
    (h : ∀ᶠ j in c.UU, T j * a j = a j * (t j).map (algebraMap K ℂ) ∧ T j = (θ j).map (algebraMap K ℂ)) {x x' X X' : c.S.X ι} (m : c.S.op t x ∈ c.g.K.K et ι) (m' : x' ∈ c.g.K.K et ι)
    (e : E.act a (E.red x) = E.red X) (e' : E.act a (E.red x') = E.red X') : dist (c.S.op t x) x' ≤ dist (c.S.op θ X) X' := by
  have b := (W.2.1.mul (tm.mul W.1)).congr ((h.and W.2.2).mono fun j h => show _ = (t j).map (algebraMap K ℂ) by
    rw [h.1.1, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 h.2)])
  have f : E.act a (E.red (c.S.op t x)) = E.act T (E.act a (E.red x)) := by
    rw [← (E.act_mul _ _ tm W.1).2, act_congr E (tm.mul W.1) (h.mono fun _ h => h.1), (E.act_mul _ _ W.1 b).2, (E.act_red b (off_eq (.of_forall fun _ => rfl))).2]; rfl
  rw [← ((E.red_iso _).2 _ m _ m').1, ← (E.act_iso _ W.1).1.dist_eq, f, e, e', (E.act_red tm (off_eq (h.mono fun _ h => h.2))).2]
  exact ((E.red_lip _).1.dist_le_mul (c.S.op θ X) X').trans_eq (by simp)
omit [Fact l.Prime] in
theorem atom_carrier (J : c.Jets) (I : c.WindowInRange v) (T : Thin v e u) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (α : At (c := c) u M) (l₃ : Le' (c := c) 3 (u ·) α.et) {h} (qi : c.S.AsymptoticMatrixCondition (bA v K h))
    (tm : Tame (ι := (FrameProductIndex v).mul (c.Gx.mul α.o.ix)) (κ := (FrameProductIndex v).mul (c.Gx.mul α.o.ix)) α.et fun j => bA v ℂ h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ ℂ)) {t}
    (q : IsConstantInFlatFrames v α.z α.o (bA v ℂ h) t) (lw : IsLowMatrix α.m t) {w w'} {y y' : c.S.X (c.SideAuxiliaryType (P v) e)} {x x'} (d : Car u M w y) (d' : Car u M w' y')
    (V : c.bk.Val α.Ψ y x) (V' : c.bk.Val α.Ψ y' x') : dist (c.S.op t x) x' ≤ dist (c.S.op (bA v K h) (ind c.S w)) (ind c.S w') := by
  obtain ⟨F, O, W, se, -⟩ := J.at' v I e u M T L α
  have B := α.ok.2.2.2.2.2.2.1
  have b : ∀ᶠ j in c.UU, ((u * c.τ ^ 3) j : ℝ) ≤ 1 * α.et j := l₃.mono fun j a => by simpa using a
  have k := fun (y : c.S.X (c.SideAuxiliaryType (P v) e)) x (V : c.bk.Val α.Ψ y x) (z : y ∈ Lo (v := v) u e) => J.low _ α.mem _ e _ _ _ _ α.ok.2.1 F O α.ok.2.2.2.1 B y x V (Rc.boundCone_subset B 1 b _ z.2)
  have z := carrier_dist_property α.E W tm (θ := fun j => bA v K h j ⊗ₖ (1 : Matrix ((c.Gx.mul α.o.ix).ι j) _ K)) (q.mono fun j h => ⟨h.2.2, ((kron_map _ _).trans (congrArg (· ⊗ₖ _) (inducedMatrix_map₃ _ _ _))).symm⟩)
    ((lw _ B α.ok.2.2.2.1 x).2 (k _ _ V d.1)) (k _ _ V' d'.1) ((se y x V).symm.trans (d.2 α)) ((se y' x' V').symm.trans (d'.2 α))
  rw [← (c.lw.cp_iso (ν := c.Gx.mul α.o.ix) 1).dist_eq _ (ind c.S w'), ← Ca.operator_on_copy_one qi]
  exact z
variable (hH : NodeJetsHurwitzStatement) (hN : NodeJetsExist) (hD : DecompositionGroupKeepsClass) (hS : c.InvariantSheetMapsLow) (I : c.WindowInRange v)
include hH hN in
theorem exists_hurwitz_series_tau (h : Cov p) (O : Ord o m) : ∃ (F : TensorCoordinates₂ g δ (PS n K)) (N C : ℕ), N ≠ 0 ∧ toC ∘ F = (fun t => Φ.ser s.z (Φ.deRhamFormOfTensor s.e t)) ∧
    ∀ᶠ j in c.UU, ∀ σ y x, Hur (n * m j) (N ^ c.τ j) (C * c.wt (pw v 1) j) (toC (s.τ v p F j σ y x)) := by
  obtain ⟨F, N, u, N2, e, hF⟩ := s.hur hH hN
  obtain ⟨C, b⟩ := h.sum
  refine ⟨F, N ^ (n + 2 + 4 * c.lam), u + C + 3, by positivity, e, ?_⟩
  filter_upwards [b, O.log] with j b w σ y x
  have w₁ : N ^ lb (n * m j) ∣ (N ^ (n + 2 + 4 * c.lam)) ^ c.τ j := pow_mul N _ _ ▸ pow_dvd_pow _ w
  have w₂ : 2 ^ c.τ j ≤ (N ^ (n + 2 + 4 * c.lam)) ^ c.τ j := Nat.pow_le_pow_left (N2.trans (Nat.le_self_pow (by omega) _)) _
  generalize (N ^ (n + 2 + 4 * c.lam)) ^ c.τ j = L at w₁ w₂ ⊢
  have L0 : L ≠ 0 := (Nat.two_pow_pos _ |>.trans_le w₂).ne'
  obtain ⟨h₁, -, -, h₄, h₅, h₆, -⟩ := hH n (n * m j) L L0
  have z : ∀ a, Hur (n * m j) L a (0 : PS n ℂ) := fun a => by simpa using h₆ Unit ∅ 0 0 a 0 (by simp) (by simp)
  have f : ∀ a : Option _ → ℤ, ∑ t, |a t| ≤ (2 ^ c.τ j) ^ C → Hur (n * m j) L (u + C) (∑ t, a t • t.elim 1 (toC ∘ F)) := fun a q => h₆ _ _ _ _ _ _ (fun t _ => by
    cases t; exacts [h₅ _ _ _ _ h₁ (Nat.zero_le _) dvd_rfl L0, (hH n _ _ (by positivity)).2.2.2.2.1 _ _ _ _ (hF _ _) le_rfl w₁ L0])
    (q.trans (by exact_mod_cast Nat.pow_le_pow_left w₂ C))
  obtain ⟨i, i₁, J, B, G, d, d', r⟩ := exists_entry_eq_bounded_sum (Q := Hur (n * m j) L) h₁ h₄ (v := v) (h := (p j).at (toC ∘ F)) (z _)
    (fun r => ⟨fun r' => (at_ent _ (toC ∘ F) r).1 r' ▸ f _ ((b.1 r).1 r'), fun r' => (at_ent _ (toC ∘ F) r).2 r' ▸ f _ ((b.1 r).2 r')⟩) y.2 x.2
  change Hur _ _ _ ((s.τ v p F j σ).map toC y x)
  rw [s.τ_map, NodeClassWithJet.τ, kroneckerMap_apply, pm, mx]
  split_ifs; swap
  · exact (zero_mul (M₀ := PS n ℂ) _).symm ▸ z _
  have := h₆ J B 1 G _ (3 * i) d' (by
    simp only [Pi.one_apply, abs_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast d.trans (pow_mul L 3 i ▸ Nat.pow_le_pow_left (b.2.trans (Nat.pow_le_pow_left w₂ 3)) i))
  simp only [Pi.one_apply, _root_.one_smul] at this
  rw [one_mul, r]
  exact h₅ _ _ _ _ this (add_mul (u + C) 3 i ▸ Nat.mul_le_mul_left _ i₁) dvd_rfl L0
include hH hN hD hS I
theorem exists_intertwiner₂ (h : Cov p) (O : Ord o m) (L : Le' (c := c) 2 (c.wt (pw v 1) ·) (m ·)) : ∃ t, IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t ∧ IsLowMatrix m t := by
  obtain ⟨F, N, C, N0, e, hF⟩ := exists_hurwitz_series_tau (v := v) s hH hN h O
  have w : ∀ᶠ j in c.UU, C * c.wt (pw v 1) j ≤ m j ∧ c.τ j ^ 2 ≤ m j := by
    filter_upwards [L, c.τ_top.eventually_ge_atTop C, I.wt, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0] with j L a b d
    have L : c.wt (pw v 1) j * c.τ j ^ 2 ≤ m j := by exact_mod_cast L
    exact ⟨le_trans (mul_comm C _ ▸ Nat.mul_le_mul_left _ (a.trans (Nat.le_self_pow two_ne_zero _))) L,
      (Nat.le_mul_of_pos_left _ (b.1 ▸ Nat.mul_pos (pow_pos (v j).p.2.pos _) d)).trans L⟩
  obtain ⟨t, P', Q', a⟩ := hS s.z s.mem o (FrameProductIndex v) (s.τ v p F) m (fun j => C * c.wt (pw v 1) j) N (fun j => 3 * (m j * c.τ j ^ 3)) N0 O (w.mono fun j w => by
      dsimp only; rw [← mul_assoc (3 : ℝ)]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (by omega : m j + C * c.wt (pw v 1) j + c.τ j ^ 2 ≤ 3 * m j)) (by
    filter_upwards [w, O, hF, h.choose_spec] with j w O f z
    exact ⟨w.1.trans O.2.1, fun r a σ => by rw [NodeClassWithJet.τ, NodeClassWithJet.τ, s.isInvariantOnSheets_carrier hD j r a], fun σ => ⟨(isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (z.2 _ _).1), f σ⟩⟩)
  refine ⟨t, (intertwiner_iff s h).2 (a.mono fun j a => ⟨a.1, a.2.2.2.2.2.trans (congrArg (· * _) (shM_cg (funext fun σ => e ▸ s.τ_map _ _ _ _)))⟩), fun H B q x => ?_⟩
  have k := fun (θ : Mat (fun _ => 𝓞 K) (JetIndexSet (P v) o) (JetIndexSet (P v) o)) (z : ∀ᶠ j in c.UU, IsUnit (PeriodBoundConeSystems.up (θ j)) ∧ HasEntriesOfHouseLe (3 * (m j * c.τ j ^ 3)) (θ j)) => c.g.hK.int_mem H (JetIndexSet (P v) o) (JetIndexSet (P v) o) θ 3 B (Ca.quasiInvertible_of_isUnit (z.mono fun _ z => z.1))
    ((z.and q).mono fun j z a a' σ => (z.1.2 a a' σ).trans (Real.exp_le_exp.2 (by linarith [z.2])))
  have q₁ := Ca.quasiInvertible_of_isUnit (ι := JetIndexSet (P v) o) (a.mono fun _ a => a.1)
  have q₂ := Ca.quasiInvertible_of_isUnit (ι := JetIndexSet (P v) o) (a.mono fun _ a => a.2.1)
  refine (k P' (a.mono fun _ a => ⟨a.2.1, a.2.2.2.1⟩) _).symm.trans (.trans (Eq.to_iff (congrArg (· ∈ _) ?_)) (k Q' (a.mono fun _ a => ⟨a.2.2.1 ▸ a.2.1.mul a.1, a.2.2.2.2.1⟩) x))
  exact (c.lw.op_mul _ _ q₂ q₁ x).symm.trans (congrFun (Ca.opc (c.lw.qi_mul _ _ q₂ q₁) (a.mono fun _ a => a.2.2.1)) x)
variable (J : c.Jets) (hC : 2 * c.h ≤ c.C) (T : Thin v e u) {Ψ} (sd : Side o fun _ => m) (i : IsJet s.z o 0 Ψ) (a : Le' (c := c) 4 (u ·) (m ·)) (b : Le' (c := c) 4 (m ·) (M ·))
include hC T a
omit hH hN hD hS [Fact l.Prime] in
theorem m_num : ∀ᶠ j in c.UU, (c.wt (pw v 1) j : ℝ) * c.τ j ^ 2 ≤ m j ∧ c.b.H₀ j ^ 2 ≤ m j ∧ (u j : ℝ) ≤ m j ∧ (c.wt (pw v 1) j : ℝ) ≤ m j ∧ (1 : ℝ) ≤ c.τ j := by
  filter_upwards [T.ge I, T.H₀ hC I, a] with j w h a
  have p : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 w.2.2
  have q := (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ p)).trans a
  have r : (c.wt (pw v 1) j : ℝ) ≤ u j := Nat.cast_le.2 ((Nat.le_mul_of_pos_right _ w.2.2).trans w.2.1)
  exact ⟨(mul_le_mul r (pow_le_pow_right₀ p (by omega)) (by positivity) (by positivity)).trans a, h.trans q, q, r.trans q, p⟩
include sd i b
omit hH hN hD hS in
theorem at_of : ∃ et r E h, (⟨s.z, s.mem, o, m, Ψ, et, r, E, h⟩ : At (c := c) u M).m = m := by
  let et := fun j => max (c.b.H₀ j ^ 2) (m j * c.τ j ^ 3)
  let r := fun j => max (et j) (m j * c.τ j ^ 4)
  have k : ∀ᶠ j in c.UU, et j = m j * c.τ j ^ 3 ∧ r j = m j * c.τ j ^ 4 := (m_num I hC T a).mono fun j a =>
    have b : et j = _ := max_eq_right (a.2.1.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ a.2.2.2.2)))
    ⟨b, max_eq_right (b.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.2.2.2.2 (by omega)) (Nat.cast_nonneg _)))⟩
  have B : Bud c.b et := fun _ => le_max_left _ _
  have q : ∀ j, et j ≤ r j := fun _ => le_max_left _ _
  have z : Lil c.b et r := littleO_of_eventually_le (fun j => (sq_nonneg _).trans (B j)) 1 (k.mono fun j a => ⟨by rw [a.1, a.2]; exact le_of_eq (by ring),
    lt_of_lt_of_le (by have := c.b.ge j; positivity) ((B j).trans (q j))⟩)
  obtain ⟨E⟩ := one_complex_place _ _ _ _ _ c.g.m c.g.hK _ et r c.I_mem B q z
  exact ⟨et, r, E, ⟨sd, i, a, .of_forall fun _ => le_max_right _ _, z, (k.and b).mono fun j a => by rw [pow_zero, mul_one, a.1.2]; exact a.2, B, q⟩, rfl⟩
include J
theorem intertwiner_carrier (h : Cov p) (L : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam)) (q : IsConstantInFlatFrames v s.z o (s.bA v ℂ p) t) {w w'} {y y' : c.S.X (c.SideAuxiliaryType (P v) e)} {x x'} (d : Car u M w y) (d' : Car u M w' y')
    (V : c.bk.Val Ψ y x) (V' : c.bk.Val Ψ y' x') : dist (c.S.op t x) x' ≤ dist (c.S.op (s.bA v K p) (ind c.S w)) (ind c.S w') := by
  obtain ⟨et, r, E, ok, -⟩ := at_of s I hC T sd i a b
  have O : Ord o m := (J.at' v I e u M T L ⟨s.z, s.mem, o, m, Ψ, et, r, E, ok⟩).2.1
  have N := (m_num I hC T a).and ok.2.2.2.1
  obtain ⟨t', q', lw⟩ := exists_intertwiner₂ s hH hN hD hS I h O (N.mono fun _ a => a.1.1)
  have l₁ : Le' (c := c) 3 (c.wt (pw v 1) ·) et := N.mono fun j a => (mul_le_mul_of_nonneg_right a.1.2.2.2.1 (pow_nonneg (Nat.cast_nonneg _) _)).trans a.2
  have l₂ : Le' (c := c) 1 (c.b.H₀ · ^ 2) et := N.mono fun j a => (mul_le_mul a.1.2.1 (pow_le_pow_right₀ a.1.2.2.2.2 (by omega)) (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)).trans a.2
  have l₃ : Le' (c := c) 3 (u ·) et := N.mono fun j a => (mul_le_mul_of_nonneg_right a.1.2.2.1 (pow_nonneg (Nat.cast_nonneg _) _)).trans a.2
  obtain ⟨qi, tm⟩ := inducedMatrix_tame h s.e E (c.Gx.mul o.ix) l₁ l₂
  rw [Ca.opc (θ := t) (θ' := t') (Ca.quasiInvertible_of_isUnit (q.mono fun _ a => a.1)) (q.uniq q' (.of_forall fun _ => rfl))]
  exact atom_carrier J I T L ⟨s.z, s.mem, o, m, Ψ, et, r, E, ok⟩ l₃ qi tm q' lw d d' V V'
end Cx
open Cx
theorem sdsStmt_of (hH : NodeJetsHurwitzStatement) (hN : NodeJetsExist) (hD : DecompositionGroupKeepsClass) (hS : InvariantSheetMapsStatement) (hJ : JetProperty) (hR : PartsDef34) : IndexMapProposition := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [hS k A dg 𝒮 𝒮₁, hJ k A dg 𝒮 𝒮₁, hR k A dg 𝒮 𝒮₁] with C hS hJ hR K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ v I
  have hS := hS _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  have J := hJ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  exact ⟨fun s _ _ _ => exists_intertwiner₂ s hH hN hD hS I, fun _ _ _ _ _ _ => IsConstantInFlatFrames.uniq, fun _ _ _ _ _ _ => IsConstantInFlatFrames.mul, fun z hz o h u => ((u.1.and ((J.both v I h u.1).2.2 u z o)).mono fun j a =>
      ⟨((isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (Ca.lin_unit (a.1 _).1))).kronecker isUnit_one, isUnit_reading hz j, by rw [kron_map, both_hom]; exact a.2.eq.symm⟩),
    fun _ _ => blockAction_mul, fun _ _ => inducedMatrix_linear, fun i => ⟨cov_col i, fun s _ _ => is_iff s i⟩, fun s _ _ _ _ _ _ _ W a h i q => intertwine_moveMonomialMatrix s h i q W a,
    fun s _ _ _ _ _ _ _ _ _ _ _ _ _ _ h T L sd i a b q => intertwiner_carrier s hH hN hD hS I J (e₄ ▸ e₅) T sd i a b h L q,
    fun s i _ => atom_column (hR _ _ _ c.toRc e₁ e₂ e₃ e₄) I s.e i⟩

end TranscendenceDegreeOne.E
