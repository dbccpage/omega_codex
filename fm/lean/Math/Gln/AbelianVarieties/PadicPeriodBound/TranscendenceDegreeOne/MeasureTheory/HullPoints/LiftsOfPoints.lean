import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.GridValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.TaylorCoefficients
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ReductionHeights

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc variableMap₂ FunOf Indep)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx Tri)
open PeriodBoundJetGap (Fld)
open MvPolynomial
namespace To
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ ν ν' o : ExponentialSizeIndexSets b} {P : Type} [Fintype P] [DecidableEq P]
theorem tri_of {k ι κ : Type} [Zero k] {d' : κ → ℕ} {d : ι → ℕ} {t : Matrix κ ι k} (h : ∀ a c, t a c ≠ 0 → d' a = d c) : Tri d' d t t := fun a c =>
  ⟨fun l => by_contra fun n => l.ne (h a c n), by split_ifs with e; exacts [rfl, by_contra fun n => e (h a c n)]⟩
theorem fb {f : ∀ j, ι.ι j → μ.ι j} (g : Rg G μ) : IsConstantOnFibres (ι := ι) (fun j a => (equivFin _ (f j a) : ℕ)) fun j a => g j (f j a) := fun j _ _ e =>
  congrArg (g j) ((equivFin _).injective (Fin.ext e))
abbrev tw (S : UltrafilterModuleSystem b R G) (f : ∀ j, ι.ι j → μ.ι j) (g : Rg G μ) : S.X ι → S.X ι := S.gr (fun j a => (equivFin _ (f j a) : ℕ)) fun j a => g j (f j a)
theorem tw_op {f : ∀ j, ι.ι j → μ.ι j} {f' : ∀ j, κ.ι j → μ.ι j} (g : Rg G μ) {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (h : ∀ j a c, t j a c ≠ 0 → f' j a = f j c) (x) :
    tw S f' g (S.op t x) = S.op t (tw S f g x) :=
  (moduleSystemLawsStatement_holds _ _ _ S).gr_op _ _ _ _ t t (fb g) (fb g) q (.of_forall fun j => ⟨tri_of fun a c n => by rw [h j a c n], fun a c n => by rw [h j a c n]⟩) x
theorem twist_copy (g s s' : Rg G μ) (r : ∀ j, G j) (h : ∀ j q, g j q * s j q = s' j q * r j) (x : S.X ι) :
    tw S (ι := ι.mul μ) (fun _ a => a.2) g (S.cp s x) = S.cp s' (S.ren r x) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have := L.grading_rename_compat 0 1 r 1 x fun _ _ _ _ => rfl
  rw [L.gr_zero, L.rename_one₂ 1 (.of_forall fun _ => rfl)] at this
  rw [this]
  exact L.grading_copies_compat _ _ _ _ _ _ (fun _ _ _ _ => rfl) (fb g) (fun _ _ _ _ => by simp) (fun j _ q => by simpa using h j q) x
theorem tw_one (f : ∀ j, ι.ι j → μ.ι j) (g : Rg G μ) (x : S.X ι) : tw S (ι := ι.mul o) (fun j a => f j a.1) g (S.cp 1 x) = S.cp 1 (tw S f g x) :=
  (moduleSystemLawsStatement_holds _ _ _ S).grading_copies_compat _ _ _ _ 1 1 (fb g) (fb (ι := ι.mul o) (f := fun j a => f j a.1) g) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ => by simp) x
theorem auxiliary_matrix_admissible : S.AsymptoticMatrixCondition (swM R ι ν μ) := (moduleSystemLawsStatement_holds _ _ _ S).quasiIso_of_unit _ (swM R ι μ ν) (.of_forall fun j => by
  constructor <;> ext x y <;> simp [swM, mx, mul_apply, one_apply])
theorem transfer (W : S.ValLaws P) (a : BoxSides b P) (θ : PM R P (κ.mul μ) ι) (sm : a.HasLittleODegrees θ) (x : S.X ι) (s : Rg G μ) (r : ∀ j, G j) (ψ : PolynomialModuleFamily R P ν) (ψ' : PolynomialModuleFamily R P ν')
    {z z'} (q : S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := (κ.mul μ).mul ν) fun j => atM (ψ j) (θ j)) (q' : S.AsymptoticMatrixCondition (ι := ι.mul ν') (κ := (κ.mul μ).mul ν') fun j => atM (ψ' j) (θ j))
    (e : S.op (ι := ι.mul ν) (fun j => atM (ψ j) (θ j)) (S.cp 1 x) = S.op (swM R κ ν μ) (S.cp s z))
    (e' : S.op (ι := ι.mul ν') (fun j => atM (ψ' j) (θ j)) (S.cp 1 x) = S.op (swM R κ ν' μ) (S.cp s z')) (w : Mat R ν' o)
    (f : S.AsymptoticMatrixCondition (ι := ((κ.mul μ).mul a.ix).mul o) (κ := (κ.mul μ).mul ν') fun j => cyc _ _ (ψ' j) (w j)) (h : S.ren r z' = z') : S.ren r z = z := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  obtain ⟨m, v⟩ := W.op a θ _ (S.cp 1 x) sm (fun _ => rfl) (W.qi a ψ θ sm q)
  have m₀ := (W.const a ψ x).1
  have m := m.2 m₀
  generalize S.op (ι := ι.mul a.ix) (κ := (κ.mul μ).mul a.ix) (fun j => truncatedMulMatrix _ _ (θ j)) (S.cp 1 x) = U at m v
  have k : ∀ ν (z : S.X (κ.mul ν)) (r : ∀ j, G j), tw S (ι := (κ.mul μ).mul ν) (fun _ a => a.1.2) (fun j q => s j q * r j * (s j q)⁻¹) (S.op (swM R κ ν μ) (S.cp s z)) =
      S.op (swM R κ ν μ) (S.cp s (S.ren r z)) := fun ν z r => (tw_op (ι := (κ.mul ν).mul μ) (f := fun _ a => a.2) _ auxiliary_matrix_admissible (fun j a c n => by
        rw [show a = ((c.1.1, c.2), c.1.2) from by_contra fun e => n (if_neg e)]) _).trans (congrArg _ (twist_copy _ _ _ _ (fun _ _ => by simp) _))
  have u : ∀ r, S.ren r z' = z' → tw S (ι := (κ.mul μ).mul a.ix) (fun _ a => a.1.2) (fun j q => s j q * r j * (s j q)⁻¹) U = U := fun r h =>
    (L.cp_iso (ν := o) 1).1.injective ((L.op_iso _ f).1.1.injective (by
      have := k _ z' r
      rw [h, ← e', ← (W.const a ψ' x).2, ← v ψ' m₀ q', W.full a ψ' w _ _ (fun _ => rfl) f m,
        tw_op (ι := ((κ.mul μ).mul a.ix).mul o) (f := fun _ a => a.1.1.2) _ f fun j a c n => by rw [by_contra fun e : a.1 ≠ c.1.1 => n (if_neg e)]] at this
      rwa [tw_one (ι := (κ.mul μ).mul a.ix) (fun _ a => a.1.2)] at this))
  have := (W.gr a ψ _ _ _ (fb (ι := κ.mul μ) (f := fun _ a => a.2) fun j q => s j q * r j * (s j q)⁻¹) m).2 (by
    simpa only [tw, Pi.one_apply, mul_one, mul_inv_cancel, Pi.one_def] using u 1 (L.rename_one₂ 1 (.of_forall fun _ => rfl) _))
  rw [show S.gr _ _ _ = _ from u r h, v ψ m₀ q, (W.const a ψ x).2, e] at this
  exact ((L.cp_iso s).1.injective ((L.op_iso _ auxiliary_matrix_admissible).1.1.injective (this.trans (k _ z r)))).symm
end

theorem chi {L : Type} [Field L] [NumberField L] (v : Plc L) (d : Nat.card v.k = v.p.1) (w : ℕ) :
    ∃ χ : 𝓞 L →+* ZMod (v.p.1 ^ w), ∀ x, χ x = 0 ↔ x ∈ v.I ^ w := by
  have := Fact.mk v.p.2
  have n : Nat.card (𝓞 L ⧸ v.I ^ w) = v.p.1 ^ w := by
    rw [← d, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow]; rfl
  have : Finite (𝓞 L ⧸ v.I ^ w) := Nat.finite_of_card_ne_zero (n ▸ (pow_pos v.p.2.pos w).ne')
  have := Fintype.ofFinite (𝓞 L ⧸ v.I ^ w)
  rw [Nat.card_eq_fintype_card] at n
  have I0 : v.I ≠ ⊥ := fun e => v.p.2.ne_zero (by simpa [e] using v.mem)
  obtain ⟨J, hJ⟩ := Ideal.dvd_span_singleton.2 v.mem
  have := charP_of_prime_pow_injective _ _ _ n fun i l e => l.antisymm (not_lt.1 fun l' => v.unr (by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.dvd_span_singleton, ← Ideal.span_singleton_pow, hJ, mul_pow] at e
    rw [← Ideal.dvd_span_singleton, hJ, sq]
    exact mul_dvd_mul_left _ ((Ideal.prime_of_isPrime I0 v.max.isPrime).dvd_of_dvd_pow
      ((mul_dvd_mul_iff_left (pow_ne_zero i I0)).1 ((pow_succ v.I i ▸ pow_dvd_pow _ l').trans e)))))
  exact ⟨(ZMod.ringEquiv _ n).symm.toRingHom.comp (Ideal.Quotient.mk _), fun x => by simp [Ideal.Quotient.eq_zero_iff_mem]⟩
theorem lift {L V : Type} [Field L] [NumberField L] (v : Plc L) (d : Nat.card v.k = v.p.1) {w : ℕ} (w0 : w ≠ 0) {N : 𝓞 L} (n : v.ρ N ≠ 0) (a : V → 𝓞 L) :
    ∃ s : V → ℤ, (∀ u, v.ρ (a u) = v.ρ N * s u) ∧ ∀ F : MvPolynomial V ℤ, aeval (fun u => (N : L)⁻¹ * a u) F = 0 → ((eval s F : ℤ) : ZMod (v.p.1 ^ w)) = 0 := by
  obtain ⟨χ, h⟩ := chi v d w
  have r : ∀ x, χ x = 0 → v.ρ x = 0 := fun x e => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_le_self w0 ((h x).1 e))
  obtain ⟨y, i, hi, e⟩ := v.max.exists_inv (mt Ideal.Quotient.eq_zero_iff_mem.2 n)
  have u : IsUnit (χ N) := by
    have : IsNilpotent (χ i) := ⟨w, by rw [← map_pow]; exact (h _).2 (Ideal.pow_mem_pow hi w)⟩
    refine isUnit_of_mul_isUnit_right (x := χ y) ?_
    rw [← map_mul, eq_sub_of_add_eq e, map_sub, map_one]; exact this.isUnit_one_sub
  have N0 : (N : L) ≠ 0 := fun z => n (by rw [show N = 0 by simpa using z, map_zero])
  choose s hs using fun x => ZMod.intCast_surjective (n := v.p.1 ^ w) (u.unit⁻¹.1 * χ (a x))
  have t : ∀ x, χ N * s x = χ (a x) := fun x => by rw [hs, ← mul_assoc, u.mul_val_inv, one_mul]
  refine ⟨s, fun x => by have := r (a x - N * s x) (by simp [t]); rwa [map_sub, map_mul, map_intCast, sub_eq_zero] at this, fun F z => ?_⟩
  have : ∃ (m : ℕ) (x : 𝓞 L), (N : L) ^ m * aeval (fun u => (N : L)⁻¹ * a u) F = x ∧ χ N ^ m * (eval s F : ℤ) = χ x := by
    clear z
    induction F using MvPolynomial.induction_on with
    | C c => exact ⟨0, c, by simp, by simp⟩
    | add F F' p p' =>
      obtain ⟨m, x, p, q⟩ := p
      obtain ⟨m', x', p', q'⟩ := p'
      exact ⟨m + m', N ^ m' * x + N ^ m * x', by push_cast [← p, ← p', map_add]; ring, by simp only [map_add, map_mul, map_pow, ← q, ← q']; push_cast; ring⟩
    | mul_X F i p =>
      obtain ⟨m, x, p, q⟩ := p
      exact ⟨m + 1, x * a i, by push_cast [← p, map_mul, aeval_X]; field_simp; ring, by simp only [map_mul, eval_X, ← q, ← t]; push_cast; ring⟩
  obtain ⟨m, x, p, q⟩ := this
  rw [z, mul_zero] at p
  rw [show x = 0 by simpa using p.symm, map_zero] at q
  exact (u.pow m).mul_right_eq_zero.1 q
theorem norm_eval {L P : Type} [Field L] [Fintype P] (f : MvPolynomial P (𝓞 L)) (s : L →+* ℂ) {M : ℝ} {Q D : ℕ} (Q0 : 0 < Q) (d : f.totalDegree ≤ D)
    (h : ∀ m, ‖s (f.coeff m)‖ ≤ M) (p : P → ℕ) (l : ∀ i, p i ≤ Q) : ‖s (eval (fun i => (p i : 𝓞 L)) f)‖ ≤ M * ((D + 1) ^ card P * Q ^ D : ℕ) := by
  have c : f.support.card ≤ (D + 1) ^ card P := (Finset.card_le_card_of_injOn (t := piFinset fun _ => Finset.range (D + 1)) (⇑) (fun m a => by
    simpa using fun i => ((monomial_le_degreeOf i a).trans (degreeOf_le_totalDegree _ _)).trans d) fun _ _ _ _ => DFunLike.coe_injective.eq_iff.1).trans_eq (by simp)
  have M0 := (norm_nonneg _).trans (h 0)
  change ‖(s.comp (algebraMap (𝓞 L) L)) _‖ ≤ _
  rw [eval_eq', map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * (Q ^ D : ℕ)) fun m a => ?_).trans ?_)
  · rw [map_mul, norm_mul]
    refine mul_le_mul (h m) ?_ (norm_nonneg _) M0
    simp only [← Nat.cast_pow, ← Nat.cast_prod, map_natCast, Complex.norm_natCast, Nat.cast_le]
    refine (Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (l i) _).trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact Nat.pow_le_pow_right Q0 (le_trans (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]) ((le_totalDegree a).trans d))
  · rw [nsmul_eq_mul, mul_left_comm, ← Nat.cast_mul]; gcongr
theorem taylorCoeff_mul₃ {V : Type} [Fintype V] {n : ℕ} (s : V → ℤ) (g G : MvPolynomial V ℤ) (α : V → Fin n) : eval s (hd (mon α) (g * G)) =
    ∑ γ : V → Fin n, (if γ ≤ α then eval s (hd (mon α - mon γ) g) else 0) * eval s (hd (mon γ) G) := by
  simp only [hd, map_mul, coeff_mul, map_sum, ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun γ _ => (mon α - mon γ, mon γ)) (fun γ m => Finset.HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le fun u => (Finset.mem_filter.1 m).2 u))
    (fun _ _ _ _ e => Vl.mon_inj.1 (congrArg Prod.snd e)) (fun x m => ?_) fun _ _ => rfl
  have e := Finset.HasAntidiagonal.mem_antidiagonal.1 m
  have l : ∀ u, x.2 u ≤ α u := fun u => (Nat.le_add_left _ _).trans_eq (DFunLike.congr_fun e u)
  have : mon (e := fun _ => n) (fun u => ⟨x.2 u, (l u).trans_lt (α u).2⟩) = x.2 := Finsupp.ext fun _ => rfl
  exact ⟨fun u => ⟨x.2 u, (l u).trans_lt (α u).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, l⟩, Prod.ext (by rw [this, ← e]; simp) this⟩
end To

end TranscendenceDegreeOne.E
