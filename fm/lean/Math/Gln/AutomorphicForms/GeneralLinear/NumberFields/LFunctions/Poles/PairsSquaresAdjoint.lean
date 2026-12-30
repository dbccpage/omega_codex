import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Poles.Lemmas

open NumberField Filter RamanujanSelberg Matrix Complex
open ModelCorollaries.Statement (Rep HasSharpMean Corresponds InHalfPlane fixed mat isChar_mat)
open Automorphic (IsChar)
open SteinbergRankThree.Full.Input (Mean)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Link.LFunctionPoles₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

namespace Pairs
section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {n n' : ℕ} {ρ : Rep Γ n} {σ : Rep Γ n'} {η : Γ → ℂ}

theorem isChar_dual (ρ : Rep Γ n) (c : IsChar 1 η) : IsChar n fun w => conj (ρ w).1.trace * η w := ((isChar_mat ρ).star.mul c).of_eq (mul_one _) fun _ => rfl

theorem half (i : ST.Irr σ) (c : IsChar 1 η) (h : ¬Mean (fun w => (ρ w).1.trace * (σ w).1.trace * conj (η w)) 0) :
    n' ≤ n ∧ (n' = n → ∀ w, (σ w).1.trace = conj (ρ w).1.trace * η w) := by
  obtain ⟨ρ', e⟩ := ST.exists_rep (isChar_dual ρ c)
  obtain ⟨M, m, k⟩ := ModelCorollaries.Statement.IsIrreducible.meets i (ModelCorollaries.Statement.mat_inv ρ') (by
    convert h using 3 with w
    rw [ModelCorollaries.Statement.mat_apply, e, map_mul, conj_conj]; ring)
  refine ⟨by simpa [m] using (rank_mul_le_left M Mᴴ).trans M.rank_le_width, fun q w => ?_⟩
  subst q
  rw [← e, ← Matrix.mul_one (σ w).1, ← m, ← Matrix.mul_assoc, k, trace_mul_cycle, mul_eq_one_comm.1 m, Matrix.one_mul, ModelCorollaries.Statement.mat_apply]

theorem dual (i : ST.Irr ρ) (i' : ST.Irr σ) (c : IsChar 1 η) (h : ¬Mean (fun w => (ρ w).1.trace * (σ w).1.trace * conj (η w)) 0) (w : Γ) :
    (σ w).1.trace = conj (ρ w).1.trace * η w :=
  (half i' c h).2 ((half i' c h).1.antisymm (half (ρ := σ) i c (by convert h using 4; ring)).1) w

theorem irr_smul {σ : Rep Γ n} (i : ST.Irr ρ) (c : IsChar 1 η) (e : ∀ w, (σ w).1 = η w • (ρ w).1) : ST.Irr σ :=
  ⟨i.1, fun V h => i.2 V fun g x hx => (V.smul_mem_iff (s := η g) (norm_ne_zero_iff.1 (by simp [(Automorphic.isChar_one_iff.1 c).2.1]))).1 (by simpa only [e, smul_mulVec] using h g x hx)⟩

theorem mean_odd {f : Γ → ℂ} {m : ℂ} (h : Mean f m) {z : Γ} (e : ∀ w, f (w * z) = -f w) : m = 0 := by
  obtain ⟨ι, s, c, g, -, k⟩ := h
  have a := k 1 z
  have b := k 1 1
  simp only [e, mul_neg, Finset.sum_neg_distrib, mul_one] at a b
  linear_combination (-a - b) / 2
end

theorem sum_sym2 {ι : Type} (x : ι → ℂ) (m : Multiset ι) :
    (m.sym2.map fun s => ((Sym2.equivSym ι s).1.map x).prod).sum + (LanglandsGroupTheory.Statement.exterior 2 (m.map x)).sum = (m.map x).sum ^ 2 := by
  have e (a b : ι) : ((Sym2.equivSym ι s(a, b)).1.map x).prod = x a * x b := by
    rw [show (Sym2.equivSym ι s(a, b)).1 = {a, b} from rfl]; simp
  induction m using Multiset.induction_on with
  | empty => simp [LanglandsGroupTheory.Statement.exterior, show (0 : Multiset ι).sym2 = 0 from rfl, Multiset.powersetCard_zero_right 1]
  | cons z m ih =>
    simp only [LanglandsGroupTheory.Statement.exterior, Multiset.sym2_cons, Multiset.map_cons, Multiset.powersetCard_cons, Multiset.powersetCard_one, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
      Function.comp_def, e, Multiset.sum_cons, Multiset.prod_cons, Multiset.prod_singleton, Multiset.sum_map_mul_left] at ih ⊢
    linear_combination ih

theorem sum_squares (a : Multiset ℂ) : (LanglandsGroupTheory.Statement.symmetric 2 a).sum + (LanglandsGroupTheory.Statement.exterior 2 a).sum = a.sum ^ 2 := by
  have := sum_sym2 (fun z : a.ToType => z.1) Finset.univ.val
  rw [← Finset.sym2_val, Finset.sym2_univ, show Finset.univ.val.map (fun z : a.ToType => z.1) = a from Multiset.map_univ_coe a] at this
  rw [← this]
  congr 1
  exact (Fintype.sum_equiv (Sym2.equivSym _) _ _ fun _ => rfl).symm
end Pairs
open Pairs

variable {K : Type} [Field K] [NumberField K] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow}
  {N : GaussianFoundations.Integers.Cover Θ Z} {Λ : LanglandsGroupTheory.Labels N K} {d : ℕ}

theorem Pairs.scalar (k : PoleHypotheses Λ) {ρ : Rep Λ.group d} (i : ST.Irr ρ) : ∃ (z : ℝ → Λ.group) (τ : ℝ), ∀ y, Z.pos (z y) = y ∧ (ρ (z y)).1 = expImaginary τ y • 1 :=
  have ⟨F, p, _⟩ := k.flow
  have ⟨τ, e⟩ := k.oneParameterFrequencies₂ _ d ρ F.z F.z.continuous F.z_add F.comm i.1 (ModelCorollaries.Statement.IsIrreducible.schur i)
  ⟨F.z, τ, fun y => ⟨(p _).symm.trans (F.pos_z y), e y⟩⟩

theorem Pairs.po (k : PoleHypotheses Λ) {γ : Sys K} {ψ : Pl K → ℂ} (h : LanglandsGroupTheory.Represents Θ γ) (h' : LanglandsGroupTheory.Represents Θ fun v : Pl K => {ψ v}) : ∃ T, IsRepresentedWithPartialPoles Θ (SatakeSystemBackground.tw γ ψ) T :=
  have r : LanglandsGroupTheory.Represents Θ (SatakeSystemBackground.tw γ ψ) := (h.tensor h').congr (.of_forall fun v => by simp [LanglandsGroupTheory.Statement.tensor, SatakeSystemBackground.tw, SProd.sprod, Multiset.product, Multiset.bind_singleton])
  have ⟨d, ρ, c⟩ := k.rep _ r
  (k.part d ρ _ c).imp fun _ p => ⟨r, p.1⟩

theorem s_pairs (k : PoleHypotheses Λ) : St_pairs Λ := by
  rintro a b ⟨n, ρ, i, c⟩ ⟨n', σ, i', c'⟩
  obtain ⟨π, e, p⟩ := exists_of_char ((isChar_mat ρ).mul (isChar_mat σ)) (γ := fun v => ten (a v) (b v))
    (((corresponds_iff.1 c).and (corresponds_iff.1 c')).mono fun v h w f j => by rw [ten, FunctorialLifts₂.powerSum_tensor₅, ← h.1 w f, ← h.2 w f]; rfl)
  obtain ⟨T, t, ct⟩ := k.part _ π _ p
  have m (u : ℝ) : Mean (fun w => (ρ w).1.trace * (σ w).1.trace * conj (expImaginary u (Z.pos w))) (T.count u) := by simpa only [e, conj_expImaginary, Pi.mul_apply] using (ct u).1
  have A {u : ℝ} (h : u ∈ T) := dual i i' (isChar_pos u) fun z => by simpa [h] using (m u).unique z
  have B {u : ℝ} (h : ∀ w, (σ w).1.trace = conj (ρ w).1.trace * expImaginary u (Z.pos w)) : T.count u = 1 := by
    refine Nat.cast_eq_one (R := ℂ).1 ((m u).unique ?_)
    convert i.mean using 2 with w
    rw [h, conj_expImaginary, ST.traceNormSq]
    linear_combination (ρ w).1.trace * conj (ρ w).1.trace * expImaginary_neg_mul_self u (Z.pos w)
  refine ⟨T, ⟨p.represents, t⟩, ?_, fun u => ?_⟩
  · rcases T.empty_or_exists_mem with rfl | ⟨u, h⟩
    · simp
    obtain ⟨z, τ, s⟩ := scalar k i
    refine (Multiset.count_eq_card.2 fun u' h' => expImaginary_inj fun y => ?_).ge.trans (B (A h)).le
    simpa [(s y).1, (s y).2, expImaginary_ne_zero, i.1.ne'] using (A h (z y)).symm.trans (A h' (z y))
  obtain ⟨ρ', e', p'⟩ := exists_of_char (isChar_dual ρ (isChar_pos u)) (γ := fun v => (a v).map (conj · * expImaginary u (lg v))) ((corresponds_iff.1 c).mono fun v h w f j => by
    rw [h w f, (isChar_pos u).map_pow w j, frob_pos f, ← FunctorialLifts₂.ps_conj]; simp [FunctorialLifts₂.ps, mul_pow, Multiset.sum_map_mul_right])
  exact ⟨fun h => c'.unique (corresponds_iff.2 (by simpa only [A h, e'] using corresponds_iff.1 p')),
    fun h => Multiset.count_pos.1 (B fun w => (c'.trace_eq p' (h.mono fun v => congrArg _) w).trans (e' w)).ge⟩

theorem s_squares (k : PoleHypotheses Λ) : St_squares Λ := by
  rintro a ψ ⟨n, ρ, i, c⟩ h
  obtain ⟨T, t⟩ := po k (c.represents.symmetric 2) h
  obtain ⟨T', t'⟩ := po k (c.represents.exterior 2) h
  obtain ⟨d, χ, x⟩ := k.rep _ h
  obtain ⟨σ, e⟩ := ST.CompactGroupLaw.exists_smul ρ (ST.CompactGroupLaw.isChar_det χ)
  obtain ⟨S, s, o⟩ := s_pairs k a (SatakeSystemBackground.tw a ψ) ⟨n, ρ, i, c⟩ ⟨n, σ, irr_smul i (ST.CompactGroupLaw.isChar_det χ) e, (c.and x).mono fun v q => ⟨q.1.1, fun w f => by
    simp only [e, ST.roots_smul, q.1.2 w f, det_eq_prod_roots_charpoly, q.2.2 w f, Multiset.prod_singleton, SatakeSystemBackground.tw, mul_comm]⟩⟩
  refine ⟨T, T', t, t', k.sums.unique _ _ _ s.2.primes (k.sums.congr _ _ _ (k.sums.add _ _ _ _ t.2.primes t'.2.primes) (.of_forall fun v => ?_)) ▸ o⟩
  simp only [SatakeSystemBackground.tw, ten, Pi.add_apply, Multiset.sum_bind, Multiset.map_map, Function.comp_def, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, Multiset.map_id']
  linear_combination sum_squares (a v) * ψ v

theorem s_adjoint (k : PoleHypotheses Λ) : St_adjoint Λ := by
  rintro a ⟨n, ρ, i, c⟩
  obtain ⟨m, d, h, x⟩ := SteinbergRankThree.Full.Input.exists_mean (ST.isChar_traceNormSq ρ)
  rw [h.unique i.mean] at x
  obtain ⟨T₀, t₀, -⟩ := k.part _ ρ _ c
  obtain ⟨π, e, p⟩ := exists_of_char x (γ := fun v => (ten (a v) (SatakeSystemBackground.cj a v)).erase 1) (((corresponds_iff.1 c).and (c.card.and t₀.bounded)).mono fun v q w f j => by
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (i.1.trans_eq q.2.1.symm)
    have : (1 : ℂ) ∈ ten (a v) (SatakeSystemBackground.cj a v) := Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem _ hz, by simp [mul_conj', q.2.2 z hz]⟩⟩
    rw [ST.traceNormSq, q.1 w f, ← FunctorialLifts₂.ps_conj, ← FunctorialLifts₂.powerSum_tensor₅, sub_eq_iff_eq_add']
    exact (congrArg (FunctorialLifts₂.ps j) (Multiset.cons_erase this)).symm.trans (by simp [FunctorialLifts₂.ps]))
  obtain ⟨T, t, ct⟩ := k.part _ π _ p
  refine ⟨p.represents, (Multiset.ext.2 fun u => Nat.cast_eq_zero (R := ℂ).1 ?_ : T = 0) ▸ t⟩
  rcases eq_or_ne u 0 with rfl | ne
  · have o : Mean (fun _ : Λ.group => (1 : ℂ)) 1 := ⟨Unit, Finset.univ, 1, 1, by simp, by simp⟩
    refine add_eq_right.1 (((ct 0).1.add o).unique ?_)
    convert i.mean using 1
    funext w
    simp [e]
  obtain ⟨z, τ, s⟩ := scalar k i
  refine mean_odd (ct u).1 (z := z (Real.pi / -u)) fun w => ?_
  rw [e, e]
  simp only [ST.traceNormSq_eq_norm_trace_sq, Subgroup.coe_mul, Z.pos_mul, expImaginary_add_right, (s _).1, wv_pi_div_eq_neg_one (neg_ne_zero.2 ne), map_mul, Submonoid.coe_mul, (s _).2]
  simp [norm_expImaginary]

end GeneralLinearForms.Link.LFunctionPoles₂
