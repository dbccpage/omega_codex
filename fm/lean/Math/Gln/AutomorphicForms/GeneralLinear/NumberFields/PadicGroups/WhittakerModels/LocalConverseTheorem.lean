import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.FittingRepresentations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Completeness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

namespace WhittakerLocalConverseTheorem
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Pairs GeneralLinearForms.Main.Top
open GeneralLinearForms.RankinSelbergDefinitions (IsUnipotentFromRow transposeInverse₃ up lastRow₄)
theorem generate {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {T : GL (Fin (n + 1)) F → Prop} (mul : ∀ g h, T g → T h → T (g * h)) (h : ∀ g, IsUnipotentFromRow n g → T g ∧ T (transposeInverse₃ g)) (g) : T g := by
  have M := reductionTheory_matrix_holds F (n + 1)
  have one (g : GL (Fin (n + 1)) F) (e : g.val (.last n) (.last n) = 1) : T g := by
    let y := GeneralLinearGroup.mkOfDetNeZero (updateRow 1 (.last n) (g.val (.last n))) (by rw [← cramer_transpose_apply]; simp [e])
    have a : IsUnipotentFromRow n (transposeInverse₃ y⁻¹) := fun a b c _ => by
      obtain rfl := Fin.last_le_iff.1 (show Fin.last n ≤ a from c)
      by_cases d : b = .last n <;> simp [transposeInverse₃, y, d, e, eq_comm]
    rw [← inv_mul_cancel_right g y]
    refine mul _ _ (h _ (((M.z0 _).2.2.2.2.2.1 n.succ_pos).2 ?_)).1 (h _ ((M.qs n).2.2 _ a)).2
    rw [← mul_inv_cancel y, lastRow_mul₂, lastRow_mul₂, lastRow_succ, lastRow_succ]; simp [y]
  have step (g : GL (Fin (n + 1)) F) i j (ne : i ≠ j) c (a : T (g * GeneralLinearGroup.transvection i j ne c)) : T g :=
    mul_inv_cancel_right g _ ▸ mul _ _ a (one _ (by
      show transvection i j (-c) _ _ = 1
      simp only [transvection, Matrix.add_apply, one_apply_eq, single_apply, add_eq_left]; exact ite_eq_right fun e => ne (e.1.trans e.2.symm)))
  have two (g : GL (Fin (n + 1)) F) j (ne : j ≠ .last n) (e : g.val (.last n) j ≠ 0) : T g :=
    step g j _ ne ((1 - g.val (.last n) (.last n)) / g.val (.last n) j) (one _ (by
      show (g.val * transvection j (Fin.last n) (_ : F)) _ _ = 1
      rw [mul_transvection_apply_same]; field_simp; ring))
  have z : (0 : Fin (n + 1)) ≠ .last n := by simp [Fin.ext_iff, hn.ne]
  obtain ⟨j, hj⟩ := not_forall.1 (mt (det_eq_zero_of_row_eq_zero (A := g.val) (.last n)) (GeneralLinearGroup.det g).ne_zero)
  by_contra c
  obtain rfl := by_contra fun ne => c (two g j ne hj)
  refine c (step g _ 0 z.symm 1 (two _ 0 z ?_))
  show (g.val * transvection (Fin.last n) 0 (1 : F)) _ _ ≠ 0
  rwa [mul_transvection_apply_same, by_contra fun ne => c (two g 0 z ne), zero_add, one_mul]

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {n m : ℕ}
variable (L n) in
theorem howe (e : Level v) : ∃ ν, ∀ w : GLv v n → ℂ, Left L.ψ w → IsCongruenceRightInvariant v e.1 w → act ν w 1 = w 1 ∧ (w 1 = 0 → ∀ g, IsUnipotentFromRow (n - 1) g → act ν w g = 0) := by
  obtain ⟨ε, ε0, H⟩ := s_howe K v L n e.1 e.2.1
  obtain ⟨c, d, S, le⟩ := L.exists_scale ε0
  refine (H c d S le).imp fun ν H w l s => ⟨(H w l s).1, fun h g hg => by_contra fun ne => ?_⟩
  obtain ⟨a1, a2⟩ := H w l s
  have Q := (reductionTheory_matrix_holds (kv v) n).qs (n - 1)
  have t : IsUnipotentFromRow (n - 1) (torus n c) := fun a b ha _ => by simp [torus, dg, diagonal_apply, Nat.sub_eq_zero_of_le ha]
  rw [show g = torus n c * ((torus n c)⁻¹ * g * torus n c) * (torus n c)⁻¹ by group] at ne
  obtain ⟨u, hu, k, hk, e2⟩ := (s_mirabolic K v L _ c d _ S a2).1 _ (.inl (Q.2.1 _ _ (Q.2.1 _ _ (Q.2.2 _ t) hg) t)) ne
  have r := a2.right (u * 1) k hk
  have l := a2.left u 1 hu
  beta_reduce at l
  rw [← e2, l, mul_one, mul_inv_cancel, a1, h] at r
  exact ne (by simpa only [mul_zero] using r)
theorem coeff_eq {A B : GLv v m → ℂ} {β F} (h : IsRatio L.μ L.ϖ n β A F) (h' : IsRatio L.μ L.ϖ n β B F) : Zeta.coeff L n A = Zeta.coeff L n B := by
  have (z : ℂ) : ∀ᶠ σ : ℝ in atTop, ‖z‖ * q v ^ (-σ) < 1 :=
    (((tendsto_rpow_atBot_of_base_gt_one _ one_lt_q).comp tendsto_neg_atTop_atBot).const_mul ‖z‖).eventually_lt_const (by simp)
  obtain ⟨σ, a, b⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finite β.finite_toSet).2 fun z _ => this z)).exists
  refine Zeta.series_unique (v := v) σ fun s hs => ⟨_, Zeta.hasSum h.2.1 (hs ▸ a), ?_⟩
  rw [mul_left_cancel₀ (Multiset.prod_ne_zero ?_) ((h.2.2 s (hs ▸ a)).symm.trans (h'.2.2 s (hs ▸ a)))]
  · exact Zeta.hasSum h'.2.1 (hs ▸ a)
  simp only [Multiset.mem_map, sub_eq_zero]
  rintro ⟨z, c, d⟩
  exact (b z c).ne (by rw [← hs, ← Equation.norm_residueCardCpow, ← norm_mul, ← d, norm_one])
theorem eq_zero {a : GLv v m → ℝ} (h0 : ∀ g, 0 ≤ a g) (ha : GammaMultiplicativity.SmN v fun g => a g) {C} (hC : Zeta.Below L C fun g => a g) (hk : Zeta.coeff L n (fun g => a g) = 0) (g) : a g = 0 := by
  obtain ⟨l, ⟨u, hu, κ, hκ, rfl⟩, -⟩ := Pairs.iwasawa L g
  rw [ofReal_injective (ha.1 u _ hu)]
  by_contra h1
  have S : Summable fun j : {j : Fin m → ℤ // ∑ i, j i = ∑ i, l i} => ‖cell L.μ L.ϖ (power n (fun g => a g) 0) j‖ := by
    refine summable_of_hasFiniteSupport (((Set.finite_Icc (fun _ => -(C : ℤ)) fun _ => ∑ i, l i + m * C).preimage Subtype.val_injective.injOn).subset fun j hj => ?_)
    have lo i : -(C : ℤ) ≤ j.1 i := by_contra fun c => hj (by
      rw [norm_eq_zero, cell_const L (a := 0) fun o ho => by_contra fun d => c (hC j o ho (left_ne_zero_of_mul d) i), mul_zero])
    refine ⟨lo, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i => j.1 i + C) (fun i _ => by have := lo i; omega) (Finset.mem_univ i)
    simp only [Finset.sum_add_distrib, j.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    beta_reduce; omega
  have hk : _ = (0 : ℂ) := congrFun hk (∑ i, l i)
  rw [Zeta.coeff, ← ofReal_zero, Zeta.power_real, tsum_congr fun l => cell_nonneg L (fun g => mul_nonneg (h0 g) (Real.exp_nonneg _)) _, ← ofReal_tsum, ← Zeta.power_real, ofReal_inj] at hk
  refine (S.tsum_pos (fun _ => norm_nonneg _) ⟨l, rfl⟩ (norm_pos_iff.2 ?_)).ne' hk
  rw [cell_power']
  exact mul_ne_zero (cell_pos L (continuous_re.comp' (Zeta.continuous_of_smooth_mod_unipotent ha)) h0 hκ h1) (zpow_ne_zero _ (Equation.residueCardCpow_ne _))
variable {A B : Space L (n + 1)} {W W' : GLv v (n + 1) → ℂ}
theorem common (h : W ∈ A.W) (h' : W' ∈ B.W) : Left L.ψ (W - W') ∧ ∃ e : Level v, IsCongruenceRightInvariant v e.1 W ∧ IsCongruenceRightInvariant v e.1 W' ∧ IsCongruenceRightInvariant v e.1 (W - W') := by
  obtain ⟨e, a⟩ := Space.level h
  obtain ⟨e', a'⟩ := Space.level h'
  obtain ⟨d, b, b'⟩ := e.exists_le e'
  exact ⟨fun u g hu => by rw [Pi.sub_apply, Space.left h u g hu, Space.left h' u g hu, Pi.sub_apply, mul_sub], d, smoothOfLevel_mono a b, smoothOfLevel_mono a' b',
    fun k x y g => congrArg₂ (· - ·) (smoothOfLevel_mono a b k x y g) (smoothOfLevel_mono a' b' k x y g)⟩
theorem agree [Footing] (H : Setting t L R) (hn : 0 < n) (h : W ∈ A.W) (h' : W' ∈ B.W) (E : ∀ M ∈ cuspModels t L R n, ∀ w ∈ M.W,
    Zeta.coeff L (n + 1) (Datum.left ⟨W, star w, 0⟩ n.le_succ) = Zeta.coeff L (n + 1) (Datum.left ⟨W', star w, 0⟩ n.le_succ)) (g) (hg : IsUnipotentFromRow n g) : W g = W' g := by
  obtain ⟨l, e, a, a', s⟩ := common h h'
  obtain ⟨y, x, hy, rfl⟩ := ((reductionTheory_matrix_holds _ _).qz n n.le_succ g).1 hg
  obtain ⟨-, ν, -, hν⟩ := shells_left L (n := n + 1) (Φ := 0) n.le_succ hn e.2.1 (.const 0) HasCompactSupport.zero
  obtain ⟨e', e0, C, hC⟩ := left_level L (n := n + 1) (Φ := 0) n.le_succ hn e.2.1 (.const 0) HasCompactSupport.zero
  set D := W - W' with hD
  let α k : GLv v n →₀ ℂ := (ν k).sum fun g c => .single g.2 (conj (c * D g.1))
  have A k w (hw : IsCongruenceRightInvariant v e.1 w) : Zeta.coeff L (n + 1) (Datum.left ⟨D, star w, 0⟩ n.le_succ) k = conj (act (α k) w 1) := by
    rw [hν _ _ l s (hasLevel_star hw), act, Finsupp.sum_sum_index (by simp) (by simp [add_mul]), map_finsuppSum]
    exact Finsupp.sum_congr fun g _ => by rw [Finsupp.sum_single_index (zero_mul _)]; simp [mul_assoc]
  have l' : Left L.ψ (D ∘ up n.le_succ) := fun u g hu => by simp only [Function.comp, map_mul, l _ _ (uni_up _ hu).1, (uni_up _ hu).2]
  have s' : IsCongruenceRightInvariant v e.1 (D ∘ up n.le_succ) := smoothOfLevel_iff.2 fun k hk g => by simp only [Function.comp, map_mul, smoothOfLevel_iff.1 s _ (Kl_up _ hk)]
  have N : Datum.left ⟨D, star (D ∘ up n.le_succ), 0⟩ n.le_succ = fun g => ((‖D (up n.le_succ g)‖ ^ 2 : ℝ) : ℂ) := funext fun g => by simp [left_of_lt, mul_conj']
  have Z := hC _ _ l s (hasLevel_star s')
  have V := funext fun k => (A k _ s').trans (congrArg conj (s_complete H n hn e (α k) (fun M hM w hw hs => ?_) _ l' s'))
  · rw [N] at Z V
    have := eq_zero (a := fun g => ‖D (up _ g)‖ ^ 2) (fun _ => sq_nonneg _) ⟨fun u g hu => congrArg (fun r : ℝ => ((r ^ 2 : ℝ) : ℂ)) (norm_uni l' hu g), e', e0, Z.1⟩ Z.2 (V.trans (by simp; rfl)) x
    rw [← sub_eq_zero, ← Pi.sub_apply, ← hD, l _ _ hy.1, show D _ = 0 by simpa using this, mul_zero]
  have := congrFun (E M hM w hw) k
  rw [hν _ _ (Space.left h) a (hasLevel_star hs), hν _ _ (Space.left h') a' (hasLevel_star hs), ← sub_eq_zero, ← Finsupp.sum_sub] at this
  rw [← map_eq_zero conj, ← A k w hs, hν _ _ l s (hasLevel_star hs), ← this]
  exact Finsupp.sum_congr fun g _ => by rw [hD, Pi.sub_apply]; ring
end WhittakerLocalConverseTheorem

open WhittakerLocalConverseTheorem GeneralLinearForms.Pairs GeneralLinearForms.RankinSelbergDefinitions in
theorem s_converse [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_converse t L R := by
  intro n hn A B hA hB h
  have M := Main.Top.reductionTheory_matrix_holds (kv v) (n + 1)
  let P (W W' : GLv v (n + 1) → ℂ) := W ∈ A.W ∧ W' ∈ B.W ∧ ∀ g, IsUnipotentFromRow n g → W g = W' g
  have J W W' : P W W' → P (star (sharp _ W)) (star (sharp _ W')) := fun ⟨a, b, c⟩ => ⟨A.flip _ a, B.flip _ b, agree H hn (A.flip _ a) (B.flip _ b) fun N hN w hw => by
    obtain ⟨β, ε, E⟩ := h N hN
    obtain ⟨F, G, f, g, e⟩ := (E A (by simp)).equation ⟨W, sharp n w, 0⟩ ⟨a, N.flip w hw, .const 0, .zero⟩
    obtain ⟨F', G', f', g', e'⟩ := (E B (by simp)).equation ⟨W', sharp n w, 0⟩ ⟨b, N.flip w hw, .const 0, .zero⟩
    obtain rfl : F = F' := Zeta.ratio_unique f (by
      convert f' using 1; ext x; simp only [left_of_lt n.lt_succ_self, c _ (((M.up n n.le_succ x).2.1 n le_rfl).2 fun i _ d => absurd i.2 d.not_gt)])
    obtain rfl : G = G' := funext fun s => by rw [← sub_sub_cancel 1 s, e, e']
    convert coeff_eq (Zeta.ratio_star g) (Zeta.ratio_star g') using 2 <;> ext x <;> simp [right_eq_star n.le_succ, left_of_lt, flipped, sharp_sharp]⟩
  have T := generate hn (T := fun y => ∀ W W', P W W' → P (fun g => W (g * y)) fun g => W' (g * y)) (fun y z a b W W' c => by simpa only [mul_assoc] using a _ _ (b _ _ c)) fun y hy => by
    have Q W W' : P W W' → P (fun g => W (g * y)) fun g => W' (g * y) := fun ⟨a, b, c⟩ => ⟨Space.right_mem a y, Space.right_mem b y, fun g d => c _ ((M.qs n).2.1 _ _ d hy)⟩
    refine ⟨Q, fun W W' c => ?_⟩
    convert J _ _ (Q _ _ (J _ _ c)) using 2 <;> simp [sharp_eq le_rfl, weylUnit_self, transposeInv_mul, transposeInv_weylUnit, transposeInv_transposeInv₃, ← mul_assoc, weylUnit_mul_self]
  obtain ⟨W, a, a1⟩ := A.exists_one
  obtain ⟨W', b, b1⟩ := B.exists_one
  obtain ⟨l, e, s, -, s'⟩ := common a b
  obtain ⟨ν, hν⟩ := howe L (n + 1) e
  have E : act ν W = act ν W' := funext fun y => by
    simpa using (T y _ _ ⟨A.move _ a ν, B.move _ b ν, fun g c => by
      simpa [act, mul_sub, sub_eq_zero] using (hν _ l s').2 (by simp [a1, b1]) g c⟩).2.2 1 (M.qs n).1
  have ne : A.W ⊓ B.W ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨_, ⟨A.move _ a ν, E ▸ B.move _ b ν⟩, fun z => by simpa [z, a1] using (hν _ (Space.left a) s).1⟩
  have mv w (c : w ∈ A.W ⊓ B.W) y : (fun g => w (g * y)) ∈ A.W ⊓ B.W := ⟨Space.right_mem c.1 y, Space.right_mem c.2 y⟩
  exact (Lim.eq_of_le hA inf_le_left ne mv).symm.trans (Lim.eq_of_le hB inf_le_right ne mv)

end GeneralLinearForms.LocalBijection
