import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.HeightComparison
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsIntoGraded

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical
namespace Kx
variable {A : Arith} {b : Base} {F : Fld} {dg : Degree A}
theorem sum_ht : ∃ C : ℝ, 0 ≤ C ∧ ∀ {L ι ν : Type} [Field L] [NumberField L] [Fintype ι] [Fintype ν] {S : ν → A.M.Sub (ι × B L)}, (∀ q, A.Word (S q)) →
    ∑ q, HeightForForm dg (S q) (EmbeddingNormSqForm L ι) ≤ HeightForForm dg (piS (W := A.toLeveledPartitionPartyModel) S) (EmbeddingNormSqForm L (ι × ν)) + C * mu (2 * card ((ι × ν) × B L)) := by
  obtain ⟨T, ⟨C, H', -⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨D, D0, hD, -⟩ := blkGoal dg
  refine ⟨C + D, add_nonneg (zero_le_one.trans H'.one_le) D0, fun {L ι ν _ _ _ _ S} w => ?_⟩
  let f : (ι × B L) × ν → (ι × ν) × B L := fun x => ((x.1.1, x.2), x.1.2)
  let Q : Form ((ι × B L) × ν) := ∑ q, (EmbeddingNormSqForm L ι).comp (LinearMap.funLeft ℝ ℝ fun i => (i, q))
  have eQ : ∀ x, Q x = ∑ q, EmbeddingNormSqForm L ι fun i => x (i, q) := fun x => QuadraticMap.sum_apply _ _ _
  have c : intCastMatrix₂ ℚ (sel ℤ f) = sel ℚ f := selectionMatrix_map₄ (Int.castRingHom ℚ) f
  have w' : A.Word (piS (W := A.toLeveledPartitionPartyModel) S) := Arith.word_comap _ (Arith.word_pi w)
  have e : (piS (W := A.toLeveledPartitionPartyModel) S).map (sel ℚ f) = Sub.pi S := Sub.ext fun y => Sub.mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, k⟩ => k ▸ Sub.mem_pi.2 (mem_piS.1 hx), fun h => ⟨fun p => y ((p.1.1, p.2), p.1.2), mem_piS.2 (Sub.mem_pi.1 h), rfl⟩⟩
  have i := H'.inj (sel ℚ f) _ Q w' (GB.pos_pi ((head.2.2.1 _).pos _) eQ) fun x y h => funext fun p =>
    congrFun ((act_sel_apply_eq_comp (R := ℚ) f x).symm.trans (h.trans (act_sel_apply_eq_comp (R := ℚ) f y))) ((p.1.1, p.2), p.1.2)
  have t := T.int (sel ℤ f) _ w'
  have p : pull (re (sel ℚ f)) Q = EmbeddingNormSqForm L (ι × ν) := QuadraticMap.ext fun x => by
    rw [pull_apply, show re (sel ℚ f) = sel ℝ f from selectionMatrix_map₄ (Rat.castHom ℝ) f, show sel ℝ f *ᵥ x = x ∘ f from act_sel_apply_eq_comp (R := ℝ) f x, eQ]
    simp only [QL_apply, Fintype.sum_prod_type_right]
    exact Finset.sum_comm
  have l := (abs_le.1 (hD _ _ Q w ((head.2.2.1 _).pos _) eQ)).1
  have n : card ((ι × B L) × ν) = card ((ι × ν) × B L) := by simp only [card_prod]; ring
  rw [c] at t
  rw [p, e, n, ← two_mul] at i
  rw [n] at l
  linarith [(abs_le.1 i).1, t.1, t.2, mul_le_mul_of_nonneg_left (mu_mono (Nat.le_mul_of_pos_left (card ((ι × ν) × B L)) two_pos)) D0]
theorem word_of_pi {ι ν B : Type} [Fintype ι] [Fintype ν] [Fintype B] {S : ν → A.M.Sub (ι × B)} (h : A.Word (piS (W := A.toLeveledPartitionPartyModel) S)) (q) :
    A.Word (S q) := by
  have e : (piS (W := A.toLeveledPartitionPartyModel) S).map (sel ℚ fun p : ι × B => ((p.1, q), p.2)) = S q := Sub.ext fun z => Sub.mem_map_selection_iff.trans
    ⟨fun ⟨x, hx, k⟩ => k ▸ mem_piS.1 hx q, fun h => ⟨fun p => if p.1.2 = q then z (p.1.1, p.2) else 0, mem_piS.2 fun q' => by
      by_cases r : q' = q
      · subst r; simpa using h
      · simp only [r, if_false]; exact Submodule.zero_mem _, funext fun _ => if_pos rfl⟩⟩
  exact e ▸ Arith.word_map _ h
theorem two_pick {ν : Type} [Fintype ν] [Nonempty ν] {f g : ν → ℝ} {a c : ℝ} (a0 : 0 < a) (c0 : 0 < c) (f0 : ∀ q, 0 ≤ f q) (g0 : ∀ q, 0 ≤ g q)
    (h : ∑ q, f q ≤ a * card ν) (h' : ∑ q, g q ≤ c * card ν) : ∃ q, f q ≤ 2 * a ∧ g q ≤ 2 * c := by
  obtain ⟨q, -, k⟩ := Finset.exists_le_of_sum_le (f := fun q => c * f q + a * g q) (g := fun _ => 2 * a * c) Finset.univ_nonempty (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h c0.le, mul_le_mul_of_nonneg_left h' a0.le])
  exact ⟨q, le_of_mul_le_mul_left (by nlinarith [mul_nonneg a0.le (g0 q)]) c0, le_of_mul_le_mul_left (by nlinarith [mul_nonneg c0.le (f0 q)]) a0⟩
theorem d1_pi {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G) {ι ν : ExponentialSizeIndexSets b} {j} (u u' : ν.ι j → S.T ι j) :
    ∑ q, ValLat.d1 (u q) (u' q) = ValLat.d1 ((S.piV ι ν j).f u) ((S.piV ι ν j).f u') * card (ν.ι j) := by
  have := (ι.pos j).ne'; have := (ν.pos j).ne'
  simp only [ValLat.d1, S.val_e, OrderIso.map_sup, OrderIso.map_inf, S.e_pi', ← Sub.pi_sup, ← Sub.pi_inf, length_pi₂, Finset.sum_sub_distrib,
    ← Finset.mul_sum, card_prod, Nat.cast_mul]
  field_simp
end Kx
open Kx in
theorem mem_heightClass_of_copy {A : Arith} {b : Base} {F : Fld} {dg : Degree A} (W : BoundedHeightWordSystem dg b F) (m : LevelwiseModuleStructure W.L) {ι ν : ExponentialSizeIndexSets b} {H} (hH : Bud b H) {x : W.L.X ι}
    (h : W.L.cp (ν := ν) 1 x ∈ W.K H (ι.mul ν)) : x ∈ W.K H ι := fun c ε p => by
  obtain ⟨_, ⟨u, a, rfl, hu⟩, d⟩ := h c (ε / 3) (by positivity)
  obtain ⟨y, hy⟩ := (W.L.U ι).surj (x.step c)
  let e := fun j (q : ν.ι j) => (equivFin _ q : ℕ)
  choose f hf using m.ms.exists_factor_graded_through_product (ι := ι) (d := e) fun j => Fin.val_injective.comp (equivFin _).injective
  obtain ⟨a', ha⟩ := GK.low_fibre₂ W (H := H) @blkGoal @cutGoal (ι := ι.mul ν) (fun j a => e j a.2) 1 (fun _ _ _ _ => rfl) a
  obtain ⟨D, D0, hD⟩ := sum_ht (dg := dg)
  obtain ⟨-, ⟨C, H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨k, k₁, k₂⟩ := ((GK.eventually_size_bound_atTop W.small ι).and (GK.eventually_size_bound_atTop W.small (ι.mul ν))).exists
  replace d := (congrArg (ValLat.d1 · _) (m.ms.step_copies_eq_class (ν := ν) 1 x hy)).symm.trans_lt d
  have key : ∀ᶠ j in (b.U : Filter ℕ), ∃ v ∈ (W.g H ι).Low (2 * (|a' + D * (16 * k) + C * (2 * k)| + 1) - C * (2 * k)) j, ValLat.d1 (y j) v ≤ 2 * (ε / 3) := by
    filter_upwards [hu, ha, k₁, k₂, ((W.L.U _).tendsto_d1 _ _).eventually_lt_const d] with j hu ha k₁ k₂ d
    replace k₁ := GK.heightBound_mono k₁ le_rfl (GK.H_le hH j).1
    replace k₂ := GK.heightBound_mono k₂ le_rfl (GK.H_le hH j).1
    obtain ⟨v, hv⟩ : ∃ v : ν.ι j → W.L.T ι j, (W.L.piV ι ν j).f v = (m.ms.gV ι e j).f (u j) := ⟨_, hf j (u j)⟩
    have g : (W.L.piV ι ν j).f v ∈ (W.g H (ι.mul ν)).Low a' j := hv ▸ ha () _ hu
    rw [GK.low W hH, show W.L.e ((W.L.piV ι ν j).f v) = piS fun q => W.L.e (v q) from W.L.e_pi v] at g
    have w : ∀ q, A.Word (W.L.e (v q)) := word_of_pi (ι := ι.ι j) (B := B (F.L j)) g.1
    have n : (0 : ℝ) < H j * card (ι.ι j × B (F.L j)) := mul_pos (one_pos.trans_le k₁.one) (Nat.cast_pos.2 (by rw [card_prod]; exact mul_pos card_pos Wa.card_B_pos))
    have n' : (card ((ι.ι j × ν.ι j) × B (F.L j)) : ℝ) = card (ι.ι j × B (F.L j)) * card (ν.ι j) := by simp only [card_prod]; push_cast; ring
    have s := (hD w).trans (add_le_add g.2 (mul_le_mul_of_nonneg_left (k₂.mu_le' (Nat.mul_le_mul_right _ (by norm_num))) D0))
    have cp : (m.ms.cpV ι ν j ((1 : Rg (fun _ => GG Name) ν) j)).f (y j) = (m.ms.piV ι ν j).f fun _ => y j := 
      m.ms.ext' ((m.ms.embed_copies_one_eq_pi (y j)).trans (m.ms.e_pi' fun _ => y j).symm)
    obtain ⟨q, q₁, q₂⟩ := two_pick (f := fun q => ValLat.d1 (y j) (v q)) (g := fun q => HeightForForm dg (W.L.e (v q)) (EmbeddingNormSqForm (F.L j) (ι.ι j)) +
      C * (2 * k * (H j * card (ι.ι j × B (F.L j))))) (a := ε / 3) (c := (|a' + D * (16 * k) + C * (2 * k)| + 1) * (H j * card (ι.ι j × B (F.L j))))
      (by positivity) (by positivity) (fun _ => ValLat.d1_nonneg _ _)
      (fun q => neg_le_iff_add_nonneg.1 (k₁.lower (zero_le_one.trans H'.one_le) (Fl _) _ (w q)))
      ((d1_pi m.ms (fun _ => y j) v).trans_le (mul_le_mul_of_nonneg_right (le_trans (le_of_eq (congrArg₂ _
        ((congrArg _ cp).trans (UltrafilterModuleSystem.blockGraded_pi j _)).symm hv)) ((ValLat.d1_map_le (m.ms.gV ι e j).f.monotone (LengthPreservingMonotoneMap.hv _) _ _).trans d.le)) (ν.pos j).le)) (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [n', ← mul_assoc (H j)] at s
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (a' + D * (16 * k) + C * (2 * k))) (mul_pos n (ν.pos j)).le, mul_pos n (ν.pos j)])
    exact ⟨v q, (GK.low W hH).2 ⟨w q, by linarith⟩, q₁⟩
  choose! v hv using fun j (h : ∃ v ∈ (W.g H ι).Low (2 * (|a' + D * (16 * k) + C * (2 * k)| + 1) - C * (2 * k)) j, ValLat.d1 (y j) v ≤ 2 * (ε / 3)) => h
  exact ⟨_, ⟨v, _, rfl, key.mono fun j h => (hv j h).1⟩, hy ▸ (le_of_tendsto ((W.L.U ι).tendsto_d1 _ _) (key.mono fun j h => (hv j h).2)).trans_lt (by linarith)⟩

end JetModuleSystems
