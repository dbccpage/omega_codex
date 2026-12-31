import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LogarithmsOnLevel

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Module ProPGrothendieck.VirtuallySolubleAction Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {V : Type} [AddCommGroup V] [Module ℂ_[p] V] {F : V →ₗ[ℂ_[p]] Q → ℂ_[p]} {L : MulAut Q → End ℂ_[p] V}
def twistedBracket (A : End ℂ_[p] V) (κ : ℂ_[p]) : End ℂ_[p] (End ℂ_[p] V) := LinearMap.mulLeft _ A - LinearMap.mulRight _ A + κ • 1
omit [TopologicalSpace Q] in
theorem twistedBracket_single_one (s : MulAut Q) (f : Q → ℂ_[p]) : lw (.single s 1) f = lg s f := by simp [lw]
theorem map_twistedBracket_pow_linearCombination (h : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (F x ((k ^ p ^ n) y) - F x y)) atTop (𝓝 (F (L k x) y))) {s} (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {d : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ d.support, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k)
    (κ : ℂ_[p]) (j : ℕ) (x) : F ((twistedBracket (L s) κ ^ j) (Finsupp.linearCombination _ L d) x) = ad (.single s 1) d 0 κ j (F x) := by
  replace h : ∀ k, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k → ∀ x, lg k (F x) = F (L k x) := fun k o x => funext fun y => (h k o x y).limUnder_eq
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, End.one_apply, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    exact Finset.sum_congr rfl fun k o => congrArg _ (h k (m k o) x).symm
  | succ j i =>
    rw [ad, Function.iterate_succ_apply', pow_succ', End.mul_apply, ← ad, Pi.add_apply, Pi.smul_apply, br, twistedBracket_single_one, twistedBracket_single_one, h s ss x, ← i, ← i, h s ss, sub_zero, ← map_smul, ← map_sub, ← map_add]
    rfl
theorem le_comap_twistedBracket {M : Submodule ℂ_[p] (End ℂ_[p] V)} {A : End ℂ_[p] V} (h : ∀ B ∈ M, A * B - B * A ∈ M) (κ : ℂ_[p]) : M ≤ M.comap (twistedBracket A κ) := fun B m => add_mem (h B m) (M.smul_mem κ m)
theorem measureValuedCocycles_of_unipotentLogsNilpotent (cg : CompactAutomorphismGroups) (nu : UnipotentLogsNilpotent) : SingleWeightLifts := by
  classical
  intro p _ Y D s O cp vu ss nm cr U le cu N hN κ eq
  have pp : ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  obtain ⟨-, -, c2⟩ := cg p Y
  obtain ⟨cd, -, c3⟩ := c2 D cp
  replace nm := ((c3 s).2 ss.1 nm).1
  have sm := ((c2 _ cd).2.1 inf_le_right).1 (fun p _ Q _ _ _ G => ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (by rintro p _ Q _ _ _ _ _ _ g a b G - - - - - E _ _ _ _ κ - sm _ ⟨e, rfl⟩; exact sm e)
  obtain ⟨-, d₀, d1, d2⟩ := (nu p Y D O cp vu cr).2 N hN
  have l1 : D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} ≤ D := inf_le_left
  replace d1 : ∀ k ∈ d₀.support, k ∈ D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} := fun k m => ⟨(d1 k m).1, Subgroup.subset_closure (d1 k m).2⟩
  clear c2 c3
  generalize D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} = G at *
  obtain ⟨i0, E, _, _, _, _, ι, ct, rfl⟩ := cd
  have pk := fun (W : Subgroup Y.Q) (c : IsOpenCharacteristicSubgroup W) (n : ℕ) => exists_logarithms_on_level_span_nilpotent pp Y.sf ct (fun e => sm _ ⟨e, rfl⟩) ss nm c (n + 1) fun e => by
    have := W.quotient_finite_of_isOpen c.1
    have nW : W.Normal := ⟨fun y m q => c.2 _ (sm _ (i0 ⟨q, rfl⟩)).1 y m⟩
    obtain ⟨j, t⟩ := (eventually_all.2 fun q : Y.Q ⧸ W => ((tendsto_aut_pow_apply pp Y.sf (sm _ ⟨e, rfl⟩) q.out).mul_const q.out⁻¹).eventually_mem (c.1.mem_nhds (by simp))).exists
    have k1 := ι.range.pow_mem ⟨e, rfl⟩ (p ^ j)
    obtain ⟨r, r0, -, m, z, -⟩ := vu _ (l1 k1) W c
    have tr : ∀ r : ℕ, ∀ y, ((ι e ^ p ^ j) ^ r) y * y⁻¹ ∈ W := fun r y => by
      induction r with
      | zero => simp
      | succ r i =>
        rw [pow_succ', MulAut.mul_apply, show ∀ u v : Y.Q, u * v = u * (((ι e ^ p ^ j) ^ r) y)⁻¹ * (((ι e ^ p ^ j) ^ r) y * v) from fun u v => by group]
        refine mul_mem ?_ i
        generalize ((ι e ^ p ^ j) ^ r) y = y
        obtain ⟨u, o⟩ := QuotientGroup.mk_out_eq_mul W y
        have := mul_mem (t y) (nW.conj_mem _ (mul_mem (inv_mem (c.2 _ (sm _ k1).1 _ u.2)) u.2) (y : Y.Q ⧸ W).out)
        simpa [o, mul_assoc] using this
    rw [← pow_mul] at z
    exact ⟨_, mul_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero) r0, unipotent_on_polynomialFunctions_of_homology c.1 (sm _ (ι.range.pow_mem ⟨e, rfl⟩ _)).1 (pow_mul (ι e) _ r ▸ tr r) z n⟩
  have sp : ∀ {V : Type} [AddCommGroup V] [Module ℂ_[p] V] (L : MulAut Y.Q → End ℂ_[p] V) (S : Set (MulAut Y.Q)) B, B ∈ Submodule.span ℂ_[p] (L '' S) ↔ ∃ d : _ →₀ ℂ_[p], (∀ k ∈ d.support, k ∈ S) ∧ Finsupp.linearCombination _ L d = B :=
    fun L S B => Finsupp.mem_span_image_iff_linearCombination _
  obtain ⟨_, F, L, f1, f2, f3, f4, -⟩ := pk U cu 2
  obtain ⟨m, h, hh, h0⟩ : ∃ m h, (twistedBracket (L s) κ).charpoly = X ^ m * h ∧ h.coeff 0 ≠ 0 := by
    obtain ⟨h, a, b⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (twistedBracket (L s) κ).charpoly_monic.ne_zero 0
    exact ⟨_, h, by simpa using a, by simpa [X_dvd_iff] using b⟩
  obtain ⟨d, e1, e2⟩ := (sp L _ _).1 (Submodule.smul_mem _ (h.coeff 0)⁻¹ (aeval_apply_smul_mem_of_le_comap ((sp L _ _).2 ⟨d₀, d1, rfl⟩) h _ (le_comap_twistedBracket (fun B m => (f4 B m).1) κ)))
  have e3 : (twistedBracket (L s) κ ^ (m + 1)) (Finsupp.linearCombination _ L d) = 0 := by
    have := (twistedBracket (L s) κ).aeval_self_charpoly
    rw [hh, map_mul, aeval_X_pow] at this
    rw [e2, map_smul, pow_succ', ← End.mul_apply, mul_assoc, this, mul_zero, LinearMap.zero_apply, smul_zero]
  have s1 : ∀ k ∈ d.support, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k := fun k m => sm k (e1 k m)
  have hx : ∀ l, IsZeroExtendedHom O l → ∃ x, F x = l := fun l o => (f2 l).1 (logarithmCondition_mono (matrixLog_ho o) le (by omega))
  refine ⟨d, m, fun k m => ⟨l1 (e1 k m), s1 k m⟩, fun l o => ?_, fun S hS => ?_, fun φ ⟨u, W, c, cw, v⟩ => ?_⟩
  · obtain ⟨x, rfl⟩ := hx l o
    have st : ∀ x, IsZeroExtendedHom O (F x) → IsZeroExtendedHom O (F (L s x)) := fun x o => by
      have w : ∀ n y, (s ^ p ^ n) y ∈ O ↔ y ∈ O := fun n y => by
        have : ∀ n : ℕ, Continuous (s ^ n : MulAut Y.Q) := fun n => by
          induction n with
          | zero => exact continuous_id
          | succ n i => rw [pow_succ]; exact i.comp ss.1
        exact ⟨fun m => by simpa using cr.2 (s ^ p ^ n)⁻¹ ((this _).continuous_symm_of_equiv_compact_to_t2 (f := (s ^ p ^ n).toEquiv)) _ m, cr.2 _ (this _) y⟩
      exact ⟨((f2 _).2 ⟨_, rfl⟩).1, fun y m => tendsto_nhds_unique (f3 s ss x y) (tendsto_const_nhds.congr fun n => by rw [o.2.1 y m, o.2.1 _ (mt (w n y).1 m), sub_self, mul_zero]),
        fun y m z r => tendsto_nhds_unique (f3 s ss x _) (((f3 s ss x y).add (f3 s ss x z)).congr fun n => by rw [map_mul, o.2.2 y m z r, o.2.2 _ ((w n y).2 m) _ ((w n z).2 r)]; ring)⟩
    let Z : Submodule ℂ_[p] (End ℂ_[p] _) := ⨅ (x) (_ : IsZeroExtendedHom O (F x)), (LinearMap.applyₗ x).ker
    have z : ∀ B, B ∈ Z ↔ ∀ x, IsZeroExtendedHom O (F x) → B x = 0 := fun B => by simp only [Z, Submodule.mem_iInf]; rfl
    have a0 := map_twistedBracket_pow_linearCombination f3 ss (fun k m => sm k (d1 k m)) κ 0
    have := (z _).1 (aeval_apply_smul_mem_of_le_comap (m := twistedBracket (L s) κ (Finsupp.linearCombination _ L d₀)) ((z _).2 fun x o => f1 (by
      have t : ∀ x, lg s (F x) = F (L s x) := fun x => funext fun y => (f3 s ss x y).limUnder_eq
      have := map_twistedBracket_pow_linearCombination f3 ss (fun k m => sm k (d1 k m)) κ 1 x
      rw [pow_one] at this
      rw [this, map_zero]
      simpa [ad, br, twistedBracket_single_one, d2 _ o, t x, d2 _ (st x o), sub_add_eq_add_sub, sub_eq_zero] using eq _ o)) h.divX (twistedBracket (L s) κ) fun B m => (z _).2 fun x o => by
        show L s (B x) - B (L s x) + κ • B x = 0
        simp [(z B).1 m x o, (z B).1 m _ (st x o)]) x o
    refine (map_twistedBracket_pow_linearCombination f3 ss s1 κ 0 x).symm.trans (.trans ?_ ((a0 x).trans (d2 _ o)))
    rw [pow_zero, End.one_apply, End.one_apply, e2, ← h.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, this]
    simp [h0]
  · obtain ⟨W, c, cw, l, hW⟩ : ∃ W c, IsOpenCharacteristicSubgroup W ∧ W ≤ U ∧ ∀ f ∈ S, lgP W c f := by
      induction S using Finset.induction_on with
      | empty => exact ⟨U, 0, cu, le_rfl, by simp⟩
      | insert f S _ ih =>
        obtain ⟨⟨u, M, m, k, v⟩, w⟩ := (Finset.forall_mem_insert _ _ _).1 hS
        obtain ⟨N, c, h, l, i⟩ := ih w
        exact ⟨N ⊓ M, c + m, ⟨h.1.inter k.1, fun f c u m => ⟨h.2 f c u m.1, k.2 f c u m.2⟩⟩, inf_le_left.trans l,
          (Finset.forall_mem_insert _ _ _).2 ⟨logarithmCondition_mono ⟨u, v⟩ inf_le_right (by omega), fun f o => logarithmCondition_mono (i f o) inf_le_left (by omega)⟩⟩
    obtain ⟨_, F', L', g1, g2, g3, g4, -⟩ := pk W cw (c + 2)
    obtain ⟨b, b1, b2⟩ := (sp L' _ _).1 ((g4 _ (End.pow_apply_mem_of_forall_mem (m + 1) (le_comap_twistedBracket (fun B m => (g4 B m).1) κ) _ ((sp L' _ _).2 ⟨d, e1, rfl⟩))).2 U 3 fun x o => g1 (by
      obtain ⟨y, e⟩ := (f2 _).1 o
      rw [map_twistedBracket_pow_linearCombination g3 ss s1, ← e, ← map_twistedBracket_pow_linearCombination f3 ss s1, e3, LinearMap.zero_apply, map_zero, map_zero]))
    refine ⟨b, fun k m => ?_, fun φ o => ?_⟩
    · obtain ⟨a, t⟩ := b1 k m
      replace t : ∀ f, lgP U 3 f → f ∘ k = f := fun f o => by
        obtain ⟨x, rfl⟩ := (g2 f).1 (logarithmCondition_mono o l (by omega))
        exact t x o
      exact ⟨⟨a, Subgroup.subset_closure ⟨fun y => ⟨fun o => by simpa using cu.2 _ (sm _ (inv_mem a)).1 _ o, cu.2 _ (sm _ a).1 y⟩, fun f o => t f (logarithmCondition_mono (matrixLog_ho o) le_rfl (by omega))⟩⟩,
        Subgroup.subset_closure fun φ u v y _ => congrFun (t φ ⟨u, v⟩) y⟩
    obtain ⟨x, rfl⟩ := (g2 φ).1 (logarithmCondition_mono (hW φ o) le_rfl (by omega))
    rw [← map_twistedBracket_pow_linearCombination g3 ss s1, ← b2]
    exact map_twistedBracket_pow_linearCombination g3 ss (fun k m => sm k (b1 k m).1) κ 0 x
  obtain ⟨_, F', L', g1, g2, g3, g4, n, g5⟩ := pk W cw c
  obtain ⟨x, rfl⟩ := (g2 φ).1 (logarithmCondition_mono ⟨u, v⟩ le_rfl (by omega))
  have : ∀ l : List ℕ, ∃ B ∈ Submodule.span ℂ_[p] (L' '' ι.range) ^ l.length, l.foldr (ad (.single s 1) d 0 κ) (F' x) = F' (B x) := fun l => by
    induction l with
    | nil => exact ⟨1, Submodule.one_le.1 (pow_zero _).ge, rfl⟩
    | cons j l i =>
      obtain ⟨B, a, b⟩ := i
      refine ⟨_ * B, ?_, by rw [List.foldr_cons, b, ← map_twistedBracket_pow_linearCombination g3 ss s1]; rfl⟩
      rw [List.length_cons, pow_succ']
      exact Submodule.mul_mem_mul (End.pow_apply_mem_of_forall_mem j (le_comap_twistedBracket (fun B m => (g4 B m).1) κ) _ ((sp L' _ _).2 ⟨d, e1, rfl⟩)) a
  refine ⟨n, fun l e => ?_⟩
  obtain ⟨B, a, b⟩ := this l
  rw [e, g5] at a
  rw [b, show B = 0 from a, LinearMap.zero_apply, map_zero]
end ProPGrothendieck.SO.P
