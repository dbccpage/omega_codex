import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.EvaluationBound
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.UniformIntegrability

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP PeriodBoundConeSystems.GB Scale Sight TruncationEvaluationBound
namespace ReductionNearSupport
variable {A : Arith} {dg : Degree A}
section
variable {L P ι ν R : Type} [Field L] [NumberField L] [Fintype P] [Fintype ι] [Fintype ν] [Fintype R] {C : ℝ}
abbrev pO (X : Obj A (ι × R)) (S : ν → A.M.Sub X.ι) : Obj A ((ι × ν) × R) := (cpO (ν := ν) 1 X).on (Sub.pi S)
theorem abs_len_pieces_sub_sum_le (T : TauLaws dg) (H : HtLaws dg C) {X : Obj A (ι × R)} (h : X.IsAdmissibleObject) {S : ν → A.M.Sub X.ι} (w : ∀ q, A.Word (S q)) (r) :
    |(pO X S).len dg r - ∑ q, (X.on (S q)).len dg r| ≤ 16 * C * mu (pO X S).n := by
  have a := ht_pi T H _ _ _ w h.pos (copy_quadratic_form_eq_sum (ρ := 1))
  have c := ht_pi T H _ (X.Q + Real.exp (2 * r) • normSqForm X.a) ((cpO (ν := ν) 1 X).Q + Real.exp (2 * r) • normSqForm (cpO (ν := ν) 1 X).a) w
    (posDef_add h.pos (exp_smul_normSqForm_nonneg _ _)) fun x => by
      change (cpO (ν := ν) 1 X).Q x + _ * euc _ ((cpO (ν := ν) 1 X).a *ᵥ x) = _
      erw [copy_quadratic_form_eq_sum, euclidean_eq_sum_copies, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => congrArg (fun v => _ + _ * euc _ v) (funext fun k => copy_mulVec_apply x _)
  have k : ∀ {x y u v m : ℝ}, |x - u| ≤ 8 * C * m → |y - v| ≤ 8 * C * m → |y - x - (v - u)| ≤ 16 * C * m := fun a c => by
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, c.1, c.2]
  exact le_of_eq_of_le (congrArg (|_ - ·|) (Finset.sum_sub_distrib _ _)) (k a c)
theorem mor_eqv {X Y : Obj A ι} (o : X.IsAdmissibleObject) (o' : Y.IsAdmissibleObject) (f : Y.ι ≃ X.ι) (s : ∀ x, x ∈ X.S.1 ↔ x ∘ f ∈ Y.S.1) (q : ∀ x, Y.Q (x ∘ f) = X.Q x)
    (a : ∀ x, Y.a *ᵥ (x ∘ f) = X.a *ᵥ x) (r) : Obj.Mor r 0 X Y ∧ Obj.Mor r 0 Y X :=
  have e : ∀ {Z : Type} (y : Y.ι → Z), (y ∘ f.symm) ∘ f = y := fun y => funext fun _ => congrArg y (f.symm_apply_apply _)
  ⟨morphism_of_reindex o f (fun x => (s x).1) q a r, morphism_of_reindex o' f.symm (fun y h => (s _).2 (by rwa [e])) (fun y => by rw [← q, e]) (fun y => by rw [← a, e]) r⟩
theorem piecesObject_morphism (σ : P → L →+* ℂ) (u u' : ν → A.M.Sub (ι × B L)) (X Y : Obj A _)
    (x : X = pO ((redL σ ⊤).add (redL σ ⊤)) fun q => (u q).oplus (u' q))
    (y : Y = (redL σ (piS (W := A.toLeveledPartitionPartyModel) u)).add (redL σ (piS (W := A.toLeveledPartitionPartyModel) u'))) (o : X.IsAdmissibleObject) (o' : Y.IsAdmissibleObject) (r) :
    Obj.Mor r 0 X Y ∧ Obj.Mor r 0 Y X := by
  subst x y
  let g : (ι × ν) × B L ≃ (ι × B L) × ν := ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
  let f : (ι × ν) × B L ⊕ (ι × ν) × B L ≃ (ι × B L ⊕ ι × B L) × ν := (g.sumCongr g).trans (Equiv.sumProdDistrib _ _ _).symm
  have ql : ∀ y, EmbeddingNormSqForm L (ι × ν) y = ∑ q, EmbeddingNormSqForm L ι fun i => y ((i.1, q), i.2) := fun y => by
    simp only [QL_apply, Fintype.sum_prod_type_right]; exact Finset.sum_comm
  have em : ∀ y k, (embM σ (ι × ν) *ᵥ y) k = (embM σ ι *ᵥ fun i => y ((i.1, k.1.2), i.2)) (k.1.1, k.2) := fun y k =>
    (embeddingMatrix_mulVec _ _ _ _ _).trans (embeddingMatrix_mulVec σ (fun i => y ((i.1, k.1.2), i.2)) _ _ _).symm
  refine mor_eqv o o' f (fun x => ?_) (fun x => ?_) (fun x => funext fun k => ?_) r
  · exact Sub.mem_pi.trans ((forall_congr' fun _ => Sub.mem_oplus).trans (forall_and.trans ⟨fun h => Sub.mem_oplus.2
      ⟨GB.mem_piS.2 h.1, GB.mem_piS.2 h.2⟩, fun h => ⟨GB.mem_piS.1 (Sub.mem_oplus.1 h).1, GB.mem_piS.1 (Sub.mem_oplus.1 h).2⟩⟩))
  · refine Eq.trans ?_ (copy_quadratic_form_eq_sum (ρ := 1) (X := (redL σ ⊤).add (redL σ ⊤)) x).symm
    change 2 * (EmbeddingNormSqForm L (ι × ν) (fun i => x (f (.inl i))) + EmbeddingNormSqForm L (ι × ν) fun i => x (f (.inr i))) =
      ∑ q, 2 * (EmbeddingNormSqForm L ι (fun i => x (.inl i, q)) + EmbeddingNormSqForm L ι fun i => x (.inr i, q))
    rw [ql, ql, ← Finset.sum_add_distrib, Finset.mul_sum]; rfl
  · exact (congrFun (cols_mulVec _ _ _) k).trans ((congrArg₂ (· + ·) (em _ k) (em _ k)).trans 
      ((copy_mulVec_apply (ρ := 1) (X := (redL σ ⊤).add (redL σ ⊤)) x k).trans (congrFun (cols_mulVec _ _ _) _)).symm)
end
variable {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b PeriodBoundConeSystems.Rat} {S : Sight b F} (V : LV W W₀ S) (m : LevelwiseModuleStructure W.L) {ι ν : ExponentialSizeIndexSets b}
abbrev pl (W : BoundedHeightWordSystem dg b F) (z : ∀ j, ν.ι j → W.L.T ι j) : W.L.N (ι.mul ν) := (W.L.U _).cls fun j => (W.L.piV ι ν j).f (z j)
theorem place_valuation {u u' : ∀ j, ν.ι j → W.L.T ι j} (w : ∀ j q, A.Word (W.L.e (u j q))) (w' : ∀ j q, A.Word (W.L.e (u' j q))) :
    ∃ f : ∀ j, ν.ι j → ℝ, Tendsto (fun j => (∑ q, f j q) / card (ν.ι j)) b.U (𝓝 (val ((V.rd _).f (pl W u) ⊔ (V.rd _).f (pl W u')))) ∧
      ∀ q : ∀ j, ν.ι j, Tendsto (fun j => f j (q j)) b.U
        (𝓝 (val ((V.rd ι).f ((W.L.U ι).cls fun j => u j (q j)) ⊔ (V.rd ι).f ((W.L.U ι).cls fun j => u' j (q j))))) := by
  obtain ⟨T, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  have M := morLaws formLaws A
  refine ⟨fun j q => ((redL (S.σ j) (W.L.e (u j q))).add (redL (S.σ j) (W.L.e (u' j q)))).len dg (S.r j) / (S.r j * card (ι.ι j × S.P j × Bool)), ?_, fun q => ?_⟩
  · have p : ∀ {u : ∀ j, ν.ι j → W.L.T ι j}, (∀ j q, A.Word (W.L.e (u j q))) → ∀ᶠ j in (b.U : Filter ℕ), A.Word (W.L.e ((W.L.piV ι ν j).f (u j))) :=
      fun w => .of_forall fun j => (W.L.e_pi _).symm ▸ Word.comap _ (Word.pi (w j))
    obtain ⟨a, e⟩ := V.reduction_class₂ _ _ (p w)
    obtain ⟨a', e'⟩ := V.reduction_class₂ _ _ (p w')
    have t := Ga.adm_redL (fit := V.fit) (ι := ι) (x := fun _ => ⊤) (.of_forall fun _ => Arith.word_top (A := A))
    have ws := fun j q => Word.oplus (w j q) (w' j q)
    have z := (admissible_copy V (ν := ν) 1 (t.add M t)).on (.of_forall fun j => Word.pi (ws j))
    have k := (z.1.and (a.add M a').1).mono fun j o => piecesObject_morphism (S.σ j) _ _ _ _ rfl
      (congrArg₂ (fun x y => (redL _ x).add (redL _ y)) (W.L.e_pi _) (W.L.e_pi _)) o.1 o.2 (S.r j)
    erw [e, e', ← (V.Λ _).cls_add _ _ a a', le_antisymm ((V.Λ _).le_of_mor _ _ (a.add M a') z (Mor.const M (a.add M a') le_rfl (k.mono fun _ k => k.2)))
      ((V.Λ _).le_of_mor _ _ z (a.add M a') (Mor.const M z le_rfl (k.mono fun _ k => k.1)))]
    refine Tendsto.congr (fun j => ?_) (((V.Λ _).val_cls _ z).of_near (z.sm.mu (16 * C))
      ((t.add M t).1.mono fun j o => (abs_sub_comm _ _).trans_le (abs_len_pieces_sub_sum_le T H o (ws j) _)))
    rw [← Finset.sum_div, div_div]
    refine congrArg₂ (· / ·) rfl ?_
    simp only [card_prod]; push_cast; ring
  · obtain ⟨a, e⟩ := V.reduction_class₂ ι (fun j => u j (q j)) (.of_forall fun j => w j _)
    obtain ⟨a', e'⟩ := V.reduction_class₂ ι (fun j => u' j (q j)) (.of_forall fun j => w' j _)
    rw [e, e', ← (V.Λ _).cls_add _ _ a a']
    exact (V.Λ _).val_cls _ (a.add M a')
theorem placed_le_iff_eventually_le (u u' : ∀ j, ν.ι j → W.L.T ι j) : (V.rd _).f (pl W u) ≤ (V.rd _).f (pl W u') ↔
    ∀ᶠ q in most ν, (V.rd ι).f ((W.L.U ι).cls fun j => u j (q j)) ≤ (V.rd ι).f ((W.L.U ι).cls fun j => u' j (q j)) := by
  have ap : ∀ u : ∀ j, ν.ι j → W.L.T ι j, ∃ v : ∀ j, ν.ι j → W.L.T ι j, (∀ j q, A.Word (W.L.e (v j q))) ∧ pl W u = pl W v ∧
      ∀ q : ∀ j, ν.ι j, ((W.L.U ι).cls fun j => u j (q j)) = (W.L.U ι).cls fun j => v j (q j) := fun u => by
    choose v w d using fun j q => (W.dense ι j).ge (Set.mem_univ (u j q)) _ (Nat.one_div_pos_of_nat (n := j))
    have e : ∀ q : ∀ j, ν.ι j, ((W.L.U ι).cls fun j => u j (q j)) = (W.L.U ι).cls fun j => v j (q j) := fun q => ValLat.eq_of_d1
      (tendsto_nhds_unique ((W.L.U ι).tendsto_d1 _ _) (squeeze_zero (fun _ => ValLat.d1_nonneg _ _) (fun j => (d j _).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left b.le)))
    have k : ∀ {u v : ∀ j, ν.ι j → W.L.T ι j}, (∀ j q, ValLat.d1 (u j q) (v j q) < 1 / ((j : ℝ) + 1)) → pl W u ≤ pl W v := fun {u v} d =>
      Ga.cls_near _ fun ε p => ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p).filter_mono b.le).mono fun j l =>
        (ValLat.rel_map_le (W.L.piV ι ν j).f.monotone (W.L.piV ι ν j).hv _ _).trans (Ga.rel_fam fun q => by
          linarith [d j q, ValLat.d1_eq (u j q) (v j q), ValLat.rel_nonneg (v j q) (u j q)])
    exact ⟨v, w, le_antisymm (k d) (k fun j q => ValLat.d1_comm (u j q) _ ▸ d j q), e⟩
  obtain ⟨v, w, e₁, e₂⟩ := ap u
  obtain ⟨v', w', e₁', e₂'⟩ := ap u'
  obtain ⟨f, a, c⟩ := place_valuation V w w'
  obtain ⟨f', a', c'⟩ := place_valuation V w' w'
  have le : ∀ {N : Type 1} [RkLat N] {x y : N}, (x ≤ y ↔ val (x ⊔ y) - val (y ⊔ y) = 0) ∧ 0 ≤ val (x ⊔ y) - val (y ⊔ y) ∧
      val (x ⊔ y) - val (y ⊔ y) ≤ AbcFoundations.mass N := fun {N _ x y} => by
    rw [sup_idem, ← ValLat.rel_eq_sup]
    exact ⟨⟨ValLat.rel_of_le, fun e => ValLat.le_of_rel e.le⟩, ValLat.rel_nonneg _ _, (sub_le_self _ (RkLat.val_nonneg _)).trans (RkLat.val_le_mass _)⟩
  have t := fun q => (c q).sub (c' q)
  have t' := a.sub a'
  simp only [← sub_div, ← Finset.sum_sub_distrib] at t'
  have k := negligible_sum_iff_eventually_most_tendsto_zero (f := fun j q => |f j q - f' j q|) (AbcFoundations.mass (V.Λ ι).W + 1) (fun _ _ => abs_nonneg _) (worst fun q =>
    (t q).abs.eventually_le_const ((abs_of_nonneg le.2.1).trans_lt (le.2.2.trans_lt (lt_add_one _))))
  simp only [e₁, e₁', e₂, e₂', le.1]
  refine Iff.trans ⟨fun z => ExponentialSizeIndexSets.Lil.iff.2 fun ε p => ?_, fun z => tendsto_nhds_unique t' (z.abs_le (.of_forall fun j =>
    (Finset.abs_sum_le_sum_abs _ _).trans (le_abs_self _)))⟩ (k.trans (eventually_congr (.of_forall fun q =>
      ⟨fun z => abs_eq_zero.1 (tendsto_nhds_unique (t q).abs z), fun z => by simpa only [z, abs_zero] using (t q).abs⟩)))
  rw [z] at t'
  filter_upwards [ExponentialSizeIndexSets.Lil.iff.1 t' (ε / 3) (by positivity), worst (Q := fun j q => -(ε / 3) ≤ f j q - f' j q) fun q =>
    (t q).eventually_const_le (lt_of_lt_of_le (by linarith) le.2.1)] with j x y
  have := Finset.sum_le_sum (s := Finset.univ) fun q _ => show |f j q - f' j q| ≤ f j q - f' j q + 2 * (ε / 3) from
    abs_le.2 ⟨by linarith [y q], by linarith⟩
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  linarith [(abs_le.1 x).2]
theorem lim_le {x y : ∀ j, Fil (W.L.T ι j)} (h : Fil.UniformlySquareIntegrable b.U x) (h' : Fil.UniformlySquareIntegrable b.U y) : V.red ((W.L.U ι).lim x) ≤ V.red ((W.L.U ι).lim y) ↔
    ∀ a' a : ℚ, (a' : ℝ) < a → (V.rd ι).f ((W.L.U ι).cls fun j => (x j).step a) ≤ (V.rd ι).f ((W.L.U ι).cls fun j => (y j).step a') :=
  have mo := (V.rd ι).f.monotone
  have p : ∀ {x}, Fil.UniformlySquareIntegrable b.U x → ∀ {c' c}, c' < c → ((W.L.U ι).lim x).step c ≤ (W.L.U ι).cls fun j => (x j).step c' :=
    fun h c' c l => ((W.L.U ι).lim_step h c).trans_le (iInf₂_le c' l)
  have q : ∀ {x}, Fil.UniformlySquareIntegrable b.U x → ∀ c, ((W.L.U ι).cls fun j => (x j).step c) ≤ ((W.L.U ι).lim x).step c :=
    fun {x} h c => by rw [(W.L.U ι).lim_step h]; exact le_iInf₂ fun _ l => lim_anti _ x (le_of_lt l)
  ⟨fun l _ a k => ((mo (q h _)).trans (l a)).trans (mo (p h' k)), fun l c => by
    rw [(V.red ((W.L.U ι).lim y)).left c]
    refine le_iInf₂ fun c' k => ?_
    obtain ⟨_, a₀, a₃⟩ := exists_rat_btwn (show c' < c from k)
    obtain ⟨_, a₁, a₂⟩ := exists_rat_btwn a₀
    exact (((mo (p h a₃)).trans (l _ _ a₂)).trans (mo (q h' _))).trans ((V.red _).anti a₁.le)⟩
theorem piece_le_iff_eventually_le {x x' : W.L.X (ι.mul ν)} {y y'} (h : m.ms.IsDirectSumOfPieces x y) (h' : m.ms.IsDirectSumOfPieces x' y') : V.red x ≤ V.red x' ↔ ∀ᶠ q in most ν, V.red (y q) ≤ V.red (y' q) := by
  obtain ⟨z, a, rfl, c⟩ := h
  obtain ⟨z', a', rfl, c'⟩ := h'
  refine (lim_le V a a').trans ((forall₃_congr fun (e' e : ℚ) _ => placed_le_iff_eventually_le V (fun j q => (z j q).step e) fun j q => (z' j q).step e').trans
    (Iff.trans ⟨fun h => eventually_countable_forall.2 fun a' => eventually_countable_forall.2 fun a => eventually_countable_forall.2 (h a' a),
      fun k _ _ l => k.mono fun _ k => k _ _ l⟩ (eventually_congr ((c.and c').mono fun q k => ?_))))
  rw [← k.1.2, ← k.2.2]; exact (lim_le V k.1.1 k.2.1).symm
end ReductionNearSupport

end JetModuleSystems
