import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.GoodLineRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.BasePointFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.IntertwinerLine

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) (A : Cu X Q)
  {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include hp r1 fr
theorem rows_line_relation_image (tg : A.IsProPGroupOfCurve₂) {κ : MulAut Q} (ck : Continuous κ) {l : Q → ℂ_[p]} (hl : IsBoundedHom ⊤ l) (hl' : IsBoundedHom ⊤ (l ∘ κ)) (x0 : l (x 0) ≠ 0) (x1 : (l ∘ κ) (x 0) ≠ 0)
    {G : X.Ω} {m : ℕ} {V : Fin m → A.P} (zs : A.IsZeroSetRepresentatives ⊤ G V) {t t' : ℂ_[p]} (t0 : t ≠ 0) (t1 : t' ≠ 0) (hb : ∀ W, A.bz 1 l W = t * X.ev W G) (hb' : ∀ W, A.bz 1 (l ∘ κ) W = t' * X.ev W G) :
    ∃ (ι : Fin r → Fin m) (d : lineSeriesFunctionPairs p (Set.range l)) (N : Fin m → Fin r → lineSeriesFunctionPairs p (Set.range l)), d.1.1 ≠ 0 ∧ (∀ j, ∃ i, (N j i).1.1 ≠ 0) ∧ ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 →
      (∀ j c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c → d.1.2 z * A.bz (lineCharacter l z) (c ∘ κ.symm) (V j) = ∑ i, (N j i).1.2 z * A.bz (lineCharacter (l ∘ κ) z) c (V (ι i))) ∧
      ∀ w : Fin r → ℂ_[p], (∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c → ∑ i, w i * A.bz (lineCharacter (l ∘ κ) z) c (V (ι i)) = 0) → ∀ i, d.1.2 z * w i = 0 := by
  have ec4 := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1
  obtain ⟨ri1, ri2, -⟩ := rowsStatement_holds p X hp Q A ⊤ r x r1 fr
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ck
  have rg : Set.range (l ∘ κ) = Set.range l := κ.surjective.range_comp l
  obtain ⟨b0, Y, -, hY, -⟩ := exists_rows_good_line_det_ne_zero hp A r1 fr tg hl x0 zs t0 hb
  have k1 := exists_rows_good_line_det_ne_zero hp A r1 fr tg hl' x1 zs t1 hb'
  have k2 := fun i k => exists_lineSeriesFunctionPair hp r1 fr hl' (fun ψ => ec ⊤ x ψ (Pi.single k 1) (κ.symm (x i))) (((ringLawsAndGerms_holds p Q ⊤ r x hp r1 fr).2 _ hl').1 _ (ri1 k _ trivial))
  rw [rg] at k1 k2
  obtain ⟨b1, P, ι, hP, d0⟩ := k1
  choose K hK using k2
  let ev := fun z => (Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp (lineSeriesFunctionPairs p (Set.range l)).subtype)
  have he : ∀ z f, ev z f = f.1.2 z := fun _ _ => rfl
  generalize hP' : (Matrix.of fun i k : Fin r => P (ι i) k.succ) = P' at d0
  replace hP : ∀ z i k, ev z (P' i k) = A.yv ⊤ x (lineCharacter (l ∘ κ) z) (V (ι i)) k.succ := fun z i k => hP' ▸ hP _ _ _
  let T : Matrix (Fin m) (Fin r) _ := .of fun j k => ∑ i, Y j i * K i k.succ
  have hN : T * P'.adjugate * P' = P'.det • T := by rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have cs : ∀ {z c}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter l z) (c ∘ κ.symm) := fun {z c} h => by
    have := cocycle_comp_mulAut h κ.symm ci fun _ => Iff.rfl
    rwa [show lineCharacter (l ∘ κ) z ∘ κ.symm = lineCharacter l z from funext fun u => by simp [lineCharacter]] at this
  have H : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → ∀ j c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c →
      P'.det.1.2 z * A.bz (lineCharacter l z) (c ∘ κ.symm) (V j) = ∑ i, ((T * P'.adjugate) j i).1.2 z * A.bz (lineCharacter (l ∘ κ) z) c (V (ι i)) := fun z o n j => by
    have e : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c → (fun k => P'.det.1.2 z * ev z (∑ i, Y j i * K i k) - ∑ i, ((T * P'.adjugate) j i).1.2 z * A.yv ⊤ x (lineCharacter (l ∘ κ) z) (V (ι i)) k) ⬝ᵥ (c ∘ x) =
        P'.det.1.2 z * A.bz (lineCharacter l z) (c ∘ κ.symm) (V j) - ∑ i, ((T * P'.adjugate) j i).1.2 z * A.bz (lineCharacter (l ∘ κ) z) c (V (ι i)) := fun c h => by
      simp only [map_sum, map_mul]
      simp only [ri2 _ _ _ h, ri2 _ _ _ (cs h), dotProduct, sub_mul, Finset.sum_sub_distrib, he, hY, hK, Function.comp_apply, cocycle_eq_sum_generators hp r1 fr h (κ.symm _), Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm] <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have f := e _ (cocycle_character_sub_one₂ (cocycle_zero_lineCharacter hp hl' o))
    rw [show (lineCharacter (l ∘ κ) z - 1) ∘ κ.symm = lineCharacter l z - 1 from funext fun u => by simp [lineCharacter], b0 j z o] at f
    simp only [b1 _ z o, mul_zero, Finset.sum_const_zero, sub_zero] at f
    rw [eq_zero_of_dotProduct_eq_zero_of_succ f (lineCharacter_sub_one_ne_zero hp hl' o n x1) fun k => by
      have := congrArg (ev z) (congrFun (congrFun hN j) k)
      rw [Matrix.mul_apply, map_sum] at this
      simp only [map_mul, Matrix.smul_apply, smul_eq_mul, hP] at this
      exact sub_eq_zero.2 this.symm] at e
    exact fun c h => sub_eq_zero.1 ((e c h).symm.trans (zero_dotProduct _))
  refine ⟨ι, P'.det, T * P'.adjugate, d0, fun j => by_contra fun n => ?_, fun z o n => ⟨H z o n, fun w h i => ?_⟩⟩
  · push Not at n
    obtain ⟨c, h, k⟩ := exists_form_ne_zero_at_zero_of_good_form hp zs.1 tg (V j) ((zs.2.2 _).2 ⟨_, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩)
    refine k ((ri2 _ _ _ h).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _))
    have y := series_eq_zero_of_vanishing_on_punctured_disc (P'.det * Y j i).2.1 fun z o z0 => by
      have := H z o z0 j _ (cocycle_comp_mulAut (ec4 _ (Pi.single i 1) (cocycle_zero_lineCharacter hp hl o)).1 κ ck fun _ => Iff.rfl)
      rw [Finset.sum_eq_zero fun i _ => by rw [← ((T * P'.adjugate) j i).2.1.2 z o, n, mp_zero, zero_mul], Function.comp_assoc, κ.self_comp_symm] at this
      exact (congrArg _ (hY j i z)).trans this
    have := (Y j i).2.1.2 0 (by simpa using (Fact.out : p.Prime).pos)
    rw [(mul_eq_zero.1 y).resolve_left d0, mp_zero, hY, show lineCharacter l 0 = 1 from funext fun u => by simp [lineCharacter]] at this
    exact this.symm
  · have : w ᵥ* (ev z).mapMatrix P' = 0 := funext fun k => (Finset.sum_congr rfl fun i _ => congrArg _ (hP z i k)).trans (h _ (ec4 _ (Pi.single k.succ 1) (cocycle_zero_lineCharacter hp hl' o)).1)
    have := congrFun (congrArg (· ᵥ* ((ev z).mapMatrix P').adjugate) this) i
    simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one, Matrix.zero_vecMul, ← RingHom.map_det] at this
    exact this
theorem zerosMatchOnStableLines_of_commutator (tg : A.IsProPGroupOfCurve₂) {κ : MulAut Q} (ck : Continuous κ) {u : ℂ_[p]} (u0 : u ≠ 0) (hu : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ v, l (κ v) = u * l v)
    (sc : HoldsNearIdentity₃ X fun s => ∀ μ, A.IsCompatibleAutomorphismPair s μ → ActsByScalars p ⊤ (κ * μ * κ⁻¹ * μ⁻¹)) : ZerosMatchOnStableLines A A (· ∘ κ) := by
  intro l m V G G₀ hl hl' fe wv zs hb _ hb₀
  have C := (co_holds p X hp _ _ _ Q _ A.mp ⊤).2
  have x0 : l (x 0) ≠ 0 := fun e => by
    have a := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1 1 1 (d1_zero _)
    exact one_ne_zero ((congrFun a.2.1 0).symm.trans (fe _ trivial e _ a.1))
  have x1 : (l ∘ κ) (x 0) ≠ 0 := (hu l hl.1 _).trans_ne (mul_ne_zero u0 x0)
  replace hb : ∀ W, A.bz 1 l W = 1 * X.ev W G := fun W => (hb W).trans (one_mul _).symm
  have hb' : ∀ W, A.bz 1 (l ∘ κ) W = u * X.ev W G := fun W => by
    have := congrFun ((C _ _ hl.1).2.1 (u - 1) _ hl.1) W
    rw [show (u - 1) • l + l = l ∘ κ from funext fun v => by simp [hu l hl.1]; ring] at this
    refine this.trans ?_
    change (u - 1) * A.bz 1 l W + A.bz 1 l W = _
    rw [hb]; ring
  have b0 := (exists_rows_good_line_det_ne_zero hp A r1 fr tg hl x0 zs one_ne_zero hb).1
  have b1 := (exists_rows_good_line_det_ne_zero hp A r1 fr tg hl' x1 zs u0 hb').1
  obtain ⟨ι, d, N, d0, N0, H⟩ := rows_line_relation_image hp A r1 fr tg ck hl hl' x0 x1 zs one_ne_zero u0 hb hb'
  choose i hi using N0
  refine ⟨fun j => V (ι (i j)), fun j => ?_, fun j k => ?_⟩
  · have := (hb₀ _).symm.trans (hb' (V (ι (i j))))
    rw [(zs.2.2 _).2 ⟨_, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩] at this
    exact (algebraMap (Qb p) ℂ_[p]).injective (by simpa using this)
  have : ∀ (s : X.Au) i, ∃ v, ∀ g ∈ A.J, s • (V i).1 = g • (V i).1 → A.π g = v := fun s i => by
    by_cases o : ∃ g ∈ A.J, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, fun g' a' b' => k2_pi A a' a (b'.symm.trans b)⟩
    · exact ⟨1, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q hq using this
  let L : AddSubgroup ℂ_[p] :=
    { carrier := Set.range l
      zero_mem' := ⟨1, trivial_cocycle_map_one hl.1⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, trivial_cocycle_map_mul hl.1 trivial trivial⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨_, additive_cocycle_inv hl.1 trivial⟩ }
  obtain ⟨n1, -, n2⟩ := (galoisActionAndLayers_holds p X hp Q A tg).2.2.1 ⊤
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ck
  refine (k2_ind j_l1 hp (V j).2.1 L (isCompact_range (continuousOn_univ.1 hl.1.2.1)) (N k (i k)).2.2 (N j (i j)).2.2 (hi k) (hi j)
    (fun s => l (κ (q s (ι (i j)))) + -l (q s j) + -l (κ (q s (ι (i k)))) + l (q s k)) (nearOne_mono (nearOne_and (nearOne_and (nearOne_and n0 n1) (nearOne_and wv.2 sc)) (nearOne_forall fun i => n2 (V i)))
      fun s ⟨⟨⟨st, μ, g, _⟩, w1, w2⟩, w3⟩ => ?_)).elim ?_
  swap
  · rintro _ ⟨⟨a, rfl⟩, e⟩
    refine ⟨a, 1, nearOne_mono e fun s y g g' v => ?_⟩
    simp only [Function.comp_apply, map_one, trivial_cocycle_map_one hl.1, add_zero]
    rw [hq s _ _ (v 0).1 (v 0).2.1, hq s _ _ (v 1).1 (v 1).2.1, hq s _ _ (v 0).2.2.1 (v 0).2.2.2, hq s _ _ (v 1).2.2.1 (v 1).2.2.2, ← y, sub_eq_add_neg, sub_eq_add_neg]
  choose γ w3 w4 using w3
  simp only [← fun i => hq s i _ (w3 i).1 (w4 i)]
  have kb := fun i ψ c ψ' c' => form_galois_equivariant_cyclotomicScalar A (ψ := ψ) (c := c) (ψ' := ψ') (c' := c') hp isOpen_univ g st (V i) (w3 i) (w4 i)
  replace w1 : ∀ v, l (μ v) = cyclotomicScalar (X.res s) * X.res s • l v := fun v => by rw [w1 μ g v trivial, pow_one]; rfl
  have w5 : ∀ v, (l ∘ κ) (μ v) = cyclotomicScalar (X.res s) * X.res s • (l ∘ κ) v := fun v => by
    rw [Function.comp_apply, hu l hl.1, Function.comp_apply, ← w1]
    exact (hu _ (cocycle_comp_mulAut hl.1 μ g.1 fun _ => Iff.rfl) v).symm
  have mi : Continuous μ.symm := (galois_action_graph_inv g).1
  generalize X.res s = σ at kb w1 w5 ⊢
  have W : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → ∃ a, ∀ j i, d.1.2 z * (σ • d.1.2 (σ⁻¹ • (cyclotomicScalar σ * z)) * lineCharacter l z (A.π (γ j)) * a * (N j i).1.2 z -
      d.1.2 z * σ • (N j i).1.2 (σ⁻¹ • (cyclotomicScalar σ * z)) * lineCharacter l z (κ (A.π (γ (ι i))))) = 0 := fun z o n => by
    obtain ⟨ψ, e, -⟩ := exists_character_eq_lineCharacter hp hl o
    obtain ⟨a, ha⟩ := w2 μ g ψ
    rw [e] at ha
    refine ⟨a, fun j => (H z o n).2 _ fun c h => ?_⟩
    have o' := (norm_inv_smul_cyclotomicScalar_mul σ z).trans_lt o
    have n' := norm_ne_zero_iff.1 ((norm_inv_smul_cyclotomicScalar_mul σ z).trans_ne (norm_ne_zero_iff.2 n))
    have a1 := lineCharacter_galois_apply σ w1 z
    have a2 := lineCharacter_galois_apply σ w5 z
    generalize σ⁻¹ • (cyclotomicScalar σ * z) = z' at o' n' a1 a2 ⊢
    have h1 := cocycle_galoisExtendCompletion (cocycle_comp_mulAut h μ g.1 fun _ => Iff.rfl) σ⁻¹
    rw [show galoisExtendCompletion σ⁻¹ ∘ lineCharacter (l ∘ κ) z ∘ μ = lineCharacter (l ∘ κ) z' from funext fun v => (congrArg (galoisExtendCompletion σ⁻¹) (a2 v)).trans (inv_smul_smul σ _)] at h1
    have cs : ∀ {z c}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter (l ∘ κ) z) c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter l z) (c ∘ κ.symm) := fun {z c} h => by
      have := cocycle_comp_mulAut h κ.symm ci fun _ => Iff.rfl
      rwa [show lineCharacter (l ∘ κ) z ∘ κ.symm = lineCharacter l z from funext fun u => by simp [lineCharacter]] at this
    obtain ⟨b, hc⟩ := ha _ (cs h)
    have h2 := d1_lin b (cocycle_character_sub_one₂ (cs h)) (cs h)
    have f1 := kb j _ _ _ _ (cs h1) (d1_lin (a - 1) (cs h) h2) (fun v _ => ⟨a1 v, by
      have := hc (μ v) trivial
      refine Eq.trans ?_ (smul_inv_smul σ _).symm
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply, Pi.one_apply] at this ⊢
      linear_combination -this⟩) (b0 j z o)
    have f3 : A.bz (lineCharacter l z) ((a - 1) • c ∘ κ.symm + (b • (lineCharacter l z - 1) + c ∘ κ.symm)) (V j) = a * A.bz (lineCharacter l z) (c ∘ κ.symm) (V j) := by
      rw [Cu.bz, (C _ _ (cs h)).2.1 _ _ h2, (C _ _ (cocycle_character_sub_one₂ (cs h))).2.1 _ _ (cs h)]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show CocycleForm X A.t A.B A.π _ _ _ = 0 from b0 j z o]
      ring
    have f2 := fun i => kb i _ _ _ _ h1 h (fun v _ => ⟨a2 v, (smul_inv_smul σ _).symm⟩) (b1 i z o)
    have f4 := congrArg (σ • ·) ((H z' o' n').1 j _ h1)
    simp only [galois_smul_sum_mul, k2_m, ← f1, ← f2, f3] at f4
    have f5 := (H z o n).1 j c h
    refine mul_left_cancel₀ (cyclotomicScalar_ne_zero σ) ?_
    rw [mul_zero, Finset.mul_sum, ← sub_eq_zero.2 (congrArg (d.1.2 z * ·) f4), show ∀ a b c e f g : ℂ_[p], a * (b * (c * e * (f * g))) = b * c * e * f * (a * g) from fun _ _ _ _ _ _ => by ring,
      f5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [show lineCharacter (l ∘ κ) z (A.π (γ (ι i))) = lineCharacter l z (κ (A.π (γ (ι i)))) from rfl]; ring
  have E := fun v => exp_mem_seriesOnDisc (hl.2 v trivial)
  have y := series_eq_zero_of_vanishing_on_punctured_disc (mul_mem (mul_mem d.2.1 d.2.1) (sub_mem (mul_mem (mul_mem (mul_mem (galoisSeries_mem_seriesOnDisc σ (N k (i k)).2.1) (N j (i j)).2.1) (E (κ (A.π (γ (ι (i k))))))) (E (A.π (γ j))))
    (mul_mem (mul_mem (mul_mem (galoisSeries_mem_seriesOnDisc σ (N j (i j)).2.1) (N k (i k)).2.1) (E (κ (A.π (γ (ι (i j))))))) (E (A.π (γ k)))))) fun z o n => by
      obtain ⟨a, ha⟩ := W z o n
      have a1 := ha j (i j)
      have a2 := ha k (i k)
      simp only [Prod.snd_mul, Prod.snd_sub, Pi.sub_apply, Pi.mul_apply, lineCharacter] at a1 a2 ⊢
      linear_combination (N k (i k)).1.2 z * NormedSpace.exp (z * l (A.π (γ k))) * a1 - (N j (i j)).1.2 z * NormedSpace.exp (z * l (A.π (γ j))) * a2
  replace y := (mul_eq_zero.1 y).resolve_left (mul_ne_zero d0 d0)
  simp only [Prod.fst_mul, Prod.fst_sub] at y
  simp only [expSeries_add₂]
  change ga σ (N k (i k)).1.1 * (N j (i j)).1.1 = _ * (N k (i k)).1.1 * ga σ (N j (i j)).1.1
  linear_combination ex (-l (A.π (γ j))) * ex (-l (κ (A.π (γ (ι (i k)))))) * y - ga σ (N k (i k)).1.1 * (N j (i j)).1.1 * expSeries_neg_mul (l (A.π (γ j))) -
    ga σ (N k (i k)).1.1 * (N j (i j)).1.1 * ex (-l (A.π (γ j))) * ex (l (A.π (γ j))) * expSeries_neg_mul (l (κ (A.π (γ (ι (i k))))))
omit hp r1 fr in
theorem z4_holds : ProPGrothendieck.HyperbolicCurves.Z4 := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg - inj ⟨S, fS, bad⟩
  obtain ⟨a, b, y, mc⟩ := z1_mc hp tg inj r1 fr
  refine nearOne_mono (nearOne_and (galois_acts_on_homs_by_cyclotomic_on_line hp A tg inj mc) (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S) from ⟨S, fS, fun _ h => h⟩)) fun s ⟨h, m⟩ κ g => ?_
  replace h := h κ g
  have zk : ∀ {μ : MulAut Q} {l : Q → ℂ_[p]}, Continuous μ → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ μ) := fun c z => cocycle_comp_mulAut z _ c fun _ => Iff.rfl
  refine ⟨⟨fun l z => ⟨zk g.1 z, fun e => funext fun v => by simpa using congrFun e (κ.symm v), fun _ _ _ => rfl⟩, ∅, Set.finite_empty, fun t _ μ ν g1 g2 l z => ⟨funext fun v => ?_, rfl⟩⟩,
    zerosMatchOnStableLines_of_commutator hp A r1 fr tg g.1 ((X.χ s).isUnit.map (zC p)).ne_zero h ⟨S, fS, fun t n μ g1 => ?_⟩⟩
  · obtain rfl := (galoisActionAndLayers_holds p X hp Q A tg).2.1 t μ ν g1 g2
    exact (h _ (zk g1.1 z) v).trans (h l z _).symm
  have g2 := galois_action_graph_mul (galois_action_graph_mul (galois_action_graph_mul g g1) (galois_action_graph_inv g)) (galois_action_graph_inv g1)
  refine bad _ (mul_mem (mul_mem (mul_mem m n) (inv_mem m)) (inv_mem n)) _ g2 ⟨g2.1, fun l z v _ => ?_⟩
  have := h _ (zk g1.1 z) (κ.symm (μ.symm v))
  simp only [Function.comp_apply, MulEquiv.apply_symm_apply] at this
  exact (h l z _).trans this.symm
end ProPGrothendieck.HyperbolicCurves
