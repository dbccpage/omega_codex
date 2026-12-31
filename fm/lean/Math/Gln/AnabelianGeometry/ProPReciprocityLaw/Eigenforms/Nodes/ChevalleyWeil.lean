import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineGerms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
open ProPGrothendieck ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [T2Space Q] [TotallyDisconnectedSpace Q] {F : SenTheoryCharts.ClosedCurveField p} {C : HyperbolicCurves.Cu F Q} {t : Character p Q}
  (odd : p ≠ 2) (curve : C.IsProPGroupOfCurve₂) (ht : IsOpen (t.ker : Set Q))
include odd curve ht

theorem exists_dual_cycle {I : Type} [Fintype I] {f : I → Q → ℂ_[p]} {w : I → ℕ} (weight : ∀ i, C.HasWeight₂ t.ker (w i) (f i))
    (independent : LinearIndependent ℂ_[p] fun i (u : t.ker) => f i u)
    (span : ∀ c, IsCocycle t c → ∃ b : I → ℂ_[p], ∀ u ∈ t.ker, c u = ∑ i, b i * f i u) (k : I) :
    ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (y : Fin n → Q), (∀ j, t (y j) = 1) ∧
      (∀ (c : Q → ℂ_[p]) (b : I → ℂ_[p]), (∀ u ∈ t.ker, c u = ∑ i, b i * f i u) → ∑ j, a j * c (y j) = b k) ∧
      HyperbolicCurves.HoldsNearIdentity₃ F fun s => ∀ κ, C.IsCompatibleAutomorphismPair s κ → CycleHasWeight t a y (w k) (F.res s) κ := by
  classical
  obtain ⟨n, a, v, hv⟩ := Submodule.mem_span_set'.1
    ((span_flip_eq_top_iff_linearIndependent.2 independent).ge (Submodule.mem_top (x := Pi.single k 1)))
  choose y hy using fun j => (v j).2
  have dual (i) : ∑ j, a j * f i (y j) = if i = k then 1 else 0 := by
    simpa [← hy, flip, Pi.single_apply] using congrFun hv i
  have expand {c : Q → ℂ_[p]} {b : I → ℂ_[p]} (hb : ∀ u ∈ t.ker, c u = ∑ i, b i * f i u) (a : Fin n → ℂ_[p])
      {z : Fin n → Q} (hz : ∀ j, z j ∈ t.ker) : ∑ j, a j * c (z j) = ∑ i, b i * ∑ j, a j * f i (z j) := by
    simp only [hb _ (hz _), Finset.mul_sum, mul_left_comm (a _)]
    exact Finset.sum_comm
  have value (c : Q → ℂ_[p]) (b : I → ℂ_[p]) (hb : ∀ u ∈ t.ker, c u = ∑ i, b i * f i u) :
      ∑ j, a j * c (y j) = b k := by
    simp [expand hb a fun j => (y j).2, dual]
  obtain ⟨-, unique, acts, -⟩ := galoisActionAndLayers_holds p F odd Q C curve
  refine ⟨n, a, fun j => y j, fun j => (y j).2, value,
    nearOne_mono (nearOne_and (acts ⟨t.ker, ht⟩).1 (nearOne_forall fun i => (weight i).2)) ?_⟩
  rintro s ⟨⟨κ', hκ', small⟩, hs⟩ κ hκ τ continuous hτ c hc
  obtain rfl := unique _ _ _ hκ hκ'
  obtain ⟨b, hb⟩ := span c hc
  have action (z : ℂ_[p]) : F.res s • z = τ z := congrFun (UniformSpace.Completion.ext (galoisExtendCompletion_continuous _)
    continuous fun z => (galoisExtendCompletion_coe _ z).trans (hτ z).symm) z
  have moved (i) : ∑ j, τ (a j) * f i (κ (y j)) = zC p (F.χ s) ^ w i * τ (∑ j, a j * f i (y j)) := by
    simp only [hs i κ hκ _ (y _).2, action, map_sum, map_mul, Finset.mul_sum, mul_left_comm (τ (a _))]
  rw [value c b hb, expand hb _ fun j => (t.ker.mul_mem_cancel_left (inv_mem (y j).2)).1 (small _)]
  simp only [moved, dual, apply_ite τ, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  exact mul_comm _ _

variable {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1 + 1) → Q} (marking : C.IsCuspMarking ⊤ a b y) (genus : 2 ≤ g) (ne : t ≠ 1)
include marking genus ne

theorem exists_cocycles : (∃ c, IsCocycle t c ∧ C.bz (point ht).1 c ≠ 0) ∧
    ∃ c, IsCocycle t c ∧ C.bz (point ht).1 c = 0 ∧ ∃ u ∈ t.ker, c u ≠ 0 := by
  obtain ⟨x, free⟩ : ∃ x : Fin (g + g + n + 1) → Q, HyperbolicCurves.Fr p ⊤ x := ⟨_, marking.1.1⟩
  have hr : 1 ≤ g + g + n := by omega
  have values (w) := (z3_H C odd hr free).U.2 _ w (point ht).2.1
  have cocycle (w) := (isCocycle_iff ht).2 (values w).1
  obtain ⟨m, hm⟩ := free.2.1 ⟨t.ker, ht⟩
  have order (u) : (point ht).1 u ^ p ^ m = 1 := by
    rw [← hm, point_apply, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
    exact (point_eq_one ht).2 (t.ker.pow_index_mem u)
  obtain ⟨γ, hγ⟩ := DFunLike.ne_iff.1 ne
  replace hγ : (point ht).1 γ ≠ 1 := mt (point_eq_one ht).1 hγ
  choose e lt he using fun k =>
    ((F.ep m).1.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective).eq_pow_of_pow_eq_one (order (y k)⁻¹)
  have formula := kernelDimension_holds p F odd Q C ⊤ _ x hr free g (n + 1) a b y (point ht) m e curve inferInstance marking
    ⟨m, fun u _ => order u⟩ ⟨γ, trivial, hγ⟩ fun k => ⟨lt k, (congrArg _ (he k)).trans (by
      rw [← ((point ht).2.1.2.2.2 _ trivial _ trivial).1, mul_inv_cancel, (point ht).2.1.2.2.1])⟩
  have sum : ∑ k, e k ≤ (n + 1 + 1) * p ^ m := by
    simpa using Finset.sum_le_card_nsmul Finset.univ e _ fun k _ => (lt k).le
  have pos := Nat.pos_of_neZero (p ^ m)
  constructor
  · by_contra! h
    rw [show C.Fi ⊤ x (point ht).1 = ⊤ from top_unique fun w _ => Submodule.subset_span (h _ (cocycle w)),
      finrank_top, Module.finrank_fin_fun] at formula
    nlinarith
  · by_contra! h
    have le : C.Fi ⊤ x (point ht).1 ≤ Submodule.span ℂ_[p] {fun i => (point ht).1 (x i) - 1} := by
      refine Submodule.span_le.2 fun w hw => Submodule.mem_span_singleton.2
        ⟨ec ⊤ x (point ht).1 w γ / ((point ht).1 γ - 1), Eq.trans (funext fun i => ?_) (values w).2.1⟩
      have zero := h _ (cocycle w) hw (γ * x i * γ⁻¹ * (x i)⁻¹) (by simp)
      rw [apply_commutator (cocycle w), ← point_apply ht, ← point_apply ht] at zero
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.2 hγ), Function.comp_apply]
      linear_combination -zero
    have small := (Submodule.finrank_mono le).trans ((finrank_span_le_card _).trans_eq (show _ = 1 by simp))
    nlinarith [Nat.zero_le (∑ k, e k)]

theorem exists_cycle {w : ℕ} (hw : w ≤ 1) : ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (y : Fin n → Q), (∀ i, t (y i) = 1) ∧
    (∃ c, IsCocycle t c ∧ ∑ i, a i * c (y i) ≠ 0) ∧
    HyperbolicCurves.HoldsNearIdentity₃ F fun s => ∀ κ, C.IsCompatibleAutomorphismPair s κ → CycleHasWeight t a y w (F.res s) κ := by
  obtain ⟨m₀, m₁, e, l, G, independent, forms, he, hl, basis⟩ :=
    weightsZeroAndOne_holds p F odd Q C curve ⟨⟨t.ker, ht⟩, t.normal_ker⟩
  have weight : ∀ i, C.HasWeight₂ t.ker (Sum.elim 0 1 i) (Sum.elim e l i) := Sum.rec (fun i => (he i).1) fun i => (hl i).1
  have restrict {c} (hc : IsCocycle t c) : NodalCurveWithGroup.IsCharacterCocyclePair t.ker 1 c :=
    d1_mono le_top ((isCocycle_iff ht).1 hc) fun _ hu => ((point_eq_one ht).2 hu).symm
  have span (c) (hc : IsCocycle t c) : ∃ b : _ → ℂ_[p], ∀ u ∈ t.ker, c u = ∑ i, b i * Sum.elim e l i u := by
    obtain ⟨b, hb, -⟩ := basis c (restrict hc)
    exact ⟨Sum.elim b.1 b.2, fun u hu => by simpa using hb u hu⟩
  have form {c} {b : _ → ℂ_[p]} (hb : ∀ u ∈ t.ker, c u = ∑ i, b i * Sum.elim e l i u) (V) :
      C.bz (point ht).1 c V = ∑ i, b (.inr i) * (F.ev V (G i) : ℂ_[p]) := by
    obtain ⟨cocycle, sum⟩ := cocycle_finset_sum_and_form_sum (A := C) odd co_holds ⟨t.ker, ht⟩ .univ (fun i => (weight i).1) b
    have : C.bz 1 _ = C.bz (point ht).1 c := ((co_holds p F odd _ _ _ Q _ C.mp ⟨t.ker, ht⟩).2 _ _ cocycle).1 _ _
      (fun _ hu => ((point_eq_one ht).2 hu).symm) fun u hu => by simp [hb u hu]
    rw [← this, sum]
    simp [(he _).2, (hl _).2]
  obtain ⟨k, c, b, rfl, hc, hb, nonzero⟩ : ∃ (k : Fin m₀ ⊕ Fin m₁) (c : _) (b : _ → ℂ_[p]),
      Sum.elim (γ := ℕ) 0 1 k = w ∧ IsCocycle t c ∧ (∀ u ∈ t.ker, c u = ∑ i, b i * Sum.elim e l i u) ∧ b k ≠ 0 := by
    by_contra! h
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 hw
    · obtain ⟨c, hc, zero, u, hu, nonzero⟩ := (exists_cocycles odd curve ht marking genus ne).2
      obtain ⟨b, hb⟩ := span c hc
      have right := coefficient_eq_zero_of_values_sum_eq_zero odd C independent (fun i => ((forms _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1)
        (fun i => b (.inr i)) fun V => (form hb V).symm.trans (congrFun zero V)
      exact nonzero (by simp [hb u hu, fun i => h (.inl i) c b rfl hc hb, right])
    · obtain ⟨c, hc, nonzero⟩ := (exists_cocycles odd curve ht marking genus ne).1
      obtain ⟨b, hb⟩ := span c hc
      exact nonzero (funext fun V => by simp [form hb V, fun i => h (.inr i) c b rfl hc hb])
  obtain ⟨n, a, y, hy, value, near⟩ := exists_dual_cycle odd curve ht weight
    (Fintype.linearIndependent_iff.2 fun b hb => by
      have h := (basis 0 (dp_z0 (restrict hc))).unique (y₁ := (b ∘ .inl, b ∘ .inr)) (y₂ := 0)
        (fun u hu => by simpa using (congrFun hb ⟨u, hu⟩).symm) (by simp)
      exact Sum.rec (congrFun (congrArg Prod.fst h)) (congrFun (congrArg Prod.snd h))) span k
  exact ⟨n, a, y, hy, ⟨c, hc, (value c b hb).trans_ne nonzero⟩, near⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes.Library
