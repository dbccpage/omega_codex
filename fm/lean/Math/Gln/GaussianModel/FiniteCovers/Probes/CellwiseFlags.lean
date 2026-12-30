import Gln.GaussianModel.FiniteCovers.Probes.Jets
import Gln.GaussianModel.FiniteCovers.Probes.StepFunctions

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules MeasureTheory Set Filter

variable {Z : Flow} {α β ι : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  (K : (Z → ℝ) → α) (ψ : Z → ℝ)

structure Fibred (w : ℝ) (P : α → Prop) : Prop where
  profile : IsOpenProfile ψ
  pos : 0 < w
  rk_top : rk (⊤ : α) = 1
  rk_K {U} : IsOpen U → rk (K (U.indicator ψ)) = 1 - mass (U.indicator ψ) / w
  anti {U V} : IsOpen U → IsOpen V → U ⊆ V → K (V.indicator ψ) ≤ K (U.indicator ψ)
  apart {U V} : IsOpen U → IsOpen V → Disjoint U V → K (U.indicator ψ) ⊔ K (V.indicator ψ) = ⊤
  lat : IsLat P
  rk_inf {X} (φ) : P X → rk (X ⊓ K φ) = rk X * rk (K φ)

def HasShare (X : α) (r : ℝ) : Prop := ∀ ⦃U⦄, IsOpen U → exc X (K (U.indicator ψ)) = r * cork (K (U.indicator ψ))

open Classical in
def cellwise (N : Z → α) : α := K ψ ⊔ if h : (range N).Finite then glue h.toFinset (fun X => K ((cellOf N X).indicator ψ)) id else ⊤

open Classical in
def cellFlag (y : Z → GaussianFoundations.Flag α) : GaussianFoundations.Flag (Jets (K ψ)) :=
  if h : ∃ F : GaussianFoundations.Flag (Jets (K ψ)), ∀ t, (F t).1 = cellwise K ψ (y · t) then h.choose else 0

theorem le_cellwise (N : Z → α) : K ψ ≤ cellwise K ψ N := le_sup_left

structure CellIn (P : α → Prop) (y : Z → GaussianFoundations.Flag α) : Prop where
  stepwise : Stepwise y
  isIn (z) : (y z).In P

variable {K ψ} {w r : ℝ} {P : α → Prop} {s : Finset ι} {U : ι → Set Z} {N N' : Z → α} {X : α} {y y' : Z → GaussianFoundations.Flag α}

theorem CellIn.mul_right (h : CellIn P y) (u : Z) : CellIn P fun z => y (z * u) := ⟨h.stepwise.mul_right u, fun _ => h.isIn _⟩

theorem CellIn.const {y : GaussianFoundations.Flag α} (h : y.In P) : CellIn P fun _ : Z => y := ⟨.const y, fun _ => h⟩

theorem CellIn.mono {Q : α → Prop} (h : CellIn P y) (l : ∀ X, P X → Q X) : CellIn Q y := ⟨h.stepwise, fun z t => l _ (h.isIn z t)⟩

theorem _root_.GaussianFoundations.Rules.IsOpenProfile.onOpen (h : IsOpenProfile ψ) {U : Set Z} (o : IsOpen U) : IsOpenProfile (U.indicator ψ) := by
  have n : 0 ≤ U.indicator ψ := indicator_nonneg fun z _ => h.nonneg z
  refine ⟨n, fun z a l => ?_, h.bdd.range_mono _ (indicator_le_self' fun z _ => h.nonneg z), h.compact.mono (by simp)⟩
  by_cases m : z ∈ U
  · filter_upwards [o.eventually_mem m, h.lsc z a (by simpa [m] using l)] with x m l; simpa [m]
  · exact .of_forall fun x => lt_of_lt_of_le (by simpa [m] using l) (n x)

namespace Fibred
variable (h : Fibred K ψ w P)
include h

theorem restrict {U : Set Z} (o : IsOpen U) : Fibred K (U.indicator ψ) w P := by
  refine ⟨h.profile.onOpen o, h.pos, h.rk_top, ?_, ?_, ?_, h.lat, h.rk_inf⟩ <;> simp only [indicator_indicator]
  · exact fun u => h.rk_K (u.inter o)
  · exact fun u v l => h.anti (u.inter o) (v.inter o) (inter_subset_inter_left _ l)
  · exact fun u v d => h.apart (u.inter o) (v.inter o) (d.mono inter_subset_left inter_subset_left)

theorem jetCorank_indicator_eq_mass_div {U : Set Z} (o : IsOpen U) : cork (K (U.indicator ψ)) = mass (U.indicator ψ) / w := by rw [cork, h.rk_top, h.rk_K o]; ring

theorem le_cell {U : Set Z} (o : IsOpen U) : K ψ ≤ K (U.indicator ψ) := by simpa using h.anti o isOpen_univ (subset_univ U)

theorem K_zero : K 0 = ⊤ := by
  have := h.rk_K isOpen_empty
  rw [indicator_empty'] at this
  exact eq_of_le_of_rk_le le_top (by simp [this, h.rk_top])

theorem cell_eq_top {U : Set Z} (e : ¬∃ z ∈ U, ψ z ≠ 0) : K (U.indicator ψ) = ⊤ := by
  rw [← h.K_zero]; congr 1; ext z; simp_all

theorem jetCorank_eq_mass_div₂ : cork (K ψ) = mass ψ / w := by simpa using h.jetCorank_indicator_eq_mass_div isOpen_univ

theorem rk_jets_top (p : 0 < mass ψ) : rk (⊤ : Jets (K ψ)) = 1 := Jets.rk_top (corank_pos_iff_ne_top.1 (h.jetCorank_eq_mass_div₂ ▸ div_pos p h.pos))

theorem splits (c : IsPartition ψ s U) : Splits (K ψ) s fun i => K ((U i).indicator ψ) := by
  have a : cork (s.inf fun i => K ((U i).indicator ψ)) = ∑ i ∈ s, cork (K ((U i).indicator ψ)) := by
    obtain ⟨o, d, -⟩ := c
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s n ih =>
      rw [Finset.coe_cons, pairwiseDisjoint_insert_of_notMem n] at d
      have u : IsOpen (⋃ j ∈ s, U j) := isOpen_biUnion fun j _ => o j
      have e : K ((U i).indicator ψ) ⊔ s.inf (fun i => K ((U i).indicator ψ)) = ⊤ := top_unique <|
        (h.apart (o i) u (by simpa using d.2)).ge.trans (sup_le_sup_left (Finset.le_inf fun j m => h.anti (o j) u (subset_biUnion_of_mem m)) _)
      rw [Finset.inf_cons, Finset.sum_cons, ← ih d.1, ← corank_inf_add_sup, e]; simp
  have b : ∑ i ∈ s, cork (K ((U i).indicator ψ)) = cork (K ψ) := by
    simp only [h.jetCorank_indicator_eq_mass_div (c.isOpen _), ← Finset.sum_div, c.sum_mass h.profile.profile.integrable, h.jetCorank_eq_mass_div₂]
  refine ⟨fun i _ => h.le_cell (c.isOpen i), (eq_of_le_of_rk_le (Finset.le_inf fun i _ => h.le_cell (c.isOpen i)) ?_).symm, b⟩
  rw [b, cork, cork] at a; linarith

theorem hasShare (x : P X) : HasShare K ψ X (rk X) := fun U _ => by rw [excess_eq_rank_sub_rank_inf₂, h.rk_inf _ x, cork, h.rk_top]; ring

theorem hasShare_sh (e : ∃ r, HasShare K ψ X r) : HasShare K ψ X (sh (K ψ) X) := fun U o => by
  obtain ⟨r, e⟩ := e
  by_cases n : K ψ = ⊤
  · rw [e o, top_unique (n.ge.trans (h.le_cell o))]; simp
  · have := e isOpen_univ
    rw [indicator_univ] at this
    rw [e o, sh, this, mul_div_cancel_right₀ _ (corank_pos_iff_ne_top.2 n).ne']

theorem rk_sup (φ) (x : P X) : rk (X ⊔ K φ) = rk X + rk (K φ) - rk X * rk (K φ) := by linarith [rk_sup_add_inf X (K φ), h.rk_inf φ x]

theorem sh_eq (p : 0 < mass ψ) (x : P X) : sh (K ψ) X = rk X := by
  have := h.hasShare x isOpen_univ
  rw [indicator_univ] at this
  rw [sh, this, mul_div_cancel_right₀ _ (h.jetCorank_eq_mass_div₂ ▸ div_pos p h.pos).ne']

theorem cellwise_eq (n : Stepwise N) : cellwise K ψ N = glue n.finite.toFinset (fun X => K ((cellOf N X).indicator ψ)) id := by
  rw [cellwise, dite_eq_left n.finite]; exact sup_eq_right.2 ((h.splits (n.isPartition ψ)).le_glue _)

theorem cellwise_le (n : Stepwise N) {U : Set Z} (o : IsOpen U) (e : ∀ z ∈ U, ψ z ≠ 0 → N z = X) : cellwise K ψ N ≤ X ⊔ K (U.indicator ψ) := by
  by_cases k : ∃ z ∈ U, ψ z ≠ 0
  swap; · simp [h.cell_eq_top k]
  obtain ⟨z, m, k⟩ := k
  have v : IsOpen (U ∩ {z | 0 < ψ z}) := o.inter (h.profile.lsc.isOpen_preimage 0)
  have : U.indicator ψ = (U ∩ {z | 0 < ψ z}).indicator ψ := by
    rw [← indicator_indicator, indicator_eq_self (s := {z | 0 < ψ z}) |>.2 fun z n => (h.profile.nonneg z).lt_of_ne' n]
  rw [h.cellwise_eq n, this]
  exact (glue_le (i := X) (n.finite.mem_toFinset.2 ⟨z, e z m k⟩)).trans
    (sup_le_sup_left (h.anti v (isOpen_cellOf ..) (interior_maximal (fun z m => e z m.1 m.2.ne') v)) _)

theorem le_cellwise_of (n : Stepwise N) (l : ∀ z, X ≤ N z ⊔ K ((cellOf N (N z)).indicator ψ)) : X ≤ cellwise K ψ N := by
  simpa [h.cellwise_eq n, le_glue_iff] using l

theorem excess_cellwise_kernel (n : Stepwise N) {r : α → ℝ} (e : ∀ z, HasShare K ψ (N z) (r (N z))) :
    w * exc (cellwise K ψ N) (K ψ) = ∫ z, ψ z * r (N z) := by
  rw [h.cellwise_eq n, (h.splits (n.isPartition ψ)).excess_glue, Finset.mul_sum,
    (n.isPartition ψ).integral_eq h.profile.profile.integrable (c := r) fun _ _ _ m _ => congrArg r (eq_of_mem_cellOf m)]
  refine Finset.sum_congr rfl fun X m => ?_
  obtain ⟨z, rfl⟩ := n.finite.mem_toFinset.1 m
  have := h.pos
  rw [id, e z (isOpen_cellOf ..), h.jetCorank_indicator_eq_mass_div (isOpen_cellOf ..)]; field_simp

theorem sh_cellwise' (n : Stepwise N) {r : α → ℝ} (e : ∀ z, HasShare K ψ (N z) (r (N z))) :
    sh (K ψ) (cellwise K ψ N) = meanOver ψ fun z => r (N z) := by
  rw [meanOver, ← h.excess_cellwise_kernel n e, sh, h.jetCorank_eq_mass_div₂, div_div_eq_mul_div, mul_comm]

theorem cellwise_eq_glue' (n : Stepwise N) (e : ∀ z, ∃ r, HasShare K ψ (N z) r) (c : IsPartition ψ s U) {X : ι → α}
    (x : ∀ i ∈ s, ∀ z ∈ U i, ψ z ≠ 0 → N z = X i) : cellwise K ψ N = glue s (fun i => K ((U i).indicator ψ)) X := by
  refine eq_of_le_of_rk_le (le_glue_iff.2 fun i m => h.cellwise_le n (c.isOpen i) (x i m)) ?_
  have a := h.excess_cellwise_kernel n fun z => h.hasShare_sh (e z)
  rw [c.integral_eq h.profile.profile.integrable fun i m z u k => congrArg (sh (K ψ)) (x i m z u k), excess_of_ge₂ (le_cellwise ..)] at a
  rw [(h.splits c).rk_glue, ← le_sub_iff_add_le', ← mul_le_mul_iff_right₀ h.pos, a, Finset.mul_sum]
  refine Finset.sum_le_sum fun i m => le_of_eq ?_
  have : exc (X i) (K ((U i).indicator ψ)) = sh (K ψ) (X i) * cork (K ((U i).indicator ψ)) := by
    by_cases k : ∃ z ∈ U i, ψ z ≠ 0
    · obtain ⟨z, u, k⟩ := k; exact x i m z u k ▸ h.hasShare_sh (e z) (c.isOpen i)
    · simp [h.cell_eq_top k]
  have p := h.pos
  rw [this, h.jetCorank_indicator_eq_mass_div (c.isOpen i)]; field_simp

theorem cellwise_eq_glue (n : Stepwise N) (p : ∀ z, P (N z)) (c : IsPartition ψ s U) {X : ι → α}
    (x : ∀ i ∈ s, ∀ z ∈ U i, ψ z ≠ 0 → N z = X i) : cellwise K ψ N = glue s (fun i => K ((U i).indicator ψ)) X :=
  h.cellwise_eq_glue' n (fun z => ⟨_, h.hasShare (p z)⟩) c x

theorem cellwise_comp {f : Z → ι} (n : Stepwise f) (X : ι → α) (p : ∀ z, P (X (f z))) :
    cellwise K ψ (fun z => X (f z)) = glue n.finite.toFinset (fun i => K ((cellOf f i).indicator ψ)) X :=
  h.cellwise_eq_glue (n.comp X) p (n.isPartition ψ) fun _ _ _ m _ => congrArg X (eq_of_mem_cellOf m)

theorem corank_cellwise (n : Stepwise N) (p : ∀ z, P (N z)) : w * cork (cellwise K ψ N) = ∫ z, ψ z * (1 - rk (N z)) := by
  have i := h.profile.profile.integrable
  simp only [mul_one_sub]
  rw [integral_sub i ((n.comp rk).integrable i), ← h.excess_cellwise_kernel n fun z => h.hasShare (p z), excess_eq_corank_sub, sup_eq_left.2 (le_cellwise ..),
    h.jetCorank_eq_mass_div₂, mul_sub, mul_div_cancel₀ _ h.pos.ne', mass]; ring

theorem sh_cellwise (n : Stepwise N) (p : ∀ z, P (N z)) : sh (K ψ) (cellwise K ψ N) = meanOver ψ fun z => rk (N z) :=
  h.sh_cellwise' n fun z => h.hasShare (p z)

theorem cellwise_const (X : α) : cellwise K ψ (fun _ => X) = X ⊔ K ψ := by
  rw [h.cellwise_eq (.const X), show (Stepwise.const (Z := Z) X).finite.toFinset = {X} by ext; simp]; simp [glue, cellOf]

section
variable (n : Stepwise N) (p : ∀ z, P (N z)) (n' : Stepwise N') (p' : ∀ z, P (N' z))
include n p n' p'

theorem cellwise_sup : cellwise K ψ N ⊔ cellwise K ψ N' = cellwise K ψ fun z => N z ⊔ N' z := by
  rw [h.cellwise_comp (n.prod n') (fun x => x.1 ⊔ x.2) fun z => h.lat.sup (p z) (p' z), ← (h.splits ((n.prod n').isPartition ψ)).glue_sup,
    ← h.cellwise_comp (n.prod n') _ p, ← h.cellwise_comp (n.prod n') _ p']

theorem cellwise_inf : cellwise K ψ N ⊓ cellwise K ψ N' = cellwise K ψ fun z => N z ⊓ N' z := by
  rw [h.cellwise_comp (n.prod n') (fun x => x.1 ⊓ x.2) fun z => h.lat.inf (p z) (p' z),
    show cellwise K ψ N = _ from h.cellwise_comp (n.prod n') Prod.fst p, show cellwise K ψ N' = _ from h.cellwise_comp (n.prod n') Prod.snd p',
    glue, glue, ← Finset.inf_inf]
  refine Finset.inf_congr rfl fun x m => (eq_of_le_of_rk_le (le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_).symm
  obtain ⟨z, rfl⟩ := (n.prod n').finite.mem_toFinset.1 m
  dsimp only; generalize (cellOf _ _).indicator ψ = φ
  have a := rk_sup_add_inf (N z ⊔ K φ) (N' z ⊔ K φ)
  rw [← sup_sup_distrib_right, h.rk_sup φ (h.lat.sup (p z) (p' z)), h.rk_sup φ (p z), h.rk_sup φ (p' z)] at a
  rw [h.rk_sup φ (h.lat.inf (p z) (p' z))]
  linear_combination a - (1 - rk (K φ)) * rk_sup_add_inf (N z) (N' z)

theorem excess_cellwise : w * exc (cellwise K ψ N) (cellwise K ψ N') = ∫ z, ψ z * exc (N z) (N' z) := by
  have i := h.profile.profile.integrable
  rw [excess_eq_corank_sub, h.cellwise_sup n p n' p', mul_sub, h.corank_cellwise n' p', h.corank_cellwise (n.map₂ n' _) fun z => h.lat.sup (p z) (p' z),
    ← integral_sub ((n'.comp (1 - rk ·)).integrable i) ((n.map₂ n' fun X Y => 1 - rk (X ⊔ Y)).integrable i)]
  congr 1 with z; rw [exc]; ring

theorem dist_cellwise : w * dist (cellwise K ψ N) (cellwise K ψ N') = ∫ z, ψ z * dist (N z) (N' z) := by
  have i := h.profile.profile.integrable
  simp only [dist_eq_excess_add_excess, mul_add]
  rw [h.excess_cellwise n p n' p', h.excess_cellwise n' p' n p, integral_add ((n.map₂ n' _).integrable i) ((n'.map₂ n _).integrable i)]

theorem cellwise_mono (l : ∀ᵐ z, ψ z ≠ 0 → N z ≤ N' z) : cellwise K ψ N ≤ cellwise K ψ N' := by
  have := (h.excess_cellwise n p n' p').trans (integral_eq_zero_of_ae (l.mono fun z l => by simpa [or_iff_not_imp_left] using l))
  simpa [h.pos.ne'] using this

theorem cellwise_congr (e : ∀ᵐ z, ψ z ≠ 0 → N z = N' z) : cellwise K ψ N = cellwise K ψ N' :=
  (h.cellwise_mono n p n' p' (e.mono fun _ e k => (e k).le)).antisymm (h.cellwise_mono n' p' n p (e.mono fun _ e k => (e k).ge))

omit n' p'

theorem cellwise_restrict {U : Set Z} (o : IsOpen U) : cellwise K (U.indicator ψ) N = cellwise K ψ N ⊔ K (U.indicator ψ) := by
  have l (X) : K ((cellOf N X).indicator ψ) ≤ K ((cellOf N X).indicator (U.indicator ψ)) := by
    rw [indicator_indicator]; exact h.anti ((isOpen_cellOf ..).inter o) (isOpen_cellOf ..) inter_subset_left
  have := (h.splits (n.isPartition ψ)).glue_sup id fun X => K ((cellOf N X).indicator (U.indicator ψ))
  rw [(h.restrict o).cellwise_eq n, h.cellwise_eq n, ← ((h.restrict o).splits (n.isPartition _)).inf_eq]
  have _ := p
  simpa only [glue, sup_assoc, sup_eq_left.2 (l _)] using this.symm

theorem cellwise_eq_inf (c : IsPartition ψ s U) : cellwise K ψ N = s.inf fun i => cellwise K ((U i).indicator ψ) N := by
  have a : w * cork (glue s (fun i => K ((U i).indicator ψ)) fun _ => cellwise K ψ N) = w * cork (cellwise K ψ N) := by
    rw [(h.splits c).corank_glue₂, Finset.mul_sum, h.corank_cellwise n p]
    refine .trans (Finset.sum_congr rfl fun i _ => ?_) ((c.mono fun _ => left_ne_zero_of_mul).sum_mass ((n.comp (1 - rk ·)).integrable h.profile.profile.integrable))
    rw [← h.cellwise_restrict n p (c.isOpen i), (h.restrict (c.isOpen i)).corank_cellwise n p]; simp only [mass, indicator_mul_left]
  simp only [h.cellwise_restrict n p (c.isOpen _)]
  have a := mul_left_cancel₀ h.pos.ne' a
  exact eq_of_le_of_rk_le (le_glue_self ..) (by rw [cork, cork, glue] at a; linarith)

theorem map_cellwise {f : Flag.Map α β} (sp : f.IsSpec) {Q : β → Prop} (k : Fibred (fun φ => f (K φ)) ψ w Q) (q : ∀ z, Q (f (N z))) :
    f (cellwise K ψ N) = cellwise (fun φ => f (K φ)) ψ fun z => f (N z) := by
  have a := k.corank_cellwise (n.comp f) q
  simp only [sp.rk_eq, ← h.corank_cellwise n p] at a
  have a := mul_left_cancel₀ h.pos.ne' a
  refine eq_of_le_of_rk_le ?_ (by rw [cork, cork, h.rk_top, k.rk_top] at a; rw [sp.rk_eq]; linarith)
  rw [k.cellwise_comp n f q, h.cellwise_eq n, le_glue_iff]
  refine fun X m => (f.mono (glue_le m)).trans (eq_of_le_of_rk_le (f.le_sup ..) ?_).ge
  obtain ⟨z, rfl⟩ := n.finite.mem_toFinset.1 m
  rw [id, sp.rk_eq, h.rk_sup _ (p z), k.rk_sup _ (q z), sp.rk_eq, sp.rk_eq]

end

theorem val_cellFlag' (n : Stepwise y) (e : ∀ z t, ∃ r, HasShare K ψ (y z t) r) (t : ℝ) : (cellFlag K ψ y t).1 = cellwise K ψ (y · t) := by
  obtain ⟨ν, fin, a, b⟩ := n.exists_mixture h.profile fun y => (y.map (jet (K ψ))).law
  suffices x : ∃ F : GaussianFoundations.Flag (Jets (K ψ)), ∀ t, (F t).1 = cellwise K ψ (y · t) by rw [cellFlag, dite_eq_left x]; exact x.choose_spec t
  refine ⟨⟨fun t => ⟨cellwise K ψ (y · t), le_cellwise ..⟩, fun s t l => ?_, ν, fin, ?_, fun t => ?_, ?_⟩, fun _ => rfl⟩
  · have g (t : ℝ) := h.cellwise_eq_glue' (n.comp (· t)) (e · t) (n.isPartition ψ) (X := (· t)) fun _ _ _ m _ => by rw [eq_of_mem_cellOf m]
    simp only [Jets.le_def, g]
    exact glue_mono fun y _ => le_sup_of_le_left (y.antitone l)
  · simp only [a, law_univ, Jets.rk_def, Jets.val_top]
    rw [← h.sh_cellwise' (.const ⊤) fun _ => h.hasShare_sh ⟨_, h.hasShare h.lat.top⟩, h.cellwise_const, sh_sup_self]
  · simp only [a, law_Ici, Flag.map_apply, rk_jet]
    exact (h.sh_cellwise' (n.comp (· t)) fun z => h.hasShare_sh (e z t)).symm
  · exact (memLp_two_iff_integrable_sq (by fun_prop)).2 (b _ fun _ => Flag.integrable_sq _).1

theorem cellFlag_const (y : GaussianFoundations.Flag α) : cellFlag K ψ (fun _ => y) = y.map (jet (K ψ)) := by
  have x : ∃ F : GaussianFoundations.Flag (Jets (K ψ)), ∀ t, (F t).1 = cellwise K ψ fun _ => y t := ⟨y.map (jet _), fun _ => (h.cellwise_const _).symm⟩
  ext t; rw [cellFlag, dite_eq_left x, x.choose_spec, h.cellwise_const]; rfl

theorem cellFlag_ind (n : Stepwise N) (p : ∀ z, P (N z)) : cellFlag K ψ (fun z => ind (N z)) = ind (jet (K ψ) (cellwise K ψ N)) := by
  ext t
  rw [h.val_cellFlag' (n.comp _) fun z t => ⟨_, h.hasShare (h.lat.ind (p z) t)⟩]
  simp only [ind_apply]; split_ifs <;> simp [h.cellwise_const, le_cellwise]

variable (c : CellIn P y)
include c

theorem val_cellFlag (t : ℝ) : (cellFlag K ψ y t).1 = cellwise K ψ (y · t) := h.val_cellFlag' c.stepwise (fun z t => ⟨_, h.hasShare (c.isIn z t)⟩) t

theorem cellFlag_apply (t : ℝ) : cellFlag K ψ y t = jet (K ψ) (cellwise K ψ (y · t)) := by rw [← h.val_cellFlag c, jet_val]

theorem joint_cellFlag (c' : CellIn P y') : letI J := joint (cellFlag K ψ y) (cellFlag K ψ y')
    (∀ S, J.real S = meanOver ψ fun z => (joint (y z) (y' z)).real S) ∧
      ∀ g : ℝ × ℝ → ℝ, (∀ x x' : GaussianFoundations.Flag α, Integrable g (joint x x')) → ∫ x, g x ∂J = meanOver ψ fun z => ∫ x, g x ∂joint (y z) (y' z) := by
  obtain ⟨ν, fin, a, b⟩ := (c.stepwise.prod c'.stepwise).exists_mixture h.profile fun y => joint y.1 y.2
  rw [joint_eq (cellFlag K ψ y) _ (J := ν) fun s t => ?_]
  · exact ⟨a, fun g i => (b g fun _ => i ..).2⟩
  rw [a, Jets.rk_def, Jets.val_inf, h.val_cellFlag c, h.val_cellFlag c', h.cellwise_inf (c.stepwise.comp (· s)) (c.isIn · s) (c'.stepwise.comp (· t)) (c'.isIn · t),
    h.sh_cellwise (c.stepwise.map₂ c'.stepwise fun x x' => x s ⊓ x' t) fun z => h.lat.inf (c.isIn z s) (c'.isIn z t)]
  simp only [joint_quadrant]

theorem mean_cellFlag : (cellFlag K ψ y).mean = meanOver ψ fun z => (y z).mean := by
  simpa using (h.joint_cellFlag c c).2 _ integrable_fst

theorem norm_cellFlag : ‖cellFlag K ψ y‖ ^ 2 = meanOver ψ fun z => ‖y z‖ ^ 2 := by
  simp only [← pair_self]; exact (h.joint_cellFlag c c).2 _ Flag.integrable_mul

theorem cellFlag_lawSupportedIn {S : Set ℝ} (s : ∀ z, (y z).LawSupportedIn S) : (cellFlag K ψ y).LawSupportedIn S := by
  obtain ⟨ν, fin, a, -⟩ := c.stepwise.exists_mixture h.profile Flag.law
  have e (z) : (y z).law.real {x | x ∉ S} = 0 := (measureReal_eq_zero_iff).2 (ae_iff.1 (s z))
  rw [LawSupportedIn, law_eq _ (μ := ν) fun t => ?_, ae_iff, ← measureReal_eq_zero_iff, a]
  · simp [e, meanOver]
  · simp [a, h.cellFlag_apply c, h.sh_cellwise (c.stepwise.comp (· t)) (c.isIn · t)]

theorem cellFlag_comp {φ : ℝ → ℝ} (s : Score φ) : cellFlag K ψ (fun z => (y z).comp φ s) = (cellFlag K ψ y).comp φ s := by
  ext t
  rw [h.val_cellFlag ⟨c.stepwise.comp (·.comp φ s), fun z => (c.isIn z).comp h.lat s⟩]
  obtain e | e | ⟨a, e⟩ := s.cases t
  · simp [comp_apply_bot _ s fun x => not_le.1 (e x), h.cellwise_const]
  · simp [comp_apply_top _ s e, h.cellwise_const]
  · simp only [Flag.comp_apply _ s e, h.val_cellFlag c]

theorem cellFlag_smul (a : ℝ) : cellFlag K ψ (fun z => a • y z) = a • cellFlag K ψ y := h.cellFlag_comp c _

theorem meanOn_cellFlag (n : Stepwise N) (p : ∀ z, P (N z)) :
    (cellFlag K ψ y).meanOn (jet (K ψ) (cellwise K ψ N)) = meanOver ψ fun z => (y z).meanOn (N z) := by
  simp only [← pair_ind, ← h.cellFlag_ind n p]
  exact (h.joint_cellFlag c ⟨n.comp _, fun z => h.lat.ind (p z)⟩).2 _ Flag.integrable_mul

variable (c' : CellIn P y')
include c'

theorem pair_cellFlag : pair (cellFlag K ψ y) (cellFlag K ψ y') = meanOver ψ fun z => pair (y z) (y' z) :=
  (h.joint_cellFlag c c').2 _ Flag.integrable_mul

theorem d2_cellFlag : d2 (cellFlag K ψ y) (cellFlag K ψ y') ^ 2 = meanOver ψ fun z => d2 (y z) (y' z) ^ 2 := by
  simp only [d2_sq_eq_integral]; exact (h.joint_cellFlag c c').2 _ fun _ _ => (memLp_sub ..).integrable_sq

theorem d2_cellFlag_le {ε : ℝ} (p : 0 ≤ ε) (l : ∀ᵐ z, ψ z ≠ 0 → d2 (y z) (y' z) ≤ ε) : d2 (cellFlag K ψ y) (cellFlag K ψ y') ≤ ε := by
  refine le_of_sq_le_sq ?_ p
  rw [h.d2_cellFlag c c']
  obtain m | m := (mass_nonneg h.profile.profile).eq_or_lt
  · simp [meanOver, ← m, sq_nonneg]
  exact meanOver_le h.profile m (c.stepwise.map₂ c'.stepwise (d2 · · ^ 2)) (l.mono fun z l n => pow_le_pow_left₀ (d2_nonneg ..) (l n) 2)

theorem dist_cellFlag : dist (cellFlag K ψ y) (cellFlag K ψ y') = meanOver ψ fun z => dist (y z) (y' z) :=
  (h.joint_cellFlag c c').2 _ fun _ _ => ((memLp_sub ..).integrable one_le_two).abs

theorem cellFlag_congr (e : ∀ᵐ z, ψ z ≠ 0 → y z = y' z) : cellFlag K ψ y = cellFlag K ψ y' :=
  d2_eq_zero.1 ((h.d2_cellFlag_le c c' le_rfl (e.mono fun z e n => by simp [e n])).antisymm (d2_nonneg ..))

theorem cellFlag_add [CompleteSpace α] (a : ∀ z, (y z + y' z).In P) : cellFlag K ψ (fun z => y z + y' z) = cellFlag K ψ y + cellFlag K ψ y' := by
  have k : CellIn P fun z => y z + y' z := ⟨c.stepwise.map₂ c'.stepwise _, a⟩
  refine (add_eq (fun s t => ?_) ?_).symm
  · rw [Jets.le_def, Jets.val_inf, h.val_cellFlag c, h.val_cellFlag c', h.val_cellFlag k,
      h.cellwise_inf (c.stepwise.comp (· s)) (c.isIn · s) (c'.stepwise.comp (· t)) (c'.isIn · t)]
    exact h.cellwise_mono (c.stepwise.map₂ c'.stepwise fun x x' => x s ⊓ x' t) (fun z => h.lat.inf (c.isIn z s) (c'.isIn z t))
      (k.stepwise.comp (· (s + t))) (a · _) (.of_forall fun _ _ => inf_le_add _ _ le_rfl)
  · simp only [h.mean_cellFlag k, h.mean_cellFlag c, h.mean_cellFlag c', mean_add]
    exact (meanOver_add h.profile (c.stepwise.comp _) (c'.stepwise.comp _)).le

end Fibred
end FiniteCoverTheory
