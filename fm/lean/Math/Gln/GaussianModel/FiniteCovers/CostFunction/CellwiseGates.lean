import Gln.GaussianModel.FiniteCovers.Probes.Basic
import Gln.GaussianModel.FiniteCovers.Square.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry
import Gln.GaussianModel.Foundations.Motives.Reductions.Automorphisms

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Lin.Sub

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type*}

namespace Plane
variable (P : Plane L Z)

def Gate : Subgroup (Aut L) where
  carrier := {τ | P.Const (Aut.graph τ) ∧ On P.sitesᶜ (Aut.graph τ)}
  one_mem' := ⟨Class.HasMap.one, Class.HasMap.one⟩
  mul_mem' h k := ⟨Class.HasMap.comp h.1 k.1, Class.HasMap.comp h.2 k.2⟩
  inv_mem' {τ} h := by
    have : Aut.graph τ⁻¹ = (Aut.graph τ).relSymm := rel_ext fun x y => by
      simp only [rel_relSymm, Lin.Map.rel_graph]
      constructor <;> rintro rfl
      · exact congrArg (· x) τ.1.mul_inv
      · exact congrArg (· y) τ.1.inv_mul
    rw [mem_ofPred_eq, this]; exact ⟨Class.relSymm _ h.1, Class.relSymm _ h.2⟩

variable {P} in
theorem Gate.smul_K {τ} (h : τ ∈ P.Gate) (w ψ) : τ • P.K w ψ = P.K w ψ := Aut.smul_eq_self h.2 (by rw [compl_compl]; exact P.M.on_K w ψ)

variable {P} in
theorem Gate.apply_mem {τ} (h : τ ∈ P.Gate) {w ψ x} (m : x ∈ P.K w ψ) : τ.1.1 x ∈ P.K w ψ :=
  Gate.smul_K h w ψ ▸ Lin.Map.mem_image.2 ⟨x, m, rfl⟩

def Gates : Subgroup (Z → Aut L) where
  carrier := {g | Stepwise g ∧ ∀ z, g z ∈ P.Gate}
  one_mem' := ⟨.const _, fun _ => one_mem _⟩
  mul_mem' h k := ⟨h.1.map₂ k.1 (· * ·), fun z => mul_mem (h.2 z) (k.2 z)⟩
  inv_mem' h := ⟨h.1.comp (·⁻¹), fun z => inv_mem (h.2 z)⟩

structure Band (P : Plane L Z) where
  w : ℕ
  ψ : Z → ℝ
  profile : IsOpenProfile ψ
  pos : 0 < mass ψ
  lt : mass ψ < w

namespace Band
variable {P} (B : P.Band)

abbrev K : L.Sub Unit := P.K B.w B.ψ
abbrev J := Jets (P.K B.w B.ψ)
abbrev BandFlag := GaussianFoundations.Flag B.J
abbrev cell (U : Set Z) : L.Sub Unit := P.K B.w (U.indicator B.ψ)
abbrev cells (y : Z → L.SubspaceFlag) : B.BandFlag := cellFlag (P.K B.w) B.ψ y

theorem fibred : Fibred (P.K B.w) B.ψ B.w P.IsSubspaceOfW := P.fibred B.profile B.lt
@[simp] theorem rk_top : rk (⊤ : B.J) = 1 := B.fibred.rk_jets_top B.pos

def graph (g : P.Gates) : L.Sub (Unit ⊕ Unit) :=
  g.2.1.finite.toFinset.inf fun τ => Aut.graph τ ⊔ (⊥ : L.Sub Unit).prod (B.cell (cellOf g.1 τ))

variable {B} {g h : P.Gates} {X X' : B.J} {s : Finset ι} {U : ι → Set Z} {V : Set Z} {x y z : Unit → L.M}

theorem K_le_cell (o : IsOpen V) : B.K ≤ B.cell V := by simpa using B.fibred.anti o isOpen_univ (subset_univ V)

theorem mem_cell (c : IsPartition B.ψ s U) (o : IsOpen V) (h : ∀ i ∈ s, ∀ z ∈ U i ∩ V, B.ψ z ≠ 0 → x ∈ B.cell (U i)) : x ∈ B.cell V := by
  rw [cell, ← ((B.fibred.restrict o).splits (c.mono fun z n e => n (by simp [e]))).inf_eq, mem_finsetInf]
  intro i m
  rw [indicator_indicator]
  by_cases! e : ∃ z ∈ U i ∩ V, B.ψ z ≠ 0
  · obtain ⟨z, a, b⟩ := e
    exact B.fibred.anti ((c.isOpen i).inter o) (c.isOpen i) inter_subset_left (h i m z a b)
  · have := B.fibred.apart isOpen_empty isOpen_empty (by simp)
    rw [sup_idem, indicator_empty] at this
    rw [show (U i ∩ V).indicator B.ψ = fun _ => 0 from funext fun z => indicator_apply_eq_zero.2 (e z), this]; trivial

theorem exists_congruent (c : IsPartition B.ψ s U) (x : ι → Unit → L.M) : ∃ y, ∀ i ∈ s, y - x i ∈ B.cell (U i) := by
  classical
  obtain ⟨o, d, -⟩ := c
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j s n ih =>
    obtain ⟨y, h⟩ := ih (d.subset (by simp))
    have u : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i _ => o i
    have := B.fibred.apart u (o j) (disjoint_iUnion₂_left.2 fun i m => d (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n))
    obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 (this ▸ mem_top (x := y - x j))
    refine ⟨y - a, Finset.forall_mem_insert .. |>.2 ⟨?_, fun i m => ?_⟩⟩
    · rwa [sub_right_comm, ← e, add_sub_cancel_left]
    · rw [sub_right_comm]; exact sub_mem (h i m) (B.fibred.anti (o i) u (Finset.subset_set_biUnion_of_mem m) ha)

theorem rel_graph_iff : (B.graph g).Rel x y ↔ ∀ V, IsOpen V → ∀ τ : Aut L, (∀ z ∈ V, B.ψ z ≠ 0 → g.1 z = τ) → y - τ.1.1 x ∈ B.cell V := by
  have key (τ : Aut L) (K : L.Sub Unit) : (Aut.graph τ ⊔ (⊥ : L.Sub Unit).prod K).Rel x y ↔ y - τ.1.1 x ∈ K := by
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 h
      rw [← eq_sub_iff_add_eq] at e; subst e
      simp only [Lin.Map.mem_graph, Pi.sub_apply, Sum.elim_inl, Sum.elim_inr] at ha
      have k i : b (.inl i) = 0 := congrFun (Lin.Sub.mem_bot.1 (Lin.Sub.mem_prod.1 hb).1) i
      simp only [k, sub_zero] at ha
      rw [ha]; convert (Lin.Sub.mem_prod.1 hb).2 using 1; ext; simp
    · intro h
      have a : (Aut.graph τ ⊔ (⊥ : L.Sub Unit).prod K).Rel x (τ.1.1 x) := rel_le_iff.1 le_sup_left _ _ (by simp)
      simpa using a.add (rel_le_iff.1 le_sup_right 0 (y - τ.1.1 x) (by simpa))
  have : (B.graph g).Rel x y ↔ ∀ τ ∈ g.2.1.finite.toFinset, y - τ.1.1 x ∈ B.cell (cellOf g.1 τ) :=
    mem_finsetInf.trans (forall₂_congr fun τ _ => key τ _)
  rw [this]
  refine ⟨fun h V o τ e => mem_cell (g.2.1.isPartition B.ψ) o fun σ m z a b => ?_, fun h τ _ => h _ (isOpen_cellOf ..) τ fun _ m _ => eq_of_mem_cellOf m⟩
  rw [← e z a.2 b, eq_of_mem_cellOf a.1]; exact h σ m

theorem rel_graph (c : IsPartition B.ψ s U) {τ : ι → Aut L} (e : ∀ i ∈ s, ∀ z ∈ U i, B.ψ z ≠ 0 → g.1 z = τ i) {x y} :
    (B.graph g).Rel x y ↔ ∀ i ∈ s, y - (τ i).1.1 x ∈ B.cell (U i) := by
  refine rel_graph_iff.trans ⟨fun h i m => h _ (c.isOpen i) _ (e i m), fun h V o σ k => mem_cell c o fun i m z a b => ?_⟩
  rw [← k z a.2 b, e i m z a.1 b]; exact h i m

theorem rel_const {τ} (e : ∀ z, g.1 z = τ) : (B.graph g).Rel x y ↔ y - τ.1.1 x ∈ B.K := by
  rw [rel_graph (s := {()}) (U := fun _ => univ) (τ := fun _ => τ) ⟨by simp, by simp, by simp⟩ (by simp [e])]; simp [cell]

variable (B g x) in
theorem exists_rel : ∃ y, (B.graph g).Rel x y := by
  simp only [rel_graph (g.2.1.isPartition B.ψ) (τ := id) fun _ _ _ m _ => eq_of_mem_cellOf m]
  exact exists_congruent (g.2.1.isPartition B.ψ) _

theorem rel_mul (a : (B.graph h).Rel x y) (b : (B.graph g).Rel y z) : (B.graph (g * h)).Rel x z := by
  have s := g.2.1.prod h.2.1
  refine (rel_graph (s.isPartition B.ψ) (τ := fun p => p.1 * p.2) fun _ _ _ m _ => eq_of_mem_cellOf m ▸ rfl).2 fun p m => ?_
  obtain ⟨u, rfl⟩ := s.finite.mem_toFinset.1 m
  have o := isOpen_cellOf (fun z => (g.1 z, h.1 z)) (g.1 u, h.1 u)
  have a := Gate.apply_mem (g.2.2 u) (rel_graph_iff.1 a _ o (h.1 u) fun _ m _ => congrArg Prod.snd (eq_of_mem_cellOf m))
  have b := rel_graph_iff.1 b _ o (g.1 u) fun _ m _ => congrArg Prod.fst (eq_of_mem_cellOf m)
  simpa using add_mem b a

theorem rel_inv (a : (B.graph g).Rel x y) : (B.graph g⁻¹).Rel y x := by
  refine (rel_graph (g.2.1.isPartition B.ψ) (τ := (·⁻¹)) fun _ _ _ m _ => eq_of_mem_cellOf m ▸ rfl).2 fun p m => ?_
  obtain ⟨u, rfl⟩ := g.2.1.finite.mem_toFinset.1 m
  have a := neg_mem (Gate.apply_mem (inv_mem (g.2.2 u)) (rel_graph_iff.1 a _ (isOpen_cellOf g.1 (g.1 u)) _ fun _ m _ => eq_of_mem_cellOf m))
  rwa [map_sub, neg_sub, show (g.1 u)⁻¹.1.1 ((g.1 u).1.1 x) = x from congrArg (· x) (g.1 u).1.inv_mul] at a

theorem rel_zero_left : (B.graph g).Rel 0 y ↔ y ∈ B.K :=
  ⟨fun a => by simpa using (rel_const (τ := 1) (by simp)).1 (rel_mul (h := g⁻¹) .zero a), fun m => rel_graph_iff.2 fun _ o _ _ => by simpa using K_le_cell o m⟩

theorem rel_zero_right : (B.graph g).Rel x 0 ↔ x ∈ B.K :=
  ⟨fun a => rel_zero_left.1 (rel_inv a), fun m => inv_inv g ▸ rel_inv (rel_zero_left.2 m)⟩

instance : SMul P.Gates B.J := ⟨fun g X => ⟨(B.graph g).relImage X.1, fun _ m => mem_relImage.2 ⟨0, zero_mem _, rel_zero_left.2 m⟩⟩⟩

theorem val_smul (g : P.Gates) (X : B.J) : (g • X).1 = (B.graph g).relImage X.1 := rfl
theorem mem_smul : y ∈ (g • X).1 ↔ ∃ x ∈ X.1, (B.graph g).Rel x y := mem_relImage

theorem val_smul_const {τ} (e : ∀ z, g.1 z = τ) (X : B.J) : (g • X).1 = τ • X.1 := by
  refine le_antisymm (fun y m => ?_) fun y m => ?_
  · obtain ⟨x, m, r⟩ := mem_smul.1 m
    have k : B.K ≤ τ • X.1 := (Gate.smul_K (e 1 ▸ g.2.2 1) _ _).ge.trans ((Aut.smul_le_smul τ).2 X.ge)
    simpa using add_mem (k ((rel_const e).1 r)) (show τ.1.1 x ∈ τ • X.1 from Lin.Map.mem_image.2 ⟨x, m, rfl⟩)
  · obtain ⟨x, k, rfl⟩ := Lin.Map.mem_image.1 m
    exact mem_smul.2 ⟨x, k, (rel_const e).2 (by simp)⟩

instance : MulAction P.Gates B.J where
  one_smul X := Jets.ext ((val_smul_const (τ := 1) (fun _ => rfl) X).trans (one_smul ..))
  mul_smul g h X := Jets.ext <| Lin.Sub.ext fun z => by
    simp only [mem_smul]
    refine ⟨fun ⟨x, m, r⟩ => ?_, fun ⟨y, ⟨x, m, a⟩, b⟩ => ⟨x, m, rel_mul a b⟩⟩
    obtain ⟨y, a⟩ := B.exists_rel h x
    exact ⟨y, ⟨x, m, a⟩, by simpa using rel_mul (rel_inv a) r⟩

theorem smul_sup_cell (o : IsOpen V) {τ} (_ : τ ∈ P.Gate) (e : ∀ z ∈ V, B.ψ z ≠ 0 → g.1 z = τ) (X : B.J) :
    (g • X).1 ⊔ B.cell V = τ • X.1 ⊔ B.cell V := by
  refine le_antisymm (sup_le (fun y m => ?_) le_sup_right) (sup_le (fun y m => ?_) le_sup_right)
  · obtain ⟨x, m, r⟩ := mem_smul.1 m
    exact mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨x, m, rfl⟩, _, rel_graph_iff.1 r V o τ e, by simp⟩
  · obtain ⟨x, k, rfl⟩ := Lin.Map.mem_image.1 m
    obtain ⟨y, r⟩ := B.exists_rel g x
    exact mem_sup.2 ⟨y, mem_smul.2 ⟨x, k, r⟩, _, neg_mem (rel_graph_iff.1 r V o τ e), by simp⟩

theorem smul_congr (e : ∀ z, B.ψ z ≠ 0 → g.1 z = h.1 z) (X : B.J) : g • X = h • X :=
  Jets.ext <| Lin.Sub.ext fun y => by simp +contextual only [mem_smul, rel_graph_iff, e, ne_eq, not_false_eq_true]

@[simp] theorem smul_le_smul : g • X ≤ g • X' ↔ X ≤ X' := by
  have (g : P.Gates) {X X' : B.J} (l : X ≤ X') : g • X ≤ g • X' := relImage_mono le_rfl l
  exact ⟨fun l => by simpa using this g⁻¹ l, this g⟩

@[simp] theorem rk_smul (g : P.Gates) (X : B.J) : rk (g • X) = rk X := by
  have a : (B.graph g).map .fst = ⊤ := eq_top_iff.2 fun x _ => mem_map_fst.2 (B.exists_rel g x)
  have b : (B.graph g).comap .inl = B.K := by ext; simp [← relPreimage_bot, rel_zero_right]
  have c : (B.graph g).comap .inr = B.K := by ext; simp [← relImage_bot, rel_zero_left]
  simp only [Jets.rk_def, sh, excess_of_ge₂ (Jets.ge _)]
  rw [val_smul, rk_relImage, a, b, c, inf_of_le_right X.ge]; simp

variable (B) in
def iso (g : P.Gates) : B.J ≃o B.J := ⟨MulAction.toPerm g, smul_le_smul⟩

theorem smul_inf (g : P.Gates) (X X' : B.J) : g • (X ⊓ X') = g • X ⊓ g • X' := (B.iso g).map_inf X X'
theorem smul_sup (g : P.Gates) (X X' : B.J) : g • (X ⊔ X') = g • X ⊔ g • X' := (B.iso g).map_sup X X'
@[simp] theorem smul_top (g : P.Gates) : g • (⊤ : B.J) = ⊤ := (B.iso g).map_top
@[simp] theorem smul_bot (g : P.Gates) : g • (⊥ : B.J) = ⊥ := (B.iso g).map_bot

theorem graph_mem (Q : Class L) (a : ∀ z, Q (Aut.graph (g.1 z))) (b : ∀ z, Q (B.cell (cellOf g.1 (g.1 z)))) : Q (B.graph g) :=
  Q.finsetInf fun _ m => by obtain ⟨z, rfl⟩ := g.2.1.finite.mem_toFinset.1 m; exact Q.sup (a z) (Q.prod Q.bot (b z))

theorem rat_smul (g : P.Gates) (r : P.Rat X.1) : P.Rat (g • X).1 :=
  P.Rat.relImage (graph_mem _ (fun z => P.c.alg_of_const (g.2.2 z).1) fun _ => P.rat_K _ _) r

theorem _root_.FiniteCoverTheory.CellIn.gate {y : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW y) (g : P.Gates) : CellIn P.IsSubspaceOfW fun z => g.1 z • y z :=
  ⟨g.2.1.map₂ c.stepwise _, fun z => (c.isIn z).aut (P := On P.sitesᶜ) (g.2.2 z).2⟩

theorem smul_cellwise (g : P.Gates) {N : Z → L.Sub Unit} (n : Stepwise N) (p : ∀ z, P.IsSubspaceOfW (N z)) :
    g • (jet (P.K B.w B.ψ) (cellwise (P.K B.w) B.ψ N)) = jet (P.K B.w B.ψ) (cellwise (P.K B.w) B.ψ fun z => g.1 z • N z) := by
  have n' := g.2.1.map₂ n (· • ·)
  have p' z : P.IsSubspaceOfW (g.1 z • N z) := Class.relImage _ (g.2.2 z).2 (p z)
  refine eq_of_le_of_rk_le ?_ (by simp [B.fibred.sh_cellwise n p, B.fibred.sh_cellwise n' p'])
  have s := g.2.1.prod n
  refine le_sup_of_le_left (α := L.Sub Unit) ?_
  rw [B.fibred.cellwise_eq_glue n' p' (s.isPartition B.ψ) (X := fun p => p.1 • p.2) fun _ _ _ m _ => eq_of_mem_cellOf m ▸ rfl, le_glue_iff]
  intro q m
  obtain ⟨u, rfl⟩ := s.finite.mem_toFinset.1 m
  have o := isOpen_cellOf (fun z => (g.1 z, N z)) (g.1 u, N u)
  refine le_sup_left.trans <| (smul_sup_cell o (g.2.2 u) (fun _ m _ => congrArg Prod.fst (eq_of_mem_cellOf m)) _).trans_le (sup_le ?_ le_sup_right)
  conv_rhs => rw [← Gate.smul_K (g.2.2 u), ← Aut.smul_sup]
  exact (Aut.smul_le_smul _).2 (sup_le (B.fibred.cellwise_le n o fun _ m _ => congrArg Prod.snd (eq_of_mem_cellOf m)) (le_sup_of_le_right (K_le_cell o)))

variable (B) in
def toMap (g : P.Gates) : Flag.Map B.J B.J := .ofRk (g • ·) (fun _ _ => smul_le_smul.2) (smul_top g) (rk_smul g)

theorem isEmb (g : P.Gates) : (B.toMap g).IsEmb := ⟨⟨rk_smul g⟩, smul_inf g⟩

instance : MulAction P.Gates B.BandFlag where
  smul g Y := Y.map (B.toMap g)
  one_smul Y := GaussianFoundations.Flag.ext fun t => one_smul P.Gates (Y t)
  mul_smul g h Y := GaussianFoundations.Flag.ext fun t => mul_smul g h (Y t)

variable (g h) (Y Y' : B.BandFlag)

@[simp] theorem gate_smul_apply (t) : (g • Y) t = g • Y t := rfl
@[simp] theorem law_gate_smul : (g • Y).law = Y.law := (isEmb g).law Y
@[simp] theorem norm_gate_smul : ‖g • Y‖ = ‖Y‖ := (isEmb g).norm Y
@[simp] theorem d2_gate_smul : d2 (g • Y) (g • Y') = d2 Y Y' := (isEmb g).d2 Y Y'
@[simp] theorem dist_gate_smul : dist (g • Y) (g • Y') = dist Y Y' := (isEmb g).dist Y Y'
theorem gate_smul_add : g • (Y + Y') = g • Y + g • Y' := (isEmb g).map_add Y Y'
theorem gate_smul_comm (c : ℝ) : g • c • Y = c • g • Y := GaussianFoundations.Flag.map_smul ..
theorem gate_smul_midpoint : g • mid Y Y' = mid (g • Y) (g • Y') := by simp only [mid, gate_smul_comm, gate_smul_add]
theorem gate_smul_cells {y : Z → L.SubspaceFlag} (c : CellIn P.IsSubspaceOfW y) : g • B.cells y = B.cells fun z => g.1 z • y z := by
  ext1 t
  rw [gate_smul_apply, B.fibred.cellFlag_apply c, B.fibred.cellFlag_apply (c.gate g), smul_cellwise g (c.stepwise.comp (· t)) (c.isIn · t)]; rfl
variable {g h} in
theorem gate_smul_congr (e : ∀ z, B.ψ z ≠ 0 → g.1 z = h.1 z) : g • Y = h • Y := GaussianFoundations.Flag.ext fun _ => smul_congr e _

def moves : ℝ := dist (g • Y) Y

theorem moves_nonneg : 0 ≤ moves g Y := dist_nonneg
@[simp] theorem moves_one : moves 1 Y = 0 := by simp [moves]
@[simp] theorem moves_inv : moves g⁻¹ Y = moves g Y := by rw [moves, ← dist_gate_smul g, smul_inv_smul, dist_comm, moves]
theorem moves_mul : moves (g * h) Y ≤ moves g Y + moves h Y := by
  simpa [moves, mul_smul, add_comm] using dist_triangle (g • h • Y) (g • Y) Y
theorem moves_gate_smul_eq_conj : moves g (h • Y) = moves (h⁻¹ * g * h) Y := by rw [moves, ← dist_gate_smul h⁻¹]; simp only [moves, mul_smul, inv_smul_smul]
theorem moves_le_d2 : moves g Y ≤ d2 (g • Y) Y := by simpa [moves] using dist_le_d2 (g • Y) Y
theorem moves_le_add : moves g Y ≤ moves g Y' + 2 * dist Y Y' := by
  unfold moves; linarith [dist_triangle4 (g • Y) (g • Y') Y' Y, dist_gate_smul g Y Y', dist_comm Y Y']
theorem moves_add : moves g (Y + Y') ≤ moves g Y + moves g Y' := by rw [moves, gate_smul_add]; exact GaussianFoundations.Flag.dist_add_add_le ..
theorem moves_smul {c : ℝ} (p : 0 ≤ c) : moves g (c • Y) = c * moves g Y := by rw [moves, gate_smul_comm]; exact GaussianFoundations.Flag.dist_smul _ _ p
theorem moves_mid : moves g (mid Y Y') ≤ (moves g Y + moves g Y') / 2 := by rw [moves, gate_smul_midpoint]; exact dist_mid_mid_le ..

end Band
end Plane
end FiniteCoverTheory
