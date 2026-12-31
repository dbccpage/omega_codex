import Gln.GaussianModel.Cohomology.Formula.EquationSystems

noncomputable section
namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology
open FormsAsCovers.Hall (wild wild_mono wild_of_lies wild_commute mem_wild)
variable {R N J κ : Type} [OpField R] [Ring N] {ρ : R →+* N} {S T : Set Site} {z : J → R} {x : R} {w : N} {Λ Λ' : Set N} {B : Subring N} {U V : Submodule N N}

theorem arrow_mem_words (z : J → N) (Λ j) : z j ∈ words z Λ := Subring.subset_closure (.inl ⟨j, rfl⟩)
theorem mem_words {z : J → N} (h : w ∈ Λ) : w ∈ words z Λ := Subring.subset_closure (.inr h)
theorem words_le {z : J → N} (a : ∀ j, z j ∈ B) (b : Λ ⊆ B) : words z Λ ≤ B := Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 a) b)
theorem words_mono {z : J → N} (h : Λ ⊆ Λ') : words z Λ ≤ words z Λ' := words_le (arrow_mem_words z _) fun _ m => mem_words (h m)

abbrev ratWords (S : Set Site) (z : J → R) : Subring R := words z (lying R Sᶜ)

variable (ρ S) in
def off : Subring N where
  carrier := {w | {T | w ∈ wild ρ (T \ S)} ∈ Site.large}
  zero_mem' := Site.large.univ_mem' fun _ => Subring.zero_mem (wild ..)
  one_mem' := Site.large.univ_mem' fun _ => Subring.one_mem (wild ..)
  add_mem' a b := Site.large.mem_of_superset (Site.large.inter_mem a b) fun _ h => (wild ..).add_mem h.1 h.2
  mul_mem' a b := Site.large.mem_of_superset (Site.large.inter_mem a b) fun _ h => (wild ..).mul_mem h.1 h.2
  neg_mem' a := Site.large.mem_of_superset a fun _ => (wild ..).neg_mem

theorem mem_off : w ∈ off ρ S ↔ ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ w ∈ wild ρ T :=
  ⟨fun h => let ⟨_, c, m⟩ := Site.exists_large h; ⟨_, c.mono Set.sdiff_subset, Set.disjoint_sdiff_right, m⟩,
    fun ⟨_, c, d, m⟩ => (Site.eventually_subset c).mono fun _ l => wild_mono m (Set.subset_sdiff.2 ⟨l, d.symm⟩)⟩

theorem act_mem_off (l : Lies Sᶜ x) : ρ x ∈ off ρ S :=
  let ⟨T, s, c, l⟩ := l.exists_countable; mem_off.2 ⟨T, c, Set.subset_compl_iff_disjoint_left.1 s, wild_of_lies l⟩

variable (ρ S Λ) in
structure Coeffs : Prop where
  off : Λ ⊆ off ρ S
  fresh : ∃ T : Set Site, T.Countable ∧ ∀ x, Lies Tᶜ x → ρ x ∈ Λ

theorem coeffs_lying (c : S.Countable) : Coeffs (.id R) S (lying R Sᶜ) := ⟨fun _ => act_mem_off (ρ := .id R), S, c, fun _ => id⟩

theorem Definable.eventually_words {z : J → N} {ι : Type*} {l : Filter ι} {Λ' : ι → Set N} (h : Definable (words z Λ) U) (o : ∀ w ∈ Λ, ∀ᶠ i in l, w ∈ Λ' i) :
    ∀ᶠ i in l, Definable (words z (Λ' i)) U :=
  h.eventually fun b m => by
    induction m using Subring.closure_induction with
    | mem b m => exact m.elim (fun ⟨j, e⟩ => .of_forall fun i => e ▸ arrow_mem_words z (Λ' i) j) fun m => (o b m).mono fun _ => mem_words
    | zero => simp
    | one => simp
    | add _ _ _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
    | neg _ _ a => simpa using a
    | mul _ _ _ _ a b => exact (a.and b).mono fun _ h => mul_mem h.1 h.2

theorem Definable.exists_sites {z : J → N} (h : Definable (words z Λ) U) (o : Λ ⊆ off ρ S) : ∀ᶠ T in Site.large, Definable (words z (Λ ∩ wild ρ (T \ S))) U :=
  h.eventually_words fun _ m => Eventually.mono (o m) fun _ w => ⟨m, w⟩

variable (S z) in
def homs : Filter R where
  sets := {P | ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∃ δ > 0, ∀ ψ, Lies Tᶜ ψ → (∀ j, ‖z j * ψ - ψ * z j‖ ≤ δ) → ψ ∈ P}
  univ_sets := ⟨∅, by simp, by simp, 1, by simp⟩
  sets_of_superset := fun ⟨T, c, d, δ, p, h⟩ l => ⟨T, c, d, δ, p, fun ψ a b => l (h ψ a b)⟩
  inter_sets := fun ⟨_, c, d, _, p, h⟩ ⟨_, c', d', _, p', h'⟩ => ⟨_, c.union c', d.union_right d', _, lt_min p p', fun ψ a b =>
    ⟨h ψ (a.mono (by simp)) fun j => (b j).trans (min_le_left ..), h' ψ (a.mono (by simp)) fun j => (b j).trans (min_le_right ..)⟩⟩

theorem eventually_homs {P : R → Prop} : (∀ᶠ ψ in homs S z, P ψ) ↔
    ∃ T : Set Site, T.Countable ∧ Disjoint S T ∧ ∃ δ > 0, ∀ ψ, Lies Tᶜ ψ → (∀ j, ‖z j * ψ - ψ * z j‖ ≤ δ) → P ψ := Iff.rfl

theorem frequently_homs {P : R → Prop} : (∃ᶠ ψ in homs S z, P ψ) ↔
    ∀ T : Set Site, T.Countable → Disjoint S T → ∀ δ > 0, ∃ ψ, Lies Tᶜ ψ ∧ (∀ j, ‖z j * ψ - ψ * z j‖ ≤ δ) ∧ P ψ := by
  rw [Filter.Frequently, eventually_homs]; push Not; rfl

theorem homs_lies (c : T.Countable) (d : Disjoint S T) : ∀ᶠ ψ in homs S z, Lies Tᶜ ψ := ⟨T, c, d, 1, one_pos, fun _ l _ => l⟩
theorem homs_near {δ : ℝ} (p : 0 < δ) : ∀ᶠ ψ in homs S z, ∀ j, ‖z j * ψ - ψ * z j‖ ≤ δ := ⟨∅, by simp, by simp, δ, p, fun _ _ => id⟩

theorem tendsto_homs (j) : Tendsto (fun ψ => ‖z j * ψ - ψ * z j‖) (homs S z) (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p => (homs_near p).mono fun _ h => by simpa using h j

variable [Norm N] [Neumann N]

def nearCommutant {ι : Type*} (l : Filter ι) (f : ι → N) : Subring N where
  carrier := {b | Tendsto (fun i => ‖b * f i - f i * b‖) l (𝓝 0)}
  zero_mem' := by simp [tendsto_const_nhds]
  one_mem' := by simp [tendsto_const_nhds]
  add_mem' a b := squeeze_zero (by simp) (fun i => le_of_eq_of_le (congrArg _ (by noncomm_ring)) (Neumann.add_le ..)) (add_zero (0 : ℝ) ▸ Tendsto.add a b)
  mul_mem' {x y} a b := squeeze_zero (by simp) (fun i => le_of_eq_of_le (congrArg _ (by noncomm_ring))
    ((Neumann.add_le ..).trans (add_le_add (Neumann.mul_le_left _ y) (Neumann.mul_le_right x _)))) (add_zero (0 : ℝ) ▸ Tendsto.add a b)
  neg_mem' a := Tendsto.congr (fun i => (Neumann.norm_neg _).symm.trans (congrArg _ (by noncomm_ring))) a

theorem Definable.tendsto_homs (h : Definable (words (ρ ∘ z) Λ) U) (o : Λ ⊆ off ρ S) : Tendsto (fun ψ => exc (img U (ρ ψ)) U) (homs S z) (𝓝 0) := by
  refine h.tendsto (words_le (B := nearCommutant (homs S z) ρ) (fun j => (Formula.tendsto_homs j).congr fun ψ => ?_) fun w m => ?_)
  · simpa using (Neumann.norm_map ρ (z j * ψ - ψ * z j)).symm
  obtain ⟨T, c, d, m⟩ := mem_off.1 (o m)
  exact tendsto_const_nhds.congr' ((homs_lies c d).mono fun ψ l => by simp [(mem_wild.1 m ψ l).eq])

theorem exists_embedding (s : S.Countable) (t : T.Countable) (d : Disjoint S T) : ∃ u : Site ↪ Site, (∀ a ∈ S, u a = a) ∧ Set.range u ⊆ Tᶜ := by
  classical
  have ne (a b) : TestsBoundedBy.even a ≠ TestsBoundedBy.odd b := by simp
  obtain ⟨g, e⟩ := Site.exists_extend (s.union t) (f := fun a => if a ∈ T then TestsBoundedBy.even a else TestsBoundedBy.odd a) fun a _ b _ => by
    dsimp only; split_ifs <;> simp [ne, (ne _ _).symm]
  refine ⟨TestsBoundedBy.odd.trans g.symm.toEmbedding, fun a m => g.symm_apply_eq.2 (by simp [e a (.inl m), d.notMem_of_mem_left m]), ?_⟩
  rintro _ ⟨a, rfl⟩ n
  have := e _ (.inr n); rw [ite_eq_left n] at this
  exact ne _ a (this.symm.trans (g.apply_symm_apply _))

theorem copyAlong_of_lies {u : Site ↪ Site} (h : ∀ a ∈ S, u a = a) (l : Lies S x) : RamanujanBound.copyAlong u x = x :=
  (RamanujanBound.copyAlong_eq l (g := 1) fun a m => (h a m).symm).trans (one_smul ..)

variable (ρ T U) in
def Lying : Prop := ∀ x, Lies Tᶜ x → ρ x ∈ keeping U

omit [Norm N] [Neumann N] in
theorem Definable.lying (h : Definable B U) (l : B ≤ wild ρ T) : Lying ρ T U := fun x o => h.keeps fun _ m => (mem_wild.1 (l m) x o).symm

theorem Lying.dim_img (h : Lying ρ T U) (t : T.Countable) (l : Lies Tᶜ x) : rdim N (img U (ρ x)) = ‖x‖ * rdim N U := by
  obtain ⟨S, d, s, l⟩ := l.exists_countable
  obtain ⟨u, f, r⟩ := exists_embedding s t (Set.subset_compl_iff_disjoint_right.1 d)
  let m : R →+* N := ρ.comp (RamanujanBound.copyAlong u)
  have k (y) : m y ∈ keeping U := h _ ((RamanujanBound.lies_copyAlong u y).mono r)
  have := RamanujanBound.rank_unique (r := fun y => exc (img U (m y)) ⊥) (fun a b => by simpa only [map_mul, img_img, img_bot] using relDim_img_le (img U (m a)) ⊥ (m b))
    (fun a b => by rw [map_mul, ← img_img]; gcongr; exact mem_keeping.1 (k a)) (fun {p q} a _ b c => by
      rw [relDim_split_idempotent (e := m p) (by rw [← map_mul, a]) (keeping_img (k p) (.map (by simp [Commute, SemiconjBy, mul_add, add_mul, b, c]) m)) (mem_keeping.2 img_bot.le)]
      simp only [img_img, mul_sub, mul_one, ← map_mul, ← map_sub, add_mul, a, c, add_zero, add_sub_cancel_left]) x
  simp only [map_one, img_one] at this
  rw [show m x = ρ x from congrArg ρ (copyAlong_of_lies f l), relDim_bot, relDim_bot] at this
  linarith

theorem Lying.relDim_img_eq_norm_mul (h : Lying ρ T U) (k : Lying ρ T V) (t : T.Countable) (l : Lies Tᶜ x) : exc (img U (ρ x)) (img V (ρ x)) = ‖x‖ * exc U V := by
  rw [exc, ← img_sup, k.dim_img t l, Lying.dim_img (fun x l => keeping_sup (h x l) (k x l)) t l, exc, mul_sub]

variable (R) in
theorem exists_fresh_idem (t : T.Countable) {r : ℝ} (a : 0 ≤ r) (b : r ≤ 1) : ∃ e : R, e * e = e ∧ ‖e‖ = r ∧ Lies Tᶜ e := by
  obtain ⟨e, i, n⟩ := exists_idempotent R a b
  obtain ⟨g, l⟩ := FormsAsCovers.Hall.exists_smul_off e t
  exact ⟨g • e, by rw [← smul_mul', i], by simpa, l⟩

theorem exists_move_into {α : Type} [MulAction Laurent.Sym α] {a : α} {A : Set Site} (l : Lies A a) (s : S.Countable) (big : T.Infinite) (d : Disjoint S T) :
    ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ Lies (A ∩ S ∪ T) (g • a) := by
  classical
  obtain ⟨C, sub, c, l⟩ := l.exists_countable
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 c
  let u := big.natEmbedding
  obtain ⟨g, e⟩ := Site.exists_extend (s.union c) (f := fun a => if a ∈ S then a else u (f a)) fun a m b n => by
    dsimp only; split_ifs with p q q
    exacts [id, fun e => (d.ne_of_mem p (u _).2 e).elim, fun e => (d.ne_of_mem q (u _).2 e.symm).elim,
      fun e => inj (m.resolve_left p) (n.resolve_left q) (u.injective (Subtype.ext e))]
  refine ⟨g, fun a m => by simp [e a (.inl m), m], (l.image g).mono ?_⟩
  rintro _ ⟨a, m, rfl⟩
  rw [e a (.inr m)]; split_ifs with p
  exacts [.inl ⟨sub m, p⟩, .inr (u _).2]

end GaussianCohomology.Formula
