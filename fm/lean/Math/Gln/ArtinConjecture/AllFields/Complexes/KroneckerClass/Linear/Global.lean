import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.RelativeChains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.Germs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (cob prism cob_prism cob_cons cob_mem cob_congr cob_sub cob_cob map_cob map_prism prism_mem IsCob)
open FreeAbelianGroup (of lift)
open Set Filter Topology
variable {V X A L I M N : Type} [TopologicalSpace X] [CommRing A] [CompleteLattice L] [AddCommGroup M] [AddCommGroup N]

structure Geom (S : Site V X A) (ker : I → L) (n : ℕ) where
  sub : V → L
  vx : L → V
  pos : X → Pos ker
  sub_vertex : ∀ F, sub (vx F) = F
  rank : ∀ t : List I, ⨅ ξ ∈ t, ker ξ = ⊥ → n ≤ t.length
  allowed : ∀ s, S.allowed s
  isOpen : IsOpen S.dom
  isClosed : ∀ s, IsClosed (S.supp s)
  punct : ∀ y ∈ S.dom, (pos y).Punct
  null : ∀ y (s : List V), (pos y).Null (s.map sub) ↔ y ∉ S.supp s
  isOpen_admissible : ∀ ξ, IsOpen {y | (pos y).ok ξ}
  open_good : ∀ F, IsOpen {y | (pos y).core F = F}

def part (Q : ℕ → Prop) (c : List V → M) (s : List V) : M := if Q s.length then c s else 0

theorem part_pos {Q : ℕ → Prop} {c : List V → M} {s : List V} (h : Q s.length) : part Q c s = c s := if_pos h
theorem part_neg {Q : ℕ → Prop} {c : List V → M} {s : List V} (h : ¬ Q s.length) : part Q c s = 0 := if_neg h

theorem cob_part {Q : ℕ → Prop} (Q' : ℕ → Prop) (h : ∀ k, Q k ↔ Q' (k + 1)) (c : List V → M) (s) : cob (part Q c) s = part Q' (cob c) s := by
  rw [part]; split_ifs with k
  · exact cob_congr fun t _ l => part_pos (by rwa [h, l])
  · exact cob_eq_zero fun t _ l => part_neg (by rwa [h, l])

theorem abs_cob_le {c : List V → ℤ} (h : ∀ t, |c t| ≤ 1) (s : List V) : |cob c s| ≤ s.length := by
  induction s generalizing c with
  | nil => simp
  | cons v s ih => have := h s; have := ih fun t => h (v :: t); rw [cob_cons]; grind

theorem kernelCube_map {ker : I → L} (e : L ≃o L) (a : I → I) (h : ∀ ξ, ker (a ξ) = e (ker ξ)) (c : List L → M) (t : List I) :
    kernelCubeValue ker c (t.map a) = kernelCubeValue ker (fun s => c (s.map e)) t := by
  induction t generalizing c with
  | nil => simp [kernelCubeValue]
  | cons ξ t ih =>
    rw [List.map_cons, kernelCubeValue, kernelCubeValue, ih]
    congr 1
    funext s
    induction s generalizing c with
    | nil => rfl
    | cons F s ih => rw [List.map_cons, prism, prism, ih]; simp [h]

def gm (y : X) : (Set X → A) →+ Germ (smallTestSets y) A := Germ.coeAddHom _

theorem gm_eq {O : Set X} {y : X} {m m' : Set X → A} (hO : O ∈ 𝓝 y) (h : ∀ U, IsTest O U → m U = m' U) : gm y m = gm y m' :=
  Germ.coe_eq.2 ((eventually_isTest hO).mono h)

def sheaf (A : Type) [CommRing A] (O : Set X) (Z : List V → Set X) (s : List V) : AddSubgroup (Set X → A) where
  carrier := {m | IsDist O m ∧ (∀ U, IsTest O U → Disjoint U (Z s) → m U = 0) ∧ (s = [] → m = 0)}
  zero_mem' := ⟨.zero, fun _ _ _ => rfl, fun _ => rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun U t d => by simp [a.2.1 U t d, b.2.1 U t d], fun h => by simp [a.2.2 h, b.2.2 h]⟩
  neg_mem' a := ⟨a.1.neg, fun U t d => by simp [a.2.1 U t d], fun h => by simp [a.2.2 h]⟩

theorem mem_sheaf_empty {O : Set X} {s : List V} {m : Set X → A} :
    m ∈ sheaf A O (fun _ => ∅) s ↔ (∀ U, IsTest O U → m U = 0) ∧ (s = [] → m = 0) :=
  ⟨fun h => ⟨fun U t => h.2.1 U t (by simp), h.2.2⟩, fun h => ⟨IsDist.zero.congr h.1, fun U t _ => h.1 U t, h.2⟩⟩

structure Raw (S : Site V X A) (c : List V → Set X → A) : Prop where
  mem : ∀ s, c s ∈ sheaf A S.dom S.supp s
  closed : ∀ s U, IsTest S.dom U → cob c s U = 0

def Rel (S : Site V X A) (y : X) (c : List V → M) : Prop := ∀ s, y ∉ S.supp s → c s = 0

variable {S : Site V X A} {ker : I → L} {n : ℕ} {y : X} {t : List I}

theorem Rel.part {c : List V → M} (h : Rel S y c) (Q) : Rel S y (part Q c) := fun s k => by simp [Lin.part, h s k]

namespace Geom
variable (g : Geom S ker n)

def cu (c : List V → M) : List I → M := kernelCubeValue ker fun s => c (s.map g.vx)
def gen (t : List I) : Set X := {y | (g.pos y).Gen t}

theorem map_cube₂ (φ : M →+ N) (c : List V → M) (t) : φ (g.cu c t) = g.cu (fun s => φ (c s)) t := addMonoidHom_map_cube ..
theorem geom_cube_apply {T : Type} (c : List V → T → M) (t U) : g.cu c t U = g.cu (c · U) t := g.map_cube₂ (Pi.evalAddMonoidHom (fun _ => M) U) c t
theorem geom_cube_sub (c c' : List V → M) (t) : g.cu (c - c') t = g.cu c t - g.cu c' t := lattice_cube_sub ker _ _ t
theorem cube_congr₂ {c c' : List V → M} (h : ∀ s : List V, s.length = t.length + 1 → c s = c' s) : g.cu c t = g.cu c' t :=
  lattice_cube_congr ker fun s l => h _ (by simpa)
theorem cube_eq_zero₂ {c : List V → M} (h : ∀ s : List V, s.length = t.length + 1 → c s = 0) : g.cu c t = 0 :=
  lattice_cube_mem_addSubgroup (Q := ⊥) ker fun s l _ => h _ (by simpa)
theorem isDist_cube₂ {c : List V → Set X → A} (h : ∀ s, IsDist S.dom (c s)) (t) : IsDist S.dom (g.cu c t) :=
  lattice_cube_mem_addSubgroup (Q := dists A S.dom) ker fun _ _ _ => h _

theorem isOpen_gen (t) : IsOpen (g.gen t) := by
  simp only [gen, Pos.Gen, setOf_and, setOf_forall]
  exact (t.finite_toSet.isOpen_biInter fun ξ _ => g.isOpen_admissible ξ).inter (t.finite_toSet.finite_subsets.isOpen_biInter fun _ _ => g.open_good _)

theorem lat {c : List V → M} (h : Rel S y c) (s) (k : (g.pos y).Null s) : c (s.map g.vx) = 0 :=
  h _ ((g.null _ _).1 (by simpa [Function.comp_def, g.sub_vertex]))

theorem geom_cube_cob_comm (hy : y ∈ S.dom) {c : List V → M} (h : Rel S y c) (k : (g.pos y).Gen t) : g.cu (cob c) t = cob (g.cu c) t := by
  simp only [cu, ArtinSoluble.Z.K.cob_map]
  exact (g.punct y hy).lattice_cube_cob_comm (fun s l => g.lat h s (.inr l)) k.1

theorem cochain_eq_zero_of_short {c : List V → M} (h : Rel S y c) (k : (g.pos y).Gen t) (l : t.length < n) : g.cu c t = 0 :=
  k.lattice_cube_eq_zero_of_iInf_ker_ne_bot (mt (g.rank t) l.not_ge) (g.lat h)

theorem cube_eq_zero_of_low_degree {c : List V → M} (h : Rel S y c) (k : (g.pos y).Gen t) (z : ∀ s : List V, n < s.length → c s = 0) : g.cu c t = 0 :=
  (lt_or_ge t.length n).elim (g.cochain_eq_zero_of_short h k) fun _ => g.cube_eq_zero₂ fun s _ => z s (by omega)

theorem geom_cube_cob_eq_zero_of_length_eq (hy : y ∈ S.dom) {c : List V → M} (h : Rel S y c) (k : (g.pos y).Gen t) (l : t.length = n) : g.cu (cob c) t = 0 := by
  rw [g.geom_cube_cob_comm hy h k]; exact cob_eq_zero fun r sub _ => g.cochain_eq_zero_of_short h (k.anti sub) (by omega)

theorem reframe {f : V → V} (hf : ∀ v, g.sub (f v) = g.sub v) {c : List V → M} (h : Rel S y c) (closed : ∀ s, cob c s = 0) :
    ∃ k : List V → M, Rel S y k ∧ cob k = c - fun s => c (s.map f) := by
  refine ⟨prism f id c, fun s hs => prism_mem (S := (⊥ : AddSubgroup M)) fun r m _ => h r ?_, funext fun s => ?_⟩
  · rw [← g.null] at hs ⊢
    refine hs.anti (List.forall_mem_map.2 fun v hv => ?_)
    obtain ⟨u, hu, rfl | rfl⟩ := m v hv
    exacts [List.mem_map.2 ⟨u, hu, (hf u).symm⟩, List.mem_map_of_mem hu]
  · have : prism f id (cob c) s = 0 := prism_mem (S := (⊥ : AddSubgroup M)) fun r _ _ => closed r
    simp [cob_prism, this]

theorem exact_at (hy : y ∈ S.dom) {c : List V → M} (h : Rel S y c) (closed : ∀ s, cob c s = 0) (cubes : ∀ t, (g.pos y).Gen t → g.cu c t = 0)
    {r : ℕ} (z : ∀ s : List V, r < s.length → c s = 0) : ∃ k : List V → M, Rel S y k ∧ cob k = c ∧ ∀ s : List V, r ≤ s.length → k s = 0 := by
  obtain ⟨k, a, b⟩ := (g.punct y hy).exact (g.lat h) (fun s => by rw [← ArtinSoluble.Z.K.cob_map, closed]) cubes
  obtain ⟨k', a', b'⟩ := g.reframe (f := g.vx ∘ g.sub) (fun _ => g.sub_vertex _) h closed
  refine ⟨part (· < r) fun s => k' s + k (s.map g.sub), .part (fun s hs => by simp [a' s hs, a _ ((g.null _ _).2 hs)]) _,
    funext fun s => ?_, fun s l => part_neg l.not_gt⟩
  rw [cob_part (· ≤ r) (fun _ => Nat.lt_iff_add_one_le), part, ArtinSoluble.Z.K.cob_add, ← ArtinSoluble.Z.K.cob_map, b, b']
  simpa [eq_comm] using z s

include g in
theorem supp_mono {s s' : List V} (h : s ⊆ s') : S.supp s ⊆ S.supp s' := fun y => by
  rw [← not_imp_not, ← g.null, ← g.null]; exact (·.anti (List.map_subset _ h))

include g in
theorem rel_gm (hy : y ∈ S.dom) {c : List V → Set X → A} (h : ∀ s, c s ∈ sheaf A S.dom S.supp s) : Rel S y fun s => gm y (c s) := fun s hs =>
  gm_eq (m' := 0) ((g.isOpen.sdiff (g.isClosed s)).mem_nhds ⟨hy, hs⟩) fun U u =>
    (h s).2.1 U (u.mono fun _ k => k.1) (Set.disjoint_left.2 fun _ k => (u.3 k).2)

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem eq_of_gm {O U : Set X} {m m' : Set X → A} (h : IsDist O m) (h' : IsDist O m') (u : IsTest O U) (e : ∀ y ∈ U, gm y m = gm y m') :
    m U = m' U := h.eq_of_local h' u fun y hy => Germ.coe_eq.1 (e y hy)

theorem glue {r : ℕ} (hr : r ≤ n + 1) (c : List V → Set X → A) (σ : List I → Set X → A) (hc : ∀ s, IsDist S.dom (c s))
    (hσ : ∀ t, IsDist (S.dom ∩ g.gen t) (σ t))
    (sol : ∀ y ∈ S.dom, ∃ h, Rel S y h ∧ (∀ s : List V, r < s.length → h s = 0) ∧ (∀ s, cob h s = gm y (c s)) ∧
      ∀ t, (g.pos y).Gen t → g.cu h t = gm y (σ t)) :
    ∃ h : List V → Set X → A, (∀ s, h s ∈ sheaf A S.dom S.supp s) ∧ (∀ s U, IsTest S.dom U → cob h s U = c s U) ∧
      ∀ t U, IsTest S.dom U → U ⊆ g.gen t → g.cu h t U = σ t U := by
  let e (y : X) (k s : List V) : ℤ := if s = k ∧ y ∈ S.supp s ∧ s.length < r then 1 else 0
  have e1 (y k) : Rel S y (e y k) := fun s h => by simp [e, h]
  have e2 (y k) (s : List V) (h : r ≤ s.length) : e y k s = 0 := by simp [e, h]
  refine (exists_of_germs (O := S.dom) (ι := List V ⊕ List V ⊕ List I) (Z := Chain V)
    (Sum.elim (fun s => {y | y ∉ S.supp s ∨ r < s.length}) (Sum.elim (fun _ => univ) g.gen)) (Sum.elim of (Sum.elim (cob of) (g.cu of)))
    (Sum.elim 0 (Sum.elim c σ)) (fun y k => lift (cob (e y k))) ?_ ?_ (fun w => ?_) (fun y hy k => ?_) (fun y hy Q mem w hw => ?_)
    fun y hy => ?_).elim ?_
  · rintro (s | s | t)
    exacts [(g.isClosed s).isOpen_compl.union isOpen_const, isOpen_univ, g.isOpen_gen t]
  · rintro (s | s | t)
    exacts [IsDist.zero, (hc s).mono inter_subset_left, hσ t]
  · induction w using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of s => exact ⟨s.length, fun y k => by rw [FreeAbelianGroup.lift_apply_of]; exact abs_cob_le (fun _ => by simp only [e]; split_ifs <;> simp) s⟩
    | neg _ h => simpa using h
    | add _ _ a b => exact ⟨_, fun y k => by rw [map_add]; exact (abs_add_le _ _).trans (add_le_add (a.choose_spec y k) (b.choose_spec y k))⟩
  · rintro (s | s | t) h <;> simp only [Sum.elim_inl, Sum.elim_inr, map_cob, map_cube₂, FreeAbelianGroup.lift_apply_of]
    · exact cob_eq_zero fun u sub l => Or.elim h (fun h => e1 y k u fun m => h (g.supp_mono sub m)) fun _ => e2 y k u (by omega)
    · exact cob_cob
    · exact (g.geom_cube_cob_comm hy (e1 y k) h).trans (cob_eq_zero fun u sub _ => g.cube_eq_zero_of_low_degree (e1 y k) (Pos.Gen.anti h sub) fun s _ => e2 y k s (by omega))
  · obtain ⟨q, hq⟩ : ∃ q : Chain V →+ Chain V ⧸ Q, ∀ x, x ∈ Q ↔ q x = 0 := ⟨QuotientAddGroup.mk' Q, by simp⟩
    simp only [hq] at mem ⊢
    obtain ⟨h, a, b, z⟩ := g.exact_at hy (c := fun s => q (of s)) (fun s h => mem (.inl s) (.inl h))
      (fun s => (map_cob ..).symm.trans (mem (.inr (.inl s)) trivial)) (fun t h => (g.map_cube₂ ..).symm.trans (mem (.inr (.inr t)) h))
      (r := r) fun s h => mem (.inl s) (.inr h)
    rw [show q = lift (cob h) by ext; simp [b]]
    simp only [← lift_bd] at hw ⊢
    generalize bd w = w at hw
    rw [FreeAbelianGroup.eq_sum_support_coeff_smul_of w, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases k0 : h k = 0
    · simp [k0]
    have : FreeAbelianGroup.coeff k = lift (e y k) := by
      ext s
      by_cases h : s = k <;> simp [e, FreeAbelianGroup.coeff, h, not_not.1 (mt (a k) k0), not_le.1 (mt (z k) k0)]
    simp [this, hw]
  · obtain ⟨h, a, z, b, k⟩ := sol y hy
    refine ⟨lift h, ?_⟩
    rintro (s | s | t) m <;> simp only [Sum.elim_inl, Sum.elim_inr, map_cob, map_cube₂, FreeAbelianGroup.lift_apply_of]
    exacts [Or.elim m (a s) (z s), b s, k t m]
  rintro h ⟨dist, eq⟩
  have supp (s U) (u : IsTest S.dom U) (d : ∀ y ∈ U, y ∉ S.supp s) : h U (of s) = 0 := eq (.inl s) U u fun y m => .inl (d y m)
  refine ⟨fun s U => if IsTest S.dom U then h U (of s) else 0, fun s => ⟨(dist _).congr fun U u => if_pos u,
    fun U u d => (if_pos u).trans (supp s U u (Set.disjoint_left.1 d)), ?_⟩, fun s U u => ?_, fun t U u k => ?_⟩
  · rintro rfl
    exact funext fun U => ite_eq_right_iff.2 fun u => supp _ U u fun y m => (g.null _ _).1 (.inr (by simpa [Pos.Low] using (g.punct y (u.3 m)).2))
  · simpa [ArtinSoluble.Z.K.cob_apply, u, map_cob] using eq (.inr (.inl s)) U u (subset_univ _)
  · simpa [geom_cube_apply, u, map_cube₂] using eq (.inr (.inr t)) U u k

def HasSym (c : List V → Set X → A) (σ : List I → Set X → A) : Prop :=
  ∀ (t : List I) U, t.length = n → ⨅ ξ ∈ t, ker ξ = ⊥ → IsTest S.dom U → U ⊆ g.gen t → g.cu c t U = σ t U

theorem isCob {r : ℕ} (hr : r ≤ n + 1) (c : List V → Set X → A) (mem : ∀ s : List V, s.length = r → c s ∈ sheaf A S.dom S.supp s)
    (closed : ∀ s : List V, s.length = r + 1 → ∀ U, IsTest S.dom U → cob c s U = 0) (cubes : r = n + 1 → g.HasSym c 0) :
    IsCob (sheaf A S.dom S.supp) (sheaf A S.dom fun _ => ∅) r c := by
  have mem' (s) : part (· = r) c s ∈ sheaf A S.dom S.supp s := by rw [part]; split_ifs with h; exacts [mem s h, zero_mem _]
  refine (g.glue n.le_succ (part (· = r) c) 0 (fun s => (mem' s).1) (fun _ => IsDist.zero) fun y hy => ?_).imp fun h k =>
    ⟨fun s _ => k.1 s, fun s l => mem_sheaf_empty.2 ⟨fun U u => by simp [k.2.1 s U u, part, l], fun e => by rw [(mem s l).2.2 e]; simp [e]⟩⟩
  have rel := g.rel_gm hy mem'
  refine (g.exact_at hy rel (r := n + 1) (fun s => ?_) (fun t ht => ?_) fun s l => by rw [part_neg (by omega), map_zero]).imp fun h k =>
    ⟨k.1, k.2.2, congrFun k.2.1, fun t ht => g.cube_eq_zero_of_low_degree k.1 ht k.2.2⟩
  · rw [← map_cob, cob_part (· = r + 1) (by simp), part]
    split_ifs with l
    exacts [gm_eq (m' := 0) (g.isOpen.mem_nhds hy) (closed s l), rfl]
  rcases ne_or_eq (⨅ ξ ∈ t, ker ξ) ⊥ with ne | bot
  · exact ht.lattice_cube_eq_zero_of_iInf_ker_ne_bot ne (g.lat rel)
  have := g.rank t bot
  rcases ne_or_eq (t.length + 1) r with l | l
  · exact g.cube_eq_zero₂ fun s _ => by rw [part_neg (by omega), map_zero]
  rw [← map_cube₂, g.cube_congr₂ (c' := c) fun s _ => part_pos (by omega)]
  exact gm_eq (m' := 0) ((g.isOpen.inter (g.isOpen_gen t)).mem_nhds ⟨hy, ht⟩) fun U u =>
    cubes (by omega) t U (by omega) bot (u.mono inter_subset_left) (u.3.trans inter_subset_right)

structure IsSym (σ : List I → Set X → A) : Prop where
  dist : ∀ t, IsDist (S.dom ∩ g.gen t) (σ t)
  closed : ∀ t U, IsTest (S.dom ∩ g.gen t) U → cob σ t U = 0
  length : ∀ t : List I, t.length ≠ n → σ t = 0
  deg : ∀ t, ⨅ ξ ∈ t, ker ξ ≠ ⊥ → σ t = 0

theorem exists_cochain_hasSymbol {σ : List I → Set X → A} (hσ : g.IsSym σ) : ∃ c, Raw S c ∧ g.HasSym c σ := by
  refine (g.glue le_rfl 0 σ (fun _ => IsDist.zero) hσ.dist fun y hy => ?_).imp fun c k => ⟨⟨k.1, k.2.1⟩, fun t U _ _ => k.2.2 t U⟩
  obtain ⟨c, a, b, k⟩ := (g.punct y hy).exists_cocycle (σ := fun t => gm y (σ t))
    (fun t ht => (map_cob ..).symm.trans (gm_eq (m' := 0) ((g.isOpen.inter (g.isOpen_gen t)).mem_nhds ⟨hy, ht⟩) (hσ.closed t)))
    fun t ne => by rw [hσ.deg t ne, map_zero]
  refine ⟨part (· = n + 1) fun s => c (s.map g.sub), .part (fun s h => a _ ((g.null _ _).2 h)) _, fun s l => part_neg l.ne', fun s => ?_, fun t ht => ?_⟩
  · rw [cob_part (· = n + 2) (by simp), part, ← ArtinSoluble.Z.K.cob_map, b, ite_self]; rfl
  by_cases l : t.length = n
  · rw [← k t ht fun r _ => mt (g.rank r) (by omega)]
    exact lattice_cube_congr ker fun s l' => by simp [part, l, l', Function.comp_def, g.sub_vertex]
  · rw [hσ.length t l]; exact g.cube_eq_zero₂ fun s _ => part_neg (by omega)

theorem hasSym_cob {c : List V → Set X → A} (h : ∀ s, c s ∈ sheaf A S.dom S.supp s) : g.HasSym (cob c) 0 := fun t U l _ u k =>
  eq_of_gm (m' := 0) (g.isDist_cube₂ (fun _ => cob_mem (S := dists A S.dom) fun r _ _ => (h r).1) t) IsDist.zero u fun y hy => by
    simp only [map_cube₂, map_cob]
    exact g.geom_cube_cob_eq_zero_of_length_eq (u.3 hy) (g.rel_gm (u.3 hy) h) (k hy) l

theorem geom_cube_comp_map_eq_map {c : List V → Set X → A} (h : Raw S c) (f : V → V) (e : L ≃o L) (a : I → I) (hf : ∀ v, g.sub (f v) = e (g.sub v))
    (ha : ∀ ξ, ker (a ξ) = e (ker ξ)) (l : t.length = n) {U} (u : IsTest S.dom U) (k : U ⊆ g.gen (t.map a)) :
    g.cu (fun s => c (s.map f)) t U = g.cu c (t.map a) U := by
  refine eq_of_gm (g.isDist_cube₂ (fun _ => (h.mem _).1) _) (g.isDist_cube₂ (fun _ => (h.mem _).1) _) u fun y hy => ?_
  obtain ⟨b, rel, eq⟩ := g.reframe (f := fun v => f (g.vx (e.symm (g.sub v)))) (by simp [hf, g.sub_vertex]) (g.rel_gm (u.3 hy) h.mem)
    fun s => (map_cob ..).symm.trans (gm_eq (m' := 0) (g.isOpen.mem_nhds (u.3 hy)) (h.closed s))
  have := g.geom_cube_cob_eq_zero_of_length_eq (u.3 hy) rel (k hy) (by simpa)
  rw [eq, geom_cube_sub, sub_eq_zero] at this
  rw [map_cube₂, map_cube₂, this, cu, cu, kernelCube_map e a ha]
  simp [Function.comp_def, g.sub_vertex]

end Geom
end ArtinAllFields.Kron.Lin
