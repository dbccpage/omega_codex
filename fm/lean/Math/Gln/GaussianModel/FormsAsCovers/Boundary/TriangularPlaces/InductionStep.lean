import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.LinearConditions
import Gln.GaussianModel.FormsAsCovers.Boundary.Basic

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
open scoped Matrix
variable {n k : ℕ} {P : Type} {O O' : Set (Fin n → 𝔸)} {φ ψ : Test (Fin n) ℝ} {L L' : Fin n → Fin n → 𝔸} {x v : Fin n → 𝔸} {l : Multiset (P → ℝ)} {τ : P → ℝ}

structure Probe (c : P → Chain n) where
  U : Ultrafilter P
  ρ : P → ℝ
  small {Z} : Small c Z → ∀ᶠ p in U, Z p < ρ p

namespace Probe
variable {c : P → Chain n} (π : Probe c)

def Big (u : P → ℝ) : Prop := ∃ ε > 0, ∀ᶠ p in π.U, ε * π.ρ p ≤ u p

abbrev run {c' : P → Chain n} (w : ∀ p, Whole (c' p)) : Run n P := ⟨c', w, π.U, π.ρ, π.small .zero⟩

theorem not_big {Z} (h : Small c Z) : ¬π.Big Z := fun ⟨ε, e, k⟩ =>
  have ⟨_, a, b⟩ := (k.and (π.small (h.smul ε⁻¹))).exists
  a.not_gt ((inv_mul_lt_iff₀ e).1 b)

end Probe

theorem exists_small_apart_of_forall_not_big {c : P → Chain n} {a : P → ℝ} (τ0 : 0 ≤ τ) (h : ∀ π : Probe c, ¬π.Big τ → π.Big a → ¬∀ u ∈ l, π.Big |u|) :
    ∃ (R : ℝ) (Z : P → ℝ), Small c Z ∧ Apart a (R • τ + Z) l := by
  classical
  by_contra! no
  let ρ (p) := (insert a (l.map (|·|)).toFinset).inf' (Finset.insert_nonempty ..) (· p)
  let F := ⨅ z : ℝ × {Z // Small c Z}, 𝓟 {p | z.1 * τ p + z.2.1 p < ρ p}
  have : Nonempty {Z // Small c Z} := ⟨0, .zero⟩
  have : F.NeBot := iInf_neBot_of_directed' (fun x y => ⟨(max x.1 y.1, ⟨_, x.2.2.abs.add y.2.2.abs⟩), by
    constructor <;> refine principal_mono.2 fun p => lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right (by simp) (τ0 p)) ?_) <;>
      simp only [Pi.add_apply, Pi.abs_apply] <;> grind⟩) fun z => principal_neBot_iff.2 <| by simpa [Apart, ρ, Set.Nonempty] using no z.1 z.2 z.2.2
  have key (R : ℝ) {Z} (s : Small c Z) : ∀ᶠ p in Ultrafilter.of F, R * τ p + Z p < ρ p :=
    Ultrafilter.of_le F (mem_iInf_of_mem (R, ⟨Z, s⟩) (mem_principal_self _))
  refine h ⟨.of F, ρ, fun s => by simpa using key 0 s⟩ (fun ⟨ε, e, k⟩ => ?_) ⟨1, one_pos, .of_forall fun p => (one_mul _).trans_le (Finset.inf'_le (fun u : P → ℝ => u p) (by simp))⟩
    fun u m => ⟨1, one_pos, .of_forall fun p => (one_mul _).trans_le (Finset.inf'_le (fun u : P → ℝ => u p) (by simpa using .inr ⟨u, m, rfl⟩))⟩
  obtain ⟨p, a, b⟩ := (k.and (key ε⁻¹ .zero)).exists
  exact a.not_gt ((inv_mul_lt_iff₀ e).1 (by simpa using b))

structure Peak (φ : Test (Fin n) ℝ) (x : Fin n → 𝔸) : Prop where
  nonneg (y) : 0 ≤ φ y
  zero : φ 0 = 0
  pos : 0 < φ x

theorem exists_peak (z : x ≠ 0) (G : Fin n → GL (Fin n) 𝔸) {Q : Fin n → Prop} {K : Fin n → Set (Fin n → 𝔸)} (o : ∀ i, Q i → K i ∈ 𝓝 ((G i).1 *ᵥ x)) :
    ∃ φ, Peak φ x ∧ ∀ i, Q i → ∀ y ∉ K i, (G i • φ) y ≤ 0 := by
  obtain ⟨φ, b⟩ := exists_bump_at ((eventually_ne_nhds z).and (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun q =>
    (continuous_mulVec (G i).1).continuousAt.eventually_mem (o i q)))
  exact ⟨φ, ⟨b.nonneg, b.eq_zero (·.1 rfl), by simp [b.eq_one rfl]⟩, fun i q y no => (b.eq_zero fun m => no (by simpa using m.2 i q)).le⟩

def Bad (k : ℕ) (L : Fin n → Fin n → 𝔸) (x : Fin n → 𝔸) : Prop := ∃ m ≥ k, (∀ j : Fin n, m ≤ j → L j ⬝ᵥ x ∈ isolatingNhd) ∧ ¬∀ j : Fin n, m ≤ j → L j ⬝ᵥ x = 0

theorem isOpen_nooks (k : ℕ) : IsOpen {z : (Fin n → Fin n → 𝔸) × (Fin n → 𝔸) | ∀ j : Fin n, k ≤ j → z.1 j ⬝ᵥ z.2 ∈ isolatingNhd} := by
  simp only [ofPred_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_isolatingNhd.preimage (by fun_prop)

theorem exists_bad {D} (c : IsCompact D) (h : ∀ x ∈ D, Bad k L x) : ∃ X, IsCompact X ∧ D ⊆ interior X ∧ ∀ᶠ L' in 𝓝 L, ∀ x ∈ X, Bad k L' x := by
  have o : IsOpen {z : (Fin n → Fin n → 𝔸) × (Fin n → 𝔸) | Bad k z.1 z.2} := by
    simp only [Bad, ofPred_exists, ofPred_and]
    exact isOpen_iUnion fun m => isOpen_const.inter ((isOpen_nooks m).inter (IsClosed.not (by
      simp only [ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) continuous_const)))
  obtain ⟨X, c, a, b⟩ := exists_compact_between c (o.preimage (.prodMk_right L)) h
  exact ⟨X, c, a, c.eventually_forall_of_forall_eventually fun _ m => o.mem_nhds (b m)⟩

structure Scene (S : Support P n) (early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ) (O O' : Set (Fin n → 𝔸)) (G G' : Fin n → GL (Fin n) 𝔸) (d : ℕ) where
  c : P → Chain n
  whole (p) : Whole (c p)
  (stop cut : P → ℝ)
  clean (π : Probe S.chain) : (π.run whole).Clean stop O
  clean' (π : Probe S.chain) : (π.run whole).mirror.Clean (-cut) O'
  Q : Set (Fin n → 𝔸)
  compact : IsCompact Q
  narrow {ξ} : ξ ∈ Q → ξ ≠ 0 ∧ ∀ x ∈ cube n 2, ∀ q, algebraMap ℚ 𝔸 q = ξ ⬝ᵥ x → q = 0
  dirty (π : Probe S.chain) {b} : (π.run whole).mirror.Far (-cut) b → π.Big fun p => ((c p).mirror.fwd.green (-cut p) (b p)).real Q
  nonneg {φ : Test (Fin n) ℝ} : (∀ x, 0 ≤ φ x) → φ 0 = 0 → 0 ≤ early φ
  big_early (π : Probe S.chain) (i) {φ : Test (Fin n) ℝ} : φ 0 = 0 → π.Big (early φ) → π.Big fun p => (c p).upto (cut p) (G i • φ)
  big_mirror (π : Probe S.chain) (i) {φ : Test (Fin n) ℝ} {x : Fin n → 𝔸} : Peak φ x → π.Big |late φ| → π.Big fun p => (c p).mirror.upto (-cut p) (G' i • φ)
  t : Fin n → 𝔸
  ne : t ≠ 0
  pos : 0 < d
  first {i : Fin n} : i < d → (G i).1 *ᵥ t = Pi.single i 1
  cell {φ : Test (Fin n) ℝ} : Peak φ t → ∃ a ∈ S.cells, ∀ π : Probe S.chain, π.Big a → π.Big (early φ) ∧ ∀ i, π.Big fun p => (c p).upto (stop p) (G i • φ)

variable {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {G G' : Fin n → GL (Fin n) 𝔸} {d : ℕ} {C : Setup O O'} {K : Fin n → Set (Fin n → 𝔸)}

structure Cells (C : Setup O O') (d k : ℕ) (K : Fin n → Set (Fin n → 𝔸)) (L : Fin n → Fin n → 𝔸) : Prop where
  close : C.Close k L
  forces : C.Forces k K
  compact (i : Fin n) : i < k → IsCompact (K i)
  nook (i : Fin n) : i < k → ∀ x ∈ K i, ∀ j : Fin n, k ≤ j → L j ⬝ᵥ x ∈ isolatingNhd
  first (i : Fin n) : i < d → K i ∈ 𝓝 (Pi.single i 1)

theorem Cells.congr (h : Cells C d k K L) (e : ∀ j : Fin n, k ≤ j → L j = L' j) : Cells C d k K L' :=
  { h with close := fun j le => e j le ▸ h.close j le, nook := fun i lt x m j le => e j le ▸ h.nook i lt x m j le }

theorem Cells.eventually (h : Cells C d k K L) : ∀ᶠ L' in 𝓝 L, Cells C d k K L' := by
  filter_upwards [C.isOpen_close.mem_nhds h.close, eventually_all.2 fun i => eventually_imp_distrib_left.2 fun lt =>
    (h.compact i lt).eventually_forall_of_forall_eventually (P := fun (L : Fin n → Fin n → 𝔸) x => ∀ j : Fin n, k ≤ j → L j ⬝ᵥ x ∈ Bars.isolatingNhd)
      fun x m => (isOpen_nooks k).mem_nhds (h.nook i lt x m)] with L a b using { h with close := a, nook := b }

theorem exists_cells (C : Setup O O') (d : ℕ) : ∃ K, Cells C d d K fun i => Pi.single i 1 := by
  have std (i : Fin n) : Std C.ε C.N i (Pi.single i 1) := by
    refine ⟨mem_lattice_one.2 fun j => ?_, fun j _ => ?_, fun j _ => ?_, fun j _ => ?_⟩ <;> by_cases e : j = i <;> simp [e, C.ε_pos]; omega
  choose K o sub c using fun i : Fin n => local_compact_nhds <| ((std i).eventually C.ne).and <|
    ((isOpen_nooks (i + 1)).preimage (.prodMk_right fun i => Pi.single i 1)).mem_nhds (x := Pi.single i 1) fun j _ => by simp [show j ≠ i by omega, zero_mem_isolatingNhd]
  exact ⟨K, fun j _ i => by by_cases e : i = j <;> simp [e, C.pos], fun i v m _ _ => ⟨_, Submodule.subset_span ⟨i, self_mem_Iic, rfl⟩, (sub i (m i le_rfl)).1⟩,
    fun i _ => c i, fun i _ x m j _ => (sub i m).2 j (by omega), fun i _ => o i⟩

variable (early G d) in
def Shows (k : ℕ) (K : Fin n → Set (Fin n → 𝔸)) (l : Multiset (P → ℝ)) : Prop :=
  ∀ i : Fin n, d ≤ i → i < k → ∃ u ∈ l, ∃ f, Witness (G i • f) (K i) i ∧ ∀ p, |u p| ≤ max (early f p) 0

namespace Scene
variable (X : Scene S early late O O' G G' d)

def Lower (C : Setup O O') : Prop := ∃ (R : ℝ) (Z : P → ℝ), Small S.chain Z ∧ ∀ p ρ, Long (X.c p) C.ε C.N ρ → ρ ≤ R * S.band p + Z p

def NoCommonZeroNearFlag (τ : P → ℝ) (k : ℕ) (L : Fin n → Fin n → 𝔸) (l : Multiset (P → ℝ)) : Prop := ∃ a ∈ S.cells, ∀ᶠ L' in 𝓝 L, ∀ π : Probe S.chain,
  ¬π.Big τ → π.Big a → (∀ u ∈ l, π.Big |u|) → ¬(π.run X.whole).DualFlagPersists X.cut k L'

theorem exists_born (h : Cells C d k K L) (s : Shows early G d k K l) : ∃ a ∈ S.cells, ∀ π : Probe S.chain, π.Big a → (∀ u ∈ l, π.Big |u|) →
    ∃ t y, (π.run X.whole).Born C k t y ∧ ∀ i : Fin n, i < k → (π.run X.whole).Bar O X.cut i (y i) := by
  obtain ⟨φ, b, out⟩ := exists_peak X.ne G (K := K) fun i (lt : i < d) => X.first lt ▸ h.first i lt
  obtain ⟨a, m, cell⟩ := X.cell b
  refine ⟨a, m, fun π big all => Run.exists_born (X.clean π) h.forces fun i lt => ⟨h.compact i lt, ?_⟩⟩
  obtain first | next := lt_or_ge i.1 d
  · exact ⟨_, X.big_early π i b.zero (cell π big).1, .inr ⟨by simp [b.zero], out i first, (cell π big).2 i⟩⟩
  obtain ⟨u, m, f, w, le⟩ := s i next lt
  have big : (π.run X.whole).Big |u| := all u m
  exact ⟨_, X.big_early π i (by simpa using w.zero) (big.mono (big.pos.mono fun p pos => (le_max_iff.1 (le p)).resolve_right pos.not_ge)),
    .inl ⟨(X.pos.trans_le next).ne', w⟩⟩

theorem vertical (h : Cells C d k K L) (s : Shows early G d k K l) (low : X.Lower C) (le : k ≤ n) : X.NoCommonZeroNearFlag S.band k L l := by
  obtain ⟨a, m, born⟩ := X.exists_born h s
  refine ⟨a, m, mem_of_superset (C.isOpen_close.mem_nhds h.close) fun L close π small big all alive => ?_⟩
  obtain ⟨t, y, b, bar⟩ := born π big all
  obtain ⟨t, y, b⟩ := alive.exists_born (X.clean' π) close b (fun i lt => have ⟨_, a, b, _⟩ := bar i lt; (a.trans b).le) le
  obtain ⟨e, e0, long⟩ := b.long
  obtain ⟨R, Z, z, low⟩ := low
  exact small (((show (π.run X.whole).Big fun p => R * S.band p + Z p from ⟨e, e0, long.mono fun p => low p _⟩).or.resolve_right (π.not_big z)).of_le_mul
    (C := max R 1) (by positivity) (.of_forall fun p => mul_le_mul_of_nonneg_right (le_max_left ..) (S.band_nonneg p)))

include X in
theorem null (h : Cells C d n K L) (s : Shows early G d n K l) : S.Null l := by
  obtain ⟨a, m, born⟩ := X.exists_born h s
  refine ⟨a, m, ?_⟩
  suffices ∃ (R : ℝ) (Z : P → ℝ), Small S.chain Z ∧ Apart a (R • 0 + Z) l by simpa using this
  refine exists_small_apart_of_forall_not_big le_rfl fun π _ big all => ?_
  obtain ⟨t, y, b, bar⟩ := born π big all
  have lt := Nat.sub_one_lt (X.c (nonempty_of_neBot (π.U : Filter P)).some).dim_ne_zero
  obtain ⟨e, ye, ec, calm, -⟩ := bar ⟨_, lt⟩ lt
  obtain ⟨ξ, m, q⟩ := (calm e .rfl).mirror.meets X.compact (X.dirty π ec.mirror)
  refine (X.narrow q).1 ((Flag.of fun i lt => (b.std i lt).mono C.le_slack C.two).eq_zero b.prim fun i => ?_)
  obtain ⟨r, eq⟩ := exists_rat_dot (fun _ => (calm _ ye.le).psi_eq ye (b.mem (i := i) lt (Nat.le_sub_one_of_lt i.2))) m
  rw [Flag.of_t, ← eq, (X.narrow q).2 _ ((b.std i i.2).cube (by linarith [C.le_slack, slack_le' n])) r eq, map_zero]

theorem not_survives_of_big_upto {π : Probe S.chain} {D} (c : IsCompact D) (bad : ∀ x ∈ D, Bad k L x) (z : φ 0 = 0) (out : ∀ x ∉ D, φ x ≤ 0)
    (big : π.Big fun p => (X.c p).upto (X.cut p) φ) : ¬(π.run X.whole).DualFlagPersists X.cut k L := fun alive =>
  have ⟨x, m, d⟩ := ((X.clean' π).calm_of_mirror_clean_of_cut_le .rfl).meets_of_upto c z out big
  have ⟨_, le, a, b⟩ := bad x d
  b ((alive.top (X.clean' π) m).eq_zero le a)

theorem step {k' : ℕ} (h : Cells C d k K L) (s : Shows early G d k K l) (dk : d ≤ k) (le : k ≤ k') (z : v ≠ 0)
    (e : ∀ i : Fin n, k ≤ i → i < k' → ∀ m ≥ i, L m ⬝ᵥ (G i).1 *ᵥ v = if m = i then 1 else 0) :
    X.NoCommonZeroNearFlag 0 k L 0 ∨ ∃ φ ψ K', Peak φ v ∧ 0 ≤ early ψ ∧ X.NoCommonZeroNearFlag 0 k L {early ψ} ∧ Cells C d k' K' L ∧
      Shows early G d k' K' ((early φ ::ₘ l).map fun u => (u - early ψ) ⊔ 0) := by
  obtain ⟨a, ma⟩ := S.nonempty
  by_cases prim : CoPrim k L
  swap
  · refine .inl ⟨a, ma, ?_⟩
    filter_upwards [C.isOpen_close.mem_nhds h.close, isClosed_coPrim.compl_mem_nhds prim] with L close no π _ _ _ alive using no (alive.coPrim (X.clean' π) close)
  by_cases ker : ∃ i : Fin n, i < d ∧ ¬∀ m : Fin n, k ≤ m → L m ⬝ᵥ Pi.single i 1 = 0
  · obtain ⟨i, lt, no⟩ := ker
    obtain ⟨D, c, sub, bad⟩ := exists_bad (k := k) (L := L) (isCompact_singleton (x := Pi.single i 1))
      (by rintro _ rfl; exact ⟨k, le_rfl, h.nook i (by omega) _ (mem_of_mem_nhds (h.first i lt)), no⟩)
    obtain ⟨φ, b, out⟩ := exists_peak X.ne G (Q := (· = i)) (K := fun _ => D) (by rintro _ rfl; exact X.first lt ▸ mem_interior_iff_mem_nhds.1 (sub rfl))
    obtain ⟨a, m, cell⟩ := X.cell b
    exact .inl ⟨a, m, bad.mono fun L bad π _ big _ => X.not_survives_of_big_upto c bad (by simp [b.zero]) (out i rfl) (X.big_early π i b.zero (cell π big).1)⟩
  obtain ⟨W, forces, hW⟩ := h.forces.extend h.compact h.close prim (v := fun i => (G i).1 *ᵥ v) e
  have ex (i : Fin n) (lt : i < k') := exists_compact_between (K := if i < k then K i ∩ {x | ∀ m : Fin n, k ≤ m → L m ⬝ᵥ x = 0} else {(G i).1 *ᵥ v})
    (by split_ifs with lt
        exacts [(h.compact i lt).inter_right (by simp only [ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) continuous_const), isCompact_singleton])
    ((hW i).1.inter ((isOpen_nooks k').preimage (.prodMk_right L))) (subset_inter (hW i).2 fun x m j _ => by
      convert zero_mem_isolatingNhd
      split_ifs at m; exacts [m.2 j (by omega), m ▸ (e i (by omega) lt j (by omega)).trans (ite_eq_right (by omega))])
  choose! K' compact big sub using ex
  obtain ⟨φ, b, out⟩ := exists_peak z G (Q := fun i => k ≤ i ∧ i < k') (K := K') fun i q => mem_interior_iff_mem_nhds.1 (big i q.2 (by simp [q.1.not_gt]))
  have c : IsCompact (⋃ i : Fin n, if i < k then K i \ interior (K' i) else Bars.dirty n i) :=
    isCompact_iUnion fun i => by split_ifs with lt; exacts [(h.compact i lt).diff isOpen_interior, isCompact_dirty]
  obtain ⟨D, cD, inside, bad⟩ := exists_bad (k := k) (L := L) c fun x m => by
    obtain ⟨i, m⟩ := mem_iUnion.1 m
    split_ifs at m with lt
    · exact ⟨k, le_rfl, h.nook i lt x m.1, fun z => m.2 (big i (by omega) (by rw [ite_eq_left lt]; exact ⟨m.1, z⟩))⟩
    · exact ⟨i, not_lt.1 lt, fun j le => h.close.dotProduct_mem_isolatingNhd (by omega) ⟨m.1.1, fun j => by linarith [m.1.2 j]⟩ (m.2.1 j le),
        fun z => (h.close.mono (not_lt.1 lt)).notMem_dirty (fun j le _ => ⟨0, by simp [z j le]⟩) le_rfl m⟩
  obtain ⟨χ, one, pos, -, supp⟩ := Test.exists_plateau c isOpen_interior inside
  replace pos (x) := (pos x).1
  have off (x) (no : x ∉ D) : χ x = 0 := image_eq_zero_of_notMem_tsupport fun m => no (interior_subset (supp m))
  have χ0 := off 0 fun m => have ⟨_, _, _, no⟩ := bad.self_of_nhds 0 m; no (by simp)
  choose! u mu f old bound using s
  obtain ⟨M, M0, new, top⟩ := ((eventually_gt_atTop (0 : ℝ)).and <| (eventually_all.2 fun i : Fin n => eventually_imp_distrib_left.2 fun q =>
    eventually_witness (k := i) c (fun m le x d => mem_iUnion.2 ⟨⟨m, d.2.2.elim fun j h => h.1.trans_lt j.2⟩, by
      rw [ite_eq_right (not_lt.2 (le_trans (And.left q) le))]; exact triangularExceptionalSet_subset d⟩) pos one χ0 (by simp [b.zero]) (out i q)).and <|
    eventually_all.2 fun i : Fin n => eventually_imp_distrib_left.2 fun lt => show ∀ᶠ M in atTop, ∀ x ∈ K i, (G i • f i) x ≤ M from
      have ⟨B, le⟩ := (h.compact i lt).bddAbove_image (G i • f i).continuous.continuousOn
      (eventually_ge_atTop B).mono fun _ l x m => (le ⟨x, m, rfl⟩).trans l).exists
  let ψ := M • ∑ i, (G i)⁻¹ • χ
  have val (x) : ψ x = M * ∑ i, χ ((G i).1 *ᵥ x) := by simp [ψ]
  have ψ0 : ψ 0 = 0 := by simp [val, χ0]
  have ge (i x) : M * χ x ≤ (G i • ψ) x := by
    grw [Test.act_apply, val, ← Finset.single_le_sum (fun _ _ => pos _) (Finset.mem_univ i)]; simp
  have nonneg := X.nonneg (φ := ψ) (fun x => val x ▸ mul_nonneg M0.le (Finset.sum_nonneg fun _ _ => pos _)) ψ0
  refine .inr ⟨φ, ψ, K', b, nonneg, ⟨a, ma, bad.mono fun L bad π _ _ all alive => ?_⟩, ⟨h.close.mono le, fun i v m lt => forces i v (fun j le =>
    (sub j (by omega) (m j le)).1) lt, compact, fun i lt x m => (sub i lt m).2, fun i lt => mem_interior_iff_mem_nhds.1 (big i (by omega) ?_)⟩, fun i di lt => ?_⟩
  · have sum (I : Finset (Fin n)) : ¬(π.run X.whole).Big (early (∑ i ∈ I, (G i)⁻¹ • χ)) :=
      Finset.sum_induction _ (fun φ => ¬(π.run X.whole).Big (early φ)) (fun _ _ a b h => (Run.Big.or (by rwa [map_add] at h)).elim a b)
        (fun h => by simpa using h.pos.exists) fun i _ h => X.not_survives_of_big_upto cD bad χ0 (off · · |>.le) (by simpa using X.big_early π i (by simpa) h) alive
    exact sum .univ (Run.Big.of_le_mul (all _ (Multiset.mem_singleton_self _)) M0 (.of_forall fun p => by rw [abs_of_nonneg nonneg, map_smul]; rfl))
  · rw [ite_eq_left (by omega)]; exact ⟨mem_of_mem_nhds (h.first i lt), not_not.1 fun no => ker ⟨i, lt, no⟩⟩
  obtain lt | le := lt_or_ge i.1 k
  · refine ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_cons_of_mem (mu i di lt)), f i - ψ, ?_, fun p => ?_⟩
    · rw [smul_sub]
      refine (old i di lt).sub (fun x => (mul_nonneg M0.le (pos x)).trans (ge i x)) (by simpa) fun x m no => ?_
      grw [← ge, top i lt x m, one x (mem_iUnion.2 ⟨i, by rw [ite_eq_left lt]; exact ⟨m, mt (interior_subset ·) no⟩⟩), mul_one]
    have a := bound i di lt p
    have b : 0 ≤ early ψ p := nonneg p
    simp only [map_sub, Pi.sub_apply, Pi.sup_apply, Pi.zero_apply]; clear * - a b; grind
  refine ⟨_, Multiset.mem_map_of_mem _ (Multiset.mem_cons_self ..), φ - ψ, ?_, fun p => by simp [abs_of_nonneg]⟩
  rw [smul_sub, ← sub_sub_sub_cancel_right _ _ (M • χ)]
  exact (new i ⟨le, lt⟩).sub (fun x => sub_nonneg.2 (ge i x)) (by simp [ψ0, χ0]) fun _ m no => (no m).elim

end Scene
end FormsAsCovers.Boundary.Bars
