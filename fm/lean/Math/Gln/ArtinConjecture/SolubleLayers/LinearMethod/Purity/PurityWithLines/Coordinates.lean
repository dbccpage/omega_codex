import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines.TopStep
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.PurityWithLines.Roots
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LinesDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Coordinates
namespace ArtinSoluble.L.Purity₂.PurityWithLines
open PreBlocks Matrix Lin
set_option linter.unusedSectionVars false
variable {k Γ ι : Type} [Field k] [Group Γ] {N L : Subgroup Γ} {B : Blocks k Γ} {Λ : Lines B} {T : Set B.S} {x e : B.Pt} {s : B.S}
  {η : Γ → kˣ} {φ : B.X → k} {f : B.Pt → k} {g : Γ}

section
variable [nN : N.Normal]
theorem inv_tr {M : Type} {u : B.X → M} (h : Inv N u) (g : Γ) : Inv N (tr g u) :=
  h.tr (L := ⊤) ⟨le_top, fun g _ x i => nN.conj_mem x i g⟩ trivial

theorem eig_one {M : Type} [MulAction k M] {u : B.X → M} : Eig N (1 : Γ → kˣ) u ↔ Inv N u := by simp [Eig, Inv]

theorem orb_smul {s'} (g : Γ) : s' ∈ orb N s → g • s' ∈ orb N (g • s) := by
  rintro ⟨l, i, rfl⟩; exact ⟨_, nN.conj_mem l i g, by simp [mul_smul]⟩

theorem on_tr {M : Type} [Zero M] {u : B.X → M} (h : B.VanishesOutsideSlots (orb N s) u) (g : Γ) : B.VanishesOutsideSlots (orb N (g • s)) (tr g u) :=
  fun r n => h _ fun o => n (by simpa [B.slot_smul] using orb_smul g o)

theorem row_inv (h : B.IsRow N 1 s φ) : Inv N φ := by simpa [Eig, Inv] using h.eig

theorem row_tr (h : B.IsRow N 1 s φ) (g : Γ) : B.IsRow N 1 (g • s) (tr g φ) :=
  ⟨by rw [inv_one, eig_one]; exact inv_tr (row_inv h) g, on_tr h.on g⟩

theorem col_tr (h : B.IsCol N 1 s e) (g : Γ) : B.IsCol N 1 (g • s) (tr g e) :=
  ⟨B.cols_tr g e h.mem, eig_one.2 (inv_tr (eig_one.1 h.eig) g), on_tr h.on g⟩

variable (B N) in
def Null : Submodule k B.Pt := .pi .univ (B.null N 1)

theorem null_tr (h : x ∈ Null N B) (g : Γ) : tr g x ∈ Null N B := fun r _ => by
  refine (?_ : B.null N 1 _ ≤ B.null N 1 r) (h (g⁻¹ • r) trivial)
  refine sup_le_sup (B.commonKernel_smul _ _).le (Submodule.span_mono ?_)
  rintro _ ⟨e, m, l, i, fx, rfl⟩
  rw [B.slot_smul] at fx
  exact ⟨_, B.cols_tr g e m, _, nN.conj_mem l i g, by simp [mul_smul, fx], by simp [tr, mul_smul]⟩

theorem average [CharZero k] {W : Type} [AddCommGroup W] [Module k W] (π : W →ₗ[k] B.Pt) (θ : Module.End k W) {n : ℕ} (n0 : n ≠ 0) (o : θ ^ n = 1)
    (eq : ∀ w, π (θ w) = tr g (π w)) (fx : tr g x = x) (U : Submodule k W) (st : ∀ w ∈ U, θ w ∈ U) {w} (m : w ∈ U) (h : x - π w ∈ Null N B) :
    ∃ w ∈ U, θ w = w ∧ x - π w ∈ Null N B := by
  have al : ∀ i : ℕ, (θ ^ i) w ∈ U ∧ x - π ((θ ^ i) w) ∈ Null N B := fun i => by
    induction i with
    | zero => exact ⟨m, h⟩
    | succ i ih => rw [pow_succ', Module.End.mul_apply, eq, ← fx]; exact ⟨st _ ih.1, null_tr ih.2 g⟩
  refine ⟨(n : k)⁻¹ • ∑ i ∈ .range n, (θ ^ i) w, U.smul_mem _ (sum_mem fun i _ => (al i).1), ?_, ?_⟩
  · have := DFunLike.congr_fun (mul_geom_sum θ n) w
    rw [map_smul]; congr 1; simpa [o, sub_eq_zero] using this
  · simpa [smul_sub, ← Nat.cast_smul_eq_nsmul k, -nsmul_eq_mul, n0] using (Null N B).smul_mem (n : k)⁻¹ (sum_mem (t := .range n) fun i _ => (al i).2)
end

noncomputable def lineRow₂ (L : Subgroup Γ) (s : B.S) : B.X → k := fun r => (orb L s).indicator 1 (B.slot r)

theorem inv_rowu : Inv L (lineRow₂ (k := k) L s) := fun l i r => by
  classical simp [lineRow₂, Set.indicator_apply, B.slot_smul, smul_mem_orb i]

theorem isRow_rowu : B.IsRow L 1 s (lineRow₂ L s) := ⟨fun l i r => by simp [inv_rowu l i r], fun r n => by simp [lineRow₂, n]⟩

section
variable (q : s ∈ Λ.Q)
include q
theorem unit_apply (r) : Λ.unit L s r = lineRow₂ L s r • Λ.v := by
  simp only [Lines.unit, Lines.slope, lineRow₂, Set.indicator_indicator, Set.inter_eq_right.2 (Stab.orb Λ.smul_mem q)]

theorem unit_col : B.IsCol L 1 s (Λ.unit L s) := by
  refine ⟨?_, fun l i r => by simp [unit_apply q, inv_rowu l i r], fun r n => by simp [unit_apply q, lineRow₂, n]⟩
  convert B.cols_mul ((orb L s).indicator 1) _ Λ.mem using 1
  ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [Lines.unit, Lines.slope, h]

theorem rowu_smul_unit : lineRow₂ L s • Λ.unit L s = Λ.unit L s := by
  ext r; by_cases h : B.slot r ∈ orb L s <;> simp [unit_apply q, lineRow₂, h]

theorem unit_affine (h : B.IsForm L η f) (i : Inv L x) (u : k) : f (x + u • Λ.unit L s) = f x + u * (f (x + Λ.unit L s) - f x) := by
  rw [← rowu_smul_unit q]
  by_cases sa : SameAt L s 1 η
  · obtain ⟨c, n, a, b⟩ := exists_same .one h.isChar sa
    rw [show lineRow₂ L s • Λ.unit L s = ((c ∘ B.slot)⁻¹ * lineRow₂ L s) • (c ∘ B.slot) • Λ.unit L s by
      rw [smul_smul]; congr 1; ext r; simp [mul_right_comm _ (lineRow₂ L s r), n]]
    exact h.affine _ _ _ _ i ((a _).1 isRow_rowu) ((b _).1 (unit_col q)) u
  · have m := isRow_rowu.smul_mem_directions_of_mem (T := {s}) (unit_col (L := L) q) rfl
    have : ∀ d ∈ B.dirs L 1 {s}, f (x + d) = f x := fun d m => h.null _ _ (i.add (dirs_le_pts m)) i fun r => by
      rw [Pi.add_apply, add_sub_cancel_left]
      exact mem_null_of_mem_dirs_of_not_sameAt h.isChar .one (by rintro _ rfl h; exact sa fun l a b => (h l a b).symm) m r
    rw [this _ m, this _ (Submodule.smul_mem _ u m)]; ring

theorem line_eq {M : Type} [AddCommGroup M] [Module k M] {u : B.X → M} (i : Inv L u) (on : B.VanishesOutsideSlots (orb L s) u) :
    ∃ r₀, B.slot r₀ ∈ Λ.Q ∧ ∀ r, u r = lineRow₂ L s r • u r₀ := by
  obtain ⟨r₀, rfl⟩ := B.slot_surj s
  refine ⟨r₀, q, fun r => ?_⟩
  by_cases h : B.slot r ∈ orb L (B.slot r₀)
  · obtain ⟨l, m, e⟩ := id h
    obtain rfl := Λ.row (l • r₀) r (B.slot_smul _ _ ▸ Λ.smul_mem l _ q) (B.slot_smul _ _ ▸ e)
    simp [lineRow₂, h, i l m]
  · simp [lineRow₂, h, on r h]

theorem row_line (h : B.IsRow L 1 s φ) : ∃ c : k, φ = c • lineRow₂ L s :=
  let ⟨r₀, _, e⟩ := line_eq q (by simpa [Eig, Inv] using h.eig) h.on
  ⟨φ r₀, funext fun r => (e r).trans (mul_comm _ _)⟩

theorem col_line (h : B.IsCol L 1 s e) : ∃ c : k, e = c • Λ.unit L s := by
  obtain ⟨r₀, m, eq⟩ := line_eq q (by simpa [Eig, Inv] using h.eig) h.on
  obtain ⟨c, hc⟩ := Λ.col e h.mem r₀ m
  exact ⟨c, funext fun r => by rw [eq, hc, Pi.smul_apply, unit_apply q, smul_comm]⟩
end

variable (Λ N ι) in
structure Index where
  π : B.S → ι
  ℓ : ι → B.S
  ρ : Γ →* Equiv.Perm ι
  mem : ∀ q, ℓ q ∈ Λ.Q
  iff : ∀ s ∈ Λ.Q, ∀ q, s ∈ orb N (ℓ q) ↔ π s = q
  smul : ∀ g, ∀ s ∈ Λ.Q, π (g • s) = ρ g (π s)

variable (N) in
theorem exists_index [N.Normal] [N.FiniteIndex] (q : s ∈ Λ.Q) : ∃ n, Nonempty (Index (Fin n) N Λ) := by
  obtain ⟨n, ℓ, mem, inj, su⟩ := B.exists_slot_reps N Λ.Q
  have := (su s q).nonempty
  choose! π h using su
  have iff : ∀ s ∈ Λ.Q, ∀ q, s ∈ orb N (ℓ q) ↔ π s = q := fun s m q => ⟨fun o => inj _ _ (orb_subset o (orb_symm (h s m))), fun e => e ▸ h s m⟩
  have sm : ∀ g : Γ, ∀ s ∈ Λ.Q, π (g • s) = π (g • ℓ (π s)) := fun g s m =>
    (iff _ (Λ.smul_mem g s m) _).1 (orb_subset (h _ (Λ.smul_mem _ _ (mem _))) (orb_smul g (h s m)))
  let _ : MulAction Γ (Fin n) :=
    { smul := fun g q => π (g • ℓ q)
      one_smul := fun q => (congrArg π (one_smul _ _)).trans ((iff _ (mem q) q).1 mem_orb_self)
      mul_smul := fun a b q => (congrArg π (mul_smul _ _ _)).trans (sm a _ (Λ.smul_mem _ _ (mem _))) }
  exact ⟨n, ⟨π, ℓ, MulAction.toPermHom _ _, mem, iff, sm⟩⟩

namespace Index
variable (I : Index ι N Λ)

@[simp] theorem πℓ (q) : I.π (I.ℓ q) = q := (I.iff _ (I.mem q) q).1 mem_orb_self

theorem ρ_eq {q q'} : I.ρ g q = q' ↔ g • I.ℓ q ∈ orb N (I.ℓ q') := by
  rw [I.iff _ (Λ.smul_mem _ _ (I.mem q)), I.smul _ _ (I.mem q), πℓ]

theorem ρ_one (i : g ∈ N) : I.ρ g = 1 := Equiv.ext fun _ => I.ρ_eq.2 ⟨g, i, rfl⟩

noncomputable def sl : (ι → k) →ₗ[k] B.Pt where
  toFun t := Λ.slope (t ∘ I.π)
  map_add' _ _ := by ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [Lines.slope, h, add_smul]
  map_smul' _ _ := by ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [Lines.slope, h, mul_smul]

theorem sl_tr (g : Γ) (t : ι → k) : I.sl (t ∘ I.ρ g) = tr g⁻¹ (I.sl t) := by
  ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [sl, Lines.slope, tr, h, B.slot_smul, Stab.iff Λ.smul_mem g, I.smul]

theorem inv (t) : Inv N (I.sl t) := fun g i r => by simpa [I.ρ_one i, tr] using (congrFun (I.sl_tr g t) r).symm

variable [Fintype ι] [DecidableEq ι]

open Classical in
noncomputable def fib (L : Subgroup Γ) (q : ι) : Finset ι := {q' | ∃ l ∈ L, I.ρ l q = q'}

theorem mem_fib {q q'} : q' ∈ I.fib L q ↔ ∃ l ∈ L, I.ρ l q = q' := by simp [fib]
theorem self_fib {q} : q ∈ I.fib L q := I.mem_fib.2 ⟨1, one_mem _, by simp⟩

theorem fib_fix (i : g ∈ L) (q) : (ind (I.fib L q) : ι → k) ∘ I.ρ g = ind (I.fib L q) := funext fun q' => if_congr (by
  simp only [mem_fib]
  exact ⟨fun ⟨l, m, e⟩ => ⟨_, mul_mem (inv_mem i) m, by simp [e]⟩, fun ⟨l, m, e⟩ => ⟨_, mul_mem i m, by simp [e]⟩⟩) rfl rfl

theorem sl_fib (le : N ≤ L) (q) : I.sl (ind (I.fib L q)) = Λ.unit L (I.ℓ q) := by
  classical
  have : ∀ s ∈ Λ.Q, I.π s ∈ I.fib L q ↔ s ∈ orb L (I.ℓ q) := fun s m => I.mem_fib.trans
    ⟨fun ⟨l, i, e⟩ => orb_subset (orb_symm ((smul_mem_orb i).1 (orb_mono le (I.ρ_eq.1 e)))) (orb_mono le ((I.iff s m _).2 rfl)),
      fun ⟨l, i, e⟩ => ⟨l, i, by rw [← e, I.smul _ _ (I.mem q), πℓ]⟩⟩
  ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [sl, Lines.unit, Lines.slope, h, ind, this, Set.indicator_apply]

theorem sl_single (q) : I.sl (Pi.single q 1) = Λ.unit N (I.ℓ q) := by
  classical
  ext r; by_cases h : B.slot r ∈ Λ.Q <;> simp [sl, Lines.unit, Lines.slope, h, I.iff, Set.indicator_apply, Pi.single_apply]

theorem card_fib [N.FiniteIndex] (q) : (I.fib L q).card ≤ (N ⊔ L ⊓ MulAction.stabilizer Γ (I.ℓ q)).relIndex L := by
  let _ := MulAction.compHom ι I.ρ
  have := Subgroup.finiteIndex_of_le (le_sup_left : N ≤ N ⊔ L ⊓ MulAction.stabilizer Γ (I.ℓ q))
  have le : N ⊔ L ⊓ MulAction.stabilizer Γ (I.ℓ q) ≤ MulAction.stabilizer Γ q :=
    sup_le (fun g i => I.ρ_eq.2 ⟨g, i, rfl⟩) fun g i => I.ρ_eq.2 ⟨1, one_mem _, (one_smul _ _).trans (Eq.symm i.2)⟩
  rw [← Set.ncard_coe_finset, show (I.fib L q : Set ι) = MulAction.orbit L q from
    Set.ext fun _ => I.mem_fib.trans ⟨fun ⟨l, i, e⟩ => ⟨⟨l, i⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩, ← MulAction.index_stabilizer]
  exact Subgroup.index_antitone fun _ i => le i

theorem exists_sl [N.FiniteIndex] (i : Inv N x) (on : B.VanishesOutsideSlots Λ.Q x) : ∃ t, x - I.sl t ∈ Null N B := by
  obtain ⟨d, m, h⟩ := exists_mem_dirs_sub_mem_null (χ := 1) .one i on
  obtain ⟨t, rfl⟩ := dirs_induction_row_smul_col (P := (· ∈ LinearMap.range I.sl)) m (zero_mem _) (fun _ _ _ _ => add_mem) fun s q φ e ha hb => by
    have o := (I.iff s q _).2 rfl
    obtain ⟨a, rfl⟩ := row_line (I.mem _) (ha.of_mem o)
    obtain ⟨b, rfl⟩ := col_line (I.mem _) (hb.of_mem o)
    exact ⟨a • b • Pi.single (I.π s) 1, by rw [map_smul, map_smul, sl_single, smul_assoc, ← smul_comm b (lineRow₂ _ _), rowu_smul_unit (I.mem _)]⟩
  exact ⟨t, fun r _ => h r⟩

variable {σ m n : Type} [Fintype σ] [DecidableEq σ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (C : Coords B N 1 σ m n)

noncomputable def both : Coords B N 1 (σ ⊕ ι) (m ⊕ ι) (n ⊕ ι) where
  slot := Sum.elim C.slot I.ℓ
  r := Sum.map C.r id
  c := Sum.map C.c id
  φ := Sum.elim C.φ fun q => lineRow₂ N (I.ℓ q)
  e := Sum.elim C.e fun q => Λ.unit N (I.ℓ q)
  isRow := by rintro (i | q); exacts [C.isRow i, isRow_rowu]
  isCol := by rintro (i | q); exacts [C.isCol i, unit_col (I.mem q)]

theorem both_pt (w t) : (I.both C).pt (fromBlocks w 0 0 (diagonal t)) = C.pt w + I.sl t := by
  conv_rhs => rw [pi_eq_sum_univ' t]
  simp [Coords.pt, both, diagonal_apply, rowu_smul_unit (I.mem _), sl_single]

theorem both_blk {W : Matrix (m ⊕ ι) (n ⊕ ι) k} : Blk (I.both C).r (I.both C).c W ↔ ∃ w t, Blk C.r C.c w ∧ W = fromBlocks w 0 0 (diagonal t) := by
  refine ⟨fun h => ⟨W.toBlocks₁₁, fun q => W (.inr q) (.inr q), fun i j n => h _ _ (by simpa [both]), ?_⟩, ?_⟩
  · ext (i | i) (j | j)
    exacts [rfl, h _ _ nofun, h _ _ nofun, (eq_or_ne i j).elim (fun e => by simp [e]) fun n => by simpa [n] using h (.inr i) (.inr j) (by simpa [both])]
  · rintro ⟨w, t, h, rfl⟩ (i | i) (j | j) n
    exacts [h i j (by simpa [both] using n), rfl, rfl, diagonal_apply_ne _ (by simpa [both] using n)]

variable {C} in
theorem both_basis (h : C.IsBasis (T \ Λ.Q)) (sub : Λ.Q ⊆ T) (v : Λ.v ≠ 0) : (I.both C).IsBasis T := by
  have no : ∀ q a, I.ℓ q ∉ orb N (C.slot a) := fun q a o => (h.mem a).2 (Stab.orb Λ.smul_mem (I.mem q) (orb_symm o))
  have li : ∀ {M m : Type} [AddCommGroup M] [Module k M] [Fintype m] {u : m → B.X → M} {u' : ι → B.X → M} {r : m → σ} {v : M}, LinearIndependent k u →
      (∀ i, B.VanishesOutsideSlots (orb N (C.slot (r i))) (u i)) → v ≠ 0 → (∀ q r, u' q r = lineRow₂ N (I.ℓ q) r • v) → LinearIndependent k (Sum.elim u u') := by
    intro M m _ _ _ u u' _ v li on ne eq
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro c z
    have : ∀ q, c (.inr q) = 0 := fun q => by
      obtain ⟨r, e⟩ := B.slot_surj (I.ℓ q)
      classical simpa [fun i => on i r (e ▸ no _ _), eq, lineRow₂, e, Set.indicator_apply, I.iff _ (I.mem q), ne] using congrFun z r
    exact Sum.forall.2 ⟨li _ (by simpa [this] using z), this⟩
  refine ⟨Sum.forall.2 ⟨fun a => (h.mem a).1, fun q => sub (I.mem q)⟩, ?_, fun s i => ?_,
    li h.indφ (fun i => (C.isRow i).on) one_ne_zero fun _ _ => (mul_one _).symm, li h.linearIndependent₂ (fun i => (C.isCol i).on) v fun q => unit_apply (I.mem q), ?_, ?_⟩
  · rintro (a | a) (b | b) o
    exacts [congrArg _ (h.inj a b o), (no _ _ (orb_symm o)).elim, (no _ _ o).elim, by simpa using (I.iff _ (I.mem a) b).1 o]
  · exact Sum.exists.2 ((em' (s ∈ Λ.Q)).imp (fun n => h.surj s ⟨i, n⟩) fun q => ⟨_, (I.iff s q _).2 rfl⟩)
  · rintro (a | q) φ hφ
    · obtain ⟨u, z, rfl⟩ := h.spanφ a φ hφ
      exact ⟨Sum.elim u 0, by simpa [both] using z, by simp [both]⟩
    · obtain ⟨c, rfl⟩ := row_line (I.mem q) hφ
      exact ⟨Sum.elim 0 (Pi.single q c), by simp +contextual [both], by simp [both]⟩
  · rintro (a | q) e he
    · obtain ⟨u, z, rfl⟩ := h.span_e a e he
      exact ⟨Sum.elim u 0, by simpa [both] using z, by simp [both]⟩
    · obtain ⟨c, rfl⟩ := col_line (I.mem q) he
      exact ⟨Sum.elim 0 (Pi.single q c), by simp +contextual [both], by simp [both]⟩

end Index

variable {σ m n : Type} [Fintype σ] [DecidableEq σ] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {C : Coords B N 1 σ m n} [N.Normal]

theorem sum_vecMul {M : Type} [AddCommGroup M] [Module k M] (a : m → k) (R : Matrix m n k) (u : n → M) :
    ∑ j, (a ᵥ* R) j • u j = ∑ i, a i • ∑ j, R i j • u j := by
  simp only [vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem pow_index {M : Type} [AddCommGroup M] [Module k M] {u : m → B.X → M} (li : LinearIndependent k u) (i : ∀ i, Inv N (u i)) {R : Matrix m m k}
    (h : ∀ i, tr g (u i) = ∑ j, R i j • u j) : R ^ N.index = 1 := by
  have : ∀ (n : ℕ) i, tr (g ^ n) (u i) = ∑ j, (R ^ n) i j • u j := fun n => by
    induction n with
    | zero => simp [one_apply]
    | succ n ih =>
      intro i
      rw [pow_succ, tr_mul, h, pow_succ']
      refine .trans ?_ (sum_vecMul (R i) (R ^ n) u).symm
      simp only [← ih]; ext; simp [tr]
  ext a b
  exact Fintype.linearIndependent_iffₛ.1 li _ ((1 : Matrix m m k) a) (by rw [← this, (i a).tr_eq (N.pow_index_mem g)]; simp [one_apply]) b

theorem exists_matrices (h : C.IsBasis T) (st : Stab T) (g : Γ) : ∃ (P : Matrix m m k) (Q : Matrix n n k), P ^ N.index = 1 ∧ Q ^ N.index = 1 ∧
    (∀ w : Matrix m n k, Blk C.r C.c w → Blk C.r C.c (P * w * Q)) ∧ ∀ w : Matrix m n k, C.pt (P * w * Q) = tr g (C.pt w) := by
  choose τ o using fun a => h.surj _ (st g _ (h.mem a))
  choose P zP eP using fun i => h.spanφ _ _ ((row_tr (C.isRow i) g).of_mem (o _))
  choose Q zQ eQ using fun i => h.span_e _ _ ((col_tr (C.isCol i) g).of_mem (o _))
  refine ⟨(of P)ᵀ, of Q, by rw [← transpose_pow, pow_index (R := of P) h.indφ (fun i => row_inv (C.isRow i)) eP, transpose_one],
    pow_index h.linearIndependent₂ (fun i => eig_one.1 (C.isCol i).eig) eQ, fun w b i j ne => ?_, fun w => funext fun r => ?_⟩
  · simp only [mul_apply, Finset.sum_mul, transpose_apply, of_apply]
    refine Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun i' _ => ?_
    by_contra z
    simp only [mul_eq_zero, not_or] at z
    exact ne (by rw [not_imp_comm.1 (zP i' i) z.1.1, not_imp_comm.1 (zQ j' j) z.2, not_imp_comm.1 (b i' j') z.1.2])
  · have pt : ∀ w r, C.pt w r = ∑ j, ((C.φ · r) ᵥ* w) j • C.e j r := fun w r => by
      rw [sum_vecMul]; simp only [C.pt_rows, Finset.sum_apply, Pi.smul_apply', Pi.smul_apply]
    rw [tr, pt, pt, ← vecMul_vecMul, sum_vecMul, ← vecMul_vecMul, vecMul_transpose,
      show of P *ᵥ (C.φ · r) = (C.φ · (g⁻¹ • r)) from funext fun i => by simpa [tr, mulVec, dotProduct] using (congrFun (eP i) r).symm]
    exact Fintype.sum_congr _ _ fun j => congrArg _ (by simpa [tr] using (congrFun (eQ j) r).symm)

end ArtinSoluble.L.Purity₂.PurityWithLines
