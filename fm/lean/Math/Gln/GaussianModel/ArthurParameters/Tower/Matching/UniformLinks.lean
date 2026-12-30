import Gln.GaussianModel.Ramanujan.Averaging.LinkedCubes.Main

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Function Filter Topology Pigeon Average Link

variable {I : Type*} {Ω : I → Type} [∀ ω, MeasurableSpace (Ω ω)] {𝒞 : ∀ ω, Colours (Ω ω)} {Γ : Type} [Group Γ] [∀ ω, MulAction Γ (Ω ω)]
  [∀ ω, (𝒞 ω).Invariant Γ]

variable (𝒞 Γ) in
def Uniform : Prop := ∀ G : Finset Γ, ∀ ε > 0, ∃ D, ∀ ω 𝔅, ∀ ε' > 0, ∃ (ι : Type) (_ : Fintype ι) (c : ι → 𝒞 ω), (𝒞 ω).IsCells c G ε D 𝔅 ε'

namespace Uniform

variable (uniform : Uniform 𝒞 Γ) {p : ℕ} (F : Fld p) [IsHard F.L]
include uniform

theorem pigeonhole {V X : Type} [Fintype V] [Fintype X] (s t : X → V) (γ : X → Γ) (c : ℝ) {η : ℝ} (pos : 0 < η) :
    ∃ R : ℕ, ∀ {ω : I} {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ {A : Type} [Fintype A], R ≤ Fintype.card A →
    ∀ (E : V → A → Coloured (𝒞 ω) C) (f : ∀ x a, (E (s x) a).obj ⟶ (E (t x) a).obj), (∀ v a B, rank ((E v a).e B) ≤ c * (𝒞 ω).mass B) →
    (∀ x a, (E (s x) a).IsMap (γ x) (E (t x) a) (f x a)) →
    ∃ (D : LenCat K) (M N : Mean A C D) (φ : _), D.Over F ∧ M.Disjoint N ∧ M.error N s t (fun v a => (E v a).obj) f φ ≤ η ∧
      ∀ v B, (M.map fun a => (E v a).e B) ≫ φ v = φ v ≫ N.map fun a => (E v a).e B := by
  classical
  obtain ⟨k, hard⟩ := IsHard.out (L := F.L)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (half_pos pos) ((2 * Fintype.card V + 4 * Fintype.card X) * |c|)
  obtain ⟨d, cells⟩ := uniform (Finset.univ.image γ ∪ Finset.univ.image fun x => (γ x)⁻¹) ε ε0
  obtain ⟨R, h⟩ := related k (Fintype.card X * d) (∑ _ : V, |c|) (half_pos pos)
  refine ⟨R, fun {ω K _ C} o A _ big E f dense maps => ?_⟩
  replace dense (v a B) : rank ((E v a).e B) ≤ |c| * (𝒞 ω).mass B := (dense v a B).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by simp))
  let e (v B) : (fun a => (E v a).obj) ⟶ fun a => (E v a).obj := fun a => (E v a).e B
  have rules (v) : SetRules (e v) := ⟨funext fun a => (E v a).rules.top, fun _ _ => funext fun a => (E v a).rules.inf .., fun d => funext fun a => (E v a).rules.sup d⟩
  have stage (n : Finset (𝒞 ω) × ℕ) : ∃ (P : Means F A C 1) (φ : _), err P.Φ s t (fun v a => (E v a).obj) f φ ≤ η ∧
      ∀ v, ∀ B ∈ n.1, rank (defect P.Φ (e v B) (φ v) (φ v)) ≤ 2 * (|c| * (1 / (n.2 + 1))) := by
    obtain ⟨ι, _, cell, is⟩ := cells ω n.1 (1 / (n.2 + 1)) (by positivity)
    have q (v) := ((rules v).pieces is.disjoint).some
    obtain ⟨ds, dt⟩ := degree_blocks (s := s) (t := t) (γ := γ) is (by simp)
    refine (of_cells is (f := f) rules (abs_nonneg c) dense (fun x B => funext (maps x · B)) q (h hard o big ds dt _ _ (fun v => |c| * (𝒞 ω).mass (cell v.2))
      (fun ⟨v, j⟩ a => le_of_eq_of_le ?_ (dense v a _)) ?_)).imp fun P => .imp fun φ => .imp_left fun l => by linarith
    · have := epi_of_epi_fac (congrFun ((q v).ir j) a); have := mono_of_mono_fac (congrFun ((q v).ir j) a)
      exact (rank_eq_len ((q v).r j a) ((q v).i j a) (congrFun ((q v).ri j) a)).symm
    · simp only [Fintype.sum_prod_type]; gcongr
      rw [← Finset.mul_sum, ← Colours.mass_sum (is.disjoint.set_pairwise _)]; exact mul_le_of_le_one_right (abs_nonneg c) (by simp)
  choose P φ l near using stage
  obtain ⟨Q, lim, iso, comm⟩ := Means.exists_limit (.of (atTop ×ˢ atTop)) P
  obtain ⟨M, N, m, dis, iso', comm'⟩ := Q.exists_means
  refine ⟨Q.D, M, N, fun v => m (lim (φ · v)), Q.isOver, dis, ?_, fun v B => ?_⟩
  · simp only [Mean.error, iso', comm']
    exact le_of_tendsto' ((tendsto_finsetSum _ fun v _ => iso ..).add (tendsto_finsetSum _ fun x _ => comm ..)) l
  · rw [← sub_eq_zero, ← RamanujanBound.rank_eq_zero_iff, comm']
    refine tendsto_nhds_unique (comm ..) (.mono_left (squeeze_zero' (by simp) ((tendsto_fst.eventually (eventually_ge_atTop {B})).mono
      fun n l => near n v B (l (by simp))) ?_) (Ultrafilter.of_le _))
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd).const_mul |c|).const_mul 2

theorem exists_matching (B : Type) [Fintype B] (S : Shape Γ) {ε : ℝ} (pos : 0 < ε) : ∃ R : ℕ, ∀ {ω : I} {K : Type} [Field K] {C : LenCat K},
    C.Over F → ∀ {A : Type} [Fintype A], R ≤ Fintype.card A → ∀ (Z : A → Diagram (𝒞 ω) C S) (P : ∀ a v, B → (((Z a).E v).obj ⟶ ((Z a).E v).obj)),
    (∀ a v, Splits _ (P a v)) → ∃ (D : LenCat K) (M : Bool → Avg A C D) (φ : _), D.Over F ∧ (∀ a, (M true).w a = 0 ∨ (M false).w a = 0) ∧
      Link.Matches ((M true).diagram Z) ((M false).diagram Z) φ ε ∧
      (∀ v B, ((M true).map fun a => ((Z a).E v).e B) ≫ φ v = φ v ≫ (M false).map fun a => ((Z a).E v).e B) ∧
      ∀ v b, (M true).map (P · v b) ≫ φ v = φ v ≫ (M false).map (P · v b) := by
  have := Fintype.ofFinite S.V
  have := Fintype.ofFinite S.X
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (1 + S.Δ.card + 2 * Fintype.card B)
  have nonneg : 0 ≤ S.Δ.card * δ := by positivity
  obtain ⟨R, h⟩ := pigeonhole uniform F (X := S.X × S.Δ ⊕ S.V × B) (Sum.elim (S.src ·.1) (·.1)) (Sum.elim (S.tgt ·.1) (·.1))
    (Sum.elim (·.2.1) fun _ => 1) S.c pos
  refine ⟨R, fun {ω K} _ C ov A _ big Z P split => ?_⟩
  choose g hg e using fun a => (Z a).isLocal
  obtain ⟨D, M, N, φ, ov, disj, err, col⟩ := h ov big (fun v a => (Z a).E v) (Sum.rec (fun x a => g a x.1 x.2) fun x a => P a x.1 x.2)
    (fun v a => (Z a).dense v) (Sum.rec (fun x a => hg a x.1 x.2) fun x a => Coloured.Hom.isMap ⟨_, (split a x.1).comm x.2⟩)
  have iso (v) : isoError (φ v) ≤ δ := le_trans (le_add_of_le_of_nonneg
    (Finset.single_le_sum (fun v _ => isoError_nonneg (φ v)) (Finset.mem_univ v)) (Finset.sum_nonneg fun _ _ => rank_nonneg _)) err
  have arrow := (le_add_of_nonneg_left (Finset.sum_nonneg fun v _ => isoError_nonneg (φ v))).trans err
  replace arrow (x) := ge_trans arrow (Finset.single_le_sum (fun _ _ => rank_nonneg _) (Finset.mem_univ x))
  have splits (M : Avg A C D) (v) : Splits ((M.diagram Z).E v) fun b => M.map (P · v b) :=
    ⟨by simp only [← M.map_sum, (split _ v).sum, M.map_id], fun b => by simp only [← M.map_comp, (split _ v).idem],
      fun a b n => by simp only [← M.map_comp, (split _ v).orth a b n, M.map_zero], fun b B => M.comm fun a => (split a v).comm b B⟩
  choose ψ near col' keep using fun v => (splits (.ofMean M) v).correct (splits (.ofMean N) v) (φ v) (col v) fun b => arrow (.inr (v, b))
  refine ⟨D, fun σ => cond σ (.ofMean M) (.ofMean N), ψ, ov, disj, ⟨fun v => ?_, fun x => ?_⟩, col', keep⟩
  · exact (isoError_le_add_rank (ψ v) (φ v)).trans (by linarith [iso v, near v])
  have key {U V U' V' : D} (f : U ⟶ V) (f' : U' ⟶ V') {a a' : U ⟶ U'} {b b' : V ⟶ V'} (ha : rank (a - a') ≤ Fintype.card B * δ)
      (hb : rank (b - b') ≤ Fintype.card B * δ) (h : rank (f ≫ b' - a' ≫ f') ≤ S.Δ.card * δ) : rank (f ≫ b - a ≫ f') ≤ ε := by
    rw [show f ≫ b - a ≫ f' = f ≫ b' - a' ≫ f' + (f ≫ (b - b') - (a - a') ≫ f') by simp; abel]
    grw [rank_add_le, h, rank_sub_le, rank_comp_le_right, rank_comp_le_left]
    linarith
  refine key ((Avg.ofMean M).map fun a => (Z a).f x) ((Avg.ofMean N).map fun a => (Z a).f x) (near _) (near _) ?_
  rw [funext (e · x), Avg.map_sum, Avg.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_sub_distrib]
  exact (rank_sum_le _ _).trans ((Finset.sum_le_sum fun γ m => arrow (.inl (x, ⟨γ, m⟩))).trans (by simp))

theorem exists_step (B : Type) [Fintype B] (S : Shape Γ) (s : ℕ) {η : ℝ} (pos : 0 < η) : ∃ R : ℕ, ∀ {ω : I} {K : Type} [Field K] {C D : LenCat K}
    {n : ℕ} {Z : (Fin s → Fin n) → Diagram (𝒞 ω) C S} {ε : Fin s → ℝ} {k : Fin s} {Y : Type} [Fintype Y], ε k = η → D.Over F → R ≤ Fintype.card Y →
    ∀ (Q : Y → Cube D k ε Z) (β : (Fin s → Fin n) → B) (t : B → Fin s → Fin n), (∀ y c a, ((Q y).F c).w a ≠ 0 → ∀ i ≠ k, t (β a) i = a i) →
    ∃ (E : LenCat K) (M : Bool → Avg Y D E) (P : Cube E (k + 1) ε Z), E.Over F ∧ (∀ y, (M true).w y = 0 ∨ (M false).w y = 0) ∧
      ∀ c, P.F c = (M (c k)).bind fun y => (Q y).F (update c k true) := by
  classical
  obtain ⟨R, h⟩ := exists_matching uniform F B (S.cube s) pos
  refine ⟨R, ?_⟩
  rintro ω K _ C D n Z ε k Y _ rfl ov big Q β t fix
  obtain ⟨E, M, ψ, ov, disj, near, col, keep⟩ := h ov big (fun y => (Q y).diagram) _ fun y v => ((Q y).F v.1).splits Z β v.2
  refine (Cube.exists_glue (fun σ => .mean (M σ) Q) (fun c v => ψ (c, v)) (fun c v => col (c, v)) (fun c g hg v => ?_)
    (fun c => ⟨fun v => near.iso (c, v), fun x => near.arrow (.inl (c, x))⟩) fun c d v => near.arrow (.inr (c, d, v))).elim
    fun P e => ⟨E, M, P, ov, disj, e⟩
  have e (σ) : ((Cube.mean (M σ) Q).F c).act Z g v =
      ∑ b, g (t b) • (M σ).map fun y => ((Q y).F c).act Z (fun a => if β a = b then 1 else 0) v := by
    simp only [← Avg.map_smul, ← Avg.map_sum]
    refine (M σ).map_congr fun y _ => Avg.map_congr _ fun a w => ?_
    have : g (t (β a)) = g a := by rw [← hg _ (a k), update_eq_iff.2 ⟨rfl, fix y c a w⟩]
    simp [this]
  rw [e, e, Preadditive.sum_comp, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Linear.smul_comp, Linear.comp_smul]; exact congrArg _ (keep (c, v) b)

theorem exists_line (S : Shape Γ) (s m : ℕ) {η : ℝ} (pos : 0 < η) : ∃ r : ℕ, ∀ {ω : I} {K : Type} [Field K] {C D : LenCat K} {n : ℕ}
    {Z : (Fin s → Fin n) → Diagram (𝒞 ω) C S} {ε : Fin s → ℝ} {R : Fin s → ℕ} {k : Fin s}, ε k = η → R k = r → R k ≤ n → (∀ l < k, R l ≤ m) → D.Over F →
    (∀ t, HasCube D k ε R Z t) → ∀ t, ∃ E : LenCat K, E.Over F ∧ HasCube E (k + 1) ε R Z t ∧ ∀ k t, HasCube D k ε R Z t → HasCube E k ε R Z t := by
  classical
  obtain ⟨r, step⟩ := exists_step uniform F (Fin s → Fin (m + 1)) S s pos
  refine ⟨Fintype.card (Fin s → Fin m → Bool) * r, fun {ω K} _ C D n Z ε R k εk Rk le bdd ov h t => ?_⟩
  choose χ Q h using fun x : Fin (R k) => h (update t k (x.castLE le))
  obtain ⟨τ, many⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (fun x i (y : Fin m) => χ x i y) (n := r) (by rw [← Rk, Fintype.card_fin])
  obtain ⟨E, M, P, ov, disj, e⟩ := step (Y := {x // (fun i (y : Fin m) => χ x i y) = τ}) εk ov (by rwa [Fintype.card_subtype]) (Q ·.1)
    (fun a i => ⟨min (a i) m, by omega⟩) (fun b i => if z : i < k ∧ b i < n then ⟨b i, z.2⟩ else t i) fun y c a w i z => by
      obtain l | l := z.lt_or_gt
      · simp [l, ((h y c a w i).1 l).1.le.trans (bdd i l)]
      · simp [l.not_gt, (h y c a w i).2 l.le, z]
  refine ⟨E, ov, ⟨fun i x => if i = k then decide (∃ y, (M true).w y ≠ 0 ∧ y.1.1 = x) else if z : x < m then τ i ⟨x, z⟩ else false, P,
    fun c a w i => ?_⟩, fun _ _ => .map (M true)⟩
  obtain ⟨y, wy, w⟩ := Avg.support_bind (e c ▸ w)
  obtain ⟨early, late⟩ := h y _ a w i
  refine ⟨fun l => ?_, fun l => (late (by omega)).trans (update_of_ne (by omega) ..)⟩
  obtain rfl | l := (show i ≤ k from Nat.le_of_lt_succ l).eq_or_lt
  · simp only [late le_rfl, update_self, Fin.val_castLE, Fin.is_lt, ite_true, true_and, Fin.val_inj, Subtype.coe_inj, exists_eq_right]
    cases z : c i <;> rw [z] at wy
    exacts [decide_eq_false (not_not.2 ((disj y).resolve_right wy)), decide_eq_true wy]
  · obtain ⟨b, sign⟩ := early l
    exact ⟨b, by simpa [l.ne, b.trans_le (bdd i l), ← congrFun₂ y.2] using sign⟩

theorem exists_cube (S : Shape Γ) {s : ℕ} (η : Fin s → (Fin s → ℕ) → ℝ) (pos : ∀ i R, 0 < η i R) (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ (R : Fin s → ℕ) (n : ℕ), ∀ (ω : I) {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ Z : (Fin s → Fin n) → Diagram (𝒞 ω) C S,
    ∃ (D : LenCat K) (Q : Cube D s (η · R) Z) (A : Fin s → Bool → Finset (Fin n)), D.Over F ∧ (∀ i, Disjoint (A i true) (A i false)) ∧
      (∀ i σ, (A i σ).card ≤ R i) ∧ ∀ c a, (Q.F c).w a ≠ 0 → ∀ i, a i ∈ A i (c i) := by
  choose r line using fun m (η : {x : ℝ // 0 < x}) => exists_line uniform F S s m η.2
  obtain ⟨R, hR⟩ := exists_in_turn (fun i R => r ((Finset.Iio i).sup R) ⟨η i R, pos i R⟩) fun i R R' h =>
    congrArg₂ r (Finset.sup_congr rfl fun l m => h l (Finset.mem_Iio.1 m)) (Subtype.ext (dep i R R' h))
  obtain ⟨n, le⟩ := Finite.exists_le R
  refine ⟨R, n + 1, fun ω {K} _ C ov Z => ?_⟩
  have all (k) (l : k ≤ s) : ∃ D : LenCat K, D.Over F ∧ ∀ t, HasCube D k (η · R) R Z t := by
    induction k with
    | zero => exact ⟨C, ov, fun t => ⟨default, .point t, fun c a w i => by simp [show a = t by simpa [Cube.point, Avg.dirac] using w]⟩⟩
    | succ k ih =>
      suffices ∀ T : Finset _, ∃ D : LenCat K, D.Over F ∧ (∀ t, HasCube D k (η · R) R Z t) ∧ ∀ t ∈ T, HasCube D (k + 1) (η · R) R Z t from
        (this .univ).imp fun D h => ⟨h.1, fun t => h.2.2 t (Finset.mem_univ t)⟩
      intro T
      induction T using Finset.induction with
      | empty => exact (ih (by omega)).imp fun D h => ⟨h.1, h.2, by simp⟩
      | insert t T _ ih =>
        obtain ⟨D, ov, old, new⟩ := ih
        obtain ⟨E, ov, h, map⟩ := line _ _ (ε := (η · R)) (k := ⟨k, l⟩) (by rfl) (hR ⟨k, l⟩) ((le _).trans n.le_succ)
          (fun _ m => Finset.le_sup (Finset.mem_Iio.2 m)) ov old t
        exact ⟨E, ov, fun t => map _ t (old t), (Finset.forall_mem_insert ..).2 ⟨h, fun t m => map _ t (new t m)⟩⟩
  obtain ⟨D, ov, h⟩ := all s le_rfl
  obtain ⟨χ, Q, h⟩ := h 0
  refine ⟨D, Q, fun i σ => {x | x < R i ∧ χ i x = σ}, ov, fun i => by simp +contextual [Finset.disjoint_left], fun i σ => ?_,
    fun c a w i => by simpa using (h c a w i).1 i.2⟩
  exact (Finset.card_le_card_of_injOn (t := .range (R i)) Fin.val (fun x => by simp +contextual) Fin.val_injective.injOn).trans (by simp)

theorem exists_linked {s : ℕ} (S N : Type) [Finite S] [Finite N] (Δ : Finset Γ) (c : ℝ) (η : Fin s → (Fin s → ℕ) → ℝ)
    (pos : ∀ i R, 0 < η i R) (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ (R : Fin s → ℕ) (n : ℕ), ∀ (ω : I) {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ (J : (Fin s → Fin n) → Coloured (𝒞 ω) C)
      (M : S → (Fin s → Fin n) → C) (j : ∀ b a, Fin s → N → (M b a ⟶ (J a).obj)), (∀ a, (J a).density ≤ c) →
      (∀ b a, Defined Δ c (J a) fun x : Fin s × N => j b a x.1 x.2) → (∀ b a i {T : C} (f : T ⟶ M b a), (∀ x, f ≫ j b a i x = 0) → f = 0) →
      ∃ (D : LenCat K) (L : Linked J R D), D.Over F ∧
        ∀ b i, Accurate (fun c i x => (L.mean c).map fun a => j b a i x) L.φ i (η i R) := by
  classical
  have := Fintype.ofFinite N
  let shape : Shape Γ := {
    V := Option (S ⊕ S), X := S ⊕ S × Fin s × N, Δ := insert 1 Δ, one := by simp, c
    src := Sum.elim (fun b => some (.inl b)) fun x => some (.inl x.1), tgt := Sum.elim (fun b => some (.inr b)) fun _ => none }
  obtain ⟨B, pB, hB⟩ : ∃ B : ℝ, 0 < B ∧
    Fintype.card (Corner s × N) + Fintype.card (Corner s) + 2 * Fintype.card (Fin s × Corner s × Corner s × N) = B := ⟨_, by positivity, rfl⟩
  obtain ⟨R, n, h⟩ := exists_cube uniform F shape (fun i R => η i R / B / (3 + Fintype.card (Fin s × N))) (fun i R => by have := pos i R; positivity)
    fun i R R' h => by rw [dep i R R' h]
  refine ⟨R, n, fun ω {K} _ C ov J M j dJ defined inj => ?_⟩
  choose U V d q dU dV ld epi r lr w using defined
  obtain ⟨D, Q, A, ov, disj, card, mem⟩ := h ω ov fun a => {
    E := fun v => v.elim (J a) (Sum.elim (U · a) (V · a))
    f := Sum.rec (d · a) fun x => r x.1 a x.2
    dense := fun v => Coloured.density_le_iff.1 (by rcases v with _ | b | b; exacts [dJ a, dU b a, dV b a])
    isLocal := fun x => isLocal_mono (Finset.subset_insert 1 Δ) (by rcases x with b | x; exacts [ld b a, lr x.1 a x.2]) }
  choose G e weight nat using fun c => (Q.F c).exists_mean
  have conj {c d} (f : ∀ a, (J a).obj ⟶ (J a).obj) {φ} (h : (Q.F c).map f ≫ φ = φ ≫ (Q.F d).map f) :
      (G c).map f ≫ (e c _).hom ≫ φ ≫ (e d _).inv = ((e c _).hom ≫ φ ≫ (e d _).inv) ≫ (G d).map f := by
    rw [← cancel_mono (e d _).hom]; simp [nat, reassoc_of% nat, h]
  refine ⟨D, ⟨A, disj, card, G, fun c => weight c ▸ mem c, fun c d => (e c _).hom ≫ Q.φ c d none ≫ (e d _).inv,
    fun c d B => conj _ (Q.coloured c d none B), fun {i _ _} f y z => conj _ (Q.linear i.2 y f z none)⟩, ov, fun b i => ?_⟩
  refine accurate_of_iso (j := fun c i x => (Q.F c).map (j b · i x)) (φ := (Q.φ · · none)) ?_ (e · _) (e · _) fun c _ _ => nat c _
  have nonneg := (div_pos (pos i R) pB).le
  have small : η i R / B / (3 + Fintype.card (Fin s × N)) ≤ η i R / B := div_le_self nonneg (by norm_cast; omega)
  refine Tight.accurate (δ := η i R / B) ⟨fun c => (Q.F c).jointly (fun x a => j b a i x) (inj b · i), fun y => ((Q.near i.2 y).iso none).trans small,
    fun {c c'} y => ?_, fun l w x y z => (Q.square i.2 l w x y z none).trans small⟩ nonneg (by rw [hB, mul_div_cancel₀ _ pB.ne'])
  have m := Q.near i.2 y
  have pr (c) := (Q.F c).presents (d b) (q b) (r b) _ (w b)
  rw [← mul_div_cancel₀ (η i R / B) (b := (3 : ℝ) + Fintype.card (Fin s × N)) (by positivity)]
  exact (pr c).pairs (pr c') (m.iso (some (.inl b))) (m.iso (some (.inr b))) (m.arrow (.inl b)) fun x => m.arrow (.inr (b, x))

end ArthurParameters.Tower.Match.Uniform
