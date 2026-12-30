import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.Cones
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.JetSystems

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetTheory.FiniteVariables Hadamard
section
variable {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {w x y m : X} {B : ℝ} {s : ℕ → X} {A K : Set X}
def InClosedConvexHull (s : ℕ → X) (x : X) : Prop := ∀ K : Set X, IsClosedConvex K → (∀ a, s a ∈ K) → x ∈ K
theorem inClosedConvexHull_of_bounds (a : ∀ i, nrm w ^ 2 ≤ ip (s i) w) (n : ∀ n : ℕ, nrm (boxSum s n) ^ 2 ≤ n ^ 2 * nrm w ^ 2 + n * B) : InClosedConvexHull s w := fun K c h => by
  have d := c.inter (closedConvex_setOf_le_inner₂ w (nrm w ^ 2))
  obtain ⟨p, q⟩ := proj_spec (⟨d.1, d.2, s 0, h 0, a 0⟩ : IsClosedConvexNonempty _) (0 : X)
  generalize proj _ (0 : X) = u at p q
  have := mean_lim (y := s) (p := u) (c := nrm u ^ 2) (C := B) (nrm_nonneg w) (fun i => by
    have := q _ ⟨h i, a i⟩
    rw [dist_comm 0, dist_comm 0] at this
    simp only [ip, nrm]; linarith) fun k => by linarith [n k]
  rw [eq_of_le (x := w) (le_trans p.2 (coneInner_comm _ _).le) (by simpa using le_add_sqrt (a := nrm u) (ε := 0) (nrm_nonneg w) (by linarith))]; exact p.1
theorem InClosedConvexHull.map (h : InClosedConvexHull s x) {r : X → Y} (k : See K r) (m : ∀ a, s a ∈ K) : x ∈ K ∧ InClosedConvexHull (fun a => r (s a)) (r x) :=
  ⟨h K (.of k.cl k.cn) m, fun _ c e => (h _ (k.pre c) fun a => ⟨m a, e a⟩).2⟩
theorem reading_univ_of_isometry {r : X → Y} (i : Iso r) : See Set.univ r :=
  ⟨isClosed_univ, ⟨trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩, fun x _ => i.nrm_eq x, fun x _ y _ => i.dist_eq x y⟩
theorem InClosedConvexHull.iso (h : InClosedConvexHull s x) {r : X → Y} (i : Iso r) : InClosedConvexHull (fun a => r (s a)) (r x) := (h.map (reading_univ_of_isometry i) fun _ => trivial).2
theorem InClosedConvexHull.free {T : ℕ → X → X} (i : ∀ a, Iso (T a)) (h : InClosedConvexHull (T · x) 0) : (IsometryFamily.of T i).Free x := fun m f => by
  simpa using h _ (closedConvex_setOf_le_inner₂ m (ip x m)) fun a => ((i a).cone_inner_map_map x m).ge.trans_eq (by rw [IsometryFamily.fix_of.1 f a])
theorem InClosedConvexHull.perp {T : ℕ → X → X} (i : ∀ a, Iso (T a)) (h : InClosedConvexHull (T · x) 0) (f : ∀ y ∈ A, (∀ a, T a y = y) ∧ 0 ≤ ip x y) : Perp {x} A :=
  (h.free i).perp (fun y m => IsometryFamily.fix_of.2 (f y m).1) fun y m => (f y m).2
theorem InClosedConvexHull.box (h : InClosedConvexHull s x) (p : Perp {w} (Set.range s)) : InClosedConvexHull (fun a => w ⊞₂ s a) (w ⊞₂ x) :=
  fun _ c e => (h _ (p.cc c) fun a => ⟨sub_co _ ⟨a, rfl⟩, e a⟩).2
theorem InClosedConvexHull.left {σ : X → X} (h : InClosedConvexHull s x) (a : ∀ i, Arr σ (s i) y) (p : Perp {y} (Set.range s)) : Arr σ x y :=
  ⟨(a 0).iso, (coneInner_comm _ _).trans (p _ (sub_co _ rfl) _ (h _ (.of (co_closed _) (cone_convexHull _)) fun i => sub_co _ ⟨i, rfl⟩)), (a 0).fix,
    box_comm y x ▸ h.box p {z | σ z = z} (cc_eq (a 0).iso Iso.id) fun i => by have := (a i).sum; rwa [box_comm] at this⟩
theorem InClosedConvexHull.right {σ : X → X} (h : InClosedConvexHull s y) (a : ∀ i, Arr σ x (s i)) (p : Perp {x} (Set.range s)) : Arr σ x y :=
  ⟨(a 0).iso, p _ (sub_co _ rfl) _ (h _ (.of (co_closed _) (cone_convexHull _)) fun i => sub_co _ ⟨i, rfl⟩), h {z | σ z = z} (cc_eq (a 0).iso Iso.id) fun i => (a i).fix,
    h.box p {z | σ z = z} (cc_eq (a 0).iso Iso.id) fun i => (a i).sum⟩
theorem mean_le {y : ℕ → X} {C : ℕ → Set X} (N : ℕ) (h : ∀ a < N, IsClosedUnderAddSmul (C a) ∧ w ∈ C a ∧ (∀ b < a, y b ∈ C a) ∧ (∀ z ∈ C a, ip (y a) z = 0) ∧ nrm (y a) ^ 2 ≤ B) :
    nrm (boxSum (fun a => w ⊞₂ y a) N) ^ 2 ≤ N ^ 2 * nrm w ^ 2 + N * B ∧ ip w (boxSum (fun a => w ⊞₂ y a) N) = N * nrm w ^ 2 := by
  induction N with
  | zero => simp [boxSum]
  | succ N ih =>
    obtain ⟨a, b⟩ := ih fun a l => h a (by omega)
    obtain ⟨c, p, q, o, e⟩ := h N (by omega)
    have s := c.boxSum fun a l => c.box p (q a l)
    have r := c.box p s
    rw [boxSum, box_comm, JetModuleSystems.flat3 (o _ p) (o _ s) (o _ r).le, JetModuleSystems.inner_orthogonalSum_eq (o _ r) (o _ p) (o _ (c.box r p)).le, inner_box_self₄, nrm_box_sq, nrm_box_sq,
      coneInner_comm _ (y N), o _ r, b]
    push_cast; constructor <;> linarith
theorem flat_ext (h : ∀ z ∈ ({x, y} : Set X), ip z x = ip z y) : x = y := eq_of_sq (by
  have a := h x (by simp); have b := h y (by simp)
  rw [coneInner_self] at a b; rw [coneInner_comm] at b; linarith)
theorem See.geo {p : X → Y} (s : See K p) : ∀ x ∈ K, ∀ y ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, p (geo x y t) = geo (p x) (p y) t := fun x a y b t c => by
  have := map_geo s.lip (x := x) (y := y) (by rw [proj_eq_self s.cconv a, proj_eq_self s.cconv b, s.iso x a y b]) c
  rwa [proj_eq_self s.cconv a, proj_eq_self s.cconv b, proj_eq_self s.cconv (s.cn.geodesically_convex x a y b t c)] at this
theorem cc_close {ι : Type*} {Z : ι → Type*} [∀ α, MetricSpace (Z α)] [∀ α, Hadamard (Z α)] [∀ α, HCone (Z α)] {L : Set Y} {p : ∀ α, X → Z α}
    {r : ∀ α, Y → Z α} (k : IsClosedConvex K) (l : IsClosedConvex L) (hp : ∀ α, See K (p α)) (hr : ∀ α, See L (r α)) (δ : ℝ) :
    IsClosedConvex {w | w ∈ K ∧ ∀ δ' > δ, ∃ y ∈ L, ∀ α, dist (r α y) (p α w) ≤ δ'} := by
  refine ⟨isClosed_of_closure_subset fun w m => ?_, fun x a y b t c => ⟨k.2 x a.1 y b.1 t c, fun δ' d => ?_⟩⟩
  · have q : w ∈ K := closure_minimal (fun _ h => h.1) k.1 m
    refine ⟨q, fun δ' d => ?_⟩
    obtain ⟨u, a, b⟩ := Metric.mem_closure_iff.1 m ((δ' - δ) / 2) (by linarith)
    obtain ⟨y, c, e⟩ := a.2 ((δ' + δ) / 2) (by linarith)
    exact ⟨y, c, fun α => (dist_triangle_right _ _ (p α u)).trans (by rw [(hp α).iso w q u a.1]; linarith [e α])⟩
  · obtain ⟨u, e, f⟩ := a.2 δ' d
    obtain ⟨u', e', f'⟩ := b.2 δ' d
    refine ⟨_, l.2 u e u' e' t c, fun α => ?_⟩
    rw [See.geo (hp α) x a.1 y b.1 t c, See.geo (hr α) u e u' e' t c]
    have := dist_geo_geo (r α u) (r α u') (p α x) (p α y) c
    nlinarith [mul_le_mul_of_nonneg_left (f α) (sub_nonneg.2 c.2), mul_le_mul_of_nonneg_left (f' α) c.1]
end
theorem boxSum_mem_convexHull_and_inner_eq_sum {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {A : Set X} (h : Flat A) {ι : Type} {u : ι → X} (m : ∀ i, u i ∈ co A) (s : Finset ι) :
    finsetBoxSum s u ∈ co A ∧ ∀ z ∈ co A, ip z (finsetBoxSum s u) = ∑ i ∈ s, ip z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [finsetBoxSum] using (cone_convexHull A).zero
  | insert a s n ih =>
    rw [JetTheory.finsetBoxSum_insert h n fun α _ => m α]
    exact ⟨(cone_convexHull A).box (m a) ih.1, fun z c => by rw [h.inner_box_add_of_flat (m a) ih.1 c, ih.2 z c, Finset.sum_insert n]⟩

variable {Γ Δ : ℕ → Type} {b : Base} {s : Ut b} {k : ℕ → Type} [∀ j, Field (k j)] {A : Arith} {S : Sys (fun _ => A.toLeveledPartitionPartyModel) b k} {ι : ExponentialSizeIndexSets b} {Y : Vr Γ} {Y' : Vr Δ}
theorem pt_perp (h : s.Sm Y) (e : ∀ᶠ j in (b.U : Filter ℕ), Indep (Y j) (Y' j)) : ∃ C, IsClosedUnderAddSmul C ∧ (∀ z ∈ C, ip (s.pt S ι Y) z = 0) ∧
    ∀ {Θ : ℕ → Type} {V : Vr Θ}, s.Sm V → (∀ᶠ j in (b.U : Filter ℕ), FunOf (V j) (Y' j)) → s.pt S ι V ∈ C := by
  have t := h.tight (ι := ι) (W := fun _ => A.toLeveledPartitionPartyModel)
  refine ⟨{y | ∃ z : ℕ → A.M.F, Tight _ (ι := ι) (fun j _ => z j) ∧ (∀ᶠ j in (b.U : Filter ℕ), JetTheory.Fix (Y' j) (z j)) ∧ y = S.par fun j _ => z j} ∩ _,
    IsClosedUnderAddSmul.inter ⟨⟨_, t.smul 0, .of_forall fun j => by rw [HCone.zero_smul]; exact (JetTheory.cone_fix _).1.zero, by rw [S.par_smul _ _ t, HCone.zero_smul]⟩, ?_, ?_⟩
    (isCone_inner_nonneg₂ {s.pt S ι Y}), ?_, fun v f => ⟨⟨_, v.tight, (f.and v.loc).mono fun j f => (JetTheory.cone_fix _).1.smul _ _ ((JetTheory.fix_varFiltration f.2).mono f.1), rfl⟩, ?_⟩⟩
  · rintro a _ ⟨z, t, f, rfl⟩
    exact ⟨_, t.smul a, f.mono fun j f => (JetTheory.cone_fix _).1.smul _ _ f, (S.par_smul _ _ t).symm⟩
  · rintro _ ⟨z, t, f, rfl⟩ _ ⟨z', t', f', rfl⟩
    exact ⟨fun j => z j ⊞₂ z' j, Tight.box (z := fun j _ => z j) (z' := fun j _ => z' j) t t', (f.and f').mono fun j f => (JetTheory.cone_fix _).1.box _ f.1 _ f.2, (S.par_box _ _ t t').symm⟩
  · rintro _ ⟨⟨z, t', f, rfl⟩, o⟩
    refine le_antisymm (le_of_tendsto (S.inner_partitionPoint_of_tight t t') ((e.and f).mono fun j ⟨e, f⟩ => ?_)) (o _ rfl)
    have := (JetTheory.proj_cone (JetTheory.cone_fix _).1 (JetTheory.cone_fix _).2 (JetTheory.FZ _ (pair (fun _ => ()) (Y j)))).2.2.1 _ f
    rw [← JetTheory.prZ, (JetModuleSystems.U.variableFil_laws _ _).proj _ _ _ (fun _ _ _ => rfl) e, JetTheory.varFiltration_const, coneInner_zero_left,
      JetTheory.varFiltration_congr (Z' := Y j) (fun _ _ e => Prod.ext rfl e) (funOf_snd _ _)] at this
    exact (coneInner_smul_left ..).trans_le (mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) this)
  · rintro _ rfl
    exact (pt_indep h v ((e.and f).mono fun j e => e.1.mono (funOf_refl _) e.2)).1.ge
theorem pt_mean (h : s.Sm Y) {V : ℕ → Vr Δ} {Θ : ℕ → ℕ → Type} {R : ∀ a, Vr (Θ a)} {B : ℝ} (N : ℕ) (v : ∀ a, s.Sm (V a) ∧ nrm (s.pt S ι (V a)) ^ 2 ≤ B)
    (e : ∀ a < N, ∀ᶠ j in (b.U : Filter ℕ), Indep (V a j) (R a j) ∧ FunOf (Y j) (R a j) ∧ ∀ b < a, FunOf (V b j) (R a j)) :
    nrm (boxSum (fun a => s.pt S ι Y ⊞₂ s.pt S ι (V a)) N) ^ 2 ≤ N ^ 2 * nrm (s.pt S ι Y) ^ 2 + N * B := by
  choose! C a b d using fun a (l : a < N) => pt_perp (S := S) (ι := ι) (v a).1 ((e a l).mono fun _ e => e.1)
  exact (mean_le N fun i l => ⟨a i l, d i l h ((e i l).mono fun _ e => e.2.1), fun s o => d i l (v s).1 ((e i l).mono fun _ e => e.2.2 s o), b i l, (v i).2⟩).1

end TranscendenceDegreeOne.E.Ca
