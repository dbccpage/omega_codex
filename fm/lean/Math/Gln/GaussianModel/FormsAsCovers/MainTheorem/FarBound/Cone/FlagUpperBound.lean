import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.FlagGauges

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Boxes (HasBoundedFibreZeros)
open scoped ENNReal Pointwise

variable {K F Φ G : Type} [OpField K] [OpField F] [OpField Φ] [Consts K F] [Consts K Φ] {Λ : Degrees K Φ} {A 𝔠 : Subring F} {P : Lat Λ} {η u d : ℝ} {D I : Set F} {f : G → F} {w : Word G}
  {Γ : Grid K F} {E : Free Γ} {T n r M : ℕ}

set_option maxHeartbeats 400000

attribute [local irreducible] length

theorem times_span {R N : Type} [Ring R] [AddCommGroup N] [Module R N] {φ : F →+* Module.End R N} {Z} (h : ∀ c, emb K F c ∈ subspaceStabilizer₂ φ Z) (S) :
    times φ (Submodule.span Kᵐᵒᵖ S) Z ≤ times φ S Z := times_le.2 fun x m => by
  induction m using Submodule.span_induction with
  | mem _ m => exact fun _ => mem_times m
  | zero => simp
  | add _ _ _ _ p q => exact fun v m => by simpa using add_mem (p v m) (q v m)
  | smul c x _ p => exact fun v m => by simpa only [show c • x = x * emb K F c.unop from rfl, map_mul] using! p _ (h c.unop v m)

theorem models_iSup {𝓜} (h : E.HasModels 𝓜) (S : Submodule Kᵐᵒᵖ F) {ι : Sort*} {Z : ι → E.Sub} (k : ∀ i, ∀ v ∈ Z i, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S) :
    ∀ v ∈ ⨆ i, Z i, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S := fun _ m => Submodule.iSup_induction (motive := fun v => ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ S) _ m k
  ((h.add 0 0).mono (by simp +contextual)) fun v w p q => by filter_upwards [p, q, h.add v w] with σ a b e using e ▸ add_mem a b

theorem models_mul {𝓜} (h : E.HasModels 𝓜) {Z : E.Sub} {S : Set F} (L : Set F) (k : ∀ v ∈ Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Submodule.span Kᵐᵒᵖ S) :
    ∀ v ∈ E.mul L Z, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Submodule.span Kᵐᵒᵖ (L * S) :=
  models_iSup h _ fun a => models_iSup h _ fun p => by
    rintro _ ⟨v, m, rfl⟩; filter_upwards [h.smul a v, k v m] with σ e q
    exact e ▸ (Submodule.span_le (p := (Submodule.span Kᵐᵒᵖ (L * S)).comap (⟨⟨(a * ·), mul_add a⟩, fun _ _ => (mul_assoc ..).symm⟩ : F →ₗ[Kᵐᵒᵖ] F))).2
      (fun _ q => Submodule.subset_span (Set.mul_mem_mul p q)) q

variable (Γ P T n r M u d D I) in
structure Layers (ι : F →+* Φ) where
  τ : Module.End P.V.R P.N
  comm (a : Φ) : Commute τ (P.φ a)
  sub : (Γ.sec (T + 1) (n + 1) : Set F) ⊆ D
  keeps ⦃Z : Submodule P.V.R P.N⦄ : P.Between Z → (∀ c, emb K F c ∈ subspaceStabilizer₂ (P.φ.comp ι) Z) ∧ times (P.φ.comp ι) D (Z.map τ) ≤ Z
  Q : ℕ → Submodule P.V.R P.N
  anti : Antitone Q
  between (j : ℕ) : P.Between (Q j)
  ends : Q 0 = P.hi ∧ Q M = P.lo
  step (j : ℕ) : times (P.φ.comp ι) I (Q j) ≤ Q (j + 1)
  pos : 0 < u
  nonneg : 0 ≤ d
  cones : ∀ c κ, HasBoundedFibreZeros Γ (T + 1) (n + 1) c κ → ∀ j, cone (length P.V) (P.φ (ι c) * τ) (Q j) (Q (j + r)) ≤ .ofReal (κ * u + d)

theorem Kept.sup {V : Values} {N : Type} [AddCommGroup N] [Module V.R N] {ω : G → Module.End V.R N} {X Y} (a : Kept ω X) (b : Kept ω Y) : Kept ω (X ⊔ Y) := fun g =>
  sup_le ((a g).trans (Submodule.comap_mono le_sup_left)) ((b g).trans (Submodule.comap_mono le_sup_right))

namespace IsTightWithSymbols

variable {A : Subring Φ} {x : G → Φ} (h : IsTightWithSymbols A P η x) {Y Z U W : Submodule P.V.R P.N} (y : P.Between Y) (z : P.Between Z)

variable (Y) in
abbrev cell (u : P.Between U) (v : P.Between W) : Pair P.N P.V := mkPair (P.span A Y ⊓ P.span A U ⊔ (P.span A Z ⊔ P.span A W)) (P.span A Z ⊔ P.span A W) <|
  h.fin (sup_le (inf_le_of_right_le (span_mono u.hi)) (sup_le (span_mono z.hi) (span_mono v.hi))) (le_sup_of_le_left (span_mono z.lo))

include y

theorem kept_cell (u : P.Between U) (v : P.Between W) : Kept (P.φ <| x ·) (h.cell Y z u v).hi := .sup (fun g => inf_le_inf (h.kept y g) (h.kept u g)) ((h.kept z).sup (h.kept v))

theorem le_cell (fits : w.Fits x) (u : P.Between U) (v : P.Between W) (k : Z ≤ Y) (l : W ≤ U) :
    w.of (P.φ <| x ·) (P.span A Y) (P.span A Z ⊔ P.span A W) - w.of (P.φ <| x ·) (P.span A Y) (P.span A Z ⊔ P.span A U) ≤ w.on ((h.cell Y z u v).ops (P.φ <| x ·)) := by
  have le : P.span A Y ⊓ (P.span A Z ⊔ P.span A U) ≤ (h.cell Y z u v).hi := by
    rw [inf_comm, sup_inf_assoc_of_le _ (span_mono k), inf_comm]; exact sup_le (le_sup_of_le_right le_sup_left) le_sup_left
  have fin := h.fin (span_mono y.hi) (le_sup_of_le_left (b := P.span A W) (span_mono z.lo))
  have a := (h.kept z).sup (h.kept u); have b := (h.kept z).sup (h.kept v)
  refine ((fits.map P.φ).sub_mem (h.kept y) b fin a (sup_le_sup_left (span_mono l) _)).2.trans ?_
  rw [← w.of_eq]
  refine ((fits.map P.φ).le_of_onto (X := P.span A Y ⊓ (P.span A Z ⊔ P.span A U)) (fun g => inf_le_inf (h.kept y g) (a g)) b (ne_top_of_le_ne_top fin (Gauge.mono_left _ inf_le_left))
    (h.kept_cell y z u v) b le le_rfl (Gauge.eq_zero _ (sup_le_sup_right (inf_le_inf_left _ le_sup_right) _))).trans (add_le_of_nonpos_right ?_)
  exact mul_nonpos_of_nonneg_of_nonpos w.cost_gauge_bound_nonneg (sub_nonpos.2 (ENNReal.toReal_mono (pair_ne (h.cell Y z u v)) ((length P.V).mono_left le)))

end IsTightWithSymbols

namespace Layers

variable {ι : F →+* Φ} (C : Layers P u d D I Γ T n r M ι) (h : IsTightWithSymbols (A.map ι) P η (ι <| f ·)) {Z : ℕ → Submodule P.V.R P.N} (z : ∀ i, P.Between (Z i))

theorem times_le {Y j} (b : P.Between Y) (l : Y ≤ C.Q j) : times (P.φ.comp ι) (Submodule.span Kᵐᵒᵖ (A * D : Set F)) (Y.map C.τ) ≤ P.span (A.map ι) Y ∧
    times (P.φ.comp ι) (Submodule.span Kᵐᵒᵖ (A * I : Set F)) (Y.map C.τ) ≤ P.span (A.map ι) (C.Q (j + 1)) := by
  have word {X} : times (P.φ.comp ι) A X ≤ P.span (A.map ι) X := Far.times_le.2 fun a m _ k => Gauge.le_closure _ _ (mem_times (show ι a ∈ (A.map ι : Set Φ) from ⟨a, m, rfl⟩) k)
  have mul (L L' : Set F) {X Y} (l : times (P.φ.comp ι) L' X ≤ Y) : times (P.φ.comp ι) (L * L') X ≤ times (P.φ.comp ι) L Y :=
    Far.times_le.2 <| Set.forall_mem_image2.2 fun a i b j v k => by rw [map_mul]; exact mem_times i (l (mem_times j k))
  have full (c) : emb K F c ∈ subspaceStabilizer₂ (P.φ.comp ι) (Y.map C.τ) := by
    rintro _ ⟨v, m, rfl⟩; exact ⟨_, (C.keeps b).1 c _ m, LinearMap.congr_fun (C.comm (ι (emb K F c))) v⟩
  exact ⟨(times_span full _).trans ((mul _ _ (C.keeps b).2).trans word), (times_span full _).trans
    ((mul _ _ (Far.times_le.2 fun a m v k => C.step j (mem_times m (l ((C.keeps b).2 (le_times (C.sub (Γ.one (T + 1) (n + 1))) k)))))).trans word)⟩

include h z

theorem cones_le (mono : Monotone Z) {c κ} (cost : HasBoundedFibreZeros Γ (T + 1) (n + 1) c κ) :
    ∑ i ∈ range r, ∑ j ∈ range M, length P.V (P.span (A.map ι) (Z (i + 1)) ⊓ P.span (A.map ι) (C.Q j) ⊔ (P.span (A.map ι) (Z i) ⊔ P.span (A.map ι) (C.Q (j + 1))))
      (((Z (i + 1) ⊓ C.Q j).map C.τ).map (P.φ.comp ι c) ⊔ (P.span (A.map ι) (Z i) ⊔ P.span (A.map ι) (C.Q (j + 1)))) ≤ .ofReal (κ * ((M + r) * u) + (M + r) * (d + 3 * r * η)) := by
  obtain ⟨m, κ0⟩ := cost.mem
  have keeps {X} (b : P.Between X) : X.map (P.φ (ι c) * C.τ) ≤ X := by rintro _ ⟨v, k, rfl⟩; exact (C.keeps b).2 (mem_times (C.sub m) ⟨v, k, rfl⟩)
  have q := C.between; have u0 := C.pos; have d0 := C.nonneg; have := h.nonneg
  have all := sum_cells_le (G := length P.V) mono C.anti (keeps <| z ·) (keeps <| q ·)
    (fun i j => ne_top_of_le_ne_top (pair_ne P.base) ((length P.V).mono (q i).hi (q j).lo)) (C.cones c κ cost) M
  refine (sum_le_sum fun i _ => sum_le_sum (g := fun j => .ofReal (3 * η) + cone (length P.V) (P.φ (ι c) * C.τ) (Z (i + 1) ⊓ C.Q j) (Z i ⊔ C.Q (j + 1))) fun j _ => ?_).trans ?_
  · refine (gauge_sup_le le_sup_right).trans (((length P.V).triangle _ (Z (i + 1) ⊓ C.Q j ⊔ P.span (A.map ι) P.lo) _).trans (add_le_add (h.inf_le (z _) (q j)) ?_))
    exact (gauge_sup_le (le_sup_of_le_right (le_sup_of_le_left (span_mono (z i).lo)))).trans
      (Gauge.anti_right _ (sup_le_sup (Submodule.map_comp C.τ (P.φ (ι c)) _).le (sup_le_sup le_word le_word)))
  simp only [sum_add_distrib, sum_const, card_range]; grw [all]
  rw [← Nat.cast_add, ← nsmul_eq_mul]; simp only [← ENNReal.ofReal_nsmul]; rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; simp only [nsmul_eq_mul]; push_cast
  linarith [(by positivity : 0 ≤ r * r * η)]

variable [Serves K F] [Algebra ℚ F] [Algebra ℚ E.R] [RamanujanBound.BigLength E.R]

include C in
theorem sum_le (fits : w.Fits f) (eq : length E.values = E.G) {𝓜} (models : E.HasModels 𝓜) (n0 : 0 < n) (r0 : 0 < r) (X : Pair E.N E.values)
    {Y H : E.Sub} (row : E.row T n ≤ Y) (a : ∀ v ∈ Y, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Submodule.span Kᵐᵒᵖ D) (b : ∀ v ∈ H, ∀ᶠ σ : E.N → F in 𝓜, σ v ∈ Submodule.span Kᵐᵒᵖ I)
    (hi : X.hi = E.mul A Y) (lo : X.lo = E.mul A H) (kept : ∀ g, E.φ (f g) ∈ X.ring) (mono : Monotone Z) :
    ∑ i ∈ range r, w.piece (A.map ι) P (ι <| f ·) (Z (i + 1)) (Z i) ≤ (w.on (X.ops (E.φ <| f ·)) / (n * E.u) + 4 * w.cost) * ((M + r) * u) +
      w.cost * ((M + r) * (d + 3 * r * η)) := by
  have u0 := C.pos; have d0 := C.nonneg; have := h.nonneg; have q := C.between
  replace a := models_mul models A a; replace b := models_mul models A b
  let Q (i j : ℕ) := h.cell (Z (i + 1)) (z i) (q j) (q (j + 1))
  refine le_trans ?_ (sum_le_tile (P := X) (φ := P.φ.comp ι) (ι := Fin r × Fin M) (Q := fun p => Q p.1 p.2) (Z := fun p => (Z (p.1 + 1) ⊓ C.Q p.2).map C.τ) eq models n0 kept
    ((row.trans (le_times A.one_mem)).trans hi.ge) (fun v m => a v (hi.le m)) (fun v m => b v (lo.le m)) w fits (by positivity) (by positivity) (fun p => ?_) fun c κ cost => ?_)
  · rw [Fintype.sum_prod_type, Finset.sum_range]
    refine sum_le_sum fun ⟨i, _⟩ _ => le_trans ?_ ((sum_le_sum fun j _ => h.le_cell (z _) (z i) (fits.map ι) (q j) (q _) (mono i.le_succ) (C.anti j.le_succ)).trans
      (Finset.sum_range fun j => w.on ((Q i j).ops (P.φ <| ι <| f ·))).le)
    rw [sum_range_sub fun j => w.of (P.φ <| ι <| f ·) _ (P.span (A.map ι) (Z i) ⊔ P.span (A.map ι) (C.Q j)), C.ends.1, C.ends.2, sup_of_le_left (span_mono (z i).lo)]
    refine (le_sub_self_iff _).2 (((fits.map ι).map P.φ).mem.2.trans_eq ?_)
    rw [Gauge.real, Gauge.eq_zero _ (le_sup_of_le_right (span_mono (z _).hi)), ENNReal.toReal_zero, mul_zero]
  · have := C.times_le (A := A) (between_inf (z (p.1 + 1)) (q p.2)) inf_le_right
    exact ⟨fun g => ⟨h.kept_cell (z _) (z _) (q _) (q _) g, (h.kept (z _)).sup (h.kept (q _)) g⟩, le_sup_right,
      this.1.trans (le_sup_of_le_left (le_inf (span_mono inf_le_left) (span_mono inf_le_right))), le_sup_of_le_right this.2⟩
  simpa only [Finset.sum_range, Fintype.sum_prod_type] using C.cones_le h z mono cost

end Layers

end FormsAsCovers.Summit.Far.Cone
