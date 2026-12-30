import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.DeepLatticeFilter

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Pair
open scoped ENNReal NNReal

variable {K Φ ι G Arr B N : Type} [Fintype ι] [OpField K] [OpField Φ] [Consts K Φ] {Λ : Degrees K Φ} {A : Subring Φ} {L : Layout G Arr B} {η : ℝ} {r m s c C : ℝ≥0}
  {𝓐 : Set (Subring Φ)} {𝒩 : Set Φ}

def unit (V : Bound.Flat.Values) (r : ℝ≥0) : Bound.Flat.Values where
  R := V.R
  big :=
    { elen M := r * V.big.elen M
      elength_zero z := by rw [V.big.elength_zero z, mul_zero]
      elength_add S e := by rw [V.big.elength_add S e, mul_add]
      elength_le_iSup_fg M := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_fg M) _
      elength_pi_le M := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_pi_le M) _
      elength_le_iSup_quot M N a z := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_quot M N a z) _
      elength_limOne_le M f := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_limOne_le M f) _ }

instance {V : Bound.Flat.Values} [AddCommGroup N] [h : Module V.R N] : Module (unit V r).R N := h

def Ops.unit {V} (X : Ops G V) (r : ℝ≥0) : Ops G (unit V r) :=
  ⟨{ M := X.M, module := X.space.module, finite := ENNReal.mul_ne_top ENNReal.coe_ne_top X.space.finite, act := Int.castRingHom _ }, X.op⟩

theorem Ops.dim_unit {V} (X : Ops G V) (U : Submodule V.R X.M) : (X.unit r).space.dim U = r * X.space.dim U := ENNReal.toReal_mul (a := r) (b := RamanujanBound.moduleLength V.R U)
theorem Ops.type_unit {V} (X : Ops G V) : (X.unit r).type = (r : ℝ) • X.type := funext fun p => X.dim_unit (X.solved p)

theorem Layout.Tied.smul {T t t'} (h : L.Tied T η t t') (r : ℝ≥0) : L.Tied T (r * η) ((r : ℝ) • t) ((r : ℝ) • t') := by
  obtain ⟨V, X, Y, Γ, v, w, rfl, rfl, h⟩ := h
  let S (X : Ops G V) := X.unit r
  have dim (X : Ops G V) (U : Submodule V.R X.M) : (S X).space.dim U = r * X.space.dim U := X.dim_unit U
  have len (X : Ops G V) : (S X).space.len = r * X.space.len := ENNReal.toReal_mul (a := r) (b := RamanujanBound.moduleLength V.R X.M)
  have mul {a b : ℝ} (l : a ≤ b) := mul_le_mul_of_nonneg_left l r.coe_nonneg
  have add {X : Ops G V} {a} {U : Submodule V.R X.M} (l : a ≤ X.space.dim U + η) : r * a ≤ (S X).space.dim U + r * η := by rw [dim, ← mul_add]; exact mul l
  exact ⟨_, S X, S Y, Γ, v, w, X.type_unit, Y.type_unit, ⟨(dim (X.prod Y) _).trans_le (mul h.ker.1), (dim (X.prod Y) _).trans_le (mul h.ker.2)⟩,
    ⟨(len X).trans_le (add h.coker.1), (len Y).trans_le (add h.coker.2)⟩, fun a m => (dim (X.prod Y) _).trans_le (add (h.leak a m))⟩

theorem Rule.gauge_pi (R : Rule Arr B) {V} {X : ι → Ops G V} (v : ∀ i, L.Valid (X i)) (l y) : R.gauge L l y (.pi X) = ∑ i, R.gauge L l y (X i) := by
  have valid {ι : Type} [Fintype ι] {X : ι → Ops G V} (v : ∀ i, L.Valid (X i)) : L.Valid (.pi X) := fun m g n a =>
    LinearMap.ext fun x => funext fun i => LinearMap.congr_fun (v i m g n a) (x i)
  suffices ∀ n (X : Fin n → Ops G V), (∀ i, L.Valid (X i)) → R.gauge L l y (.pi X) = ∑ i, R.gauge L l y (X i) by
    let e := (Fintype.equivFin ι).symm
    rw [← e.sum_comp, ← this _ _ (v <| e ·), R.gauge_congr (valid v) (valid (v <| e ·)) one_pos (by rw [Ops.type_pi, Ops.type_pi, one_smul, ← e.sum_comp]), one_mul]
  intro n X v
  induction n with
  | zero => simpa [Ops.len_pi X] using R.gauge_mem (valid v) l y
  | succ n h =>
    let e := Fin.consLinearEquiv V.R (X · |>.M)
    rw [Fin.sum_univ_succ, ← h _ (v ·.succ)]
    exact R.gauge_split (v 0) (valid v) (valid fun i : Fin n => v i.succ) (f := .single V.R (X · |>.M) 0) (g := .snd V.R (X 0).M _ ∘ₗ e.symm.toLinearMap) (p := .proj (φ := (X · |>.M)) 0)
      (Ops.isHom_single X 0) (fun _ _ _ => rfl) (fun x => ⟨fun z => ⟨x 0, funext
        (Fin.cases (Pi.single_eq_same (M := (X · |>.M)) 0 (x 0)) fun i => (Pi.single_eq_of_ne (M := (X · |>.M)) i.succ_ne_zero (x 0)).trans (congrFun z i).symm)⟩,
        fun ⟨x, k⟩ => k ▸ funext fun i => Pi.single_eq_of_ne (M := (X · |>.M)) i.succ_ne_zero x⟩)
      (Prod.snd_surjective.comp e.symm.surjective) (fun _ _ _ => rfl) (LinearMap.ext (Pi.single_eq_same (M := (X · |>.M)) 0)) l y

variable {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {φ : Φ →+* Module.End V.R N}

variable (Λ φ) in
structure LatOn where
  row : ℕ → Submodule V.R N
  finite (n : ℕ) : length V (row n) ⊥ ≠ ∞
  keeps {c n : ℕ} {x : Φ} {v : N} : x ∈ Λ.sec c → v ∈ row n → φ x v ∈ row (n + c)
  lo : Submodule V.R N
  stable {c : ℕ} {x : Φ} : x ∈ Λ.sec c → x ∈ subspaceStabilizer₂ φ lo
  le : lo ≤ ⨆ n, row n
  onto (n : ℕ) : length V (row n) (row 0 ⊔ lo) = 0

abbrev LatOn.lat (P : LatOn Λ φ) : Lat Λ := { P with V, N, φ }

namespace Lat

abbrev on (P : Lat Λ) : LatOn Λ P.φ := { P with }

variable (z : ι → LatOn Λ φ)

variable (r) in
def box (X : ι → Submodule V.R N) : Submodule (unit V r).R (ι → N) := (Submodule.pi .univ X :)

theorem length_pi (X Y : ι → Submodule V.R N) : length (unit V r) (box r X) (box r Y) = r * ∑ i, length V (X i) (Y i) := congrArg ((r : ℝ≥0∞) * ·) ((length V).pi X Y)

omit [Fintype ι] in
theorem box_bot : box r (fun _ : ι => (⊥ : Submodule V.R N)) = ⊥ := Submodule.pi_univ_bot (R := V.R)

theorem iSup_pi {α : Sort*} (X : α → ι → Submodule V.R N) : ⨆ a, Submodule.pi .univ (X a) = .pi .univ fun i => ⨆ a, X a i := by
  classical simpa only [← Submodule.iSup_map_single, Submodule.map_iSup] using iSup_comm

variable (r) in
abbrev mean : Lat Λ where
  V := unit V r
  N := ι → N
  φ := .mk' ⟨⟨fun x => ((φ x).compLeft ι :), by rw [map_one]; rfl⟩, fun _ _ => by simp only [map_mul]; rfl⟩ fun x y =>
    LinearMap.ext fun v => funext fun i => LinearMap.congr_fun (φ.map_add x y) (v i)
  row n := box r (z · |>.row n)
  finite n := by
    rw [← box_bot, length_pi]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 fun i _ => (z i).finite n)
  keeps m k i t := (z i).keeps m (k i t)
  lo := box r (z · |>.lo)
  stable m _ k i t := (z i).stable m _ (k i t)
  le := (Submodule.pi_mono fun i _ => (z i).le).trans (iSup_pi _).ge
  onto n := nonpos_iff_eq_zero.1 <| (Gauge.anti_right _ (Y' := box r fun i => (z i).row 0 ⊔ (z i).lo)
    (by simpa only [iSup_bool_eq] using! (iSup_pi (cond · (z · |>.row 0) (z · |>.lo))).ge)).trans (by rw [length_pi, Finset.sum_eq_zero fun i _ => (z i).onto n, mul_zero])

theorem hi_mean : (mean r z).hi = box (V := V) r fun i => (z i).lat.hi := iSup_pi (V := V) _

theorem span_mean (p : r ≠ 0) (Y : ι → Submodule V.R N) : (mean r z).span A (box r Y) = box r fun i => word (length V) φ A (Y i) := by
  have e : ⨆ x ∈ (A : Set Φ), (Submodule.pi .univ Y).map ((φ x).compLeft ι) = .pi .univ fun i => times φ A (Y i) := by
    simp only [times, ← iSup_pi]
    exact biSup_congr fun x _ => SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => φ x) _)
  rw [span, word, show times (mean r z).φ A (box r Y) = box r _ from e]
  refine le_antisymm (fun v m i _ => ?_) ((Gauge.le_closure_iff _).2 ((length_pi ..).trans (by simp [word])))
  let X : Submodule V.R (ι → N) := (length (unit V r)).closure (box r fun i => times φ A (Y i))
  have h : r * length V X (.pi .univ fun i => times φ A (Y i)) = 0 := ((length (unit V r)).le_closure_iff (Y := box r _)).1 le_rfl
  exact (length V).le_closure_iff.2 (nonpos_iff_eq_zero.1 (((length V).map_left (.proj i) X _).trans_le
    (((length V).anti_right (Y' := .pi .univ fun i => times φ A (Y i)) fun v k => k i trivial).trans ((mul_eq_zero.1 h).resolve_left (by simpa)).le))) ⟨v, m, rfl⟩

theorem loss_mean (p : r ≠ 0) : length _ ((mean r z).hi ⊓ (mean r z).span A (mean r z).lo) (mean r z).lo ≤ r * ∑ i, length V ((z i).lat.hi ⊓ (z i).lat.span A (z i).lo) (z i).lo := by
  refine (Gauge.mono_left _ ?_).trans (length_pi ..).le
  exact fun _ m i t => ⟨(hi_mean z).le m.1 i t, (span_mean z p (z · |>.lo)).le m.2 i t⟩

theorem type_mean (p : r ≠ 0) (t : Λ.IsTame A) {x : G → Φ} (acts : ∀ g, Acts Λ A (x g)) : ((mean r z).ops t x).type = (r : ℝ) • (Ops.pi fun i => (z i).lat.ops t x).type := by
  let X := Ops.pi fun i => (z i).lat.ops t x
  let Y := X.unit r
  let W := (mean r z).pair t
  have hi : W.hi = box (V := V) r fun i => ((z i).lat.pair t).hi := (congrArg _ (hi_mean z)).trans (span_mean z p _)
  let g : W.hi →ₗ[(unit V r).R] Y.M := ⟨⟨fun v i => ((z i).lat.pair t).cls ⟨v.1 i, hi.le v.2 i trivial⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ker (v) : g v = 0 ↔ v.1 ∈ W.lo := funext_iff.trans <| .trans (forall_congr' fun i => ((z i).lat.pair t).cls_eq_zero.trans ⟨fun m _ => m, (· trivial)⟩)
    (SetLike.ext_iff.1 (span_mean z p (z · |>.lo)) v.1).symm
  let f : W.space.M →ₗ[(unit V r).R] Y.M := Submodule.liftQ _ g fun v => (ker v).2
  have onto := codim_onto (P := W.space) (Q := Y.space) f fun y => by
    choose v e using fun i => ((z i).lat.pair t).cls_surjective (y i)
    exact ⟨W.cls ⟨(v ·), hi.ge fun i _ => (v i).2⟩, funext e⟩
  refine (Ops.IsHom.type_eq (X := (mean r z).ops t x) (Y := Y) (f := f) (fun a _ => W.cls_surjective.forall.2 fun v => ?_) ⟨onto.le, ?_⟩).trans X.type_unit
  · exact (congrArg f (act_cls ((mean r z).mem_ring t (acts a)) v)).trans (funext fun i => (act_cls ((z i).lat.mem_ring t (acts a)) ⟨_, hi.le v.2 i trivial⟩).symm)
  · have := codim_eq (P := W.space) (Q := Y.space) f
    rw [LinearMap.ker_eq_bot'.2 (W.cls_surjective.forall.2 fun v e => W.cls_eq_zero.2 ((ker v).1 e)), Mod.dim_bot] at this
    linarith

theorem exists_fills (t : Λ.IsTame A) {ε : ℝ≥0} (p : ε ≠ 0) : ∃ c, ∀ ⦃P : Lat Λ⦄ ⦃Z⦄, P.Between Z →
    length _ (P.span A Z) (Z ⊔ P.span A P.lo) ≤ ε * length _ (P.row 0) ⊥ + (1 + ε) * length _ (P.row c) (P.row 0) :=
  (t (1 + ε) (ENNReal.lt_add_right (by simp) (by simpa))).imp fun c h P Z z => by
    have zero := P.span_sup A (P.row 0 ⊓ Z) P.lo
    rw [← P.span_eq_of_null (sup_le inf_le_right z.lo) z.null] at zero
    grw [Gauge.triangle _ _ (P.span A (P.row 0 ⊓ Z) ⊔ P.span A P.lo), zero, zero_add, Gauge.sup_sup, Gauge.self, add_zero, Gauge.anti_right _ (inf_le_right (a := P.row 0))]
    refine ENNReal.le_of_add_le_add_right (P.small 0 Z) ?_
    have le : times P.φ (Λ.sec c) (P.row 0 ⊓ Z) ≤ P.row c ⊓ Z := times_le.2 fun _ m _ i => by simpa only [zero_add] using z.sub.keeps m i
    grw [Gauge.add_of_le _ le_word bot_le, word, Gauge.closure_left, h, Gauge.mono_left _ le, Gauge.triangle _ (P.row c ⊓ Z) (P.row 0 ⊓ Z), Gauge.inf_inf, Gauge.self,
      ← Gauge.mono_left (length P.V) (Y := ⊥) (inf_le_left (a := P.row 0) (b := Z))]
    exact le_of_eq (by ring)

end Lat

end FormsAsCovers.Summit.Far.Words
