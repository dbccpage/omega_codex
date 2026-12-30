import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.GenericCount

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Ideles (Idele)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ι : Type} [Finite ι] {ε : ℝ}

variable (L n) in
abbrev RankOneShtuka : Lin := Sht (matrices L) (base n)

variable (n) in
abbrev IdeleClass₂ := Ideles.Class (Fld (base n))

variable (n) in
def normOne : Subgroup (IdeleClass₂ n) where
  carrier := {c | Ideles.pos c = 0}
  one_mem' := Ideles.pos_one
  mul_mem' := by simp_all
  inv_mem' := by simp

@[simp] theorem mem_normOne {c : IdeleClass₂ n} : c ∈ normOne n ↔ Ideles.pos c = 0 := .rfl

instance : CompactSpace (normOne n) := isCompact_iff_compactSpace.1 (Ideles.Facts.isCompact_preimage_pos (isCompact_singleton (x := 0)))

theorem exists_idele {g} (m : g ∈ linearGL (base n)) : ∃ z, ideleGL (base n) z = g := by
  obtain ⟨A, rfl⟩ := exists_restrictScalarsGL_eq m
  exact ⟨A.det, (ideleGL_eq ..).trans (congrArg (resGL _) (Units.ext (Matrix.ext fun i j => by simp [Subsingleton.elim _ j])))⟩

theorem log_density_ideleGL (z) : (density (ideleGL (base n) z)).log = Ideles.pos (z : IdeleClass₂ n) := by
  simp [density, Ideles.pos_mk, show frank (base n) = 1 from rfl]

theorem exists_mult {y z : Idele (Fld (base n))} (e : (y : IdeleClass₂ n) = z) : ∃ c, ideleGL (base n) y = (multGL (base n) c)⁻¹ * ideleGL (base n) z := by
  obtain ⟨c, (e : Ideles.diag c = _)⟩ := QuotientGroup.eq.1 e
  exact ⟨c, by rw [← ideleGL_diag, e, ← map_inv, ← map_mul]; simp⟩

variable (L n) in
theorem exists_shift : ∃ ρ : Action (IdeleClass₂ n) (RankOneShtuka L n), ∀ {ι : Type} [Finite ι] (z : Idele _) (X : Lin.Sub _ ι), ρ z X = Sht.act _ (ideleGL (base n) z⁻¹) X := by
  have e {ι : Type} [Finite ι] (z : Idele _) (X : (RankOneShtuka L n).Sub ι) : Sht.act _ (ideleGL (base n) (z : IdeleClass₂ n).out⁻¹) X = Sht.act _ (ideleGL (base n) z⁻¹) X := by
    obtain ⟨c, e⟩ := exists_mult (y := (z : IdeleClass₂ n).out⁻¹) (z := z⁻¹) (by simp)
    rw [e, ← map_inv, ← Sht.act_act _ (multGL_mem ..) (ideleGL_mem ..), Sht.act_multGL]
  refine ⟨⟨fun c => Sht.act _ (ideleGL (base n) c.out⁻¹), fun X => (e 1 X).trans (by simp), ?_, fun X => ?_⟩, e⟩
  · intro _ _ a b X
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, e, e, e, Sht.act_act _ (ideleGL_mem ..) (ideleGL_mem ..), mul_inv_rev, map_mul]
  · exact (QuotientGroup.isQuotientMap_mk _).continuous_iff.2
      (((Sht.continuousOn_act X).comp_continuous ((continuous_ideleGL _).comp continuous_inv) fun _ => ideleGL_mem ..).congr fun z => (e z X).symm)

variable (L n) in
def shift : Action (IdeleClass₂ n) (RankOneShtuka L n) := (exists_shift L n).choose

theorem shift_mk (z : Idele (Fld (base n))) (X : Lin.Sub _ ι) : shift L n z X = Sht.act _ (ideleGL (base n) z)⁻¹ X := map_inv (ideleGL (base n)) z ▸ (exists_shift L n).choose_spec z X

theorem shift_comm (c d) (X : Lin.Sub _ ι) : shift L n c (shift L n d X) = shift L n d (shift L n c X) := by rw [← Action.mul_apply, mul_comm, Action.mul_apply]

theorem shift_flow (c t) (X : Lin.Sub _ ι) : shift L n c (Sht.flow _ _ t X) = Sht.flow _ _ t (shift L n c X) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  rw [shift_mk, shift_mk, Sht.act_flow]

theorem shift_leg₁ (c) {Z : L.Sub ι} (m : legField L (base n) Z) : shift L n c (Sht.leg₁ L _ Z) = Sht.leg₁ L _ Z := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  rw [shift_mk, Sht.act_leg₁ m]

theorem shift_leg₂ (c) {Z : L.Sub ι} (m : legField L (base n) Z) : shift L n c (Sht.leg₂ L _ Z) = Sht.leg₂ L _ (frob L (Ideles.pos c) Z) := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c
  rw [shift_mk, Sht.act_leg₂ m (inv_mem (ideleGL_mem ..)), ← log_density_ideleGL, map_inv]; rfl

variable (L n) in
def radial : SubField (RankOneShtuka L n) := ((shift L n).restrict (normOne n)).fixed

theorem radial_iff {X : Lin.Sub _ ι} : radial L n X ↔ ∀ c, Ideles.pos c = 0 → shift L n c X = X := by simp [radial]

theorem radial_shift {X : Lin.Sub _ ι} (h : radial L n X) (c) : radial L n (shift L n c X) := radial_iff.2 fun d e => by rw [shift_comm, radial_iff.1 h d e]

theorem radial_leg₁ {Z : L.Sub ι} (m : legField L (base n) Z) : radial L n (Sht.leg₁ L _ Z) := radial_iff.2 fun c _ => shift_leg₁ c m

theorem radial_leg₂ {Z : L.Sub ι} (m : legField L (base n) Z) : radial L n (Sht.leg₂ L _ Z) :=
  radial_iff.2 fun c e => by rw [shift_leg₂ c m, e, (closedFlow L).zero (legField_le_closure L _ m)]

variable (n) in
def std (s : ℝ) : GL (Fin (base n)) 𝔸 := shrink _ (s / base n).exp

@[simp] theorem density_std (s) : density (std n s) = s.exp := by
  rw [std, density_shrink (Real.exp_pos _), ← Real.exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _)]

theorem tendsto_side : Tendsto (fun s : ℝ => (s / base n).exp) atTop atTop := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (mod_cast NeZero.pos _))

theorem tendsto_std : Tendsto (std n) atTop (distant _) := tendsto_distant.2 ⟨tendsto_shrink.comp tendsto_side, .of_forall fun _ => shrink_mem _⟩

variable (L n) in
abbrev model (g : GL (Fin (base n)) 𝔸) : FarModel L (base n) := (onePoint g).model (matrices L)

def value (X : (RankOneShtuka L n).Sub ι) (s : ℝ) : L.Sub ι := (Sht.exists_values X).choose (onePoint (std n s))

variable (X : (RankOneShtuka L n).Sub ι)

theorem invariant_value (s) : invariants (constants L).incl (model L n (std n s)) (value X s) := (Sht.exists_values X).choose_spec.2 _

theorem legField_value (s) : legField L (base n) (value X s) := FarPoint.legField_invariant (invariant_value X s) fun _ => ⟨_, rfl⟩

theorem closure_value (s) : intClosure L (value X s) := legField_le_closure L _ (legField_value X s)

theorem tendsto_gap (e : FarFormula L (base n) ι) : Tendsto (fun s => e.gap (constants L).incl (model L n (std n s)) (value X s)) atTop (𝓝 (Sht.gap X e)) :=
  ((Sht.exists_values X).choose_spec.1.tendsto e).comp ((tendsto_onePoint _ rfl).comp tendsto_std)

theorem emb_rankOne (B) : (rankOne L n B).generic.emb X = ulim B.𝒰 fun i => value X (B.ξ i) := (Sht.exists_values X).choose_spec.1.emb_eq _

theorem tendsto_gap_shift (z : Idele (Fld (base n))) (e : FarFormula L (base n) ι) :
    Tendsto (fun s => e.gap (constants L).incl (model L n (ideleGL _ z * std n s)) (value (shift L n z X) s)) atTop (𝓝 (Sht.gap X e)) := by
  have := tendsto_gap (shift L n z X) (e.act (ideleGL _ z)⁻¹)
  nth_rw 2 [shift_mk] at this
  simpa only [Sht.gap_act _ (inv_mem (ideleGL_mem ..)), Formula.gap_act, FarPoint.model_act, inv_inv] using this

theorem isLinear_onePoint {g} (m : g ∈ linearGL (base n)) : (onePoint g).IsLinear :=
  (FarPoint.isLinear_iff_isLinDir m).2 ((isLinDir_linDir _ (1 : Fin (frank (base n)) → Fld (base n))).map (Algebra.ofId _ _))

theorem onePoint_ne (g : GL (Fin (base n)) 𝔸) : (onePoint g).α ≠ 0 := fun z => by
  obtain ⟨c, sum, -⟩ := exists_coord (m := base n) rfl
  simpa [show ∀ i, unitDir (base n) i = 0 by simpa [funext_iff] using z] using congr($(sum (c.symm 1)) - 1)

theorem alike_model {g α} (m : α ∈ linearAt (1 : GL (Fin (base n)) 𝔸)) (ne : α ≠ 0) (w) : Alike (model L n g w) (FarPoint.model (matrices L) ⟨g, α⟩ w) := by
  obtain ⟨β, rfl⟩ := mem_linearAt_one.1 m
  rw [Joint.linDir_eq_smul rfl β default] at ne ⊢
  exact (onePoint g).alike_smul (l := id) _ (left_ne_zero_of_smul ne) (by simp) (by simp) (by simp)

theorem exists_alike {x : FarPoint (base n)} (lin : x.IsLinear) (ne : x.α ≠ 0) :
    ∃ z, density (ideleGL _ z) = density x.g ∧ ∀ w, Alike (model L n (ideleGL _ z) w) (x.model (matrices L) w) := by
  obtain ⟨γ, mem⟩ := lin.stable.exists_linear
  obtain ⟨z, e⟩ := exists_idele mem
  refine ⟨z, by simp [e, density], ?_⟩
  rw [e, ← x.model_mul_rat _ γ]
  refine alike_model ((linearAt_of_mem mem).le (lin.mul_rat γ).2) fun zero => ne (funext fun i => ?_)
  have := x.site_mul_rat γ (γ⁻¹.1.mulVec (Pi.single i 1))
  rw [zero, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at this
  simpa [FarPoint.site, Pi.single_apply, apply_ite] using this.symm

theorem eventually_linear (P : Layout Pos (Cond (base n))) {f : FarModel L (base n) → ℝ → ℝ} {C r : ℝ} {S : Set ℝ} (compact : IsCompact S)
    (lip : ∀ δ ≥ 0, ∀ T T' s, (∀ a, Akin δ (T (P.kind a) <| P.label ·) (T' (P.kind a) <| P.label ·)) → f T s ≤ f T' s + C * δ)
    (lim : ∀ z : Idele _, Ideles.pos (z : IdeleClass₂ n) ∈ S → Tendsto (fun s => f (model L n (ideleGL _ z * std n s)) s) atTop (𝓝 r)) (lt : r < ε) :
    ∀ᶠ s in atTop, ∀ x : FarPoint (base n), x.IsLinear → x.α ≠ 0 → (density x.g).log - s ∈ S → f (x.model (matrices L)) s < ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) C
  have same {T T' : FarModel L (base n)} (h : ∀ w, Alike (T w) (T' w)) (s) : f T s ≤ f T' s := by simpa using lip 0 le_rfl T T' s fun _ => ((h _).comp _).akin
  have near (c : IdeleClass₂ n) (m : Ideles.pos c ∈ S) : ∀ᶠ q in 𝓝 c ×ˢ atTop, ∀ z : Idele _, (z : IdeleClass₂ n) = q.1 → f (model L n (ideleGL _ z * std n q.2)) q.2 < ε := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    rw [QuotientGroup.nhds_eq, prod_map_left, eventually_map]
    filter_upwards [((((continuous_ideleGL _).comp (continuous_const.div' continuous_id : Continuous (u / ·))).tendsto' u 1 (by simp)).prodMap
      ((tendsto_mul_recedingFilter (ideleGL _ u)).comp (tendsto_distant.1 tendsto_std).1)).eventually (eventually_all.2 fun a => eventually_akin_act (matrices L) P.label (P.kind a) d),
      ((lim u m).eventually_lt_const (lt_sub_comm.1 small)).prod_inr _] with ⟨y, s⟩ akin low z e
    obtain ⟨c, e⟩ := exists_mult e
    have a := same ((isLinear_onePoint (g := ideleGL _ y * std n s) (mul_mem (ideleGL_mem ..) (shrink_mem _))).alike_act (matrices L) c) s
    have b := lip δ d.le _ (model L n _) s (akin · _)
    simp only [FarPoint.model_act, Prod.map_apply, Function.comp, ← mul_assoc, ← e] at a b low
    rw [← map_inv, ← map_mul, Pi.div_apply, inv_div, div_mul_cancel] at b
    exact (a.trans b).trans_lt (lt_sub_iff_add_lt.1 low)
  filter_upwards [(eventually_swap_iff.1 ((Ideles.Facts.isCompact_preimage_pos compact).mem_nhdsSet_prod_of_forall near)).curry] with s h x lin ne mem
  obtain ⟨z, e, alike⟩ := exists_alike (L := L) lin ne
  obtain ⟨y, eq : _ = std n s⟩ := exists_idele (n := n) (shrink_mem _)
  have := h.self_of_nhdsSet (z / y : Idele _) (by simpa [← log_density_ideleGL, e, eq] using mem) _ rfl
  exact (same (alike · |>.symm) s).trans_lt (by simpa [eq] using this)

theorem eventually_gap {X} {S : Set ℝ} (compact : IsCompact S) (fix : ∀ c, Ideles.pos c ∈ S → shift L n c X = X) {e : FarFormula L (base n) ι} (lt : Sht.gap X e < ε) :
    ∀ᶠ s in atTop, ∀ x : FarPoint (base n), x.IsLinear → x.α ≠ 0 → (density x.g).log - s ∈ S → e.gap (constants L).incl (x.model (matrices L)) (value X s) < ε :=
  eventually_linear e.toLayout (f := fun T s => e.gap (constants L).incl T (value X s)) (C := 6 * e.weight) compact
    (fun δ d T T' s h => by linarith [le_of_abs_le (e.abs_gap_sub_le (constants L).incl d h (value X s))]) (fun z m => by simpa only [fix _ m] using tendsto_gap_shift X z e) lt

theorem eventually_count (t : FarTest L (base n)) (pos : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x : FarPoint (base n), x.IsLinear → x.α ≠ 0 → (density x.g).log - s ∈ ({0} : Set ℝ) → dist (x.count (matrices L) t) (genericCount (matrices L) t) < ε :=
  eventually_linear t.toLayout (f := fun T _ => dist (t.value (constants L).incl T) (genericCount (matrices L) t)) (C := t.weight) isCompact_singleton
    (fun δ _ T T' s h => by grw [mul_comm, ← t.abs_value_sub_le (constants L).incl h, add_comm]; exact dist_triangle ..)
    (fun z _ => tendsto_iff_dist_tendsto_zero.1 ((tendsto_count _ t).comp ((tendsto_onePoint _ rfl).comp ((tendsto_mul_distant (ideleGL_mem _ z)).comp tendsto_std)))) pos

end FormsAsCovers.Cover.ClassField
