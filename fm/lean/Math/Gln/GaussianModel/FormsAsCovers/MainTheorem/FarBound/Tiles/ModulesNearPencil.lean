import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.RelatedWords

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open FormsAsCovers.Bound.Flat Words Filter LinearMap

variable {G ι α : Type} {V V' : Values} {P Q : Mod ℤ V} {η γ : ℝ}

theorem eventually_solved {X : Ops G V} {Y : Ops G V'} {l : Filter α} {m : α → X.M → Y.M} (add : ∀ x y, ∀ᶠ i in l, m i (x + y) = m i x + m i y)
    (op : ∀ g x, ∀ᶠ i in l, m i (X.op g x) = Y.op g (m i x)) {p x} (mem : x ∈ X.solved p) : ∀ᶠ i in l, m i x ∈ Y.solved p := by
  have zero : ∀ᶠ i in l, m i 0 = 0 := by simpa using add 0 0
  have act (a) : ∀ x, ∀ᶠ i in l, m i (X.act a x) = Y.act a (m i x) := by
    induction a using FreeRing.induction_on <;> intro x
    next => filter_upwards [add (-x) x, zero] with i a b; simpa [b, eq_neg_iff_add_eq_zero] using a.symm
    next g => simpa using op g x
    next a b p q => filter_upwards [p x, q x, add (X.act a x) (X.act b x)] with i p q r; simp [p, q, r]
    next a b p q => filter_upwards [p (X.act b x), q x] with i p q; simp [p, q]
  obtain ⟨x, eq, rfl⟩ := Ops.mem_solved.1 mem
  have sum (a : p.ι → _) (s : Finset _) : ∀ᶠ i in l, m i (∑ j ∈ s, X.act (a j) (x j)) = ∑ j ∈ s, Y.act (a j) (m i (x j)) := by
    induction s using Finset.cons_induction with
    | empty => exact zero
    | cons j s _ h => filter_upwards [h, act (a j) (x j), add (X.act (a j) (x j)) (∑ j ∈ s, X.act (a j) (x j))] with i p q r; simp [p, q, r]
  filter_upwards [sum p.a .univ, eventually_all.2 fun k => sum (p.b k) .univ, zero] with i a b z
  exact Ops.mem_solved.2 ⟨_, fun k => by rw [← b, eq, z], a.symm⟩

variable (P Q) in
abbrev both : Mod ℤ V := ⟨P.M × Q.M, finite_prod P Q, Int.castRingHom _⟩

abbrev pencil (f : ι → P.M →ₗ[V.R] Q.M) : Ops (Option ι) V := ⟨both P Q, fun i => i.elim (inl V.R P.M Q.M) (inr V.R P.M Q.M ∘ₗ f ·) ∘ₗ fst ..⟩

theorem dim_eq (U : Submodule V.R P.M) : P.dim U = (length V).real U ⊥ := congrArg _ (length_bot U).symm

theorem length_ne (U W : Submodule V.R P.M) : length V U W ≠ ⊤ :=
  ne_top_of_le_ne_top P.finite (((length V).mono le_top bot_le).trans ((length_bot _).trans (RamanujanBound.moduleLength_congr Submodule.topEquiv)).le)

theorem codim_eq' (U : Submodule V.R P.M) : (length V).real ⊤ U = P.len - P.dim U := by
  rw [eq_sub_iff_add_eq, dim_eq, QuaternionForms.Gauge.real, QuaternionForms.Gauge.real, ← ENNReal.toReal_add (length_ne _ _) (length_ne _ _), (length V).add_of_le le_top bot_le, length_bot,
    RamanujanBound.moduleLength_congr Submodule.topEquiv]; rfl

theorem dim_map_add (f : P.M →ₗ[V.R] Q.M) (U : Submodule V.R P.M) : Q.dim (U.map f) + P.dim (U ⊓ f.ker) = P.dim U := by
  simp only [dim_eq, QuaternionForms.Gauge.real, ← ENNReal.toReal_add (length_ne _ _) (length_ne _ _), (length V).map_add_ker]

theorem dim_both (U : Submodule V.R (both P Q).M) : (both P Q).dim U = P.dim (U.map (fst ..)) + Q.dim (U.comap (inr ..)) := by
  rw [← dim_map_add (P := both P Q) (Q := P) (fst ..), ker_fst, inf_comm, ← Submodule.map_comap_eq]
  simp only [FormsAsCovers.Bound.Flat.Mod.dim, RamanujanBound.moduleLength_congr (Submodule.equivMapOfInjective (inr V.R P.M Q.M) inr_injective (U.comap (inr ..)))]

theorem act_embed {U} {W : ι → Mod ℤ V} (F : Embed U W) (i ω) (e : FreeRing G) : (F.ops i ω).act e = F.map i i (Ops.act ⟨_, ω⟩ e) := by
  induction e using FreeRing.induction_on with
  | mul a b p q => rw [map_mul, map_mul, p, q]; exact (F.map_comp ..).symm
  | _ => simp [F.map_id, *]

def AreTied (L : Set (FreeRing G)) (γ : ℝ) (X : Ops G V) (r : ℝ) (Y : Ops G V') : Prop := ∃ (U : Values) (X' Y' : Ops G U) (Γ : _), X'.Like 1 X ∧ Y'.Like r Y ∧ X'.IsApproximateGraph Y' L γ Γ

set_option maxHeartbeats 800000 in
theorem areTied {L : Set (FreeRing G)} (one : 1 ∈ L) {W : Bool → Mod ℤ V} {W' : Bool → Mod ℤ V'} {ω ω'} {o : Option L → _} {o' : Option L → _} (η0 : 0 ≤ η)
    (le : ∀ p, Ops.type ⟨W true, o⟩ p ≤ Ops.type ⟨W' true, o'⟩ p + η) (g : (W true).M →ₗ[V.R] (W false).M) (g' : (W' true).M →ₗ[V'.R] (W' false).M) (j)
    (p : ∀ e : L, Ops.act ⟨W false, ω⟩ e.1 ∘ₗ g ∘ₗ o (some ⟨1, one⟩) = g ∘ₗ o e) (p' : ∀ e : L, Ops.act ⟨W' false, ω'⟩ e.1 ∘ₗ g' ∘ₗ o' (some ⟨1, one⟩) = g' ∘ₗ o' e)
    (z : g ∘ₗ o none = 0) (z' : g' ∘ₗ o' none = 0) (back : j ∘ₗ g' ∘ₗ o' (some ⟨1, one⟩) = o' (some ⟨1, one⟩))
    (size : (W true).dim (1 - o none).range ⊔ (W false).len ⊔ (W' false).len ≤ (W false).dim (g ∘ₗ o (some ⟨1, one⟩)).range + γ - η) : AreTied L γ ⟨_, ω⟩ 1 ⟨_, ω'⟩ := by
  obtain ⟨U, F, F', τ, hom, ker⟩ := exists_embed W W' o o' le
  have comm (e) : τ ∘ₗ F.map _ _ (o e) = F'.map _ _ (o' e) ∘ₗ τ := LinearMap.ext (hom e trivial)
  set X := F.ops false ω; set Y := F'.ops false ω'
  let π : (F.obj true).M →ₗ[U.R] (X.prod Y).M := (F.map _ _ g).prod (F'.map _ _ g' ∘ₗ τ)
  have on (e) : π ∘ₗ F.map _ _ (o e) = (F.map _ _ (g ∘ₗ o e)).prod (F'.map _ _ (g' ∘ₗ o' e) ∘ₗ τ) := by rw [F.map_comp, F'.map_comp, comp_assoc, ← comm]; rfl
  set Γ := (π ∘ₗ F.map _ _ (o (some ⟨1, one⟩))).range
  have sub : Γ ≤ π.range := range_comp_le_range ..
  have top := dim_map_le (Q := (X.prod Y).space) π (F.map true true (1 - o none)).range
  rw [F.rank, ← range_comp, map_sub, comp_sub, on, z, z', map_zero, map_zero, F.map_id, zero_comp, show π ∘ₗ 1 - LinearMap.prod 0 0 = π from sub_zero π] at top
  have a : X.space.dim (Γ.map (fst ..)) = _ := .trans (by rw [← range_comp, on]; rfl) (F.rank (g ∘ₗ o (some ⟨1, one⟩)))
  have b := dim_map_le (F'.map false true j) (Γ.map (snd ..))
  rw [show (Γ.map (snd ..)).map (F'.map false true j) = (F.map _ _ (o (some ⟨1, one⟩))).range.map τ by
    rw [← range_comp, ← range_comp, ← range_comp, on, snd_prod, ← comp_assoc, ← F'.map_comp, back, comm]] at b
  have c := le_dim_map τ (F.map _ _ (o (some ⟨1, one⟩))).range
  have d := dim_map_le g (o (some ⟨1, one⟩)).range
  have e := (X.prod Y).space.dim_mono sub
  rw [F.rank] at c; rw [← range_comp] at d; rw [sup_le_iff, sup_le_iff] at size
  obtain ⟨⟨s₁, s₂⟩, s₃⟩ := size
  refine ⟨U, X, Y, Γ, F.like .., F'.like .., ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x m => ((X.prod Y).space.dim_mono (sup_le ?_ sub)).trans ?_⟩
  · linarith! [dim_map_add (P := (X.prod Y).space) (Q := X.space) (fst ..) Γ]
  · linarith! [dim_map_add (P := (X.prod Y).space) (Q := Y.space) (snd ..) Γ]
  · linarith! [(F.like false ω).len]
  · linarith! [(F'.like false ω').len]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨F.map _ _ (o (some ⟨x, m⟩)) v, (LinearMap.congr_fun (on _) v).trans (Prod.ext (.trans ?_ (Ops.IsHom.act (X := X.prod Y) (Y := X) (f := fst ..) (fun _ _ _ => rfl) ..).symm)
      (.trans ?_ (Ops.IsHom.act (X := X.prod Y) (Y := Y) (f := snd ..) (fun _ _ _ => rfl) ..).symm))⟩ <;> rw [on, act_embed]
    exacts [by rw [← p ⟨x, m⟩, F.map_comp]; rfl, by rw [← p' ⟨x, m⟩, F'.map_comp]; rfl]
  · linarith! [dim_map_le (P := (X.prod Y).space) (Q := X.space) (fst ..) Γ]

def scale (V : Values) (r : ℝ) : Values := { V with
  big :=
    { elen M := .ofReal r * V.big.elen M
      elength_zero z := by rw [V.big.elength_zero z, mul_zero]
      elength_add S e := by rw [V.big.elength_add S e, mul_add]
      elength_le_iSup_fg M := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_fg M) _
      elength_pi_le M := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_pi_le M) _
      elength_le_iSup_quot M N a z := by simpa only [ENNReal.mul_iSup] using mul_le_mul_right (V.big.elength_le_iSup_quot M N a z) _
      elength_limOne_le M f := by simpa only [ENNReal.tsum_mul_left] using mul_le_mul_right (V.big.elength_limOne_le M f) _ } }

def scaled (X : Ops G V) (r : ℝ) : Ops G (scale V r) :=
  ⟨@FormsAsCovers.Bound.Flat.Mod.mk _ _ _ X.M X.space.group X.space.module (ENNReal.mul_ne_top ENNReal.ofReal_ne_top X.space.finite) X.space.act, X.op⟩

theorem like_scaled (X : Ops G V) {r : ℝ} (p : 0 ≤ r) : (scaled X r).Like r X := ⟨funext fun _ => ENNReal.toReal_ofReal_mul _ _ p, fun _ => id⟩

end FormsAsCovers.Summit.Far.Tiles
