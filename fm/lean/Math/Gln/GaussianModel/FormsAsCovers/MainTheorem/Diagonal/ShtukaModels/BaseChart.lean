import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaCompositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Hom
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.RankIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Ratio

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open scoped Pointwise Grand.Volume

namespace Diagonal.True

variable {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] {d : ℕ}

theorem generated_of_field {s t : Set F} (h : ∀ a ∈ s, Powers.Generated K t a) {a} (m : a ∈ field s) : Powers.Generated K t a :=
  field_le (S := ⟨⟨⟨⟨{a | Powers.Generated K t a}, .mul⟩, map_one (emb K F) ▸ .const 1⟩, .add, map_zero (emb K F) ▸ .const 0⟩,
    fun h => by simpa using Powers.Generated.mul (.const (-1)) h⟩) ⟨IsSeqClosed.isClosed fun _ _ => .lim, fun h => .inv h (Units.inv_mul _)⟩ h m

theorem isRatio_scalar (X : Variety K E d) (φ) : IsRatio X.toPads {X.x φ} := fun ε q => by
  obtain ⟨θ, z, h⟩ := (Robustness.Bridge.exists_precision (K' := K) (F := X.F) q).exists_gt
  obtain ⟨c, c0, le⟩ := X.absorbs φ
  obtain ⟨t, big⟩ := exists_rat_gt c
  have t0 : 0 < t := mod_cast c0.trans big
  obtain ⟨v, v0, stable⟩ := X.axioms.stable t t0
  refine ⟨_, X.polytope.ratCast_smul t0.le, (((stable v v0).eventually_const_le (u := 1 - θ) (by simp [v0.ne', z])).and (X.mem_grid φ)).mono fun i ⟨rich, m⟩ =>
    h (finite_singleton _) (X.finite_pad ..) (X.finite_pad ..) (mul_pos (mod_cast X.κ_pos i) v0) ((excess_le_norm (y := 0) (tens_subset.2 ?_)).trans_lt (by simpa)) rich⟩
  rintro _ rfl _ ⟨_, ⟨ψ, k, rfl⟩, b, j, rfl⟩
  refine Submodule.mem_sup_left (Submodule.subset_span ⟨_, ⟨_, ⟨φ + ψ, ⟨add_mem m k.1, fun G => ?_⟩, rfl⟩, b, j, rfl⟩, ?_⟩)
  · rw [map_add]; exact add_le_add ((le G).trans (mul_le_mul_of_nonneg_right big.le (X.H_nonneg G))) (k.2 G)
  beta_reduce; rw [AddChar.map_add_eq_mul, mul_assoc, map_mul, show od (X.x φ) = ev (X.x φ) from (X.smul_x ..).trans (X.smul_x ..).symm]

end Diagonal.True

namespace Source

variable {d e : ℕ} (W : Source e)

structure Small where
  V : Submodule ℚ W.E
  𝒮 : Variables W.K (Op W.Ω) V
  chart : Chart W.K 𝒮.G V e
  x (ψ) : chart.x ψ = 𝒮.x ψ
  numbers : chart.numbers = W.numbers.comap V.subtype.toAddMonoidHom
  shaped (m : ℕ) : ∀ᶠ i in late, Shaped 𝒮.x (fun t => W.Thin (1 / (m + 1)) (Prod.map Subtype.val id '' t)) (chart.base i)
  narrow : ∃ S : Set (Op W.Ω), Powers.Generates W.K S ∧ ∀ s ∈ S, ∀ δ > 0, ∃ t : ℚ, 0 < t ∧ IsNarrow (chart.pads W.K) ((t : ℝ) • chart.H) δ {emb _ 𝒮.G s}

set_option maxHeartbeats 800000 in
theorem nonempty_small [NeZero e] (gen : ∀ j, HasGenerators (W.𝓕 j).k) (top : ⨆ j, (W.𝓚.emb j).range = ⊤) : Nonempty W.Small := by
  obtain ⟨⟨A, -⟩, S, count, gen⟩ := And.intro (exists_piece (W := W) ∅ countable_empty) (W.𝓚.exists_generates gen (by simp [top]))
  choose P p big push using A.big
  have := A.chart.finite
  have pos : 0 < Volume.vol A.chart.numbers A.chart.H := A.chart.variety.vol_pos.trans_eq (A.chart.vol_eq A.chart.polytope)
  rw [A.numbers, Vol.vol_comap _ _ A.chart.polytope] at pos
  simp only [A.sum, Finset.sum_apply, push, ← Finset.sum_fn] at pos
  have nonneg (j) : 0 ≤ P j := fun G => ((A.nonneg j _).trans_eq (push j (G.comp (Pi.evalAddMonoidHom _ j)))).trans_eq (congrArg (P j) (AddMonoidHom.ext fun _ => by simp))
  choose Y y bd using fun j => (W.𝓕 j).isUnits.exists_fills (W.𝓕 j).stable (p j) (nonneg j)
  obtain ⟨𝒮⟩ : Nonempty (Variables W.K (Op W.Ω) A.V) := inferInstance
  obtain ⟨X, num, sum, _, ⟨covers, same, even, shaped⟩, -, narrow⟩ := W.𝓚.exists_variety_on W.𝓢 W.dim (fun j => ⟨P j, p j, nonneg j, big j, Y j, y j, bd j⟩) (NeZero.pos e)
    A.V.subtype.toAddMonoidHom A.polytope A.nonneg (A.sum ▸ A.chart.absorbs) push pos 𝒮.scalar 𝒮.adjoins
    ((countable_iUnion fun j => (count j).image (ofFEmb (W.𝓚.emb j))).image fun s => {(0, s)})
    (good := fun m t => W.Thin (1 / (m + 1)) (Prod.map Subtype.val id '' t)) fun m => ⟨1 / (m + 1) / 3, by positivity, eventually_thin A.V (by positivity)⟩
  obtain ⟨C, unit, num', sum', -, -, shaped', narrow'⟩ := exists_chart_of_receives 𝒮.adjoins covers same even
  refine ⟨A.V, 𝒮, C, unit, num'.trans num, fun m => (shaped m).mono fun _ => shaped', _, gen, fun s m δ q => ?_⟩
  obtain ⟨⟨j, a, -, rfl⟩, η, z, narrow⟩ := And.intro (mem_iUnion.1 m) (narrow δ q)
  obtain ⟨b, tiny⟩ := W.𝓚.eventually_tinySet j {a} z
  refine ⟨max b 1, by positivity, ?_⟩
  simpa [sum', sum, Finset.smul_sum, term] using narrow' (narrow _ ⟨_, m, rfl⟩ (finite_singleton _) (fun _ => max b 1) (fun _ => by positivity)
    ((thinFor_image A.V _ _ _).1 (by simpa using! thinFor_zero (W := W) (tiny (a := fun _ => max b 1) (fun _ => by positivity) (le_max_left ..)))).2 _
      ((IsPolytope.sum (s := .univ) fun j _ => A.polytope j).ratCast_smul (zero_le_one.trans (le_max_right b 1)))
      (fun G => by simp [weighted, push, Finset.mul_sum, Powers.lift]) ⟨_, one_pos.trans_le (le_max_right b 1), le_rfl⟩)

namespace Small

variable {W} (C : W.Small) {W' : Source d} (f : W.Hom W')

theorem exists_hom : ∃ i : C.𝒮.G →ₒ W'.F, (∀ a, i (emb _ _ a) = emb (Op W'.Ω) _ (ofFEmb f.emb a)) ∧ ∀ ψ, i (C.𝒮.x ψ) = W'.x (f.exp ψ) :=
  let ⟨i, a, b⟩ := C.𝒮.lift (y := W.x.compAddMonoidHom C.V.subtype.toAddMonoidHom) (W.scalars.scalar · ·.1) (Cover.Model.isFree_iff.1 (adjoins C.V).free)
  ⟨f.change.hom.comp i, by simp [a], by simp [b]⟩

def Field (_ : W.Hom W') : Type := C.𝒮.G

instance : OpField (C.Field f) := C.𝒮.field
instance : Consts (C.Field f) W'.F := ⟨(C.exists_hom f).choose⟩
instance : Consts W'.K (C.Field f) := ⟨(emb W.K C.𝒮.G).comp (Prime.exists_inverse _ f.onto).choose⟩

theorem const (a) : emb W'.K (C.Field f) (f.change.j a) = emb W.K C.𝒮.G a := congrArg (emb W.K C.𝒮.G) ((Prime.exists_inverse _ f.onto).choose_spec.2 a)

instance : HasPoints W'.K (C.Field f) :=
  let _ : Consts W'.K C.𝒮.G := ⟨emb W'.K (C.Field f)⟩; Prime.hasPoints_of_onto (F := C.𝒮.G) _ f.onto (C.const f)

def change : Change W.K C.𝒮.G W'.K (C.Field f) := ⟨f.change.j, .id _, (C.const f · |>.symm), f.onto.forall.2 fun a _ _ q =>
  ⟨a, by simp [q.le], fun _ _ => (C.const f a).symm ▸ le_add_of_nonneg_right q.le⟩⟩

theorem emb_compatibility (a) : emb (C.Field f) W'.F ((C.change f).hom (emb _ _ a)) = emb (Op W'.Ω) _ (ofFEmb f.emb a) := (C.exists_hom f).choose_spec.1 a
theorem emb_x (ψ) : emb (C.Field f) W'.F ((C.change f).hom (C.𝒮.x ψ)) = W'.x (f.exp ψ) := (C.exists_hom f).choose_spec.2 ψ

theorem tower : ∀ a, emb (C.Field f) W'.F (emb W'.K _ a) = emb W'.K W'.F a := f.onto.forall.2 fun a => by
  rw [← f.change.const, ← W.scalars.adjoins.1, f.change_emb, ← C.emb_compatibility, C.𝒮.adjoins.1, (C.change f).const]; rfl

theorem consts_subset : range (emb W'.K W'.F) ⊆ range (emb (C.Field f) W'.F) := range_subset_iff.2 fun a => ⟨_, C.tower f a⟩

instance : Serves (C.Field f) W'.F := ((swaps_range W'.K W'.F).mono (C.consts_subset f)).serves (.id _)

theorem range_le {s : Set W'.F} (a : ∀ a, emb (Op W'.Ω) _ (ofFEmb f.emb a) ∈ s) (b : ∀ ψ : C.V, W'.x (f.exp ψ) ∈ s) : range (emb (C.Field f) W'.F) ⊆ field s :=
  range_subset_iff.2 fun z => map_mem_field ((emb (C.Field f) W'.F).comp (C.change f).hom)
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> apply subset_field <;> simp only [comp_apply, emb_compatibility, emb_x, a, b]) (Variables.mem_field C.𝒮 z)

theorem ratio {N : Set (C.Field f)} (fin : N.Finite) : IsRatio ((C.chart.map (C.change f)).pads W'.K) N := by
  obtain ⟨S, gen, narrow⟩ := C.narrow
  let i := (C.change f).hom.comp (emb (Op W.Ω) _)
  refine image_id N ▸ Powers.Generates.ratio (X := (C.chart.map (C.change f)).variety) (S := i '' S ∪ range (C.chart.map (C.change f)).x) (fun z => ?_) (.id _) (fun _ => rfl) ?_ fin
  · refine generated_of_field (F := C.Field f) ?_ (Variables.mem_field C.𝒮 z)
    rintro _ (⟨a, rfl⟩ | ⟨ψ, rfl⟩); swap; exact .mem (.inr ⟨ψ, C.x ψ⟩)
    show Powers.Generated _ _ (i a)
    induction gen a with
    | mem m => exact .mem (.inl ⟨_, m, rfl⟩)
    | const a => rw [comp_apply, C.𝒮.adjoins.1, (C.change f).const]; exact .const _
    | copy g _ h => rw [map_smul]; exact h.copy g
    | add _ _ a b => rw [map_add]; exact a.add b
    | mul _ _ a b => rw [map_mul]; exact a.mul b
    | inv _ e h => exact h.inv (by rw [← map_mul, e, map_one])
    | lim _ t h => exact .lim h ((i.continuous.tendsto _).comp t)
  rintro _ (⟨s, m, rfl⟩ | ⟨ψ, rfl⟩)
  · exact isRatio_of_narrow _ (finite_singleton _) fun δ q => (narrow s m δ q).imp fun _ => .imp_right fun h => by simpa using! C.chart.isNarrow_map (C.change f) h
  exact isRatio_scalar (C.chart.map (C.change f)).variety ψ

theorem eventually_base : ∀ᶠ B in W'.pieces, (∀ ψ : C.V, f.exp ψ ∈ B.V) →
    Tendsto (emb (C.Field f) W'.F '' (C.chart.map (C.change f)).base ·) late (B.chart.variety.sections 0) := by
  choose g h using fun m => skolem.1 (C.shaped m)
  choose t h using fun m => skolem.1 (h m)
  refine (W'.pieces_narrows (countable_range fun p => f.term '' (Prod.map Subtype.val id '' t.uncurry p))).mono fun B narrows mem U u => ?_
  obtain ⟨δ, q, k⟩ := narrows.sections (B.chart.variety.eventually_span u)
  obtain ⟨η, q, thin⟩ := f.exists_thin q
  obtain ⟨m, l⟩ := exists_nat_one_div_lt q
  refine (h m).mono fun i ⟨a, sub⟩ => k _ ⟨(m, i), rfl⟩ (forall_mem_image.2 (forall_mem_image.2 fun p _ => mem p.1)) (thin _ (a.mono l.le)) (g m i) _
    (((C.chart.finite_base i).image _).image _) ?_
  rintro _ ⟨_, ⟨_, ⟨s, k, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨p, k, e : _ = _ • s⟩ := sub ⟨s, k, rfl⟩
  refine Submodule.subset_span ⟨_, ⟨_, ⟨p, k, rfl⟩, rfl⟩, ?_⟩
  beta_reduce; rw [← map_smul, ← map_smul, ← e, term, term, map_mul, map_mul, emb_x, emb_compatibility]; rfl

end Small

theorem exists_lead {W : Source e} {W' : Source d} {f} (h : GaussianTensorProducts.Product.Transfer.Leads W.numbers W'.numbers f) {Z H} (z : IsPolytope Z) (z0 : 0 ≤ Z) (p : IsPolytope H)
    (p0 : 0 ≤ H) (big : 0 < W.numbers.num (.of Z ^ e)) (pos : 0 < W'.numbers.num (.of H ^ d)) :
    ∃ c > 0, ∀ᶠ b : ℕ in atTop, c * b ^ e ≤ |W'.numbers.num (.of (H + (b : ℝ) • fun G => Z (G.comp f)) ^ d)| := by
  obtain ⟨_, ⟨R, r, r0, rfl⟩, c, c0, lim⟩ := h
  have ruzsa := (⟨.id _, id, fun _ _ _ _ => rfl⟩ : Link id W'.𝓚 W'.𝓚).isRuzsa W'.𝓢 W'.𝓢 (fun _ _ _ => rfl) W'.dim W'.dim H R
  rw [show expMap W'.𝓕 id = .id _ from AddMonoidHom.ext Finset.univ_sum_single] at ruzsa
  obtain ⟨a, a0, small⟩ := exists_pos_mul_lt (mul_pos c0 big) (|W'.numbers.num ((.of H + .of R) ^ d)| / W'.numbers.num (.of H ^ d))
  refine ⟨a, a0, (((lim ⟨Z, z, z0, rfl⟩).eventually_const_lt small).and (eventually_gt_atTop 0)).mono fun b ⟨l, _⟩ => le_of_not_gt fun o => ?_⟩
  have q := (z.comp f).ratCast_smul b.cast_nonneg
  have := ruzsa _ p r q p0 r0 (smul_nonneg (by simp) fun _ => z0 _) pos
  rw [Rat.cast_natCast] at this q
  rw [Chow.of_add p.toric q.toric] at o
  simp only [Chow.map_id, AlgHom.id_apply] at this
  rw [lt_div_iff₀ (by positivity), GaussianTensorProducts.Product.Transfer.top, Chow.map_of _ z.toric, ← Rat.cast_natCast (α := ℝ) b, ← Chow.of_smul (z.comp f).toric,
    Rat.cast_natCast, add_comm (Chow.of (_ • _))] at l
  refine (l.trans_le this).not_ge ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_div, abs_of_pos pos]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right o.le pos.le) (abs_nonneg _)).trans_eq (by ring)

end Source
end FormsAsCovers.Summit
