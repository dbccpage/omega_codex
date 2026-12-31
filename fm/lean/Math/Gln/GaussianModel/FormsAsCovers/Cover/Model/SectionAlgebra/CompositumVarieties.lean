import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars
import Gln.GaussianModel.FormsAsCovers.Cover.Model.AutomorphismAction
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Maps

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact vol single)
open Grand.Variety (late ev od emb Consts)
open scoped Pointwise Grand.Volume
noncomputable section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J E E' : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Powers.Flow k}
  {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) [AddCommGroup E] [AddCommGroup E'] (f : E →+ ∀ j, (𝓕 j).E) {d : ℕ} {δ : ℝ}

local notation "K" => Op k.lin

variable (𝓚) in
def Thin (δ : ℝ) (t : Set (E × Op Ω)) : Prop := t.Finite ∧ ∀ᶠ n in late, 𝓚.smallness.TinySet δ ((fun p => ev (𝓚.units f p.1 n) * od p.2) '' t)

variable {f} in
theorem exists_thin {f' : E' →+ ∀ j, (𝓕 j).E} {σ : SitedFieldEmbedding Ω Ω} {g : E → E'} (small : Tendsto (image σ) 𝓢.counter.small 𝓢.counter.small)
    (mono : ∀ {ψ a}, (𝓚.monos 𝓢).Mono (f ψ) a → (𝓚.monos 𝓢).Mono (f' (g ψ)) (OpHom.ofFEmb σ ∘ a)) (pos : 0 < δ) :
    ∃ η > 0, ∀ θ ≤ η, ∀ t, Thin 𝓚 f θ t → Thin 𝓚 f' δ (Prod.map g (OpHom.ofFEmb σ) '' t) := by
  refine (𝓢.exists_tiny (small.eventually (Vol.eventually_sub (𝓢.eventually_tiny (𝓚.isRow R) pos)))).imp fun η => .imp_right fun h θ le t ⟨fin, tiny⟩ => ⟨fin.image _, ?_⟩
  lift t to Finset (E × Op Ω) using fin
  let a (p : E × Op Ω) := (single fun n => ev (𝓚.units f' (g p.1) n)) * single fun _ : ℕ => od (OpHom.ofFEmb σ p.2)
  refine Eventually.mono (h (1 ⊔ fun n => t.image fun p => ev (𝓚.units f p.1 n) * od p.2) le_sup_left (tiny.mono fun n ⟨X, A, r, o, s, t⟩ =>
    ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) (mod_cast s)), 𝓚.smallness.mono t le⟩) (1 ⊔ t.sup a) le_sup_left
      (.sup (.of_le fun n => Finset.one_subset.2 (Finset.mem_image.2 ⟨1, by simp, map_one _⟩)) (.finsetSup fun p m => ?_))) fun n x => x.subset ?_
  · have apart (b : ℕ → Op Ω) (c : Op Ω) : Volume.Apt (single (ev <| b ·)) (single fun _ => od c) := ⟨fun n => sep_single.2 (Variety.evenEmbedding_apart_oddEmbedding ..)⟩
    refine (((𝓚.monos 𝓢).sub (Variety.mono_move (𝓚.mono_units 𝓢 f' (g p.1)) TestsBoundedBy.even)
      (Variety.mono_move (mono (𝓚.mono_units 𝓢 f p.1)) TestsBoundedBy.even)).mul_right (apart ..) (apart ..)).trans (.of_le fun n => ?_)
    exact (Finset.singleton_mul_singleton ..).trans_subset (Finset.singleton_subset_iff.2 (Finset.mem_image.2
      ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ m), show _ = ev (OpHom.ofFEmb σ _) * _ by simp⟩))
  rintro _ ⟨_, ⟨p, m, rfl⟩, rfl⟩
  exact Finset.mem_union_right _ (Finset.le_sup (f := a) m n (Finset.mul_mem_mul (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)))

variable [Module ℚ E] (e : 𝓢.D = d) (𝒮 : Scalars (Op Ω) E (Op k.lin))

structure Chart (V : Submodule ℚ E) where
  X : Variety K V d
  numbers : X.numbers = (𝓚.numbers 𝓢 e).comap (f.comp V.subtype.toAddMonoidHom)
  [consts : Consts (Op Ω) X.F]
  hom : 𝒮.G →ₒ X.F
  onto : Function.Surjective hom
  unit (ψ : V) : hom (𝒮.x ψ) = X.x ψ
  old (s) : hom (emb (Op Ω) _ s) = emb _ _ s
  const (a) : hom (emb K _ a) = emb _ _ a
  shaped (m : ℕ) : ∀ᶠ i in late, Shaped X.x (Thin 𝓚 (f.comp V.subtype.toAddMonoidHom) (1 / (m + 1))) (X.base i)

attribute [instance] Chart.consts

theorem exists_chart (dim : 0 < d) (V : Submodule ℚ E) [Module.Finite ℚ V] {Q} (q : IsPolytope Q) (big : 0 < vol ((𝓚.numbers 𝓢 e).comap (f.comp V.subtype.toAddMonoidHom)) Q)
    {u : E → ℕ → Op Ω} (mono : ∀ ψ, (𝓚.monos 𝓢).Mono (f ψ) (u ψ)) {α : Type} [Countable α] (t : α → Set (V × Op Ω)) : ∃ A : Chart 𝓢 f e 𝒮 V, A.X.Covers late (u ·.1) ∧
      ∀ r > (0 : ℚ), ∀ ε > 0, ∃ δ > 0, ∀ a, Thin 𝓚 (f.comp V.subtype.toAddMonoidHom) δ (t a) → IsNarrow A.X.toPads ((r : ℝ) • A.X.H) ε (term A.X.x '' t a) := by
  obtain ⟨c, units, same, -, σ⟩ := 𝓚.exists_sizes 𝓢 e dim (f.comp V.subtype.toAddMonoidHom) (x := 𝒮.x.compAddMonoidHom V.subtype.toAddMonoidHom) (𝒮.scalar · ·.1)
    ⟨𝒮.adjoins.tower, isFree_iff.2 fun _ _ _ inj => isFree_iff.1 𝒮.adjoins.free (Subtype.val_injective.comp inj)⟩
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  let b := Module.finBasis ℚ V
  have poly : IsPolytope (Q ⊔ fun G => ∑ i, |G (b i)|) := q.sup (by fun_prop)
  obtain ⟨X, num, H, _, ⟨covers, same', -, shaped⟩, narrow⟩ := Vol.exists_cover σ t poly (fun ψ => ⟨‖⇑(b.repr ψ)‖ + 1, by positivity, fun G => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left le_sup_right (by positivity))
      nth_rw 1 [← b.sum_repr ψ, map_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm (b.repr ψ) i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]⟩)
    (big.trans_le (Volume.vol_mono _ q poly le_sup_left)) (u := (u ·.1)) (mono ·.1) (good := fun m => Thin 𝓚 (f.comp V.subtype.toAddMonoidHom) (1 / (m + 1))) fun m => by
      have p : (0 : ℝ) < 1 / (m + 1) / 3 := by positivity
      obtain ⟨γ, assoc⟩ := Variety.exists_assoc
      refine ⟨_, p, fun s => (σ.cauchy (s.finite_toSet.image fun ψ => (ψ, c.u (-ψ))) (Set.forall_mem_image.2 fun _ _ => c.mono _) p).mono fun i h R r =>
        ⟨s.finite_toSet.image2 _ (σ.finite r), h.mono fun n h => ?_⟩⟩
      rw [← tiny, ← units]
      refine σ.mono γ (σ.tens h r) ?_
      rintro _ ⟨_, ⟨ψ, a, z, b, rfl⟩, rfl⟩
      exact ⟨_, Variety.mul_mem_tens ⟨_, ⟨ψ, a, rfl⟩, rfl⟩ b, by simp [assoc, mul_assoc]⟩
  obtain ⟨h, onto, unit, old⟩ := same.trans same'
  refine ⟨⟨X, num, h, onto, unit, old, fun a => by rw [← 𝒮.adjoins.tower, old, covers.adjoins.tower], shaped⟩, covers, fun r pos ε e0 => ?_⟩
  obtain ⟨η, η0, le⟩ := exists_rat_btwn e0
  have one := X.polytope.ratCast_smul pos.le
  have v0 : 0 < min (vol ((𝓚.numbers 𝓢 e).comap (f.comp V.subtype.toAddMonoidHom)) ((r : ℝ) • X.H)) 1 := lt_min (by
    rw [Vol.vol_smul _ X.polytope, H]; exact mul_pos (by positivity) (big.trans_le (Volume.vol_mono _ q poly le_sup_left))) one_pos
  obtain ⟨W, fills⟩ := c.fill (one.add one)
  obtain ⟨δ, δ0, small⟩ := σ.exists_small (one.add one) fills (mul_pos v0 (half_pos η0))
  refine ⟨δ, δ0, fun a thin => ((narrow _ r η σ δ one pos (H ▸ le_rfl) (mod_cast η0) δ0 ⟨W, fills, fun Z a b => (small Z a b).mono fun j l => ?_⟩).1 a thin.1
    (by rw [tiny, units]; exact thin.2)).mono le.le⟩
  refine (Variety.excess_mono (mul_le_mul_of_nonneg_left (min_le_left _ 1) j.κ.cast_nonneg) subset_rfl subset_rfl).trans
    (le_of_mul_le_mul_left ((Variety.mul_excess_le v0 (min_le_right ..) _).trans ?_) v0)
  rwa [one_mul, mul_one]

structure Twist (σ : SitedFieldEmbedding Ω Ω) (g : E →+ E) (γ : 𝒮.G →ₒ 𝒮.G) : Prop where
  small : Tendsto (image σ) 𝓢.counter.small 𝓢.counter.small
  mono {ψ a} : (𝓚.monos 𝓢).Mono (f ψ) a → (𝓚.monos 𝓢).Mono (f (g ψ)) (OpHom.ofFEmb σ ∘ a)
  const (a) : γ (emb K _ a) = emb _ _ a
  old (a) : γ (emb (Op Ω) _ a) = emb _ _ (OpHom.ofFEmb σ a)
  unit (ψ) : γ (𝒮.x ψ) = 𝒮.x (g ψ)

variable {𝓢 f e 𝒮}

def Chart.Maps (γ : 𝒮.G → 𝒮.G) (g : E → E) {V V'} (A : Chart 𝓢 f e 𝒮 V) (B : Chart 𝓢 f e 𝒮 V') : Prop := ∃ (i : A.X.F →ₒ B.X.F) (j : V →+ V'),
  (∀ s, i (A.hom s) = B.hom (γ s)) ∧ (∀ ψ, (j ψ).1 = g ψ) ∧ ∀ {D s}, s ∈ A.X.𝒜 D → UltraPower.map late i s ∈ B.X.𝒜 fun G => D (G.comp j)

theorem exists_larger (dim : 0 < d) {Q} (q : IsPolytope Q) (big : 0 < vol ((𝓚.numbers 𝓢 e).comap f) Q) {u : E → ℕ → Op Ω} (mono : ∀ ψ, (𝓚.monos 𝓢).Mono (f ψ) (u ψ))
    (χ : E) {σ g γ} (h : Twist 𝓢 f 𝒮 σ g γ) {β : Type} [Finite β] {V : β → _} (A : ∀ b, Chart 𝓢 f e 𝒮 (V b)) :
    ∃ (V : _) (B : Chart 𝓢 f e 𝒮 V), χ ∈ V ∧ B.X.Covers late (u ·.1) ∧ ∀ b, (A b).Maps γ g B := by
  obtain ⟨s, ne, rfl⟩ := q
  obtain ⟨W, fg, mem, sub, le⟩ : ∃ W : Submodule ℚ E, W.FG ∧ χ ∈ W ∧ (∀ ψ : s, ψ.1 ∈ W) ∧ ∀ b (ψ : V b), g ψ ∈ W :=
    ⟨.span ℚ (insert χ s) ⊔ ⨆ b, (V b).map g.toRatLinearMap, .sup (Submodule.fg_span (Set.toFinite _))
      (Submodule.fg_iSup _ fun b => (Module.Finite.iff_fg.1 (A b).X.finite).map _), Submodule.mem_sup_left (Submodule.subset_span (by simp)),
      fun _ => Submodule.mem_sup_left (Submodule.subset_span (by simp)), fun b ψ => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem b ⟨ψ, ψ.2, rfl⟩)⟩
  have := Module.Finite.iff_fg.2 fg
  let j (b) : V b →+ W := (g.comp (V b).subtype.toAddMonoidHom).codRestrict _ (le b)
  choose p shaped using fun b m => skolem.1 ((A b).shaped m)
  choose t shaped using fun b m => skolem.1 (shaped b m)
  have q : IsPolytope fun G : Val W => s.attach.sup' ne.attach fun ψ => G ⟨ψ, sub ψ⟩ := .fun_finsetSup' _ fun _ _ => by fun_prop
  obtain ⟨B, covers, narrow⟩ := exists_chart 𝓢 f e 𝒮 dim W q (big.trans_eq <| by
    rw [Vol.vol_comap _ _ q, Vol.vol_comap _ _ ⟨s, ne, rfl⟩]
    exact congrArg _ (funext fun G => eq_of_forall_ge_iff (by simp))) mono fun a : β × ℕ × ℕ => Prod.map (j a.1) (OpHom.ofFEmb σ) '' t a.1 a.2.1 a.2.2
  refine ⟨W, B, mem, covers, fun b => ?_⟩
  obtain ⟨inv, back⟩ := Laurent.Generates.exists_factor (generates_of_dense denseRange_id) (.id _) (A b).hom (A b).onto
  obtain ⟨i, eq⟩ : ∃ i : (A b).X.F →ₒ B.X.F, ∀ s, i ((A b).hom s) = B.hom (γ s) :=
    ⟨(B.hom.comp γ).comp inv, fun s => congrArg (B.hom.comp γ) ((A b).hom.injective (DFunLike.congr_fun back _))⟩
  have unit (ψ) : i ((A b).X.x ψ) = B.X.x (j b ψ) := by rw [← (A b).unit, eq, h.unit]; exact B.unit (j b ψ)
  refine ⟨i, j b, eq, fun _ => rfl, Powers.map_mem (A b).X.axioms B.X.axioms i (fun a => by rw [← (A b).const, eq, h.const, B.const]) <| tendsto_image_pad i unit <|
    tendsto_of_isNarrow (fun _ => ((A b).X.finite_base _).image _) fun r r0 ε e0 => ?_⟩
  obtain ⟨δ, δ0, narrow⟩ := narrow r r0 ε e0
  obtain ⟨η, η0, thin⟩ := exists_thin 𝓢 (f := f.comp (V b).subtype.toAddMonoidHom) (f' := f.comp W.subtype.toAddMonoidHom) (g := j b) h.small h.mono δ0
  obtain ⟨m, l⟩ := exists_nat_one_div_lt η0
  exact (shaped b m).mono fun n ⟨x, sub⟩ => (narrow (b, m, n) (thin _ l.le _ x)).image i unit (fun s => by rw [← (A b).old, eq, h.old, B.old]) sub

end
end FormsAsCovers.Cover.Model
