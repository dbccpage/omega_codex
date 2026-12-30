import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.QuotientBoxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaThickDiagonal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePowerClasses
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Rays

noncomputable section

namespace FormsAsCovers.Summit

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Filter Topology Set FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True OpHom
open Grand.Variety hiding Term
open Grand.Count (sysMap)
open FormsAsCovers.Blur.True (ground Close)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {n d : ℕ} [HasField n] [NeZero n] (𝓖 : Grand.Setting L n) {δ η : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Volume.Exact k] {φ : Powers.Flow k} {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor}

theorem _root_.Grand.Variety.Cover.Tiny.weaken {H : Count.Sizes k} {R} (l : δ ≤ η) : Variety.Cover.Tiny H δ R → Variety.Cover.Tiny H η R
  | ⟨X, S, r, s, x, t⟩ => ⟨X, S, r, s, x, t.trans l⟩

theorem _root_.Grand.Variety.Cover.Tiny.isFinite {H : Count.Sizes k} {R} : Variety.Cover.Tiny H δ R → R.Finite | ⟨_, _, r, s, _⟩ => r.finite.subset s

theorem Diagonal.True.row_op (𝓚 : Compositum 𝓕 φ) {j X S} : Variety.Cover.Row (𝓕 j).k X S → Variety.Cover.Row k (sysMap (𝓚.emb j) X) (𝓚.op j '' S) :=
  fun ⟨Q, A, q, r, o, e⟩ => ⟨_, _, Robustness.Bridge.over_const (𝓚.const j) q, map_mul (sysMap (𝓚.emb j)) X Q ▸ rep_emb (𝓚.const j) r,
    Finset.mem_image.2 ⟨1, o, map_one _⟩, by rw [Finset.coe_image, e]⟩

theorem Diagonal.True.exists_ray {𝓕 : Factor} (𝓚 : Compositum (fun _ : Unit => 𝓕) φ) (q : 0 < η) (p : 0 < δ) : ∃ C > 0, ∃ γ > 0, ∀ N, Variety.Cover.Tiny 𝓕.H γ N →
    ∃ A, ∃ μ ≥ 1, Variety.Cover.Tiny 𝓕.H δ A ∧ 1 - η ≤ excess (Op k.lin) μ (𝓚.op () '' A) ∅ ∧
      excess (Op k.lin) (C * μ) (tens (insert 1 (𝓚.op () '' N)) (𝓚.op () '' A)) ∅ ≤ η := by
  obtain ⟨T, T0, e, C, C0, h⟩ := hasRays (fun _ : Unit => 𝓕) η q δ p 1
  refine ⟨C, C0, (max T 1)⁻¹, by positivity, fun N ⟨X, S, row, sub, x, small⟩ => ?_⟩
  obtain ⟨μ, one, m, V, v, triv, rich, size, few⟩ := h 𝓚 (Volume.Exact.rich k) (fun _ => X) fun _ => ⟨x, by
    grw [𝓕.H.tilt_le_max X T0.le, small, mul_inv_cancel₀ (by positivity)]⟩
  obtain ⟨A, r, o, -⟩ := Powers.Fraction.exists_row (size ()).over ∅
  replace r : Variety.Cover.Row 𝓕.k _ A := let ⟨_, Q, q, r⟩ := r; ⟨Q, A, q, r, o, rfl⟩
  have up {X} (x : Sys.Over X 𝓕.k ⊤) := over_emb (𝓚.const ()) x
  simp only [Compositum.prod_apply, Fintype.prod_unique] at rich few
  refine ⟨A, μ, one, ⟨_, _, r, le_rfl, (size ()).over, (size ()).le zero_le_one⟩, ?_, ?_⟩
  · rw [(row_op 𝓚 r).excess_eq (up (size ()).over) (by positivity), le_div_iff₀ (by positivity)]
    refine le_trans (by simpa using rich 0) (b := (sysMap (𝓚.emb ()) (V 0 ())).hull k μ) ?_
    rw [← mul_one (Finset.prod ..), ← one_pow (M := Unit → Sys 𝓕.F) (2 ^ m), ← triv m le_rfl, ← Finset.prod_range_succ (fun l => V l ^ 2 ^ l), Finset.prod_range_succ', pow_zero, pow_one,
      Pi.mul_apply, map_mul]
    exact Count.hull_le_mul_left (Volume.Exact.rich k) (up (v 0 ())) (up (Finset.prod_induction _ (fun X : Unit → Sys 𝓕.F => (X ()).Over 𝓕.k ⊤) (fun _ _ => .mul) .one
      fun _ _ => (v _ ()).pow _)) (by positivity)
  grw [insert_subset (row_op 𝓚 row).one_mem (image_mono sub), ((row_op 𝓚 row).tens (row_op 𝓚 r)).excess_eq ((up x).mul (up (size ()).over)) (by positivity),
    div_le_iff₀ (by positivity), ← map_mul]
  exact few

end

theorem Diagonal.True.exists_isRay (q : 0 < η) (p : 0 < δ) :
    ∃ C > 0, ∃ γ > 0, ∀ N, Variety.Cover.Tiny 𝓖.factor.H γ N → ∃ A μ, Variety.Cover.Tiny 𝓖.factor.H δ A ∧ IsRay 𝓖 η C μ N A := by
  obtain ⟨C, C0, γ, z, h⟩ := exists_ray ((ground 𝓖).fibre 𝓖) (half_pos q) (lt_min p (half_pos q))
  have e (A : Set 𝔽) : ((ground 𝓖).fibre 𝓖).op () '' A = A := EqOn.image_eq_self fun _ _ => Op.graph_inj.1 (by simp [Blur.True.Ground.fibre])
  refine ⟨C + C * η + 1, by positivity, γ, z, fun N t => ?_⟩
  obtain ⟨A, μ, one, tiny, many, few⟩ := h N t
  rw [e, e] at few; rw [e] at many
  have μ0 : 0 < C * μ := by positivity
  refine ⟨A, μ, tiny.weaken (min_le_left ..), (Compositum.tinySet_op (j := ()) _ q.le (tiny.weaken (min_le_right ..))).subset ((e A).ge.trans (subset_insert ..)),
    by nlinarith [mul_pos μ0 q], by linarith, (Close.of_excess μ0.le (lt_of_le_of_lt (le_trans ?_ few) (half_lt_self q))).weaken le_rfl (by nlinarith),
    (excess_mono (by nlinarith [mul_pos μ0 q]) (tens_mono (subset_insert ..) le_rfl) le_rfl).trans (few.trans (half_le_self q.le))⟩
  exact (((under_move tiny.isFinite.countable TestsBoundedBy.odd).1.right (under_of_span (forall_mem_image.2 fun a m =>
    Submodule.subset_span (by simpa using! mul_mem_tens (mem_insert 1 N) m)))).excess_le).trans_eq (zero_add _)

structure Source.Fibres (W : Source d) (ι : Type) where
  two : 2 ≤ frank n
  base : Source 2
  hom : base.Hom W
  generated : ⨆ j, (base.𝓚.emb j).range = ⊤
  lead : GaussianTensorProducts.Product.Transfer.Leads base.numbers W.numbers hom.exp
  index : ι ↪ W.J
  emb : ι → SitedFieldEmbedding (Sht (matrices L) n) W.Ω
  eq (i) : (⟨W.𝓕 (index i), W.𝓚.emb (index i)⟩ : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω) = ⟨𝓖.factor, emb i⟩
  lower (j) : j ∉ range index → (W.𝓚.emb j).range ≤ hom.emb.range
  wide : SubField W.Ω
  le : hom.emb.range ≤ wide
  flow {t : ℝ} : 0 < t → ∀ X : Lin.Sub _ (Unit ⊕ Unit), hom.emb (base.φ.emb t X) = W.φ.emb t (hom.emb X)
  stable {t : ℝ} : 0 < t → ∀ X : Lin.Sub _ (Unit ⊕ Unit), wide X → wide (W.φ.emb t X)
  top : wide ⊔ ⨆ i, (emb i).range = ⊤
  const (i) : W.k ≤ ((emb i).comp (ground 𝓖).k.incl).range
  legs (i) : ((emb i).comp (ground 𝓖).k.incl).range ≤ hom.emb.range
  values (i) : HasValues (Legs 𝓖) (ofFEmb (emb i)) (range (ofFEmb hom.emb))
  apart (i) : ∃ S, wide ≤ S ∧ (∀ j ≠ i, (emb j).range ≤ S) ∧ IsApart (Legs 𝓖) (ofFEmb (emb i)) {a | S a.graph}

theorem Diagonal.True.range_mono {F F' Ω : Lin} [Tensor F] [Complete F] [Products F] [Tensor F'] [Complete F'] [Products F'] [Tensor Ω] [Complete Ω] [Products Ω]
    {σ : SitedFieldEmbedding F Ω} {τ : SitedFieldEmbedding F' Ω} (l : σ.range ≤ τ.range) : range (ofFEmb σ) ⊆ range (ofFEmb τ) :=
  range_subset_iff.2 fun a => (range_graph_iff τ).1 (l (by simpa using σ.range_self a.graph))

namespace Source.Fibres

variable {𝓖} {W : Source d} {ι : Type} (H : W.Fibres 𝓖 ι)

abbrev f (i : ι) : 𝔽 →ₒ W.F := (Variety.emb (Op W.Ω) W.F).comp (ofFEmb (H.emb i))

theorem transfer (p : ∀ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω → Prop) (i) (h : p _ (W.𝓚.emb (H.index i))) : p 𝓖.factor (H.emb i) :=
  (H.eq i).subst (motive := fun x : Σ 𝓕 : Factor, SitedFieldEmbedding 𝓕.F W.Ω => p x.1 x.2) h

theorem tiny (z : 0 ≤ δ) (i) : ∀ R, Variety.Cover.Tiny 𝓖.factor.H (δ / 2) R → W.𝓚.smallness.TinySet δ (ofFEmb (H.emb i) '' R) :=
  H.transfer (fun 𝓕 σ => ∀ R, Variety.Cover.Tiny 𝓕.H (δ / 2) R → W.𝓚.smallness.TinySet δ (ofFEmb σ '' R)) i
    fun _ h => (W.𝓚.tinySet_op (j := H.index i) z h).subset (subset_insert ..)

theorem exists_rows [Fintype ι] {B : Type} [OpField B] [Consts B W.F] [Serves B W.F] (const : range (Variety.emb W.K W.F) ⊆ range (Variety.emb B W.F))
    (base : ∀ a, Variety.emb _ W.F (ofFEmb H.hom.emb a) ∈ range (Variety.emb B W.F)) (q : 0 < δ) : ∃ η > 0, ∀ M, W.𝓚.smallness.TinySet η M →
      ∃ T : ι → Set 𝔽, (∀ i, Variety.Cover.Tiny 𝓖.factor.H δ (T i)) ∧ Under B δ (Variety.emb _ W.F '' M) (tensAll (fun i => H.f i '' T i) Finset.univ.toList) := by
  refine (Powers.exists_frac (𝓕 := W.𝓕) q).imp fun η => .imp_right fun h M t => ?_
  lift M to Finset (Op W.Ω) using t.finite
  obtain ⟨N, small, frac⟩ := h W.𝓚 M t
  have (j : W.J) : ∃ T, Variety.Cover.Tiny (W.𝓕 j).H δ T ∧ Variety.Cover.Row W.k (sysMap (W.𝓚.emb j) (N j)) (W.𝓚.op j '' T) :=
    let ⟨A, ⟨_, Q, q, r⟩, o, _⟩ := Powers.Fraction.exists_row (small j).1 ∅
    ⟨A, ⟨_, _, ⟨Q, A, q, r, o, rfl⟩, le_rfl, small j⟩, row_op _ ⟨Q, A, q, r, o, rfl⟩⟩
  choose T tiny row using fun i => H.transfer (fun 𝓕 σ => ∃ T, Variety.Cover.Tiny 𝓕.H δ T ∧
    Variety.Cover.Row W.k (sysMap (W.𝓚.emb (H.index i)) (N (H.index i))) (ofFEmb σ '' T)) i (this _)
  obtain ⟨V, v⟩ := Finset.prod_induction (s := (Finset.univ.map H.index)ᶜ) (fun j => sysMap (W.𝓚.emb j) (N j)) (fun X => ∃ V, Variety.Cover.Row W.k X (ofFEmb H.hom.emb '' V))
    (fun _ _ ⟨A, a⟩ ⟨B, b⟩ => ⟨tens A B, by rw [image_tens]; exact a.tens b⟩) ⟨1, by simpa [singleton_one] using .one⟩ fun j m => let ⟨T, _, r⟩ := this j
      ⟨_, (image_preimage_eq_of_subset ((image_subset_range _ T).trans (range_mono (H.lower j (by simpa using m))))).symm ▸ r⟩
  have all (l : List ι) : Variety.Cover.Row W.k (l.map fun i => sysMap (W.𝓚.emb (H.index i)) (N (H.index i))).prod (tensAll (fun i => ofFEmb (H.emb i) '' T i) l) :=
    l.rec .one fun i _ h => by rw [List.map_cons, List.prod_cons, mul_comm]; exact h.tens (row i)
  obtain ⟨Q, A, k, r, o, e⟩ := (all Finset.univ.toList).tens v
  rw [Finset.prod_map_toList, ← Finset.prod_map _ H.index fun j => sysMap (W.𝓚.emb j) (N j), Finset.prod_mul_prod_compl, ← W.𝓚.prod_apply] at r
  refine ⟨T, tiny, ((under_of_frac (frac A ⟨Q, A, k, r, o, rfl⟩)).map (Variety.emb (Op W.Ω) W.F).toRingHom
    fun a => const ⟨a, (W.scalars.adjoins.1 a).symm⟩).right ((under_of_span ?_).left (under_move (finite_tensAll (fun i => (tiny i).isFinite.image _) _).countable TestsBoundedBy.even).2)⟩
  rw [e, coe_toRingHom, image_tens, image_tensAll]
  simp only [image_image]
  refine tens_subset.2 fun s m => forall_mem_image.2 fun a _ => ?_
  obtain ⟨b, e⟩ := base a
  simpa [e] using! Submodule.smul_mem _ (MulOpposite.op (od b)) (Submodule.subset_span (mem_image_of_mem ev m))

end Source.Fibres
end FormsAsCovers.Summit
