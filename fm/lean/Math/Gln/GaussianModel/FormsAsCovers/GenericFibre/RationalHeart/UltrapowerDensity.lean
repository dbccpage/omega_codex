import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.FiniteLengthModules
import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.ModuleLength
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Filter Topology RamanujanBound
open RamanujanBound.Enlarge (Maps 𝒰 ELength Closed cor limCor tendsto_cor)
open scoped ENNReal

variable {B : Type*} [Category.{0} B] [Abelian B] [Linear ℚ B] [SemiLength B]

scoped instance instELength : ELength B := ⟨fun X => .ofReal (len X), fun h => by simp [len_of_isZero h],
  fun h => by rw [len_add _ h, ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)]⟩

variable (B) in
structure Generators where
  ι : Type
  P : ι → B
  [projective : ∀ a, Projective (P a)]
  covers (Z : B) : ∃ (a : ι) (p : P a ⟶ Z), Epi p

namespace Generators
attribute [instance] projective
variable (G : Generators B)

abbrev R := Alg ℚ G.P

instance : BigLength G.R :=
  have : Nonempty G.ι := ⟨(G.covers (⊥_ B)).choose⟩
  bigLength ℚ fun _ _ Z _ _ => have ⟨a, p, _⟩ := G.covers Z; ⟨a, p, ELength.ℓ_zero (isZero_cokernel_of_epi p)⟩

@[reducible] def homs : (BddFamily (hyperfilter ℕ) fun _ => B) ⥤ ModuleCat.{0} G.R where
  obj Z := .of _ (V ℚ G.P Z.obj)
  map g := ModuleCat.ofHom (post ℚ g.hom)
  map_id _ := V.hom_ext (by simp)
  map_comp _ _ := V.hom_ext (by simp)

instance : G.homs.Additive := ⟨fun {_ _ f g} => V.hom_ext fun a v => by
  show post ℚ (f + g).hom _ = post ℚ f.hom _ + post ℚ g.hom _
  rw [post_element, post_element, post_element, ← map_add]
  exact congrArg (el ℚ a) (funext fun i => Preadditive.comp_add _ _ _ (v i) (f.hom i) (g.hom i))⟩

instance : G.homs.PreservesHomology := Functor.preservesHomology_of_map_exact _ fun S h => (ShortComplex.moduleCat_exact_iff _).2 fun x z => by
  classical
  have sum (x : V ℚ G.P S.X₂.obj) : ∀ᶠ s : Finset (ℕ → G.ι) in atTop, ∑ b ∈ s, (ρ ℚ fun i => 𝟙 (G.P (b i))) • x = x := by
    induction x using V.induction with
    | el a v =>
      filter_upwards [eventually_ge_atTop {a}] with s m
      rw [Finset.sum_eq_single_of_mem a (by simpa using m) fun b _ n => ρ_smul_of_ne ℚ _ n.symm v]; simp
    | zero => simp
    | add _ _ p q => filter_upwards [p, q] with s p q; simp [Finset.sum_add_distrib, p, q]
  obtain ⟨s, e⟩ := (sum x).exists
  refine e ▸ Submodule.sum_mem (post ℚ S.f.hom).range fun b _ => ?_
  obtain ⟨v, e⟩ := exists_element_eq_smul ℚ b x
  replace z : post ℚ S.g.hom (el ℚ b v) = 0 := by rw [e, map_smul]; exact (congrArg _ z).trans (smul_zero _)
  have (i) (k : v i ≫ S.g.hom i = 0) : ∃ u, u ≫ S.f.hom i = v i := ⟨_, ((BddFamily.exact_iff S).1 h i).liftFromProjective_comp _ k⟩
  choose! u w using this
  refine ⟨el ℚ b u, ?_⟩
  rw [post_element, element_eq_zero_iff] at z
  rw [← e, post_element, ← sub_eq_zero, ← map_sub, element_eq_zero_iff]
  exact z.mono fun i k => sub_eq_zero.2 (w i k)

instance : PreservesFiniteLimits G.homs := Functor.preservesFiniteLimits_of_preservesHomology _
instance : PreservesFiniteColimits G.homs := Functor.preservesFiniteColimits_of_preservesHomology _

theorem order_le_of_tendsto_rank {Z : ℕ → B} {b} (v : Seq G.P b Z) {x : V ℚ G.P Z} (e : el ℚ b v = (ρ ℚ fun i => 𝟙 (G.P (b i))) • x) {c}
    (t : Tendsto (fun i => rank (v i)) 𝒰 (𝓝 c)) : order ℚ G.P b x ≤ .ofReal c := by
  choose a p _ using fun i => G.covers (kernel (v i))
  refine (order_le (fun i => p i ≫ kernel.ι (v i)) ?_).trans (le_of_tendsto_of_tendsto' (tendsto_cor _) (ENNReal.tendsto_ofReal t) fun i =>
    ENNReal.ofReal_le_ofReal (by rw [len_cokernel, rank_epi_comp, rank_of_mono, len_kernel, sub_sub_cancel]))
  simpa [smul_smul, ρ_mul, ← Pi.zero_def] using congr((ρ ℚ fun i => p i ≫ kernel.ι (v i)) • $e).symm

theorem elength_homs_obj (Z) : elen (G.homs.obj Z) = .ofReal (len Z) := by
  refine le_antisymm (iSup_le fun ⟨b, x⟩ => ?_) ?_
  · obtain ⟨v, e⟩ := exists_element_eq_smul ℚ b x
    let Y : BddFamily (hyperfilter ℕ) fun _ => B := ⟨fun i => image (v i), Z.2.imp fun _ h => h.mono fun i => (rank_le_tgt (v i)).trans⟩
    exact (G.order_le_of_tendsto_rank v e Y.tendsto_len).trans (ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto' Y.tendsto_len Z.tendsto_len fun i => rank_le_tgt (v i)))
  choose b p _ using fun i => G.covers (Z.obj i)
  refine le_trans (le_iInf fun ⟨a, f, k⟩ => ?_) (le_total b (el ℚ b p))
  rw [ρ_smul, element_eq_zero_iff] at k
  exact le_of_tendsto_of_tendsto (ENNReal.tendsto_ofReal Z.tendsto_len) (tendsto_cor f) (k.mono fun i => Enlarge.le_cor (f i) (p i))

theorem exists_map {M : Type} [AddCommGroup M] [Module G.R M] {b} {x : M} (k : Killer ℚ G.P b x) :
    ∃ φ : V ℚ G.P (fun i => cokernel (k.f i)) →ₗ[G.R] M, order ℚ G.P b x ≤ moduleLength G.R φ.range := by
  let := Module.compHom M (algebraMap ℚ G.R)
  have : IsScalarTower ℚ G.R M := .of_algebraMap_smul fun _ _ => rfl
  have key {a} (g g' : Maps G.P a b) (h : ∀ᶠ i in 𝒰, g i ≫ cokernel.π (k.f i) = g' i ≫ cokernel.π (k.f i)) : ρ ℚ g • x = ρ ℚ g' • x := by
    have (i) (e : g i ≫ cokernel.π (k.f i) = g' i ≫ cokernel.π (k.f i)) : ∃ u, u ≫ k.f i = g i - g' i :=
      ⟨_, (ShortComplex.exact_cokernel (k.f i)).liftFromProjective_comp (g i - g' i) (by simp [e])⟩
    choose! u w using this
    rw [ρ_congr ℚ (f := g) (g := fun i => u i ≫ k.f i + g' i) (h.mono fun i e => by simp [w i e]), ρ_add, ← ρ_mul, add_smul, mul_smul, k.kills]; simp
  choose s w using fun a => (LinearMap.piMap fun i => Linear.rightComp ℚ (G.P ((a : ℕ → G.ι) i)) (cokernel.π (k.f i))).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => ⟨_, funext fun i => Projective.factorThru_comp (v i) (cokernel.π (k.f i))⟩)
  replace w (a v i) : s a v i ≫ cokernel.π (k.f i) = v i := congr($(w a) v i)
  let φ := desc ℚ (fun a => (ρₗ ℚ G.P a b ∘ₗ s a).smulRight x) fun a v h =>
    (key (s a v) (fun _ => 0) (h.mono fun i e => by simp [w, e])).trans (by rw [ρ_zero, zero_smul])
  have e (a v) : φ (el ℚ a v) = ρ ℚ (s a v) • x := desc_element ..
  refine ⟨toLinear φ fun a c d f v => ?_, ?_⟩
  · rcases eq_or_ne d c with rfl | n
    · rw [ρ_smul, e, e, smul_smul, ρ_mul]; exact key _ _ (by simp [w])
    · rw [ρ_smul_of_ne ℚ f n, e, smul_smul, ρ_mul_of_ne ℚ f n]; simp
  refine le_trans (le_iInf ?_) (le_total b ⟨_, el ℚ b fun i => cokernel.π (k.f i), rfl⟩)
  rintro ⟨a, f, z⟩
  refine order_le f (.trans ?_ (congrArg Subtype.val z))
  show _ = ρ ℚ f • φ _
  rw [e, smul_smul, ρ_mul]; exact key _ _ (by simp [w])

abbrev family : (BddFamily (hyperfilter ℕ) fun _ => B) ⥤ Spaces G.R :=
  (isFinite G.R).lift (G.homs ⋙ toQuot G.R) fun Z => (G.elength_homs_obj Z).trans_ne ENNReal.ofReal_ne_top

instance : PreservesFiniteLimits G.family :=
  have : PreservesFiniteLimits (G.family ⋙ (isFinite G.R).ι) := comp_preservesFiniteLimits G.homs (toQuot G.R)
  preservesFiniteLimits_of_reflects_of_preserves _ (isFinite G.R).ι

instance : PreservesFiniteColimits G.family :=
  have : PreservesFiniteColimits (G.family ⋙ (isFinite G.R).ι) := comp_preservesFiniteColimits G.homs (toQuot G.R)
  preservesFiniteColimits_of_reflects_of_preserves _ (isFinite G.R).ι

instance : Scales G.family 1 := ⟨fun Z => (congrArg ENNReal.toReal (G.elength_homs_obj Z)).trans (by simp [len_nonneg])⟩

theorem exists_order (M : ModuleCat.{0} G.R) (fin : elen M ≠ ∞) {ε : ℝ} (pos : 0 < ε) : ∃ (b : _) (x : M), elen M ≤ order ℚ G.P b x + .ofReal ε := by
  have : Nonempty G.ι := ⟨(G.covers (⊥_ B)).choose⟩
  obtain ⟨p, l⟩ := lt_iSup_iff.1 ((ENNReal.lt_add_right fin (ENNReal.ofReal_pos.2 pos).ne').trans_eq (ENNReal.iSup_add _))
  exact ⟨_, _, l.le⟩

theorem near_family {ε : ℝ} (pos : 0 < ε) : Near G.family ε := by
  refine ⟨fun ⟨X, fin⟩ => ?_, fun {Z X} φ => ?_⟩
  · obtain ⟨M, rfl⟩ := toQuot_surjective X
    have p : 0 < ε / 3 := by positivity
    obtain ⟨b, x, l⟩ := G.exists_order M fin p
    obtain ⟨k, c⟩ := exists_killer (C := elen M) (le_total b x) fin (ENNReal.ofReal_pos.2 p)
    have n : limCor k.f ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) c
    have t : Tendsto (fun i => len (cokernel (k.f i))) 𝒰 (𝓝 (limCor k.f).toReal) :=
      ((ENNReal.tendsto_toReal n).comp (tendsto_cor k.f)).congr fun _ => ENNReal.toReal_ofReal (len_nonneg _)
    let Z : BddFamily (hyperfilter ℕ) fun _ => B := ⟨_, isBdd_of_tendsto t⟩
    obtain ⟨f, r⟩ : ∃ f : G.homs.obj Z ⟶ M, elen M ≤ erank f + .ofReal (ε / 3) :=
      have ⟨f, r⟩ := G.exists_map k; ⟨ModuleCat.ofHom f, l.trans (add_le_add r le_rfl)⟩
    have o := ne_top_of_le_ne_top fin (imageLength_le_tgt f)
    have a : elen (kernel f) ≤ .ofReal (ε / 3 + ε / 3) := (ENNReal.add_le_add_iff_left o).1 (by
      grw [add_comm, elen_kernel_add_imageLength, elength_homs_obj, tendsto_nhds_unique Z.tendsto_len t, ENNReal.ofReal_toReal n, c, r, ENNReal.ofReal_add p.le p.le, add_assoc])
    refine ⟨Z, _, (isoError_toQuot f _ fin).trans_le ?_⟩
    linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) a,
      ENNReal.toReal_le_of_le_ofReal p.le ((ENNReal.add_le_add_iff_left o).1 ((imageLength_add_cokernel f).trans_le r))]
  obtain ⟨N, f, e, zero⟩ := exists_rep (M := G.homs.obj Z) φ
  replace e := e.trans (congrArg _ (objectLength_congr (ModuleCat.kernelIsoKer f)))
  obtain ⟨b, x, l⟩ := G.exists_order (.of _ f.hom.ker) (ne_top_of_le_ne_top (G.family.obj Z).2 (moduleLength_submodule_le _)) pos
  obtain ⟨v, w⟩ := exists_element_eq_smul ℚ b x.1
  let Y : BddFamily (hyperfilter ℕ) fun _ => B := ⟨fun i => image (v i), Z.2.imp fun _ h => h.mono fun i => (rank_le_tgt (v i)).trans⟩
  let k : Y ⟶ Z := BddFamily.homMk fun i => image.ι (v i)
  refine ⟨Y, k, ObjectProperty.hom_ext _ (zero (G.homs.map k) (V.hom_ext fun a u => ?_)), ?_⟩
  · have : post ℚ k.hom (el ℚ a u) = (ρ ℚ fun i => Projective.factorThru (u i) (factorThruImage (v i))) • el ℚ b v := by
      rw [post_element, ρ_smul]
      exact congrArg _ (funext fun i => (Projective.factorThru_comp_assoc (u i) (factorThruImage (v i)) _).symm.trans (_ ≫= image.fac _))
    exact (congrArg f.hom this).trans (by rw [w, map_smul, map_smul, show f.hom x.1 = 0 from x.2]; simp)
  have o : order ℚ G.P b x ≤ order ℚ G.P b x.1 := le_iInf fun k => order_le k.f (Subtype.ext k.kills)
  grw [o, G.order_le_of_tendsto_rank v w ((BddFamily.tendsto_rank k).congr fun i => rank_of_mono (image.ι (v i))), ← ENNReal.ofReal_add (rank_nonneg k) pos.le] at l
  linarith [ENNReal.toReal_le_of_le_ofReal (add_nonneg (rank_nonneg k) pos.le) l, len_kernel φ, len_obj G.family Z]

abbrev embed : (Ultra (hyperfilter ℕ) fun _ => B) ⥤ Spaces G.R := NullSerreQuotient.lift G.family fun Z z => isZero_of_len (by rw [len_obj G.family, z, mul_zero])

theorem near_embed {ε : ℝ} (pos : 0 < ε) : Near G.embed ε := (G.near_family pos).lift _

end Generators
end FormsAsCovers.GenericFibreTheory.Rational
