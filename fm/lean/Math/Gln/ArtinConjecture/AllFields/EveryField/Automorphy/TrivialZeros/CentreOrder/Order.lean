import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Main
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Companions.TameTwists.TameTorus
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.TateGaloisCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Evaluation
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev frob tau)
open Pat (OO)
open scoped An

open EF.Companions₂ (HasOrderLEAlong Retr CompleteFieldOverPadicComplex)
variable {p a b N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {X T : D.K.Lev} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K} {C : CompleteFieldOverPadicComplex p} {m m' : Emb p v.K → ℤ} {t t' : ℤ} {χ χ' : Chars 𝒯.G C}

def IsMon (χ : Chars 𝒯.G C) (m : Emb p v.K → ℤ) (t : ℤ) : Prop := χ.comp 𝒯.S.π = Blk.BlockBundleRank.X C m * Blk.BlockBundleRank.Abs v.K C ^ t

theorem isMon_iff : IsMon χ m t ↔ ∀ w, (χ (𝒯.π (weilToGalois w))).1 = algebraMap _ C (Blk.mono m (recip w) * Blk.absK (recip w) ^ t) := by
  rw [IsMon, DFunLike.ext_iff, Blk.recip_surjective.forall]
  refine forall_congr' fun w => ?_
  have : (Blk.BlockBundleRank.Abs v.K C ^ t) (recip w) = Blk.BlockBundleRank.Abs v.K C (recip w) ^ t := map_zpow (MonoidHom.mk' (fun f : v.Kˣ →ₜ* Cˣ => f (recip w)) fun _ _ => rfl) _ t
  rw [Units.ext_iff, Blk.BlockBundleRank.mul_val, this, Units.val_zpow_eq_zpow_val, Blk.BlockBundleRank.X_val, Blk.BlockBundleRank.Abs_val, map_mul, map_zpow₀, ← 𝒯.π_recip]; rfl

namespace IsMon
variable (h : IsMon χ m t)
include h
theorem mul (h' : IsMon χ' m' t') : IsMon (χ * χ') (m + m') (t + t') := by
  rw [IsMon, Blk.BlockBundleRank.X_add, zpow_add, mul_mul_mul_comm, ← h, ← h']; rfl

theorem type : OfType (χ.comp 𝒯.S.π) m := Blk.recip_surjective.forall.2 fun w e => by
  have := isMon_iff.1 h w
  rwa [Blk.absK, ← Blk.BlockBundleRank.ord, Blk.BlockBundleRank.ord_eq_zero.2 e, neg_zero, zpow_zero, one_zpow, mul_one, ← 𝒯.π_recip] at this

theorem exists_padicComplex_monomial_character : ∃ μ : Chars 𝒯.G ℂ_[p], (∀ g, (μ g).1 ∈ ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p v.K) ∧ OfType (μ.comp 𝒯.S.π) m ∧
    ∀ χ : Chars 𝒯.G C, IsMon χ m t → ∀ g, (χ g).1 = algebraMap ℂ_[p] C (μ g) := by
  have dn : DenseRange fun w => 𝒯.π (weilToGalois w) := 𝒯.onto.denseRange.comp Blk.denseRange_weilToGalois 𝒯.π.continuous
  have ct (χ : Chars 𝒯.G C) : Continuous fun g => (χ g).1 := Units.continuous_val.comp χ.continuous
  have cl := (algebraMap_isometry ℂ_[p] C).isClosedEmbedding
  have mem (σ : Emb p v.K) (x) : algebraMap _ ℂ_[p] (σ x) ∈ ArtinSoluble.C.Rec.CompletedUnramifiedField p v.K :=
    subset_closure (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ _).comp σ, _, rfl⟩))
  have this (g) : (χ g).1 ∈ algebraMap ℂ_[p] C '' ArtinSoluble.C.Rec.CompletedUnramifiedField p v.K := by
    refine dn.induction_on g ((cl.isClosedMap _ isClosed_closure).preimage (ct χ)) fun w =>
      ⟨_, ?_, ((isMon_iff.1 h w).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _)).symm⟩
    rw [map_mul, Blk.mono, map_prod, Blk.absK, ← map_natCast v.K.val, ← map_zpow₀, ← map_zpow₀]
    exact mul_mem (prod_mem fun σ _ => by rw [← map_zpow₀]; exact mem _ _) (mem _ _)
  choose f mem e using this
  have c : Continuous f := cl.continuous_iff.2 ((ct χ).congr fun g => (e g).symm)
  refine ⟨⟨MonoidHom.toHomUnits ⟨⟨f, cl.injective (by simp [e])⟩, fun _ _ => cl.injective (by simp [e])⟩, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩,
    fun g => ⟨mem g, ?_⟩, fun z k => cl.injective ((e _).trans ((h.type z k).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _))), fun χ' h' g => ?_⟩
  · change ‖f g‖ ≤ 1
    rw [← norm_algebraMap' C, e, Chars.norm_eq_one]
  · exact (congrFun (dn.equalizer (ct χ') (ct χ) (funext fun w => (isMon_iff.1 h' w).trans (isMon_iff.1 h w).symm)) g).trans (e g).symm
end IsMon

theorem type_mul (h : OfType (χ.comp 𝒯.S.π) m) (h' : OfType (χ'.comp 𝒯.S.π) m') : OfType ((χ * χ').comp 𝒯.S.π) (m + m') := fun z e => by
  rw [← Blk.BlockBundleRank.X_val, Blk.BlockBundleRank.X_add, Blk.BlockBundleRank.mul_val, Blk.BlockBundleRank.X_val, Blk.BlockBundleRank.X_val, ← h z e, ← h' z e]; rfl

theorem point_padicIntHom {ι : R →+* C} (pt : IsPoint ι) (a) : ι (padicIntHom p R a) = Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C a := by
  have c : IsCont R (padicIntHom p R) := isCont_self_iff.2 fun n a => by
    filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 (NeZero.pos p)) (-n))] with b h
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (b - a) n).1 (mem_closedBall_iff_norm.1 h))
    rw [← map_sub, e, map_mul, map_pow, map_natCast]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p R) n)
  exact congrFun (PadicInt.denseRange_natCast.equalizer (h := Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C) (CharacterCase.continuous_of_isCont pt c)
    ((continuous_algebraMap (PadicAlgCl p) C).comp ((continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val)) (funext fun n => by simp)) a

theorem point_cyc {ι : R →+* C} (pt : IsPoint ι) (w : Blk.weil v.K) :
    ι (padicIntHom p R (fixingCyclotomicCharacter (weilToGalois w) ^ t).1) = algebraMap _ C (Blk.mono (fun _ => t) (recip w) * Blk.absK (recip w) ^ t) := by
  rw [point_padicIntHom pt]
  refine (map_zpow ((Blk.BlockBundleRank.EulerCharacteristicDuality.zp p C).toMonoidHom.comp (Units.coeHom _)) _ t).trans ((congrArg (· ^ t) (Blk.BlockBundleRank.EulerCharacteristicDuality.cyclotomic_galK_eq_recip (C := C) w)).trans ?_)
  simp only [← map_zpow₀ (algebraMap (PadicAlgCl p) C), Pi.mul_apply, mul_zpow, Blk.mono, Pi.one_apply, zpow_one, Finset.prod_zpow]

theorem cyc_p {w : Blk.weil v.K} (e : recip w = primeUnit₂) : fixingCyclotomicCharacter (weilToGalois w) = 1 := by
  have h := Blk.algNorm_recip w
  rw [← Blk.BlockBundleRank.ord_recip, show recip w = Blk.BlockBundleRank.P v.K from e, Blk.BlockBundleRank.ord_P, Blk.BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] v.K), Algebra.norm_algebraMap, zpow_natCast,
    right_eq_mul₀ (NeZero.ne _)] at h
  exact Units.ext (Subtype.ext h)

variable (𝒯) in
theorem exists_chars {ι : R →+* C} (pt : IsPoint ι) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (π : v.K.fixingSubgroup →ₜ* G) (η : G →* Rˣ)
    (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) (wt : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (η (π s)).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ t).1) :
    ∃ χ : Chars 𝒯.G C, ∀ s, (χ (𝒯.π s)).1 = ι (η (π s)) := by
  have c : IsCont R fun s => (η (π s)).1 := isCont_self_iff.2 fun n a => by
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := η) (PComplete.mem_maximalIdeal p R) sm n
    filter_upwards [(((continuous_const_mul (π a)⁻¹).comp (map_continuous π)).tendsto' a 1 (by simp)).eventually U.mem_nhds_one] with g m
    simpa [mul_sub] using Ideal.mul_mem_left _ (η (π a)).1 (hU _ m)
  obtain ⟨δ, e⟩ := 𝒯.exists_desc (EF.Companions₂.has_mu v) ((Units.coeHom R).comp (η.comp π.toMonoidHom)) c (fun _ => sm _) fun s z =>
    wt _ ((ClassFieldTheory₃.hasDeg_iff ((Blk.recip_eq_iff s _).1 rfl) 0).2 (by rw [Blk.norm_recip, z]; simp))
  have c : Continuous fun g => ι (δ g) := ((map_continuous 𝒯.π).isClosedMap.isQuotientMap (map_continuous _) 𝒯.onto).continuous_iff.2
    ((CharacterCase.continuous_of_isCont pt c).congr fun s => congrArg ι (e s).symm)
  exact ⟨⟨(ι.toMonoidHom.comp ((Units.coeHom _).comp δ)).toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, fun s => congrArg ι (e s)⟩

theorem one_le_bound (w : Fin N → ℤ) (i) : 1 ≤ w i + An.bound w := by
  have a : |w i| + 1 ≤ ∑ i, (|w i| + 1) := Finset.single_le_sum (f := fun i => |w i| + 1) (fun _ _ => by positivity) (Finset.mem_univ i)
  unfold An.bound
  nlinarith [neg_abs_le (w i), abs_nonneg (w i), Int.natCast_nonneg N]

section
variable [Algebra (Z2 p) R] {ι : 𝕆 R →+* C} {pt : An.IsPt p ι} {r : Retr 𝒯 X T} {B : ℤ} {ω ω' : Rˣ} {k k' : ℕ} {Θ Θ' : MC.𝔸 R T.LevelClassGroup} {f f' : Chars 𝒯.G C → C}
  {𝔬 : FieldChoices 𝔨 𝔫} {γ : EF.Companions₂.Path 𝒯 𝔨.s C m} (hb : ∀ σ ∈ cmType v.K 𝔨.s, B ≤ m σ)
include hb

theorem ext_of {w : Fin N → ℤ} (h : 𝒯.an.Continues (C := C) (𝔬.M v) 𝔨.s B (An.ref R w) ω (Iwasawa.push _ r.φ Θ) ⟨C, ι, pt⟩ f) :
    EF.Companions₂.Ext (C := C) 𝔨.s m (𝔬.M v) w (algebraMap R _ ω) (r.edge 𝔨.s (𝔬.M v) w Θ) ι 1 f := by
  obtain ⟨e, α, z, hz, u, sc, ct⟩ := h
  obtain rfl : z = primeUnit₂ := Units.ext hz
  rw [Retr.edge, dif_pos ⟨e⟩, An.ContinuationRules.edge_eq _ e u 1 (one_smul ..).symm, one_smul]
  exact EF.Companions₂.ext_of_cont (A := ⟨C⟩) pt (by rw [← An.ContinuationRules.comp_reference (j := algebraMap R (𝕆 R)) fun _ => rfl]; exact sc) (by rw [algebraMap_smul]; exact ct) hb

theorem order_le_add_of_mul [IsDomain R] [CharZero R] (j : Witt p →+* R) [IsLocalHom j] (z2 : ∀ z : Z2 p, algebraMap _ R z = j (algebraMap _ _ z))
    (hj : ∀ y, ι (algebraMap R _ (j y)) = algebraMap ℂ_[p] C (y : ℂ_[p])) {w : Fin (a + 1) → ℤ} {w' : Fin (b + 1) → ℤ} {d d' : _ →* Rˣ}
    (hd : HasWt v d (∑ i, w i)) (hd' : HasWt v d' (∑ i, w' i)) {W : Fin N → ℤ} (e : a + 1 + (b + 1) = N) (eW : ∀ i, W (i.cast e) = Fin.append w w' i) (anti : StrictAnti W)
    (low : ∀ i, 1 ≤ w' i + B) (h : 𝒯.an.Continues (C := C) (𝔬.M v) 𝔨.s B (An.ref R w) ω (Iwasawa.push _ r.φ Θ) ⟨C, ι, pt⟩ f)
    (h' : 𝒯.an.Continues (C := C) (𝔬.M v) 𝔨.s B (An.ref R w') ω' (Iwasawa.push _ r.φ Θ') ⟨C, ι, pt⟩ f') {κ} (hκ : κ = 𝔬.unit j a b d d' ∨ κ = 𝔬.unit j b a d' d)
    {c : R} (un : IsUnit c) (o : HasOrderLEAlong (𝔬.M v) w (algebraMap R _ ω) (r.edge 𝔨.s (𝔬.M v) w Θ) ι γ 0) (o' : HasOrderLEAlong (𝔬.M v) w' (algebraMap R _ ω') (r.edge 𝔨.s (𝔬.M v) w' Θ') ι γ k) :
    HasOrderLEAlong (𝔬.M v) W (algebraMap R _ (ω * ω').1) (r.edge 𝔨.s (𝔬.M v) W (c • (glob (wildLev D.K) T κ * Θ * Θ'))) ι γ k := by
  subst e
  obtain rfl : W = Fin.append w w' := funext eW
  obtain ⟨e, H⟩ := continues_unit 𝔬 j z2 (C := C) (x := ⟨C, ι, pt⟩) hj r hd hd' anti low h h' hκ
  have H := H.smul H.choose.m 1 (algebraMap R _ c)
  rw [map_one, map_one, one_mul, ← map_mul, ← map_mul, ← map_smul, algebraMap_smul] at H
  have x := ext_of hb h
  have x' := ext_of hb h'
  rw [x.hasOrderLEAlong_iff pt, zero_add, pow_one, PowerSeries.X_dvd_iff] at o
  rw [(ext_of hb H).hasOrderLEAlong_iff pt, γ.jet_congr (g := (fun _ => ι (algebraMap R _ c * e)) * (f * f')) fun χ _ => ?_,
    γ.jet_mul (g := f * f') (𝒯.holOn_const _) (x.2.1.mul x'.2.1), γ.jet_mul x.2.1 x'.2.1, γ.jet_const, ← mul_assoc,
    (((((un.map _).mul e.isUnit).map ι).map _).mul (PowerSeries.isUnit_iff_constantCoeff.2 (Ne.isUnit o))).dvd_mul_left]
  · exact (x'.hasOrderLEAlong_iff pt).1 o'
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := ev_algebraMap (ι.comp (𝕆.of R)) 1 χ
  rw [map_one, map_one] at this
  simp only [this, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, one_mul]
end

variable {A : D.Cls} {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W] [EF.Companions₂.Big D W] {𝔅 : Bases (OO W) A} {𝔜 : RankInduction₂.Chain (OO W) A}

variable (𝒯 C) in
def Mild {S 𝔓} {𝔣 : RankInduction₂.Frame W (2 * D.b) S} (z : EF.Companions₂.ParallelLocusPoint 𝔣 𝔫 𝔓) (𝔬 : FieldChoices 𝔨 𝔫) (dual : Bool) (dir : EF.Companions₂.Dir 𝒯 𝔨.s) : Prop :=
  ∀ (m : Emb p v.K → ℤ) i t (χ : Chars 𝒯.G C), IsMon χ (m · + D.h i) t → (∀ σ ∈ cmType v.K 𝔨.s, An.bound D.h ≤ m σ) → (∃ σ τ, m σ ≠ m τ) →
    ∃ (μ : Chars 𝒯.G ℂ_[p]) (T : _) (r : EF.Companions₂.TameUnramifiedRetraction 𝒯 𝔬.X (𝔬.X ⊔ S) T), (𝔬.X ⊔ S).DeepLE T ∧ tameKer (wildLev D.K).set (wildLev D.K).set T ≠ ⊤ ∧
      (∀ g, (χ g).1 = algebraMap ℂ_[p] C (μ g)) ∧ z.M2 𝔬 dual m μ i dir r.1

variable (C) in
theorem mild (inp : Inputs) (un : 𝔅.Under 𝔜) (𝔬 : FieldChoices 𝔨 𝔫) (fx : ∀ w ∈ 𝔬.X, w.IsFixed) (dual) (hv : D.B.place v.emb ∈ D.V) (dirs : Finset (EF.Companions₂.Dir 𝒯 𝔨.s)) :
    ∀ᶠ S in RankInduction₂.high A, ∀ 𝔣 : RankInduction₂.Frame W _ S, ∃ Y : Set _, Y.Countable ∧ ∀ z : EF.Companions₂.ParallelLocusPoint 𝔣 𝔫 (𝔅.P 0 _ 0 S), IsIntegrallyClosed z.R →
      (∀ f ∈ Y, z.s f = 0 → f ∈ 𝔅.P 0 _ 0 S) → ∀ d ∈ dirs, Mild 𝒯 C z 𝔬 dual d := by
  filter_upwards [EF.Companions₂.m2 inp un 𝔬 dual 0] with S h 𝔣
  let I := {x : (Emb p v.K → ℤ) × Fin D.N × ℤ × dirs // (∃ χ : Chars 𝒯.G C, IsMon χ (x.1 · + D.h x.2.1) x.2.2.1) ∧
    (∀ σ ∈ cmType v.K 𝔨.s, An.bound D.h ≤ x.1 σ) ∧ ∃ σ τ, x.1 σ ≠ x.1 τ}
  have ex {P} (h : EF.Companions₂.Most 𝒯 𝔬.X (𝔬.X ⊔ S) P) : ∃ (T : _) (r : EF.Companions₂.TameUnramifiedRetraction 𝒯 𝔬.X (𝔬.X ⊔ S) T), (𝔬.X ⊔ S).DeepLE T ∧ tameKer (wildLev D.K).set (wildLev D.K).set T ≠ ⊤ ∧ P T r.1 := by
    obtain ⟨T, ⟨h, ht⟩, dp, _⟩ := ((h.and (EF.Companions₂.TameTwists.eventually_tameKer_ne_top (sup_le le_sup_left le_rfl))).and (EF.Companions₂.eventually_deepLE_mods.and (EF.Companions₂.eventually_mods_nonempty_uRetr₂ (𝒯 := 𝒯) D.fixed_K fx le_sup_left le_rfl))).exists
    obtain ⟨r, h⟩ := (dense_of_mem_residual h).nonempty
    exact ⟨T, r, dp, ht, h⟩
  choose μ mem ty eq using fun x : I => x.2.1.choose_spec.exists_padicComplex_monomial_character
  choose T r dp ht d nd m2 using fun x : I => ex (h 𝔣 v hv 𝒯 _ (μ x) _ x.1.2.2.2 x.2.2.1 (mem x) (ty x) x.2.2.2)
  refine ⟨_, Set.countable_range d, fun z nl out dir hd m i t χ mon hb np => ?_⟩
  let x : I := ⟨⟨m, i, t, dir, hd⟩, ⟨χ, mon⟩, hb, np⟩
  exact ⟨μ x, T x, r x, dp x, ht x, eq x χ mon, m2 x z nl (mt (out _ ⟨x, rfl⟩) (nd x))⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
