import Gln.ArtinConjecture.AllFields.EveryField.Companions.TrivialZero
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocus
import Gln.ArtinConjecture.AllFields.EveryField.Companions.FormalArc
import Gln.ArtinConjecture.AllFields.EveryField.Companions.OrderSemicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.Companions.SumsOfCharacters
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔣 : RankInduction₂.Frame W (2 * D.b) S} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {u : D.B.PrimesAboveP D.K.K} {C : CompleteFieldOverPadicComplex p}
open scoped An
open Pat (OO)
open LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

theorem high_of_bound {t} {m : Emb p u.K → ℤ} {w : Fin N → ℤ} (h : ∀ σ ∈ cmType u.K t, An.bound w ≤ m σ) : High t m w := fun σ s i => by
  have a : |w i| + 1 ≤ ∑ i, (|w i| + 1) := Finset.single_le_sum (f := fun i => |w i| + 1) (fun _ _ => by positivity) (Finset.mem_univ i)
  have b := h σ s
  unfold An.bound at b
  nlinarith [neg_abs_le (w i), abs_nonneg (w i), Int.natCast_nonneg N]

theorem mono_mem (m : Emb p u.K → ℤ) {z : u.Kˣ} (h : ‖(z : u.K)‖ = 1) : ((Blk.mono m z : PadicAlgCl p) : ℂ_[p]) ∈ CompletedUnramifiedIntegers p u.K := by
  change algebraMap (PadicAlgCl p) ℂ_[p] (∏ _, _) ∈ _
  rw [map_prod]
  refine prod_mem fun σ _ => ?_
  rw [← map_zpow₀]
  exact ⟨subset_closure (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ _).comp σ, _, rfl⟩)),
    (ArtinSoluble.C.Rec.norm_emb ((IsScalarTower.toAlgHom ℚ_[p] _ ℂ_[p]).comp σ) _).trans_le (by rw [norm_zpow, h, one_zpow])⟩

theorem IsCentre.exists_path {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] {𝒯 : Torus u.K} {t m j} {η : 𝒯.G →* Λˣ} (h : IsCentre m j η)
    {ι : Λ →+* C} (pt : IsCoefficientCompatiblePoint j ι) (d) : ∃ γ : Path 𝒯 t C m, γ.toDir = d ∧ ∀ g, γ.χ g = ι (η g) := by
  have c : Continuous fun g => ι (η g) := CharacterCase.continuous_of_isCont pt.point <| isCont_self_iff.2 fun n a => by
    obtain ⟨U, hU⟩ := Iwasawa.AdicCont.of_sub_one_mem (χ := η) (PComplete.mem_maximalIdeal p Λ) h.small n
    filter_upwards [((continuous_const_mul a⁻¹).tendsto' a 1 (by simp)).eventually U.mem_nhds_one] with g m
    simpa [mul_sub] using Ideal.mul_mem_left _ (η a).1 (hU _ m)
  exact ⟨⟨d, ⟨(ι.toMonoidHom.comp ((Units.coeHom _).comp η)).toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩, fun z e =>
    (congrArg ι (h.type z ⟨_, mono_mem m e⟩ e rfl)).trans ((pt.wi _).trans (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C _).symm)⟩, rfl, fun _ => rfl⟩

variable [Big D W] {𝔅 : LocalAtP.Bases (OO W) A} {𝔜 : RankInduction₂.Chain (OO W) A} (inp : Inputs) (un : 𝔅.Under 𝔜)
include inp un

theorem m0 (𝔱 : RankInduction₂.ComplexChoices W D) (hj : ∀ u a, Ints.e (𝔱.j u a) = ((a : PadicAlgCl p) : ℂ_[p])) (𝔷 : RankInduction₂.Purity₃.ZetaOperatorFamily 𝔱) (both : ∀ s, ∃ κ, (𝔷.𝔨 κ).s = s) (a)
    (wit : HasWitness (𝔅.pt a (2 * D.b)) ∧ MC.HasSum A (𝔅.pt a (2 * D.b))) :
    ∀ᶠ S in RankInduction₂.high A, ∀ 𝔭 : Ideal _, 𝔭.IsPrime → (RankInduction₂.blk D 0).locus (𝔜.pt a _) S ≤ 𝔭 → LocalAtP.Lifts 𝔭 (𝔅.P a (2 * D.b) 0 S) →
    𝔱.NotBad (2 * D.b) 0 S (𝔷.free _ S) (𝔜.pt a _) 𝔭 := by
  choose κ hs using both
  let 𝔬 s := 𝔷.𝔬 (κ s)
  filter_upwards [exists_gen 𝔱.𝔫 inp un a, exists_arc (𝔫 := 𝔱.𝔫) 𝔅 a, zero_of_bad inp un 𝔱 hj 𝔷 hs a,
    eventually_all.2 fun s => gen_isSel inp un (𝔬 s) (!s) a wit, eventually_all.2 fun s => mild_centre inp un (𝔬 s) (!s) a] with S gen arc zero sel mild 𝔭 pr le lifts
  by_contra bad
  obtain ⟨z, h⟩ := gen (𝔱.fr _ S)
  obtain ⟨C, arc⟩ := arc _ z h
  obtain ⟨u, hu, 𝔰, mv, d, d0, zero⟩ := zero z h 𝔭 pr le lifts bad C
  obtain ⟨𝒯⟩ : Nonempty (Torus u.K) := inferInstance
  obtain ⟨c, c0, ct⟩ := h.continues (𝔬 (An.inP u)) (!An.inP u) hu 𝒯
  obtain ⟨ι, ne, fits, cen, arc⟩ := arc _ (mul_ne_zero c0 d0)
  obtain ⟨arc, const, disc⟩ := arc u hu
  rw [map_mul, mul_ne_zero_iff] at ne
  refine no_zero (h.good _ _) (has_mu u) arc disc ne.1 ne.2 ct (sel _ _ z h u hu 𝒯) (mild _ _ z h u hu 𝒯 C _ arc.centre cen) mv fun T dp r R q => ?_
  have k := zero 𝒯 T dp r R _ (arc.isCoefficientCompatiblePoint_comp q).toIsPt fun c =>
    (congrArg q (fits c)).trans ((q.commutes _).trans (IsScalarTower.algebraMap_apply ..).symm)
  have e (g) : restrictToBase (q.toRingHom.comp ι) (An.chars (𝔱.fr _ S) z.g u (!An.inP u) ⊤ g) = algebraMap C R (restrictToBase (ctr ι) (cpt (z.rep !An.inP u) u g ⊤ ⊤)) := by
    rw [h.diag_eq cen]; exact (congrArg q (const ..)).trans (q.commutes _)
  rwa [funext e] at k

theorem m2 (𝔬 : FieldChoices 𝔨 𝔫) (dual a) : ∀ᶠ S in RankInduction₂.high A, ∀ (𝔣 : RankInduction₂.Frame W _ S) (u : D.B.PrimesAboveP D.K.K), D.B.place u.emb ∈ D.V →
    ∀ (𝒯 : Torus u.K) (m : Emb p u.K → ℤ) (μ : Chars 𝒯.G ℂ_[p]) i dir, (∀ σ ∈ cmType u.K 𝔨.s, An.bound D.h ≤ m σ) → (∀ g, (μ g).1 ∈ CompletedUnramifiedIntegers p u.K) →
    OfType (μ.comp 𝒯.S.π) (m · + D.h i) → (∃ σ τ, m σ ≠ m τ) → Most 𝒯 𝔬.X (𝔬.X ⊔ S) fun _ r => ∃ d ∉ 𝔅.P a (2 * D.b) 0 S,
      ∀ z : ParallelLocusPoint 𝔣 𝔫 (𝔅.P a _ 0 S), IsIntegrallyClosed z.R → z.s d ≠ 0 → z.M2 𝔬 dual m μ i dir r := by
  filter_upwards [exists_gen 𝔫 inp un a, exists_arc (𝔫 := 𝔫) 𝔅 a, mild_centre inp un 𝔬 dual a] with S gen arc mild 𝔣 u hu 𝒯 m μ i dir hb mem ty np
  obtain ⟨z, h⟩ := gen 𝔣
  obtain ⟨C, arc⟩ := arc _ z h
  obtain ⟨c, c0, ct⟩ := h.continues 𝔬 dual hu 𝒯
  obtain ⟨ι, ne, -, cen, arc⟩ := arc c c0
  obtain ⟨arc, const, -⟩ := arc u hu
  obtain ⟨η, hη, eη⟩ := h.exists_centre hu dual mem ty
  obtain ⟨γ, rfl, eγ⟩ := hη.exists_path arc.centre dir
  have e (g) : ι (η g) = .C (γ.χ g).1 := by
    obtain ⟨g, rfl⟩ := 𝒯.onto g
    have a := congrArg ι (eη g)
    have b := congrArg (ctr ι) (eη g)
    rw [map_mul, arc.centre.wi] at b
    rw [map_mul, arc.wi, ← b, map_mul, show ι (algebraMap _ _ _) = _ from const dual i g] at a
    rw [eγ]
    exact mul_right_cancel₀ ((map_ne_zero _).2 (right_ne_zero_of_mul (b.trans_ne ((map_ne_zero _).2 (μ _).ne_zero)))) a
  filter_upwards [eventually_deepLE_mods, mild _ z h u hu 𝒯 C _ arc.centre cen m (high_of_bound hb) np γ] with T dp o
  filter_upwards [o] with r o
  obtain ⟨d, d0, hd⟩ := (ct T dp.le r).generic hb arc ne (h.hasWts hu dual).1.anti (high_of_bound hb) hη e o
  obtain ⟨k, hk⟩ : ∃ k, 𝕆.coeff k d ≠ 0 := by
    contrapose! d0; exact 𝕆.ext fun k => (d0 k).trans (𝕆.isLinear_coeff k).map_zero.symm
  obtain ⟨d₁, b, b0, e₁⟩ := h.frac (𝕆.coeff k d)
  obtain ⟨d₂, n₂, map⟩ := h.exists_map
  refine ⟨d₁ * d₂, fun m => mul_ne_zero (e₁ ▸ mul_ne_zero b0 hk) (fun e => n₂ (h.ker.le e)) ((map_mul ..).symm.trans (h.ker.ge m)),
    fun z' nl nz C' ι' γ' pt fits inj dir cen => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at nz
  obtain ⟨φ, _, es, map⟩ := map z' nl nz.2
  obtain ⟨eω, eθ⟩ := map _ 𝔬 dual u 𝒯 hu
  have al (x) : 𝕆.map φ (algebraMap _ _ x) = algebraMap _ _ (φ x) := by rw [← 𝕆.of_C, 𝕆.map_of, PowerSeries.map_C, 𝕆.of_C]
  have cs (x) : φ (MC.const W _ x) = MC.const W _ x := (congrArg φ (z.s.commutes _).symm).trans ((es _).trans (z'.s.commutes _))
  have z2 (x : Z2 p) : 𝕆.map φ (algebraMap _ _ x) = algebraMap _ _ x :=
    (al (algebraMap _ _ x)).trans (congrArg (algebraMap z'.R _) (by rw [z.z2, cs, z'.z2]))
  have wp : IsCoefficientCompatiblePoint (baseCoefficientHom (z.j u)) (ι'.comp (𝕆.map φ)) := ⟨⟨pt.point.comp _, fun x => (congrArg ι' (z2 x)).trans (pt.z2 x)⟩, fun x => by
    rw [← Big.e_j (W := W) u x, ← fits, ← cs]; exact congrArg ι' (al _)⟩
  rw [← eω, ← eθ T dp.le]
  refine .map _ (RingHom.ext z2) pt (hd C' _ γ' wp (fun e => nz.1 ?_) dir fun g => ?_)
  · rw [← es, ← e₁, map_mul, ← 𝕆.coeff_map, (map_eq_zero_iff ι' inj).1 e, (𝕆.isLinear_coeff k).map_zero, mul_zero]
  · obtain ⟨g, rfl⟩ := 𝒯.onto g
    have a := congrArg (ι'.comp (𝕆.map φ)) (eη g)
    have b : φ (An.chars 𝔣 z.g u dual i g) = An.chars 𝔣 z'.g u dual i g := es _
    rw [map_mul, wp.wi, RingHom.comp_apply _ _ (algebraMap _ _ _), al, b] at a
    exact mul_right_cancel₀ (right_ne_zero_of_mul ((cen g).trans_ne ((map_ne_zero _).2 (μ _).ne_zero))) (a.trans (cen g).symm)

end ArtinAllFields.EF.Companions₂
