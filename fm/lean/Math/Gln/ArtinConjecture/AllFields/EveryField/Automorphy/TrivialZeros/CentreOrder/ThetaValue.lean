import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.RegularPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.CentreOrder.Order
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Characters
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Main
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

open RankInduction₂ (DistinguishedWildPrimes WildPrime 𝕋 high epow uT)
open Gal (Dec)
open EF.Companions₂ (HasOrderLEAlong CompleteFieldOverPadicComplex restrictToBase)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W]
  [Ints p W] [Fits p W] {X : Rat.Ctx W A} {𝔨 : GlobalChoices₂ D.B} {𝔬 : FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} {u : DistinguishedWildPrimes D} (σ : Site k u) {C : CompleteFieldOverPadicComplex p}
  [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Algebra (OO W) R] [Module.Finite (OO W) R]

theorem isLocal {U : Type} [CommRing U] [IsLocalRing U] [Algebra (OO W) U] (x : U →ₐ[OO W] R) : IsLocalHom x := by
  have fin : x.toRingHom.Finite := .of_comp_finite (f := algebraMap (OO W) U) (by rw [AlgHom.toRingHom_eq_coe, x.comp_algebraMap]; exact RingHom.finite_algebraMap.2 ‹_›)
  have : IsLocalHom x.toRingHom := ((local_hom_TFAE x.toRingHom).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ fin.to_isIntegral _))
  exact ⟨this.1⟩

theorem epow_eq (g : D.K.G) (h) : (epow (OO W) g h : R) = padicIntHom p R (D.K.ε g ^ h).1 := by
  rw [← padicIntHom_unique ((algebraMap (OO W) R).comp (padicIntHom p (OO W)))]; rfl

def lπ (v : D.B.PrimesAboveP D.K.K) : v.K.fixingSubgroup →ₜ* (wildLev D.K).H := ((wildLev D.K).locHom (D.B.place v.emb)).comp
  ⟨((D.B.dec v.emb).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ (An.Find.dec_mem D.B v.emb), ((D.B.dec v.emb).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem res_one {a : R} : a - 1 ∈ maximalIdeal R ↔ residue R a = 1 := by rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]

theorem at_site (η : (wildLev D.K).H →* Rˣ) {F : ∀ v : WildPrime D.K, Dec v.1 → R} (h : ∀ v g, F v g = η ((wildLev D.K).loc v.1.place g.1)) (sm : ∀ v g, residue R (F v g) = 1) :
    (∀ g, (cond k.dual η⁻¹ η g).1 - 1 ∈ maximalIdeal R) ∧ ∀ s, (cond k.dual η⁻¹ η (lπ σ.v s)).1 = F u (OrdinaryZero.arg σ s) := by
  have e (g) : cond k.dual η⁻¹ η g = η (if k.dual then g⁻¹ else g) := by cases k.dual <;> simp
  obtain ⟨γ, pl, c⟩ := σ.conj
  have q (s) : (wildLev D.K).loc u.1.1.place (σ.e s).1.1 = lπ σ.v s := by rw [c, ← pl]; exact (wildLev D.K).loc_smul γ.2
  refine ⟨fun g => ?_, fun s => by rw [e, h, OrdinaryZero.arg, q, apply_ite (lπ σ.v), map_inv]⟩
  obtain ⟨a, m, E⟩ := (wildLev D.K).exists_prod_loc (if k.dual then g⁻¹ else g)
  rw [res_one, e, E, map_prod, Units.coe_prod, map_prod]
  simp only [h] at sm
  exact Finset.prod_eq_one fun v _ => sm ⟨v.1, (wildLev D.K).mem_primes.1 v.2⟩ ⟨⟨a v, (m v).2⟩, (m v).1⟩

theorem at_places {a : D.K.G →* Rˣ} {e : ℤ} (h : ∀ (v : WildPrime D.K) (g : Dec v.1), (epow (OO W) g.1 (if v = u.1 then OrdinaryZero.sgn k e else 0) : R) = a g.1) (v : D.B.PrimesAboveP D.K.K) (s) :
    (cond k.dual a⁻¹ a (D.B.loc D.K.K v.emb s)).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ if v = σ.v then e else 0).1 := by
  obtain ⟨γ, pl, -⟩ := σ.conj
  obtain ⟨c, m, E⟩ := D.K.prime_eq_iff.1 (D.K.prime_place (D.K.prime (D.B.place v.emb)))
  let w : WildPrime D.K := ⟨D.K.prime (D.B.place v.emb), show _ ∈ pPlaces p from E ▸ Place.smul_mem_pPlaces.2 (D.B.place_mem _)⟩
  have iff : w = u.1 ↔ v = σ.v := by
    rw [Subtype.ext_iff, ← D.K.prime_place u.1.1, ← pl, D.K.prime_smul γ.2]
    exact D.K.prime_eq_iff.trans ((D.B.pr_eq_iff_place_mem_prime (L := D.K.K)).symm.trans (by simp only [Base.PrimesAboveP.prime_of_embedding_eq]; exact eq_comm))
  have key (s) : (a (D.B.loc D.K.K v.emb s)).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ if v = σ.v then OrdinaryZero.sgn k e else 0).1 := by
    have := h w ⟨⟨c, m⟩ * D.B.loc D.K.K v.emb s * ⟨c, m⟩⁻¹, show c * D.B.dec v.emb s * c⁻¹ ∈ (D.K.prime (D.B.place v.emb)).place.D from
      E ▸ Place.mem_D_smul.2 (D.B.mem_D.2 ⟨s, by group⟩)⟩
    simp only [epow_eq, iff, a.map_mul, a.map_inv, D.K.ε.map_mul, D.K.ε.map_inv, mul_inv_cancel_comm] at this
    rw [← this, show D.K.ε (D.B.loc D.K.K v.emb s) = fixingCyclotomicCharacter s from D.B.eps_dec]
  rw [show cond k.dual a⁻¹ a (D.B.loc D.K.K v.emb s) = a (D.B.loc D.K.K v.emb (if k.dual then s⁻¹ else s)) by cases k.dual <;> simp, key, OrdinaryZero.sgn]
  congr 2; split_ifs <;> simp

variable (S 𝔬 k) in
structure Val (x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R) where
  simple : MC.Simple (X.𝔱.fr n S) X.𝔱.𝔫 (RankInduction₂.hecke (sheet X.𝔜 S n))
  valueUnobstructed : RankInduction₂.IsUnobstructed₃ (X.𝔜.pt 0 n) S
  h : NormalisedHeckeRing X.𝔜 S n →ₐ[OO W] R
  ab : Above h x
  ch : IsOpChar (X.𝔱.fr n S) X.𝔱.𝔫 (x.comp (plainDataHom _ D n)).toRingHom (h ∘ TrivialZeroProductFormula.th _ _)
  Θ : Sys D.K R
  sys : (EF.Companions₂.zetaOfOperator 𝔬 k.dual).IsSys (X.𝔱.fr n S) (h ∘ TrivialZeroProductFormula.th _ _) Θ
  ρ : MatRep D.K.G (Fin (n + 1)) R
  ρ_eq : ∀ g, ρ g = k.rep ((uP (OO W) D Empty n).map x).mat g
  norm : ∀ T ≥ 𝔬.X ⊔ S, ∀ T' (l : T ≤ T'), down l (Θ T') = euler ρ T T' * Θ T

variable {x : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] R} {w : Fin (n + 1) → ℤ}

theorem exists_val (a : MC.Simple (X.𝔱.fr n S) X.𝔱.𝔫 (RankInduction₂.hecke (sheet X.𝔜 S n))) (U : RankInduction₂.IsUnobstructed₃ (X.𝔜.pt 0 n) S) (b : JetLifting.Based S) {h : NormalisedHeckeRing X.𝔜 S n →ₐ[OO W] R} (ab : Above h x) :
    Nonempty (Val S 𝔬 k x) := by
  have := isLocal x
  have ch := TrivialZeroProductFormula.isOpChar a h.toRingHom
  rw [TrivialZeroProductFormula.above_comp ab] at ch
  have ch := ch ⟨(isLocal (x.comp (plainDataHom _ D n))).1⟩
  obtain ⟨Θ, sy⟩ := TrivialZeroProductFormula.exists_sys 𝔬 k.dual a.deep ch
  obtain ⟨s, ⟨_, le, rfl⟩, -⟩ := TrivialZeroProductFormula.exists_lift U ∅ b x ab.1
  obtain ⟨r, e, q⟩ := TrivialZeroProductFormula.exists_rep s (le_sup_left.trans le)
  rw [← JetLifting.plainToLadder_data] at q
  obtain ⟨ρ, e', nm⟩ := TrivialZeroProductFormula.down_eq 𝔬 k a.deep ch sy q
  exact ⟨a, U, h, ab, ch, Θ, sy, ρ, fun g => by rw [e', e, JetLifting.map_comp, JetLifting.map_plainToLadder]; rfl, nm⟩

theorem exists_above_pt {O : Type} [CommRing O] [IsScal p O] (𝔜 : RankInduction₂.Chain O A) (n) : ∀ᶠ S in high A, ∀ (E : Scal O) (x : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ), IsIntegrallyClosed E.Λ → IsLocalHom x →
    RegAt ((sheet 𝔜 S n).comap (plainToLadder O D n)) (RingHom.ker x) → ∃ h : NormalisedHeckeRing 𝔜 S n →ₐ[O] E.Λ, Above h x := by
  filter_upwards [(exists_above (𝔜 := 𝔜) (n := n)).filter_mono (inf_le_left : high A ≤ _)] with S ex E x nl l r
  obtain ⟨h, ab, -⟩ := ex E _ (NearRatio.cst x) nl l (fun a m => (congrArg (algebraMap E.Λ E.κ) (show x a = 0 from r.le m)).trans (map_zero _)) r
  refine ⟨h.pt, r.le, fun θ => (ab.2 θ).imp fun a => .imp fun b ⟨r, e, m⟩ => ⟨.of_ne_zero fun z => r.ne_zero ?_, FaithfulSMul.algebraMap_injective E.Λ E.κ ?_, m⟩⟩
  · exact (congrArg (algebraMap E.Λ E.κ) z).trans (map_zero _)
  · rw [map_mul, ← h.3]; exact e

variable (k u x w) in
def HasInertialWeight : Prop := ∀ (g : Dec u.1.1) i, g.1.1 ∈ u.1.1.place.I → x ((uP (OO W) D Empty n).δ u g (.rev i)) = epow (OO W) g.1 (OrdinaryZero.sgn k (w i))

theorem res_δ (v g i) : residue R (x ((uP (OO W) D Empty n).δ v g i)) = 1 := have := isLocal x; res_one.1 (Pl.uP_mem x (.inl (.loc (.par (.δ v g i)))))

variable (W) in
structure Gauss [Algebra (Z2 p) R] (ι : 𝕆 R →+* C) : Prop where
  z2 : ∀ z : Z2 p, algebraMap _ R z = MC.const W R (algebraMap (Witt p) W (algebraMap _ _ z))
  point : IsPoint ι
  fits : ∀ a, restrictToBase ι (MC.const W R a) = algebraMap ℂ_[p] C (Ints.e a)
  inj : Function.Injective (restrictToBase ι)

namespace Gauss
variable [Algebra (Z2 p) R] {ι : 𝕆 R →+* C} (G : Gauss W ι)
include G
theorem witt (y : Witt p) : restrictToBase ι (MC.const W R (algebraMap _ W y)) = algebraMap ℂ_[p] C y := by rw [G.fits, Fits.e_witt]
theorem pt : An.IsPt p ι := ⟨G.point, fun z => (congrArg (restrictToBase ι) (G.z2 z)).trans (G.witt _)⟩

theorem injective [IsIntegrallyClosed R] : Function.Injective ι := by
  have := Ring.DimensionLEOne.of_isIntegral (OO W) R
  have : IsDedekindDomain R := {}
  obtain ⟨π, e⟩ := maximalIdeal_isPrincipal_of_isDedekindDomain R
  have e : maximalIdeal (𝕆 R) = .span {algebraMap R _ π} := by rw [𝕆.maximalIdeal_eq, e, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  refine (RingHom.injective_iff_ker_eq_bot ι).2 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ (IsNoetherian.noetherian _) (fun a m => ?_) (maximalIdeal_le_jacobson _))
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (e.le (le_maximalIdeal (RingHom.ker_ne_top ι) m))
  rcases mul_eq_zero.1 ((map_mul ι _ _).symm.trans m) with z | z
  · simp [(map_eq_zero_iff (restrictToBase ι) G.inj).1 z]
  · exact Ideal.mul_mem_mul (e.ge (Ideal.mem_span_singleton_self _)) z
end Gauss

namespace Val
variable (V : Val S 𝔬 k x)
def ω : Rˣ := (Matrix.detMonoidHom.comp (cpt V.ρ σ.v)).toHomUnits (art σ.v.K primeUnit₂)
include V

theorem flag : conditionSolutionIdeal (OO W) 0 D.K.G {} S ≤ RingHom.ker x := (TrivialZeroProductFormula.conditionSolutionIdeal_le V.valueUnobstructed ∅).trans V.ab.1
theorem isPlain_closedPoint : IsPlainSolution 0 D.K.G R S ((uP (OO W) D Empty n).map x) := have := isLocal x; (JetLifting.std_zero_G.plainSolutionIdeal_le x).1 (le_sup_left.trans V.flag)
theorem le : RankInduction₂.hecke (sheet X.𝔜 S n) ≤ RingHom.ker (x.comp (plainDataHom _ D n)) := by rw [RankInduction₂.hecke, ← JetLifting.plainToLadder_data]; exact fun _ m => V.ab.1 m
theorem sysAt : TrivialZeroProductFormula.SysAt S X.𝔜 (EF.Companions₂.zetaOfOperator 𝔬 k.dual) x V.Θ := ⟨_, V.ab, V.sys⟩

theorem chars (i s) : An.chars (X.𝔱.fr n S) (x.comp (plainDataHom _ D n)).toRingHom σ.v k.dual i s = x ((uP (OO W) D Empty n).δ u (OrdinaryZero.arg σ s) i.rev) :=
  (OrdinaryZero.chars_eq σ _ (g := (x.comp (plainDataHom _ D n)).toRingHom) (V.simple.rel.trans V.le) i s).trans (congrArg x (OrdinaryZero.data_δ ..))

theorem wild (i) : ∃ η : (wildLev D.K).H →* Rˣ, ∀ v g, x ((uP (OO W) D Empty n).δ v g i) = η ((wildLev D.K).loc v.1.place g.1) := by
  refine ⟨((Units.map (An.Find.pt (X.𝔱.fr n S) (x.comp (plainDataHom _ D n)).toRingHom).toMonoidHom).comp ((X.𝔱.fr n S).y.δ i)).comp ((wildLev D.K).mapH S le_rfl).toMonoidHom, fun v g => ?_⟩
  rw [MonoidHom.comp_apply, show ((wildLev D.K).mapH S le_rfl).toMonoidHom _ = _ from (wildLev D.K).levelNormHom_loc S le_rfl (w := v.1.place) v.2 g.1.2, ← OrdinaryZero.data_δ]
  exact ((An.Find.pt_apply (X.𝔱.fr n S) (x.comp (plainDataHom _ D n)).toRingHom _).trans ((RingHom.sub_mem_ker_iff (x.comp (plainDataHom _ D n))).1 (V.le (V.simple.rel ((X.𝔱.fr n S).δ v g i))))).symm

theorem ω_eq {s} (e : recip s = primeUnit₂) : (V.ω σ).1 = ∏ i, x ((uP (OO W) D Empty n).δ u (OrdinaryZero.arg σ (weilToGalois s)) i) := by
  have := isLocal x
  refine (congrArg Matrix.det (V.ρ_eq _)).trans ((OrdinaryZero.det_rep σ _ V.flag).trans (Finset.prod_congr rfl fun i _ => ?_))
  obtain ⟨η, h⟩ := V.wild i
  have h := (at_site σ η h fun _ _ => res_δ ..).2
  rw [← h, ← h, ← Blk.onUnits_recip, e]; rfl

theorem hasWt (wt : HasInertialWeight k u x w) : letI d := determinantAboveP ((uP (OO W) D Empty n).map x).toPar; HasWt σ.v (cond k.dual d⁻¹ d) (∑ i, w i) := by
  choose η h using V.wild
  have e := Classical.epsilon_spec (⟨∏ i, η i, fun v g => by simp [h]⟩ : ∃ d : (wildLev D.K).H →* Rˣ, ∀ (v : WildPrime D.K) (g : Dec v.1),
    (d ((wildLev D.K).loc v.1.place g.1)).1 = ∏ i, x ((uP (OO W) D Empty n).δ v g i))
  obtain ⟨a, b⟩ := at_site σ _ (fun v g => (e v g).symm) fun v g => by simp only [map_prod, res_δ, Finset.prod_const_one]
  refine ⟨a, fun s z => (b s).trans ?_⟩
  rw [← Equiv.prod_comp Fin.revPerm, show fixingCyclotomicCharacter s ^ ∑ i, w i = ∏ i, fixingCyclotomicCharacter s ^ w i from Finset.sum_smul (f := w) (s := .univ) (x := Additive.ofMul (fixingCyclotomicCharacter s)), Units.coe_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => (wt _ i (OrdinaryZero.arg_mem σ s z)).trans (by rw [epow_eq, OrdinaryZero.ε_arg])

theorem small {T} (l : S ≤ T) (ne : (tames T).Nonempty) : MC.Small T V.ρ := by
  have := isLocal x
  have s := V.isPlain_closedPoint
  have m := Pl.uP_mem x
  have e := V.ρ_eq
  generalize (uP (OO W) D Empty n).map x = P at s m e
  have c (i j) : IsCont R (P.mat · i j) := isCont_self_iff.2 fun n a => (isCont_self_iff.1 (s.cont i j) n a).mono fun g h => by
    simp only [RankInduction₂.Sol.mat, s.x, Gal.toMat_apply, ← mul_sub]; exact Ideal.mul_mem_left _ _ h
  have un (g) (h : g ∈ inertiaOff D.K.G T.set) : P.mat g = 1 := by simp [RankInduction₂.Sol.mat, s.x, s.unr g (h.imp fun _ => .imp_left (mt (l ·)))]
  have one (g) : (P.mat g).map (residue R) = 1 := by
    rw [RankInduction₂.Sol.mat, Gal.map_toMat, show (P.x g).y.map (residue R) = 1 from congrArg (·.y) (JetLifting.res_iff.2 fun a => m (.inl (.x g a))), Gal.toMat_one]
  have one (g) : (residue R).mapMatrix (V.ρ g - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero, e, Kind.rep]; split_ifs <;> simp [Matrix.transpose_map, one]
  refine ⟨⟨PComplete.mem_maximalIdeal p R, fun i j => ?_, fun g h => ?_⟩, fun g i j => (residue_eq_zero_iff _).1 (congrFun₂ (one g) i j), ne⟩ <;> simp only [e, Kind.rep] <;> split_ifs
  exacts [(c j i).comp continuous_inv, c i j, by rw [un g⁻¹ (h.imp fun w => .imp_right w.I.inv_mem), Matrix.transpose_one], un g h]

theorem cont [EF.Companions₂.Big D W] [Algebra (Z2 p) R] [CharZero R] {ι : 𝕆 R →+* C} (G : Gauss W ι) (wt : HasInertialWeight k u x w) (gap : ∀ a b, a < b → w b + 2 ≤ w a) (T) (l : 𝔬.X ⊔ S ≤ T)
    (𝒯 : An.Torus σ.v.K) (π) (h : 𝒯.IsGlobalTwistAt T π) : ∃ f, 𝒯.Continues (C := C) (𝔬.M σ.v) 𝔨.s (An.bound w) (An.ref R w) (V.ω σ) (Iwasawa.push _ π (V.Θ T)) ⟨C, ι, G.pt⟩ f := by
  have : IsLocalHom (x.comp (plainDataHom _ D n)).toRingHom := ⟨(isLocal (x.comp (plainDataHom _ D n))).1⟩
  obtain ⟨a, ne, ω, e, H⟩ := An.ordinary (C := C) (𝔬 := 𝔬) (dual := k.dual) V.simple.deep (OrdinaryZero.consts _ G.z2) V.ch (by cases k.dual <;> constructor) V.sys
    (OrdinaryZero.hasWts σ _ _ (V.simple.rel.trans V.le) gap fun g i m => (congrArg x (OrdinaryZero.data_δ ..)).trans (wt g i m))
  obtain ⟨s, hs⟩ := Blk.recip_surjective (primeUnit₂ : σ.v.Kˣ)
  obtain rfl : ω = V.ω σ := Units.ext (by rw [V.ω_eq σ hs, e s (congrArg Units.val hs)]; exact Fintype.prod_equiv Fin.revPerm _ _ fun _ => V.chars ..)
  obtain ⟨⟨ε⟩, H⟩ := H T (by rwa [TrivialZeroProductFormula.zetaOfOperator_X]) 𝒯 π h
  obtain ⟨f, H, -⟩ := H ⟨C, ι, G.pt⟩ fun a => (congrArg (restrictToBase ι) (OrdinaryZero.scalars_eq _ a)).trans (G.fits a)
  exact (H.of_smul rfl ε (.of_ne_zero ne) (Homeomorph.mulLeft₀ (restrictToBase ι a) ((map_ne_zero_iff _ G.inj).2 ne)).isClosedEmbedding).imp fun _ => And.left
end Val

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.Lw
