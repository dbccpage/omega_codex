import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Rings
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Denominator
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.OrdinaryZero.Characters
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.CosetParts
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.Continuation
import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Primitive
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.Circle
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open ArtinSoluble.L (Chars cmType)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.L.Loc (Z2)
open scoped Classical MC An
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {O R R' Λ : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} {u : DistinguishedWildPrimes D}
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R']

theorem lt_bound (h : Fin n → ℤ) (i) : |h i| < An.bound h :=
  (Finset.single_le_sum (f := (|h ·| + 1)) (fun _ _ => by positivity) (Finset.mem_univ i)).trans (le_mul_of_one_le_left (by positivity) (by omega))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem exists_char [Algebra O R] {k : Kind O D} (σ : Site k u) (mu : ∃ ζ : σ.v.K, IsPrimitiveRoot ζ p) (g : 𝕋 O D.K n →ₐ[O] R) [l : IsLocalHom g]
    (rel : rel₀ _ n S ≤ RingHom.ker g) {i h} (wt : ∀ x : Dec u.1.1, x.1.1 ∈ u.1.1.place.I → g ((uT O D.K n).δ u x i) = epow O x.1 (sgn k h)) :
    ∃ δ : σ.𝒯.G →* Rˣ, (∀ s, δ (σ.𝒯.π s) = g ((uT O D.K n).δ u (arg σ s) i)) ∧ ∀ z : σ.v.Kˣ, ‖z.1‖ = 1 → ∃ c, δ (σ.𝒯.S.π z) = algebraMap O R c := by
  have : IsLocalHom (algebraMap O R) := ⟨fun a u => by simpa using (l.1 (algebraMap O _ a) (by rwa [g.commutes])).map (Ser.ev O fun _ => (0 : O))⟩
  have c := ((rel₀_le_ker g).1 rel).1 u i
  have e (w : L.Blk.weil σ.v.K) (z : L.Blk.deg w.1 = 0) := wt _ (arg_mem σ (weilToGalois w) ((L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, z⟩))
  have ct : Continuous (arg σ) := σ.e.continuous.comp (continuous_inv.if_const _ continuous_id)
  obtain ⟨δ, hδ⟩ := σ.𝒯.exists_desc mu ⟨⟨fun s => g ((uT O D.K n).δ u (arg σ s) i), by
      rw [arg, inv_one, ite_self, map_one σ.e, wt 1 (Subgroup.one_mem _)]; simp [epow]⟩, fun a b => by
      dsimp only [arg]; split_ifs
      · rw [mul_inv_rev, map_mul σ.e, c.mul, mul_comm]
      · rw [map_mul σ.e, c.mul]⟩ (c.cont.comp ct) (fun s => by simpa [uT, Dat.of, Par.of] using (Ser.isLocalHom_iff g).1 l (.par (.δ u (arg σ s) i))) (k := h)
    fun w z => (e w z).trans (by rw [epow, ε_arg, map_padicIntHom₂])
  exact ⟨δ, hδ, L.Blk.recip_surjective.forall.2 fun w z => by rw [σ.𝒯.π_recip]; exact ⟨_, (hδ _).trans (e w ((L.Blk.Sen.norm_recip_eq_one w).1 z))⟩⟩

theorem measureMap_twist_of_eq_one {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (j : R →+* R') [IsLocalHom j] {η : G →* Rˣ} (h : ∀ g, j (η g) = 1) (θ) :
    MC.measureRingMap j (MC.tw η θ) = MC.measureRingMap j θ := by
  have t := MC.Det.tw_spec (p := p) (χ := η) fun g u => by simpa [h] using u.map j
  have e g : (MC.measureRingMap j).comp (MC.tw η) (Iwasawa.of _ g) = MC.measureRingMap j (Iwasawa.of _ g) := by
    rw [RingHom.comp_apply, t.2.1, RingHom.map_mul, MC.measureRingMap, Iwasawa.mapCoeff_algebraMap, ← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, h]; simp
  refine RingHom.congr_fun (MC.Det.hom_ext (p := p) (φ := (MC.measureRingMap j).comp (MC.tw η)) (ψ := MC.measureRingMap j) (fun g u => ?_) (fun r => congrArg (MC.measureRingMap j) (t.1 r)) e) θ
  rw [e] at u
  simpa [MC.measureRingMap] using u.map (Iwasawa.aug (MC.𝕆 R') G)

open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Companions₂.Big D W] {k : Kind (OO W) D} (σ : Site k u)
  [CommRing Λ] [IsDomain Λ] [IsPrincipalIdealRing Λ] [Algebra (OO W) Λ] [Algebra (OO W) R] [Algebra (Z2 p) R'] {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {𝔨 : MC.GlobalChoices₂ D.B} (𝔬 : MC.FieldChoices 𝔨 𝔫)

include 𝔬 in
theorem has_mu (v : D.B.PrimesAboveP D.K.K) : ∃ ζ : v.K, IsPrimitiveRoot ζ p := letI := 𝔬.alg
  𝔫.X.mu.elim fun _ h => ⟨_, h.map_of_injective ((𝔬.𝔰.X.π v).comp (algebraMap 𝔫.fld _)).injective⟩

theorem isKind (d) : An.IsKind 𝔬 d (Companions₂.zetaOfOperator 𝔬 d) := by cases d; exacts [.std, .dual]

set_option maxHeartbeats 800000 in
theorem family [IsDomain R] (ι : Λ →+* C) (inj : Function.Injective ι) (bdd : ∃ M, ∀ w, ‖ι w‖ ≤ M) (cst : ∀ a, ι (MC.const W Λ a) = algebraMap ℂ_[p] C (MC.Ints.e a))
    (i : Λ →ₐ[OO W] R) (e : R →ₐ[OO W] Λ) (j : R →+* R') [IsLocalHom j]
    (z2 : ∀ z : Z2 p, j (i (MC.const W Λ (algebraMap (L.Op.Witt p) W (algebraMap _ _ z)))) = algebraMap _ R' z)
    (g : 𝕋 (OO W) D.K n →ₐ[OO W] R) [l : IsLocalHom g] (dp : S.IsDeep) (rel : rel₀ _ n S ≤ RingHom.ker g) {θ Θ} (ch : MC.IsOpChar 𝔣 𝔫 g.toRingHom θ)
    (sys : (Companions₂.zetaOfOperator 𝔬 k.dual).IsSys 𝔣 θ Θ) {h : Fin (n + 1) → ℤ} (gap : ∀ a b, a < b → h b + 2 ≤ h a)
    (wt : ∀ (x : Dec u.1.1) i, x.1.1 ∈ u.1.1.place.I → g ((uT (OO W) D.K n).δ u x (.rev i)) = epow (OO W) x.1 (sgn k (h i))) (a : Fin (n + 1))
    (fix : ∀ x, j (i (e (g ((uT (OO W) D.K n).δ u x a.rev)))) = j (g ((uT (OO W) D.K n).δ u x a.rev))) :
    ∃ ω : R'ˣ, ω = j (∏ i, g ((uT (OO W) D.K n).δ u (arg σ (L.art _ primeUnit₂)) i)) ∧
      ∀ T ≥ (Companions₂.zetaOfOperator 𝔬 k.dual).X ⊔ S, ∀ (𝒯 : An.Torus σ.v.K) (π) (pr : 𝒯.G →ₜ* σ.𝒯.G), 𝒯.IsGlobalTwistAt T π → (∀ z, pr (𝒯.S.π z) = σ.𝒯.S.π z) →
      ∀ x : An.BanachAlgebraPoint p R' C, (∀ w, x.baseRingHom₂ (j (i w)) = algebraMap _ _ (ι w)) →
      ∃ f, 𝒯.Continues (𝔬.M σ.v) 𝔨.s (An.bound h) (An.ref R' h) ω (Iwasawa.push _ π (MC.measureRingMap j (Θ T))) x f ∧ ∀ χ ∈ {χ : Chars 𝒯.G C | ∃ m, OfType (χ.comp 𝒯.S.π) m ∧
        (∀ x ∈ cmType σ.v.K 𝔨.s, An.bound h ≤ m x) ∧ (∀ x ∉ cmType σ.v.K 𝔨.s, m x ≤ -An.bound h) ∧
        ∀ w, χ.comp 𝒯.S.π (recip w) * ι (e (g ((uT (OO W) D.K n).δ u (arg σ (weilToGalois w)) a.rev))) = algebraMap _ C (L.Blk.mono (m · + h a) (recip w))}, f χ = 0 := by
  obtain ⟨_, al⟩ : ∃ _ : Algebra (Z2 p) R, ∀ z : Z2 p, algebraMap _ R z = i (MC.const W Λ (algebraMap (L.Op.Witt p) W (algebraMap _ _ z))) :=
    ⟨(i.toRingHom.comp ((MC.const W Λ).comp ((algebraMap (L.Op.Witt p) W).comp (algebraMap _ _)))).toAlgebra, fun _ => rfl⟩
  have : IsLocalHom g.toRingHom := ⟨l.1⟩
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  have := (ι.comp e.toRingHom).charZero
  have ic c : i (MC.const W Λ c) = MC.const W R c := i.commutes _
  have hw := hasWts σ 𝔣 g rel gap wt
  choose δ hδ un using fun i => exists_char σ (has_mu 𝔬 _) g rel (wt · i)
  have chr i w : An.chars 𝔣 g.toRingHom σ.v k.dual i (weilToGalois w) = δ i (σ.𝒯.S.π (recip w)) := by rw [σ.𝒯.π_recip, hδ]; exact chars_eq σ 𝔣 (g := g.toRingHom) rel ..
  obtain ⟨η, hη⟩ : ∃ η : σ.𝒯.G →* Rˣ, ∀ t, (η t).1 * δ a t = i (e (δ a t)) :=
    ⟨(Units.map (i.comp e).toMonoidHom).comp (δ a) * (δ a)⁻¹, fun t => Units.inv_mul_cancel_right _ (δ a t)⟩
  have one t : j (η t) = 1 := ((δ a t).isUnit.map j).mul_right_cancel <| by
    obtain ⟨s, rfl⟩ := σ.𝒯.onto t
    rw [← j.map_mul, hη, hδ, fix, one_mul]
  obtain ⟨d, ne, ω, hω, H⟩ := An.ordinary_tw C dp (consts g fun z => (al z).trans (ic _)) ch (isKind 𝔬 _) sys hw
  refine ⟨ω.map j, ?_, fun T le 𝒯 π pr at_ hpr x fit => ?_⟩
  · obtain ⟨w, q⟩ := L.Blk.recip_surjective (K := σ.v.K) primeUnit₂
    refine congrArg j ((hω w (congrArg Units.val q)).trans (Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_))
    rw [chr, q, σ.𝒯.π_eq]; exact hδ ..
  obtain ⟨⟨ε⟩, H⟩ := H T le 𝒯 π at_
  obtain ⟨η', q⟩ : ∃ η' : 𝒯.G →* Rˣ, ∀ t, η' t = η (pr t) := ⟨η.comp pr.toMonoidHom, fun _ => rfl⟩
  have tw : An.Find.IsTw η' := ⟨fun t u => by simpa [q, one] using u.map j, fun t m => by
    obtain ⟨z, n, rfl⟩ := 𝒯.alone.onto t m
    obtain ⟨c, hc⟩ := un a z n
    rw [q, hpr, ← mul_eq_right (b := δ a (σ.𝒯.S.π z)), Units.ext_iff, Units.val_mul, hη, hc, e.commutes, i.commutes]⟩
  rw [show Iwasawa.push _ π (MC.measureRingMap j (Θ T)) = MC.measureRingMap j (Iwasawa.push _ π (Θ T)) from Iwasawa.push_mapCoeff .., ← measureMap_twist_of_eq_one j (η := η') (by simp [q, one]),
    show (ω.map j : R'ˣ) = (ω * η' (𝒯.S.π primeUnit₂) ^ (n + 1)).map j by ext; simp [q, one]]
  refine drop ι inj bdd i.toRingHom (fun z => ⟨_, by rw [cst, MC.Fits.e_witt]; rfl, (al z).symm⟩) (IsRegular.of_ne_zero ne) hw.anti
    (fun i => by have := abs_lt.1 (lt_bound h i); omega) (An.Diag.ext_twist tw.small tw.unr ε).choose _ ?_ (fun y fy => ?_) j (fun z => by rw [al, z2]) x fit
  · rintro χ ⟨m, ty, big, -⟩
    refine An.Find.mem_dom (fun z n => (ty z n).trans ((IsScalarTower.algebraMap_apply _ ℂ_[p] _ _).trans (congrArg _ ?_))) big
    rw [L.Loc.algHom_apply]; exact (map_prod (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (Finset.prod_congr rfl fun _ _ => map_zpow₀ _ _ _)
  replace fy w : y.baseRingHom₂ (i w) = _ := fy w
  refine (H y (fun c => by rw [scalars_eq, ← ic, fy, cst, ← IsScalarTower.algebraMap_apply]) η' tw primeUnit₂ rfl).imp fun f hf => ⟨hf.1, ?_⟩
  rintro χ ⟨m, -, big, mov, eq⟩
  refine hf.2 a χ (fun s => i (e (δ a (σ.𝒯.π s)))) (fun w => by rw [chr, q, hpr, hη, σ.𝒯.π_recip]) ⟨m, big, fun x mem i => ?_, fun w => ?_⟩
  · have := abs_lt.1 (lt_bound h i)
    have := mov x (by simpa [cmType, Bool.eq_not_iff] using mem)
    omega
  rw [fy, hδ, Algebra.smul_def, ← RingHom.map_mul, IsScalarTower.algebraMap_apply ℂ_[p] C y.A]
  exact congrArg _ ((eq w).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] _ _))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open ArtinSoluble.L.Loc (Z2)
open Pat (OO)
open scoped Classical MC An
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {W H : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W]
  {D : Setting p} [Companions₂.Big D W] {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra (OO W) C] {N : Num (OO W) C} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases (OO W) A}
  {𝔜 : Chain (OO W) A} {ζ : OrdinaryEigenvalueData 𝔜} {σ : Site ζ.toKind u} {P : Pt S N B} {i₀ : Fin D.N} {b j₀ : ℤ} {c : Test σ P i₀ b} {z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] N.Λ}
  (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K} {𝔨 : MC.GlobalChoices₂ D.B} {𝔬 : MC.FieldChoices 𝔨 𝔫} [CommRing H] [Algebra (OO W) H]

theorem const_inj {Λ : Type} [CommRing Λ] [IsCNL Λ] : Function.Injective (algebraMap Λ (MC.𝕆 Λ)) := fun a b e => by
  rw [← MC.𝕆.of_C, ← MC.𝕆.of_C] at e
  simpa [MC.𝕆.coeff_of, -MC.𝕆.of_C] using congrArg (MC.𝕆.coeff 0) e

theorem const_zero {O U : Type} [CommRing O] [CommRing U] [Algebra O U] {E : Scal O} {R} (x : Tay E U R) (a : U) (c : O) (e : x.f a = algebraMap _ _ (x.pt a))
    (z : x.pt (a - algebraMap O U c) = 0) : a - algebraMap O U c ∈ x.ker := by
  rw [map_sub, sub_eq_zero, AlgHom.commutes] at z
  rw [RingHom.sub_mem_ker_iff, e, z, AlgHom.commutes]; rfl

theorem above_δ {O : Type} [CommRing O] [IsScal p O] {𝔜 : Chain O A} {E : Scal O} {R : ArtinLocalAlgebra E.κ} (x : Tay E (PlainUniversalRingEmpty O D n) R) (h : Tay E (NormalisedHeckeRing 𝔜 S n) R) (ab : Above h.f x.f) (v g i) :
    h.f.comp (Algebra.algHom O (𝕋 O D.K n) _) ((uT O D.K n).δ v g i) = x.f ((uP O D Empty n).δ v g i) :=
  (AlgHom.congr_fun (NearRatio.above_eq ab) _).trans (congrArg x.f (data_δ v g i))

set_option maxHeartbeats 1200000 in
theorem model (Z : Centre ζ (𝔬.M σ.v) c j₀ z) {h : Tay N.E H R} {d : 𝕋 (OO W) D.K n →ₐ[OO W] H} {I} (Φ : Fam h (d '' I)) (μ : ∀ T : D.K.Lev, Meas H T.LevelClassGroup)
    (ht : ζ.t = 𝔨.s) (hX : (Companions₂.zetaOfOperator 𝔬 ζ.dual).X = ζ.X) (cst : ∀ a : W, MC.const W C a = algebraMap ℂ_[p] C (MC.Ints.e a)) (dp : S.IsDeep)
    (big : An.bound (twistedWeights₂ D n j₀) ≤ b) (gap : ∀ a b, a < b → twistedWeights₂ D n j₀ b + 2 ≤ twistedWeights₂ D n j₀ a) (lz : IsLocalHom z) {𝔠} (fl : conditionSolutionIdeal _ 0 D.K.G 𝔠 S ≤ RingHom.ker z)
    (idx : ∃ i, twistedWeights₂ D _ j₀ i = -D.h i₀ ∧ ∀ s, z ((uP _ D Empty _).δ u (arg σ s) (.rev i)) = P.a (σ.chr i₀ s))
    (rel : ∀ a ∈ rel₀ (OO W) n S, a ∈ I)
    (wt : ∀ (x : Dec u.1.1) i, x.1.1 ∈ u.1.1.place.I → (uT (OO W) D.K n).δ u x (.rev i) - epow (OO W) x.1 (sgn ζ.toKind (twistedWeights₂ D n j₀ i)) ∈ I)
    (fix : ∀ x i, h.f.comp d ((uT (OO W) D.K n).δ u x i) = algebraMap N.E.Λ R (z ((uP _ D Empty n).δ u x i)))
    (pt : h.pt.comp d = z.comp (plainDataHom _ D n)) (val : ∀ T, (ζ.X ⊔ S).DeepLE T → meas (Z.Θ T) = h.pt ∘ μ T)
    (sys : ∀ (F : Type) [CommRing F] [IsCNL F] [PComplete p F] [Algebra (OO W) F] (g : H →ₐ[OO W] F), IsLocalHom (g.comp d) →
      ∃ θ Θ, MC.IsOpChar 𝔣 𝔫 (g.comp d).toRingHom θ ∧ (Companions₂.zetaOfOperator 𝔬 ζ.dual).IsSys 𝔣 θ Θ ∧ ∀ T ≥ (Companions₂.zetaOfOperator 𝔬 ζ.dual).X ⊔ S, meas (Θ T) = g ∘ μ T) :
    Nonempty (Z.Model 1 fun T => h.f ∘ μ T) := by
  obtain ⟨Λ, F, out, e, g, i, j, ⟨le, lg, lj⟩, inj, nil, ji, ei, og, eg, zero⟩ := Φ
  have : IsPrincipalIdealRing N.E.Λ := pid (OO W) N.Λ
  have np : ¬ IsUnit (p : Λ) := fun u => PComplete.mem_maximalIdeal p N.E.Λ (map_natCast e p ▸ u.map e)
  have : PComplete p Λ := .of_mem (maximalIdeal _) np
  have : PComplete p F := .of_mem (maximalIdeal _) fun u => np (map_natCast j p ▸ u.map j)
  obtain ⟨_, z2⟩ : ∃ _ : Algebra (Z2 p) Λ, ∀ a, algebraMap (Z2 p) Λ a = algebraMap N.E.Λ Λ (Z.alg.algebraMap a) :=
    ⟨((algebraMap N.E.Λ Λ).comp Z.alg.algebraMap).toAlgebra, fun _ => rfl⟩
  have ez a : e (j (g.comp d a)) = z (plainDataHom _ D n a) := (eg _).trans (AlgHom.congr_fun pt a)
  have eδ x i := (ez ((uT (OO W) D.K n).δ u x i)).trans (congrArg z (data_δ ..))
  have l : IsLocalHom (g.comp d) := ⟨fun a u => (Ser.isLocalHom_ser (plainDataHom (OO W) D n)).1 _ (lz.1 _ (by rw [← ez]; exact (u.map j).map e))⟩
  obtain ⟨θ, Θ, ch, sy, ms⟩ := sys F g l
  obtain ⟨a, wa, ca⟩ := idx
  obtain ⟨e', he⟩ : ∃ e' : F →ₐ[OO W] N.E.Λ, ∀ a, e' a = e (j a) := ⟨⟨e.comp j, fun c => by rw [← i.commutes]; exact ei _⟩, fun _ => rfl⟩
  obtain ⟨ω, hω, ex⟩ := family (Λ := N.E.Λ) (C := C) σ 𝔬 N.Λ.val.toRingHom Subtype.val_injective
    (let ⟨M, _, _, _, bd⟩ := P.point; ⟨_, fun w => (congrArg norm (P.ι_eq w)).ge.trans (bd 0 _ (by simp))⟩) cst i e' j
    (fun a => (ji _).trans ((congrArg _ (Subtype.ext (((cst _).trans (congrArg _ (MC.Fits.e_witt _))).trans
      ((Z.z2 a).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] _ _)).symm))).trans (z2 a).symm))
    (g.comp d) dp (fun a m => zero _ ⟨a, rel a m, rfl⟩) ch sy gap
    (fun x i m => (sub_eq_zero.1 ((map_sub (g.comp d) _ _).symm.trans (zero _ ⟨_, wt x i m, rfl⟩))).trans ((g.comp d).commutes _)) a
    fun x => inj (by rw [ji, he, eδ, out.commutes]; exact ((og _).trans (fix ..)).symm)
  have anti : StrictAnti (twistedWeights₂ D n j₀) := fun a b l => by have := gap a b l; omega
  rw [hX] at ms ex
  refine ⟨{ Λ, z2, out, e, loc := le, nil, s := 0, Θ := fun T => MC.measureRingMap j (Θ T), η' := 1, η_eq := fun _ => ⟨map_one out, e.map_one⟩, φ := _, ω
            cont := (An.ContinuationRules.cen_ref_of_strictAnti Λ (𝔬.M σ.v) anti).cont, eq := fun T l => ?_, ext := fun T l 𝒯 π pr at_ hpr x _ fit => ?_ }⟩
  · rw [pow_zero, one_nsmul, one_nsmul, TrivialZeroProductFormula.meas_amap_eq_comp, ms T l.le]
    refine ⟨fun _ => funext fun _ => og _, TrivialZeroProductFormula.meas_inj ((TrivialZeroProductFormula.meas_amap_eq_comp e _).trans (.trans ?_ (val T l).symm))⟩
    rw [TrivialZeroProductFormula.meas_amap_eq_comp, ms T l.le]; exact funext fun _ => eg _
  obtain ⟨f, co, ze⟩ := ex T l.le 𝒯 π pr at_ (DFunLike.congr_fun hpr) x fun w => (congrArg x.baseRingHom₂ (ji w)).trans (fit w)
  rw [← ht] at co ze
  refine ⟨f, by rw [MonoidHom.one_comp, MC.Det.tw_one]; exact co.mono big, fun fi χ q => ze χ ⟨c.m, ?_⟩, fun x' r q => ?_⟩
  · obtain ⟨i, hi, ce⟩ := c.centre
    obtain rfl := hi fi
    rw [q]
    refine ⟨c.γ.centre, fun x m => big.trans (c.rigid x m), fun x m => ((if_pos fi).mp c.moving x m).trans (neg_le_neg big), fun w => ?_⟩
    specialize ce w
    rw [if_pos fi, mul_one] at ce
    rw [he, eδ, ca, wa]
    exact (congrArg (fun t => (c.γ.χ t).1 * _) (σ.𝒯.π_recip w)).trans ce
  let _ : Algebra (Z2 p) N.E.Λ := Z.alg
  have k := (co.map anti (fun i => by have := abs_lt.1 (lt_bound (twistedWeights₂ D n j₀) i); omega) e (fun a => by rw [z2, ← ji, ei]) (x' := x') r q).mono big
  have w : Z.ω = (ω.map e : N.E.Λˣ) := Units.ext <| (const_inj Z.ω_eq).trans <| ((congrArg Matrix.det (Z.ρ_eq _)).trans (det_rep σ _ fl)).trans <|
    ((congrArg e hω).trans ((map_prod (e.comp j) _ _).trans (Finset.prod_congr rfl fun _ _ => eδ _ _))).symm
  have t : Z.Θ T = MC.measureRingMap e (MC.measureRingMap j (Θ T)) := TrivialZeroProductFormula.meas_inj <| (val T l).trans <| .symm <| (TrivialZeroProductFormula.meas_amap_eq_comp e _).trans <| by
    rw [TrivialZeroProductFormula.meas_amap_eq_comp, ms T l.le]; exact funext fun _ => eg _
  rw [MC.measureRingMap, ← Iwasawa.push_mapCoeff] at k
  rw [pow_zero, one_nsmul, w, t]; exact k

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}
  [Fact (7 ≤ p)]
open Pat (OO)
variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [MC.Fits p W] [Algebra (OO W) C] {𝔨 : MC.GlobalChoices₂ D.B}
  {X : Rat.Ctx W A} {𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫} {k : Kind (OO W) D} (H : Real C X 𝔬 k) (f : ∀ S, X.Ops (2 * D.b) S)
include H
local notation "ζ" => Rat.Ctx.zeta X (Companions₂.zetaOfOperator 𝔬 (Kind.dual k)) k f

set_option maxHeartbeats 800000 in
theorem Real.ord (σ : Site (ζ).toKind u) : ∀ᶠ S in high A, ∀ (N : Num (OO W) C) (P : Pt S N X.B) (y : _ →ₐ[OO W] N.Λ), y.comp (comps _ D _) = P.a.comp (comps _ D _) →
    ∀ (j : ℤ) (z'), 2 * D.h 0 + 2 ≤ (if k.dual then -j else j) → Linked (E := N.E) X.𝔜 S u j y (P.z.comp (toK _ D Empty _)) z' →
    ∀ᶠ b in atTop, ∀ i (c : Test σ P i b) (Z : Centre ζ (𝔬.M σ.v) c j z') (R) (x : Tay N.E _ R) (h : Tay N.E (NormalisedHeckeRing X.𝔜 S _) R), x.pt = z' → Above h.f x.f →
    x.sol.toPar = x.const.toPar → Nonempty (Z.Model 1 fun T => h.f ∘ (ζ).ord S _ T) := by
  obtain ⟨_⟩ := H.big
  filter_upwards [TrivialZeroProductFormula.simple H.inp H.ctx.under (2 * D.b + 2 * D.b + 1), (X.𝔜.base 0 (2 * D.b + 2 * D.b + 1)).eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)] with S si U N P y cp j z' hj L
  filter_upwards [eventually_ge_atTop (An.bound (twistedWeights₂ D (2 * D.b + 2 * D.b + 1) j))] with b big i c Z R x h pt ab par
  subst pt
  specialize si (X.𝔱.fr _ S) X.𝔱.𝔫
  have q : (sheet X.𝔜 S (2 * D.b + 2 * D.b + 1)).IsPrime := (U.nice (U.at_of_std (TrivialZeroProductFormula.std ∅))).prime
  have fl := (TrivialZeroProductFormula.conditionSolutionIdeal_le U _).trans L.mem
  have : IsPrincipalIdealRing N.E.Λ := OrdinaryZero.pid (OO W) N.Λ
  have : Module.Finite (OO W) N.E.Λ := N.fin
  have fix v g i : x.f ((uP (OO W) D Empty _).δ v g i) = algebraMap N.E.Λ R (x.pt ((uP (OO W) D Empty _).δ v g i)) := congrArg (·.δ v g i) par
  obtain ⟨Φ⟩ := OrdinaryZero.above_fam q (TrivialZeroProductFormula.norm si).normalisationCompleteNoetherianLocal ab (by rw [NearRatio.above_pt ab]; exact NearRatio.loc_comp L.loc _) L.reg L.regWt le_sup_left <| sup_le ab.1 <| Ideal.span_le.2 <| by
    rintro r ⟨z, v, -, g, i, h, -, e⟩
    rw [e, epow] at z ⊢
    exact OrdinaryZero.const_zero x _ _ (fix v g i) z
  refine OrdinaryZero.model (X.𝔱.fr _ S) Z Φ ((ζ).ord S _) H.t ((TrivialZeroProductFormula.zetaOfOperator_X 𝔬 _).trans H.X_eq.symm) H.const si.deep big (OrdinaryZero.twistedWeights_add_two_le (k := k) hj) L.loc fl (OrdinaryZero.linked_chr σ P L i)
    (fun a m => ?_) (fun g i m => ?_) (fun g i => ?_) (NearRatio.above_pt ab) ?_ fun F _ _ _ _ g l => ?_
  · exact Ideal.mem_sup_left (OrdinaryZero.mem_hecke.2 (si.rel m))
  · rw [Set.mem_setOf_eq, map_sub (plainDataHom (OO W) D _), OrdinaryZero.data_δ, epow, AlgHom.commutes]
    refine Ideal.mem_sup_right (Ideal.subset_span ⟨?_, u, u.2, g, i.rev, OrdinaryZero.sgn (ζ).toKind (twistedWeights₂ D _ j i), m, by rw [epow]⟩)
    rw [map_sub x.pt, AlgHom.commutes]
    exact sub_eq_zero.2 (OrdinaryZero.linked_wt σ P m cp hj L fl i)
  · exact (OrdinaryZero.above_δ x h ab u g i).trans (fix u g i)
  · obtain ⟨h', ab', e⟩ := Z.val
    obtain rfl := OrdinaryZero.above_unique q ab ab'
    exact e
  have ch := TrivialZeroProductFormula.isOpChar si g.toRingHom ⟨l.1⟩
  obtain ⟨Θ, sy⟩ := TrivialZeroProductFormula.exists_sys 𝔬 k.dual si.deep ch
  exact ⟨_, Θ, ch, sy, fun T le => TrivialZeroProductFormula.meas_eq X sy le⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
