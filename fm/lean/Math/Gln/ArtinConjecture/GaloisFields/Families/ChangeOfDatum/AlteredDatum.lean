import Gln.ArtinConjecture.GaloisFields.Families.ChangeOfDatum.SameFields
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.LocalNorm

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.F9_two
open ArtinGalois.Fam
variable [CanP] {B : Base}

structure Alt (D : Datum B) where
  S0 : Finset (RamanujanSelberg.Pl D.F)
  hS0 : ∀ v : RamanujanSelberg.Pl D.F, (B.p : 𝓞 D.F) ∈ v.asIdeal → v ∈ S0
  nn : Ideal (𝓞 D.F)
  hnn : nn ≠ ⊥
  σ : ℕ → ℕ
  inj : Function.Injective σ
  le : ∀ n, n ≤ σ n
  ev : ∀ᶠ n in NatHyperfilter₂, σ n = n
  qS : ∀ i n, D.q i (σ n) ∉ S0

variable {D : Datum B}

theorem p_dvd {m n : ℕ} (h : n ≤ m) : B.p ^ n ∣ B.p ^ m := pow_dvd_pow _ h

def red (B : Base) {m n : ℕ} (h : n ≤ m) : Multiplicative (ZMod (B.p ^ m)) →* Multiplicative (ZMod (B.p ^ n)) :=
  (ZMod.castHom (p_dvd h) (ZMod (B.p ^ n))).toAddMonoidHom.toMultiplicative

def Alt.dat (A : Alt D) : Datum B :=
  { D with
    S0 := A.S0
    hS0 := A.hS0
    nn := A.nn
    hnn := A.hnn
    q := fun i n => D.q i (A.σ n)
    hq := fun x y h => by
      have := D.hq (a₁ := (x.1, A.σ x.2)) (a₂ := (y.1, A.σ y.2)) h
      rw [Prod.mk.injEq] at this
      exact Prod.ext this.1 (A.inj this.2)
    qS := A.qS
    qt := fun i n => D.qt i (A.σ n)
    hqt := fun i n => D.hqt i (A.σ n)
    q_splitsCompletely := fun i n => D.q_splitsCompletely i (A.σ n)
    qnorm := fun i n => by
      have := congrArg (ZMod.castHom (p_dvd (B := B) (A.le n)) (ZMod (B.p ^ n))) (D.qnorm i (A.σ n))
      rwa [map_natCast, map_one] at this
    unif := fun i n => D.unif i (A.σ n)
    hunif := fun i n => D.hunif i (A.σ n)
    lg := fun i n => (red B (A.le n)).comp (D.lg i (A.σ n))
    hlg := fun i n => by
      refine fun x => ?_
      obtain ⟨a, ha⟩ := ZMod.castHom_surjective (p_dvd (B := B) (A.le n)) (Multiplicative.toAdd x)
      obtain ⟨b, hb⟩ := D.hlg i (A.σ n) (Multiplicative.ofAdd a)
      refine ⟨b, ?_⟩
      show red B (A.le n) (D.lg i (A.σ n) b) = x
      rw [hb]
      exact congrArg Multiplicative.ofAdd ha }

theorem lg_eq {i : Fin D.r} {m n : ℕ} (e : m = n) (h : n ≤ m) {y y' : 𝓞 D.F}
    (t : (𝓞 D.F ⧸ (D.q i m).asIdeal)ˣ) (t' : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ)
    (hy : ((y' : D.F) : Qb) = ((y : D.F) : Qb))
    (ht : (t : 𝓞 D.F ⧸ (D.q i m).asIdeal) = Ideal.Quotient.mk _ y)
    (ht' : (t' : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y') : red B h (D.lg i m t) = D.lg i n t' := by
  subst e
  obtain rfl : y' = y := RingOfIntegers.ext (Subtype.ext hy)
  obtain rfl : t = t' := Units.ext (ht.trans ht'.symm)
  simp [red, ZMod.castHom_self]

theorem nm_eq_self_of_eOv_refl {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (lf v) (lf v)) (he : EOv (le_refl F) e)
    (x : v.adicCompletion F) : e.nm x = x := by
  have hf : e.f = RingHom.id _ := by
    refine RingHom.ext fun a => congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap (K := F) v)
      e.cont continuous_id (funext fun b => ?_)) a
    exact he b
  have h : e.f.toAlgebra = Algebra.id (v.adicCompletion F) :=
    Algebra.algebra_ext _ _ fun a => by
      show e.f a = a
      rw [hf]; rfl
  show @Algebra.norm (v.adicCompletion F) (v.adicCompletion F) _ _ e.f.toAlgebra _ = _
  rw [h, Algebra.norm_self]
  rfl

theorem f_id {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (lf v) (lf v)) (he : EOv (le_refl F) e)
    (x : v.adicCompletion F) : e.f x = x :=
  congrFun (DenseRange.equalizer (HeightOneSpectrum.denseRange_algebraMap (K := F) v) e.cont continuous_id
    (funext fun b => he b)) x

theorem place_eq_of_ext_refl {F : Fld} [NumberField F] {v v' : RamanujanSelberg.Pl F} (e : LocalCorrespondence.Ext (lf v) (lf v')) (he : EOv (le_refl F) e) :
    v' = v := by
  letI : Algebra F F := (IntermediateField.inclusion (le_refl F)).toRingHom.toAlgebra
  have h := congrArg HeightOneSpectrum.asIdeal (ArtinGaloisProofs.e_r1.under_of_over e he)
  refine HeightOneSpectrum.ext (Eq.trans ?_ h)
  ext a
  exact Iff.rfl

def alteredLiesOver (A : Alt D) : DatumLiesOver D A.dat where
  hF := le_refl _
  reach := Relation.ReflTransGen.refl
  hP := fun v' => ⟨fun h => ⟨v', h, liesOver_self _⟩, fun ⟨v, hv, ho⟩ => by
    obtain rfl : v' = v := liesOver_unique_above_of_eq rfl (liesOver_self v) ho
    exact hv⟩
  ρ := id
  hR := by
    filter_upwards [A.ev] with n hn
    refine ⟨fun i => ⟨?_, ?_⟩, fun i v' hv' => ⟨i, rfl, ?_⟩, fun i P _ => inf_le_right, ?_, ?_⟩
    · show PlaceLiesAbove (D.q i (A.σ n)) (D.q i n)
      rw [hn]; exact liesOver_self _
    · show PlaceLiesAbove (D.qt i (A.σ n)) (D.qt i n)
      haveI : NumberField ↥(B.E ⊔ D.F) := {}
      rw [hn]; exact liesOver_self _
    · show v' = D.q i (A.σ n)
      rw [hn]; exact liesOver_unique_above_of_eq rfl (liesOver_self _) hv'
    · intro i e he
      revert e
      show ∀ e : LocalCorrespondence.Ext (lf (D.q i n)) (lf (D.q i (A.σ n))), EOv (le_refl D.F) e → e.f (D.unif i n) = D.unif i (A.σ n)
      rw [hn]
      exact fun e he => f_id e he _
    · intro i y y' t t' hy ht ht'
      exact lg_eq hn (A.le n) t' t hy.symm ht' ht
  ν := MonoidHom.id _
  cont := continuous_id
  νW := fun v' v e he x' x hx => by
    obtain ⟨v', hv'⟩ := v'
    obtain ⟨v, hv⟩ := v
    obtain rfl : v' = v := place_eq_of_ext_refl e he
    have : x' = x := Units.ext (Subtype.ext ((nm_eq_self_of_eOv_refl e he _).symm.trans hx))
    subst this
    rfl
  νD := fun z => by
    refine Prod.ext rfl (congrArg Multiplicative.ofAdd (funext fun i => ?_))
    show z i = ∑ x ∈ Finset.univ with x = i, z x
    rw [Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_singleton]

def alteredLiesOverAltered (A A' : Alt D) (hσ : A'.σ = A.σ) : DatumLiesOver A.dat A'.dat where
  hF := le_refl _
  reach := Relation.ReflTransGen.refl
  hP := (alteredLiesOver A').hP
  ρ := id
  hR := by
    obtain ⟨S0', hS', nn', hnn', σ', inj', le', ev', qS'⟩ := A'
    obtain rfl : σ' = A.σ := hσ
    refine Filter.Eventually.of_forall fun n => ⟨fun i => ⟨liesOver_self _, ?_⟩, fun i v' hv' => ⟨i, rfl, liesOver_unique_above_of_eq rfl (liesOver_self _) hv'⟩,
      fun i P _ => inf_le_right, fun i e he => f_id e he _, fun i y y' t t' hy ht ht' => ?_⟩
    · haveI : NumberField ↥(B.E ⊔ D.F) := {}
      haveI : NumberField ↥(B.E ⊔ A.dat.F) := ‹NumberField ↥(B.E ⊔ D.F)›
      exact liesOver_self _
    · obtain rfl : y' = y := RingOfIntegers.ext (Subtype.ext hy)
      obtain rfl : t' = t := Units.ext (ht'.trans ht.symm)
      rfl
  ν := MonoidHom.id _
  cont := continuous_id
  νW := (alteredLiesOver A').νW
  νD := (alteredLiesOver A').νD

end ArtinGaloisProofs.F9_two
