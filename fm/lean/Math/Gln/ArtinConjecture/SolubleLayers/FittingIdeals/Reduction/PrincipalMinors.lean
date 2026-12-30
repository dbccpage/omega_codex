import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.GreenKernel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.TwistAtCharacter
noncomputable section
namespace ArtinSoluble.R.Red
open Setting Lines Charts Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {R κ : Type} [CommRing R] {S S₀ : Set (Place p)} {L : D.Layer}
  {Q : Finset D.Probe}

theorem exists_clChar {H : Type} [CommGroup H] (η : L.Gal →* H) {k : ℕ} (hk : ∀ g, η g ^ p ^ k = 1)
    (hu : UnramOutside D.K L.U S) : ∃ (ν : Cl D.K.toSubgroup S →* H) (U : OpenSubgroup (Cl D.K.toSubgroup S)),
    (∀ g ∈ U, ν g = 1) ∧ ∀ g, ν (toCl _ S g) = η (L.toGal g) := by
  let _ : TopologicalSpace η.range := ⊥
  have : DiscreteTopology η.range := ⟨rfl⟩
  obtain ⟨F, hF⟩ := Cl.exists_lift (S := S) (K := D.K.toSubgroup) (A := η.range)
    (fun a ha => ⟨⟨⊥, isOpen_discrete _⟩, ha, k, by rintro ⟨_, g, rfl⟩; exact Subtype.ext (hk g)⟩)
    ⟨η.rangeRestrict.comp L.toGal, ((isLocallyConstant_toGal L).comp η.rangeRestrict).continuous⟩
    fun w hw x hx => (congrArg η.rangeRestrict (L.toGal_eq_one.2 (hu w hw ⟨hx, x.2⟩))).trans (map_one _)
  exact ⟨η.range.subtype.comp F.toMonoidHom, OpenSubgroup.comap F.toMonoidHom F.continuous ⟨⊥, isOpen_discrete _⟩,
    fun g hg => congrArg Subtype.val (show F g = 1 from hg), fun g => congrArg Subtype.val (hF g)⟩

theorem exists_factor {A G T : Type} [CommRing A] [CA.IsCNL A] [CommGroup G] [TopologicalSpace G] [CommGroup T]
    [TopologicalSpace T] [IsFiniteZpModule p G] [IsFiniteZpModule p T] [PComplete p A] (γ : G →ₜ* T) [Algebra (Iwasawa A T) R]
    (ν : G →* Rˣ) (U : OpenSubgroup G) (hU : ∀ g ∈ U, ν g = 1) :
    ∃ (A' : Type) (_ : CommRing A') (_ : CA.IsCNL A') (_ : Algebra (Iwasawa A T) A') (_ : Algebra A' R)
      (_ : IsScalarTower (Iwasawa A T) A' R) (_ : IsLocalHom (algebraMap (Iwasawa A T) A')) (j : Iwasawa A G →+* A'),
      IsLocalHom j ∧ twistAt γ (algebraMap _ R) ν U hU = (algebraMap A' R).comp j := by
  let _ : Algebra (Iwasawa (Iwasawa A T) G) R := ((evalLevel (algebraMap _ R) ν U hU).comp (proj U).toRingHom).toAlgebra
  refine ⟨Iwasawa (Iwasawa A T) G, inferInstance, {}, inferInstance, inferInstance, .of_algebraMap_eq fun a => ?_, inferInstance,
    (prodEquiv A T G).toAlgHom.toRingHom.comp (push A (γ.prod (ContinuousMonoidHom.id G))).toRingHom,
    ⟨fun a ha => (isLocalHom_push (γ.prod (ContinuousMonoidHom.id G))).1 a ((isUnit_map_iff (prodEquiv A T G) _).1 ha)⟩, rfl⟩
  change _ = evalLevel (algebraMap _ R) ν U hU (proj U (algebraMap (Iwasawa A T) _ a))
  rw [proj_algebraMap, evalLevel_single]; simp

theorem green_extend {A A' : Type} [CommRing A] [CA.IsCNL A] [CommRing A'] [CA.IsCNL A'] [Algebra A A'] [Algebra A R]
    [Algebra A' R] [IsScalarTower A A' R] [IsLocalHom (algebraMap A A')] {ρ : MatRep D.GK (ZMod p) R} {θ}
    (h : IsTw A ρ S θ) (t : Bool) : greenK A' S Q t ρ = greenK A S Q t ρ := by
  have : ρ.lineSpace A' S (S \ (D.side t).P) (marksK Q) (baseFieldRows R Q) = ρ.lineSpace A S (S \ (D.side t).P) (marksK Q) (baseFieldRows R Q) := by
    unfold MatRep.lineSpace MatRep.selmerCocyclesTrivialOn
    rw [(h.rep.mono Set.subset_union_left).cocycles_extend A' (h.level.toIsPrimeSet.union (isPrimeSet_primes _ _))]
  unfold greenK MatRep.green; rw [this]

variable {X : Slice D} [IsFiniteZpModule p (D.T S₀)] {𝔬 : Type} [CommRing 𝔬] {e : Iwasawa X.Λ (D.T S₀) →+* 𝔬}

theorem push_ev {U : LimitField p} (hU : U ≤ D.K) (hp : pPlaces p ⊆ S₀) (h : S₀ ⊆ S) (r) :
    push X.Λbar (D.TorusToGamma hp) (ev X hU h r) = X.barAt hU (hp.trans h) r := by
  have : (D.TorusToGamma hp).comp (D.toTorus hU h) = D.toTorus hU (hp.trans h) := by
    ext g; obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
    exact (congrArg (D.TorusToGamma hp) (toTorus_toCl hU h g)).trans (toTorus_toCl hU _ g).symm
  rw [Slice.barAt_apply, ← this, ← push_push, ← push_mapCoeff]; rfl

variable [Field κ] [Algebra (IwasawaAlgebraOfT X S₀) κ]

variable (e) in
structure Gauss (π : 𝔬 →+* κ) : Prop where
  laws : X.Laws
  good : D.IsGoodModulus S₀
  cStable : D.CStable S₀
  inj : Function.Injective (algebraMap (IwasawaAlgebraOfT X S₀) κ)
  comm : ∀ a, π (e a) = algebraMap (IwasawaAlgebraOfT X S₀) κ (mapCoeff _ (Ideal.Quotient.mk X.𝔓) a)

namespace Gauss
variable {π : 𝔬 →+* κ} (H : Gauss e π) (M : Matrices X S₀ e)
include H

theorem isUnit {a : IwasawaAlgebraOfT X S₀} (h : push X.Λbar (D.TorusToGamma H.good.pPlaces_subset) a ≠ 0) : IsUnit (algebraMap _ κ a) :=
  Ne.isUnit fun z => h (by rw [(map_eq_zero_iff _ H.inj).1 z, map_zero])

include M in
theorem isUnit_Θ (t b : Bool) (k : S₀ ⊆ S) (hS : IsLevel D.K S) (good : ∀ w ∈ S \ S₀, D.Good w) :
    IsUnit (algebraMap _ κ (ev X le_rfl k (X.Θ t b S))) := by
  have z := congrArg (ev X le_rfl subset_rfl) ((H.laws.normRel t b H.good.toIsModulus).lower_meas hS k)
  rw [ev_push, RingHom.map_mul, Slice.sys_meas] at z
  rw [z, RingHom.map_mul]
  refine .mul (System.isUnit_eul _ ((algebraMap _ κ).comp (ev X le_rfl (subset_refl S₀))) fun w hw φ hφ => H.isUnit ?_) ?_
  · rw [push_ev]
    exact H.laws.euler_notMem t b _ (harmless_bot.2 (good w hw)) (fun r => hw.2 (H.good.R_subset r)) hφ
  · have : D.toTorus le_rfl (subset_refl S₀) = D.classGroupToMinusQuotient S₀ := by
      ext g; obtain ⟨g, rfl⟩ := toCl_surjective _ _ g; exact toTorus_toCl _ _ g
    have u := (M.regular t b).map π
    rwa [H.comm, ← this] at u

variable (R) [Algebra (IwasawaAlgebraOfT X S₀) R]

theorem isTw : IsTw (IwasawaAlgebraOfT X S₀) ((TwistedRepOverT X S₀).base R) S₀ (θR R S₀ X) := isTw_base R X H.good.toIsLevel fun q => q.notMem H.good

variable [Algebra κ R] [IsScalarTower (IwasawaAlgebraOfT X S₀) κ R]

theorem simple (Q : Finset D.Probe) : SimpleFor (θR R S₀ X) Q :=
  simpleFor R X H.good.pPlaces_subset (fun q _ => simple_bot q) fun a ha => by
    rw [IsScalarTower.algebraMap_apply _ κ]; exact (H.isUnit ha).map _

variable {R} [IsLocalRing R]

theorem minors (t b : Bool) (hL : L.IsAnticyclotomic₂) (hQ : L.Splits Q) (sub : S₀ ⊆ S) (good : ∀ w ∈ S \ S₀, D.Good w)
    (hu : UnramOutside D.K L.U S) (π₀ : R →ₐ[κ] κ) (loc : ∀ x, π₀ x ≠ 0 → IsUnit x) (η η' : L.Gal →* Rˣ) {k m : ℕ}
    (hk : ∀ g, η g ^ p ^ k = 1) (hm : (p : ℤ_[p]) ^ k ∣ (M.lam : ℤ_[p]) - m) (h1 : ∀ g, π₀ (η g) = 1)
    (hη : ∀ g, (η' g : R) = (η g : R) ^ m * (L.branchGal b g : ℤ)) {ρ : MatRep D.GK (ZMod p) R}
    (hρ : ((TwistedRepOverT X S₀).base R).twist (η'.comp L.toGal) = ρ) (tw : IsTw (IwasawaAlgebraOfT X S₀) ρ S (θR R S₀ X)) :
    IsUnit (ρ.SelmerDeterminant (IwasawaAlgebraOfT X S₀) (D.side t) S) ∧ ∀ J,
      pminor (L.block Q ((M.G t L).map ((algebraMap κ R).comp π)) fun g => η g * (L.branchGal b g : ℤ)) J =
        pminor (greenK (IwasawaAlgebraOfT X S₀) S Q t ρ) J := by
  have := System.zpFinite tw.level
  have hS : D.IsModulus S := ⟨tw.level, H.good.R_subset.trans sub⟩
  obtain ⟨ν, U, hU, hν⟩ := exists_clChar (η ^ m) (k := k) (fun g => by rw [MonoidHom.pow_apply, pow_right_comm, hk, one_pow]) hu
  have G6 := M.G6 t b L Q hL.safe hL.abelian hQ S sub tw.level good R ((algebraMap κ R).comp π) η k m hk (by simpa using hm)
    ν U hU (by simpa using hν)
  have ee : ((algebraMap κ R).comp π).comp e = (algebraMap (IwasawaAlgebraOfT X S₀) R).comp (mapCoeff _ (Ideal.Quotient.mk X.𝔓)) :=
    RingHom.ext fun a => by simp only [RingHom.comp_apply, H.comm, ← IsScalarTower.algebraMap_apply]
  rw [ee] at G6
  have unit : ∀ r, IsUnit (algebraMap _ κ (ev X le_rfl sub r)) → IsUnit (twistAt (D.toTorus le_rfl sub)
      ((algebraMap (IwasawaAlgebraOfT X S₀) R).comp (mapCoeff _ (Ideal.Quotient.mk X.𝔓))) ν U hU r) := fun r hr => loc _ (by
    rw [← AlgHom.coe_toRingHom, map_twistAt_of_trivial _ _ _ _ _ _ fun g => by
      obtain ⟨g, rfl⟩ := toCl_surjective _ _ g; simp [hν, h1]]
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ κ, AlgHom.coe_toRingHom, π₀.commutes]
    exact hr.ne_zero)
  have th := H.laws.through t b hS memOpenSet_bot (hQ.mono le_top) (fun q _ => simple_bot q) (fun q _ => tw.notMem q)
    (fun r hr => unit r (H.isUnit (by rwa [push_ev]))) fun q hq => by
      rw [twistAt_of, ← q.coe_φK, cl_coe, hν, toTorus_toCl, q.toT_eq_one_of_mem_decomposition (q.notMem H.good) q.isDeep.isFrob.mem_D,
        (L.toGal_eq_one (g := q.φK)).2 ((q.split_iff L).1 (hQ.split q hq))]
      simp only [MonoidHom.map_one, RingHom.map_one, Units.val_one, mul_one]
  obtain ⟨A', _, _, _, _, _, _, j, _, hj⟩ := exists_factor (A := X.Λbar) (D.toTorus le_rfl sub) ν U hU
  have tw' : IsTw A' ρ S (θR R S₀ X) := { tw with rep := tw.rep.extend A' }
  have uΘ := unit _ (H.isUnit_Θ M t b sub tw.level good)
  obtain ⟨hΞ, hD⟩ := H.laws.kurihara_green hS (RingHom.id R) j (fun r => by rw [← twistAt_mapCoeff, hj]; rfl)
    (by
      change (D.univ X.V b S).map ((algebraMap A' R).comp j) = ρ
      ext g i l
      rw [← hj, univ_map_apply, twistAt_of, twistAt_algebraMap, hν, toTorus_toCl, ← hρ, MatRep.twist_apply, Matrix.smul_apply,
        MatRep.map_apply (TwistedRepOverT X S₀), Matrix.map_apply, VT_apply_eq_of_mul_algebraMap, MonoidHom.comp_apply, hη, RingHom.map_mul, coe_branch L,
        MonoidHom.pow_apply, Units.val_pow_eq_pow_val, smul_eq_mul]
      ring) th (tw'.linedK t hQ (H.simple R Q)) uΘ
  rw [MatRep.SelmerDeterminant, tw.rep.selmerDetGenerator_extend A' (bal t le_rfl tw.level)] at hΞ
  rw [th.eq G6] at hD
  refine ⟨hΞ, fun J => ?_⟩
  rw [← green_extend (A' := A') tw]
  exact uΘ.mul_left_cancel (hD J)

end Gauss
end ArtinSoluble.R.Red
