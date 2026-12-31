import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryPoints.AxisOrigin
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.PlacesAbovePrime
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNorm
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies.LayerGroundFields
open NumberField IsDedekindDomain
open ArtinGalois.Fam (Datum Lies DatumLiesOver DatumOf PlaceLiesAbove EOv Reach atv)
open ArtinGalois.Data (LieOverSamePlace)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti)
open R.Construct (mem_sup samePl_iff index_Gal)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {k l : Fld}

theorem cycExt [FiniteDimensional ℚ l] (le : k ≤ l) {Q : Type} [Group Q] [IsCyclic Q] [Finite Q] (f : Gal k →* Q)
    (h : ∀ g, f g = 1 ↔ g.1 ∈ Gal l) : ∃ e, ArtinGalois.Data.CycExt e k l := by
  obtain ⟨⟨_, σ, rfl⟩, hσ⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  refine ⟨(Gal l).relIndex (Gal k), le, ‹_›, ?_, fun g hg x hx => FrobeniusInertiaGalois₂.mem_of_fixed fun s hs => ?_, σ, σ.2, fun g hg => ?_⟩
  · have := Subgroup.relIndex_mul_index (Gal_anti le)
    rw [index_Gal, index_Gal] at this; exact this.symm
  · lift g to Gal k using hg
    lift s to Gal k using Gal_anti le hs
    exact g.1.symm_apply_eq.1 (mem_Gal.1 ((h (g⁻¹ * s * g)).1 (by simp [(h s).2 hs])) x hx)
  · lift g to Gal k using hg
    obtain ⟨m, hm⟩ := hσ ⟨_, g, rfl⟩
    have e : f σ ^ m = f g := congrArg Subtype.val hm
    exact ⟨m, fun x hx => (σ.1 ^ m).symm_apply_eq.1 (mem_Gal.1 ((h ((σ ^ m)⁻¹ * g)).1 (by simp [e])) x hx)⟩

theorem ground_of_reach {Ω : Fld} (h : Reach k l) (le : l ≤ Ω) : ArtinGalois.Data.Ground k Ω l := by
  induction h with
  | refl => exact ⟨0, fun _ => k, rfl, rfl, by simp⟩
  | @tail a b _ s ih =>
    obtain ⟨m, t, t0, rfl, h⟩ := ih (s.choose_spec.1.trans le)
    refine ⟨m + 1, fun i => if i ≤ m then t i else b, by simpa using t0, by simp, fun i hi => ?_⟩
    rcases (Nat.le_of_lt_succ hi).lt_or_eq with hi | rfl
    · simpa only [if_pos hi.le, if_pos (Nat.add_one_le_of_lt hi)] using h i hi
    · simpa using And.intro le s

theorem exists_field {p : ℕ} [hp : Fact p.Prime] [FiniteDimensional ℚ k] {A A' : LimitField p} (hA : ∀ g, g ∈ A ↔ toAbsoluteGalois p g ∈ Gal k)
    (h : Relation.ReflTransGen D.IsStep A A') : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ (∀ g, g ∈ A' ↔ toAbsoluteGalois p g ∈ Gal k') ∧
      ∀ l : Fld, FiniteDimensional ℚ l → k ≤ l → Reach l (l ⊔ k') := by
  induction h with
  | refl => exact ⟨k, ‹_›, le_rfl, hA, fun l _ h => by rw [sup_of_le_left h]; exact .refl⟩
  | @tail U V _ st ih =>
    obtain ⟨a, _, a1, a2, a3⟩ := ih
    have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := V.toSubgroup) st.fixed
    obtain ⟨b, _, hb⟩ := GQ.exists_field (show IsOpen (V.toSubgroup.map (toAbsoluteGalois p).toMonoidHom : Set GQ) by
      rw [← ((map_continuous (toAbsoluteGalois p)).isClosedMap.isQuotientMap (map_continuous _) (toAbsGaloisRat_surjective (p := p))).isOpen_preimage]
      exact Subgroup.isOpen_mono e.ge V.isOpen)
    have b2 : ∀ g, g ∈ V ↔ toAbsoluteGalois p g ∈ Gal b := fun g => by rw [hb]; exact (SetLike.ext_iff.1 e g).symm
    have le : a ≤ b := BoundaryDataConstruction.le_of_gal ((toAbsGaloisRat_surjective (p := p)).forall.2 fun g h => (a2 g).1 (st.galois.le ((b2 g).2 h)))
    refine ⟨b, ‹_›, a1.trans le, b2, fun l fd h => (a3 l fd h).tail ?_⟩
    let N := V.toSubgroup.subgroupOf U.toSubgroup
    have : N.Normal := ⟨fun x hx g => st.galois.conj_mem g g.2 x hx⟩
    have : N.FiniteIndex := ⟨st.degree.trans_ne hp.out.ne_zero⟩
    have := isCyclic_of_prime_card (α := _ ⧸ N) st.degree
    refine cycExt (sup_le_sup_left le l) ((QuotientGroup.mk' N).comp (((ofAbsGaloisRat p).comp (Gal (l ⊔ a)).subtype).codRestrict U.toSubgroup
      fun g => (a2 (ofAbsGaloisRat p g)).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact (mem_sup.1 g.2).2))) fun g => (QuotientGroup.eq_one_iff _).trans ((b2 (ofAbsGaloisRat p g)).trans ?_)
    rw [toAbsGaloisRat_ofAbsGaloisRat, mem_sup, and_iff_right (mem_sup.1 g.2).1]

theorem lies_of_lies_over (le : k ≤ l) {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl l} {P} (h : Lies P w) (o : PlaceLiesAbove w v) : Lies P v :=
  let ⟨_, m, a, b⟩ := o; ⟨h.1, Eq.trans (CrystallineBoundaryPoints.samePl_mono le h.1 m (h.2.trans a.symm)) b⟩

theorem exists_ext [NumberField k] [NumberField l] (le : k ≤ l) {v : RamanujanSelberg.Pl k} {w : RamanujanSelberg.Pl l} (o : PlaceLiesAbove w v) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), EOv le e ∧ ∀ y : (w.adicCompletionIntegers l)ˣ, ∃ x : (v.adicCompletionIntegers k)ˣ, e.nm y.1.1 = x.1.1 := by
  have key : ∀ {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {c : K →+* L} {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl L}, WeilDeligneTheory.F.PlaceLiesOverAlong₂ c v w →
      ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), WeilDeligneTheory.F.Ex c e.f ∧ ∀ y : (w.adicCompletionIntegers L)ˣ, ∃ x : (v.adicCompletionIntegers K)ˣ, e.nm y.1.1 = x.1.1 := by
    intro K L _ _ _ _ c v w o
    obtain ⟨f, hf⟩ := o.ex
    let _ := f.toAlgebra
    have : Module.Finite (WeilDeligneTheory.F.FinitePlaceCompletion v) (WeilDeligneTheory.F.FinitePlaceCompletion w) := hf.fin
    let b := IsAlgClosure.equiv (WeilDeligneTheory.F.FinitePlaceCompletion v) (AlgebraicClosure (WeilDeligneTheory.F.FinitePlaceCompletion v)) (AlgebraicClosure (WeilDeligneTheory.F.FinitePlaceCompletion w))
    exact ⟨⟨f, hf.1, b.toRingEquiv, b.commutes⟩, hf, fun y => ⟨y.map (((Algebra.norm (WeilDeligneTheory.F.FinitePlaceCompletion v)).comp (w.adicCompletionIntegers L).subtype.toMonoidHom).codRestrict
      (v.adicCompletionIntegers K) fun z => WeilDeligneTheory.L.localNorm_integral hf z.2), rfl⟩⟩
  obtain ⟨P, -, a, b⟩ := o
  exact (key (c := (IntermediateField.inclusion le).toRingHom) (v := v) (w := w) (by unfold WeilDeligneTheory.F.PlaceLiesOverAlong₂; rw [← a, ← b]; intros; rfl)).imp fun _ h => ⟨h.1.2, h.2⟩

theorem ext_comp {x y z : LocalCorrespondence.LF} (a : LocalCorrespondence.Ext x y) (b : LocalCorrespondence.Ext y z) : ∃ c : LocalCorrespondence.Ext x z, (∀ t, c.f t = b.f (a.f t)) ∧ ∀ t, c.nm t = a.nm (b.nm t) := by
  refine ⟨⟨b.f.comp a.f, b.cont.comp a.cont, a.b.trans b.b, fun t => by simp [a.comm, b.comm]⟩, fun _ => rfl, fun t => ?_⟩
  algebraize [a.f, b.f, b.f.comp a.f]
  exact (Algebra.norm_norm (R := x.K) (S := y.K) (a := t)).symm

theorem hom_ext {ι X Y : Type} [Finite ι] [DecidableEq ι] {U : ι → Type} [∀ i, CommGroup (U i)] [CommGroup X] [CommGroup Y]
    {N : Subgroup (∀ i, U i)} {f g : ((∀ i, U i) ⧸ N) × X →* Y}
    (h : ∀ i x, f (QuotientGroup.mk (Pi.mulSingle i x), 1) = g (QuotientGroup.mk (Pi.mulSingle i x), 1)) (h' : ∀ z, f (1, z) = g (1, z)) : f = g := by
  rw [← f.coprod_unique, ← g.coprod_unique]
  exact congrArg₂ _ (QuotientGroup.monoidHom_ext _ (MonoidHom.functions_ext _ _ _ h)) (MonoidHom.ext h')

theorem of_mem_P {D : Datum B} {u} (h : u ∈ D.P) : ∃ P, Lies P u ∧ Lies P D.vv := by
  rw [Datum.P] at h
  split_ifs at h
  · obtain ⟨w, o, -, P, m, a, b⟩ := h
    exact ⟨P, lies_of_lies_over (l := D.kF) le_sup_right ⟨m, a⟩ o, m, b⟩
  · exact h.elim

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
open Classical in
theorem ν_comp {D₀ D₁ D₂ : Datum B} (a : DatumLiesOver D₀ D₁) (b : DatumLiesOver D₁ D₂) (c : DatumLiesOver D₀ D₂) : c.ν = a.ν.comp b.ν := by
  have : Finite D₂.P := D₂.S0.finite_toSet.subset fun u h => let ⟨_, x, y⟩ := of_mem_P h
    D₂.hS0 u (x.2.le ((FrobeniusInertiaGalois₂.nat_mem_under D₂.F _ _).2 ((FrobeniusInertiaGalois₂.nat_mem_under D₂.kk _ _).1 (y.2.ge D₂.hvv))))
  refine hom_ext (fun w z => ?_) (Multiplicative.ofAdd.surjective.forall.2 fun z => ?_)
  · obtain ⟨v, hv, o1⟩ := (b.hP _).1 w.2
    obtain ⟨u, hu, o0⟩ := (a.hP _).1 hv
    obtain ⟨e1, h1, n1⟩ := exists_ext b.hF o1
    obtain ⟨e0, h0, n0⟩ := exists_ext a.hF o0
    obtain ⟨y, hy⟩ := n1 z
    obtain ⟨x, hx⟩ := n0 y
    obtain ⟨e, ef, en⟩ := ext_comp e0 e1
    exact (c.νW w ⟨u, hu⟩ e (fun t => (ef _).trans ((congrArg e1.f (h0 t)).trans (h1 _))) z x (by rw [en, hy, hx])).trans
      ((congrArg a.ν (b.νW w ⟨v, hv⟩ e1 h1 z y hy)).trans (a.νW ⟨v, hv⟩ ⟨u, hu⟩ e0 h0 y x hx)).symm
  · have e : ∀ i, c.ρ i = a.ρ (b.ρ i) := fun i => by
      obtain ⟨n, ⟨ha, -⟩, ⟨hb, -⟩, hc, -⟩ := (a.hR.and (b.hR.and c.hR)).exists
      obtain ⟨P, m, x, y⟩ := (hc i).1
      exact congrArg Prod.fst (D₀.hq (a₁ := (c.ρ i, n)) (a₂ := (a.ρ (b.ρ i), n))
        (HeightOneSpectrum.ext (y.symm.trans (lies_of_lies_over a.hF (lies_of_lies_over b.hF ⟨m, x⟩ (hb i).1) (ha _).1).2)))
    refine (c.νD z).trans (Eq.trans ?_ ((congrArg a.ν (b.νD z)).trans (a.νD _)).symm)
    simp only [Finset.sum_fiberwise_eq_sum_filter, e, Finset.mem_filter, Finset.mem_univ, true_and]

theorem exists_deep {K n : Type} [Field K] [CharZero K] [Fintype n] [DecidableEq n] (w : Valuation K (WithZero (Multiplicative ℤ))) :
    ∃ m : ℕ, ∀ (j : ℕ) (g : Matrix n n K), j ≠ 0 → TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Bd w (WithZero.exp (-(m : ℤ))) (g - 1) → g ^ j = 1 → g = 1 := by
  obtain ⟨m, hm⟩ := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.prime_bound w
  have le := (hm 2 Nat.prime_two).le.trans (TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.nat_le 2)
  refine ⟨m, fun j g j0 h e => ?_⟩
  have g1 : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Bd w 1 g := by simpa using TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Bd.add (A := g - 1) (fun i j => (h i j).trans le) .one
  have pw : ∀ a : ℕ, TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.Bd w (WithZero.exp (-(m : ℤ))) (g ^ a - 1) := Nat.rec (by simpa using .zero) fun a ih => by
    rw [show g ^ a.succ - 1 = (g ^ a - 1) * g + (g - 1) by rw [pow_succ, sub_mul, one_mul]; abel]
    exact .add (by simpa only [mul_one] using ih.mul g1) h
  induction j using induction_on_primes with
  | zero => exact absurd rfl j0
  | one => simpa using e
  | prime_mul q a hq ih => exact ih (right_ne_zero_of_mul j0) (sub_eq_zero.1 (TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.eq_zero_of_pow le (pw a) (hm q hq) (by rwa [add_sub_cancel, ← pow_mul'])))

theorem exists_level (D : Datum B) (P : Ideal AlgebraicIntegers₃) [hP : P.IsMaximal] (h : FrobeniusInertiaGalois₂.placeUnder₆ D.F P ∈ ↑D.S0 \ D.P) :
    ∃ nn hnn, (D.lv nn hnn).SatisfiesStandingConditions ∧ ∀ u : RamanujanSelberg.Pl D.F, nn ≤ u.asIdeal → u = FrobeniusInertiaGalois₂.placeUnder₆ D.F P := by
  let w := FrobeniusInertiaGalois₂.placeUnder₆ D.K P
  have : CharZero (w.adicCompletion D.K) := charZero_of_injective_algebraMap (algebraMap D.K _).injective
  obtain ⟨m, hm⟩ := exists_deep (K := w.adicCompletion D.K) (n := Fin B.p) Valued.v
  have k : ∀ u : RamanujanSelberg.Pl D.F, (FrobeniusInertiaGalois₂.placeUnder₆ D.F P).asIdeal ^ m ≤ u.asIdeal → u = FrobeniusInertiaGalois₂.placeUnder₆ D.F P := fun u h =>
    HeightOneSpectrum.ext ((FrobeniusInertiaGalois₂.placeUnder₆ D.F P).isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le h)).symm
  have sm : ∀ x ∈ (FrobeniusInertiaGalois₂.placeUnder₆ D.F P).asIdeal ^ m, Valued.v (ArtinGalois.Fam.baseToCompletion (D := D) w (x : D.F)) ≤ WithZero.exp (-(m : ℤ)) := fun x hx => by
    let f := RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom
    exact ((WeilDeligneTheory.F.val_alg w (algebraMap _ D.K (f x))).trans (w.valuation_of_algebraMap (f x))).trans_le
      ((w.intValuation_le_pow_iff_mem _ m).2 (Ideal.le_comap_pow (K := w.asIdeal) f m hx))
  refine ⟨_, pow_ne_zero m (FrobeniusInertiaGalois₂.placeUnder₆ D.F P).ne_bot, ⟨fun u hu => by rw [k u hu]; exact h, w, ⟨_, h, P, hP, rfl, rfl⟩, fun g hg j j0 e => ?_⟩, k⟩
  exact Units.ext (hm j g.val j0.ne' (fun a b => let ⟨x, hx, le⟩ := hg.2.2 a b; le.trans (sm x hx)) (congrArg Units.val e))

theorem samePl_kk_of_samePl_kkp {v w : QPlace} (hv : (B.p : AlgebraicIntegers₃) ∈ v.ideal) (hE : LieOverSamePlace Δ.d2.E w.ideal v.ideal) (h : LieOverSamePlace Δ.d7.frakKPlus w.ideal v.ideal) :
    LieOverSamePlace Δ.d7.kk w.ideal v.ideal := by
  obtain ⟨g, hg, rfl⟩ := samePl_iff.1 h
  obtain ⟨s, hs, e⟩ := samePl_iff.1 hE
  have hD : s⁻¹ * g ∈ v.D := QPlace.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul])
  rw [QPlace.D_eq] at hD
  have : s⁻¹ * g ∈ Gal Δ.d2.E := mem_Gal.2 fun x hx => Δ.d3.split _ v.isMaximal hv _ hD 1 x (le_sup_left (a := Δ.d2.E) hx)
  exact samePl_iff.2 ⟨g, mem_sup.2 ⟨(R.Construct.mem_k (Gal_anti (R.Construct.field_le_largerField Δ.d7) hg)).2
    (R.Construct.quadChar_eq_one.2 ((Subgroup.mul_mem_cancel_left _ (inv_mem hs)).1 this)), hg⟩, rfl⟩

variable (Δ) in
theorem exists_third (Q : Ideal AlgebraicIntegers₃) : ∃ P, ArtinGalois.Data.Over B.p P ∧ ¬ LieOverSamePlace Δ.d7.frakKPlus P Δ.d7.fv ∧ ¬ LieOverSamePlace Δ.d7.frakKPlus P Q := by
  obtain ⟨u, hu, ne⟩ := CrystallineBoundaryPoints.exists_other Δ
  have hf := Δ.d7.hfv
  have e : ∀ {u}, ArtinGalois.Data.Over B.p u ∧ LieOverSamePlace Δ.d2.k u Δ.d3.v0 → LieOverSamePlace Δ.d2.E u Δ.d3.P := fun h =>
    Eq.trans (CrystallineBoundaryPoints.samePl_mono (A := Δ.d2.E) (A' := Δ.d2.k) (le_sup_of_le_left le_sup_left) h.1.1 Δ.d3.o0.1 h.2) Δ.d3.e0
  have n : ∀ {u}, ArtinGalois.Data.Over B.p u ∧ LieOverSamePlace Δ.d2.k u Δ.d3.v0 → ¬ LieOverSamePlace Δ.d7.frakKPlus Δ.d3.v1 u := fun h s =>
    Δ.d3.ne (Eq.trans (CrystallineBoundaryPoints.samePl_mono (A := Δ.d2.k) (A' := Δ.d7.kk) le_sup_left Δ.d3.o1.1 h.1.1
      (samePl_kk_of_samePl_kkp (w := ⟨_, Δ.d3.o1.1⟩) (v := ⟨_, h.1.1⟩) h.1.2 (Eq.trans Δ.d3.e1 (Eq.symm (e h))) s)) h.2).symm
  by_cases h : LieOverSamePlace Δ.d7.frakKPlus u Q
  · exact ⟨_, Δ.d3.o1, n hf, fun s => n hu (Eq.trans s (Eq.symm h))⟩
  · exact ⟨u, hu.1, mt (samePl_kk_of_samePl_kkp (w := ⟨_, hu.1.1⟩) (v := ⟨_, hf.1.1⟩) hf.1.2 (Eq.trans (e hu) (Eq.symm (e hf)))) ne, h⟩

theorem mixed_samePl {Bz : Z.Base B.p} {F : Z.Flip Bz} (hv : Δ.IsFlip F) {v} (h : v ∈ F.mixed) : LieOverSamePlace Δ.d7.frakKPlus v.ideal (Bz.inducedPlace F.τ₀).ideal := by
  rw [Z.Flip.mixed, Bz.placesOf_eq] at h
  obtain ⟨g, hg, rfl⟩ := h
  refine samePl_iff.2 ⟨(F.τ₀⁻¹ * g)⁻¹, inv_mem ?_, by rw [← Bz.inducedPlace_mul, mul_inv_cancel_left]⟩
  have k : ∀ s ∈ F.k, s ∈ Gal Δ.d7.frakKPlus := fun s h => (mem_sup.1 ((hv.k s).1 h)).2
  refine hg.elim (k _) fun h => ?_
  have cc : GQ.IsComplexConjugation (F.τ₀⁻¹ * Qb.conj * F.τ₀) := ⟨Qb.toC.comp (F.τ₀ : Qb →+* Qb), fun x => by simp [Qb.toComplex_conj]⟩
  simpa [mul_assoc] using (Gal Δ.d7.frakKPlus).mul_mem (mem_sup.2 ⟨mem_Gal.2 (Δ.d7.st2.1.2.2.2.1 _ cc), mem_Gal.2 (Δ.d7.st3.1.2.2.2.1 _ cc)⟩) (k _ h)

theorem samePl_of_mem_P {D : Datum B} (hD : DatumOf Δ.d11 D) {P u} (h : Lies P u) (hu : u ∈ D.P) : LieOverSamePlace Δ.d7.frakKPlus P Δ.d7.fv := by
  obtain ⟨Q, a, b⟩ := of_mem_P hu
  exact Eq.trans (CrystallineBoundaryPoints.samePl_mono (le_sup_left.trans ((R.Construct.base_le Δ.d9).trans (CrystallineBoundaryPoints.ground_le hD.1))) h.1 a.1 (h.2.trans a.2.symm))
    (CrystallineBoundaryPoints.samePl_mono (le_trans le_sup_right hD.2.2.1.ge) a.1 hD.2.2.2.1.1 (b.2.trans hD.2.2.2.1.2.symm))

theorem flip_ne {Bz : Z.Base B.p} {F : Z.Flip Bz} (hB : Bz.Fits) (hv : Δ.IsFlip F) : ¬ LieOverSamePlace Δ.d7.frakKPlus (Bz.inducedPlace F.τ₀).ideal Δ.d7.fv := fun h => by
  have e : F.v = Bz.inducedPlace F.τ₀ := by simpa [Bz.placesOf_eq] using F.v_mem
  have j : Bz.emb 1 = Δ.d3.j := RingHom.ext fun x => UniformSpace.Completion.coe_injective _ ((Bz.coe_emb 1 x).trans (by rw [Δ.toC, hB.ι, Δ.base.2.2.2.1]; rfl))
  have e1 : Δ.d3.P = (Bz.inducedPlace 1).ideal := Ideal.ext fun x => (Δ.d3.hP x).trans (by rw [← j]; exact (Bz.ind_inducedPlace 1 x).symm)
  have hf := Δ.d7.hfv
  have s : LieOverSamePlace Δ.d2.E (Bz.inducedPlace F.τ₀).ideal Δ.d3.P := by
    rw [e1, ← Δ.base.2.2.2.2]; exact samePl_iff.2 ⟨F.τ₀⁻¹, inv_mem (hB.E.le F.τ₀_mem), by rw [← Bz.inducedPlace_mul, one_mul]⟩
  exact hv.ne (e ▸ samePl_kk_of_samePl_kkp (v := ⟨_, hf.1.1⟩) hf.1.2 (Eq.trans s (Eq.trans (CrystallineBoundaryPoints.samePl_mono (A := Δ.d2.E) (A' := Δ.d2.k) (le_sup_of_le_left le_sup_left) hf.1.1 Δ.d3.o0.1 hf.2) Δ.d3.e0).symm) h)

end ArtinSoluble.Main.LayerFamilies.LayerGroundFields
