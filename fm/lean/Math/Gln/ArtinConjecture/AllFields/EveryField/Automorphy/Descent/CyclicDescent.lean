import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Descent.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CountDefs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Main02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.StrongMultiplicityOne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.CyclicBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.CyclicAutomorphicInduction
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open ArtinSoluble NumberField
open LimitField (ofField)
variable {p n : ℕ} [hp : Fact p.Prime] {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] {T T' T'' : Finset ℕ}
  {F F' U : LimitField p} {ι : PadicAlgCl p ≃+* ℂ} {r : DworkFamily.St.Rep p n}

variable (p K) in
theorem ev_unr : ∀ᶠ T in Filter.atTop, ∀ w ∉ above p T, w.I ≤ (ofField p K).toSubgroup := by
  obtain ⟨n, h⟩ := QPlace.exists_ram_bound (FrobeniusInertiaGalois₂.isOpen_Gal K)
  filter_upwards [Filter.eventually_ge_atTop (Finset.Iic n)] with T le w o g m
  obtain e | ⟨v, e, m⟩ := inertia_cases m
  · exact fixed_of K g e
  · exact h v (not_le.1 fun l => o ⟨_, le (Finset.mem_Iic.2 l), e⟩) m

omit hp in
theorem step_inf (s : Step T T' F F') (u : ∀ w ∉ above p T', w.I ≤ U.toSubgroup) : Step T T' (U ⊓ F) (U ⊓ F') := by
  obtain ⟨w, o, f, ram⟩ := s.ram
  have ram' : ¬ w.Unram (U ⊓ F : LimitField p) (U ⊓ F' : LimitField p) := fun h => ram fun g m => (h ⟨m.1, u w o m.1, m.2⟩).2
  refine ⟨⟨fun g m => ⟨m.1, s.galois.le m.2⟩, fun g a x b => ⟨mul_mem (mul_mem a.1 b.1) (U.inv_mem a.1), s.galois.conj_mem g a.2 x b.2⟩⟩, ?_,
    fun w h g m => ⟨m.2.1, s.split w h ⟨m.1, m.2.2⟩⟩, w, o, f, ram'⟩
  have : (F'.toSubgroup.subgroupOf F).Normal := ⟨fun x h g => s.galois.conj_mem g g.2 x h⟩
  have d := (F'.toSubgroup.subgroupOf F).relIndex_dvd_index_of_normal ((U ⊓ F).toSubgroup.subgroupOf F)
  rw [Subgroup.relIndex_subgroupOf (show (U ⊓ F).toSubgroup ≤ F from fun _ m => m.2), show F'.toSubgroup.relIndex (U ⊓ F).toSubgroup = (U ⊓ F').toSubgroup.relIndex (U ⊓ F).toSubgroup from
    congrArg Subgroup.index (Subgroup.ext fun g => (and_iff_right g.2.1).symm)] at d
  rw [(s.prime.eq_one_or_self_of_dvd _ d).resolve_left fun e => ram' fun g m => Subgroup.relIndex_eq_one.1 e m.2]
  exact s.prime

omit hp in
theorem step_cycExt (s : Step T T' (ofField p K) (ofField p L)) : ArtinGalois.Data.CycExt ((ofField p L).toSubgroup.relIndex (ofField p K)) K L := by
  have sj := toAbsGaloisRat_surjective (p := p)
  refine ⟨fun x m => FrobeniusInertiaGalois₂.mem_of_fixed (sj.forall.2 fun g h => FrobeniusInertiaGalois₂.mem_Gal.1 (s.galois.le (x := g) h) x m), inferInstance, ?_,
    sj.forall.2 fun g h x m => FrobeniusInertiaGalois₂.mem_of_fixed (sj.forall.2 fun a k => ?_), ?_⟩
  · have := Subgroup.relIndex_mul_index s.galois.le
    rw [index_of, index_of] at this
    exact this.symm
  · have := FrobeniusInertiaGalois₂.mem_Gal.1 (mem_of.1 (s.galois.conj_mem g⁻¹ (inv_mem (mem_of.2 h)) a k)) x m
    simpa using congrArg (toAbsoluteGalois p g) this
  · have : ((ofField p L).toSubgroup.subgroupOf (ofField p K)).Normal := ⟨fun x h g => s.galois.conj_mem g g.2 x h⟩
    obtain ⟨σ, h⟩ := (@isCyclic_of_prime_card (_ ⧸ (ofField p L).toSubgroup.subgroupOf (ofField p K)) _ _ ⟨s.prime⟩ rfl).exists_monoid_generator
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective σ
    refine ⟨toAbsoluteGalois p σ, σ.2, sj.forall.2 fun g m => ?_⟩
    obtain ⟨j, e⟩ := h (QuotientGroup.mk ⟨g, m⟩)
    have e : (σ.1 ^ j)⁻¹ * g ∈ ofField p L := (QuotientGroup.eq (a := σ ^ j)).1 e
    refine ⟨j, fun x m => ?_⟩
    rw [← mul_inv_cancel_left (σ.1 ^ j) g, map_mul, AlgEquiv.mul_apply, FrobeniusInertiaGalois₂.mem_Gal.1 (mem_of.1 e) x m, map_pow]

omit [NumberField k] in
theorem snoc {m t} (h : ArtinGalois.BEnd.CycTower T T' k m t) (e : t m = K) (s : Step T T'' (ofField p K) (ofField p L)) (pr : ∀ l ∈ T, l.Prime) (le : T' ⊆ T'') :
    ∃ m t, 0 < m ∧ ArtinGalois.BEnd.CycTower T T' k m t ∧ t m = L := by
  refine ⟨m + 1, fun i => if i ≤ m then t i else L, m.succ_pos, ⟨by simpa using h.1, fun i lt => ?_⟩, by simp⟩
  dsimp only
  obtain lt | rfl := (Nat.le_of_lt_succ lt).lt_or_eq
  · rw [if_pos lt.le, if_pos (show i + 1 ≤ m from lt)]; exact h.2 i lt
  rw [if_pos le_rfl, if_neg (by omega), e]
  refine ⟨_, s.prime, step_cycExt s, fun l hl P o g m => FrobeniusInertiaGalois₂.mem_Gal.1 ?_, ?_⟩
  · have := mem_of.1 (@s.split (.ofQ p ⟨P, o.1⟩) ⟨l, hl, (Place.char_ofSeq _).trans (congrArg Filter.Germ.const (QPlace.char_eq_of_mem (v := ⟨P, o.1⟩) (pr l hl) o.2))⟩ (ofAbsGaloisRat p g)
      ⟨Place.ofAbsGaloisRat_mem_D_ofQ.2 ((QPlace.D_eq _).ge m.1), mem_of.2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact m.2)⟩)
    rwa [toAbsGaloisRat_ofAbsGaloisRat] at this
  · obtain ⟨w, o, f, ram⟩ := s.ram
    obtain ⟨v, e, -, -, b, -⟩ := f.exists_qPlace
    obtain ⟨g, m, no⟩ := SetLike.not_le_iff_exists.1 ram
    refine ⟨v.char, fun m => o ⟨_, le m, e⟩, v.char_prime, v.ideal, ⟨v.2, v.char_mem⟩, toAbsoluteGalois p g, ⟨b.mapsTo m.1, m.2⟩, ?_⟩
    by_contra! h
    exact no (FrobeniusInertiaGalois₂.mem_Gal.2 h)

theorem cycTower (s : Relation.TransGen (Step T T'') (ofField p K) U) (e : U = ofField p L) (pr : ∀ l ∈ T, l.Prime) (le : T' ⊆ T'') :
    ∃ m t, 0 < m ∧ ArtinGalois.BEnd.CycTower T T' K m t ∧ t m = L := by
  induction s generalizing L with
  | single s => exact snoc (m := 0) (t := fun _ => K) ⟨rfl, nofun⟩ rfl (e ▸ s) pr le
  | @tail F _ _ s ih =>
    subst e
    obtain ⟨K', _, rfl⟩ := exists_of (U := F) fun g e => s.galois.le (fixed_of L g e)
    obtain ⟨m, t, -, h, e⟩ := ih rfl
    exact snoc h e s pr le

variable (le : k ≤ K) (rep : DworkFamily.St.IsRep k r) (unr : ∀ P : Ideal AlgebraicIntegers₃, P.IsMaximal → (p : AlgebraicIntegers₃) ∉ P → RegularReciprocity.St.UnrAt k P r)
include le rep unr

theorem pure_mono (pu : Pure ι k r) : Pure ι K r := by
  intro P hP o g hg a ha
  obtain ⟨φ, hφ⟩ := FrobeniusInertiaGalois₂.exists_frob k P
  obtain ⟨f, hf⟩ : ∃ f, DworkFamily.St.qN K P = DworkFamily.St.qN k P ^ f := by
    let := Ideal.Quotient.field (P.under (𝓞 k))
    let := (Ideal.quotientMap (I := P.under (𝓞 k)) (P.under (𝓞 K)) (RingOfIntegers.mapRingHom (IntermediateField.inclusion le).toRingHom) fun _ m => m).toAlgebra
    have := Ideal.finiteQuotientOfFreeOfNeBot _ (FrobeniusInertiaGalois₂.under_ne_bot K P)
    exact ⟨_, Module.natCard_eq_pow_finrank (K := 𝓞 k ⧸ P.under (𝓞 k)) (V := 𝓞 K ⧸ P.under (𝓞 K))⟩
  let ρ : FrobeniusInertiaGalois₂.Gal k →* GL (Fin n) (PadicAlgCl p) := .mk' (r ·) fun a b => rep.1 a a.2 b b.2
  have m := FrobeniusInertiaGalois₂.Gal_anti le hg.1
  have e : ρ (⟨g, m⟩ * (⟨φ, hφ.1⟩ ^ f)⁻¹) = 1 := unr P hP o (g * (φ ^ f)⁻¹) ⟨FrobeniusInertiaGalois₂.mem_Ine.2 ((MulAction.surjective (φ ^ f)).forall.2 fun x => by
    rw [mul_smul, inv_smul_smul, ← Ideal.Quotient.eq, FrobeniusInertiaGalois₂.frob_pow hφ, Ideal.Quotient.eq.2 (hg.2 x), hf]; rfl),
    (FrobeniusInertiaGalois₂.Gal k).mul_mem m (inv_mem (pow_mem hφ.1 f))⟩
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at e
  replace e : r g = r φ ^ f := e
  have sp (A : Matrix (Fin n) (Fin n) (PadicAlgCl p)) (a) : a ∈ A.charpoly.roots ↔ a ∈ spectrum (PadicAlgCl p) A := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [e, sp, Units.val_pow_eq_pow_val] at ha
  obtain _ | _ := subsingleton_or_nontrivial (Matrix (Fin n) (Fin n) (PadicAlgCl p))
  · exact (ha (isUnit_of_subsingleton _)).elim
  rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)] at ha
  obtain ⟨b, m, rfl⟩ := ha
  simp [pu P hP o φ hφ b ((sp _ _).2 m)]

theorem descend [IsTotallyComplex k] (pu : Pure ι k r) (KF : ofField p K ≤ F) (h : ∀ T, p ∉ T → ∀ᶠ T' in Filter.atTop, ∃ F',
    Relation.TransGen (Step T T') F F' ∧ IsFixedField F'.toSubgroup ∧
      ∀ (L : DworkFamily.St.Fld) [NumberField L], ofField p K ⊓ F' = ofField p L → DworkFamily.St.IsRep L r → Pure ι L r → Matched ι L r) : Matched ι K r := by
  have R {L} (le : k ≤ L) : DworkFamily.St.IsRep L r :=
    ⟨fun a x b y => rep.1 a (FrobeniusInertiaGalois₂.Gal_anti le x) b (FrobeniusInertiaGalois₂.Gal_anti le y), rep.2.mono (FrobeniusInertiaGalois₂.Gal_anti le)⟩
  have off {P : Ideal AlgebraicIntegers₃} : DworkFamily.St.Off {p} P ↔ (p : AlgebraicIntegers₃) ∉ P := by simp [DworkFamily.St.Off, hp.1]
  refine (ArtinGalois.BNodes.multiplicityOneReduction_holds ArtinGalois.BEnd.inCycBC_holds ArtinGalois.BEnd.cyclicWeakAutomorphicInduction_holds ArtinGalois.BEnd.strongMultiplicityOne_holds RegularReciprocity.LocalGlobal₂.locSan p n ι K {p} r ?_ (R le)
    (fun P m o g h => unr P m (off.1 o) g ⟨h.1, FrobeniusInertiaGalois₂.Gal_anti le h.2⟩) fun T T' pr d => ?_).imp fun S h P v m o => h P v m (off.2 o)
  · rintro c ⟨φ, e⟩
    by_contra! h
    exact IsTotallyComplex.complexEmbedding_not_isReal (φ.comp k.val.toRingHom)
      (RingHom.ext fun x => (e x).symm.trans (congrArg φ (h x (le x.2))))
  rw [Finset.disjoint_singleton_right] at d
  obtain ⟨T'', ⟨F', s, fx, h⟩, u, sub⟩ := ((h T d).and ((ev_unr p K).and (Filter.eventually_ge_atTop T'))).exists
  obtain ⟨L, nf, e⟩ := exists_of (U := ofField p K ⊓ F') fun g e => ⟨fixed_of K g e, fx g e⟩
  have kL : k ≤ L := fun x m => FrobeniusInertiaGalois₂.mem_of_fixed ((toAbsGaloisRat_surjective (p := p)).forall.2 fun g h =>
    FrobeniusInertiaGalois₂.mem_Gal.1 (e.ge (mem_of.2 h)).1 x (le m))
  obtain ⟨S, hS⟩ := h L e (R kL) (pure_mono kL rep unr pu)
  replace s : Relation.TransGen (Step T T'') (ofField p K ⊓ F) (ofField p K ⊓ F') := by
    clear * - s u
    induction s with
    | single s => exact .single (step_inf s u)
    | tail _ s ih => exact ih.tail (step_inf s u)
  rw [inf_of_le_left KF] at s
  obtain ⟨m, t, m0, c, rfl⟩ := cycTower s e pr sub
  refine ⟨m, t, m0, c, nf, S, fun P v m ⟨l, a, b⟩ => hS P v m fun c => d ?_, {p}, fun P v m o => hS P v m (off.1 o)⟩
  rwa [← QPlace.char_eq_of_mem (v := ⟨P, m⟩) hp.1 c, QPlace.char_eq_of_mem (v := ⟨P, m⟩) (pr l a) b]

end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
