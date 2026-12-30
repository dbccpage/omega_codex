import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.TowerBaseChange
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.FormalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.AllPlaces
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.JacquetModulePairing
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.StrongLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu dm)

noncomputable section
namespace PolarisedDeformation
namespace ka
set_option linter.unusedSectionVars false
variable {n : ℕ}

lemma eta_split {K K' : Fld} [NumberField K] {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K} (fd' : FiniteDimensional ℚ K')
    (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (sp : AutomorphyLiftingStatement.loc K P ≤ Gal K') : η.loc (pt K P hP).v = 1 := by
  have C := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have Rc := WeilDeligneTheory.rec' C WeilDeligneTheory.weil
  have hc := AutomorphicRepresentationsGL.cont_fin (k := K) fd' fun g hg => (hχ g).2 hg
  refine MonoidHom.ext fun u => ?_
  obtain ⟨w, rfl⟩ := Rc.surj (pt K P hP) u
  have m := WeilDeligneTheory.weilGroup_le_loc w.2
  exact ((AutomorphicRepresentationsGL.Hecke.loc_apply η _ _).trans ((a _).trans
    (WeilDeligneTheory.F.hecke_loc C hc (pt K P hP).v P hP (pt K P hP).ov w ⟨w, m.2⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion (pt K P hP).v _)))).trans
    ((hχ _).2 (sp m))

lemma card_one {k : Fld} [NumberField k] (A : AutomorphicTensorProduct.Isob k) (w : AutomorphicTensorProduct.Pl k) (c : Cl (WeilDeligneTheory.ptV k w))
    (h : AutomorphicTensorProduct.isobaricSupport A w = {c}) : ∃ b, A = {b} := by
  have pos : ∀ b ∈ A, 1 ≤ Multiset.card (supp (AutomorphicTensorProduct.localComponentClass b.f w)) := fun b _ => by
    rw [Nat.one_le_iff_ne_zero, Ne, Multiset.card_eq_zero]
    intro h0
    have := BaseChangeAndInduction.rk_supp (a := AutomorphicTensorProduct.localComponentClass b.f w) (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact b.2)
    rw [h0, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent] at this
    simp [BaseChangeAndInduction.rk] at this
    exact b.2.ne' this.symm
  have hc := congrArg Multiset.card h
  rw [AutomorphicTensorProduct.isobaricSupport, Multiset.card_bind, Multiset.card_singleton] at hc
  have le : Multiset.card A ≤ 1 := by
    calc Multiset.card A = (A.map fun _ => 1).sum := by simp
      _ ≤ (A.map fun b => Multiset.card (supp (AutomorphicTensorProduct.localComponentClass b.f w))).sum :=
          Multiset.sum_map_le_sum_map _ _ fun b hb => pos b hb
      _ = 1 := hc
  have ne : A ≠ 0 := by rintro rfl; simp at hc
  exact Multiset.card_eq_one.1 (le_antisymm le (Multiset.card_pos.2 ne))

theorem sc_step (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hPl : AutomorphicTensorProduct.Places) {d : ℕ} {K K' : Fld} [NumberField K]
    [NumberField K'] (st : Step d K K') {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) {P : Ideal Zb}
    (sc : IsSupercuspidalAt₂ π P) (sp : AutomorphyLiftingStatement.loc K P ≤ Gal K') : ∃ π' : Cusp K' (Fin n), π'.Unitary ∧ IsWeakBaseChangeOf π π' ∧ IsSupercuspidalAt₂ π' P := by
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  obtain ⟨hP, cu⟩ := sc
  obtain ⟨χ, hχ, a⟩ := C.eta
  have spl : AutomorphicTensorProduct.SplitIn C.le (pt K P hP).v :=
    (BaseChangeAndInduction.splitIn_iff hPl C hd _).2 (eta_split inferInstance hχ a hP sp)
  have hw : AutomorphicTensorProduct.und C.le (pt K' P hP).v = (pt K P hP).v := under_place_point C.le P hP
  have f1 := BaseChangeAndInduction.fd_split hPl C hd hw spl
  obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn hPl C hd hw spl
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (BaseChangeAndInduction.splE_incl he f1).symm
  have ua : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A', uA, wA, xA⟩ := hB K K' d s σ η C hd c1 c2 {AutomorphicTensorProduct.cf π hn} ua
  have cu' : Cu (AutomorphicTensorProduct.localComponentClass π (pt K P hP).v) := cu
  have ex := xA _ _ e he
  simp only [AutomorphicTensorProduct.isobaricSupport, Multiset.singleton_bind] at ex
  rw [cu'.supp, Multiset.map_singleton] at ex
  obtain ⟨b, rfl⟩ := card_one A' _ _ ex
  have rk := rank_eq gl C.le hn b wA
  obtain ⟨⟨m, π'⟩, hm⟩ := b
  change m = n at rk
  subst rk
  refine ⟨π', uA _ (Multiset.mem_singleton_self _), ⟨C.le, hn, wA⟩, hP, ?_⟩
  have ex' : supp (AutomorphicTensorProduct.localComponentClass π' (pt K' P hP).v) = {BaseChangeAndInduction.pull e.symm.toRingHom (AutomorphicTensorProduct.localComponentClass π (pt K P hP).v)} := by
    exact (Multiset.singleton_bind _ _).symm.trans ex
  have := LocalHarmonicAnalysis.DescendingProductExponents.supp_one (lt_of_lt_of_eq hn (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π' _).symm) ex'
  change Cu (AutomorphicTensorProduct.localComponentClass π' (pt K' P hP).v)
  rw [this]
  exact BaseChangeAndInduction.cuspidal_pull_class tp cu'
end ka

theorem K.baseChangeSupercuspidalSplit_of_places (gl : BaseChangeAndInduction.Glob) (hB : BaseChangeAndInduction.BCw) (hPl : AutomorphicTensorProduct.Places) : K.BaseChangeSupercuspidalSplit := by
  intro n K K' _ _ π P hn fd tw u sc sp
  have le : ∀ {a b : Fld}, FieldTower₃ a b → a ≤ b := fun t => by
    induction t with
    | refl => exact le_rfl
    | tail _ st ih => exact ih.trans st.choose_spec.2.2.2.1
  have key : ∀ c, FieldTower₃ K c → Gal K' ≤ Gal c →
      ∃ (_ : NumberField c) (hkc : K ≤ c) (π₂ : Cusp c (Fin n)), π₂.Unitary ∧ IsSupercuspidalAt₂ π₂ P ∧
        AutomorphicTensorProduct.WBC hkc {AutomorphicTensorProduct.cf π hn} {AutomorphicTensorProduct.cf π₂ hn} := by
    intro c t
    induction t with
    | refl => exact fun _ => ⟨inferInstance, le_rfl, π, u, sc, AutomorphicTensorProduct.isWeakBaseChange_refl _⟩
    | @tail b c t st ih =>
      intro hc
      obtain ⟨d, st⟩ := st
      have hbc : b ≤ c := st.2.2.2.1
      obtain ⟨i, hkb, π₂, u₂, s₂, w₂⟩ := ih (hc.trans (Gal_anti hbc))
      have : FiniteDimensional ℚ c := st.2.1.1.fd
      have : NumberField c := NumberField.mk
      obtain ⟨π₃, u₃, ⟨h₃, _, w₃⟩, s₃⟩ := ka.sc_step gl hB hPl st hn u₂ s₂
        ((inf_le_inf_left _ (Gal_anti (le t))).trans (sp.trans hc))
      exact ⟨inferInstance, hkb.trans hbc, π₃, u₃, s₃, BaseChangeAndInduction.weakBaseChange_trans₃ w₂ w₃⟩
  obtain ⟨_i, hkk, π', u', -, w'⟩ := key K' tw le_rfl
  exact ⟨π', u', hkk, hn, w'⟩

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma hasFr_conj {K k : Fld} [FiniteDimensional ℚ k] {ι : Ql l ≃+* ℂ} {T : Rep n (Ql l)} (hT : IsHom (Gal K) T)
    (hk : Gal k ≤ Gal K) {s : G} (hs : s ∈ Gal K) (hsk : ∀ g, g ∈ Gal k ↔ s * g * s⁻¹ ∈ Gal k)
    {t : Ideal Zb → Multiset ℂ} (f : AutomorphicRepresentationsGL.HasFr k ι T t) : AutomorphicRepresentationsGL.HasFr k ι T fun P => t (s • P) := by
  obtain ⟨B, f⟩ := f
  have cj : ∀ g ∈ Gal K, T (s * g * s⁻¹) = T s * T g * (T s)⁻¹ := fun g hg => by
    rw [hT _ (mul_mem hs hg) _ (inv_mem hs), hT _ hs _ hg, hT.inv hs]
  refine ⟨B, fun P m o => ?_⟩
  have := f (s • P) (WeilDeligneTheory.smul_max m s) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o)
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have h1 : s * g * s⁻¹ ∈ Ine (s • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg.1)
    have := this.1 _ ⟨h1, (hsk g).1 hg.2⟩
    rw [cj g (hk hg.2)] at this
    have e : T g = (T s)⁻¹ * (T s * T g * (T s)⁻¹) * T s := by group
    rw [e, this]; group
  · have hm : IsFrob k (s • P) (s * φ * s⁻¹) := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.frob (P := P) hsk).2 (by simpa [mul_assoc] using hφ)
    have := this.2 _ hm
    rw [show (s * φ * s⁻¹)⁻¹ = s * φ⁻¹ * s⁻¹ by group, cj _ (hk (inv_mem hφ.1)), Units.val_mul, Units.val_mul,
      Matrix.coe_units_inv, Matrix.charpoly_units_conj] at this
    exact this

lemma below_pt {K' : Fld} [NumberField K'] {σ : K' ≃+* K'} {s : G} (hres : ∀ a : K', (σ a : Qb) = s a)
    (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicTensorProduct.below σ.toRingHom (pt K' (s • P) (WeilDeligneTheory.smul_max hP s)).v = (pt K' P hP).v := by
  refine BaseChangeAndInduction.below_eq.2 (Ideal.ext fun x => ?_)
  change algebraMap (𝓞 K') Zb x ∈ P ↔ algebraMap (𝓞 K') Zb (RingOfIntegers.mapRingHom σ.toRingHom x) ∈ s • P
  have e : algebraMap (𝓞 K') Zb (RingOfIntegers.mapRingHom σ.toRingHom x) = s • algebraMap (𝓞 K') Zb x :=
    Subtype.ext (hres x)
  rw [e, Ideal.smul_mem_pointwise_smul_iff]

theorem conj_eq_self_of_attached_extends (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G}
    {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) {π' : Cusp K' (Fin n)} (hn : 0 < n)
    (u : π'.Unitary) {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)} (r : IsRep (Gal K) R) (h' : IsAttachedIntegerExponent π' ι e R) :
    π'.cj σ = π' := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hsk : ∀ g, g ∈ Gal K' ↔ s * g * s⁻¹ ∈ Gal K' := fun g => by
    by_cases hg : g ∈ Gal K
    · have hc : s * g * s⁻¹ ∈ Gal K := mul_mem (mul_mem C.mem hg) (inv_mem C.mem)
      rw [← hξ ⟨g, hg⟩, ← hξ ⟨_, hc⟩]
      have : (⟨s * g * s⁻¹, hc⟩ : Gal K) = ⟨s, C.mem⟩ * ⟨g, hg⟩ * ⟨s, C.mem⟩⁻¹ := rfl
      rw [this, map_mul, map_mul, map_inv, mul_comm (ξ ⟨s, C.mem⟩) (ξ ⟨g, hg⟩), mul_inv_cancel_right]
    · refine ⟨fun h => absurd (Gal_anti C.le h) hg, fun h => absurd ?_ hg⟩
      have := mul_mem (mul_mem (inv_mem C.mem) (Gal_anti C.le h)) C.mem
      simpa [mul_assoc] using this
  obtain ⟨r', -, f⟩ := isAttachedIntegerExponent_iff.1 h'
  have f2 := hasFr_conj r.1.gen (Gal_anti C.le) C.mem hsk f
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K' ι (gen R) _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r') f2
  have ev := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf π' hn} σ)) s
  have hq : ∀ P, GaloisComparison.qq K' (s • P) = GaloisComparison.qq K' P := fun P => AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
  have key : ∀ v w : AutomorphicTensorProduct.Pl K', AutomorphicTensorProduct.below σ.toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI σ {AutomorphicTensorProduct.cf π' hn}) (AutomorphicTensorProduct.below σ.toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π' hn} w →
      AutomorphicTensorProduct.sat ((π'.cj σ).loc v) = AutomorphicTensorProduct.sat (π'.loc w) := by
    rintro v w rfl h
    simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  have ac : IsAttachedIntegerExponent (π'.cj σ) ι e R := isAttachedIntegerExponent_iff.2 ⟨r', sph_AE _, F.2.1 _ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono ev fun P m h => by
    simp only [tF, m, WeilDeligneTheory.smul_max m s, dite_true, hq]
    exact congrArg (Multiset.map _) (key _ _ (below_pt C.res P m) (h (WeilDeligneTheory.smul_max m s))).symm)⟩
  exact eq_of_attached_of_strongMultiplicityOne hS hn u (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u σ) h' ac

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {n : ℕ}

lemma rank_eq2 (gl : BaseChangeAndInduction.Glob) {K K' : Fld} [NumberField K] [NumberField K'] (hK : K ≤ K') (a : AutomorphicTensorProduct.CF K)
    (b : AutomorphicTensorProduct.CF K') (w : AutomorphicTensorProduct.WBC hK {a} {b}) : b.rk = a.rk := by
  have ev := w.and ((BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae b.f).and (BaseChangeAndInduction.eventually_placeUnder (h := hK) (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae a.f)))
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ev
  obtain ⟨P, m, o, -⟩ := cheb K' K' inferInstance ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
    1 (one_mem _) (B.filter Nat.Prime) (by simp)
  obtain ⟨e1, s1, s2⟩ := hB P m (fun p a b => o p (by simp [a, b])) m
  have := congrArg Multiset.card e1
  simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind, Multiset.card_map] at this
  exact (card_sat gl b.f b.2 _ s1).symm.trans (this.trans (card_sat gl a.f a.2 _ s2))

theorem descent (gl : BaseChangeAndInduction.Glob) (hAI : BaseChangeAndInduction.AIw) (hD : BaseChangeAndInduction.Desc) {d : ℕ} {K K' : Fld} [NumberField K]
    [NumberField K'] [IsCMField K] [IsCMField K'] (c1 : AutomorphicTensorProduct.IsUnramifiedCMField K) (c2 : AutomorphicTensorProduct.IsUnramifiedCMField K') {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {π' : Cusp K' (Fin n)} (hn : 0 < n)
    (u : π'.Unitary) (hfix : π'.cj σ = π') : ∃ a : Cusp K (Fin n), a.Unitary ∧ IsWeakBaseChangeOf a π' := by
  have ub : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π' hn} := by simpa [AutomorphicTensorProduct.Unit] using u
  obtain ⟨A, uA, wA, -⟩ := hAI K K' d s σ η C hd c1 c2 {AutomorphicTensorProduct.cf π' hn} ub
  have F := (hD K K' d s σ η C hd c1 c2).2.1 (AutomorphicTensorProduct.cf π' hn) A ub uA wA
  have hc : BaseChangeAndInduction.cjI σ {AutomorphicTensorProduct.cf π' hn} = {AutomorphicTensorProduct.cf π' hn} := by simp [BaseChangeAndInduction.cjI, hfix]
  obtain ⟨a, ua, -, wa⟩ := F.2 hc
  have rk := rank_eq2 gl C.le a _ wa
  obtain ⟨⟨m, a₀⟩, hm⟩ := a
  change n = m at rk
  subst rk
  exact ⟨a₀, ua _ (Multiset.mem_singleton_self _), C.le, hn, wa⟩

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {n : ℕ}

lemma chi_pow {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {χ : Gal K →* ℂˣ} (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K')
    (g : Gal K) : χ g ^ d = 1 := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have : NeZero d := ⟨hd.ne_zero⟩
  have h1 : ξ (g ^ d) = 1 := by
    rw [map_pow]
    have := pow_card_eq_one (x := ξ g)
    rwa [Fintype.card_multiplicative, ZMod.card] at this
  rw [← map_pow, (hχ _).2 ((hξ _).1 h1)]

lemma eta_pow {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) (x : AutomorphicRepresentationsGL.IdeleGroup₃ K) : η.χ x ^ d = 1 := by
  obtain ⟨χ, hχ, a⟩ := C.eta
  have fd : FiniteDimensional ℚ K' := inferInstance
  exact AutomorphicRepresentationsGL.IsArt.pow (AutomorphicRepresentationsGL.cont_fin (k := K) fd fun g hg => (hχ g).2 hg) a d (chi_pow C hd hχ) x

lemma unitaryHecke_pow_of_cyclicExtension {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) (k : ℤ) : BaseChangeAndInduction.UH (η.pow k) := fun x => by
  have h1 : ‖(η.χ x : ℂ)‖ = 1 := by
    have := congrArg (fun y : ℂˣ => ‖(y : ℂ)‖) (eta_pow C hd x)
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this
  simp [AutomorphicRepresentationsGL.Hecke.pow, h1]

lemma pow_eq {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) (k : ℤ) : η.pow k = η.pow ((k % d).toNat : ℕ) := by
  refine AutomorphicRepresentationsGL.Hecke.ext' fun x => ?_
  have hd0 : (0 : ℤ) ≤ k % d := Int.emod_nonneg _ (by exact_mod_cast hd.ne_zero)
  show ((η.χ x ^ k : ℂˣ) : ℂ) = ((η.χ x ^ (((k % d).toNat : ℕ) : ℤ) : ℂˣ) : ℂ)
  rw [Int.toNat_of_nonneg hd0, ← zpow_eq_zpow_emod' k (eta_pow C hd x)]

lemma unitaryHecke_of_cyclicExtension {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) : BaseChangeAndInduction.UH η := fun x => by
  have := congrArg (fun y : ℂˣ => ‖(y : ℂ)‖) (eta_pow C hd x)
  simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne_zero).1 this

lemma baseChange_twist_pow_and_unitary (hP1 : BaseChangeAndInduction.P1) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {a : Cusp K (Fin n)} {π' : Cusp K' (Fin n)}
    (ua : a.Unitary) (u' : π'.Unitary) (bc : IsWeakBaseChangeOf a π') (k : ℤ) :
    IsWeakBaseChangeOf (a.tw (η.pow k)) π' ∧ (a.tw (η.pow k)).Unitary := by
  rw [pow_eq C hd k]
  obtain ⟨h, hn, w⟩ := bc
  have u2 : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π' hn} := by simpa [AutomorphicTensorProduct.Unit] using u'
  suffices H : ∀ j : ℕ, AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf ((fun π => π.tw η)^[j] a) hn} {AutomorphicTensorProduct.cf π' hn} ∧
      ((fun π => π.tw η)^[j] a).Unitary by
    obtain ⟨w', u''⟩ := H ((k % d).toNat)
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_iter] at w' u''
    exact ⟨⟨h, hn, w'⟩, u''⟩
  intro j
  induction j with
  | zero => exact ⟨w, ua⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have ut := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ η (unitaryHecke_of_cyclicExtension C hd) ih.2
    refine ⟨?_, ut⟩
    have u1 : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf ((fun π => π.tw η)^[j] a) hn} := by simpa [AutomorphicTensorProduct.Unit] using ih.2
    have := (hP1 K K' d s σ η C hd _ _ _ _ u1 u1 u2 u2).1 ih.1
    simpa [AutomorphicTensorProduct.twI] using this.2.1

lemma unr_eta {K K' : Fld} [NumberField K] {χ : Gal K →* ℂˣ} {η : AutomorphicRepresentationsGL.Hecke K} (fd' : FiniteDimensional ℚ K')
    (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K') (a : AutomorphicRepresentationsGL.IsArt χ η) {P : Ideal Zb} (hP : P.IsMaximal)
    (un : Ine P ⊓ Gal K ≤ Gal K') : η.Unr (pt K P hP).v := fun u hu => by
  have C := ClassFieldsTheory.classFieldTheory_of_reciprocity
  have Rc := WeilDeligneTheory.rec' C WeilDeligneTheory.weil
  have hc := AutomorphicRepresentationsGL.cont_fin (k := K) fd' fun g hg => (hχ g).2 hg
  obtain ⟨w, rfl⟩ := Rc.surj (pt K P hP) u
  have d1 : WeilDeligneTheory.deg K P w = 0 := by
    have := (SymplecticTransfer.norm_of_val (pt K P hP).v (Rc.val _ w)).symm.trans hu
    exact zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne' (this.trans (zpow_zero _).symm)
  have i1 : (w : G) ∈ Ine P ⊓ Gal K := (WeilDeligneTheory.deg_eq_zero w.2).1 d1
  exact ((AutomorphicRepresentationsGL.Hecke.loc_apply η _ _).trans ((a _).trans
    (WeilDeligneTheory.F.hecke_loc C hc (pt K P hP).v P hP (pt K P hP).ov w ⟨w, i1.2⟩ _ rfl (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion (pt K P hP).v _)))).trans
    ((hχ _).2 (un i1))

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem range_weight_supercuspidal_of_baseChange (hUp : K.Up) (hLS : BaseChangeAndInduction.WeakLiftSplitExactness) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] [IsCMField K]
    [IsCMField K'] (c1 : AutomorphicTensorProduct.IsUnramifiedCMField K) (c2 : AutomorphicTensorProduct.IsUnramifiedCMField K') (st : Step d K K') {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {π' : Cusp K' (Fin n)} (rg' : Rg π')
    (gd : ∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Sph π' P) {a : Cusp K (Fin n)} (ua : a.Unitary) (bc : IsWeakBaseChangeOf a π')
    (conjSelfDual₂ : IsUnitaryConjSelfDual a) : Rg a ∧ (π'.Wt 0 → a.Wt 0) ∧ ∀ P, IsSupercuspidalAt₂ π' P → IsSupercuspidalAt₂ a P := by
  have tw : FieldTower₃ K K' := Relation.ReflTransGen.single ⟨d, st⟩
  have U := hUp n K K' a π' st.1 tw ua rg'.conjSelfDual₂.1 bc
  have hn : 0 < n := lt_trans zero_lt_one rg'.one
  refine ⟨⟨rg'.odd, rg'.one, st.1, conjSelfDual₂, ?_, ?_⟩, fun w0 => (PolarisedDeformation.kb.weight_zero_iff_arith_progression_one a).2 ((U.2.2.2.2.2.1 1).2
    ((PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π').1 w0)), fun P => (U.2.2.2.2.2.2 P).2.2.2.2.2.1⟩
  · obtain ⟨wt', hw'⟩ := rg'.ra
    refine ⟨fun τ => wt' (rsC K' (Classical.choose (AutomorphicRepresentationsGL.exists_ext K τ))), fun τ => ⟨(hw' _).1, ?_⟩⟩
    have hφ := Classical.choose_spec (AutomorphicRepresentationsGL.exists_ext K τ)
    exact (congrArg a.inf hφ.symm).trans ((U.2.2.1 _).symm.trans (hw' _).2)
  · intro P m
    rcases gd P m with h | h
    · exact .inl h
    by_cases hs : Spl K P
    · exact .inl hs
    right
    have un : Ine P ⊓ Gal K ≤ Gal K' := (st.2.2.2.2.2 P m).resolve_left hs
    obtain ⟨χ, hχ, aη⟩ := C.eta
    have hu := unr_eta inferInstance hχ aη m un
    obtain ⟨hK, hn', wbc⟩ := bc
    have ua1 : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf a hn'} := by simpa [AutomorphicTensorProduct.Unit] using ua
    have u1 : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf π' hn'} := by simpa [AutomorphicTensorProduct.Unit] using rg'.conjSelfDual₂.1
    have L := (hLS K K' d s σ η C hd c1 c2 _ _ ua1 u1).2 wbc
    have e := under_place_point C.le P m
    have s' : AutomorphicTensorProduct.SphI {AutomorphicTensorProduct.cf π' hn'} (pt K' P m).v := fun x hx => by
      rw [Multiset.mem_singleton] at hx; subst hx; exact h.2
    have key : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.und C.le (pt K' P m).v = v → η.Unr v → (a.loc v).Sph := by
      rintro v rfl hv
      exact (L.2 (pt K' P m).v).2.1 hv s' _ (Multiset.mem_singleton_self _)
    exact ⟨m, key _ e hu⟩

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def epsA (l : ℕ) [Fact l.Prime] (a : ℤ) (g : G) : (Ol l)ˣ := WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ a

lemma coe_cyclotomicPower_eq_zpow (a : ℤ) (g : G) : ((epsA l a g : Ol l) : Ql l) = eps l g ^ a := by
  have := congrArg Units.val (map_zpow (Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g) a)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at this
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter]; exact this

lemma irr_tw {H : Subgroup G} {R : Rep n (Ol l)} (a : ℤ) (h : Irr H (gen R)) : Irr H (gen (TensorProductLifting.tw R (epsA l a))) := by
  intro V hV
  refine h V fun g hg v hv => ?_
  have := hV g hg v hv
  rw [gen_tw (coe_cyclotomicPower_eq_zpow a) g, AutomorphicRepresentationsGL.GaloisRepresentationBasics.cyclotomicTwist_val_eq_smul, Matrix.smul_mulVec] at this
  have e := V.smul_mem (eps l g ^ a)⁻¹ this
  rwa [inv_smul_smul₀ (zpow_ne_zero a (AutomorphicRepresentationsGL.eps_ne g))] at e

lemma schur_tw {K K' : Fld} (hK : Gal K' ≤ Gal K) (hnorm : ∀ g ∈ Gal K, ∀ h ∈ Gal K', g * h * g⁻¹ ∈ Gal K')
    {A B : Rep n (Ql l)} (hA : IsHom (Gal K) A) (hB : IsHom (Gal K) B) (hn : 0 < n) (irr : Irr (Gal K') A)
    (i : Iso (Gal K') A B) : ∃ (X : GL (Fin n) (Ql l)) (c : G → Ql l),
      (∀ g ∈ Gal K, (B g).val = c g • (X * A g * X⁻¹).val) ∧ (∀ g ∈ Gal K, ∀ h ∈ Gal K, c (g * h) = c g * c h) ∧
      ∀ h ∈ Gal K', c h = 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX⟩ := i
  let A' : Rep n (Ql l) := fun g => X * A g * X⁻¹
  have hA' : IsHom (Gal K) A' := fun a ha b hb => by
    change X * A (a * b) * X⁻¹ = X * A a * X⁻¹ * (X * A b * X⁻¹)
    rw [hA a ha b hb]; group
  have irr' : Irr (Gal K') A' := irr.iso ⟨X, fun h _ => rfl⟩
  have cjB : ∀ g ∈ Gal K, ∀ h ∈ Gal K, B (g * h * g⁻¹) = B g * B h * (B g)⁻¹ := fun g hg h hh => by
    rw [hB _ (mul_mem hg hh) _ (inv_mem hg), hB _ hg _ hh, hB.inv hg]
  have cjA : ∀ g ∈ Gal K, ∀ h ∈ Gal K, A' (g * h * g⁻¹) = A' g * A' h * (A' g)⁻¹ := fun g hg h hh => by
    rw [hA' _ (mul_mem hg hh) _ (inv_mem hg), hA' _ hg _ hh, hA'.inv hg]
  have key : ∀ g ∈ Gal K, ∃ c : Ql l, ((A' g)⁻¹ * B g).val = c • 1 := fun g hg =>
    AutomorphyLiftingStatement.Irr.schur hn irr' _ fun h hh => by
      have e1 : B g * B h * (B g)⁻¹ = A' g * A' h * (A' g)⁻¹ := by
        rw [← cjB g hg h (hK hh), ← cjA g hg h (hK hh)]; exact hX _ (hnorm g hg h hh)
      have e2 : B h = A' h := hX h hh
      rw [e2] at e1
      rw [← Units.val_mul, ← Units.val_mul]
      congr 1
      calc (A' g)⁻¹ * B g * A' h = (A' g)⁻¹ * (B g * A' h * (B g)⁻¹) * B g := by group
        _ = (A' g)⁻¹ * (A' g * A' h * (A' g)⁻¹) * B g := by rw [e1]
        _ = A' h * ((A' g)⁻¹ * B g) := by group
  choose! c hc using key
  have ne : ∀ g, (A' g).val ≠ 0 := fun g h0 => by
    have := (A' g).isUnit; rw [h0] at this; exact not_isUnit_zero this
  have hB' : ∀ g ∈ Gal K, (B g).val = c g • (A' g).val := fun g hg => by
    have : B g = A' g * ((A' g)⁻¹ * B g) := by group
    rw [this, Units.val_mul, hc g hg, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨X, c, hB', fun g hg h hh => ?_, fun h hh => ?_⟩
  · have e := congrArg Units.val (hB g hg h hh)
    rw [Units.val_mul, hB' _ (mul_mem hg hh), hB' g hg, hB' h hh, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← Units.val_mul, ← hA' g hg h hh, ← sub_eq_zero, ← sub_smul] at e
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right (ne _))
  · have e := hB' h (hK hh)
    rw [hX h hh, ← sub_eq_zero] at e
    change (A' h).val - c h • (A' h).val = 0 at e
    rw [← one_smul (Ql l) (A' h).val, smul_smul, mul_one, ← sub_smul] at e
    exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right (ne _))).symm

lemma char_pow {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) (hd : d.Prime) {χ : Gal K →* ℂˣ} (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K')
    (ι : Ql l ≃+* ℂ) {c : G → Ql l} (hc : ∀ g ∈ Gal K, ∀ h ∈ Gal K, c (g * h) = c g * c h)
    (h1 : ∀ h ∈ Gal K', c h = 1) : ∃ j : ℕ, ∀ g (hg : g ∈ Gal K), ι (c g) = ((χ ⟨g, hg⟩ : ℂˣ) : ℂ) ^ j := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  have : NeZero d := ⟨hd.ne_zero⟩
  have sm : ∀ m : ℕ, s ^ m ∈ Gal K := fun m => pow_mem C.mem m
  have cp : ∀ m : ℕ, c (s ^ m) = c s ^ m := fun m => by
    induction m with
    | zero => simpa using h1 1 (one_mem _)
    | succ m ih => rw [pow_succ, hc _ (sm m) _ C.mem, ih, pow_succ]
  have xs : ∀ m : ℕ, ξ ⟨s ^ m, sm m⟩ = Multiplicative.ofAdd (m : ZMod d) := fun m => by
    rw [show (⟨s ^ m, sm m⟩ : Gal K) = ⟨s, C.mem⟩ ^ m from rfl, map_pow, hs, ← ofAdd_nsmul, nsmul_one]
  set ζ : ℂ := (χ ⟨s, C.mem⟩ : ℂ)
  have hζ : IsPrimitiveRoot ζ d := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← Units.val_pow_eq_pow_val, chi_pow C hd hχ, Units.val_one]
    · have e : χ ⟨s ^ k, sm k⟩ = 1 := by
        rw [show (⟨s ^ k, sm k⟩ : Gal K) = ⟨s, C.mem⟩ ^ k from rfl, map_pow]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)
      have := (hξ _).2 ((hχ _).1 e)
      rw [xs, ofAdd_eq_one] at this
      exact (ZMod.natCast_eq_zero_iff k d).1 this
  have cd : ι (c s) ^ d = 1 := by
    rw [← map_pow, ← cp, h1 (s ^ d) ((hξ ⟨s ^ d, sm d⟩).1 (by rw [xs, ZMod.natCast_self, ofAdd_zero])), map_one]
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one cd
  refine ⟨j, fun g hg => ?_⟩
  set m := (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val
  have ht : g * (s ^ m)⁻¹ ∈ Gal K' := by
    have mem : g * (s ^ m)⁻¹ ∈ Gal K := mul_mem hg (inv_mem (sm m))
    refine (hξ ⟨_, mem⟩).1 ?_
    rw [show (⟨g * (s ^ m)⁻¹, mem⟩ : Gal K) = ⟨g, hg⟩ * (⟨s ^ m, sm m⟩)⁻¹ from rfl, map_mul, map_inv, xs,
      ZMod.natCast_zmod_val, ofAdd_toAdd, mul_inv_cancel]
  have eg : g = g * (s ^ m)⁻¹ * s ^ m := by group
  have c1 : c g = c s ^ m := by
    rw [eg, hc _ (Gal_anti (le_refl K) (mul_mem hg (inv_mem (sm m)))) _ (sm m), h1 _ ht, one_mul, cp]
  have χ1 : ((χ ⟨g, hg⟩ : ℂˣ) : ℂ) = ζ ^ m := by
    have mem : g * (s ^ m)⁻¹ ∈ Gal K := mul_mem hg (inv_mem (sm m))
    have : (⟨g, hg⟩ : Gal K) = ⟨_, mem⟩ * ⟨s, C.mem⟩ ^ m := Subtype.ext (by simp)
    rw [this, map_mul, map_pow, (hχ _).2 ht, one_mul, Units.val_pow_eq_pow_val]
  rw [c1, map_pow, ← hj, χ1, ← pow_mul, ← pow_mul, mul_comm]

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma loc_pow {K : Fld} [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (k : ℤ) (v : AutomorphicTensorProduct.Pl K) (x) :
    (η.pow k).loc v x = η.loc v x ^ k := by
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]; rfl

lemma charpoly_map_of_smul_conj {A : Matrix (Fin n) (Fin n) (Ql l)} (X : GL (Fin n) (Ql l)) {c : Ql l} (hc : c ≠ 0) (ι : Ql l ≃+* ℂ)
    {M : Multiset ℂ} (h : (c • (X.val * A * X⁻¹.val)).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf M) :
    A.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf (M.map ((ι c)⁻¹ * ·)) := by
  have e0 : c • (X.val * A * X⁻¹.val) = X.val * (c • A) * X⁻¹.val := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e0, Matrix.coe_units_inv, Matrix.charpoly_units_conj, ← Matrix.charpoly_map] at h
  have e1 : (c • A).map ι.toRingHom = ι c • A.map ι := by ext i j; simp
  have ic : ι c ≠ 0 := by simpa using hc
  rw [e1, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ (charpoly_eq_poly_of_roots (A.map ι)) (ι c)] at h
  have h2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj h
  rw [← Matrix.charpoly_map]
  refine (charpoly_eq_poly_of_roots (A.map ι)).trans ?_
  change AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol _
  congr 1
  rw [← h2, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id (A.map ι).charpoly.roots]
  exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp_apply, id]; field_simp

theorem isAttachedIntegerExponent_twist_pow_neg (gl : BaseChangeAndInduction.Glob) {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'}
    {η : AutomorphicRepresentationsGL.Hecke K} (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) {χ : Gal K →* ℂˣ} (hχ : ∀ g : Gal K, χ g = 1 ↔ (g : G) ∈ Gal K')
    (aη : AutomorphicRepresentationsGL.IsArt χ η) {ι : Ql l ≃+* ℂ} {a₁ : Cusp K (Fin n)} (hn : 0 < n) {e : ℤ} {r₀ R₁ : Rep n (Ol l)}
    (h0 : IsAttachedIntegerExponent a₁ ι e r₀) (r1 : IsRep (Gal K) R₁) (X : GL (Fin n) (Ql l)) {c : G → Ql l}
    (hB : ∀ g ∈ Gal K, (gen r₀ g).val = c g • (X * gen R₁ g * X⁻¹).val) (j : ℕ)
    (hj : ∀ g (hg : g ∈ Gal K), ι (c g) = ((χ ⟨g, hg⟩ : ℂˣ) : ℂ) ^ j) :
    IsAttachedIntegerExponent (a₁.tw (η.pow (-(j : ℤ)))) ι e R₁ := by
  have fd' : FiniteDimensional ℚ K' := inferInstance
  obtain ⟨-, -, f⟩ := isAttachedIntegerExponent_iff.1 h0
  have tw := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_tw gl {AutomorphicTensorProduct.cf a₁ hn} (η.pow (-(j : ℤ))))
  obtain ⟨B, hB'⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f tw) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_ram K' fd')
  refine isAttachedIntegerExponent_iff.2 ⟨r1, sph_AE _, B, fun P m o => ?_⟩
  obtain ⟨⟨⟨un, fr⟩, ht⟩, ram⟩ := hB' P m o
  have cne : ∀ g ∈ Gal K, c g ≠ 0 := fun g hg h0' => by
    have := congrArg ι h0'
    rw [hj g hg, map_zero] at this
    exact pow_ne_zero _ (Units.ne_zero _) this
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have c1 : c g = 1 := ι.injective (by rw [hj g hg.2, (hχ _).2 (ram hg.1), Units.val_one, one_pow, map_one])
    have e := hB g hg.2
    rw [un g hg, c1, one_smul, Units.val_one] at e
    have h1 : X * gen R₁ g * X⁻¹ = 1 := Units.ext e.symm
    calc gen R₁ g = X⁻¹ * (X * gen R₁ g * X⁻¹) * X := by group
      _ = 1 := by rw [h1]; group
  · have hφi := inv_mem hφ.1
    have cp := charpoly_map_of_smul_conj X (cne _ hφi) ι ((congrArg (fun M => Polynomial.map ι.toRingHom (Matrix.charpoly M))
      (hB _ hφi)).symm.trans (fr φ hφ))
    refine cp.trans (congrArg _ ?_)
    have ef := eta_frob fd' hχ aη m (fun x hx => ram hx.1) hφ
    have key : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.twI (η.pow (-(j : ℤ))) {AutomorphicTensorProduct.cf a₁ hn}) v =
        (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a₁ hn} v).map (· * ((η.pow (-(j : ℤ))).loc v (SymplecticTransfer.unif v) : ℂ)) →
        η.loc v (SymplecticTransfer.unif v) = (χ ⟨φ, hφ.1⟩)⁻¹ →
        AutomorphicTensorProduct.sat ((a₁.tw (η.pow (-(j : ℤ)))).loc v) =
          (AutomorphicTensorProduct.sat (a₁.loc v)).map (· * ((χ ⟨φ, hφ.1⟩ : ℂˣ) : ℂ) ^ j) := by
      intro v h2 e2
      simp only [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.twI, Multiset.map_singleton, Multiset.singleton_bind] at h2
      rw [h2, loc_pow, e2]
      refine Multiset.map_congr rfl fun x _ => ?_
      simp [zpow_neg]
    have k2 := key _ (ht m) ef
    simp only [tF, m, dite_true]
    rw [k2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    rw [hj _ hφi, show (⟨φ⁻¹, hφi⟩ : Gal K) = (⟨φ, hφ.1⟩ : Gal K)⁻¹ from rfl, map_inv,
      Units.val_inv_eq_inv_val, inv_pow, inv_inv]
    ring

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma exists_conj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨j⟩ : Nonempty (Qb →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  let c : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let _ := j.toRingHom.toAlgebra
  exact ⟨c.restrictNormal Qb, j.toRingHom, fun z => AlgEquiv.restrictNormal_commutes c Qb z⟩

lemma eps_pow' (g : G) (k : ℕ) : eps l (g ^ k) = eps l g ^ k := by
  induction k with
  | zero =>
    have h := GaloisComparison.eps_mul l (1 : G) 1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    exact (mul_left_cancel₀ (AutomorphicRepresentationsGL.eps_ne (l := l) 1) (by rw [mul_one]; exact h)).symm
  | succ k ih => rw [pow_succ, GaloisComparison.eps_mul, ih, pow_succ]

lemma charpoly_conj_eq_of_polarised {K : Fld} {T : Rep n (Ql l)} (hT : IsHom (Gal K) T) {e : ℕ} {c₀ : G}
    (pol : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) T) (m0 : c₀ ∈ Gal (kp K)) (n0 : c₀ ∉ Gal K)
    (hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K) (ι : Ql l ≃+* ℂ) {g : G} (hg : g ∈ Gal K) :
    (T (c₀ * g * c₀⁻¹)).val.charpoly = ((eps l g ^ (2 * e))⁻¹ • (T g⁻¹).val).charpoly := by
  refine charpoly_eq_of_trace_pow_eq₂ ι.toRingHom fun k => ?_
  have hk : g ^ k ∈ Gal K := pow_mem hg k
  have p1 := pol c₀ m0 n0 _ hk
  have ne : eps l (g ^ k) ^ (2 * e) ≠ 0 := pow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _)
  have e1 : (T (c₀ * g * c₀⁻¹)).val ^ k = (T (c₀ * g ^ k * c₀⁻¹)).val := by
    rw [← Units.val_pow_eq_pow_val, ← hT.pow ((hsk g).1 hg), conj_pow]
  have e2 : (T g⁻¹).val ^ k = (T (g ^ k)⁻¹).val := by
    rw [← Units.val_pow_eq_pow_val, ← hT.pow (inv_mem hg), inv_pow]
  rw [e1, _root_.smul_pow, Matrix.trace_smul, e2, ← p1, smul_eq_mul, eps_pow']
  have h0 : eps l g ≠ 0 := AutomorphicRepresentationsGL.eps_ne g
  rw [← mul_assoc, inv_pow, ← pow_mul, ← pow_mul, mul_comm (2 * e) k,
    inv_mul_cancel₀ (pow_ne_zero _ h0), one_mul]

theorem isUnitaryConjSelfDual_of_attached_polarised (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] [IsCMField K] (cm : CM (kp K) K)
    {a : Cusp K (Fin n)} (hn : 0 < n) (u : a.Unitary) {ι : Ql l ≃+* ℂ} {e : ℕ} {R : Rep n (Ol l)}
    (r : IsRep (Gal K) R) (pol : IsPolarisedOnTraces₂ (2 * e) (kp K) K (eps l) (gen R)) (h : IsAttachedIntegerExponent a ι e R) : IsUnitaryConjSelfDual a := by
  obtain ⟨c₀, hc⟩ := exists_conj
  have m0 : c₀ ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem hc
  have n0 : c₀ ∉ Gal K := cm.cx c₀ hc
  have nor : ∀ g ∈ Gal (kp K), ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K := fun g hg x hx => by
    by_cases a' : g ∈ Gal K
    · exact mul_mem (mul_mem a' hx) (inv_mem a')
    · have l' := Gal_anti cm.le
      refine cm.two _ (mul_mem hg (l' hx)) _ (inv_mem hg) (fun z => a' ?_) (fun z => a' (by simpa using inv_mem z))
      simpa using mul_mem z (inv_mem hx)
  have hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K := fun g => ⟨nor c₀ m0 g, fun hg => by
    have := nor c₀⁻¹ (inv_mem m0) _ hg
    simpa [mul_assoc] using this⟩
  set cc : K ≃+* K := (IsCMField.complexConj K).toRingEquiv
  have hres : ∀ x : K, ((cc x : K) : Qb) = c₀ x := fun x => AutomorphicRepresentationsGL.La.cc_eq hc x
  obtain ⟨rr, -, f⟩ := isAttachedIntegerExponent_iff.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (tF a e) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rr) f
  have fc := F.2.2.2.2.2.1 c₀ hsk
  have A4 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf a hn} cc)) c₀
  have A5 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_dual gl {AutomorphicTensorProduct.cf a hn})
  have key4 : ∀ v w : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.below cc.toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI cc {AutomorphicTensorProduct.cf a hn}) (AutomorphicTensorProduct.below cc.toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} w →
      AutomorphicTensorProduct.sat ((a.cj cc).loc v) = AutomorphicTensorProduct.sat (a.loc w) := by
    rintro v w rfl h; simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  have key5 : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphicTensorProduct.satI (AutomorphicTensorProduct.dualI {AutomorphicTensorProduct.cf a hn}) v = (AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a hn} v).map (·⁻¹) →
      AutomorphicTensorProduct.sat (a.dual.loc v) = (AutomorphicTensorProduct.sat (a.loc v)).map (·⁻¹) := by
    intro v h; simpa [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.dualI] using h
  have E : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal,
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K P hP).v) = AutomorphicTensorProduct.sat (a.dual.loc (pt K P hP).v) := by
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f fc) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and A4 A5))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l))) fun P m H hP => ?_
    obtain ⟨⟨⟨⟨-, f1⟩, ⟨-, f2⟩⟩, ⟨a4, a5⟩⟩, nl⟩ := H
    have := m
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    have e4 := key4 _ _ (below_pt hres P m) (a4 (WeilDeligneTheory.smul_max m c₀))
    have e5 := key5 _ (a5 m)
    rw [e4, e5]
    have g1 := f1 φ hφ
    have g2 := f2 φ hφ
    rw [charpoly_conj_eq_of_polarised rr.1.gen pol m0 n0 hsk ι (inv_mem hφ.1), inv_inv] at g2
    rw [← Matrix.charpoly_map, charpoly_eq_poly_of_roots] at g1
    have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, ← rr.1.gen _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
        (rr.1.gen).one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have cpi := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ (charpoly_eq_poly_of_roots _) hi
    have M1 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g1
    have e6 : ((eps l φ⁻¹ ^ (2 * e))⁻¹ • (gen R φ).val).map ι.toRingHom =
        ι (eps l φ⁻¹ ^ (2 * e))⁻¹ • (gen R φ).val.map ι := by ext i j; simp
    rw [← Matrix.charpoly_map, e6, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ cpi] at g2
    have M2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj g2
    rw [show ((gen R φ⁻¹).val.map ι).charpoly.roots = tF a e P from M1] at M2
    have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
    have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
      rw [WeilDeligneTheory.eps_W nl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
    have hq : GaloisComparison.qq K (c₀ • P) = GaloisComparison.qq K P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
    have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
    rw [ep, inv_pow, inv_inv, map_pow, map_natCast] at M2
    simp only [tF, m, WeilDeligneTheory.smul_max m c₀, dite_true, hq, zpow_natCast] at M2
    refine (Multiset.map_injective (mul_right_injective₀ (pow_ne_zero e q0))) ?_
    rw [← M2, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply]
    rw [mul_inv, pow_mul]
    field_simp
    ring
  refine ⟨u, inferInstance, ?_⟩
  have uc : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf (a.cj cc) hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u cc
  have ud : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf a.dual hn} := by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u
  refine eq_of_heq (Sigma.mk.inj (Subtype.ext_iff.1 (Multiset.singleton_inj.1 (hS K _ _ uc ud ?_)))).2
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof E] with w hw
  have key : ∀ v : AutomorphicTensorProduct.Pl K, (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v = v →
      AutomorphicTensorProduct.sat ((a.cj cc).loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) =
        AutomorphicTensorProduct.sat (a.dual.loc (pt K (WeilDeligneTheory.ptV K w).P (WeilDeligneTheory.ptV K w).max).v) →
      AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (a.cj cc) hn} v = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf a.dual hn} v := by
    rintro v rfl h
    simpa [AutomorphicTensorProduct.satI] using h
  exact key w (place_point_of_place w) (hw (WeilDeligneTheory.ptV K w).max)

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace PolarisedDeformation.ka
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

lemma isRep_tw {H : Subgroup G} {R : Rep n (Ol l)} (r : IsRep H R) (a : ℤ) : IsRep H (TensorProductLifting.tw R (epsA l a)) := by
  have F := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.isRep_cyclotomicTwist (AutomorphicRepresentationsGL.isRep_genericFibre r) a
  have eq : gen (TensorProductLifting.tw R (epsA l a)) = AutomorphicRepresentationsGL.twE (gen R) a := funext (gen_tw (coe_cyclotomicPower_eq_zpow a))
  refine ⟨fun x hx y hy => gen_inj ?_, ?_⟩
  · have := F.1 x hx y hy
    rw [← eq] at this
    exact this.trans (map_mul (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) _ _).symm
  · rw [eq]; exact F.2

lemma gen_tw_tw (R : Rep n (Ol l)) (a : ℤ) (g : G) : gen (TensorProductLifting.tw (TensorProductLifting.tw R (epsA l a)) (epsA l (-a))) g = gen R g := by
  refine Units.ext ?_
  rw [gen_tw (coe_cyclotomicPower_eq_zpow (-a)), AutomorphicRepresentationsGL.GaloisRepresentationBasics.cyclotomicTwist_val_eq_smul, gen_tw (coe_cyclotomicPower_eq_zpow a), AutomorphicRepresentationsGL.GaloisRepresentationBasics.cyclotomicTwist_val_eq_smul, smul_smul, ← zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g),
    neg_add_cancel, zpow_zero, one_smul]

lemma cyclicExtension_conj_mem_gal {d : ℕ} {K K' : Fld} [NumberField K] [NumberField K'] {s : G} {σ : K' ≃+* K'} {η : AutomorphicRepresentationsGL.Hecke K}
    (C : AutomorphicRepresentationsGL.CycExt K K' d s σ η) : ∀ g ∈ Gal K, ∀ h ∈ Gal K', g * h * g⁻¹ ∈ Gal K' := fun g hg h hh => by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have hg' : h ∈ Gal K := Gal_anti C.le hh
  have hc : g * h * g⁻¹ ∈ Gal K := mul_mem (mul_mem hg hg') (inv_mem hg)
  refine (hξ ⟨_, hc⟩).1 ?_
  have : (⟨g * h * g⁻¹, hc⟩ : Gal K) = ⟨g, hg⟩ * ⟨h, hg'⟩ * ⟨g, hg⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, map_inv, (hξ ⟨h, hg'⟩).2 hh, mul_one, mul_inv_cancel]

end PolarisedDeformation.ka
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)

namespace PolarisedDeformation

theorem K.de (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (hAI : BaseChangeAndInduction.AIw) (hD : BaseChangeAndInduction.Desc) (hP1 : BaseChangeAndInduction.P1) (hLS : BaseChangeAndInduction.WeakLiftSplitExactness)
    (hUp : K.Up) (hG : PolarisedDeformation.GaloisRepresentationAtSplitPlace) (hJ : ka.J0) : K.DescentAlongOneStep := by
  intro l n d e _ K K' _ _ ι π' R P₁ st rg' wl r pol irr h' sp₁ sc₁ nl gd
  obtain ⟨⟨⟨i1, c1⟩, ⟨i2, c2⟩⟩, s, σ, η, C⟩ := PolarisedDeformation.step_cyc st
  have hd : d.Prime := st.2.2.1
  have hn : 0 < n := lt_trans zero_lt_one rg'.one
  have u' : π'.Unitary := rg'.conjSelfDual₂.1
  have hfix := ka.conj_eq_self_of_attached_extends hS gl C hn u' r h'
  obtain ⟨a, ua, bca⟩ := ka.descent gl hAI hD c1 c2 C hd hn u' hfix
  obtain ⟨k, csdk⟩ := hJ l n d e K K' ι π' R P₁ s σ η a st C rg' wl r pol irr h' sp₁ sc₁ nl gd ua bca
  obtain ⟨bc1, u1⟩ := ka.baseChange_twist_pow_and_unitary hP1 C hd ua u' bca k
  obtain ⟨rg1, w1, sc1⟩ := ka.range_weight_supercuspidal_of_baseChange hUp hLS c1 c2 st C hd rg' gd u1 bc1 csdk
  have wl1 : WeightZeroOrSplitOverEll l (a.tw (η.pow k)) := wl.imp w1 id
  obtain ⟨r₀, a0, -, -⟩ := hG l n K ι _ P₁ rg1 wl1 sp₁ (sc1 P₁ sc₁) nl
  set R₁ := TensorProductLifting.tw R (ka.epsA l ((e : ℤ) - hf n))
  have r1 : IsRep (Gal K) R₁ := ka.isRep_tw r _
  have h1 : IsAttachedIntegerExponent π' ι (hf n) R₁ := by
    have := ka.isAttachedIntegerExponent_twist_cyclotomic h' ((e : ℤ) - hf n) (ka.coe_cyclotomicPower_eq_zpow _)
    rwa [sub_sub_cancel] at this
  have a0' : IsAttachedIntegerExponent π' ι (hf n) r₀ := (ka.baseChange_iff_isAttachedIntegerExponent hn a0 π' C.le).1 bc1
  have irr1 : Irr (Gal K') (gen R₁) := ka.irr_tw _ irr
  have iso := ((ka.uniq hn h1 r₀ a0').2.1 irr1)
  obtain ⟨X, c, hB, hc, hc1⟩ := ka.schur_tw (Gal_anti C.le) (ka.cyclicExtension_conj_mem_gal C) r1.1.gen a0.1.1.gen hn irr1 iso
  obtain ⟨χ, hχ, aη⟩ := C.eta
  obtain ⟨j, hj⟩ := ka.char_pow C hd hχ ι hc hc1
  have att2 := ka.isAttachedIntegerExponent_twist_pow_neg gl C hχ aη hn a0 r1 X hB j hj
  have att3 : IsAttachedIntegerExponent ((a.tw (η.pow k)).tw (η.pow (-(j : ℤ)))) ι e R := by
    have := ka.isAttachedIntegerExponent_twist_cyclotomic att2 (-((e : ℤ) - hf n)) (ka.coe_cyclotomicPower_eq_zpow _)
    rw [sub_neg_eq_add, add_sub_cancel] at this
    exact IsAttachedIntegerExponent.iso this r ⟨1, fun g _ => by rw [ka.gen_tw_tw R _ g]; simp⟩
  obtain ⟨bc2, u2⟩ := ka.baseChange_twist_pow_and_unitary hP1 C hd u1 u' bc1 (-(j : ℤ))
  have csd2 := ka.isUnitaryConjSelfDual_of_attached_polarised hS gl rg1.fd.1 hn u2 r pol att3
  exact ⟨_, (ka.range_weight_supercuspidal_of_baseChange hUp hLS c1 c2 st C hd rg' gd u2 bc2 csd2).1, bc2, att3⟩

end PolarisedDeformation
end
