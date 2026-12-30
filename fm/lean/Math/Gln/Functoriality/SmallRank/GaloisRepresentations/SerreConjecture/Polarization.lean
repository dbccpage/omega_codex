import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMTypesWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.FrobeniusData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.BiquadraticRestriction
import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.CrystallineWeights
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H.n
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphyLifting.E.HalfExponentFrobenius (half_id half_ne)
open AutomorphyLifting (IsDefiniteUnitaryBaseField IsPolarisedLift)
open AutomorphyLifting.E (Rg IsPlaceCMType InfinityTypeMatchesHodgeTate htx)
open AutomorphyLifting.LiftingInductionStage (stage)
open AutomorphyLifting.E.CMTypeTargetWeight (exists_isPlaceCMType_of_split isPlaceCMType_of_le targetWeight targetWeight_admissible infinityTypeMatchesHodgeTate_of_wt_wtg)
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice
variable {l n : ℕ} [Fact l.Prime]

lemma two_of {K : Fld} [NumberField K] [IsCMField K] {g h : G} (hg : g ∈ Gal (kp K)) (hh : h ∈ Gal (kp K))
    (gn : g ∉ Gal K) (hn : h ∉ Gal K) : g * h ∈ Gal K := by
  have i2 := kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two K
  exact (Subgroup.mul_mem_iff_of_index_two (H := (Gal K).subgroupOf (Gal (kp K))) i2
    (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)

theorem polarized_of_attached_conjSelfDual (gl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] {a : Cusp K (Fin n)} (hn : 0 < n) (cs : IsUnitaryConjSelfDual a)
    {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} (h : IsAttachedHalfExponent a ι (hf n) R) : Pol (kp K) K (eps l) (gen R) := by
  obtain ⟨u, ic, hcc⟩ := cs
  obtain ⟨c₀, hc⟩ := ka.exists_conj
  have m0 : c₀ ∈ Gal (kp K) := PolarisedDeformation.kb.conj_mem hc
  have n0 : c₀ ∉ Gal K := AutomorphyLifting.E.GaloisAscentSplitSquares.conj_not hc
  have KK : Gal K ≤ Gal (kp K) := Gal_anti (kb.maximalReal_eq_maximalReal K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K)
  have nor : ∀ g ∈ Gal (kp K), ∀ x ∈ Gal K, g * x * g⁻¹ ∈ Gal K := fun g hg x hx => by
    by_cases a' : g ∈ Gal K
    · exact mul_mem (mul_mem a' hx) (inv_mem a')
    · refine two_of (mul_mem hg (KK hx)) (inv_mem hg) (fun z => a' ?_) (fun z => a' (by simpa using inv_mem z))
      simpa using mul_mem z (inv_mem hx)
  have hsk : ∀ g, g ∈ Gal K ↔ c₀ * g * c₀⁻¹ ∈ Gal K := fun g => ⟨nor c₀ m0 g, fun hg => by
    have := nor c₀⁻¹ (inv_mem m0) _ hg
    simpa [mul_assoc] using this⟩
  set cc : K ≃+* K := (IsCMField.complexConj K).toRingEquiv
  have hres : ∀ x : K, ((cc x : K) : Qb) = c₀ x := fun x => AutomorphicRepresentationsGL.La.cc_eq hc x
  obtain ⟨rr, -, f⟩ := AutomorphyLifting.E.HalfExponentFrobenius.isAttachedHalfExponent_iff_hasFr.1 h
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l K ι (gen R) (AutomorphyLifting.E.HalfExponentFrobenius.tF a (hf n)) inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rr) f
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
  have key : ∀ g ∈ Gal K, eps l g ^ (n - 1) * (gen R (c₀ * g * c₀⁻¹)).val.trace = (gen R g⁻¹).val.trace := by
    intro g hg
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb inferInstance
      (f := fun g => eps l g ^ (n - 1) * (gen R (c₀ * g * c₀⁻¹)).val.trace) (f' := fun g => (gen R g⁻¹).val.trace)
      (((GaloisComparison.eps_cont l).continuousOn.pow _).mul (continuous_id.matrix_trace.comp_continuousOn
        ((AutomorphicRepresentationsGL.isRep_genericFibre rr).2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
          fun g hg => (hsk g).1 hg)))
      (continuous_id.matrix_trace.comp_continuousOn ((AutomorphicRepresentationsGL.isRep_genericFibre rr).2.comp continuous_inv.continuousOn
        fun g hg => inv_mem hg)) ?_ hg
    refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f fc) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and A4 A5))
      (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_l (l := l))) fun P m H φ hφ => ?_
    obtain ⟨⟨⟨⟨-, f1⟩, ⟨-, f2⟩⟩, ⟨a4, a5⟩⟩, nl⟩ := H
    have := m
    have e4 := key4 _ _ (ka.below_pt hres P m) (a4 (WeilDeligneTheory.smul_max m c₀))
    have e5 := key5 _ (a5 m)
    have es : AutomorphicTensorProduct.sat (a.loc (pt K (c₀ • P) (WeilDeligneTheory.smul_max m c₀)).v) = (AutomorphicTensorProduct.sat (a.loc (pt K P m).v)).map (·⁻¹) := by
      rw [← e4, show a.cj cc = a.dual from hcc, e5]
    have g1 := f1 φ hφ
    have g2 := f2 φ hφ
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom g2 1
    rw [← Matrix.charpoly_map] at g1
    have hi : ((gen R φ⁻¹).val.map ι) * ((gen R φ).val.map ι) = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, ← rr.1.gen _ (inv_mem hφ.1) _ hφ.1, inv_mul_cancel,
        (rr.1.gen).one, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have t1 := ka.tr_pol (AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ g1 hi) 1
    have hw : φ⁻¹ ∈ WeilDeligneTheory.WW K P := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)
    have ep : eps l φ⁻¹ = ((GaloisComparison.qq K P : Ql l))⁻¹ := by
      rw [WeilDeligneTheory.eps_W nl hw, WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, zpow_neg_one]
    have hq : GaloisComparison.qq K (c₀ • P) = GaloisComparison.qq K P := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.qq hsk P
    have q0 : (GaloisComparison.qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
    simp only [AutomorphyLifting.E.HalfExponentFrobenius.tF, m, WeilDeligneTheory.smul_max m c₀, dite_true, hq, es, pow_one] at t1 t2
    have t3 : ι.toRingHom (gen R φ).val.trace = ((gen R φ).val.map ι).trace := by
      rw [AddMonoidHom.map_trace]
      rfl
    apply ι.injective
    show ι (eps l φ⁻¹ ^ (n - 1) * (gen R (c₀ * φ⁻¹ * c₀⁻¹)).val.trace) = ι (gen R φ⁻¹⁻¹).val.trace
    rw [inv_inv, map_mul, map_pow, ep, map_inv₀, map_natCast]
    change _ * ι.toRingHom _ = ι.toRingHom _
    rw [t2, t3, t1]
    simp only [Multiset.map_map, Function.comp_def]
    rw [← Multiset.sum_map_mul_left]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    have e := half_id q0 (n - 1) x
    rw [← e, inv_pow, mul_comm ((_ : ℂ)⁻¹) (_ * (_ : ℂ) ^ (n - 1)), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ q0), mul_one]
  intro s hs sn g hg
  have hh : c₀⁻¹ * s ∈ Gal K := two_of (inv_mem m0) hs (fun z => n0 (by simpa using inv_mem z)) sn
  have e1 : s * g * s⁻¹ = c₀ * ((c₀⁻¹ * s) * g * (c₀⁻¹ * s)⁻¹) * c₀⁻¹ := by group
  have e2 : eps l ((c₀⁻¹ * s) * g * (c₀⁻¹ * s)⁻¹) = eps l g := by
    rw [GaloisComparison.eps_mul, GaloisComparison.eps_mul, mul_comm, ← mul_assoc, ← GaloisComparison.eps_mul, inv_mul_cancel, GaloisComparison.eps_one, one_mul]
  have := key _ (nor _ (KK hh) _ hg)
  rw [e2, ← e1, show ((c₀⁻¹ * s) * g * (c₀⁻¹ * s)⁻¹)⁻¹ = (c₀⁻¹ * s) * g⁻¹ * (c₀⁻¹ * s)⁻¹ by group,
    hu.tr_conj rr.1 hh (inv_mem hg)] at this
  exact this

theorem core (hW : AutomorphyLifting.E.JacobiSumWeightsMetabelianRigidity) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up)
    (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) {K N₀ : Fld} [NumberField K]
    (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin 2)) (r : Rep 2 (Ol l)) (B' : Finset ℕ) (fN₀ : FiniteDimensional ℚ N₀)
    (fK : Fd K) (cπ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (att : IsAttachedHalfExponent π ι (hf 2) r) (lf : IsPolarisedLift K r r) :
    ∃ (K₃ : Fld) (_ : NumberField K₃) (Φ : Set (Ideal Zb)) (π₄ : Cusp K₃ (Fin 2)) (r₃ : Rep 2 (Ol l)), K ≤ K₃ ∧
      IsDefiniteUnitaryBaseField l 4 K₃ ∧ IsPlaceCMType l K₃ Φ ∧ IsUnitaryConjSelfDual π₄ ∧ InfinityTypeMatchesHodgeTate ι π₄ (htx l Φ 2 2 0) ∧ (∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P) ∧
      IsAttachedHalfExponent π₄ ι (hf 2) r₃ ∧ AutomorphyLiftingStatement.Iso (Gal K₃) (red r) (red r₃) ∧ Big K₃ (red r) ∧
      ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B' P → loc K₃ P ≤ Gal N₀ := by
  have lp : l.Prime := Fact.out
  have n0 : 0 < 2 := by norm_num
  have uπ : π.Unitary := cπ.1
  have fdK : FiniteDimensional ℚ K := fK.1.fd
  obtain ⟨K₁, t1, bf1, big1⟩ := stage 4 hB hIm fK lf.rep lf.big
  obtain ⟨B₀, hB₀⟩ := (hLo 2 K π ⊥ n0 fK uπ).2.2.1
  obtain ⟨N₁, f1, hN₁⟩ := hIw 2 K π n0 fK uπ
  have fN : FiniteDimensional ℚ ((N₁ ⊔ cyc (l ^ 2) : Fld) ⊔ N₀ : Fld) :=
    fd_sup (fd_sup f1 (fd_cyc (pow_pos lp.pos 2))) fN₀
  generalize hN : ((N₁ ⊔ cyc (l ^ 2) : Fld) ⊔ N₀ : Fld) = N at fN
  have XN : (N₁ ⊔ cyc (l ^ 2) : Fld) ≤ N := hN ▸ le_sup_left
  have N0N : N₀ ≤ N := hN ▸ le_sup_right
  generalize hBdef : insert l (B₀ ∪ B') = B
  have lB : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P h o => o l (by simp [← hBdef]) lp h
  have oB : ∀ {P : Ideal Zb}, Off B P → Off B₀ P ∧ Off B' P := fun o => off_of (hBdef ▸ o)
  obtain ⟨K₂, t2, f2, tb, -, bg2, -⟩ := hT l 2 K₁ N r B ∅ bf1.fd
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t1))) fN (Finset.disjoint_empty_right _)
  have big2 := bg2 big1
  have t12 : FieldTower₃ K K₂ := t1.trans t2
  have : FiniteDimensional ℚ K₂ := f2.1.fd
  have : FiniteDimensional ℚ N := fN
  have : NumberField K₂ := { to_charZero := inferInstance, to_finiteDimensional := f2.1.fd }
  have irr2 : Irr (Gal K₂) (red r) := Irr.mono big2.1 inf_le_left
  have A₁ := (hAt l 2 K ι π (hf 2) r).2 n0 uπ att
  obtain ⟨π₂, u2, bc2⟩ := A₁.2.2.2.2.2.2 K₂ t12 (TensorProductLifting.irr_gen irr2)
  have att2 : IsAttachedHalfExponent π₂ ι (hf 2) r := (A₁.1 K₂ π₂ (le_of_fieldTower₃ t12)).1 bc2
  have up2 := hUp 2 K K₂ π π₂ fK t12 uπ u2 bc2
  have sph2 : ∀ P : Ideal Zb, Off B P → P.IsMaximal → Sph π₂ P := fun P o m =>
    (up2.2.2.2.2.2.2 P).2.1 (hB₀ P m (oB o).1)
  have rg : Rg π₂ := ⟨by norm_num, f2, up2.2.1 cπ, regularAlgebraic_baseChange_of_tower hUp fK t12 uπ u2 bc2 ra, fun P m => by
    by_cases o : Off B P
    · exact .inr (sph2 P o m)
    · exact .inl (tb P m o).1⟩
  have bf2 : IsDefiniteUnitaryBaseField l 4 K₂ := (hB l 4 K₁ lp).1 K₂ bf1 t2
  let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P ∧ (l : Zb) ∉ P}
  have dv : IsSplitPlaceSetAwayFromEll l K₂ U := ⟨fun _ h => h.1, fun P h => (tb P h.1 h.2.1).1, fun P h => h.2.2,
    ⟨B, fun P h => h.2.1⟩, fun P h g _ => ⟨max_smul h.1 g, by rw [off_smul]; exact h.2.1,
      by rw [nat_smul_mem]; exact h.2.2⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_isPlaceCMType_of_split (l := l) hFl f2 fun P m h => (bf2.ell P m h).1
  obtain ⟨π₃, r₃, c3, w3, at3, iso3, loc3⟩ := hW l 2 K₂ ι π₂ r U (targetWeight Φ ι 2 2) rg
    ((hB l 4 K₂ lp).2.1 2 (by norm_num) bf2)
    (targetWeight_admissible f2 hΦ (by norm_num)) att2 irr2 dv
    (fun P h => ⟨hN₁ K₂ π₂ t12 u2 bc2 P h.1 (((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_left.trans XN))),
      ((tb P h.1 h.2.1).2).trans (Gal_anti (le_sup_right.trans XN))⟩)
    (fun P m h => by
      have := m
      exact WeilDeligneTheory.one_lt_residueCard₁₃ K₂ P)
    (fun P m hU h => sph2 P (by
      by_contra o
      exact hU ⟨m, o, h⟩) m)
  have sm : ∀ P : Ideal Zb, Off B P → (l : Zb) ∉ P := fun P o h => lB P h o
  obtain ⟨N₃, f3, -, hk⟩ := hK 2 K₂ π₃ {P | P.IsMaximal ∧ ¬ Off B P} B f2 c3.1 fun P h => h.2
  obtain ⟨K₃, t3, f3', tb3, -, bg3, -⟩ := hT l 2 K₂ N₃ r B ∅ f2
    (lf.rep.mono (Gal_anti (le_of_fieldTower₃ t12))) f3 (Finset.disjoint_empty_right _)
  have big3 := bg3 big2
  have t13 : FieldTower₃ K K₃ := t12.trans t3
  have : FiniteDimensional ℚ K₃ := f3'.1.fd
  have nK₃ : NumberField K₃ := { to_charZero := inferInstance, to_finiteDimensional := f3'.1.fd }
  have le23 : K₂ ≤ K₃ := le_of_fieldTower₃ t3
  have le13 : K ≤ K₃ := le_of_fieldTower₃ t13
  have isoR : AutomorphyLiftingStatement.Iso (Gal K₃) (red r) (red r₃) := (iso3.mono (Gal_anti le23)).symm
  have A₃ := (hAt l 2 K₂ ι π₃ (hf 2) r₃).2 n0 c3.1 at3
  obtain ⟨π₄, u4, bc4⟩ := A₃.2.2.2.2.2.2 K₃ t3 (TensorProductLifting.irr_gen ((Irr.mono big3.1 inf_le_left).iso isoR))
  have at4 : IsAttachedHalfExponent π₄ ι (hf 2) r₃ := (A₃.1 K₃ π₄ le23).1 bc4
  have up4 := hUp 2 K₂ K₃ π₃ π₄ f2 t3 c3.1 u4 bc4
  have sph4 : ∀ P : Ideal Zb, P.IsMaximal → Sph π₄ P := fun P m => by
    by_cases o : Off B P
    · exact (up4.2.2.2.2.2.2 P).2.1 ((loc3 P m).2 (fun h => h.2.1 o) (sm P o))
    · refine (hk K₃ π₄ t3 u4 bc4 P ⟨m, o⟩ (tb3 P m o).2).1 ((loc3 P m).1 ?_)
      by_cases h : (l : Zb) ∈ P
      · exact .inr h
      · exact .inl ⟨m, o, h⟩
  have bf3 : IsDefiniteUnitaryBaseField l 4 K₃ := (hB l 4 K₂ lp).1 K₃ bf2 t3
  have inf3 : InfinityTypeMatchesHodgeTate ι π₃ (htx l Φ 2 2 0) := infinityTypeMatchesHodgeTate_of_wt_wtg hΦ w3
  refine ⟨K₃, nK₃, Φ, π₄, r₃, le13, bf3, isPlaceCMType_of_le f2 f3' le23 hΦ, up4.2.1 c3,
    fun ψ => (up4.2.2.1 ψ).trans (inf3 ψ), sph4, at4, isoR, big3, fun P m o => ?_⟩
  have oB' : ¬ Off B P := fun z => o (oB z).2
  exact (loc_mono le23).trans (((tb P m oB').2).trans (Gal_anti N0N))
end TotallyRealModularity.H.n
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false

noncomputable section
namespace TotallyRealModularity.H

theorem knF (gl : BaseChangeAndInduction.Glob) (hU : AutomorphyLifting.E.T.UpF) (hW : AutomorphyLifting.E.JacobiSumWeightsMetabelianRigidity) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hB : AutomorphyLifting.T.BfF) (hT : AutomorphyLifting.T.Tow)
    (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up) (hLo : PolarisedDeformation.K.Lo) (hK : PolarisedDeformation.K.Kill) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) : KnF := by
  intro l _ L N₀ _ _ ι ρb B l2 ⟨π₀, r₀, c₀, ra₀, at₀, iso₀⟩ big fN₀
  obtain ⟨B₁, h₁⟩ := at₀.2
  have LL : AutomorphyLifting.IsPolarisedLift L r₀ r₀ := ⟨at₀.1, n.polarized_of_attached_conjSelfDual gl (by norm_num) c₀ at₀, iso₀.symm.trans iso₀,
    ⟨B₁, fun P m o => (h₁ P m o).2.1⟩, AutomorphyLifting.CrystallineTwistWeights.big_iso iso₀ big⟩
  obtain ⟨B₀, hB₀⟩ := hU l 2 L ι π₀ r₀ r₀ (by norm_num) c₀ ra₀ at₀ LL
  obtain ⟨Q, hQ, -⟩ := TotallyRealFunctoriality.v4 L B₀ (.inr inferInstance)
  obtain ⟨fK, LK, lf, -, π, cπ, ra, att, -, -⟩ := hB₀ Q hQ
  obtain ⟨K₃, nK, Φ, π₄, r₃, le, bf, cmt, c, inf, sph, at', iso, big₃, fin⟩ :=
    n.core hW hIw hB hT hAt hUp hLo hK hFl hIm ι π r₀ B fN₀ fK cπ ra att lf
  have i₀ : AutomorphyLiftingStatement.Iso (Gal K₃) ρb (red r₀) := iso₀.mono (Gal_anti (LK.trans le))
  exact ⟨K₃, nK, Φ, 0, π₄, r₃, LK.trans le, PolarisedDeformation.mh1.maximalReal_mono (LK.trans le), bf, cmt, c, inf, sph, at',
    i₀.trans iso, AutomorphyLifting.CrystallineTwistWeights.big_iso i₀.symm big₃, fin⟩
end TotallyRealModularity.H
end
end
