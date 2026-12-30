import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.ConstantTraceCosets
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.FrobeniusEigenvalueRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArtinLocalParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl resP)
open AutomorphicTensorProduct (und fd)
open TotallyRealModularity (Good sE sI a q)
open TotallyRealModularity.ConstantTraceCosets
open WeilDeligneTheory (ptV Z mv)
open PolarisedDeformation (kp pt)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ModularityOverCMFields.IntegralJLocalFactor

theorem fld (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) (k : Fld) [NumberField k] [IsCMField k] (P : Ideal Zb) (hP : P.IsMaximal) {g : G} {d : ℕ}
    (hgk : g ∈ Gal k) (hg : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k P ^ d) ∈ P) (d0 : 0 < d) (N : Fld)
    (fN : FiniteDimensional ℚ N) : ∃ (F : Fld) (_ : k ≤ F) (_ : NumberField F) (_ : IsCMField F),
      IsFrob F P g ∧ GaloisComparison.qq F P = GaloisComparison.qq k P ^ d ∧ Ine P ⊓ Gal F ≤ Gal N := by
  have := hP
  have cK : IsCMNumberField₃ k := ⟨inferInstance, inferInstance⟩
  have hk := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.1 k cK
  have tk : TR (kp k) := hk.1
  haveI : NumberField (kp k) := { to_finiteDimensional := tk.1 }
  haveI : IsTotallyReal (kp k) := tk.2
  have kk : kp k ≤ k := inf_le_left
  obtain ⟨f, f0, qf⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ kk P
  obtain ⟨N', NN, fN', gN'⟩ := ModularityOverCMFields.M.frobenius_eigenvalue_roots.2.2.2.2 ⊥ (N ⊔ k) (EllipticTateModule.NonDihedralAuxiliaryChoice.fd_sup fN inferInstance) bot_le
  obtain ⟨K, kK, fK, tK, frK, qK, iN⟩ := fa (kp k) P g N' (f * d) hP (Gal_anti kk hgk)
    (by rw [pow_mul, ← qf]; exact hg) fN'
    ⟨kk.trans (le_sup_right.trans NN), fun s _ x hx => gN'.2 s (Gal_bot s) x hx⟩ (by positivity)
  obtain ⟨nF, cF⟩ := (hk.2.2.2.2.2.2 K ⟨fK, tK⟩ kK).1
  have hKF : K ≤ k ⊔ K := le_sup_right
  have gF : g ∈ Gal (k ⊔ K) := mem_Gal_sup.2 ⟨hgk, frK.1⟩
  have q2 : 2 ≤ GaloisComparison.qq K P := by
    haveI : NumberField K := { to_finiteDimensional := fK }
    exact GaloisComparison.two_le_residueCard₄ inferInstance hP
  have qF : GaloisComparison.qq (k ⊔ K) P = GaloisComparison.qq K P := by
    haveI : FiniteDimensional ℚ K := fK
    obtain ⟨j, j0, hj⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ hKF P
    refine le_antisymm (PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem gF (fun x => frK.2 x) (by omega)) ?_
    rw [hj]
    exact Nat.le_self_pow j0.ne' _
  refine ⟨k ⊔ K, le_sup_left, nF, cF, ⟨gF, fun x => ?_⟩, ?_, ?_⟩
  · show _ - x ^ GaloisComparison.qq (k ⊔ K) P ∈ P
    rw [qF]; exact frK.2 x
  · rw [qF, qK, pow_mul, ← qf]
  · intro x hx
    exact Gal_anti (le_sup_left.trans NN) (iN ⟨hx.1, Gal_anti hKF hx.2⟩)

section
variable {k K : Fld} [NumberField k] [NumberField K]

theorem parameter_baseChange (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) {h : k ≤ K} {A : AutomorphicTensorProduct.Isob k} {A' : AutomorphicTensorProduct.Isob K} (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (e : TotallyRealFunctoriality.IsWeilRestriction A A') {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K} (m : w ∈ BaseChangeAndInduction.ov h v) :
    LocalLanglandsCorrespondence.parI (ptV K w) A' = resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (LocalLanglandsCorrespondence.parI (ptV k v) A) := by
  have o := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m
  have sm := TotallyRealFunctoriality.smf I S
  have s1 : SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV K w) A') := fun a ha => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 ha
    exact (sm.2 K π w (uA' π hπ)).1 a ha
  have s2 : SymmetricPowerDeduction.Loc.Small (LocalLanglandsCorrespondence.parI (ptV k v) A) := fun a ha => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 ha
    exact (sm.2 k π v (uA π hπ)).1 a ha
  refine sm.1 _ _ _ s1 (fun a ha => ?_) ((LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ((TotallyRealModularity.QuadraticExtensionCharacter.bcw S T e m).trans (LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_restrict_of_over o _).symm))
  obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
  exact s2 b hb

theorem spherical_and_satake_eq_of_good {W : WeierstrassCurve K} {A : AutomorphicTensorProduct.Isob K} (M : IsIsobaricModular K W A) (v : AutomorphicTensorProduct.Pl K) (g : Good W v) :
    AutomorphicTensorProduct.SphI A v ∧ AutomorphicTensorProduct.satI A v = sE W v := by
  have e : (pt K (ptV K v).P (ptV K v).max).v = v := LocalLanglandsCorrespondence.pg.place_point_of_placePoint v
  have := M.2.2.2 _ (ptV K v).max
  simp only [sI, TotallyRealModularity.pl] at this
  rw [e] at this
  exact this g

theorem wbc (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (T : EllipticTateModule.T.TateModuleGoodReduction) (h : k ≤ K) (W : WeierstrassCurve k) [W.IsElliptic]
    {A : AutomorphicTensorProduct.Isob k} {A' : AutomorphicTensorProduct.Isob K} (M : IsIsobaricModular k W A) (M' : IsIsobaricModular K (W.map (incl h)) A') : AutomorphicTensorProduct.WBC h A A' := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (TotallyRealModularity.gm k W).2, (TotallyRealModularity.gm K (W.map (incl h))).2] with w a b
  rw [(spherical_and_satake_eq_of_good M' w b).2, (spherical_and_satake_eq_of_good M _ a).2]
  exact frobeniusRoots_map_eq_pow B X T h W w a b

theorem generalLinearAtP₂ (mf : IsobaricModularityOverCMFields) (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X2 : TotallyRealFunctoriality.X2) (B : EllipticTateModule.T.MinimalModelComparison) (X : EllipticTateModule.T.TateModuleExistence) (Tg : EllipticTateModule.T.TateModuleGoodReduction)
    (fa : TotallyRealModularity.TotallyRealFieldWithFrobeniusPower) [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (A : AutomorphicTensorProduct.Isob k) (hM : IsIsobaricModular k W A) (v : AutomorphicTensorProduct.Pl k)
    (N : Fld) (fN : FiniteDimensional ℚ N) (hN : ∀ K : Fld, k ≤ K → FiniteDimensional ℚ K → Ine (ptV k v).P ⊓ Gal K ≤ Gal N →
      ∃ a, EllipticTateModule.GoodAt K (W.map (algebraMap k Qb)) (ptV k v).P a) {g : G} {d : ℕ} (hgk : g ∈ Gal k)
    (hg : ∀ x : Zb, g • x - x ^ (GaloisComparison.qq k (ptV k v).P ^ d) ∈ (ptV k v).P) (d0 : 0 < d) :
    ∃ K : Fld, k ≤ K ∧ FiniteDimensional ℚ K ∧ (∀ e ∈ LocalLanglandsCorrespondence.parI (ptV k v) A, e.1.2 = 0) ∧
      SymmetricPowerDeduction.Loc.parameterDim (LocalLanglandsCorrespondence.parI (ptV k v) A) = 2 ∧ ∃ (α β : ℂ) (b : ℤ), α * β = 1 ∧
        α + β = (b : ℂ) / (√((GaloisComparison.qq k (ptV k v).P ^ d : ℕ)) : ℝ) ∧
        (∀ (t : ℂˣ) (n : ℤ), Z (ptV k v) (LocalLanglandsCorrespondence.parI (ptV k v) A) t (g ^ n) = α ^ (-n) + β ^ (-n)) ∧
        ∀ (l : ℕ) [Fact l.Prime] e (ρ : Rep 2 ℤ_[l]), EllipticTateModule.Tate k (W.map (algebraMap k Qb)) e ρ →
          (l : Zb) ∉ (ptV k v).P → Unram K (ptV k v).P ρ ∧ (ρ g).val.trace = b := by
  have hP := (ptV k v).max
  obtain ⟨K, h, _, _, fr, qK, hI⟩ := fld fa k (ptV k v).P hP hgk hg d0 N fN
  have fK : FiniteDimensional ℚ K := inferInstance
  obtain ⟨a₀, ga⟩ := hN K h fK hI
  obtain ⟨A', hA'⟩ := mf K (W.map (incl h))
  let w : AutomorphicTensorProduct.Pl K := (WeilDeligneTheory.ptP K fK (ptV k v).P hP).v
  have hw : (ptV k v).P.under (𝓞 K) = w.asIdeal := rfl
  have hK0 : (W.map (incl h)).Δ ≠ 0 := (W.map (incl h)).isUnit_Δ.ne_zero
  have BK := goodAt_compare_good B (W.map (incl h)) hK0 hP w hw
  rw [map_incl] at BK
  have gd : Good (W.map (incl h)) w := BK.2.2.2 a₀ ga
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h v w := (AutomorphicRepresentationsGL.CM.over_iff h v w hw).2 (ptV k v).ov
  have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have res := (X2 k K h (Or.inr inferInstance) (Or.inr inferInstance) A A' hM.1 hA'.1).1 (wbc B X Tg h W hM hA')
  have ep := parameter_baseChange I S T hM.1 hA'.1 res (LocalLanglandsCorrespondence.CharacterInduction.ovF.1 o)
  have sp := (spherical_and_satake_eq_of_good hA' w gd).1
  have pw : SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV K w) A') := fun a ha => by
    obtain ⟨π, hπ, ha⟩ := Multiset.mem_bind.1 ha
    exact (LocalCoefficients.Det.parOps S π.rk (ptV K w) π.f).2.2.2.2.2.1.1 (sp π hπ) a ha
  have hu : SymmetricPowerDeduction.Loc.Unr (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (LocalLanglandsCorrespondence.parI (ptV k v) A)) := ep ▸ pw
  have hs : SymmetricPowerDeduction.Loc.sat (resP (ptV k v) (ptV K w) (mv (ptV k v) (ptV K w)) (LocalLanglandsCorrespondence.parI (ptV k v) A)) =
      rt ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ)) :=
    (congrArg SymmetricPowerDeduction.Loc.sat ep.symm).trans ((TotallyRealFunctoriality.ArtinLocalParameters₃.satake_eq_satake_localParameter I S A' sp).symm.trans (spherical_and_satake_eq_of_good hA' w gd).2)
  obtain ⟨α, β, s1, s2, s3⟩ := exists_add_mul_roots_eq ((a (W.map (incl h)) w : ℂ) / (√(q w) : ℝ))
  refine ⟨K, h, fK, res_zero ov hu, ?_, α, β, a (W.map (incl h)) w, s2, ?_, ?_, ?_⟩
  · have c := AutomorphicRepresentationsGL.GaloisRepresentationBasics.sat_card hu
    rw [hs, s3] at c
    rw [← WeilDeligneTheory.dim_restrictParameter WeilDeligneTheory.weil ov]
    exact c.symm
  · rw [s1, ← qK, show q w = GaloisComparison.qq K (ptV k v).P from BK.2.1.symm]
  · intro t n
    rw [trace_frobenius_pow_of_unramified_restriction v h w hw _ hu fr t n, hs, s3]
    simp
  · intro l _ e ρ hT hl
    have hTK : EllipticTateModule.Tate K (W.map (algebraMap k Qb)) e ρ := ⟨hT.1, fun g hg => hT.2 g (Gal_anti h hg)⟩
    obtain ⟨un, f⟩ := Tg l K _ e ρ _ _ BK.1 hTK hP (BK.2.2.1 gd) hl
    exact ⟨un, (f g fr).1⟩
end
end ModularityOverCMFields.IntegralJLocalFactor
