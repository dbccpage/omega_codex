import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.BadReduction.TateModuleLine
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.TransportToStatements
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Criterion
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.HalfIntegralExponentCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RankOneForms
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.NonintegralJNoCM
variable {l : ℕ} [Fact l.Prime]

theorem conj_sub_one_sq (Z r : GL (Fin 2) ℤ_[l]) :
    ((Z * r * Z⁻¹).val - 1) ^ 2 = Z.val * ((r.val - 1) ^ 2) * (Z⁻¹).val := by
  have i : (Z⁻¹).val * Z.val = 1 := by rw [← Units.val_mul]; simp
  have j : Z.val * (Z⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have e : (Z * r * Z⁻¹).val - 1 = Z.val * (r.val - 1) * (Z⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, j]
  rw [e, sq, sq]
  calc _ = Z.val * (r.val - 1) * ((Z⁻¹).val * Z.val) * (r.val - 1) * (Z⁻¹).val := by simp only [mul_assoc]
    _ = _ := by rw [i, mul_one]; simp only [mul_assoc]

theorem eq_one_of_unipotent_diagonalisable (X Y r : GL (Fin 2) ℤ_[l]) {a b : ℤ_[l]} (h1 : (X * r * X⁻¹).val 1 0 = 0)
    (h2 : (X * r * X⁻¹).val 0 0 = 1) (h3 : (X * r * X⁻¹).val 1 1 = 1)
    (h4 : (Y * r * Y⁻¹).val = !![a, 0; 0, b]) : r = 1 := by
  have s : ((X * r * X⁻¹).val - 1) ^ 2 = 0 := by
    generalize (X * r * X⁻¹).val = M at *
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3]
  have i : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul]; simp
  have j : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  have t : (r.val - 1) ^ 2 = 0 := by
    rw [conj_sub_one_sq] at s
    have := congrArg (fun A => (X⁻¹).val * A * X.val) s
    simpa [mul_assoc, i, ← mul_assoc (X⁻¹).val X.val] using this
  have u : ((Y * r * Y⁻¹).val - 1) ^ 2 = 0 := by rw [conj_sub_one_sq, t]; simp
  rw [h4] at u
  have a1 : a = 1 := by
    have := congrFun (congrFun u 0) 0
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact sub_eq_zero.1 this
  have b1 : b = 1 := by
    have := congrFun (congrFun u 1) 1
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact sub_eq_zero.1 this
  have e : (Y * r * Y⁻¹) = 1 := Units.ext (by
    rw [h4, a1, b1]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have : r = Y⁻¹ * (Y * r * Y⁻¹) * Y := by group
  rw [this, e]; simp

theorem cyclotomicCharacter_eq_one_of_mem_inertia₂ {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : EllipticTateModule.ez l g = 1 := by
  have h := LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia (l := l) hP hl hg
  refine Units.ext (PadicInt.ext ?_)
  have i : Function.Injective (algebraMap ℚ_[l] (Ql l)) := (algebraMap ℚ_[l] (Ql l)).injective
  apply i
  simpa [eps, EllipticTateModule.ez] using h

theorem ex_l {N : Fld} (fN : FiniteDimensional ℚ N) (C : ℕ) {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ l : ℕ, l.Prime ∧ C < l ∧ EllipticTateModule.SplC l N ∧ (l : Zb) ∉ P := by
  obtain ⟨c, hc⟩ := (EllipticTateModule.sel EllipticTateModule.L.cheb).1 N ∅ fN
  obtain ⟨l₁, p₁, b₁, s₁, -⟩ := hc C
  obtain ⟨l₂, p₂, b₂, s₂, -⟩ := hc l₁
  by_cases h : (l₁ : Zb) ∈ P
  · refine ⟨l₂, p₂, by omega, s₂, fun h' => ?_⟩
    have := CharactersWithLocalConditions.prime_unique hP.ne_top p₁ p₂ h h'
    omega
  · exact ⟨l₁, p₁, b₁, s₁, h⟩

theorem not_dihedral_of_j_not_integral (k : Fld) [NumberField k] (W : WeierstrassCurve k) [W.IsElliptic] (P : Ideal Zb) (hP : P.IsMaximal)
    (hj : ¬ TotallyRealModularity.IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) : ¬ EllipticTateModule.IsDihedralCurve k (W.map (algebraMap k Qb)) := by
  intro hd
  have hO := ModularityOverSubfields.ovr W W.isUnit_Δ.ne_zero
  have cmq : TotallyRealModularity.X.CMCriterionAlgClosure := TotallyRealModularity.X.cmCriterionAlgClosureOfInputs_holds (TotallyRealModularity.X.reductionEndomorphismsOfInputs_holds TotallyRealModularity.X.ker (TotallyRealModularity.X.endOf TotallyRealModularity.X.ker) TotallyRealModularity.X.gal) TotallyRealModularity.X.lif TotallyRealModularity.X.rat
  have cmg : EllipticTateModule.UnitaryHeckeCharacterCM.T.CMGaloisSplitting := EllipticTateModule.UnitaryHeckeCharacterCM.cmGaloisSplitting_of EllipticTateModule.L.pm EllipticTateModule.L.n3 EllipticTateModule.ta EllipticTateModule.L.existenceProperty EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds EllipticTateModule.L.fiveTorsionSplitOrdinary_holds EllipticTateModule.ine EllipticTateModule.L.cheb
  obtain ⟨f, hr, hn⟩ := cmq k _ hO hd
  obtain ⟨C, N, fN, H⟩ := cmg k _ f hO (ModularityOverSubfields.rat hr) hn
  obtain ⟨δ, -, ⟨N', fN', hN'⟩, -, -, hT⟩ := TotallyRealModularity.mulZ k W P hP hj
  obtain ⟨l, lp, hC, hs, hl⟩ := ex_l fN C hP
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨⟨e, ρ, hTa⟩, -⟩ := (EllipticTateModule.L.existenceProperty k _ hO).2.2.2.2 l
  obtain ⟨L, θ, θ', hle, fL, -, -, -, -, ⟨Y, hY⟩, -⟩ := H l e ρ hC hs hTa
  obtain ⟨⟨X, hX⟩, hI⟩ := hT l e ρ hl hTa
  have := fL
  have := fN'
  obtain ⟨g, ⟨gi, gK⟩, hg⟩ := hI (L ⊔ N') (hle.trans le_sup_left) inferInstance
  have gL : g ∈ Gal L := EllipticTateModule.CMCurveGaloisSide.gal_le.2 le_sup_left gK
  have gN : g ∈ Gal N' := EllipticTateModule.CMCurveGaloisSide.gal_le.2 le_sup_right gK
  have gk : g ∈ Gal k := EllipticTateModule.CMCurveGaloisSide.gal_le.2 hle gL
  have gl : g ∈ AutomorphyLiftingStatement.loc k P := ⟨Ine_le_Dec _ gi, gk⟩
  obtain ⟨x1, x2, x3⟩ := hX g gl
  have d1 : δ g = 1 := hN' g ⟨gl, gN⟩
  rw [d1, cyclotomicCharacter_eq_one_of_mem_inertia₂ hP hl gi] at x2
  rw [d1] at x3
  exact hg (eq_one_of_unipotent_diagonalisable X Y (ρ g) x1 (by simpa using x2) (by simpa using x3) (hY g gL))
end ModularityOverCMFields.NonintegralJNoCM
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeilDeligneTheory
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke abI localIdeleEmbedding₂)
open PolarisedDeformation (pt)
noncomputable section
namespace ModularityOverCMFields.NonintegralJNoCM
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

def hm (χ : Hecke k) : Hecke k := χ.mul (Hecke.abs k (-1 / 2))

theorem nrm_w {P : Ideal Zb} {hP : P.IsMaximal} (w : (pt k P hP).W) (hd : deg k P w = -1) :
    abI (localIdeleEmbedding₂ (pt k P hP).v (weilReciprocityMap (pt k P hP) w)) = (SymplecticTransfer.qv (pt k P hP).v)⁻¹ := by
  have a := AutomorphicRepresentationsGL.La.abs_W LocalCoefficients.wlf.rc (pt k P hP) w
  rw [a, AutomorphicRepresentationsGL.Lc.q_eq]
  show ((pt k P hP).q : ℝ) ^ deg k P (w : G) = _
  rw [hd, zpow_neg_one]

theorem nrm_y {P : Ideal Zb} {hP : P.IsMaximal} (w : (pt k P hP).W) (hd : deg k P w = -1) :
    ‖(weilReciprocityMap (pt k P hP) w).val‖ = (SymplecticTransfer.qv (pt k P hP).v)⁻¹ := (AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion _ _).symm.trans (nrm_w w hd)

theorem abs_y (v : AutomorphicTensorProduct.Pl k) (y : (AdelicSymplecticBasics.Fv k v)ˣ) (hy : ‖y.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    (((Hecke.abs k (-1 / 2)).loc v y : ℂˣ) : ℂ) = ((√(SymplecticTransfer.qv v) : ℝ) : ℂ) := by
  have p := SymplecticTransfer.residueCard_pos₃ v
  rw [Hecke.loc_apply]
  show ((abI (localIdeleEmbedding₂ v y) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hy, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (inv_nonneg.2 p.le)]
  congr 1
  rw [Real.inv_rpow p.le, ← Real.rpow_neg p.le, Real.sqrt_eq_rpow]
  norm_num

theorem norm_hm_loc_eq_sqrt {χ : Hecke k} (u : χ.cusp.Unitary) (v : AutomorphicTensorProduct.Pl k) (y : (AdelicSymplecticBasics.Fv k v)ˣ) (hy : ‖y.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    ‖(((hm χ).loc v y : ℂˣ) : ℂ)‖ = √(SymplecticTransfer.qv v) := by
  rw [hm, LocalCoefficients.Lift.mul_loc, Units.val_mul, norm_mul, abs_y v y hy, Hecke.loc_apply, (Hecke.unitary_iff χ).1 u, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem half_twist_loc_val {χ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (un : χ.Unr v) (y : (AdelicSymplecticBasics.Fv k v)ˣ) (hy : ‖y.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    (((hm χ).loc v y : ℂˣ) : ℂ) = ((√(SymplecticTransfer.qv v) : ℝ) : ℂ) * ((χ.loc v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) := by
  rw [hm, LocalCoefficients.Lift.mul_loc, Units.val_mul, abs_y v y hy, LocalCoefficients.Lift.unr_eq un (y := SymplecticTransfer.unif v) (by rw [SymplecticTransfer.norm_unif, hy]), mul_comm]

theorem deg_w {P : Ideal Zb} {hP : P.IsMaximal} {φ : G} (hφ : IsFrob k P φ) :
    φ⁻¹ ∈ (pt k P hP).W ∧ deg k P φ⁻¹ = -1 := by
  have m : φ ∈ (pt k P hP).W := Subgroup.subset_closure hφ
  have : P.IsMaximal := hP
  refine ⟨inv_mem m, (WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil (pt k P hP) m).trans ?_⟩
  show -deg k P φ = -1
  rw [WeilDeligneTheory.deg_frob hφ]

theorem tr_good {χ₁ χ₂ : Hecke k} {ν₁ ν₂ : G → Ql l} {ι : Ql l ≃+* ℂ} (c₁ : IsGaloisCharacterOfHecke ι (hm χ₁) ν₁) (c₂ : IsGaloisCharacterOfHecke ι (hm χ₂) ν₂)
    {Q : Ideal Zb} {hQ : Q.IsMaximal} (hl : (l : Zb) ∉ Q) {a : ℤ}
    (s : AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v) {α β : ℂ}
    (e : AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v = {α, β})
    (t : ((√(EllipticTateModule.normOfPlaceUnder k Q) : ℝ) : ℂ) * (α + β) = a) {φ : G} (hφ : IsFrob k Q φ) :
    ι (ν₁ φ⁻¹) + ι (ν₂ φ⁻¹) = a := by
  have u₁ : χ₁.Unr (pt k Q hQ).v := (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ₁ _)).1 (s (AutomorphicTensorProduct.cf χ₁.cusp one_pos) (by simp))
  have u₂ : χ₂.Unr (pt k Q hQ).v := (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ₂ _)).1 (s (AutomorphicTensorProduct.cf χ₂.cusp one_pos) (by simp))
  have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ₁ u₁
  have s2 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ₂ u₂
  simp only [AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at e
  have e' : AutomorphicTensorProduct.sat (χ₁.cusp.loc (pt k Q hQ).v) + AutomorphicTensorProduct.sat (χ₂.cusp.loc (pt k Q hQ).v) = {α, β} := e
  rw [s1, s2] at e'
  have sm := congrArg Multiset.sum e'
  simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.insert_eq_cons, Multiset.sum_cons] at sm
  obtain ⟨m, hd⟩ := deg_w (hP := hQ) hφ
  have v₁ := c₁.2 Q hQ hl ⟨_, m⟩
  have v₂ := c₂.2 Q hQ hl ⟨_, m⟩
  have q := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP (M := k) Q hQ
  rw [← t]
  show ι (ν₁ φ⁻¹) + ι (ν₂ φ⁻¹) = _
  rw [v₁, v₂]
  refine (congrArg₂ (· + ·) (half_twist_loc_val u₁ _ (nrm_y ⟨_, m⟩ hd)) (half_twist_loc_val u₂ _ (nrm_y ⟨_, m⟩ hd))).trans ?_
  rw [← mul_add, sm]
  exact congrArg (fun r : ℝ => ((√r : ℝ) : ℂ) * (α + β)) q

theorem r_inv {H : Subgroup G} {M : Type} [Group M] {θ : G → M} (h : IsHom H θ) {g : G} (hg : g ∈ H) :
    θ g⁻¹ = (θ g)⁻¹ := by
  have h1 : θ 1 = 1 := by
    have := h 1 H.one_mem 1 H.one_mem
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  have := h g⁻¹ (H.inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem trace_dual_rep (ρ : Rep 2 ℤ_[l]) (g : G) : (gen (EllipticTateModule.du ρ) g).val.trace = ((EllipticTateModule.zO l ((ρ g)⁻¹.val.trace) : Ol l) : Ql l) := by
  simp [gen, EllipticTateModule.du, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.map]

theorem tr_all {V : WeierstrassCurve Qb} (hO : EllipticTateModule.IsEllipticCurveOver k V) {e} {ρ : Rep 2 ℤ_[l]} (t : EllipticTateModule.Tate k V e ρ)
    {χ₁ χ₂ : Hecke k} {ν₁ ν₂ : G → Ql l} {ι : Ql l ≃+* ℂ} (c₁ : IsGaloisCharacterOfHecke ι (hm χ₁) ν₁) (c₂ : IsGaloisCharacterOfHecke ι (hm χ₂) ν₂)
    (hg : ∀ Q hQ a, EllipticTateModule.GoodAt k V Q a →
      AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v ∧ ∃ α β : ℂ,
        AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v = {α, β} ∧
        ((√(EllipticTateModule.normOfPlaceUnder k Q) : ℝ) : ℂ) * (α + β) = a) :
    ∀ g ∈ Gal k, ((EllipticTateModule.zO l ((ρ g).val.trace) : Ol l) : Ql l) = ν₁ g⁻¹ + ν₂ g⁻¹ := by
  obtain ⟨hhom, hrep, -⟩ := ((EllipticTateModule.L.existenceProperty k V hO).2.2.2.2 l).2 e ρ t
  obtain ⟨B, hB⟩ := (EllipticTateModule.L.goodReductionBasics₂ k V hO).1
  have key : ∀ g ∈ Gal k, (gen (EllipticTateModule.du ρ) g).val.trace = ν₁ g + ν₂ g := fun g hg' =>
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob (f := fun g => (gen (EllipticTateModule.du ρ) g).val.trace) (f' := fun g => ν₁ g + ν₂ g) EllipticTateModule.L.cheb inferInstance
      (continuous_id.matrix_trace.comp_continuousOn hrep.2) (c₁.1.2.2.add c₂.1.2.2)
      ⟨insert l B, fun Q hQ o φ hφ => by
        have hl : (l : Zb) ∉ Q := o l (Finset.mem_insert_self _ _) Fact.out
        obtain ⟨a, ga⟩ := hB Q hQ fun p hp => o p (Finset.mem_insert_of_mem hp)
        obtain ⟨s, α, β, e₁, t₁⟩ := hg Q hQ a ga
        have tr := tr_good c₁ c₂ hl s e₁ t₁ hφ
        have ht := ((EllipticTateModule.L.tateModuleGoodReduction₂ l k V e ρ Q a hO t hQ ga hl).2 φ hφ).1
        apply ι.injective
        show ι ((gen (EllipticTateModule.du ρ) φ⁻¹).val.trace) = ι (ν₁ φ⁻¹ + ν₂ φ⁻¹)
        rw [map_add, tr, trace_dual_rep, r_inv hhom hφ.1, inv_inv, ht]
        exact map_intCast (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.jj ι) a⟩ hg'
  intro g hg'
  have := key g⁻¹ (inv_mem hg')
  rwa [trace_dual_rep, r_inv hhom hg', inv_inv] at this
end ModularityOverCMFields.NonintegralJNoCM
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeilDeligneTheory
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke abI localIdeleEmbedding₂)
open PolarisedDeformation (pt)
noncomputable section
namespace ModularityOverCMFields.NonintegralJNoCM
variable {k : Fld} [NumberField k]

theorem trace_eq_conj_diag_add {l : ℕ} [Fact l.Prime] (X r : GL (Fin 2) ℤ_[l]) :
    r.val.trace = (X * r * X⁻¹).val 0 0 + (X * r * X⁻¹).val 1 1 := by
  have i : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul]; simp
  have e : (X * r * X⁻¹).val = X.val * r.val * (X⁻¹).val := rfl
  rw [← Matrix.trace_fin_two, e, Matrix.trace_mul_comm, ← mul_assoc, i, one_mul]

theorem ez_frobenius_mul_self_eq_qq_mul_qq {l : ℕ} [Fact l.Prime] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {ψ : G} (hψ : IsFrob k P ψ) :
    ((EllipticTateModule.zO l ((EllipticTateModule.ez l (ψ * ψ) : ℤ_[l])) : Ol l) : Ql l) = (GaloisComparison.qq k P : Ql l) * (GaloisComparison.qq k P : Ql l) := by
  have h : eps l (ψ * ψ) = eps l ψ * eps l ψ := GaloisComparison.eps_mul l ψ ψ
  rw [LocalLiftingRing.B.eps_frob hP hl hψ] at h
  exact h

theorem fin_ineq {A B : ℂ} {r : ℝ} (h : 1 < r) (a : ‖A‖ = √r) (b : ‖B‖ = √r) (e : (r : ℂ) * r + 1 = A * A + B * B) : False := by
  have n := congrArg norm e
  have t : ‖A * A + B * B‖ ≤ r + r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, a, b, Real.mul_self_sqrt (by linarith)]
  have s : ‖(r : ℂ) * r + 1‖ = r * r + 1 := by
    rw [show (r : ℂ) * r + 1 = ((r * r + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [s] at n
  nlinarith

theorem pure_false {V : WeierstrassCurve Qb} (hO : EllipticTateModule.IsEllipticCurveOver k V) {χ₁ χ₂ : Hecke k} (u₁ : χ₁.cusp.Unitary)
    (u₂ : χ₂.cusp.Unitary) {a₁ a₂} (al₁ : LocalCoefficients.Alg (hm χ₁) a₁) (al₂ : LocalCoefficients.Alg (hm χ₂) a₂)
    (hg : ∀ Q hQ a, EllipticTateModule.GoodAt k V Q a →
      AutomorphicTensorProduct.SphI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v ∧ ∃ α β : ℂ,
        AutomorphicTensorProduct.satI ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) (pt k Q hQ).v = {α, β} ∧
        ((√(EllipticTateModule.normOfPlaceUnder k Q) : ℝ) : ℂ) * (α + β) = a)
    {P : Ideal Zb} (hP : P.IsMaximal) {δ : G → ℤˣ} (hδ : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ h ∈ AutomorphyLiftingStatement.loc k P, δ (g * h) = δ g * δ h)
    (hT : Zz.Tri k V P δ) : False := by
  obtain ⟨l, lp, hl⟩ : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∉ P := by
    by_contra! h
    have := sub_mem (h 3 Nat.prime_three) (h 2 Nat.prime_two)
    norm_num at this
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)
  have : Fact l.Prime := ⟨lp⟩
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨ν₁, r₁⟩ := LocalCoefficients.rChar _ _ al₁ ι
  obtain ⟨ν₂, r₂⟩ := LocalCoefficients.rChar _ _ al₂ ι
  obtain ⟨⟨e, ρ, t⟩, -⟩ := (EllipticTateModule.L.existenceProperty k V hO).2.2.2.2 l
  obtain ⟨X, hX⟩ := hT l e ρ hl t
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsFrob k P ψ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob P hP
  have ml : ψ ∈ AutomorphyLiftingStatement.loc k P := (EllipticTateModule.ine.2.2.2 k k P ψ inferInstance inferInstance hP hψ).1
  have gl : ψ * ψ ∈ AutomorphyLiftingStatement.loc k P := mul_mem ml ml
  have all : ((EllipticTateModule.zO l ((ρ (ψ * ψ)).val.trace) : Ol l) : Ql l) =
      ((ν₁ (ψ * ψ)⁻¹ : Ol l) : Ql l) + ((ν₂ (ψ * ψ)⁻¹ : Ol l) : Ql l) := tr_all hO t r₁.rc r₂.rc hg (ψ * ψ) gl.2
  obtain ⟨-, x2, x3⟩ := hX _ gl
  have d1 : δ (ψ * ψ) = 1 := by rw [hδ _ ml _ ml]; exact Int.units_mul_self _
  rw [d1] at x2 x3
  have tv : (ρ (ψ * ψ)).val.trace = (EllipticTateModule.ez l (ψ * ψ) : ℤ_[l]) + 1 := by
    rw [trace_eq_conj_diag_add X, x2, x3]; simp
  have c1 : ((EllipticTateModule.zO l ((ρ (ψ * ψ)).val.trace) : Ol l) : Ql l) = (GaloisComparison.qq k P : Ql l) * (GaloisComparison.qq k P : Ql l) + 1 := by
    rw [tv, map_add, map_one]
    exact congrArg (· + 1) (ez_frobenius_mul_self_eq_qq_mul_qq hP hl hψ)
  obtain ⟨m, hd⟩ := deg_w (hP := hP) hψ
  have n₁ : ‖ι ((ν₁ ψ⁻¹ : Ol l) : Ql l)‖ = √(SymplecticTransfer.qv (pt k P hP).v) :=
    (congrArg norm (r₁.rc.2 P hP hl ⟨_, m⟩)).trans (norm_hm_loc_eq_sqrt u₁ _ _ (nrm_y (hP := hP) ⟨_, m⟩ hd))
  have n₂ : ‖ι ((ν₂ ψ⁻¹ : Ol l) : Ql l)‖ = √(SymplecticTransfer.qv (pt k P hP).v) :=
    (congrArg norm (r₂.rc.2 P hP hl ⟨_, m⟩)).trans (norm_hm_loc_eq_sqrt u₂ _ _ (nrm_y (hP := hP) ⟨_, m⟩ hd))
  have h₁ : ((ν₁ (ψ⁻¹ * ψ⁻¹) : Ol l) : Ql l) = ((ν₁ ψ⁻¹ : Ol l) : Ql l) * ((ν₁ ψ⁻¹ : Ol l) : Ql l) :=
    r₁.rc.1.1 _ (inv_mem hψ.1) _ (inv_mem hψ.1)
  have h₂ : ((ν₂ (ψ⁻¹ * ψ⁻¹) : Ol l) : Ql l) = ((ν₂ ψ⁻¹ : Ol l) : Ql l) * ((ν₂ ψ⁻¹ : Ol l) : Ql l) :=
    r₂.rc.1.1 _ (inv_mem hψ.1) _ (inv_mem hψ.1)
  rw [c1, mul_inv_rev, h₁, h₂] at all
  have i := congrArg ι all
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_one, map_natCast] at i
  have hq : SymplecticTransfer.qv (pt k P hP).v = ((GaloisComparison.qq k P : ℕ) : ℝ) := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP
  refine fin_ineq (r := ((GaloisComparison.qq k P : ℕ) : ℝ)) (lt_of_lt_of_eq (SymplecticTransfer.one_lt_residueCard₇ _) hq) (n₁.trans (congrArg _ hq))
    (n₂.trans (congrArg _ hq)) ?_
  push_cast
  exact i
end ModularityOverCMFields.NonintegralJNoCM
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField WeilDeligneTheory
open AutomorphicRepresentationsGL (Hecke Cusp)
open PolarisedDeformation (pt)
noncomputable section
namespace ModularityOverCMFields.NonintegralJNoCM
variable {k : Fld} [NumberField k]

theorem algebraic_half_twist (χ : Hecke k) (h : ∀ τ, χ.cusp.inf τ = {1 / 2} ∨ χ.cusp.inf τ = {-1 / 2}) : ∃ a, LocalCoefficients.Alg (hm χ) a := by
  let a : (k →+* ℂ) → Fin 1 → ℤ := fun τ _ => if χ.cusp.inf τ = {1 / 2} then 0 else 1
  refine ⟨_, LocalCoefficients.alg_of_wt (a := a) fun τ => ⟨fun x y _ => by rw [Subsingleton.elim x y], ?_⟩⟩
  have e := DworkFamily.AutomorphicInductionAllRanks.HalfExponentHeckeCharacter.inf_abs χ (-1 / 2) τ
  show (χ.mul (Hecke.abs k (-1 / 2))).cusp.inf τ = _
  rw [e]
  by_cases c : χ.cusp.inf τ = {1 / 2}
  · simp [a, c, AutomorphicRepresentationsGL.rhoB]
    norm_num
  · rcases h τ with h | h
    · exact (c h).elim
    · simp only [a, if_neg c, h]
      simp [AutomorphicRepresentationsGL.rhoB]

theorem inf_ab [IsCMField k] {χ₁ χ₂ : Hecke k}
    (hi : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter ({AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} : AutomorphicTensorProduct.Isob k) φ = {1 / 2, -1 / 2}) :
    (∀ τ, χ₁.cusp.inf τ = {1 / 2} ∨ χ₁.cusp.inf τ = {-1 / 2}) ∧
      ∀ τ, χ₂.cusp.inf τ = {1 / 2} ∨ χ₂.cusp.inf τ = {-1 / 2} := by
  have hb : ∀ τ, χ₁.cusp.inf τ + χ₂.cusp.inf τ = {1 / 2, -1 / 2} := fun τ => by
    have := hi τ
    simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at this
    exact this
  have key : ∀ (χ : Hecke k) τ, (∀ x ∈ χ.cusp.inf τ, x ∈ ({1 / 2, -1 / 2} : Multiset ℂ)) →
      χ.cusp.inf τ = {1 / 2} ∨ χ.cusp.inf τ = {-1 / 2} := fun χ τ h => by
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (TotallyRealModularity.BaseChangeInfinitesimalCharacter.card_inf χ.cusp τ)
    have := h x (by simp [hx])
    rw [hx]
    simpa using this
  refine ⟨fun τ => key χ₁ τ fun x m => ?_, fun τ => key χ₂ τ fun x m => ?_⟩
  · rw [← hb]; exact Multiset.mem_add.2 (.inl m)
  · rw [← hb]; exact Multiset.mem_add.2 (.inr m)

theorem rk1 (c : AutomorphicTensorProduct.CF k) (h : c.rk = 1) : ∃ χ : Hecke k, c = AutomorphicTensorProduct.cf χ.cusp one_pos := by
  obtain ⟨⟨n, π⟩, hn⟩ := c
  obtain rfl : n = 1 := h
  have ex : ∃ c, π.IsChar c := (AutomorphicRepresentationsGL.gl1.2 k π).exists
  have e : π = ex.choose.cusp := Subtype.ext ex.choose_spec
  exact ⟨ex.choose, by simp only [AutomorphicTensorProduct.cf]; rw [← e]⟩

theorem pair {A : AutomorphicTensorProduct.Isob k} (h : ∀ c ∈ A, c.rk = 1) (r : AutomorphicTensorProduct.rank A = 2) :
    ∃ χ₁ χ₂ : Hecke k, A = {AutomorphicTensorProduct.cf χ₁.cusp one_pos, AutomorphicTensorProduct.cf χ₂.cusp one_pos} := by
  have c : Multiset.card A = 2 := by
    have e : A.map AutomorphicTensorProduct.CF.rk = A.map (fun _ => 1) := Multiset.map_congr rfl h
    rw [AutomorphicTensorProduct.rank, e, Multiset.map_const', Multiset.sum_replicate] at r
    simpa using r
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 c
  obtain ⟨χ₁, rfl⟩ := rk1 x (h x (by simp))
  obtain ⟨χ₂, rfl⟩ := rk1 y (h y (by simp))
  exact ⟨χ₁, χ₂, rfl⟩

theorem one_of {A : AutomorphicTensorProduct.Isob k} (h : ¬ ∀ c ∈ A, c.rk = 1) (r : AutomorphicTensorProduct.rank A = 2) : ∃ π : Cusp k (Fin 2), A = {AutomorphicTensorProduct.cf π two_pos} := by
  obtain ⟨c, m, hc⟩ : ∃ c ∈ A, c.rk ≠ 1 := by
    by_contra! g
    exact h g
  obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem m
  have p := c.2
  simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at r
  have c2 : c.rk = 2 := by have : 0 < c.rk := p; omega
  have s0 : (B.map AutomorphicTensorProduct.CF.rk).sum = 0 := by omega
  have b0 : B = 0 := Multiset.eq_zero_of_forall_notMem fun d hd => by
    have := (Multiset.sum_eq_zero_iff.1 s0) _ (Multiset.mem_map_of_mem _ hd)
    have q : 0 < d.rk := d.2
    omega
  subst b0
  obtain ⟨⟨n, π⟩, hn⟩ := c
  obtain rfl : n = 2 := c2
  exact ⟨π, rfl⟩

theorem not_ab [IsCMField k] (W : WeierstrassCurve k) [W.IsElliptic] (P : Ideal Zb) (hP : P.IsMaximal)
    (hj : ¬ TotallyRealModularity.IsJIntegralAt₂ W (TotallyRealModularity.pl k P hP)) : ¬ IsModularByHeckeCharacters k (W.map (algebraMap k Qb)) := by
  rintro ⟨A, hU, h1, r, hi, hg⟩
  obtain ⟨χ₁, χ₂, rfl⟩ := pair h1 r
  obtain ⟨i₁, i₂⟩ := inf_ab hi
  obtain ⟨a₁, al₁⟩ := algebraic_half_twist χ₁ i₁
  obtain ⟨a₂, al₂⟩ := algebraic_half_twist χ₂ i₂
  obtain ⟨δ, hδ, -, -, -, hT⟩ := TotallyRealModularity.mulZ k W P hP hj
  refine pure_false (ModularityOverSubfields.ovr W W.isUnit_Δ.ne_zero) (hU (AutomorphicTensorProduct.cf χ₁.cusp one_pos) (by simp)) (hU (AutomorphicTensorProduct.cf χ₂.cusp one_pos) (by simp)) al₁ al₂ (fun Q hQ a ga => ?_) hP hδ
    fun l _ e ρ hl t => (hT l e ρ hl t).1
  obtain ⟨s, α, β, e, -, t⟩ := hg Q hQ a ga
  exact ⟨s, α, β, e, t⟩

theorem complexParameter_eq_one_or_neg_one [IsCMField k] (π : Cusp k (Fin 2)) (u : π.Unitary) (hi : ∀ φ, π.inf φ = {1 / 2, -1 / 2}) (w) :
    ∀ x ∈ π.parC w, x = (1, 0) ∨ x = (-1, 0) := by
  intro x hx
  have sm := (RankinSelbergTheory.Main.ms k 2 π two_pos u).2 w _ ((((LocalCoefficients.locInf k 2 π).2 w).1 _).2 rfl) x hx
  rcases w with ⟨v, hv⟩
  have hτ : InfinitePlace.mk v.embedding = v := InfinitePlace.mk_embedding v
  have hσ : InfinitePlace.mk (ComplexEmbedding.conjugate v.embedding) = v :=
    (InfinitePlace.mk_conjugate_eq _).trans hτ
  have nr : ¬ v.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hv
  have ne : ComplexEmbedding.conjugate v.embedding ≠ v.embedding := fun c => nr (InfinitePlace.isReal_iff.2 c)
  have A1 : π.inf v.embedding = AutomorphicRepresentationsGL.pz (π.parC ⟨v, hv⟩) := by
    have n1 : ¬ (InfinitePlace.mk v.embedding).IsReal := by rw [hτ]; exact nr
    have e : (⟨InfinitePlace.mk v.embedding, InfinitePlace.not_isReal_iff_isComplex.1 n1⟩ : AutomorphicRepresentationsGL.CP k) = ⟨v, hv⟩ :=
      Subtype.ext hτ
    rw [Cusp.inf, dif_neg n1, if_pos (by rw [hτ]), e]
  have A2 : π.inf (ComplexEmbedding.conjugate v.embedding) = AutomorphicRepresentationsGL.antiholomorphicExponents (π.parC ⟨v, hv⟩) := by
    have n1 : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate v.embedding)).IsReal := by rw [hσ]; exact nr
    have e : (⟨InfinitePlace.mk (ComplexEmbedding.conjugate v.embedding),
        InfinitePlace.not_isReal_iff_isComplex.1 n1⟩ : AutomorphicRepresentationsGL.CP k) = ⟨v, hv⟩ := Subtype.ext hσ
    rw [Cusp.inf, dif_neg n1, if_neg (by rw [hσ]; exact ne), e]
  have m1 : x.2 + (x.1 : ℂ) / 2 ∈ π.inf v.embedding := by
    rw [A1]; exact Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) hx
  have m2 : x.2 - (x.1 : ℂ) / 2 ∈ π.inf (ComplexEmbedding.conjugate v.embedding) := by
    rw [A2]; exact Multiset.mem_map_of_mem (fun a : ℤ × ℂ => a.2 - (a.1 : ℂ) / 2) hx
  rw [hi] at m1 m2
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m1 m2
  obtain ⟨m, s⟩ := x
  simp only at m1 m2 sm
  have bad : ∀ t : ℝ, s = (t : ℂ) → |t| < 1 / 2 := fun t e => by simpa [e] using sm
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
  · have := bad (1 / 2) (by push_cast; linear_combination (m1 + m2) / 2)
    norm_num [abs_of_pos] at this
  · left
    have e1 : s = 0 := by linear_combination (m1 + m2) / 2
    have e2 : (m : ℂ) = 1 := by linear_combination m1 - m2
    have e3 : m = 1 := by exact_mod_cast e2
    rw [e1, e3]
  · right
    have e1 : s = 0 := by linear_combination (m1 + m2) / 2
    have e2 : (m : ℂ) = -1 := by linear_combination m1 - m2
    have e3 : m = -1 := by exact_mod_cast e2
    rw [e1, e3]
  · have := bad (-1 / 2) (by push_cast; linear_combination (m1 + m2) / 2)
    norm_num [abs_of_neg] at this
end ModularityOverCMFields.NonintegralJNoCM
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (Isob cf satI)
noncomputable section
namespace ModularityOverCMFields.NonintegralJNoCM
variable {k : Fld} [NumberField k]

theorem exists_sE_eq_pair_mul_eq_one₂ (W : WeierstrassCurve k) (v : TotallyRealModularity.Pl k) : ∃ α β : ℂ, α * β = 1 ∧
    ((√(TotallyRealModularity.q v) : ℝ) : ℂ) * (α + β) = TotallyRealModularity.a W v ∧ TotallyRealModularity.sE W v = {α, β} := by
  have s0 := TotallyRealModularity.ModularityQuadraticParameters.sqrt_ne (TotallyRealModularity.ModularityStatementComparison.q_pos v)
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (TotallyRealModularity.a W v : ℂ) / ((√(TotallyRealModularity.q v) : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4) two_pos
  have ab : ((c + z) / 2) * ((c - z) / 2) = 1 := by linear_combination -hz / 4
  have tr : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) * ((c + z) / 2 + (c - z) / 2) = TotallyRealModularity.a W v := by
    rw [show (c + z) / 2 + (c - z) / 2 = c by ring, hc]
    field_simp
  exact ⟨_, _, ab, tr, ModularityOverSubfields.satakeParameter_curve_eq_pair W v ab tr⟩

theorem ab_of (W : WeierstrassCurve k) [W.IsElliptic] {A : Isob k} (h : IsIsobaricModular k W A) (hall : ∀ c ∈ A, c.rk = 1) :
    IsModularByHeckeCharacters k (W.map (algebraMap k Qb)) := by
  obtain ⟨hU, r, hi, hg⟩ := h
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hO := ModularityOverSubfields.ovr W hΔ
  refine ⟨A, hU, hall, r, hi, fun P hP a ga => ?_⟩
  have b := EllipticTateModule.br k (algebraMap k Qb) k W (TotallyRealModularity.pl k P hP) P
    (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩) hΔ hP (ModularityOverSubfields.mem_iff_mem_place_asIdeal P hP)
  have gd := b.2.2.2 a ga
  have ea : TotallyRealModularity.a W (TotallyRealModularity.pl k P hP) = a := ((EllipticTateModule.L.goodReductionBasics₂ k _ hO).2 P _ hP (b.2.2.1 gd)).1 a ga
  obtain ⟨s, e⟩ := hg P hP gd
  obtain ⟨α, β, ab, tr, hs⟩ := exists_sE_eq_pair_mul_eq_one₂ W (TotallyRealModularity.pl k P hP)
  refine ⟨s, α, β, e.trans hs, ab, ?_⟩
  rw [b.2.1, ← ea]
  exact tr
end ModularityOverCMFields.NonintegralJNoCM

namespace ModularityOverCMFields.Zz
theorem notAbZ (w0 : WeightZeroOrTowerImplication) : NotAbZ := by
  intro k _ _ W _ A v hj hA
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k v
  have e' : TotallyRealModularity.pl k P hP = v := IsDedekindDomain.HeightOneSpectrum.ext e
  subst e'
  have nd := NonintegralJNoCM.not_dihedral_of_j_not_integral k W P hP hj
  have na := NonintegralJNoCM.not_ab W P hP hj
  refine ⟨nd, na, ?_⟩
  by_cases hall : ∀ c ∈ A, c.rk = 1
  · exact (na (NonintegralJNoCM.ab_of W hA hall)).elim
  obtain ⟨hU, r, hi, hg⟩ := id hA
  obtain ⟨π, rfl⟩ := NonintegralJNoCM.one_of hall r
  refine ⟨π, rfl, ?_⟩
  have u : π.Unitary := hU (cf π two_pos) (by simp)
  have hi' : ∀ φ, π.inf φ = {1 / 2, -1 / 2} := fun φ => by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter, AutomorphicTensorProduct.CF.f, cf] using hi φ
  have hw := NonintegralJNoCM.complexParameter_eq_one_or_neg_one π u hi'
  have key : ∀ᶠ v in cofinite, (AutomorphicTensorProduct.sat (π.loc v)).prod = 1 := by
    filter_upwards [(TotallyRealModularity.gm k W).2] with v g
    obtain ⟨P', hP', e⟩ := WeilDeligneTheory.exists_over k v
    have e' : TotallyRealModularity.pl k P' hP' = v := IsDedekindDomain.HeightOneSpectrum.ext e
    subst e'
    have h := (hg P' hP' g).2
    obtain ⟨α, β, ab, -, hs⟩ := NonintegralJNoCM.exists_sE_eq_pair_mul_eq_one₂ W (TotallyRealModularity.pl k P' hP')
    have t : AutomorphicTensorProduct.sat (π.loc (TotallyRealModularity.pl k P' hP')) = {α, β} := by
      rw [← hs, ← h]
      simp [TotallyRealModularity.sI, satI, AutomorphicTensorProduct.CF.f, cf, TotallyRealModularity.pl]
    rw [t]
    simpa using ab
  refine ⟨u, fun w => ?_, TotallyRealModularity.cc k 2 π two_pos u key⟩
  have := w0 k {cf π two_pos} hU r (key.mono fun v h => by simpa [satI, AutomorphicTensorProduct.CF.f, cf] using h)
    (fun w x hx => hw w x (by simpa [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.CF.f, cf] using hx)) w
  simpa [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.CF.f, cf] using this
end ModularityOverCMFields.Zz
end
end
