import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ExactBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.SelfDualTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ConjugateSelfDualForm
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularHodgeTateWeights
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularWeightAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.CrystallineLogarithm
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.CentralCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.PrescribedInfinityComponent
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.DescentFromCMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualDeterminant
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
section
open NumberField Polynomial Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.RankOneIntegralWeights
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP pz antiholomorphicExponents rhoB IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly apM)
open AutomorphicTensorProduct (cf)
open BaseChangeAndInduction (isobaricInfinitesimalCharacter)
open TotallyRealModularity.G (hw IsSymmetricWeightPairOfParity)
open TotallyRealModularity.BaseChangeInfinitesimalCharacter (inf_abs card_inf frob_mu split2 sI_pair_eq_of_sat_eq_singleton)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def HasIntegralWeightsAfterTwist (w : ℤ) (π : Cusp K (Fin 1)) : Prop := ∀ τ : K →+* ℂ, ∃ m : ℤ, (π.twAbs (-(w : ℂ) / 2)).inf τ = {-(m : ℂ)}

theorem abs_unif (w : ℤ) (v : AutomorphicTensorProduct.Pl K) :
    (((Hecke.abs K (-(w : ℂ) / 2)).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((w : ℂ) / 2) := by
  rw [Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ (-(w : ℂ) / 2) = _
  have a : Complex.arg ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]
    exact Real.pi_pos.ne
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, Complex.ofReal_inv, Complex.inv_cpow _ _ a, ← Complex.cpow_neg]
  congr 1
  ring

theorem mul_unif (w : ℤ) (χ : Hecke K) (v : AutomorphicTensorProduct.Pl K) :
    (((χ.mul (Hecke.abs K (-(w : ℂ) / 2))).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) =
      ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ ((w : ℂ) / 2) * ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
  rw [LocalCoefficients.Lift.mul_loc, Units.val_mul, abs_unif, mul_comm]

theorem mul_unr (w : ℤ) {χ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (u : χ.Unr v) : (χ.mul (Hecke.abs K (-(w : ℂ) / 2))).Unr v := fun x hx => by
  rw [LocalCoefficients.Lift.mul_loc, u x hx, one_mul, Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem hasIntegralWeightsAfterTwist_of_inf [IsCMField K] {w : ℤ} {π : Cusp K (Fin 1)}
    (h : ∀ τ, ∃ k : ℕ, Even ((k : ℤ) - w) ∧ ∀ x ∈ π.inf τ, x = (k : ℂ) / 2 ∨ x = -(k : ℂ) / 2) : HasIntegralWeightsAfterTwist w π := fun τ => by
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 (card_inf π τ)
  obtain ⟨k, ⟨j, hj⟩, hx⟩ := h τ
  have hk : (k : ℂ) = w + j + j := by
    have : (k : ℤ) = w + j + j := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  rw [inf_abs, hy]
  rcases hx y (by simp [hy]) with rfl | rfl
  · exact ⟨-j, by simp [hk]; ring⟩
  · exact ⟨j + w, by simp [hk]; ring⟩

theorem nuW (w : ℤ) (ι : Ql l ≃+* ℂ) {χ : Hecke K} (h : HasIntegralWeightsAfterTwist w χ.cusp) :
    ∃ (a : (K →+* ℂ) → ℤ) (ν : G → (Ol l)ˣ), LocalCoefficients.IsRChar ι (χ.mul (Hecke.abs K (-(w : ℂ) / 2))) a ν := by
  have eη : χ.cusp.twAbs (-(w : ℂ) / 2) = (χ.mul (Hecke.abs K (-(w : ℂ) / 2))).cusp := by
    rw [Cusp.twAbs_eq, Hecke.cusp_tw]
    exact congrArg Hecke.cusp (Hecke.ext' fun _ => rfl)
  choose a ha using h
  have wt : (χ.mul (Hecke.abs K (-(w : ℂ) / 2))).cusp.Wt fun τ _ => a τ := fun τ => ⟨antitone_const, by
    rw [← eη, ha τ]; simp [rhoB]⟩
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar (l := l) _ _ (LocalCoefficients.alg_of_wt wt) ι
  exact ⟨_, ν, hν⟩

theorem char_at [IsCMField K] (w : ℤ) (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin 1)} (h : HasIntegralWeightsAfterTwist w π) :
    ∃ (ν : G → (Ol l)ˣ) (B : Finset ℕ), TensorProductLifting.IsCh (Gal K) ν ∧ (∀ P hP, Off B P → (l : Zb) ∉ P ∧ (π.loc (pt K P hP).v).Sph) ∧
      ∀ P hP, (l : Zb) ∉ P → (π.loc (pt K P hP).v).Sph → (∀ g ∈ Ine P ⊓ Gal K, ν g = 1) ∧
        ∃ α, AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = {α} ∧ ∀ φ, IsFrob K P φ →
          ι ((ν φ⁻¹ : Ol l) : Ql l) = (GaloisComparison.qq K P : ℂ) ^ ((w : ℂ) / 2) * α := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.gl1.2 K π).exists
  obtain rfl : π = χ.cusp := Subtype.ext hχ
  obtain ⟨a, ν, hν⟩ := nuW w ι h
  obtain ⟨B, hB⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae χ)).and (AutomorphicRepresentationsGL.ae_off l Fact.out)
  refine ⟨ν, B, hν.ch, fun P hP o => ?_, fun P hP hl s => ?_⟩
  · obtain ⟨u, hl⟩ := hB P hP o
    exact ⟨hl, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).2 (u hP)⟩
  have u : χ.Unr (pt K P hP).v := (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).1 s
  refine ⟨fun g hg => Units.ext (Subtype.ext (by simpa using PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hν.rc hP hl (mul_unr w u) hg)), _,
    PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ u, fun φ hφ => ?_⟩
  have q : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = (GaloisComparison.qq K P : ℝ) := by
    have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (w := (pt K P hP).v) (P := P) ⟨hP, rfl⟩
    exact_mod_cast this.symm
  have q' : (GaloisComparison.qq K P : ℂ) = ((SymplecticTransfer.qv (pt K P hP).v : ℝ) : ℂ) := by rw [q]; simp
  rw [q']
  exact (TotallyRealModularity.BaseChangeInfinitesimalCharacter.frob_mu hν.rc hP hl (mul_unr w u) hφ).trans (mul_unif w χ _)

theorem coeff1 (a b : ℂ) : ((X - C a) * (X - C b)).coeff 1 = -(a + b) := by
  have e : (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
    simp only [C_add, C_mul]; ring
  rw [e]
  simp [coeff_X_pow, coeff_C]

theorem hw_pair_eq_mul_X_sub_C (q : ℕ) (w : ℤ) (α β : ℂ) :
    hw q w {α, β} = (X - C ((q : ℂ) ^ ((w : ℂ) / 2) * α)) * (X - C ((q : ℂ) ^ ((w : ℂ) / 2) * β)) := by
  simp [hw, Multiset.insert_eq_cons]

theorem frobH_diagonal_hw {ι : Ql l ≃+* ℂ} {ν₁ ν₂ : G → (Ol l)ˣ} {P : Ideal Zb} {α β : ℂ} {q : ℕ} {w : ℤ}
    (hi : ∀ g ∈ Ine P ⊓ Gal K, ν₁ g = 1 ∧ ν₂ g = 1)
    (hf : ∀ φ, IsFrob K P φ → ι ((ν₁ φ⁻¹ : Ol l) : Ql l) = (q : ℂ) ^ ((w : ℂ) / 2) * α ∧
      ι ((ν₂ φ⁻¹ : Ol l) : Ql l) = (q : ℂ) ^ ((w : ℂ) / 2) * β) :
    UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.dg ![ν₁, ν₂]) (hw q w {α, β}) := by
  refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · obtain ⟨a, b⟩ := hi g hg
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TensorProductLifting.dg, a, b]
  · obtain ⟨a, b⟩ := hf φ hφ
    have e : (gen (TensorProductLifting.dg ![ν₁, ν₂]) φ⁻¹).val = Matrix.diagonal ![((ν₁ φ⁻¹ : Ol l) : Ql l), ((ν₂ φ⁻¹ : Ol l) : Ql l)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gen, TensorProductLifting.dg]
    rw [e, Matrix.charpoly_diagonal, hw_pair_eq_mul_X_sub_C]
    simp [Fin.prod_univ_two, a, b]

theorem hasIntegralWeightsAfterTwist_pair [IsCMField K] {w : ℤ} {π₁ π₂ : Cusp K (Fin 1)}
    (hi : ∀ φ, IsSymmetricWeightPairOfParity w (isobaricInfinitesimalCharacter {cf π₁ one_pos, cf π₂ one_pos} φ)) : HasIntegralWeightsAfterTwist w π₁ ∧ HasIntegralWeightsAfterTwist w π₂ := by
  have key : ∀ φ, ∃ k : ℕ, Even ((k : ℤ) - w) ∧ ∀ x ∈ π₁.inf φ + π₂.inf φ, x = (k : ℂ) / 2 ∨ x = -(k : ℂ) / 2 := fun φ => by
    obtain ⟨k, -, ek, hk⟩ := hi φ
    refine ⟨k, ek, fun x hx => ?_⟩
    have e : isobaricInfinitesimalCharacter {cf π₁ one_pos, cf π₂ one_pos} φ = π₁.inf φ + π₂.inf φ := by
      rw [isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
    rw [← e, hk] at hx
    simp only [apM, Multiset.mem_map, Multiset.mem_range] at hx
    obtain ⟨i, hi', rfl⟩ := hx
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · right; push_cast; ring
    · left; push_cast; ring
  exact ⟨hasIntegralWeightsAfterTwist_of_inf fun τ => (key τ).imp fun k h => ⟨h.1, fun x hx => h.2 x (Multiset.mem_add.2 (.inl hx))⟩,
    hasIntegralWeightsAfterTwist_of_inf fun τ => (key τ).imp fun k h => ⟨h.1, fun x hx => h.2 x (Multiset.mem_add.2 (.inr hx))⟩⟩

theorem twoCharactersRegularWeight_aux : G.TwoCharactersRegularWeight := by
  intro l w _ K _ _ ι A uA rk hi
  rcases split2 rk with h | ⟨π₁, π₂, rfl⟩
  · exact .inl h
  obtain ⟨h₁, h₂⟩ := hasIntegralWeightsAfterTwist_pair hi
  obtain ⟨ν₁, -, c₁, -, d₁⟩ := char_at w ι h₁
  obtain ⟨ν₂, -, c₂, -, d₂⟩ := char_at w ι h₂
  refine .inr ⟨TensorProductLifting.dg ![ν₁, ν₂], TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => ?_, fun g _ => by simp [TensorProductLifting.dg], fun P hP hl s => ?_⟩
  · fin_cases j
    · exact c₁
    · exact c₂
  obtain ⟨i₁, α, a1, a2⟩ := d₁ P hP hl (s (cf π₁ one_pos) (by simp))
  obtain ⟨i₂, β, b1, b2⟩ := d₂ P hP hl (s (cf π₂ one_pos) (by simp))
  rw [sI_pair_eq_of_sat_eq_singleton hP a1 b1]
  exact frobH_diagonal_hw (fun g hg => ⟨i₁ g hg, i₂ g hg⟩) fun φ hφ => ⟨a2 φ hφ, b2 φ hφ⟩

theorem pair_false [IsCMField K] (w : ℤ) (ι : Ql l ≃+* ℂ) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasIntegralWeightsAfterTwist w π₁) (h₂ : HasIntegralWeightsAfterTwist w π₂)
    {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hw (GaloisComparison.qq K P) w (sI {cf π₁ one_pos, cf π₂ one_pos} P hP))) : False := by
  obtain ⟨ν₁, B₁, c₁, o₁, d₁⟩ := char_at w ι h₁
  obtain ⟨ν₂, B₂, c₂, o₂, d₂⟩ := char_at w ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  have t : ∀ g ∈ Gal K, (gen R g).val.trace = ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l) := fun g hg => by
    refine UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => (gen R g).val.trace)
      (f' := fun g => ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l))
      (continuous_id.matrix_trace.comp_continuousOn hR.2) (c₁.2.add c₂.2) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    obtain ⟨l₁, s₁⟩ := o₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨l₂, s₂⟩ := o₂ P hP fun p hp => o p (by simp [hp])
    obtain ⟨-, α, a1, a2⟩ := d₁ P hP l₁ s₁
    obtain ⟨-, β, b1, b2⟩ := d₂ P hP l₂ s₂
    have F := (d₃ P hP (fun p hp => o p (by simp [hp])) hD).2 φ hφ
    rw [sI_pair_eq_of_sat_eq_singleton hP a1 b1, hw_pair_eq_mul_X_sub_C] at F
    apply ι.injective
    have c := congrArg (fun p => p.coeff 1) F
    simp only [Polynomial.coeff_map] at c
    show ι (gen R φ⁻¹).val.trace = ι (((ν₁ φ⁻¹ : Ol l) : Ql l) + ((ν₂ φ⁻¹ : Ol l) : Ql l))
    have c' : ((X - C ((GaloisComparison.qq K P : ℂ) ^ ((w : ℂ) / 2) * α)) * (X - C ((GaloisComparison.qq K P : ℂ) ^ ((w : ℂ) / 2) * β))).coeff 1 =
        -((GaloisComparison.qq K P : ℂ) ^ ((w : ℂ) / 2) * α + (GaloisComparison.qq K P : ℂ) ^ ((w : ℂ) / 2) * β) := by
      exact coeff1 _ _
    rw [c'] at c
    rw [map_add, a2 φ hφ, b2 φ hφ, Matrix.trace_eq_neg_charpoly_coeff, map_neg]
    simpa using congrArg Neg.neg c
  have t2 : ∀ g ∈ Gal K, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have e : (R g).val.trace = (ν₁ g : Ol l) + (ν₂ g : Ol l) := by
      apply FaithfulSMul.algebraMap_injective (Ol l) (Ql l)
      have := t g hg
      simpa [gen, Matrix.trace_fin_two] using this
    have := congrArg (IsLocalRing.residue (Ol l)) e
    simpa [red, Matrix.trace_fin_two] using this
  refine ChebotarevDegreeOne₃.not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · simp [red, hR.1 a ha b hb]
  · simp [c₁.1 a ha b hb]
  · simp [c₂.1 a ha b hb]

theorem cuspidalityRegularWeight_aux : G.CuspidalityRegularWeight := by
  intro l w _ K _ _ ι A R uA rk hi hR irr hf
  rcases split2 rk with h | ⟨π₁, π₂, rfl⟩
  · exact h
  obtain ⟨h₁, h₂⟩ := hasIntegralWeightsAfterTwist_pair hi
  exact (pair_false w ι h₁ h₂ hR irr hf).elim
end TotallyRealModularity.RankOneIntegralWeights
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke rhoB)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual apM)
open AutomorphicTensorProduct (cf WBC und fd cv sat)
open TotallyRealModularity.G (hw IsSymmetricWeightPairOfParity)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.RankOneIntegralWeights
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {K : Fld} [NumberField K]

theorem qq_ne_zero₂ (P : Ideal Zb) (hP : P.IsMaximal) : GaloisComparison.qq K P ≠ 0 := fun h => by
  have q : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = (GaloisComparison.qq K P : ℝ) := by
    have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (w := (pt K P hP).v) (P := P) ⟨hP, rfl⟩
    exact_mod_cast this.symm
  rw [h] at q
  exact (SymplecticTransfer.residueCard_pos₃ (pt K P hP).v).ne' (by simpa using q)

theorem hp_one (π : Cusp K (Fin 2)) (P hP) : AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf 2) P hP = hw (GaloisComparison.qq K P) 1 (sat (π.loc (pt K P hP).v)) := by
  have : AutomorphyLifting.E.hf 2 = (1 : ℤ) := rfl
  simp only [AutomorphyLifting.E.hp, hw, this]

theorem frob_tw {R : Rep 2 (Ol l)} {ν : G → (Ol l)ˣ} {P : Ideal Zb} {q : ℕ} (q0 : q ≠ 0) {w : ℤ} {s : Multiset ℂ} {c : ℂ}
    (c0 : c ≠ 0) (i : ∀ g ∈ Ine P ⊓ Gal K, ν g = 1)
    (hν : ∀ φ, IsFrob K P φ → ι ((ν φ⁻¹ : Ol l) : Ql l) = (q : ℂ) ^ (((1 - w : ℤ) : ℂ) / 2) * c)
    (f : UnramifiedWithFrobeniusCharpoly ι K P R (hw q 1 (s.map (· * c)))) : UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.tw R fun g => (ν g)⁻¹) (hw q w s) := by
  refine ⟨fun g hg => gen_inj (Units.ext ?_), fun φ hφ => ?_⟩
  · have e' : ((((ν g)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = 1 := by simp [i g hg]
    change (gen (TensorProductLifting.tw R fun g => (ν g)⁻¹) g).val = _
    rw [AutomorphicRepresentationsGL.gen_tw, e', one_smul, gen, f.1 g hg]
  · set y : ℂ := (q : ℂ) ^ (((1 - w : ℤ) : ℂ) / 2) with hy
    have qc : (q : ℂ) ≠ 0 := by exact_mod_cast q0
    have y0 : y ≠ 0 := by rw [hy, Ne, Complex.cpow_eq_zero_iff]; exact fun h => qc h.1
    have hz : (q : ℂ) ^ (((1 : ℤ) : ℂ) / 2) = y * (q : ℂ) ^ ((w : ℂ) / 2) := by
      rw [hy, ← Complex.cpow_add _ _ qc]
      congr 1
      push_cast; ring
    have em : ∀ a : (Ol l)ˣ, (((a⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) * ((a : Ol l) : Ql l) = 1 := fun a =>
      congrArg Subtype.val a.inv_mul
    have e' : ι ((((ν φ⁻¹)⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = (y * c)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hν φ hφ, ← map_mul, em, map_one])
    have p1 : ∀ (e : ℤ) (t : Multiset ℂ), hw q e t = AutomorphicRepresentationsGL.polyOf (t.map (((q : ℂ) ^ ((e : ℂ) / 2)) * ·)) := fun e t => by
      simp only [hw, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Function.comp_def]
    have t1 := PolarisedDeformation.ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((f.2 φ hφ).trans (p1 _ _))
    have a := Matrix.charpoly_map (gen (TensorProductLifting.tw R fun g => (ν g)⁻¹) φ⁻¹).val ι.toRingHom
    have t2 := PolarisedDeformation.ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a.symm.trans (AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots _))
    rw [← a, AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots ((gen (TensorProductLifting.tw R fun g => (ν g)⁻¹) φ⁻¹).val.map _), p1]
    refine congrArg _ (AutomorphicRepresentationsGL.psum_inj fun k => ?_)
    rw [← t2, AutomorphicRepresentationsGL.gen_tw, _root_.smul_pow, Matrix.trace_smul, smul_eq_mul, map_mul, t1, map_pow, ← Multiset.sum_map_mul_left]
    simp only [Multiset.map_map, Function.comp_def]
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    rw [← mul_pow, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e', hz]
    congr 1
    field_simp

variable [IsCMField K]
theorem ra_tw {σ : Cusp K (Fin 2)} {χ : Hecke K} {w : ℤ} (pw : ∀ φ, IsSymmetricWeightPairOfParity w (σ.inf φ))
    (hm : ∀ φ, ∃ m : ℤ, Even (m - (w + 1)) ∧ χ.cusp.inf φ = {(m : ℂ) / 2}) : (σ.tw χ).IsRegularAlgebraic := by
  have key : ∀ τ, ∃ a : Fin 2 → ℤ, Antitone a ∧
      (σ.tw χ).inf τ = Finset.univ.val.map fun i => -((a i : ℂ) + rhoB 2 i) := fun τ => by
    obtain ⟨k, k0, ⟨j, hj⟩, hk⟩ := pw τ
    obtain ⟨m, ⟨i, hi⟩, e⟩ := hm τ
    have ck : (k : ℂ) = w + j + j := by
      have : (k : ℤ) = w + j + j := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    have cm : (m : ℂ) = w + 1 + i + i := by
      have : m = w + 1 + i + i := by omega
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
    refine ⟨![j - i - 1, j - i - k], fun a b h => ?_, ?_⟩
    · fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
    rw [PolarisedDeformation.da.inf_tw, hk, e, ← PolarisedDeformation.kb.univ_map_eq k (fun i : Fin 2 => (k : ℂ) * ((i : ℂ) - ((2 : ℕ) - 1) / 2)) fun _ => rfl]
    simp only [PolarisedDeformation.multisetSumset, Multiset.map_singleton, Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
    refine Multiset.map_congr rfl fun x _ => ?_
    fin_cases x <;> simp [rhoB, cm, ck] <;> ring
  choose a a1 a2 using key
  exact ⟨fun τ => a τ, fun τ => ⟨a1 τ, a2 τ⟩⟩

theorem hasIntegralWeightsAfterTwist_heckeChar {χ : Hecke K} {w : ℤ} (hm : ∀ φ, ∃ m : ℤ, Even (m - (w + 1)) ∧ χ.cusp.inf φ = {(m : ℂ) / 2}) :
    HasIntegralWeightsAfterTwist (1 - w) χ.cusp := fun τ => by
  obtain ⟨m, ⟨i, hi⟩, e⟩ := hm τ
  have cm : (m : ℂ) = w + 1 + i + i := by
    have : m = w + 1 + i + i := by omega
    exact_mod_cast congrArg (Int.cast : ℤ → ℂ) this
  refine ⟨-(w + i), ?_⟩
  rw [TotallyRealModularity.BaseChangeInfinitesimalCharacter.inf_abs, e, Multiset.map_singleton]
  congr 1
  push_cast
  rw [cm]
  ring

theorem rep_chi (ga : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (ι : Ql l ≃+* ℂ) (fK : PolarisedDeformation.Fd K) {σ : Cusp K (Fin 2)} {w : ℤ} (us : σ.Unitary)
    (pw : ∀ φ, IsSymmetricWeightPairOfParity w (σ.inf φ)) {χ : Hecke K} (uχ : χ.cusp.Unitary)
    (hm : ∀ φ, ∃ m : ℤ, Even (m - (w + 1)) ∧ χ.cusp.inf φ = {(m : ℂ) / 2}) (cs : (σ.tw χ).Unitary → IsUnitaryConjSelfDual (σ.tw χ)) :
    ∃ r : Rep 2 (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent σ ι w r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) ∧ ∀ P hP, (l : Zb) ∉ P →
      χ.Unr (pt K P hP).v → (σ.loc (pt K P hP).v).Sph → UnramifiedWithFrobeniusCharpoly ι K P r (AutomorphyLifting.E.hp σ w P hP) := by
  have uh : BaseChangeAndInduction.UH χ := χ.unitary_iff.1 uχ
  obtain ⟨⟨R, aR, sR⟩, cm⟩ := ga l 2 K ι (σ.tw χ) two_pos fK (cs (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary σ χ uh us)) (ra_tw pw hm)
  obtain ⟨ν, -, cν, -, dν⟩ := char_at (1 - w) ι (hasIntegralWeightsAfterTwist_heckeChar hm)
  have key : ∀ P hP, (l : Zb) ∉ P → χ.Unr (pt K P hP).v → (σ.loc (pt K P hP).v).Sph →
      UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.tw R fun g => (ν g)⁻¹) (AutomorphyLifting.E.hp σ w P hP) := fun P hP nl ur s => by
    have s' := SolubleTowers.S1.sph_tw χ ur s
    have f := ((cm R aR sR).2 P hP nl).1 ⟨hP, s'⟩
    rw [hp_one, BaseChangeAndInduction.SupportCharacterSeparation.sat_tw ConjugateSelfDualTwist.gl σ two_pos χ s s'] at f
    obtain ⟨i, α, a1, a2⟩ := dν P hP nl ((LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).2 ur)
    obtain rfl : α = (χ.loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂˣ) :=
      Multiset.singleton_inj.1 (a1.symm.trans (PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ ur))
    exact frob_tw (qq_ne_zero₂ P hP) (Units.ne_zero _) i a2 f
  refine ⟨_, ⟨AutomorphicRepresentationsGL.rep_tw aR.1 (WeilDeligneTheory.A.isWeilCharacter_inv cν), ?_⟩, HilbertGaloisRepresentation.HilbertFormLemmas.semi_tw _ sR, key⟩
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance ((LocalCoefficients.BaseChangeRankOne.unr_ae χ).and (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae σ))
  refine ⟨insert l B, fun P hP o => ?_⟩
  have a := hB P hP (fun p hp => o p (Finset.mem_insert_of_mem hp)) hP
  exact ⟨⟨hP, a.2⟩, key P hP (o l (Finset.mem_insert_self _ _) Fact.out) a.1 a.2⟩
end TotallyRealModularity.RankOneIntegralWeights
end
end
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual apM)
open AutomorphicTensorProduct (cf WBC und fd cv sat)
open TotallyRealModularity.G (hw IsSymmetricWeightPairOfParity)
noncomputable section
namespace TotallyRealModularity.RankOneIntegralWeights
open TotallyRealModularity.ConjugateSelfDualTwist
variable {l : ℕ} [Fact l.Prime]
theorem exists_galoisRep_overCM_regularWeight (ga : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (cd : G.CentralCharacterAtInfinity) (cx : G.ExistsUnitaryTwistingCharacter) (ib : G.InfinitesimalCharWeakBaseChange) (bc : G.BcU) (tw : G.TwoCharactersRegularWeight) (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne)
    (w : ℤ) (F : Fld) [NumberField F] [IsTotallyReal F] (d : HilbertGaloisRepresentation.A.CMQuaternionData) (π : Cusp F (Fin 2)) (ι : Ql l ≃+* ℂ) (hF : F ≤ d.F)
    (uπ : π.Unitary) (pw : ∀ τ, IsSymmetricWeightPairOfParity w (π.inf τ)) : ∃ r : Rep 2 (Ol l), IsRep (Gal d.K) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧
      ∀ P (hP : P.IsMaximal), (l : Zb) ∉ P → Dec P ⊓ Gal F ≤ Gal d.K → Sph π P → UnramifiedWithFrobeniusCharpoly ι d.K P r (AutomorphyLifting.E.hp π w P hP) := by
  have h : F ≤ d.K := hF.trans d.le
  obtain ⟨A, uA, rk, W, ex⟩ := bc F d.K h π uπ
  obtain ⟨ω, hω, ω1⟩ := cd w F π uπ pw
  have qq : ∀ P hP, loc F P ≤ Gal d.K → Sph π P → hw (GaloisComparison.qq d.K P) w (sI A P hP) = AutomorphyLifting.E.hp π w P hP := fun P hP hD s => by
    have q : GaloisComparison.qq d.K P = GaloisComparison.qq F P := (UnitarySimilitudeShimura.FromSplitPrimes.frob_iff h hP hD).1
    rw [(ex P hP s hD).2, q]
    rfl
  have iA : ∀ φ, IsSymmetricWeightPairOfParity w (BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ) := fun φ => by
    rw [ib F d.K h {cf π two_pos} A (.inl inferInstance) (.inr inferInstance) (by simpa [AutomorphicTensorProduct.Unit] using uπ) uA W φ]
    simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using pw _
  rcases tw l w d.K ι A uA rk iA with ⟨σ, rfl⟩ | ⟨r, ir, dg, fr⟩
  swap
  · refine ⟨r, ir, semisimple_of_offDiag_eq_zero fun g hg => ?_, fun P hP nl hD s => qq P hP hD s ▸ fr P hP nl (ex P hP s hD).1⟩
    simp [gen, dg g hg]
  have us : σ.Unitary := by simpa [AutomorphicTensorProduct.Unit] using uA
  have aσ : ∀ φ, IsSymmetricWeightPairOfParity w (σ.inf φ) := fun φ => by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter] using iA φ
  have loc1 : ∀ P hP, loc F P ≤ Gal d.K → ∃ r : Rep 2 (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent σ ι w r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal d.K) (gen r) ∧
      ((l : Zb) ∉ P → Sph π P → UnramifiedWithFrobeniusCharpoly ι d.K P r (AutomorphyLifting.E.hp π w P hP)) := fun P hP hD => by
    obtain ⟨χ, uχ, hm, e, ur⟩ := cx (w + 1) F d.K h ω P hP ω1 hD
    obtain ⟨r, a, s, f⟩ := rep_chi ga ι (fd_of d) us aσ uχ hm fun t => conjugateSelfDual_twist smo h hω W t e
    refine ⟨r, a, s, fun nl sp => ?_⟩
    have := f P hP nl ur ((ex P hP sp hD).1 _ (Multiset.mem_singleton_self _))
    rw [← qq P hP hD sp]
    simpa only [AutomorphyLifting.E.hp, hw, sI, AutomorphicTensorProduct.satI, Multiset.singleton_bind] using this
  by_cases e : ∃ P : Ideal Zb, P.IsMaximal ∧ loc F P ≤ Gal d.K
  · obtain ⟨P₀, hP₀, hD₀⟩ := e
    obtain ⟨r, a, s, -⟩ := loc1 P₀ hP₀ hD₀
    refine ⟨r, a.1, s, fun P hP nl hD sp => ?_⟩
    obtain ⟨r', a', s', f⟩ := loc1 P hP hD
    exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le le_rfl hP inf_le_right (AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev PolarisedDeformation.ka.cheb 2 l d.K ι _ _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre a'.1)
      (AutomorphicRepresentationsGL.isRep_genericFibre a.1) s' s (AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a').2.2 (AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 a).2.2) (f nl sp)
  · exact ⟨fun _ => 1, ⟨fun _ _ _ _ => (mul_one _).symm, continuousOn_const⟩, semisimple_of_offDiag_eq_zero fun g _ => by simp [gen],
      fun P hP _ hD _ => (e ⟨P, hP, hD⟩).elim⟩
end TotallyRealModularity.RankOneIntegralWeights
namespace TotallyRealModularity.G
open TotallyRealModularity.ConjugateSelfDualTwist TotallyRealModularity.RankOneIntegralWeights
theorem twoCharactersRegularWeight_holds : TwoCharactersRegularWeight := RankOneIntegralWeights.twoCharactersRegularWeight_aux
theorem cuspidalityRegularWeight_holds : CuspidalityRegularWeight := RankOneIntegralWeights.cuspidalityRegularWeight_aux
open HilbertGaloisRepresentation in
theorem galWOf : GalWOf := by
  intro ga cd cx ib bc tw smo pg fk w F _ _ π l _ ι uπ pw
  have hl : l.Prime := Fact.out
  let I := {B : Finset ℕ // ∀ p ∈ B, p.Prime}
  choose d hFd hGd hfd _ hS using fun i : I => fk F l i.1 hl i.2
  choose r ir ss fr using fun i => exists_galoisRep_overCM_regularWeight ga cd cx ib bc tw smo w F (d i) π ι (hFd i) uπ pw
  let D : Set G := {φ | ∃ P, ∃ hP : P.IsMaximal, (l : Zb) ∉ P ∧ (π.loc (PolarisedDeformation.pt F P hP).v).Sph ∧ IsFrob F P φ}
  obtain ⟨B₀, hB₀, hlB, hbad⟩ := bad_primes π l hl
  have dense : (Gal F : Set G) ⊆ closure (Subgroup.closure D : Set G) := fun g hg => by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    obtain ⟨P, hP, M, hoff, -, -, φ, hφt, hφ, -⟩ := cheb_near F le_rfl hg ht B₀ hB₀
    exact ⟨φ, hφt, Subgroup.subset_closure ⟨P, hP, hoff l hlB, hbad P hP hoff, hφ⟩⟩
  have fin : ∀ s : Finset G, (s : Set G) ⊆ D → ∃ i, (s : Set G) ⊆ Gal (d i).K := fun s hs => by
    have h : ∀ φ : s, ∃ p : ℕ, p.Prime ∧ ∃ P, ∃ _ : P.IsMaximal, (p : Zb) ∈ P ∧ IsFrob F P (φ : G) := fun φ => by
      obtain ⟨P, hP, -, -, h⟩ := hs φ.2
      obtain ⟨p, h1, h2⟩ := CharactersWithLocalConditions.exists_prime_under P
      exact ⟨p, h1, P, hP, h2, h⟩
    choose f f1 f2 using h
    refine ⟨⟨Finset.univ.image f, fun p hp => ?_⟩, fun φ hφ => ?_⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp; exact f1 x
    · obtain ⟨P, hP, h1, h2⟩ := f2 ⟨φ, hφ⟩
      exact hS _ P hP ⟨f ⟨φ, hφ⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), h1⟩ ⟨frob_Dec h2, h2.1⟩
  have tr : ∀ i j, ∀ g ∈ Gal (d i).K ⊓ Gal (d j).K, (r i g).val.trace = (r j g).val.trace := by
    intro i j g ⟨gi, gj⟩
    apply UnitarySimilitudeShimura.FromSplitPrimes.trace_eq_of_map_trace_eq
    by_contra ne
    have c1 : ContinuousOn (fun g => (gen (r i) g).val.trace) (Gal (d i).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir i).2
    have c2 : ContinuousOn (fun g => (gen (r j) g).val.trace) (Gal (d j).K) :=
      continuous_id.matrix_trace.comp_continuousOn (ir j).2
    have t := ((c1 g gi).continuousAt ((isOpen_Gal _).mem_nhds gi)).ne_iff_eventually_ne
      ((c2 g gj).continuousAt ((isOpen_Gal _).mem_nhds gj)) |>.1 ne
    have t' := (continuous_inv.tendsto g⁻¹).eventually (by simpa using t)
    have hFi : F ≤ (d i).K := (hGd i).1
    obtain ⟨P, hP, M, hoff, hle, hI, φ, hφt, hφ, hφg⟩ := cheb_near ((d i).K ⊔ (d j).K)
      (hFi.trans le_sup_left) (inv_mem (Gal_anti hFi gi)) t' B₀ hB₀
    have key : ∀ m, g ∈ Gal (d m).K → (d m).K ≤ M → Dec P ⊓ Gal F ≤ Gal (d m).K ∧ IsFrob (d m).K P φ := fun m gm hm => by
      have e := Gal_anti hm hφg
      rw [inv_inv] at e
      have a : φ ∈ Gal (d m).K := by simpa using mul_mem (inv_mem gm) e
      have s := dec_le (hGd m).1 hφ a (hI.trans (Gal_anti hm))
      exact ⟨s, ((UnitarySimilitudeShimura.FromSplitPrimes.frob_iff (hGd m).1 hP s).2 φ).2 hφ⟩
    obtain ⟨s1, p1⟩ := key i gi (le_sup_left.trans hle)
    obtain ⟨s2, p2⟩ := key j gj (le_sup_right.trans hle)
    have f1 := fr i P hP (hoff l hlB) s1 ⟨hP, hbad P hP hoff⟩
    have f2 := fr j P hP (hoff l hlB) s2 ⟨hP, hbad P hP hoff⟩
    have e := Polynomial.map_injective _ ι.toRingHom.injective ((f1.2 φ p1).trans (f2.2 φ p2).symm)
    apply hφt
    simp only [Matrix.trace_eq_neg_charpoly_nextCoeff, e]
  obtain ⟨R, iR, sR, hR⟩ := pg l 2 F I (fun i => (d i).K) r D (fun i => ⟨hfd i, hGd i, ir i, ss i⟩)
    (fun φ ⟨_, _, _, _, h⟩ => h.1) dense fin tr
  refine ⟨R, iR, sR, fun P hP hlP hs => ?_⟩
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  let i : I := ⟨{p}, by simpa using hp⟩
  have sp := hS i P hP ⟨p, by simp [i], hpP⟩
  exact UnitarySimilitudeShimura.FromSplitPrimes.frobeniusPolynomial_of_iso_of_decomposition_le (hGd i).1 hP sp (iso_symm (hR i)) (fr i P hP hlP sp hs)
end TotallyRealModularity.G
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.RegularWeightMatrixLemmas
section mat
variable {K : Type} [Field K]

theorem J_entries (J : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1) :
    J 1 1 = - J 0 0 ∧ J 0 0 ^ 2 + J 0 1 * J 1 0 = -1 := by
  have a := fun i j => congrFun (congrFun h i) j
  have a0 := a 0 0; have a1 := a 0 1; have a2 := a 1 0; have a3 := a 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 a2 a3
  have e : J 0 0 + J 1 1 = 0 := by
    by_contra n
    have q : J 0 1 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * J 0 1 = 0 by linear_combination a1)).resolve_left n
    have s : J 1 0 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * J 1 0 = 0 by linear_combination a2)).resolve_left n
    have d : J 0 0 - J 1 1 = 0 := (mul_eq_zero.1 (show (J 0 0 + J 1 1) * (J 0 0 - J 1 1) = 0 by
      linear_combination a0 - a3)).resolve_left n
    refine hs (J 0 0) (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [q, s, (sub_eq_zero.1 d).symm]
  exact ⟨by linear_combination e, by linear_combination a0⟩

theorem disc_comm (two : (2 : K) ≠ 0) (J A : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1)
    (hc : J * A = A * J) : A.trace ^ 2 ≠ 4 * A.det ∨ ∃ c : K, A = c • 1 := by
  obtain ⟨e, hJ⟩ := J_entries J h hs
  by_cases hD : A.trace ^ 2 = 4 * A.det
  swap
  · exact .inl hD
  refine .inr ⟨A 0 0, ?_⟩
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hD
  have k := fun i j => congrFun (congrFun hc i) j
  have k0 := k 0 0; have k1 := k 0 1; have k2 := k 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, e] at k0 k1 k2
  generalize J 0 0 = p at *
  generalize J 0 1 = q at *
  generalize J 1 0 = s at *
  generalize hx : A 0 0 - A 1 1 = x
  have hD' : x ^ 2 + 4 * A 0 1 * A 1 0 = 0 := by rw [← hx]; linear_combination hD
  have h1 : 2 * p * A 0 1 = q * x := by rw [← hx]; linear_combination k1
  have h2 : s * x - 2 * p * A 1 0 = 0 := by rw [← hx]; linear_combination k2
  have x4 : 4 * x ^ 2 = 0 := by
    linear_combination 4 * x ^ 2 * hJ - 4 * p ^ 2 * hD' + 8 * p * A 1 0 * h1 - 4 * q * x * h2
  have four : (4 : K) ≠ 0 := fun z => two (by
    have : (2 : K) * 2 = 0 := by linear_combination z
    exact mul_self_eq_zero.1 this)
  have x0 : x = 0 := by simpa [four] using x4
  subst x0
  have h1' : p * A 0 1 = 0 := by
    have : 2 * (p * A 0 1) = 0 := by linear_combination h1
    simpa [two] using this
  have h2' : p * A 1 0 = 0 := by
    have : 2 * (p * A 1 0) = 0 := by linear_combination -h2
    simpa [two] using this
  have hbc : A 0 1 * A 1 0 = 0 := by
    have : 4 * (A 0 1 * A 1 0) = 0 := by linear_combination hD'
    simpa [four] using this
  have b0 : A 0 1 = 0 := by
    have : A 0 1 ^ 2 = 0 := by
      linear_combination A 0 1 ^ 2 * hJ - p * A 0 1 * h1' + A 0 1 * q * k0 - q ^ 2 * hbc
    simpa using this
  have c0 : A 1 0 = 0 := by
    have : A 1 0 ^ 2 = 0 := by
      linear_combination A 1 0 ^ 2 * hJ - p * A 1 0 * h2' - A 1 0 * s * k0 - s ^ 2 * hbc
    simpa using this
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [b0, c0, (sub_eq_zero.1 hx)]

theorem disc_anti (two : (2 : K) ≠ 0) (J A : Matrix (Fin 2) (Fin 2) K) (h : J * J = -1) (hs : ∀ c : K, J ≠ c • 1)
    (hc : J * A = -(A * J)) (hd : A.det ≠ 0) : A.trace ^ 2 ≠ 4 * A.det := by
  obtain ⟨e, hJ⟩ := J_entries J h hs
  have k := fun i j => congrFun (congrFun hc i) j
  have k0 := k 0 0; have k1 := k 0 1; have k2 := k 1 0; have k3 := k 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, e] at k0 k1 k2 k3
  rw [Matrix.trace_fin_two]
  have t1 : J 0 1 * (A 0 0 + A 1 1) = 0 := by linear_combination k1
  have t2 : J 1 0 * (A 0 0 + A 1 1) = 0 := by linear_combination k2
  have t3 : 2 * (J 0 0 * (A 0 0 + A 1 1)) = 0 := by linear_combination k0 - k3
  have t3' : J 0 0 * (A 0 0 + A 1 1) = 0 := by simpa [two] using t3
  have t : A 0 0 + A 1 1 = 0 := by
    linear_combination (A 0 0 + A 1 1) * hJ - J 0 0 * t3' - J 1 0 * t1
  rw [t]
  intro z
  have four : (4 : K) ≠ 0 := fun z => two (by
    have : (2 : K) * 2 = 0 := by linear_combination z
    exact mul_self_eq_zero.1 this)
  exact mul_ne_zero four hd (by linear_combination -z)

theorem exists_commute_det_eq [Fintype K] (hl : Fintype.card K % 2 = 1) (two : (2 : K) ≠ 0) (a : GL (Fin 2) K)
    (h : a.val.trace ^ 2 ≠ 4 * a.val.det ∨ ∃ c : K, a.val = c • 1) (d : Kˣ) :
    ∃ X : GL (Fin 2) K, X.val.det = d ∧ X * a = a * X := by
  rcases h with h | ⟨c, hc⟩
  · have hc : a.val.det - (a.val.trace / 2) ^ 2 ≠ 0 := fun z => h (by
      field_simp at z
      linear_combination -z)
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
      (f := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
      (g := Polynomial.C (a.val.det - (a.val.trace / 2) ^ 2) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
        Polynomial.C (-(d : K)))
      (Polynomial.degree_quadratic one_ne_zero) (Polynomial.degree_quadratic hc) hl
    simp at hxy
    have e : ((x - a.val.trace / 2 * y) • 1 + y • a.val).det = d := by
      rw [Matrix.trace_fin_two, Matrix.det_fin_two] at hxy
      rw [Matrix.det_fin_two, Matrix.trace_fin_two]
      simp
      field_simp at hxy ⊢
      linear_combination hxy
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (e ▸ d.ne_zero), e, Units.ext ?_⟩
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, add_mul, mul_add]
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : K), 0; 0, 1] (by simp [Matrix.det_fin_two_of]),
      by simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of], Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, hc]
    simp
end mat

variable {l : ℕ} [Fact l.Prime] {F : Fld} {e : ℕ → Fin 2 → Pt E₁} {ρ : Rep 2 ℤ_[l]}

theorem exJ (l2 : 2 < l) (t : Tate F E₁ e ρ) : ∃ J : Matrix (Fin 2) (Fin 2) (ZMod l), J * J = -1 ∧
    (∀ c : ZMod l, J ≠ c • 1) ∧ ∀ g ∈ Gal F, (g ii = ii → J * (md ρ g).val = (md ρ g).val * J) ∧
      (g ii = -ii → J * (md ρ g).val = -((md ρ g).val * J)) := by
  obtain ⟨f, hf⟩ := ex_f EllipticTateModule.L.pm
  obtain ⟨hex, hid, hcomp, hsc, -⟩ := (ta l _).2 e t.1
  obtain ⟨M, hM, -⟩ := hex f
  let φ := (PadicInt.toZMod (p := l)).mapMatrix (m := Fin 2)
  have zero : ∀ A, EllipticTateModule.Mx l e (0 : Pt E₁ →+ Pt E₁) A → A = 0 := fun A hA => by
    have : A + A = A := (hex 0).unique (by convert (hcomp 0 0 A A hA hA).2 using 1; funext x; simp) hA
    simpa using this
  have sum : ∀ (u v : Pt E₁ →+ Pt E₁) A B, EllipticTateModule.Mx l e u A → EllipticTateModule.Mx l e v B → (∀ Q, u Q + v Q = 0) → A + B = 0 :=
    fun u v A B hA hB h => zero _ (by convert (hcomp u v A B hA hB).2 using 1; funext Q; simp [h])
  have sq : M * M + 1 = 0 := sum (f.comp f) (AddMonoidHom.id _) _ _ (hcomp f f M M hM hM).1 hid fun Q => by
    simp [f_sq hf]
  have c1 : ∀ g ∈ Gal F, g ii = ii → M * (ρ g).val = (ρ g).val * M := fun g hg hi =>
    (hex (f.comp (ga EllipticTateModule.L.pm g))).unique (hcomp f (ga _ g) M _ hM (t.2 g hg)).1 (by
      have := (hcomp (ga EllipticTateModule.L.pm g) f _ M (t.2 g hg) hM).1
      convert this using 2; funext Q; exact (comm_p hf g hi Q).symm)
  have c2 : ∀ g ∈ Gal F, g ii = -ii → M * (ρ g).val + (ρ g).val * M = 0 := fun g hg hi =>
    sum (f.comp (ga EllipticTateModule.L.pm g)) ((ga EllipticTateModule.L.pm g).comp f) _ _ (hcomp f (ga _ g) M _ hM (t.2 g hg)).1
      (hcomp (ga EllipticTateModule.L.pm g) f _ M (t.2 g hg) hM).1 fun Q => by
        show f (act E₁ g Q) + act E₁ g (f Q) = 0
        rw [comm_m hf g hi Q]; simp
  have c3 : ∀ c : ZMod l, φ M ≠ c • 1 := fun c e' => TotallyRealModularity.SmoothingRotationAverages.complexMultiplication_not_scalar_on_torsion hf t.1 l2 c.val ((hsc f M 1 c.val hM).2 fun i j => by
    rw [pow_one, dvd_iff]
    have := congrFun (congrFun e' i) j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Matrix.sub_apply, map_sub, this]
    fin_cases i <;> fin_cases j <;> simp)
  have mdv : ∀ g, (md ρ g).val = φ (ρ g).val := fun _ => rfl
  refine ⟨φ M, ?_, c3, fun g hg => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [← map_mul, eq_neg_of_add_eq_zero_left sq, map_neg, map_one]
  · rw [mdv, ← map_mul, c1 g hg hi, map_mul]
  · rw [mdv, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (c2 g hg hi)]
end TotallyRealModularity.RegularWeightMatrixLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule EllipticTateModule.TeichmullerQuadraticTwisting EllipticTateModule.SolubleExtensionBadPlaces EllipticTateModule.BigImagePersistence
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek)
open TotallyRealModularity.PrimeFieldRepresentation
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.RegularWeightMatrixLemmas
variable {l : ℕ} [Fact l.Prime] {F T : Fld} {ρb : Rep 2 (kl l)} {k₀ : Subfield (kl l)} {Y : GL (Fin 2) (kl l)}

theorem sl_r {r : Rep 2 (ZMod l)} (lg : HasLargeImage₂ (Gal T) ρb k₀ Y) (hT : F ≤ T)
    (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹) (t : GL (Fin 2) (ZMod l)) (ht : t.val.det = 1) :
    ∃ h ∈ Gal T, r h = t := by
  have : CharP k₀ l := (RingHom.charP_iff k₀.subtype k₀.subtype.injective l).2 inferInstance
  let ψ : ZMod l →+* k₀ := ZMod.castHom (dvd_refl l) k₀
  have hψ : ∀ x, k₀.subtype (ψ x) = io l x := fun x =>
    RingHom.congr_fun (Subsingleton.elim (k₀.subtype.comp ψ) (io l)) x
  let s : GL (Fin 2) k₀ := Matrix.GeneralLinearGroup.map ψ (it t)
  have d1 : (it t).val.det = 1 := by simpa [ht] using det_invTranspose_mul_det t
  have ds : s.val.det = 1 := by
    have : s.val.det = ψ (it t).val.det := (RingHom.map_det ψ _).symm
    rw [this, d1, map_one]
  obtain ⟨h, hh, e⟩ := lg.sl s ds
  have e2 : Matrix.GeneralLinearGroup.map k₀.subtype s = mp l (it t) := Units.ext (by
    ext i j
    exact hψ _)
  refine ⟨h, hh, ?_⟩
  have e3 := hρ h (Gal_anti hT hh)
  rw [e, G.em, e2] at e3
  exact eq_of_invTranspose_eq (mp_inj (mul_left_cancel (mul_right_cancel e3))).symm

theorem rel_eq {L : Fld} (hL : F ≤ L) {φ : G} (hφ : φ ∈ Gal L) (gen : ∀ x ∈ Gal F, modCyclotomicCharacter l x ∈ Subgroup.zpowers (modCyclotomicCharacter l φ)) :
    (Gal (cyc l)).relIndex (Gal L) = (Gal (cyc l)).relIndex (Gal F) := by
  have e : Gal (cyc l) = (modCyclotomicCharacter l).ker := Subgroup.ext fun g => by rw [mem_cyc, MonoidHom.mem_ker]
  rw [e, Subgroup.relIndex_ker, Subgroup.relIndex_ker]
  refine congrArg _ (congrArg _ (le_antisymm (Subgroup.map_mono (Gal_anti hL)) ?_))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := gen x hx
  exact ⟨φ ^ k, zpow_mem hφ k, by rw [map_zpow]; exact hk⟩

theorem place (hc : ChebotarevDegreeOne₂) (tF : TR F) (l2 : l ≠ 2) (sT : F ≤ tf F E₁ l) {V : Fld} {r : Rep 2 (ZMod l)} (fz : IsOpenKernelHom (Gal F) r)
    (dr : ∀ g ∈ Gal F, (r g).val.det = eb l g) (hρ : ∀ g ∈ Gal F, ρb g = Y * mp l (it (r g)) * Y⁻¹)
    (lg : HasLargeImage₂ (Gal (tf F E₁ l)) ρb k₀ Y) (fV : FiniteDimensional ℚ V) (FV : F ≤ V) (TV : tf F E₁ l ≤ V)
    (kV : ∀ g ∈ Gal V, r g = 1) : ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ (l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ Dec P ≤ Gal F ∧
      Ine P ≤ Gal V ∧ IsFrob F P φ ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r ∧
      ∀ x ∈ Gal F, modCyclotomicCharacter l x ∈ Subgroup.zpowers (modCyclotomicCharacter l φ) := by
  have lp : l.Prime := Fact.out
  have fF := tF.1
  have hr := fz.1
  have two : (2 : ZMod l) ≠ 0 := fun h => l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)))
  have oF := ovr F
  obtain ⟨-, -, -, tor, tat⟩ := EllipticTateModule.L.existenceProperty F E₁ oF
  obtain ⟨⟨e₁, ρ₁, T₁⟩, tq⟩ := tat l
  obtain ⟨hom, -, -, isoρ⟩ := tq e₁ ρ₁ T₁
  have mh := TotallyRealModularity.SmoothingRotationAverages.isHom_modReduction hom
  have m1 : ∀ {g}, g ∈ Gal (tf F E₁ l) → md ρ₁ g = 1 := fun hg => md_eq_one_of_mem_gal_torsionField EllipticTateModule.L.existenceProperty oF T₁ hg
  have eT : ∀ {g}, g ∈ Gal (tf F E₁ l) → modCyclotomicCharacter l g = 1 := fun {g} hg => Units.ext (by
    have := TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T₁ (Gal_anti sT hg)
    rw [m1 hg] at this
    simpa using (show (modCyclotomicCharacter l g : ZMod l) = _ from this.symm))
  obtain ⟨⟨γ, g₀, gF, rfl⟩, hgen⟩ := IsCyclic.exists_generator (α := (Gal F).map (modCyclotomicCharacter l))
  obtain ⟨h, hT, rh⟩ := sl_r lg sT hρ ((r g₀)⁻¹ * md ρ₁ g₀) (by
    have c : ((r g₀)⁻¹).val.det * (r g₀).val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [Units.val_mul, Matrix.det_mul, TotallyRealModularity.SmoothingRotationAverages.det_modReduction_eq_modCyclotomic fF T₁ gF, ← dr g₀ gF, c])
  have hF := Gal_anti sT hT
  have gg : g₀ * h ∈ Gal F := mul_mem gF hF
  have r1 : r (g₀ * h) = md ρ₁ g₀ := by rw [hr _ gF _ hF, rh]; group
  have m2 : md ρ₁ (g₀ * h) = md ρ₁ g₀ := by rw [mh _ gF _ hF, m1 hT, mul_one]
  have e2 : modCyclotomicCharacter l (g₀ * h) = modCyclotomicCharacter l g₀ := by rw [map_mul, eT hT, mul_one]
  obtain ⟨P, hP, o, d, i, φ, f, e⟩ := hc F V FV fV _ gg (insert l (insert 2 ∅))
  obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp o
  have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
  have φF := f.1
  have eF := Gal_anti FV e
  have eT' := Gal_anti TV e
  have rφ : r φ = md ρ₁ g₀ := by
    have := hr φ φF _ eF
    rw [mul_inv_cancel_left, kV _ e, mul_one] at this
    rw [← this, r1]
  have mφ : md ρ₁ φ = md ρ₁ g₀ := by
    have := mh φ φF _ eF
    rw [mul_inv_cancel_left, m1 eT', mul_one] at this
    rw [← this, m2]
  have eφ : modCyclotomicCharacter l φ = modCyclotomicCharacter l g₀ := by
    have := congrArg (modCyclotomicCharacter l) (mul_inv_cancel_left φ (g₀ * h))
    rw [map_mul, eT eT', mul_one] at this
    rw [this, e2]
  have eq : md ρ₁ φ = r φ := mφ.trans rφ.symm
  have hM : (md ρ₁ φ).val.trace ^ 2 ≠ 4 * (md ρ₁ φ).val.det ∨ ∃ c : ZMod l, (md ρ₁ φ).val = c • 1 := by
    obtain ⟨J, j2, js, jc⟩ := exJ (by have := lp.two_le; omega) T₁
    rcases TotallyRealModularity.SmoothingRotationAverages.galois_ii_eq_or_eq_neg φ with hi | hi
    · exact disc_comm two J _ j2 js ((jc φ φF).1 hi)
    · exact .inl (disc_anti two J _ j2 js ((jc φ φF).2 hi) (Matrix.isUnits_det_units _).ne_zero)
  have fzl : ∀ s : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) s → IsOpenKernelHom (loc F P) s := fun s h =>
    ⟨fun a ha b hb => h.1 a ha.2 b hb.2, let ⟨N, fN, hN⟩ := h.2; ⟨N, fN, fun g hg => hN g ⟨hg.1.2, hg.2⟩⟩⟩
  have fzm : IsOpenKernelHom (Gal F) (md ρ₁) := ⟨mh, tf F E₁ l, (tor l lp.ne_zero).1, fun g hg => m1 hg.2⟩
  obtain ⟨a, ga⟩ := good F hP o3
  have um : Unram F P (md ρ₁) := fun g hg => by
    have := (EllipticTateModule.L.tateModuleGoodReduction₂ l F E₁ e₁ ρ₁ P a oF T₁ hP ga o1).1 g hg
    simp [md, this]
  have ur : Unram F P r := fun g hg => kV g (i hg.1)
  have hL := EllipticTateModule.li1 EllipticTateModule.ine
  have iso := (hL l F P φ (md ρ₁) r l2 fF hP f (fzl _ fzm) (fzl r fz) um ur).1 (by rw [eq]) (by rw [eq])
    (hM.imp id fun ⟨c, h⟩ => ⟨⟨c, h⟩, c, by rw [← eq]; exact h⟩)
  refine ⟨P, φ, hP, o1, o3, d, i, f, fun e ρ T => ?_, fun δ => ?_, fun x hx => ?_⟩
  · obtain ⟨X, hX⟩ := (tat l).2 e ρ T |>.2.2.2 e₁ ρ₁ T₁
    obtain ⟨Z, hZ⟩ := iso
    refine ⟨Z * Matrix.GeneralLinearGroup.map PadicInt.toZMod X, fun g hg => ?_⟩
    rw [hZ g hg]
    show _ * Matrix.GeneralLinearGroup.map PadicInt.toZMod (ρ₁ g) * _ = _
    rw [hX g hg.2]
    simp only [md, map_mul, map_inv]
    group
  · have hcard : Fintype.card (ZMod l) % 2 = 1 := by
      rw [ZMod.card]; exact Nat.odd_iff.1 (lp.odd_of_ne_two l2)
    obtain ⟨X, hd, hX⟩ := exists_commute_det_eq hcard two (r φ) (by rw [← eq]; exact hM) δ
    refine ⟨X, hd, fun g hg => ?_⟩
    obtain ⟨m, e', -⟩ := EllipticTateModule.InertPlaceTraceZero.pw EllipticTateModule.ine r r fF hP f (fzl r fz) (fzl r fz) ur ur g hg
    rw [e']
    exact (Commute.pow_right hX m).eq
  · obtain ⟨k, hk⟩ := hgen ⟨modCyclotomicCharacter l x, x, hx, rfl⟩
    refine ⟨k, ?_⟩
    have := congrArg Subtype.val hk
    simpa [eφ] using this
end TotallyRealModularity.RegularWeightMatrixLemmas
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly IsUnitaryConjSelfDual)
open EllipticTateModule (IsOpenKernelHom IsEllipticCurveOver GoodAt Tate du md E₁ IsComplexConjugation₄ tf TorIso SplC)
open TotallyRealModularity.G (HasLargeImage₂ LargeResidualData entriesInPrimeField ek ResidualPotAutomorphyCyclotomicDegree PotAutomorphyCyclotomicImplication LgK IntersectionSolubleTotallyReal)
set_option linter.unusedSectionVars false
noncomputable section
open TotallyRealModularity.PrimeFieldRepresentation
namespace TotallyRealModularity.G
theorem residual_potential_automorphy_cyclotomic_implication : PotAutomorphyCyclotomicImplication := by
  intro ym mf kp sk se ch bx cu hS gl l _ F X ι ρb k₀ Y hl tF fX gX rs dt
  have lp : l.Prime := Fact.out
  have l2 : l ≠ 2 := by omega
  have fF := tF.1
  obtain ⟨r, fz, dr, hρ⟩ := ex_r rs dt
  have sT := (se l F l2 tF).1
  obtain ⟨hr, Nr, fNr, kr⟩ := id fz
  obtain ⟨V, fV, le, nV, -⟩ := exists_normal' (fd_sup (fd_sup fX fF) (fd_sup sT.2.1 fNr))
  have FV : F ≤ V := (le_sup_right.trans le_sup_left).trans le
  have XV : X ≤ V := (le_sup_left.trans le_sup_left).trans le
  have TV : tf F E₁ l ≤ V := (le_sup_left.trans le_sup_right).trans le
  have kV : ∀ g ∈ Gal V, r g = 1 := fun g hg =>
    kr g ⟨Gal_anti FV hg, Gal_anti ((le_sup_right.trans le_sup_right).trans le) hg⟩
  obtain ⟨S₀, aS, cS⟩ := SolubleFieldChebotarev.exT ch (insert l (insert 2 ∅)) hr le_rfl FV TV fV kV
  have lgT : HasLargeImage₂ (Gal (tf F E₁ l)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.1 _ sT
  obtain ⟨P₀, φ₀, mP₀, l₀P, t₀P, dP₀, iP₀, fP₀, toP₀, ceP₀, gen⟩ := TotallyRealModularity.RegularWeightMatrixLemmas.place ch tF l2 sT.1 fz dr hρ lgT fV FV TV kV
  obtain ⟨l₀, hl₀, h5, hne⟩ : ∃ l₀ : ℕ, Fact l₀.Prime ∧ 5 < l₀ ∧ l₀ ≠ l := by
    by_cases h : l = 7
    · exact ⟨11, ⟨by norm_num⟩, by norm_num, by omega⟩
    · exact ⟨7, ⟨by norm_num⟩, by norm_num, fun e => h e.symm⟩
  have oF := EllipticTateModule.TeichmullerQuadraticTwisting.ovr F
  obtain ⟨e₀, ρ₀, T₀⟩ := ((EllipticTateModule.L.existenceProperty F E₁ oF).2.2.2.2 l₀).1
  have mS : ∀ P ∈ insert P₀ S₀, P.IsMaximal ∧ Dec P ≤ Gal F := fun P hP => by
    rcases Finset.mem_insert.1 hP with rfl | h
    · exact ⟨mP₀, dP₀⟩
    · exact ⟨(aS P h).max, (aS P h).dec⟩
  obtain ⟨F', A, hF', tF', oA, hP', -, iA⟩ := ym l₀ l F E₁ e₀ ρ₀ r (insert P₀ S₀) (fun _ => E₁) tF oF h5 (by omega) hne T₀ fz dr
    fun P hP => by
      rcases Finset.mem_insert.1 hP with rfl | h
      · exact ⟨mP₀, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F mP₀ t₀P, .inl rfl, toP₀, ceP₀⟩
      have a := aS P h
      obtain ⟨φ, f, c, hc, c1, c2⟩ := a.fr
      obtain ⟨o1, o2⟩ := ModularityQuadraticParameters.not_mem_and_off_of_off_insert lp a.off
      have o3 : (2 : Zb) ∉ P := by simpa using (ModularityQuadraticParameters.not_mem_and_off_of_off_insert Nat.prime_two o2).1
      exact ⟨a.max, oF, EllipticTateModule.TeichmullerQuadraticTwisting.good F a.max o3, .inl rfl, (se l F l2 tF).2 r P φ c fz dr a.max o1 o3
        (fun g hg => kV g (a.ine hg.1)) f hc c1 c2⟩
  obtain ⟨K', gK', lK', tK', -, dK'⟩ := SolubleFieldChebotarev.core (l := l) hF' tF'
  have gFF : GalOver F F := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  obtain ⟨K, E₀, gK, lK, bs, dL⟩ := exists_galois_field_split_quadratic_compositum (S := insert P₀ S₀) tK' gK' fun P hP => ⟨(mS P hP).1, dK' P fun x hx y hy =>
    (hP' P hP x hx).1 ⟨hy, SolubleFieldChebotarev.dec_smul gFF hx (mS P hP).2 hy⟩⟩
  have iq : ImaginaryQuadratic E₀ := by
    obtain ⟨d, δ, a, b, c⟩ := bs.2.1
    exact ⟨d, δ, by omega, b, c⟩
  have tK := bs.1
  have nK : NumberField K := { to_finiteDimensional := tK.1 }
  have := tK.2
  have fL : FiniteDimensional ℚ ↥(K ⊔ E₀) := fd_sup tK.1 iq.fd
  have nL : NumberField (K ⊔ E₀ : Fld) := { to_finiteDimensional := fL }
  have cL : IsCMField (K ⊔ E₀ : Fld) := (AutomorphicRepresentationsGL.La.plus_sup tK iq).2
  have gL : GalOver F (K ⊔ E₀) := ⟨gK.1.trans le_sup_left, fun g hg h hh => mem_Gal_sup.2
    ⟨gK.2 g hg h (mem_Gal_sup.1 hh).1, by simpa using iq.conj g⁻¹ (mem_Gal_sup.1 hh).2⟩⟩
  have FL := gL.1
  have dS : ∀ P ∈ S₀, Dec P ≤ Gal (K ⊔ E₀) := fun P h => dL P (Finset.mem_insert_of_mem h)
  have cl : ∀ g ∈ Gal F, SolubleFieldChebotarev.ActsOnTorsionAsOneOrComplexConj (tf F E₁ l) r g → ∃ h ∈ Gal (K ⊔ E₀), h⁻¹ * g ∈ Gal X := fun g a b => by
    obtain ⟨P, hP, φ, d, m⟩ := cS g a b
    exact ⟨φ, dS P hP d, Gal_anti XV m⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, IsComplexConjugation₄ c := by
    obtain ⟨c, φ, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
    exact ⟨c, φ, hc⟩
  have cF : c₀ ∈ Gal F := PolarisedDeformation.hf.tr_conj tF hc₀
  obtain ⟨φ₁, φL, φr⟩ : ∃ φ ∈ Gal (K ⊔ E₀), φ ∈ Gal F ∧ ρb φ = ρb c₀ := by
    obtain ⟨P, hP, φ, d, m⟩ := cS c₀ cF ⟨c₀, .inr hc₀, by simp, rfl⟩
    have φF := (aS P hP).dec d
    have e : r c₀ = r φ := by
      have := hr φ φF _ (Gal_anti FV m)
      rw [mul_inv_cancel_left, kV _ m, mul_one] at this
      exact this
    exact ⟨φ, dS P hP d, φF, by rw [hρ φ φF, hρ c₀ cF, e]⟩
  have lgL : HasLargeImage₂ (Gal (K ⊔ E₀)) ρb k₀ Y := (kp l F ρb k₀ Y (by omega) fF rs.fz rs.lg).2.2.1 _ gL
    ⟨φ₁, φL, fun z => by rw [φr.2]; exact not_scalar l2 rs.fz.1 hc₀ cF (dt c₀ cF) z⟩
  have fzL : IsOpenKernelHom (Gal (K ⊔ E₀)) ρb := ⟨fun a ha b hb => rs.fz.1 a (Gal_anti FL ha) b (Gal_anti FL hb),
    let ⟨N, fN, hN⟩ := rs.fz.2; ⟨N, fN, fun g hg => hN g ⟨Gal_anti FL hg.1, hg.2⟩⟩⟩
  have irL := (kp l _ ρb k₀ Y (by omega) fL fzL lgL).1.1
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := sk l F (tf F E₁ l) (K ⊔ E₀) X ρb k₀ Y (by omega) tF sT fL fX gL gX rs.fz rs.lg lgL
    (fun g hg e => cl g (Gal_anti sT.1 hg) ⟨1, .inl rfl, by simpa using hg, by
      have a : mp l (it (r g)) = mp l (it 1) := by
        have := hρ g (Gal_anti sT.1 hg)
        rw [e] at this
        rw [invTranspose_one, map_one]
        have h2 : Y⁻¹ * 1 * Y = mp l (it (r g)) := by rw [this]; group
        rw [← h2]; group
      rw [eq_of_invTranspose_eq (mp_inj a), SmoothingRotationAverages.hom_one hr]⟩)
    fun c hc => cl c (PolarisedDeformation.hf.tr_conj tF hc) ⟨c, .inr hc, by simp, rfl⟩
  have FK : F' ≤ K := lK'.trans lK
  have oK : IsEllipticCurveOver K A := EllipticTateModule.SolubleExtensionBadPlaces.isEllipticCurveOver_mono FK tK.1 oA
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty F' A oA).2.2.2.2 l).1
  have iso : Iso (Gal (K ⊔ E₀)) ρb (red (du ρ)) := iso_red (fun g hg => hρ g (Gal_anti FL hg))
    ((iA e ρ hT).mono (Gal_anti (FK.trans le_sup_left)))
  obtain ⟨π, c, ra, at'⟩ := aut mf bx cu hS gl (le_sup_left : K ≤ K ⊔ E₀) bs.2.2.1.1 bs.2.2.2 oK
    (⟨hT.1, fun g hg => hT.2 g (Gal_anti FK hg)⟩ : Tate K A e ρ) ι (AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.irr_iso iso irL)
  have nF : NumberField F := { to_finiteDimensional := fF }
  exact ⟨K, E₀, _, nL, cL, rfl, gK, tK, iq, lgL, ⟨π, du ρ, c, ra, at', iso⟩,
    TotallyRealModularity.RegularWeightMatrixLemmas.rel_eq FL (dL P₀ (Finset.mem_insert_self _ _) (frob_Dec fP₀)) gen, B, b1, b2,
    bs.2.2.2 ▸ PolarisedDeformation.hf.totallyReal_le_maximalRealSubfield b2 b3, b4, b5⟩
end TotallyRealModularity.G
end
end
section

open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements

noncomputable section
namespace TotallyRealModularity.RegularWeightAssembly
variable {p : ℕ} [Fact p.Prime]

theorem large_of {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (h : RankTwoAutomorphy.HasBigResidualImage F r) : G.FontaineMazurStatements.HasLargeImageOverPrimeField F (red r) := by
  obtain ⟨Y, h1, h2⟩ := h
  refine ⟨Y⁻¹, fun a ha i j => ?_, fun s d e => ?_⟩
  · rw [inv_inv]; exact PrimeFieldDeRhamLemmas.mem_fp.2 (h1 a ha i j)
  · rw [inv_inv]; exact h2 s (fun i j => PrimeFieldDeRhamLemmas.mem_fp.1 (e i j)) d

theorem geom_of {F : Fld} {w : ℤ} {μ : (Qb →+* Ql p) → Multiset ℤ} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)}
    (h : RankTwoAutomorphy.RegularWeightOddHypotheses F w μ r) : G.FontaineMazurStatements.IsGeometricOfWeights w μ F r :=
  ⟨h.rep, h.unr, fun c ⟨ψ, hc⟩ => h.odd ψ c hc, h.det, h.crys, h.sum⟩

theorem residue_eq_zero_iff_norm_lt_one₄ (y : LadicAlgClValuationRing p) : IsLocalRing.residue (LadicAlgClValuationRing p) y = 0 ↔ ‖(y : Ql p)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  show Valued.v (y : Ql p) < 1 ↔ _
  rw [PadicAlgCl.valuation_def, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

instance : CharP (ladicResidueField p) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 PrimeFieldDeRhamLemmas.p_zero

abbrev cz (p : ℕ) [Fact p.Prime] : ZMod p →+* ladicResidueField p := ZMod.castHom (dvd_refl p) (ladicResidueField p)

theorem norm_eps_le (g : AbsGaloisRat) : ‖eps p g‖ ≤ 1 := by
  have := PadicAlgCl.norm_extends p (((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
  exact this.le.trans (PadicInt.norm_le_one _)

def eO (g : AbsGaloisRat) : LadicAlgClValuationRing p := ⟨eps p g, by
  show Valued.v (eps p g) ≤ 1
  rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  exact norm_eps_le g⟩

theorem residue_eO_eq_modPCyclotomicCharacter (g : AbsGaloisRat) : IsLocalRing.residue (LadicAlgClValuationRing p) (eO g) = cz p (RankTwoAutomorphy.modPCyclotomicCharacter p g) := by
  set z : ℤ_[p] := ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) with hz
  have hv : cz p (RankTwoAutomorphy.modPCyclotomicCharacter p g) = (((PadicInt.toZMod z).val : ℕ) : ladicResidueField p) := by
    rw [ZMod.natCast_val]; rfl
  rw [hv, ← map_natCast (IsLocalRing.residue (LadicAlgClValuationRing p)), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one₄]
  have h := PadicInt.toZMod_spec z
  rw [← ZMod.natCast_val] at h
  have h' : ‖z - (((PadicInt.toZMod z).val : ℕ) : ℤ_[p])‖ < 1 :=
    PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 h)
  have e : (((eO g - (((PadicInt.toZMod z).val : ℕ) : LadicAlgClValuationRing p) : LadicAlgClValuationRing p)) : Ql p) =
      algebraMap ℚ_[p] (Ql p) ((z - (((PadicInt.toZMod z).val : ℕ) : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    simp [eO, eps, hz]
  rw [e]
  exact (PadicAlgCl.norm_extends p _).trans_lt h'

theorem det_gen (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) (g : AbsGaloisRat) :
    (gen r g).val.det = (((r g).val.det : LadicAlgClValuationRing p) : Ql p) :=
  ((LadicAlgClValuationRing p).subtype.map_det (r g).val).symm

theorem det_red (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)) (g : AbsGaloisRat) :
    (red r g).val.det = IsLocalRing.residue (LadicAlgClValuationRing p) (r g).val.det :=
  ((IsLocalRing.residue (LadicAlgClValuationRing p)).map_det (r g).val).symm

theorem r_mul {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r)) {a b : AbsGaloisRat} (ha : a ∈ Gal F)
    (hb : b ∈ Gal F) : r (a * b) = r a * r b := by
  have h : Matrix.GeneralLinearGroup.map (LadicAlgClValuationRing p).subtype (r (a * b)) =
      Matrix.GeneralLinearGroup.map (LadicAlgClValuationRing p).subtype (r a * r b) := by
    rw [map_mul]; exact hr.1 a ha b hb
  refine Units.ext (Matrix.ext fun i j => Subtype.val_injective ?_)
  exact congrArg (fun M : GL (Fin 2) (Ql p) => M.val i j) h

def ModPCyclotomicCharacter₂ (p : ℕ) [Fact p.Prime] : AbsGaloisRat →* (ZMod p)ˣ :=
  (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp
    ((cyclotomicCharacter Qb p).comp ⟨⟨AlgEquiv.toRingEquiv, rfl⟩, fun _ _ => rfl⟩)

def rb {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r)) : Gal F →* GL (Fin 2) (ladicResidueField p) :=
  MonoidHom.mk' (fun g => red r g) fun a b => by
    show Matrix.GeneralLinearGroup.map _ (r (a.1 * b.1)) = _
    rw [r_mul hr a.2 b.2, map_mul]; rfl

def chi {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r)) : Gal F →* (ladicResidueField p)ˣ :=
  ((Units.map (cz p).toMonoidHom).comp ((ModPCyclotomicCharacter₂ p).comp (Gal F).subtype)) *
    (Matrix.GeneralLinearGroup.det.comp (rb hr))

theorem chi_val {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r)) (g : Gal F) :
    ((chi hr g : (ladicResidueField p)ˣ) : ladicResidueField p) = cz p (RankTwoAutomorphy.modPCyclotomicCharacter p g) * (red r g).val.det := rfl

theorem cond_of {F : Fld} {r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)} (hr : IsRep F (gen r))
    (h : 4 < (RankTwoAutomorphy.modPCyclotomicCharacter p '' RankTwoAutomorphy.cyclotomicDetResidualKernel F r).ncard) :
    ∃ g ∈ Gal F, ‖eps p g * (gen r g).val.det - 1‖ < 1 ∧ ∀ m : ℕ, 0 < m → m ≤ 4 → ¬ ‖eps p g ^ m - 1‖ < 1 := by
  set S : Subgroup (ZMod p)ˣ := (chi hr).ker.map ((ModPCyclotomicCharacter₂ p).comp (Gal F).subtype) with hS
  have card : 4 < Nat.card S := by
    have sub : RankTwoAutomorphy.modPCyclotomicCharacter p '' RankTwoAutomorphy.cyclotomicDetResidualKernel F r ⊆ Units.val '' (S : Set (ZMod p)ˣ) := by
      rintro _ ⟨g, ⟨hg, hk⟩, rfl⟩
      refine ⟨ModPCyclotomicCharacter₂ p g, ⟨⟨g, hg⟩, ?_, rfl⟩, rfl⟩
      refine SetLike.mem_coe.2 (MonoidHom.mem_ker.2 (Units.ext ?_))
      rw [chi_val, Units.val_one, ← hk, ZMod.natCast_val]; rfl
    calc 4 < _ := h
      _ ≤ _ := Set.ncard_le_ncard sub (Set.toFinite _)
      _ ≤ (S : Set (ZMod p)ˣ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Nat.card S := (Nat.card_coe_set_eq _).symm
  obtain ⟨⟨x, hx⟩, hgen⟩ := IsCyclic.exists_generator (α := S)
  have ord := orderOf_eq_card_of_forall_mem_zpowers hgen
  obtain ⟨⟨g, hg⟩, hk, rfl⟩ := hx
  have hk' : cz p (RankTwoAutomorphy.modPCyclotomicCharacter p g) * (red r g).val.det = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 hk)
    rwa [chi_val] at this
  refine ⟨g, hg, ?_, fun m hm hm4 hn => ?_⟩
  · have e0 : IsLocalRing.residue (LadicAlgClValuationRing p) (eO g * (r g).val.det - 1) = 0 := by
      rw [map_sub, map_mul, residue_eO_eq_modPCyclotomicCharacter, ← det_red, hk', map_one, sub_self]
    rw [det_gen]
    simpa [eO] using (residue_eq_zero_iff_norm_lt_one₄ _).1 e0
  · have e1 : IsLocalRing.residue (LadicAlgClValuationRing p) ((eO g) ^ m - 1) = 0 :=
      (residue_eq_zero_iff_norm_lt_one₄ _).2 (by simpa [eO] using hn)
    rw [map_sub, map_pow, residue_eO_eq_modPCyclotomicCharacter, map_one, sub_eq_zero, ← map_pow, ← map_one (cz p)] at e1
    have e2 : RankTwoAutomorphy.modPCyclotomicCharacter p g ^ m = 1 := (cz p).injective e1
    have e3 : (⟨_, ⟨⟨g, hg⟩, hk, rfl⟩⟩ : S) ^ m = 1 := Subtype.ext (Units.ext e2)
    have := Nat.le_of_dvd hm (orderOf_dvd_of_pow_eq_one e3)
    omega

end TotallyRealModularity.RegularWeightAssembly

namespace TotallyRealModularity.G

theorem automorphyRegularFiniteInertia_of_FMW (h : FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂) : RankTwoAutomorphy.AutomorphyRegularFiniteInertia :=
  fun p _ F _ _ ι w μ r hp hyp hfin => h p w μ F ι r hp (RegularWeightAssembly.geom_of hyp) (RegularWeightAssembly.large_of hyp.big) hfin

theorem automorphyRegularLargePrime_of_FMM (h : FontaineMazurStatements.FontaineMazurGL2LargePrime) : RankTwoAutomorphy.AutomorphyRegularLargePrime := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun p _ F _ _ ι w μ r hp hyp hk =>
    hC p w μ F ι r hp (RegularWeightAssembly.geom_of hyp) (RegularWeightAssembly.large_of hyp.big) (RegularWeightAssembly.cond_of hyp.rep hk)⟩

end TotallyRealModularity.G
end
end
section
namespace TotallyRealModularity.G
theorem galoisRepRegularParitiousWeight_holds : GaloisRepRegularParitiousWeight := galWOf (AutomorphyLifting.E.galoisRepresentationExistsEveryRank_holds (AutomorphyLifting.E.inp spec)) centralCharacterAtInfinity_holds existsUnitaryTwistingCharacter_holds infinitesimalCharWeakBaseChange_holds (bcU LocalLanglandsCorrespondence.Top.theoremC) twoCharactersRegularWeight_holds BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂
  HilbertGaloisRepresentation.patchG (HilbertGaloisRepresentation.splitCMFieldFamilyExists_holds QuaternionJacquetLanglands.U.exQ)
theorem egW : DisjointCMDescentRegular := disjointCMDescentRegularImplication_holds ⟨CyclicBaseChange.T.op.core.gl, CyclicBaseChange.T.op.op4.op3.supercuspidalCorrespondenceExists_holds⟩ galoisRepRegularParitiousWeight_holds commonInductionMember_holds cuspidalityRegularWeight_holds infinitesimalCharWeakBaseChange_holds CyclicBaseChange.T.op.bcW
  CyclicBaseChange.T.op.op4.op3.op2.tensorSymmetricClause_cmField (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) baseChangeInductionTraces_holds
theorem solubleDescentRegularWeight_holds : SolubleDescentRegularWeight := solWOf galoisRepRegularParitiousWeight_holds infinitesimalCharWeakBaseChange_holds SolubleTowers.M.ac LocalLanglandsCorrespondence.Top.theoremC (CyclicBaseChange.bcF CyclicBaseChange.T.op.core.gl) trEq' baseChangeInductionTraces_holds
theorem residualPotAutomorphyCyclotomicDegree_six : ResidualPotAutomorphyCyclotomicDegree 6 entriesInPrimeField := residual_potential_automorphy_cyclotomic_implication MoretBaillyTheory.twistedModularCurvePoint_holds modFld lgK intersectionSolubleTotallyReal_holds cmCurveTorsionFieldSoluble_holds chebotarevDegreeOne_holds bcX (cuspCMOf chebotarevDegreeOne_holds) BaseChangeAndInduction.Main.isobaricStrongMultiplicityOne_holds₂ BaseChangeAndInduction.Main.glob
theorem fontaineMazurFiniteInertia_of_residualPotentialAutomorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotentialAutomorphy C Q) : FontaineMazurFiniteInertia C Q :=
  fontaineMazurFiniteInertiaImplication_holds (AutomorphyLifting.X.lifting_any_weight_cm_field spec) AutomorphyLifting.E.at' lgK (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) egW solubleDescentRegularWeight_holds C Q h r
theorem fontaineMazurAnyRamification_of_potential_automorphy (C : ℕ) (Q : ResidualMatrixCondition) (h : 6 ≤ C) (r : ResidualPotAutomorphyCyclotomicDegree C Q) : FontaineMazurAnyRamification Q :=
  fontaineMazurAnyRamificationImplication_holds (AutomorphyLifting.X.lifting_monodromy_cm_field spec) AutomorphyLifting.E.at' lgK (thXOfUnitaryTwistingCharacter_holds existsUnitaryTwistingCharacter_holds) egW solubleDescentRegularWeight_holds C Q h r
theorem fontaine_mazur_finite_inertia : FontaineMazurStatements.FontaineMazurGL2FiniteInertia₂ := fontaineMazur_regularWeight_of_finiteInertia (fontaineMazurFiniteInertia_of_residualPotentialAutomorphy 6 entriesInPrimeField le_rfl residual_potential_automorphy_primeField) RamanujanSelberg.up
theorem fontaine_mazur_any_ramification : FontaineMazurStatements.FontaineMazurGL2LargePrime := fontaineMazur_any_ramification_of_primeField (fontaineMazurAnyRamification_of_potential_automorphy 6 entriesInPrimeField le_rfl residualPotAutomorphyCyclotomicDegree_six) RamanujanSelberg.up
end TotallyRealModularity.G
end
