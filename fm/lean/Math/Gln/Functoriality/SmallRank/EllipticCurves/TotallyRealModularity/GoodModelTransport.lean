import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ModularitySatoTateStatement
import Gln.Functoriality.SmallRank.Statements.Ramanujan.SatoTate
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.Smoothness
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
section
open WeierstrassCurve IsLocalRing NumberField IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.GoodModelTransport

def ptEquiv {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    W.toAffine.Point ≃ (W.map (e : K →+* L)).toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h => .some (e x) (e y) ((Affine.map_nonsingular W e.injective x y).2 h)
  invFun P := match P with
    | .zero => .zero
    | .some x y h => .some (e.symm x) (e.symm y)
        ((Affine.map_nonsingular W (f := (e : K →+* L)) e.injective _ _).1 (by simpa using h))
  left_inv P := by cases P <;> simp
  right_inv P := by cases P <;> simp

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]

theorem q_eq (σ : k ≃+* F) {v : Pl F} {u : Pl k} (h : AutomorphicRepresentationsGL.Over σ u v) : q u = q v := by
  obtain rfl := h.eq
  have e := Ideal.quotientEquiv (AutomorphicRepresentationsGL.plE σ v).asIdeal v.asIdeal (RingOfIntegers.mapRingEquiv σ)
    (Ideal.map_comap_eq_self_of_equiv _ _).symm
  simp only [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr e.toEquiv

theorem good (σ : k ≃+* F) {v : Pl F} {u : Pl k} (h : AutomorphicRepresentationsGL.Over σ u v) (W : WeierstrassCurve F)
    (b : ℤ) (hb : GoodM W v b) : GoodM (W.map (σ.symm : F →+* k)) u b := by
  obtain ⟨c, hc, hc2⟩ := h.equiv
  obtain ⟨V, C, hV, hC, rfl⟩ := hb
  have hn : ∀ x, ‖c x‖ = ‖x‖ := hc.norm_map_of_map_zero (map_zero _)
  have m : ∀ x, x ∈ u.adicCompletionIntegers k ↔ c x ∈ v.adicCompletionIntegers F := fun x => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers,
      ← Valued.toNormedField.norm_le_one_iff, ← Valued.toNormedField.norm_le_one_iff, hn]
  let φ : v.adicCompletionIntegers F ≃+* u.adicCompletionIntegers k :=
    { toFun := fun x => ⟨c.symm x.1, (m _).2 (by simp)⟩
      invFun := fun y => ⟨c y.1, (m _).1 y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let d : v.adicCompletion F →+* u.adicCompletion k := (c.symm : _ ≃+* _)
  have e1 : (W.map (σ.symm : F →+* k)).baseChange (u.adicCompletion k) =
      (W.baseChange (v.adicCompletion F)).map d := by
    simp only [baseChange, map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    have := hc2 (σ.symm x)
    simp only [RingEquiv.apply_symm_apply] at this
    exact (c.symm_apply_eq.2 this.symm).symm
  have e2 : (V.map φ.toRingHom).baseChange (u.adicCompletion k) =
      (V.baseChange (v.adicCompletion F)).map d := by
    simp only [baseChange, map_map]
    rfl
  refine ⟨V.map φ.toRingHom, C.map d, ?_, ?_, ?_⟩
  · rw [map_Δ]; exact hV.map _
  · rw [e1, map_variableChange, hC, e2]
  · let r := ResidueField.mapEquiv φ
    have e3 : (V.map φ.toRingHom).map (residue (u.adicCompletionIntegers k)) =
        (V.map (residue (v.adicCompletionIntegers F))).map r.toRingHom := by
      simp only [map_map]
      rfl
    rw [e3, q_eq σ h]
    exact congrArg (fun n : ℕ => (q v : ℤ) + 1 - n) (Nat.card_congr (ptEquiv r _))

end TotallyRealModularity.GoodModelTransport
namespace TotallyRealModularity
theorem goodModelTransport_holds : GTr := fun _ _ _ _ _ _ σ _ _ h =>
  have h' : AutomorphicRepresentationsGL.Over σ _ _ := h
  ⟨GoodModelTransport.q_eq σ h', GoodModelTransport.good σ h'⟩
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly Lrg)
noncomputable section
namespace TotallyRealModularity
def HeckeCongruentAlmostEverywhere {K : Fld} [NumberField K] {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin 2)) (ρb : Rep 2 (kl l)) : Prop :=
  ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ ∀ φ, IsFrob K P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (ρb φ⁻¹).val.charpoly
def Lift2 : Prop := ∃ C : ℕ, ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (K E₀ : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (ι' : Ql l' ≃+* ℂ) (U : Set (Ideal Zb)) (π' : Cusp K (Fin 2)) (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')),
  CompatibleSystemChainData C K E₀ U R S → Lev ∅ π' → HeckeCongruentAlmostEverywhere ι' π' (red S) → ∃ π : Cusp K (Fin 2), Lev U π ∧
    ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)
def ChainOf2 : Prop := Lift2 → Seed → Chain
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
noncomputable section
namespace TotallyRealModularity.HeckeCharpolyCongruence
variable {l : ℕ} [Fact l.Prime]

theorem charpoly_gen_eq_map (R : Rep 2 (Ol l)) (g : G) :
    (gen R g).val.charpoly = (R g).val.charpoly.map (algebraMap (Ol l) (Ql l)) :=
  Matrix.charpoly_map (R g).val _

theorem charpoly_red_eq_map (R : Rep 2 (Ol l)) (g : G) :
    (red R g).val.charpoly = (R g).val.charpoly.map (residue (Ol l)) :=
  Matrix.charpoly_map (R g).val _

theorem lev {K : Fld} [NumberField K] {π : Cusp K (Fin 2)} (w : W2 π)
    (h : ∀ P : Ideal Zb, P.IsMaximal → Sph π P) : Lev ∅ π :=
  ⟨w, fun P hP _ => h P hP, fun _ m => m.elim⟩

theorem cg_seed {K : Fld} [NumberField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin 2)} (T S : Rep 2 (Ol l))
    (h : ∀ P hP, Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι K P T (hp2 π P hP)))
    (e : ∀ g ∈ Gal K, (red T g).val.charpoly = (red S g).val.charpoly) : HeckeCongruentAlmostEverywhere ι π (red S) := by
  refine ⟨{l}, fun P hP o => ⟨(h P hP).1, fun φ f => ⟨(T φ⁻¹).val.charpoly, ?_, ?_⟩⟩⟩
  · have := ((h P hP).2 (o l (Finset.mem_singleton_self l) Fact.out)).2 φ f
    rw [charpoly_gen_eq_map] at this
    exact this
  · rw [← charpoly_red_eq_map, e _ (inv_mem f.1)]
end TotallyRealModularity.HeckeCharpolyCongruence
namespace TotallyRealModularity
theorem chainOf2 : ChainOf2 := by
  rintro ⟨C, hL⟩ hS
  refine ⟨C, fun l l' _ _ K E₀ _ U R S ι h => ?_⟩
  obtain ⟨ι'⟩ : Nonempty (Ql l' ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l'
  obtain ⟨M, θ, σ, T, D, e⟩ := h.dih
  have : FiniteDimensional ℚ M := D.cm.fd
  have : NumberField M := { }
  obtain ⟨π₀, w, s⟩ := hS l' K M ι' θ σ T D
  exact hL l l' K E₀ ι ι' U π₀ R S h (HeckeCharpolyCongruence.lev w fun P hP => (s P hP).1) (HeckeCharpolyCongruence.cg_seed ι' T S s e)
end TotallyRealModularity
end
end
section
open scoped Classical
open NumberField Filter Complex MeasureTheory
open NumberField.InfinitePlace.Completion
open AutomorphicRepresentationsGL (Cusp Hecke UC)
noncomputable section
namespace TotallyRealModularity
def Low : Prop := ∀ (f : GL (Fin 2) ℝ → ℂ) (m : ℤ), GT.SmoothAt (MonoidHom.id _) f → f ≠ 0 → 2 ≤ |m| → Even m →
  (∀ (θ : ℝ) g, f (g * GT.ex !![0, 1; -1, 0] θ) = exp (m * θ * I) * f g) →
  (∀ g, GT.casimir (GT.lie (MonoidHom.id _)) f g = 0) →
  ∃ g h, ∫ θ in (0 : ℝ)..2 * Real.pi, exp (-(2 * θ * I)) * f (g * GT.ex !![0, 1; -1, 0] θ * h) ≠ 0
def Keep {F : Type} [Field F] [NumberField F] (φ ψ : GT.G F → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (c : ι → ℂ)
  (k : ι → GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)),
  (∀ g, ∑ i, c i * φ (g * TotallyRealEllipticStatement.jAf (k i)) = 0) → ∀ g, ∑ i, c i * ψ (g * TotallyRealEllipticStatement.jAf (k i)) = 0
def HasCasimirZero {F : Type} [Field F] [NumberField F] (φ : GT.G F → ℂ) : Prop := GT.IsCusp φ ∧
  (∀ z g, φ (GT.diag z z * g) = φ g) ∧ ∀ (w : InfinitePlace F) (hw : w.IsReal),
    GT.SmoothAt (GT.jInf w (ringEquivRealOfIsReal hw)) φ ∧
    ∀ g, GT.casimir (GT.lie (GT.jInf w (ringEquivRealOfIsReal hw))) φ g = 0
def PassageToParallelWeightTwo : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ), HasCasimirZero φ →
  ∃ ψ, HasCasimirZero ψ ∧ Keep φ ψ ∧ ∀ w hw, IsLowestWeightTwoAt ψ w hw
def ToWeightTwoOfLowering : Prop := GT.Main → Low → PassageToParallelWeightTwo
def Hol : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ), HasCasimirZero φ →
  ∀ w hw, IsLowestWeightTwoAt φ w hw → TotallyRealEllipticStatement.HolWeightTwoAt φ w hw
def ExistsSphericalFixedVector : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : Cusp F (Fin 2)), QuaternionJacquetLanglands.IsWeightTwo π →
  π.IsCC (Hecke.one F) → ∃ φ : GT.G F → ℂ, HasCasimirZero φ ∧ IsOpen {k | ∀ g, φ (g * TotallyRealEllipticStatement.jAf k) = φ g} ∧
    ∀ v, (π.loc v).Sph → TotallyRealEllipticStatement.UnramifiedAt φ v ∧ TotallyRealEllipticStatement.HeckeEigen φ v ((√(q v) : ℝ) * (RamanujanSelberg.satR π v).sum)
def ForAllTotallyRealCurves (p : ∀ (F : Type) [Field F] [NumberField F], WeierstrassCurve F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic], p F W
def ModularityAndHasseBound : Prop := ForAllTotallyRealCurves fun _ _ _ W => IsModularRepresentationForm W → IsModular W ∧ (Hol → TotallyRealEllipticStatement.Modular W) ∧
  ∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v)
def ModEOf : Prop := GT.Main → GoodModelsExist → CentralCharacterFromSatake → ExistsSphericalFixedVector → PassageToParallelWeightTwo → ModularityAndHasseBound
def Ent {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) : Prop :=
  ∀ S : Finset (Pl F), (∀ v ∉ S, Good W v) → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
    ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      (1 - a W v * (q v.1 : ℂ) ^ (-s) + (q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) (L s)
def EntireOfModular : Prop := RankinSelbergTheory.Part → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F), IsModularRepresentationForm W → Ent W
def LSeriesEqEulerProduct : Prop := GoodModelsExist → ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ v, Good W v → |(a W v : ℝ)| ≤ 2 * √(q v)) → Ent W → HasseWeil W
def Quad : Prop := ∀ (F : Type) [Field F] [NumberField F] (η : UC F), η.1.1 = 1 →
  (∀ᶠ v in cofinite, RamanujanSelberg.sat η v = {1} ∨ RamanujanSelberg.sat η v = {-1}) → (¬ ∀ᶠ v in cofinite, RamanujanSelberg.sat η v = {1}) →
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K), Module.finrank F K = 2 ∧
    ∀ᶠ v in cofinite, (v.asIdeal.map (algebraMap (𝓞 F) (𝓞 K))).IsPrime → RamanujanSelberg.sat η v = {-1}
def SatoTateOfModular : Prop := CyclicBaseChange.SatoTateGL2 → CyclicBaseChange.PrimeIdeal → RamanujanSelberg.Up → RamanujanSelberg.Dn → GoodModelsExist → WeightTwoIffInfinitesimalCharacter → Quad →
  ForAllTotallyRealCurves fun _ _ _ W => IsModularRepresentationForm W → ¬ IsOfCMType W → SatoTate W
def TextbookModularityOfMain : Prop := Main → (ForAllTotallyRealCurves fun _ _ _ W => TotallyRealEllipticStatement.Modular W) → TotallyRealEllipticStatement.Main
end TotallyRealModularity
end
end
section
open scoped Classical
open NumberField Filter Topology Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke UC)
noncomputable section
namespace TotallyRealModularity.SatoTateDeduction
variable {F : Type} [Field F] [NumberField F]

theorem q_pos (v : Pl F) : 0 < q v := by
  refine Nat.pos_of_ne_zero fun h => v.ne_bot ?_
  exact Ideal.absNorm_eq_zero_iff.1 h

theorem exists_sE_eq_pair_mul_eq_one (W : WeierstrassCurve F) (v : Pl F) : ∃ α β : ℂ, sE W v = {α, β} ∧ α * β = 1 ∧
    α + β = (a W v : ℂ) / (√(q v) : ℝ) := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = (a W v : ℂ) / (√(q v) : ℝ) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) (n := 2) two_pos
  have hab : (t + s) / 2 * ((t - s) / 2) = 1 := by
    linear_combination (-1 / 4 : ℂ) * hs
  have hsum : (t + s) / 2 + (t - s) / 2 = t := by ring
  refine ⟨(t + s) / 2, (t - s) / 2, ?_, hab, by rw [hsum, ht]⟩
  have hp : (X ^ 2 - C ((a W v : ℂ) / (√(q v) : ℝ)) * X + 1 : ℂ[X]) =
      (X - C ((t + s) / 2)) * (X - C ((t - s) / 2)) := by
    have h1 : (1 : ℂ[X]) = C ((t + s) / 2) * C ((t - s) / 2) := by rw [← C_mul, hab, C_1]
    rw [← ht, h1]
    nth_rw 1 [← hsum]
    rw [C_add]; ring
  rw [sE, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem twist {W : WeierstrassCurve F} {v : Pl F} {c : ℂ} (h : (sE W v).map (c * ·) = sE W v) :
    c = 1 ∨ c = -1 ∧ a W v = 0 := by
  obtain ⟨α, β, hs, hp, ht⟩ := exists_sE_eq_pair_mul_eq_one W v
  rw [hs] at h
  have h1 := congrArg Multiset.sum h
  have h2 := congrArg Multiset.prod h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.prod_cons, Multiset.prod_singleton] at h1 h2
  have h3 : c ^ 2 = 1 := by linear_combination h2 - (c ^ 2 - 1) * hp
  have h5 : (c - 1) * (c + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h5 with h4 | h4
  · exact Or.inl (sub_eq_zero.1 h4)
  · have hc : c = -1 := eq_neg_of_add_eq_zero_left h4
    refine Or.inr ⟨hc, ?_⟩
    rw [hc] at h1
    have h6 : α + β = 0 := by linear_combination (-1 / 2 : ℂ) * h1
    rw [h6] at ht
    have hq : ((√(q v) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast q_pos v))
    have h7 : (a W v : ℂ) = 0 := by
      rcases div_eq_zero_iff.1 ht.symm with h | h
      · exact h
      · exact absurd h hq
    exact_mod_cast h7

theorem ncard_diff {ι : Type} {S T B : Set ι} (hS : S.Finite) (hT : T.Finite) (hB : B.Finite)
    (h1 : S ⊆ T ∪ B) (h2 : T ⊆ S ∪ B) : |(S.ncard : ℝ) - T.ncard| ≤ B.ncard := by
  have a1 : S.ncard ≤ T.ncard + B.ncard := (Set.ncard_le_ncard h1 (hT.union hB)).trans (Set.ncard_union_le _ _)
  have a2 : T.ncard ≤ S.ncard + B.ncard := (Set.ncard_le_ncard h2 (hS.union hB)).trans (Set.ncard_union_le _ _)
  have b1 : (S.ncard : ℝ) ≤ T.ncard + B.ncard := by exact_mod_cast a1
  have b2 : (T.ncard : ℝ) ≤ S.ncard + B.ncard := by exact_mod_cast a2
  rw [abs_le]; constructor <;> linarith

theorem tend_aux {D N M : ℕ → ℝ} {L B : ℝ} (hD : Tendsto D atTop atTop)
    (hN : Tendsto (fun X => N X / D X) atTop (𝓝 L)) (hb : ∀ᶠ X in atTop, |N X - M X| ≤ B) :
    Tendsto (fun X => M X / D X) atTop (𝓝 L) := by
  have h0 : Tendsto (fun X => (N X - M X) / D X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hD.const_div_atTop B)
    filter_upwards [hb, hD.eventually_gt_atTop 0] with X h1 h2
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2]
    exact div_le_div_of_nonneg_right h1 h2.le
  have := hN.sub h0
  simp only [sub_zero] at this
  refine this.congr fun X => ?_
  ring

theorem log_top : Tendsto (fun X : ℝ => X / Real.log X) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
  refine h0.inv_tendsto_nhdsGT_zero.congr fun x => ?_
  simp only [Pi.inv_apply, inv_div]

theorem q_le (v : Pl F) (X : ℕ) : RamanujanSelberg.q v ≤ (X : ℝ) ↔ q v ≤ X := Nat.cast_le (α := ℝ)

theorem set_q (X : ℕ) : {v : Pl F | RamanujanSelberg.q v ≤ (X : ℝ)} = {v : Pl F | q v ≤ X} := by
  ext v
  exact q_le v X

theorem den_top (hPI : CyclicBaseChange.PrimeIdeal) (F : Type) [Field F] [NumberField F] :
    Tendsto (fun X : ℕ => ({v : Pl F | q v ≤ X}.ncard : ℝ)) atTop atTop := by
  have h := (hPI F).pos_mul_atTop one_pos log_top
  have h2 : Tendsto (fun X : ℝ => ({v : Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℝ)) atTop atTop := by
    refine h.congr' ?_
    filter_upwards [log_top.eventually_gt_atTop 0] with X hX
    exact div_mul_cancel₀ _ hX.ne'
  refine (h2.comp tendsto_natCast_atTop_atTop).congr fun X => ?_
  simp only [Function.comp, set_q]

variable {W : WeierstrassCurve F} {f : RamanujanSelberg.Form F}

theorem not_dihedral_of_not_cmType (hDn : RamanujanSelberg.Dn) (hQ : Quad) (hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v))
    (hg : ∀ᶠ v in cofinite, Good W v) (hCM : ¬ IsOfCMType W) : ¬ CyclicBaseChange.Dihedral f := by
  rintro ⟨η, h1, hne, hη⟩
  obtain ⟨ρ, hρ1, hρ, -⟩ := hDn F η
  obtain ⟨ρf, -, hρf, -⟩ := hDn F f
  have key : ∀ᶠ v in cofinite, ∃ c, RamanujanSelberg.Sat v η.φ {c} ∧ RamanujanSelberg.sat ρ v = {c} ∧ (c = 1 ∨ c = -1 ∧ a W v = 0) := by
    filter_upwards [hη, hg] with v ⟨A, c, hA, hc, hm⟩ hgv
    have hAe : A = sE W v := by rw [← (hρf v A hA).2, (hρf v _ (hsat v hgv)).2]
    rw [hAe] at hm
    exact ⟨c, hc, (hρ v _ hc).2, twist hm⟩
  obtain ⟨K, i1, i2, i3, hfr, hK⟩ := hQ F ρ (hρ1.trans h1)
    (key.mono fun v ⟨c, _, h2, h3⟩ => by
      rcases h3 with rfl | ⟨rfl, -⟩
      · exact Or.inl h2
      · exact Or.inr h2)
    (fun h => hne ((h.and key).mono fun v ⟨h0, c, h1, h2, _⟩ => by
      rw [h2] at h0
      rwa [Multiset.singleton_inj.1 h0] at h1))
  refine hCM ⟨K, i1, i2, i3, hfr, ?_⟩
  refine (Filter.eventually_cofinite.1 (hK.and key)).subset ?_
  rintro v ⟨hi, ha⟩ ⟨h0, c, -, h2, h3⟩
  have hc : c = -1 := by
    have := h0 hi
    rw [h2] at this
    exact Multiset.singleton_inj.1 this
  rcases h3 with rfl | ⟨-, h3⟩
  · norm_num at hc
  · exact ha h3

theorem cenOrd (hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v))
    (hg : ∀ᶠ v in cofinite, Good W v) : CyclicBaseChange.CenOrd f 1 := by
  refine ⟨one_pos, fun j => ⟨fun _ => one_dvd j, fun _ => ?_⟩⟩
  filter_upwards [hg] with v hv
  obtain ⟨α, β, hs, hp, -⟩ := exists_sE_eq_pair_mul_eq_one W v
  exact ⟨α, β, hs ▸ hsat v hv, by rw [hp, one_pow]⟩

theorem good_iff (hDn : RamanujanSelberg.Dn) (hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v)) {v : Pl F} (hv : Good W v) (x y : ℝ) :
    (∃ α β, RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = (1 : ℂ) ^ 2 ∧ ∃ t ∈ Set.Icc x y, α + β = 1 * ((t : ℝ) : ℂ)) ↔
      (a W v : ℝ) / √(q v) ∈ Set.Icc x y := by
  obtain ⟨ρf, -, hρf, -⟩ := hDn F f
  obtain ⟨α, β, hs, hp, ht⟩ := exists_sE_eq_pair_mul_eq_one W v
  have hc : (a W v : ℂ) / (√(q v) : ℝ) = (((a W v : ℝ) / √(q v) : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rintro ⟨α', β', h1, -, t, ht', h3⟩
    have h4 : ({α', β'} : Multiset ℂ) = {α, β} := by
      rw [← hs, ← (hρf v _ h1).2, (hρf v _ (hsat v hv)).2]
    have h5 := congrArg Multiset.sum h4
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at h5
    rw [h3, ht, hc, one_mul] at h5
    rwa [← Complex.ofReal_injective h5]
  · intro h
    exact ⟨α, β, hs ▸ hsat v hv, by rw [hp, one_pow], _, h, by rw [ht, hc, one_mul]⟩

end TotallyRealModularity.SatoTateDeduction
namespace TotallyRealModularity
open SatoTateDeduction
theorem stOf : SatoTateOfModular := by
  intro hST hPI hUp hDn hGM hI2 hQ F _ _ _ W _ hM hCM
  obtain ⟨π, hw, hπ⟩ := hM
  obtain ⟨f, hn, hs, hinf⟩ := hUp F ⟨⟨2, π⟩, two_pos, hw.1⟩
  have hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v) := fun v hv => by
    have := hs v (hπ v hv).1
    rwa [show RamanujanSelberg.satR π v = sE W v from (hπ v hv).2] at this
  have hg : ∀ᶠ v in cofinite, Good W v := (hGM F W).2
  have hU : CyclicBaseChange.Unr f := hg.mono fun v hv => ⟨_, hsat v hv⟩
  have hτ : ∃ τ s t, RamanujanSelberg.HasInfinitesimalCharacter (τ : F →+* ℂ) f.φ {s, t} ∧ s ≠ t := by
    let τ : F →+* ℂ := (Classical.arbitrary (InfinitePlace F)).embedding
    refine ⟨τ, 1 / 2, -1 / 2, ?_, by norm_num⟩
    have := hinf τ
    rwa [show π.inf τ = {1 / 2, -1 / 2} from (hI2 F π hw.1).1 hw τ] at this
  have hfull := (hST F (Or.inl inferInstance) f hn hU (not_dihedral_of_not_cmType hDn hQ hsat hg hCM) hτ).2.2
  intro x y hx hxy hy
  have hd := hfull 1 (cenOrd hsat hg) 1 (by norm_num) x y hx hxy hy
  have hd2 := hd.comp tendsto_natCast_atTop_atTop
  have hD := den_top hPI F
  have hB : {v : Pl F | ¬ Good W v}.Finite := Filter.eventually_cofinite.1 hg
  rw [Nat.cast_one, inv_one, one_mul] at hd2
  refine tend_aux (N := fun X : ℕ => ({v : Pl F | q v ≤ X ∧ ∃ α β, RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = (1 : ℂ) ^ 2 ∧
    ∃ t ∈ Set.Icc x y, α + β = 1 * ((t : ℝ) : ℂ)}.ncard : ℝ)) (B := ({v : Pl F | ¬ Good W v}.ncard : ℝ)) hD ?_ ?_
  · refine hd2.congr fun X => ?_
    simp only [Function.comp, q_le]
  · filter_upwards [hD.eventually_gt_atTop 0] with X hX
    have hfin : {v : Pl F | q v ≤ X}.Finite := Set.finite_of_ncard_pos (by exact_mod_cast hX)
    refine ncard_diff (hfin.subset fun v h => h.1) (hfin.subset fun v h => h.1) hB ?_ ?_
    · rintro v ⟨h1, h2⟩
      by_cases hv : Good W v
      · exact Or.inl ⟨h1, hv, (good_iff hDn hsat hv x y).1 h2⟩
      · exact Or.inr hv
    · rintro v ⟨h1, h2, h3⟩
      exact Or.inl ⟨h1, (good_iff hDn hsat h2 x y).2 h3⟩
end TotallyRealModularity
end
end
section
open Filter Topology Finset LSeries ArithmeticFunction NumberField
noncomputable section
namespace TotallyRealModularity.HasseBoundPowerSeries
lemma coe_prod {ι : Type} (f : ι → ArithmeticFunction ℤ) (T : Finset ι) :
    ((∏ i ∈ T, f i : ArithmeticFunction ℤ) : ComplexArithmeticFunction) = ∏ i ∈ T, (f i : ComplexArithmeticFunction) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [prod_insert hi, prod_insert hi, intCoe_mul, ih]
lemma coe_ps {q : ℕ} (hq : 1 < q) (p : PowerSeries ℤ) :
    ((ofPowerSeries q p : ArithmeticFunction ℤ) : ComplexArithmeticFunction) = ofPowerSeries q (p.map (Int.castRingHom ℂ)) := by
  ext n
  by_cases hn : ∃ k, q ^ k = n
  · obtain ⟨k, rfl⟩ := hn
    simp [ofPowerSeries_apply_pow hq]
  · rw [intCoe_apply, ofPowerSeries_apply hq, ofPowerSeries_apply hq, Function.extend_apply' _ _ _ hn,
      Function.extend_apply' _ _ _ hn]
    simp
lemma map_inv (x y : ℤ) {α β : ℂ} (h1 : α + β = x) (h2 : α * β = y) :
    (PowerSeries.invOfUnit ((1 - Polynomial.C x * Polynomial.X + Polynomial.C y * Polynomial.X ^ 2 : Polynomial ℤ) :
      PowerSeries ℤ) 1).map (Int.castRingHom ℂ) = geo α * geo β := by
  have := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (PowerSeries.invOfUnit_mul
    ((1 - Polynomial.C x * Polynomial.X + Polynomial.C y * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) 1 (by simp))
  rw [map_mul] at this
  generalize PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.invOfUnit _ _) = J at this ⊢
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_one, map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_C,
    PowerSeries.map_X] at this
  rw [eq_intCast, eq_intCast, ← h1, ← h2, map_add, map_mul] at this
  linear_combination (geo α * geo β) * this + (J * geo β * (1 - PowerSeries.C β * PowerSeries.X)) * geo_mul α * (-1)
    + J * geo_mul β * (-1)
lemma roots (x r : ℝ) (hr : 0 ≤ r) (h : |x| ≤ 2 * √r) :
    ∃ α β : ℂ, α + β = x ∧ α * β = r ∧ ‖α‖ = √r ∧ ‖β‖ = √r := by
  have h1 : x ^ 2 ≤ 4 * r := by
    have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    rw [mul_pow, Real.sq_sqrt hr] at this; linarith
  have h2 := Real.sq_sqrt (show 0 ≤ r - x ^ 2 / 4 by linarith)
  refine ⟨⟨x / 2, √(r - x ^ 2 / 4)⟩, ⟨x / 2, -√(r - x ^ 2 / 4)⟩, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp <;> nlinarith
  · rw [Complex.norm_def, Complex.normSq_mk]; congr 1; nlinarith
  · rw [Complex.norm_def, Complex.normSq_mk]; congr 1; nlinarith

variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
lemma cq (v : Pl F) : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) = q v := AutomorphyLiftingStatement.card_res v
lemma q2 (v : Pl F) : 2 ≤ q v := DirichletSeriesPositivity.two_le_norm F v
def ps (v : Pl F) : PowerSeries ℤ :=
  (W.baseChange (v.adicCompletion F)).localPowerSeries (v.adicCompletionIntegers F)
lemma LFunction_eq_eulerProduct : W.LFunction = eulerProduct fun v => ofPowerSeries (q v) (ps W v) := by
  simp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, cq, ps]
lemma loc (v : Pl F) (h : Good W v → |(a W v : ℝ)| ≤ 2 * √(q v)) : ∃ α β : ℂ,
    (ps W v).map (Int.castRingHom ℂ) = geo α * geo β ∧ ‖α‖ ≤ √(q v) ∧ ‖β‖ ≤ √(q v) ∧
    (Good W v → α + β = a W v ∧ α * β = q v) ∧ (¬ Good W v → (‖α‖ = 1 ∨ α = 0) ∧ β = 0) := by
  have h1 : (1 : ℝ) ≤ √(q v) := Real.one_le_sqrt.2 (by exact_mod_cast (q2 v).trans' one_le_two)
  unfold ps WeierstrassCurve.localPowerSeries WeierstrassCurve.localPolynomial
  split_ifs with g g1 g2
  · obtain ⟨α, β, e1, e2, e3, e4⟩ := roots _ _ (Nat.cast_nonneg _) (h g)
    refine ⟨α, β, ?_, e3.le, e4.le, fun _ => ⟨by simpa using e1, by simpa using e2⟩, fun n => (n g).elim⟩
    rw [cq]
    exact map_inv (a W v) (q v) (by simpa using e1) (by simpa using e2)
  · exact ⟨1, 0, by simpa using map_inv 1 0 (α := 1) (β := 0) (by simp) (by simp), by simpa using h1, by simp,
      fun n => (g n).elim, by simp⟩
  · exact ⟨-1, 0, by simpa using map_inv (-1) 0 (α := -1) (β := 0) (by simp) (by simp), by simpa using h1, by simp,
      fun n => (g n).elim, by simp⟩
  · exact ⟨0, 0, by simpa using map_inv 0 0 (α := 0) (β := 0) (by simp) (by simp), by simp, by simp,
      fun n => (g n).elim, by simp⟩
lemma nq (v : Pl F) (s : ℂ) : ‖(q v : ℂ) ^ (-s)‖ = (q v : ℝ) ^ (-s.re) := by
  rw [Complex.norm_natCast_cpow_of_pos (by have := q2 v; omega), Complex.neg_re]
lemma euler {α β : Pl F → ℂ} (h : ∀ v, (ps W v).map (Int.castRingHom ℂ) = geo (α v) * geo (β v))
    (ha : ∀ v, ‖α v‖ ≤ √(q v)) (hb : ∀ v, ‖β v‖ ≤ √(q v)) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (fun v => ((1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)))⁻¹) (W.LSeries s) := by
  have hq : ∀ v : Pl F, 1 < q v := q2
  have hq' : ∀ v : Pl F, (2 : ℝ) ≤ q v := fun v => by exact_mod_cast q2 v
  let ρ : Pl F → ℝ := fun v => (q v : ℝ) ^ (-(s.re - 1 / 2))
  have r1 : ∀ v, ρ v ≤ 1 / 2 := fun v => by
    refine (Real.rpow_le_rpow_of_exponent_le (z := -1) (by linarith [hq' v]) (by linarith)).trans ?_
    rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ two_pos (hq' v)
  have r2 : ∀ v (x : ℂ), ‖x‖ ≤ √(q v) → ‖x * (q v : ℂ) ^ (-s)‖ ≤ ρ v := fun v x hx => by
    rw [norm_mul, nq]
    refine (mul_le_mul_of_nonneg_right hx (by positivity)).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith [hq' v])]
    congr 1; ring
  have r3 : Summable ρ := (DirichletSeriesPositivity.ideal_summable F (by linarith)).comp_injective (i := fun v : Pl F => v.asIdeal)
    fun _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h
  have : Northcott (q : Pl F → ℕ) := ⟨fun b => (Ideal.finite_setOfPred_absNorm_le b).preimage
    (f := fun v : Pl F => v.asIdeal) fun _ _ _ _ h => IsDedekindDomain.HeightOneSpectrum.ext h⟩
  have ba := fun v => bd_geo (hq v) (r2 v _ (ha v)) (r1 v)
  have bb := fun v => bd_geo (hq v) (r2 v _ (hb v)) (r1 v)
  have := hasProd_euler (s := s) (F := fun v => ofPowerSeries (q v) (geo (α v)) * ofPowerSeries (q v) (geo (β v)))
    (fun v => ((ba v).mul_sub (bb v)).mono (d := 6 * ρ v) (by nlinarith [r1 v, (ba v).nn])) (r3.mul_left 6)
    (W.LFunction : ComplexArithmeticFunction) fun n => by
      filter_upwards [tendsTo_eulerProduct_ofPowerSeries q (ps W)
        (fun v => by simp [ps, WeierstrassCurve.localPowerSeries]) n] with T hT
      rw [intCoe_apply, LFunction_eq_eulerProduct, ← hT, ← intCoe_apply, coe_prod]
      simp only [coe_ps (hq _), h, map_mul]
  refine HasProd.congr_fun (this : HasProd _ (W.LSeries s)) fun v => Eq.symm ?_
  rw [LSeries_mul' (ba v).of_sub.sm (bb v).of_sub.sm, LSeries_geometric_factor (hq v) (by linarith [r1 v, r2 v _ (ha v)]),
    LSeries_geometric_factor (hq v) (by linarith [r1 v, r2 v _ (hb v)]), mul_inv]
end TotallyRealModularity.HasseBoundPowerSeries
namespace TotallyRealModularity
open HasseBoundPowerSeries
theorem hw2 : LSeriesEqEulerProduct := by
  intro gm F _ _ W _ hb ent
  refine ⟨ent, ?_⟩
  have fin : {v | ¬ Good W v}.Finite := (gm F W).2
  obtain ⟨L, hL, hP⟩ := ent fin.toFinset (by simp)
  choose α β h ha hb hg hn using fun v => loc W v (hb v)
  have q0 : ∀ v : Pl F, (q v : ℂ) ≠ 0 := fun v => by have := q2 v; exact_mod_cast (by omega)
  have d : ∀ v : Pl F, Differentiable ℂ fun s : ℂ => (1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)) :=
    fun v => by
      have : Differentiable ℂ fun s : ℂ => (q v : ℂ) ^ (-s) := differentiable_id.neg.const_cpow (.inl (q0 v))
      fun_prop
  refine ⟨fun s => (∏ v ∈ fin.toFinset, ((1 - α v * (q v : ℂ) ^ (-s)) * (1 - β v * (q v : ℂ) ^ (-s)))⁻¹) * L s,
    fun x => ?_, fun x hx => ?_, fun s hs => ?_⟩
  · exact (MeromorphicAt.fun_prod fun v _ => ((d v).analyticAt x).meromorphicAt.inv).mul
      (hL.analyticAt x).meromorphicAt
  · refine (DifferentiableAt.mul (DifferentiableAt.fun_finsetProd fun v hv => (d v x).inv ?_)
      (hL x)).differentiableWithinAt
    obtain ⟨h1, h2⟩ := hn v (by simpa using hv)
    rw [h2, zero_mul, sub_zero, mul_one, sub_ne_zero]
    rcases h1 with h1 | h1
    · intro e
      have := congrArg norm e
      rw [norm_mul, h1, nq, norm_one, one_mul, ← Real.rpow_zero (q v),
        Real.rpow_right_inj (by exact_mod_cast (q2 v).trans_lt' two_pos) (by exact_mod_cast Nat.ne_of_gt (q2 v))] at this
      exact hx (by linarith)
    · simp [h1]
  · refine ((fin.toFinset.hasProd _).mul_compl ?_).unique (euler W h ha hb hs)
    refine HasProd.congr_fun (hP s hs) fun v => Eq.symm ?_
    obtain ⟨e1, e2⟩ := hg v.1 (by simpa using v.2)
    have : (q v.1 : ℂ) ^ (1 - 2 * s) = q v.1 * ((q v.1 : ℂ) ^ (-s)) ^ 2 := by
      rw [show 1 - 2 * s = 1 + (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_add _ _ (q0 _), Complex.cpow_one,
        Complex.cpow_nat_mul]
    simp only [Function.comp]
    rw [this, ← e1, ← e2]
    congr 1; ring
end TotallyRealModularity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
noncomputable section
namespace TotallyRealModularity.ModularityQuadraticParameters

theorem sqrt_ne {Q : ℕ} (hQ : 0 < Q) : (((√Q : ℝ)) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < √Q := Real.sqrt_pos.2 (by exact_mod_cast hQ)
  exact_mod_cast this.ne'

theorem sqrt_sq {Q : ℕ} : (((√Q : ℝ)) : ℂ) * ((√Q : ℝ) : ℂ) = Q := by
  have : √(Q : ℝ) * √Q = Q := Real.mul_self_sqrt (by positivity)
  exact_mod_cast this

theorem hs_quad {Q : ℕ} (hQ : 0 < Q) (t : ℂ) :
    hs Q (X ^ 2 - C (t / (√Q : ℝ)) * X + 1 : ℂ[X]).roots = X ^ 2 - C t * X + C (Q : ℂ) := by
  set c : ℂ := t / (√Q : ℝ) with hc
  set f : ℂ[X] := X ^ 2 - C c * X + 1 with hf
  have hd : f.natDegree = 2 := by rw [hf]; compute_degree!
  have hm : f.Monic := by rw [hf]; monicity!
  have hsp : f.Splits := IsAlgClosed.splits f
  have hcard : Multiset.card f.roots = 2 := by rw [← hsp.natDegree_eq_card_roots, hd]
  obtain ⟨r, r', e⟩ := Multiset.card_eq_two.1 hcard
  have hp : f = (X - C r) * (X - C r') := by
    have := hsp.eq_prod_roots_of_monic hm
    rw [e] at this
    simpa using this
  have hp' : (X ^ 2 - C c * X + 1 : ℂ[X]) = X ^ 2 - C (r + r') * X + C (r * r') := by
    rw [← hf, hp]; simp only [C_add, C_mul]; ring
  have h1 : r + r' = c := by
    have := congrArg (fun p : ℂ[X] => p.coeff 1) hp'
    simp [coeff_one, coeff_C] at this
    linear_combination this
  have h0 : r * r' = 1 := by
    have := congrArg (fun p : ℂ[X] => p.coeff 0) hp
    simpa [hf] using this.symm
  have hs0 := sqrt_ne hQ
  have ht : t = (√Q : ℝ) * (r + r') := by rw [h1, hc]; field_simp
  rw [e, hs]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  have hq : (Q : ℂ) = ((√Q : ℝ) * r) * ((√Q : ℝ) * r') := by
    rw [mul_mul_mul_comm, sqrt_sq, h0, mul_one]
  rw [ht, hq]
  simp only [C_add, C_mul]; ring

theorem hs_inj {Q : ℕ} (hQ : 0 < Q) {s s' : Multiset ℂ} (h : hs Q s = hs Q s') : s = s' := by
  have e : ∀ u : Multiset ℂ, (hs Q u).roots = u.map fun α => ((√Q : ℝ) : ℂ) * α := fun u => by
    have : hs Q u = ((u.map fun α => ((√Q : ℝ) : ℂ) * α).map fun a => X - C a).prod := by
      rw [hs, Multiset.map_map]; rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have := congrArg roots h
  rw [e, e] at this
  exact Multiset.map_injective (mul_right_injective₀ (sqrt_ne hQ)) this

section
variable {F K : Fld} [NumberField F] [NumberField K] {l : ℕ} [Fact l.Prime]

theorem q_pl_eq_qq (P : Ideal Zb) (hP : P.IsMaximal) : q (pl F P hP) = GaloisComparison.qq F P := rfl

theorem residueNorm_pos (P : Ideal Zb) (hP : P.IsMaximal) : 0 < GaloisComparison.qq F P := by
  have := hP
  exact Nat.zero_lt_of_lt (WeilDeligneTheory.one_lt_residueCard₁₃ F P)

theorem hs_sE_eq_map_HE (W : WeierstrassCurve F) (P : Ideal Zb) (hP : P.IsMaximal) :
    hs (GaloisComparison.qq F P) (sE W (pl F P hP)) = (HeckePolynomialOfCurve W P hP).map (Int.castRingHom ℂ) := by
  rw [sE, q_pl_eq_qq, hs_quad (residueNorm_pos P hP)]
  simp [HeckePolynomialOfCurve]

theorem frob_eq (ι : Ql l ≃+* ℂ) (W : WeierstrassCurve F) {R : Rep 2 (Ol l)} (hE : IsEllipticCurveGaloisRep W R) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hG : Good W (pl F P hP)) :
    UnramifiedWithFrobeniusCharpoly ι F P R (hs (GaloisComparison.qq F P) (sE W (pl F P hP))) := by
  refine ⟨(hE.2 P hP hl hG).1, fun φ hφ => ?_⟩
  have h := (hE.2 P hP hl hG).2 φ hφ
  rw [hs_sE_eq_map_HE]
  have e : (gen R φ⁻¹).val.charpoly = (R φ⁻¹).val.charpoly.map (algebraMap (Ol l) (Ql l)) :=
    Matrix.charpoly_map (R φ⁻¹).val (algebraMap (Ol l) (Ql l))
  rw [e, h, Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem sphericalWithParameterAt_of_frobenius_poly (ι : Ql l ≃+* ℂ) (W : WeierstrassCurve F) {R : Rep 2 (Ol l)} (hE : IsEllipticCurveGaloisRep W R) (hFK : F ≤ K)
    {π : Cusp K (Fin 2)} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hG : Good W (pl F P hP))
    (hloc : loc F P ≤ Gal K) (hS : Sph π P) (hF : UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP)) : SphericalWithParameterAt F (sE W) π P hP := by
  refine ⟨hS, ?_⟩
  have := hP
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hq : GaloisComparison.qq K P = GaloisComparison.qq F P := PolarisedDeformation.ke.residueCard_eq_of_decomposition_eq inferInstance inferInstance hP
    (le_antisymm (inf_le_inf_left _ (Gal_anti hFK)) fun g hg => ⟨hg.1, hloc hg⟩)
  have hK : IsFrob K P φ := ⟨hloc ⟨frob_Dec hφ, hφ.1⟩, fun x => by
    have := hφ.2 x
    rw [show Nat.card (𝓞 K ⧸ P.under (𝓞 K)) = Nat.card (𝓞 F ⧸ P.under (𝓞 F)) from hq]
    exact this⟩
  have h1 := hF.2 φ hK
  rw [(frob_eq ι W hE hP hl hG).2 φ hφ] at h1
  have h2 : hp2 π P hP = hs (GaloisComparison.qq F P) (AutomorphicTensorProduct.sat (π.loc (pt K P hP).v)) := by rw [← hq]; rfl
  rw [h2] at h1
  exact (hs_inj (residueNorm_pos P hP) h1).symm

theorem pl_smul_of_mem_gal {g : G} (hg : g ∈ Gal F) {P : Ideal Zb} (hP : P.IsMaximal) (h' : (g • P).IsMaximal) :
    pl F (g • P) h' = pl F P hP :=
  IsDedekindDomain.HeightOneSpectrum.ext (Same.under ⟨g, hg, rfl⟩).symm

omit [NumberField F] in
theorem nat_smul {g : G} (hg : g ∈ Gal F) {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∉ P) : (n : Zb) ∉ g • P := fun h' =>
  h ((nat_mem_under F P n).1 ((Same.under ⟨g, hg, rfl⟩ : (P.under (𝓞 F)) = _) ▸ (nat_mem_under F _ n).2 h'))

theorem irr_mono {m : ℕ} {A : Type} [Field A] {H H' : Subgroup G} (h : H ≤ H') {r : Rep m A} (hr : Irr H r) :
    Irr H' r := fun V hV => hr V fun g hg => hV g (h hg)
end
section
variable {F : Fld} [NumberField F]

theorem off_good (gm : GoodModelsExist) (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → Good W (pl F P hP) := by
  obtain ⟨B, hB⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := F) (Filter.eventually_cofinite.1 (gm F W).2)
  exact ⟨B, fun P hP o => not_not.1 (hB P hP o)⟩

theorem not_mem_and_off_of_off_insert {l : ℕ} (hl : l.Prime) {B : Finset ℕ} {P : Ideal Zb} (o : Off (insert l B) P) : (l : Zb) ∉ P ∧ Off B P :=
  ⟨o l (Finset.mem_insert_self _ _) hl, fun p hp => o p (Finset.mem_insert_of_mem hp)⟩

theorem off_union {B B' : Finset ℕ} {P : Ideal Zb} (o : Off (B ∪ B') P) : Off B P ∧ Off B' P :=
  ⟨fun p hp => o p (Finset.mem_union_left _ hp), fun p hp => o p (Finset.mem_union_right _ hp)⟩

theorem irrD (gm : GoodModelsExist) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (W : WeierstrassCurve F) [W.IsElliptic]
    {R : Rep 2 (Ol l)} (hE : IsEllipticCurveGaloisRep W R) (hI : Irr (Gal F) (red R)) : HasIrreducibleReduction F (sE W) ι R := by
  obtain ⟨B, hB⟩ := off_good gm W
  refine ⟨hE.1, hI, insert l B, fun P hP o => ?_⟩
  obtain ⟨h1, h2⟩ := not_mem_and_off_of_off_insert (Fact.out) o
  exact frob_eq ι W hE hP h1 (hB P hP h2)

theorem potentialModularitySplitPlaces_of_inputs (gm : GoodModelsExist) (st : Setup) {C : ℕ} (hC : ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (K E₀ : Fld) [NumberField K]
    (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) (ι : Ql l ≃+* ℂ), CompatibleSystemChainData C K E₀ U R S →
    ∃ π : Cusp K (Fin 2), Lev U π ∧ ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → UnramifiedWithFrobeniusCharpoly ι K P R (hp2 π P hP))
    (hT : TR F) (W : WeierstrassCurve F) [W.IsElliptic] : PotentialModularitySplitPlaces F (Good W) (sE W) := by
  intro Z hZ
  obtain ⟨l, l', i1, i2, K, E₀, U, R, S, hFK, hE, hc, hz⟩ := st C F W Z hT hZ
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hc.bs.1.1 }
  obtain ⟨π, hL, hF⟩ := hC l l' K E₀ U R S ι hc
  obtain ⟨B₁, hB₁⟩ := hc.lv.1.fin
  obtain ⟨B₂, hB₂⟩ := off_good gm W
  have key : ∀ P hP, P ∉ U → (l : Zb) ∉ P → Dec P ≤ Gal E₀ → Good W (pl F P hP) → loc F P ≤ Gal K →
      SphericalWithParameterAt F (sE W) π P hP := fun P hP hU hl hD hG hloc =>
    sphericalWithParameterAt_of_frobenius_poly ι W hE hFK hP hl hG hloc (hL.2.1 P hP hU) (hF P hP hU hl hD)
  obtain ⟨-, ⟨d, δ, hd, hδ, hE₀⟩, -, -⟩ := hc.bs
  refine ⟨K, E₀, inferInstance, π, insert l (B₁ ∪ B₂), hFK, hc.bs.1, ⟨d, δ, by omega, hδ, hE₀⟩, hL.1.1, ?_, ?_⟩
  · intro P hP o hD
    obtain ⟨h1, h2⟩ := not_mem_and_off_of_off_insert (Fact.out) o
    obtain ⟨h3, h4⟩ := off_union h2
    rw [Gal_sup] at hD
    exact key P hP (fun hU => hB₁ P hU h3) h1 (hD.trans inf_le_right) (hB₂ P hP h4)
      (inf_le_left.trans (hD.trans inf_le_left))
  · intro P hPZ g hg
    obtain ⟨hl, hzz⟩ := hz P hPZ
    obtain ⟨hD, hloc, hU⟩ := hzz g hg
    refine ⟨?_, fun hP' => ?_⟩
    · rw [Gal_sup]; exact le_inf hloc (inf_le_left.trans hD)
    · obtain ⟨hP, hG⟩ := hZ P hPZ
      exact key _ hP' hU (nat_smul hg hl) hD (by rw [pl_smul_of_mem_gal hg hP hP']; exact hG) hloc
end
end TotallyRealModularity.ModularityQuadraticParameters
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
noncomputable section
namespace TotallyRealModularity
namespace ModularityQuadraticParameters
variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]

def pull (σ : k ≃+* F) (v : Pl F) : Pl k where
  asIdeal := v.asIdeal.comap (RingOfIntegers.mapRingHom (σ : k →+* F))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro h
    have hm : RingOfIntegers.mapRingHom (σ.symm : F →+* k) x ∈ v.asIdeal.comap (RingOfIntegers.mapRingHom (σ : k →+* F)) := by
      rw [Ideal.mem_comap]
      convert hx
      ext; simp
    rw [h, Ideal.mem_bot] at hm
    apply h0
    ext
    have := congrArg (fun y : 𝓞 k => ((y : k))) hm
    simpa using this

theorem mem_pull (σ : k ≃+* F) (v : Pl F) (x : 𝓞 k) :
    x ∈ (pull σ v).asIdeal ↔ RingOfIntegers.mapRingHom (σ : k →+* F) x ∈ v.asIdeal := Iff.rfl

theorem sE_eq_of_q_eq_of_a_eq {W : WeierstrassCurve F} {W' : WeierstrassCurve k} {v : Pl F} {u : Pl k} (hq : q u = q v)
    (ha : a W' u = a W v) : sE W' u = sE W v := by
  rw [sE, sE, hq, ha]
end ModularityQuadraticParameters

theorem modFOf : ModFOf := by
  intro gm st ch eg F _ _ W _
  obtain ⟨C, hC⟩ := ch
  have hT : TR F := ⟨inferInstance, inferInstance⟩
  obtain ⟨l, l', i1, i2, K, E₀, U, R, S, hFK, hE, hc, -⟩ := st C F W ∅ hT (by simp)
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  have hI : Irr (Gal F) (red R) := ModularityQuadraticParameters.irr_mono
    (inf_le_left.trans (Gal_anti (hFK.trans le_sup_left))) hc.tg.1.big.1
  obtain ⟨π, hW, hM⟩ := eg F (Good W) (sE W) (gm F W).2 l ι R (ModularityQuadraticParameters.irrD gm ι W hE hI) (ModularityQuadraticParameters.potentialModularitySplitPlaces_of_inputs gm st hC hT W)
  refine ⟨π, hW, fun v hv => ?_⟩
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over F v
  have e' : pl F P hP = v := IsDedekindDomain.HeightOneSpectrum.ext e
  subst e'
  obtain ⟨⟨_, hS⟩, h⟩ := hM P hP hv
  exact ⟨hS, h⟩

theorem modTOf : ModTOf := by
  intro tr md gm gt inf mf F _ _ _ W _
  obtain ⟨f, k, _, _, _, x, s, σ, -, -, hk, -⟩ := md.1 ℚ F
  have : IsTotallyReal k := hk inferInstance
  obtain ⟨π, hW, hM⟩ := mf k (W.map (σ.symm : F →+* k))
  obtain ⟨p, hp, h⟩ := tr F k σ.symm
  obtain ⟨⟨⟨n, ρ⟩, hn, hu⟩, e, hi, hv⟩ := h ⟨⟨2, π⟩, two_pos, hW.1⟩
  have e' : n = 2 := e
  subst e'
  refine ⟨ρ, ?_, fun v hv' => ?_⟩
  · refine (inf F ρ hu).2 fun τ => ?_
    have h1 := hi (τ.comp (σ : k →+* F))
    have h2 : (τ.comp (σ : k →+* F)).comp (σ.symm : F →+* k) = τ := by ext; simp
    rw [h2] at h1
    exact h1.trans (((inf k π hW.1).1 hW) _)
  · have hiff := ModularityQuadraticParameters.mem_pull σ v
    obtain ⟨hq, hg⟩ := gt k F σ v (ModularityQuadraticParameters.pull σ v) hiff
    obtain ⟨b, hb⟩ := ((gm F W).1 v).1.1 hv'
    have hb1 := ((gm F W).1 v).2 b hb
    have hb2 := hg W b hb
    have g' := ((gm k (W.map (σ.symm : F →+* k))).1 (ModularityQuadraticParameters.pull σ v))
    have hb3 := g'.2 b hb2
    obtain ⟨hS, hs⟩ := hM _ (g'.1.2 ⟨b, hb2⟩)
    have hpv : p (ModularityQuadraticParameters.pull σ v) = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp, ModularityQuadraticParameters.mem_pull]
      have : RingOfIntegers.mapRingHom (σ : k →+* F) (RingOfIntegers.mapRingHom (σ.symm : F →+* k) y) = y := by
        ext; simp
      rw [this]
    have h3 := hv (ModularityQuadraticParameters.pull σ v)
    rw [hpv] at h3
    refine ⟨h3.1.2 hS, ?_⟩
    have h4 := h3.2.1 hS
    exact h4.trans (hs.trans (ModularityQuadraticParameters.sE_eq_of_q_eq_of_a_eq hq (hb3.symm.trans hb1)))

end TotallyRealModularity
end
end
section
open Matrix Filter Topology MeasureTheory Function
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Lo
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc GT
variable {H : Type} [Group H] {j j' : G2 ℝ →* H} {φ ψ : H → ℂ}
abbrev rot (θ : ℝ) : G2 ℝ := ex !![0, 1; -1, 0] θ
theorem sm (h : SmoothAt j φ) (g) : SmoothG fun x => φ (g * j x) := h g
theorem lie_mul_eq_lD (X g x) : lie j X φ (g * j x) = lD X (fun x => φ (g * j x)) x := by
  simp only [lie, lieDerivativeAlong, map_mul, mul_assoc, MonoidHom.id_apply]; rfl
theorem lie_one (X g) : lie j X φ g = lD X (fun x => φ (g * j x)) 1 := by rw [← lie_mul_eq_lD, map_one, mul_one]
theorem sa_lie (h : SmoothAt j φ) (X) : SmoothAt j (lie j X φ) := fun g => by
  have := smoothG_lieDerivative (sm h g) X
  rw [← funext (lie_mul_eq_lD X g)] at this; exact this
theorem der (h : SmoothAt j φ) (X g t) :
    HasDerivAt (fun t => φ (g * j (ex X t))) (lie j X φ (g * j (ex X t))) t := by
  have := LocalHarmonicAnalysis.Lr.F.hasDerivAt_mul_expG (sm h g) X 1 t
  simp only [one_mul] at this
  rw [lie_mul_eq_lD]; exact this
theorem ex0 (X : M2 ℝ) : ex X 0 = 1 := expG_zero X
theorem hasDerivAt_lie_zero (h : SmoothAt j φ) (X g) : HasDerivAt (fun t => φ (g * j (ex X t))) (lie j X φ g) 0 := by
  simpa only [ex0, map_one, mul_one] using der h X g 0
theorem lie_addX (h : SmoothAt j φ) (X Y) : lie j (X + Y) φ = lie j X φ + lie j Y φ := funext fun g => by
  simp only [Pi.add_apply, lie_one]; exact congrFun ((lX (sm h g)).map_add X Y) 1
theorem lie_smul_left (h : SmoothAt j φ) (c : ℝ) (X) : lie j (c • X) φ = (c : ℂ) • lie j X φ := funext fun g => by
  simp only [Pi.smul_apply, lie_one]; exact congrFun ((lX (sm h g)).map_smul c X) 1
theorem lie_add (h : SmoothAt j φ) (h' : SmoothAt j ψ) (X) : lie j X (φ + ψ) = lie j X φ + lie j X ψ :=
  funext fun g => ((hasDerivAt_lie_zero h X g).add (hasDerivAt_lie_zero h' X g)).deriv
theorem lie_smul (h : SmoothAt j φ) (c : ℂ) (X) : lie j X (c • φ) = c • lie j X φ :=
  funext fun g => ((hasDerivAt_lie_zero h X g).const_mul c).deriv
theorem sa_add (h : SmoothAt j φ) (h' : SmoothAt j ψ) : SmoothAt j (φ + ψ) := fun g => smoothG_add₂ (sm h g) (sm h' g)
theorem sa_smul (h : SmoothAt j φ) (c : ℂ) : SmoothAt j (c • φ) := fun g => smoothG_smul c (sm h g)
def tr (x : H) (φ : H → ℂ) (g : H) : ℂ := φ (g * x)
theorem lie_tr (X : M2 ℝ) (h : G2 ℝ) : lie j X (tr (j h) φ) = tr (j h) (lie j (h⁻¹.val * X * h.val) φ) := funext fun g => by
  have e (t : ℝ) : ex (h⁻¹.val * X * h.val) t = h⁻¹ * ex X t * h := by
    have := expG_conj X h⁻¹ t
    rwa [inv_inv] at this
  simp only [lie, tr, e]; simp [mul_assoc]
theorem lie_tr' {x : H} (c : ∀ a, Commute x (j a)) (X : M2 ℝ) : lie j X (tr x φ) = tr x (lie j X φ) := funext fun g => by
  simp only [lie, tr, mul_assoc, (c _).eq]
theorem sa_tr (s : SmoothAt j φ) (h : G2 ℝ) : SmoothAt j (tr (j h) φ) := fun g => by
  have := smoothG_rightTranslate (sm s g) h
  simp only [tr, mul_assoc, ← map_mul]; exact this
theorem sa_tr' (s : SmoothAt j φ) {x : H} (c : ∀ a, Commute x (j a)) : SmoothAt j (tr x φ) := fun g => by
  simpa only [tr, mul_assoc, (c _).eq] using s (g * x)
theorem casimir_eq_DD_invariantTensor : casimir (lie j) φ = DD j CasimirInvariantTensor.c3 (CasimirInvariantTensor.X3 ℝ) (CasimirInvariantTensor.Y3 ℝ) φ := by
  funext g
  simp only [DD, CasimirInvariantTensor.sum3, casimir]
  simp only [CasimirInvariantTensor.c3, CasimirInvariantTensor.X3, CasimirInvariantTensor.Y3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring
theorem casimir_translate (s : SmoothAt j φ) (h : G2 ℝ) (g) : casimir (lie j) (tr (j h) φ) g = casimir (lie j) φ (g * j h) := by
  let β : M2 ℝ →ₗ[ℝ] M2 ℝ →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun X Y => lie j X (lie j Y φ) (g * j h))
    (fun X X' Y => by rw [lie_addX (sa_lie s Y)]; rfl) (fun c X Y => by rw [lie_smul_left (sa_lie s Y)]; rfl)
    (fun X Y Y' => by rw [lie_addX s, lie_add (sa_lie s Y) (sa_lie s Y')]; rfl)
    (fun c X Y => by rw [lie_smul_left s, lie_smul (sa_lie s Y)]; rfl)
  have := CasimirInvariantTensor.adInvR β h⁻¹
  rw [inv_inv] at this
  simp only [casimir_eq_DD_invariantTensor, DD, lie_tr]
  exact this
theorem casimir_translate_of_commute {x : H} (c : ∀ a, Commute x (j a)) (g) : casimir (lie j) (tr x φ) g = casimir (lie j) φ (g * x) := by
  simp only [casimir, lie_tr' c]; rfl
theorem dInt {p p' : ℝ → ℝ → ℂ} (c : Continuous (uncurry p)) (c' : Continuous (uncurry p'))
    (d : ∀ t θ, HasDerivAt (fun t => p t θ) (p' t θ) t) :
    HasDerivAt (fun t => ∫ θ in (0 : ℝ)..2 * Real.pi, p t θ) (∫ θ in (0 : ℝ)..2 * Real.pi, p' 0 θ) 0 := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℝ) 1).prod (isCompact_uIcc (a := (0 : ℝ)) (b := 2 * Real.pi))
    ).exists_bound_of_continuousOn c'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 2 * Real.pi) (bound := fun _ => B) (F := p) (F' := p') (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
    (.of_forall fun t => (c.comp (Continuous.prodMk_right t)).aestronglyMeasurable)
    ((c.comp (Continuous.prodMk_right 0)).intervalIntegrable _ _)
    (c'.comp (Continuous.prodMk_right 0)).aestronglyMeasurable
    (.of_forall fun θ hθ t ht => hB (t, θ) ⟨ht, Set.uIoc_subset_uIcc hθ⟩) intervalIntegrable_const
    (.of_forall fun θ _ t _ => d t θ)).2
variable [TopologicalSpace H] [IsTopologicalGroup H] {ι : Type} {J : ι → G2 ℝ →* H}
def IsLieClosedSmoothSet (J : ι → G2 ℝ →* H) (V : Set (H → ℂ)) : Prop :=
  ∀ ψ ∈ V, Continuous ψ ∧ ∀ i, SmoothAt (J i) ψ ∧ ∀ X, lie (J i) X ψ ∈ V
def IsLieStableSmoothFamily (J : ι → G2 ℝ →* H) (P : Set (ℝ → H → ℂ)) : Prop := ∀ p ∈ P, Continuous (uncurry p) ∧
  ∀ i, (∀ θ, SmoothAt (J i) (p θ)) ∧ ∀ X, (fun θ => lie (J i) X (p θ)) ∈ P
def In (p : ℝ → H → ℂ) (g : H) : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi, p θ g
variable {P : Set (ℝ → H → ℂ)} {p : ℝ → H → ℂ} {V : Set (H → ℂ)}
theorem In_cont (c : Continuous (uncurry p)) : Continuous (In p) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun g θ => p θ g)
    (c.comp continuous_swap) _ _
theorem In_int (c : Continuous (uncurry p)) (g) : IntervalIntegrable (fun θ => p θ g) volume 0 (2 * Real.pi) :=
  (c.comp (Continuous.prodMk_left g)).intervalIntegrable _ _
theorem In_der (cJ : ∀ i, Continuous (J i)) (F : IsLieStableSmoothFamily J P) (hp : p ∈ P) (i X g) :
    HasDerivAt (fun t => In p (g * J i (ex X t))) (In (fun θ => lie (J i) X (p θ)) g) 0 := by
  have e : Continuous fun q : ℝ × ℝ => (q.2, g * J i (ex X q.1)) :=
    continuous_snd.prodMk (continuous_const.mul ((cJ i).comp ((continuous_expG X).comp continuous_fst)))
  have := dInt (p := fun t θ => p θ (g * J i (ex X t))) (p' := fun t θ => lie (J i) X (p θ) (g * J i (ex X t)))
    ((F p hp).1.comp e) ((F _ (((F p hp).2 i).2 X)).1.comp e) fun t θ => der (((F p hp).2 i).1 θ) X g t
  simpa only [ex0, map_one, mul_one, In] using this
theorem In_lie (cJ : ∀ i, Continuous (J i)) (F : IsLieStableSmoothFamily J P) (hp : p ∈ P) (i X) :
    lie (J i) X (In p) = In fun θ => lie (J i) X (p θ) := funext fun g => (In_der cJ F hp i X g).deriv
theorem smoothAt_integral_of_mem (cJ : ∀ i, Continuous (J i)) (F : IsLieStableSmoothFamily J P) (hp : p ∈ P) (i) : SmoothAt (J i) (In p) := fun g => by
  let C : P → G2 ℝ → ℂ := fun q h => In q.1 (g * J i h)
  let d : M2 ℝ → P → P := fun X q => ⟨_, ((F _ q.2).2 i).2 X⟩
  have B : Bd.Fam C d :=
    { cont := fun q => (In_cont (F _ q.2).1).comp (continuous_const.mul (cJ i))
      der := fun q X h => by
        have := In_der cJ F q.2 i X (g * J i h)
        simp only [C, d, map_mul, ← mul_assoc]; exact this
      lin := fun q h => ⟨
        { toFun := fun X => C (d X q) h
          map_add' := fun X Y => by
            simp only [C, d, In, lie_addX (((F _ q.2).2 i).1 _), Pi.add_apply]
            exact intervalIntegral.integral_add (In_int (F _ (d X q).2).1 _) (In_int (F _ (d Y q).2).1 _)
          map_smul' := fun c X => by
            simp only [C, d, In, lie_smul_left (((F _ q.2).2 i).1 _), Pi.smul_apply, smul_eq_mul,
              intervalIntegral.integral_const_mul, RingHom.id_apply, Complex.real_smul] }, fun X => rfl⟩ }
  exact Bd.smooth B ⟨p, hp⟩
theorem In_tame (cJ : ∀ i, Continuous (J i)) (F : IsLieStableSmoothFamily J P) : IsLieClosedSmoothSet J (In '' P) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨In_cont (F p hp).1, fun i => ⟨smoothAt_integral_of_mem cJ F hp i, fun X => ⟨_, ((F p hp).2 i).2 X, (In_lie cJ F hp i X).symm⟩⟩⟩
theorem casimir_In_eq_zero (cJ : ∀ i, Continuous (J i)) (F : IsLieStableSmoothFamily J P) (hp : p ∈ P) (i g)
    (h : ∀ θ, casimir (lie (J i)) (p θ) g = 0) : casimir (lie (J i)) (In p) g = 0 := by
  have m (X) := ((F p hp).2 i).2 X
  have t (X Y) := In_int (F _ (((F _ (m Y)).2 i).2 X)).1 g
  simp only [casimir_eq_DD_invariantTensor, DD] at h ⊢
  simp only [In_lie cJ F hp, In_lie cJ F (m _), In, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun k _ => (t _ _).const_mul _]
  simp [h]
def PairwiseCommuting (J : ι → G2 ℝ →* H) : Prop := ∀ i i', i ≠ i' → ∀ a b, Commute (J i a) (J i' b)
theorem smoothAt_translate (c : PairwiseCommuting J) (i i' h) (s : SmoothAt (J i') φ) : SmoothAt (J i') (tr (J i h) φ) := by
  by_cases e : i = i'
  · subst e; exact sa_tr s h
  · exact sa_tr' s (c i i' e h)
theorem casimir_translate_of_pairwiseCommuting (c : PairwiseCommuting J) (i i' h) (s : SmoothAt (J i') φ) (g) :
    casimir (lie (J i')) (tr (J i h) φ) g = casimir (lie (J i')) φ (g * J i h) := by
  by_cases e : i = i'
  · subst e; exact casimir_translate s h g
  · exact casimir_translate_of_commute (c i i' e h) g
theorem tr_tame (c : PairwiseCommuting J) (T : IsLieClosedSmoothSet J V) (i h) : IsLieClosedSmoothSet J (tr (J i h) '' V) := by
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨(T ψ hψ).1.comp (continuous_mul_const _), fun i' => ⟨smoothAt_translate c i i' h ((T ψ hψ).2 i').1, fun X => ?_⟩⟩
  by_cases e : i = i'
  · subst e; exact ⟨_, ((T ψ hψ).2 i).2 _, (lie_tr X h).symm⟩
  · exact ⟨_, ((T ψ hψ).2 i').2 _, (lie_tr' (c i i' e h) X).symm⟩
def gen (j : G2 ℝ →* H) (V : Set (H → ℂ)) : Set (ℝ → H → ℂ) :=
  {p | ∃ c : ℝ → ℂ, ∃ ψ ∈ V, Continuous c ∧ p = fun θ => c θ • tr (j (rot θ)) ψ}
theorem lie_sum (s : SmoothAt j φ) (Y : M2 ℝ) : lie j Y φ = ∑ a, ∑ b, (Y a b : ℂ) • lie j (single a b 1) φ := by
  have : Y = Y 0 0 • single 0 0 1 + Y 0 1 • single 0 1 1 + (Y 1 0 • single 1 0 1 + Y 1 1 • single 1 1 1) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  conv_lhs => rw [this]
  simp only [Fin.sum_univ_two, lie_addX s, lie_smul_left s]
theorem isLieStableSmoothFamily_span_gen (cJ : ∀ i, Continuous (J i)) (c : PairwiseCommuting J) (T : IsLieClosedSmoothSet J V) (i) :
    IsLieStableSmoothFamily J (Submodule.span ℂ (gen (J i) V) : Submodule ℂ (ℝ → H → ℂ)) := fun p hp => by
  have cr : Continuous rot := continuous_expG _
  induction hp using Submodule.span_induction with
  | zero => exact ⟨continuous_const, fun i' => ⟨fun θ g => smoothG_const 0, fun X => by
      rw [show (fun θ => lie (J i') X ((0 : ℝ → H → ℂ) θ)) = 0 from funext₂ fun θ g => by simp [lie]]
      exact zero_mem _⟩⟩
  | add p q _ _ a b => exact ⟨a.1.add b.1, fun i' => ⟨fun θ => sa_add ((a.2 i').1 θ) ((b.2 i').1 θ), fun X => by
      simp only [Pi.add_apply, lie_add ((a.2 i').1 _) ((b.2 i').1 _)]
      exact add_mem ((a.2 i').2 X) ((b.2 i').2 X)⟩⟩
  | smul z p _ a => exact ⟨a.1.const_smul z, fun i' => ⟨fun θ => sa_smul ((a.2 i').1 θ) z, fun X => by
      simp only [Pi.smul_apply, lie_smul ((a.2 i').1 _)]
      exact Submodule.smul_mem _ z ((a.2 i').2 X)⟩⟩
  | mem p hp =>
    obtain ⟨z, ψ, hψ, cz, rfl⟩ := hp
    refine ⟨(cz.comp continuous_fst).mul ((T ψ hψ).1.comp (continuous_snd.mul (((cJ i).comp cr).comp continuous_fst))),
      fun i' => ?_⟩
    obtain ⟨s, l⟩ := (T ψ hψ).2 i'
    refine ⟨fun θ => sa_smul (smoothAt_translate c i i' _ s) _, fun X => ?_⟩
    simp only [lie_smul (smoothAt_translate c i i' _ s)]
    by_cases e : i = i'
    · subst e
      rw [show (fun θ => z θ • lie (J i) X (tr (J i (rot θ)) ψ)) = ∑ a, ∑ b, fun θ =>
        (z θ * (((rot θ)⁻¹.val * X * (rot θ).val) a b : ℝ)) • tr (J i (rot θ)) (lie (J i) (single a b 1) ψ) from
        funext₂ fun θ g => by
          rw [lie_tr, lie_sum s]; simp [tr, mul_assoc, mul_add]]
      refine sum_mem fun a _ => sum_mem fun b _ => Submodule.subset_span ⟨_, _, l _, cz.mul ?_, rfl⟩
      exact Complex.continuous_ofReal.comp ((((Units.continuous_val.comp cr.inv).matrix_mul continuous_const).matrix_mul
        (Units.continuous_val.comp cr)).matrix_elem a b)
    · simp only [lie_tr' (c i i' e _)]
      exact Submodule.subset_span ⟨_, _, l _, cz, rfl⟩
end TotallyRealModularity.Lo
end
end
section
open Matrix Filter Topology MeasureTheory Function NumberField Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.Lo
open AutomorphicRepresentationsGL.Loc GT
section
variable {H : Type} [Group H] {j : G2 ℝ →* H} {φ : H → ℂ}
def av (j : G2 ℝ →* H) (m : ℤ) (h : G2 ℝ) (φ : H → ℂ) (g : H) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, exp (-(m * θ * I)) * φ (g * j (rot θ) * j h)
theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := expG_add _ a b
theorem rot_two : rot (2 * Real.pi) = 1 := Units.ext (by rw [sanRot]; simp [one_fin_two])
theorem av_mul_rot (m : ℤ) (h) (α : ℝ) (g) : av j m h φ (g * j (rot α)) = exp (m * α * I) * av j m h φ g := by
  let u : ℝ → ℂ := fun θ => exp (-(m * θ * I)) * φ (g * j (rot θ) * j h)
  have pe : Periodic u (2 * Real.pi) := fun θ => by
    simp only [u, rot_add, rot_two, mul_one]
    rw [show -(m * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) = -(m * θ * I) + (-m : ℤ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have := pe.intervalIntegral_add_eq 0 α
  rw [zero_add, ← add_zero α, add_zero α (M := ℝ), show ∫ x in α..α + 2 * Real.pi, u x = ∫ x in (0 : ℝ)..2 * Real.pi, u (α + x) by
    rw [intervalIntegral.integral_comp_add_left]; simp] at this
  show _ = _ * ∫ x in (0 : ℝ)..2 * Real.pi, u x
  rw [this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [u, rot_add, map_mul, ← mul_assoc, ← exp_add]
  congr 2; push_cast; ring
theorem av_eq_integral_rotation (m h) : av j m h φ = In fun θ => exp (-(m * θ * I)) • tr (j (rot θ)) (tr (j h) φ) := rfl
variable [TopologicalSpace H] [IsTopologicalGroup H] {ι : Type} {J : ι → G2 ℝ →* H} {V : Set (H → ℂ)}
theorem av_mem_tameS_and_casimir_eq_zero (cJ : ∀ i, Continuous (J i)) (c : PairwiseCommuting J) (T : IsLieClosedSmoothSet J V) (hφ : φ ∈ V) (i m h) :
    (∃ V', av (J i) m h φ ∈ V' ∧ IsLieClosedSmoothSet J V') ∧ ∀ i', (∀ g, casimir (lie (J i')) φ g = 0) →
      ∀ g, casimir (lie (J i')) (av (J i) m h φ) g = 0 := by
  have F := isLieStableSmoothFamily_span_gen cJ c (tr_tame c T i h) i
  have hp : (fun θ : ℝ => exp (-(m * θ * I)) • tr (J i (rot θ)) (tr (J i h) φ)) ∈
      Submodule.span ℂ (gen (J i) (tr (J i h) '' V)) := Submodule.subset_span ⟨_, _, ⟨φ, hφ, rfl⟩, by fun_prop, rfl⟩
  refine ⟨⟨_, Set.mem_image_of_mem In hp, In_tame cJ F⟩, fun i' z g => casimir_In_eq_zero cJ F hp i' g fun θ => ?_⟩
  have s := ((T φ hφ).2 i').1
  have s1 := smoothAt_translate c i i' h s
  have s2 := smoothAt_translate c i i' (rot θ) s1
  have := casimir_translate_of_pairwiseCommuting c i i' (rot θ) s1 g
  rw [casimir_translate_of_pairwiseCommuting c i i' h s, z] at this
  simp only [casimir, lie_smul s2, lie_smul (sa_lie s2 _), Pi.smul_apply, smul_eq_mul] at this ⊢
  linear_combination exp (-(m * θ * I)) * this
end
section
variable {H : Type} [Group H] {j : G2 ℝ →* H} {φ : H → ℂ}
theorem sa_id {f : G2 ℝ → ℂ} (s : AutomorphicRepresentationsGL.SmoothG f) : SmoothAt (.id _) f := fun g =>
  smoothG_comp s (θ := (g * ·)) fun a b => ⟨fun x => ∑ c, g.val a c * x c b, by fun_prop, fun _ => rfl⟩
theorem tame_id : IsLieClosedSmoothSet (fun _ : Unit => MonoidHom.id (G2 ℝ)) {f | AutomorphicRepresentationsGL.SmoothG f} := fun f s =>
  ⟨smoothG_continuous_comp s fun a b => Units.continuous_val.matrix_elem a b, fun _ => ⟨sa_id s, fun X => smoothG_lieDerivative s X⟩⟩
theorem casimir_mul_eq_casimir_id (g x) : casimir (lie j) φ (g * j x) = casimir (lie (.id _)) (fun x => φ (g * j x)) x := by
  simp only [casimir, lie_mul_eq_lD]; rfl
theorem av_smoothAt_and_casimir_eq_zero (s : SmoothAt j φ) (z : ∀ g, casimir (lie j) φ g = 0) (m h) :
    SmoothAt j (av j m h φ) ∧ ∀ g, casimir (lie j) (av j m h φ) g = 0 := by
  have k (g) := av_mem_tameS_and_casimir_eq_zero (J := fun _ : Unit => MonoidHom.id (G2 ℝ)) (fun _ => continuous_id) (fun _ _ e => absurd rfl e)
    tame_id (sm s g) () m h
  have e (g) : (fun x => av j m h φ (g * j x)) = av (.id _) m h fun x => φ (g * j x) := funext fun x => by
    simp only [av, map_mul, mul_assoc, MonoidHom.id_apply]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · obtain ⟨V, a, b⟩ := (k g).1
    have := sm ((b _ a).2 ()).1 1
    simp only [one_mul, MonoidHom.id_apply, ← e] at this
    exact this
  · have := (k g).2 () (fun x => by rw [← casimir_mul_eq_casimir_id, z]) 1
    rwa [← e, ← casimir_mul_eq_casimir_id, map_one, mul_one] at this
end
variable {F : Type} [Field F] [NumberField F] {φ : G F → ℂ}
abbrev jw (w : InfinitePlace F) (hw : w.IsReal) : G2 ℝ →* G F := jInf w (ringEquivRealOfIsReal hw)
theorem realPlace_embeddings_continuous_and_commute : (∀ w : AutomorphicRepresentationsGL.RP F, Continuous (jw w.1 w.2)) ∧ PairwiseCommuting fun w : AutomorphicRepresentationsGL.RP F => jw w.1 w.2 := by
  obtain ⟨e, hE⟩ := isoA F
  obtain ⟨-, -, h, -⟩ := isoB F e hE
  refine ⟨fun w => ?_, fun w w' ne a b => e.injective ?_⟩
  · rw [show (jw w.1 w.2 : _ → _) = fun x => e.symm (AutomorphicRepresentationsGL.jR w x) from funext fun x => by rw [← h, e.symm_apply_apply]]
    exact e.symm.continuous.comp (by
      classical
      exact (Continuous.prodMk_left 1).comp ((Continuous.prodMk_left 1).comp
        (continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.RP F => G2 ℝ) w)))
  · classical
    rw [map_mul, map_mul, h, h]
    exact ((Pi.mulSingle_commute (f := fun _ : AutomorphicRepresentationsGL.RP F => G2 ℝ) ne a b).map (MonoidHom.inl _ _)).map (MonoidHom.inl _ _)
theorem n_cont : Continuous (n : Ad F → G F) := Units.continuous_iff.2 ⟨by
  refine continuous_matrix fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [n] <;> fun_prop, by
  refine continuous_matrix fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [n] <;> fun_prop⟩
theorem isCusp_av (h : IsCusp φ) {j : G2 ℝ →* G F} (cj : Continuous j) (m x) (ne : av j m x φ ≠ 0) : IsCusp (av j m x φ) := by
  have c : Continuous (uncurry fun (θ : ℝ) g => exp (-(m * θ * I)) * φ (g * j (rot θ) * j x)) := by
    exact (by fun_prop : Continuous fun q : ℝ × G F => exp (-(m * q.1 * I))).mul (h.cont.comp
      ((continuous_snd.mul ((cj.comp (continuous_expG _)).comp continuous_fst)).mul continuous_const))
  obtain ⟨C, hC⟩ := h.bdd
  have b (θ : ℝ) (g) : ‖exp (-(m * θ * I)) * φ g‖ ≤ C := by
    rw [norm_mul, show -(m * θ * I) = ((-(m * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
    exact hC g
  refine ⟨In_cont c, fun γ g => ?_, fun z => ?_, ⟨_, fun g =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => b θ _⟩, fun μ _ D hD g => ?_, ne⟩
  · simp only [av, mul_assoc, h.inv]
  · obtain ⟨a, ha⟩ := h.cen z
    exact ⟨a, fun g => by simp only [av, mul_assoc, ha, mul_left_comm _ a, intervalIntegral.integral_const_mul]⟩
  · have : IsFiniteMeasure (μ.restrict D) := isFiniteMeasure_restrict.2 ((sanDom F).2 μ μ D D hD hD).2.1.ne
    simp only [av, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [integral_integral_swap]
    · simp only [integral_const_mul, mul_assoc, h.cusp μ D hD, mul_zero, integral_zero]
    · refine (integrable_const C).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun q => b _ _)
      exact (by fun_prop : Continuous fun q : Ad F × ℝ => exp (-(m * q.2 * I))).mul (h.cont.comp
        ((((n_cont.comp continuous_fst).mul continuous_const).mul
          ((cj.comp (continuous_expG _)).comp continuous_snd)).mul continuous_const))
def Tame (φ : G F → ℂ) : Prop := ∃ V : Set (G F → ℂ), φ ∈ V ∧ ∀ ψ ∈ V, Continuous ψ ∧
  ∀ w hw, SmoothAt (jw w hw) ψ ∧ ∀ X, lie (jw w hw) X ψ ∈ V
theorem tame_iff : Tame φ ↔ ∃ V, φ ∈ V ∧ IsLieClosedSmoothSet (fun w : AutomorphicRepresentationsGL.RP F => jw w.1 w.2) V := by
  simp only [Tame, IsLieClosedSmoothSet, Subtype.forall]
theorem avg (c : HasCasimirZero φ) (t : Tame φ) (w hw m h) : (av (jw w hw) m h φ = 0 ∨ HasCasimirZero (av (jw w hw) m h φ)) ∧
    Tame (av (jw w hw) m h φ) ∧ ∀ (θ : ℝ) g, av (jw w hw) m h φ (g * jw w hw (rot θ)) = exp (m * θ * I) * av (jw w hw) m h φ g := by
  obtain ⟨V, a, T⟩ := tame_iff.1 t
  obtain ⟨⟨V', a', T'⟩, z⟩ := av_mem_tameS_and_casimir_eq_zero realPlace_embeddings_continuous_and_commute.1 realPlace_embeddings_continuous_and_commute.2 T a ⟨w, hw⟩ m h
  refine ⟨or_iff_not_imp_left.2 fun ne => ⟨isCusp_av c.1 (realPlace_embeddings_continuous_and_commute.1 ⟨w, hw⟩) m h ne, fun z g => ?_, fun u hu =>
    ⟨((T' _ a').2 ⟨u, hu⟩).1, z ⟨u, hu⟩ (c.2.2 u hu).2⟩⟩, tame_iff.2 ⟨V', a', T'⟩, av_mul_rot m h⟩
  simp only [av, mul_assoc, c.2.1]
end TotallyRealModularity.Lo
end
end
section
open Matrix Filter Topology MeasureTheory Function NumberField Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Lo
open AutomorphicRepresentationsGL.Loc GT RamanujanSelberg.CapelliOperatorCalculus
abbrev S := Sm ℝ 2
abbrev Hh : SmoothFunctionEnd ℝ 2 := RightLieDerivative !![1, 0; 0, -1]
abbrev RightDerivationE : SmoothFunctionEnd ℝ 2 := RightLieDerivative !![0, 1; 0, 0]
abbrev RightDerivationF : SmoothFunctionEnd ℝ 2 := RightLieDerivative !![0, 0; 1, 0]
abbrev RightDerivationRotation : SmoothFunctionEnd ℝ 2 := RightLieDerivative !![0, 1; -1, 0]
abbrev RightDerivationSymmetric : SmoothFunctionEnd ℝ 2 := RightLieDerivative !![0, 1; 1, 0]
def Lw : SmoothFunctionEnd ℝ 2 := Hh - I • RightDerivationSymmetric
def RaisingOperator : SmoothFunctionEnd ℝ 2 := Hh + I • RightDerivationSymmetric
theorem Rt_eq_smul_of_eq_smul (X Y : RamanujanSelberg.SquareMatrix₇ 2 ℝ) (c : ℝ) (h : Y = c • X) : RightLieDerivative Y = (c : ℂ) • RightLieDerivative X := h ▸ Rt_real_smul c X
theorem eS : RightDerivationSymmetric = RightDerivationE + RightDerivationF := by rw [← rightLieDerivative_add]; simp
theorem eW : RightDerivationE = RightDerivationRotation + RightDerivationF := by rw [← rightLieDerivative_add]; simp
theorem bHS : Hh * RightDerivationSymmetric - RightDerivationSymmetric * Hh = (2 : ℂ) • RightDerivationRotation := (Rt_commutator _ _).trans (Rt_eq_smul_of_eq_smul _ _ 2 (by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num))
theorem bWH : RightDerivationRotation * Hh - Hh * RightDerivationRotation = (-2 : ℂ) • RightDerivationSymmetric :=
  (Rt_commutator _ _).trans ((Rt_eq_smul_of_eq_smul !![0, 1; 1, 0] _ (-2) (by
    ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num)).trans (by simp))
theorem bWS : RightDerivationRotation * RightDerivationSymmetric - RightDerivationSymmetric * RightDerivationRotation = (2 : ℂ) • Hh := (Rt_commutator _ _).trans (Rt_eq_smul_of_eq_smul _ _ 2 (by
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> norm_num))
theorem alg {A : Type} [Ring A] [Algebra ℂ A] {h e f w s : A} (eS : s = e + f) (eW : e = w + f)
    (hs : h * s - s * h = (2 : ℂ) • w) (wh : w * h - h * w = (-2 : ℂ) • s) (ws : w * s - s * w = (2 : ℂ) • h) :
    w * (h - I • s) = (h - I • s) * w - (2 * I) • (h - I • s) ∧
    (h + I • s) * (h - I • s) = (h - I • s) * (h + I • s) - (4 * I) • w ∧
    (h + I • s) * (h - I • s) = h * h + (2 : ℂ) • (e * f + f * e) + w * w - (2 * I) • w := by
  have b : s * s = (2 : ℂ) • (e * f + f * e) + w * w := by
    rw [eS, show w = e - f from by rw [eW]; abel]
    simp only [mul_sub, sub_mul, mul_add, add_mul]; module
  rw [sub_eq_iff_eq_add] at hs wh ws
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hs, wh, ws, b] <;>
    match_scalars <;> ring_nf <;> simp
theorem bWL : RightDerivationRotation * Lw = Lw * RightDerivationRotation - (2 * I) • Lw := by
  have := alg (A := SmoothFunctionEnd ℝ 2) eS eW bHS bWH bWS
  exact this.1
theorem bRL : RaisingOperator * Lw = Lw * RaisingOperator - (4 * I) • RightDerivationRotation := by
  have := alg (A := SmoothFunctionEnd ℝ 2) eS eW bHS bWH bWS
  exact this.2.1
theorem eRL : RaisingOperator * Lw = Hh * Hh + (2 : ℂ) • (RightDerivationE * RightDerivationF + RightDerivationF * RightDerivationE) + RightDerivationRotation * RightDerivationRotation - (2 * I) • RightDerivationRotation := by
  have := alg (A := SmoothFunctionEnd ℝ 2) eS eW bHS bWH bWS
  exact this.2.2
def Z (n : ℤ) : Submodule ℂ S where
  carrier := {f | ∀ h g, av (.id _) n h f.1 g = 0}
  zero_mem' h g := by simp [av]
  smul_mem' c f z h g := by
    have := z h g
    simp only [av, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
      intervalIntegral.integral_const_mul] at this ⊢
    rw [this, mul_zero]
  add_mem' {f f'} z z' h g := by
    have c (f : S) : Continuous fun θ : ℝ => exp (-(n * θ * I)) * f.1 (g * rot θ * h) :=
      (by fun_prop : Continuous fun θ : ℝ => exp (-(n * θ * I))).mul
        ((tame_id _ f.2).1.comp ((continuous_const.mul (continuous_expG _)).mul continuous_const))
    have a := z h g
    have b := z' h g
    simp only [av, Submodule.coe_add, Pi.add_apply, mul_add, MonoidHom.id_apply] at a b ⊢
    rw [intervalIntegral.integral_add ((c f).intervalIntegrable _ _) ((c f').intervalIntegrable _ _), a, b, add_zero]
theorem derived_action_mem_gradedPiece {n : ℤ} {f : S} (z : f ∈ Z n) (X) : RightLieDerivative X f ∈ Z n := fun h g => by
  have c (f : S) : Continuous (uncurry fun t θ : ℝ => exp (-(n * θ * I)) * f.1 (g * rot θ * h * ex X t)) :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => exp (-(n * q.2 * I))).mul ((tame_id _ f.2).1.comp
      (((continuous_const.mul ((continuous_expG _).comp continuous_snd)).mul continuous_const).mul
        ((continuous_expG X).comp continuous_fst)))
  have d := dInt (c f) (c (RightLieDerivative X f)) fun t θ => (LocalHarmonicAnalysis.Lr.F.hasDerivAt_mul_expG f.2 X (g * rot θ * h) t).const_mul _
  have e (t : ℝ) : ∫ θ in (0 : ℝ)..2 * Real.pi, exp (-(n * θ * I)) * f.1 (g * rot θ * h * ex X t) = 0 := by
    simpa only [av, mul_assoc, MonoidHom.id_apply] using z (h * ex X t) g
  simp only [e, ex0, mul_one] at d
  exact d.unique (hasDerivAt_const _ _)
theorem Z_L {n : ℤ} {f : S} (z : f ∈ Z n) : Lw f ∈ Z n := sub_mem (derived_action_mem_gradedPiece z _) (Submodule.smul_mem _ _ (derived_action_mem_gradedPiece z _))
theorem Z_wt {n : ℤ} {f : S} (z : f ∈ Z n) (w : RightDerivationRotation f = (n * I) • f) : f = 0 := Subtype.ext (funext fun g => by
  have d (θ : ℝ) : HasDerivAt (fun θ : ℝ => exp (-(n * θ * I)) * f.1 (g * rot θ)) 0 θ := by
    have a : HasDerivAt (fun θ : ℝ => exp (-(n * θ * I))) (exp (-(n * θ * I)) * -(n * 1 * I)) θ :=
      (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const I).neg.cexp
    refine (a.mul (LocalHarmonicAnalysis.Lr.F.hasDerivAt_mul_expG f.2 _ g θ)).congr_deriv ?_
    have := congrFun (congrArg Subtype.val w) (g * rot θ)
    show _ * f.1 (g * rot θ) + _ * (RightDerivationRotation f).1 (g * rot θ) = _
    rw [this, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have k (θ : ℝ) := is_const_of_deriv_eq_zero (fun θ => (d θ).differentiableAt) (fun θ => (d θ).deriv) θ 0
  have := z 1 g
  simp only [av, MonoidHom.id_apply, mul_one, k] at this
  simpa [ex0] using this)
theorem W_of {f : S} {m : ℂ} (h : ∀ (θ : ℝ) g, f.1 (g * rot θ) = exp (m * θ * I) * f.1 g) : RightDerivationRotation f = (m * I) • f :=
  Subtype.ext (funext fun g => by
    have a : HasDerivAt (fun θ : ℝ => exp (m * θ * I) * f.1 g) (exp (m * (0 : ℝ) * I) * (m * 1 * I) * f.1 g) 0 :=
      ((((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul m).mul_const I).cexp).mul_const _
    simp only [← h] at a
    exact (lD_eq_of_hasDerivAt a).trans (by simp))
theorem W_L {f : S} {m : ℂ} (w : RightDerivationRotation f = (m * I) • f) : RightDerivationRotation (Lw f) = ((m - 2) * I) • Lw f := by
  have := LinearMap.congr_fun bWL f
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, w, map_smul] at this
  rw [this]; module
theorem raising_lowering_eq_smul {f : S} {m : ℂ} (w : RightDerivationRotation f = (m * I) • f) (c : ∀ g, casimir (lie (.id _)) f.1 g = 0) :
    RaisingOperator (Lw f) = (-(m * (m - 2))) • f := by
  have a : Hh (Hh f) + (2 : ℂ) • (RightDerivationE (RightDerivationF f) + RightDerivationF (RightDerivationE f)) = 0 := Subtype.ext (funext fun g => by
    have : -((Hh (Hh f)).1 g / 4 + ((RightDerivationE (RightDerivationF f)).1 g + (RightDerivationF (RightDerivationE f)).1 g) / 2) = 0 := c g
    show (Hh (Hh f)).1 g + 2 * ((RightDerivationE (RightDerivationF f)).1 g + (RightDerivationF (RightDerivationE f)).1 g) = 0
    linear_combination -4 * this)
  have := LinearMap.congr_fun eRL f
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, w, map_smul, a] at this
  rw [this]
  match_scalars
  linear_combination (m * m - 2 * m) * I_mul_I
theorem down (k : ℕ) : ∀ f : S, f ∈ Z 2 → RightDerivationRotation f = ((2 + 2 * k) * I) • f →
    RaisingOperator (Lw f) = (-((2 + 2 * k) * (2 + 2 * k - 2)) : ℂ) • f → f = 0 := by
  induction k with
  | zero => exact fun f z w _ => Z_wt z (by simpa using w)
  | succ k ih =>
    intro f z w r
    have w' : RightDerivationRotation (Lw f) = ((2 + 2 * k) * I) • Lw f := by rw [W_L w]; congr 1; push_cast; ring
    have := LinearMap.congr_fun bRL (Lw f)
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, w', r, map_smul] at this
    have l := ih _ (Z_L z) w' (by
      rw [this]; match_scalars; linear_combination (-4 * (2 + 2 * (k : ℂ))) * I_mul_I)
    rw [l, map_zero, eq_comm, smul_eq_zero, neg_eq_zero, mul_eq_zero] at r
    refine r.resolve_left (not_or.2 ⟨?_, ?_⟩)
    · norm_cast
    · rw [add_sub_cancel_left]; norm_cast
theorem low_pos {f : S} {m : ℤ} (z : f ∈ Z 2) (h2 : 2 ≤ m) (e : Even m)
    (h : ∀ (θ : ℝ) g, f.1 (g * rot θ) = exp (m * θ * I) * f.1 g) (c : ∀ g, casimir (lie (.id _)) f.1 g = 0) : f = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = 2 + 2 * k := by
    obtain ⟨r, rfl⟩ := e
    exact ⟨(r - 1).toNat, by omega⟩
  have w := W_of h
  have r := raising_lowering_eq_smul w c
  push_cast at w r
  exact down k f z w r
def eps : G2 ℝ := GT.diag 1 (-1)
theorem rot_eps (θ : ℝ) : rot θ * eps = eps * rot (-θ) := Units.ext (by
  simp only [Units.val_mul, sanRot _]; simp [eps, GT.diag])
end TotallyRealModularity.Lo
namespace TotallyRealModularity
open Lo AutomorphicRepresentationsGL.Loc GT
theorem low : Low := fun f m s ne h2 e w c => by
  by_contra! z
  have s' : AutomorphicRepresentationsGL.SmoothG f := by simpa using sm s 1
  have z' : ∀ h g, av (.id _) 2 h f g = 0 := fun h g => by simpa [av] using z g h
  rcases le_abs.1 h2 with h | h
  · exact ne (congrArg Subtype.val (low_pos (f := ⟨f, s'⟩) z' h e w c))
  · have := low_pos (f := ⟨tr eps f, smoothG_rightTranslate s' eps⟩) (m := -m)
      (fun h g => by simpa only [av, tr, mul_assoc, MonoidHom.id_apply] using z' (h * eps) g) h e.neg
      (fun θ g => by
        simp only [tr, mul_assoc, rot_eps]
        rw [← mul_assoc, w]; congr 2; push_cast; ring)
      fun g => (casimir_translate (j := .id _) s eps g).trans (c _)
    refine ne (funext fun g => ?_)
    simpa [tr] using congrFun (congrArg Subtype.val this) (g * eps⁻¹)
theorem hol (M : GT.Main) : Hol := fun F _ _ _ φ c w hw ⟨s, wt, z⟩ => by
  refine ⟨s, wt, fun g => ?_⟩
  have a (h) : av (jw w hw) 0 h φ = 0 := by
    by_contra ne
    obtain ⟨s', z'⟩ := av_smoothAt_and_casimir_eq_zero s z 0 h
    rcases (M F (.inl inferInstance)).2.2.1 _ w hw 0 0 (isCusp_av c.1 (realPlace_embeddings_continuous_and_commute.1 ⟨w, hw⟩) 0 h ne) s' (av_mul_rot 0 h)
      (fun g => by rw [z', zero_mul]) with ⟨x, p, q⟩ | ⟨k, p, q, -⟩
    · have : x = 0 := by exact_mod_cast q.symm
      linarith
    · simp at q; omega
  let f : S := ⟨fun x => φ (g * jw w hw x), sm s g⟩
  have zf : f ∈ Z 0 := fun h x => by
    simpa only [av, f, map_mul, mul_assoc, MonoidHom.id_apply, Pi.zero_apply] using congrFun (a h) (g * jw w hw x)
  have wf := W_L (W_of (f := f) (m := 2) fun θ x => by
    simpa only [f, map_mul, mul_assoc] using wt θ (g * jw w hw x))
  have := congrFun (congrArg Subtype.val (Z_wt (Z_L zf) (by simpa using wf))) 1
  rw [lie_one, lie_one]
  exact this
end TotallyRealModularity
end
end
section
open Matrix Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.RotationCasimirLemmas
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc GT RamanujanSelberg.CapelliOperatorCalculus
theorem rot_eq (θ : ℝ) : QuaternionJacquetLanglands.rot θ = TotallyRealModularity.Lo.rot θ := Units.ext (AutomorphicRepresentationsGL.CM.exp_W θ).symm
theorem casimir_zero {H : Type} [Group H] (j : RealGL2 →* H) {φ : H → ℂ} (sm : ∀ g, SmoothG fun h => φ (g * j h))
    (wt : Wt j 2 φ) (hol : dS j (-1) φ = 0) (g : H) : casimir (lie j) φ g = 0 := by
  let f : TotallyRealModularity.Lo.S := ⟨fun x => φ (g * j x), sm g⟩
  have key (X Y) : lie j X (lie j Y φ) g = (RightLieDerivative X (RightLieDerivative Y f)).1 1 := by
    rw [TotallyRealModularity.Lo.lie_one]
    show lD X (fun x => lie j Y φ (g * j x)) 1 = lD X (lD Y f.1) 1
    rw [show (fun x => lie j Y φ (g * j x)) = lD Y f.1 from funext fun x => TotallyRealModularity.Lo.lie_mul_eq_lD _ _ _]
  have Lf : TotallyRealModularity.Lo.Lw f = 0 := Subtype.ext (funext fun x => by
    have h := congrFun hol (g * j x)
    have a := TotallyRealModularity.Lo.lie_mul_eq_lD (j := j) (φ := φ) !![1, 0; 0, -1] g x
    have b := TotallyRealModularity.Lo.lie_mul_eq_lD (j := j) (φ := φ) !![0, 1; 1, 0] g x
    show lD _ f.1 x - I * lD _ f.1 x = 0
    rw [← a, ← b]
    simp only [dS, Pi.zero_apply] at h
    change (lie j _ φ (g * j x) + -1 * I * lie j _ φ (g * j x)) / 2 = 0 at h
    linear_combination 2 * h)
  have Wf : TotallyRealModularity.Lo.RightDerivationRotation f = ((2 : ℂ) * I) • f := TotallyRealModularity.Lo.W_of fun θ x => by
    show φ (g * j (x * TotallyRealModularity.Lo.rot θ)) = _ * φ (g * j x)
    rw [map_mul, ← mul_assoc, ← rot_eq]
    exact_mod_cast wt _ θ
  have e := LinearMap.congr_fun TotallyRealModularity.Lo.eRL f
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Lf, Wf, map_smul,
    map_zero] at e
  rw [add_sub_cancel_right] at e
  have e1 : (0 : ℂ) = (TotallyRealModularity.Lo.Hh (TotallyRealModularity.Lo.Hh f)).1 1 + 2 * ((TotallyRealModularity.Lo.RightDerivationE (TotallyRealModularity.Lo.RightDerivationF f)).1 1 + (TotallyRealModularity.Lo.RightDerivationF (TotallyRealModularity.Lo.RightDerivationE f)).1 1) :=
    congrFun (congrArg Subtype.val e) 1
  simp only [casimir, key]
  linear_combination (1 / 4 : ℂ) * e1
theorem exp_one (t : ℝ) : (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t).val = Real.exp t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine AutomorphicRepresentationsGL.CM.exp_eq (γ := fun t => Real.exp t • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (by simp) (fun s a b => ?_) t
  have := (Real.hasDerivAt_exp s).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) a b)
  simpa [Matrix.smul_apply] using this
theorem cpow_exp (t : ℝ) (u : ℂ) : ((Real.exp t : ℝ) : ℂ) ^ u = Complex.exp (t * u) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.exp_ne_zero t), ← Complex.ofReal_log (Real.exp_pos t).le,
    Real.log_exp]
theorem lD_one_eq_smul_of_mem_prin {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f : RealGL2 → ℂ} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) :
    lD 1 f = (u 0 + u 1) • f := funext fun g => by
  have c (t : ℝ) : f (g * matrixExpGL 1 t) = Complex.exp (t * (u 0 + u 1)) * f g := by
    have m : g * matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t = matrixExpGL 1 t * g := Units.ext (by simp [exp_one])
    have hb : (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t).val.BlockTriangular id := by
      intro i j hij
      have : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
      simp [exp_one, this]
    have d (a : Fin 2) : (matrixExpGL (1 : Matrix (Fin 2) (Fin 2) ℝ) t).val a a = Real.exp t := by simp [exp_one]
    rw [m, h.2.2 _ g hb]
    congr 1
    simp only [Fin.prod_univ_two, d, chR, Real.norm_of_nonneg (Real.exp_pos t).le, sign_pos (Real.exp_pos t),
      abs_of_pos (Real.exp_pos t), cpow_exp, Module.finrank_self, rhoB]
    have s : (((1 : SignType) : ℝ) : ℂ) = 1 := by simp
    rw [s, one_pow, one_pow, one_mul, one_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [Fin.val_zero, Fin.val_one]
    push_cast
    ring
  apply lD_eq_of_hasDerivAt
  simp only [c]
  have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (u 0 + u 1)).cexp.mul_const (f g)
  simpa using this
theorem ev_of {e : Fin 2 → ℕ} {u : Fin 2 → ℂ} {f : RealGL2 → ℂ} (h : f ∈ principalSeriesKFinite fun a => chR (e a) (u a)) :
    casimir LR f = (1 / 4 - ((u 0 - u 1) / 2) ^ 2 : ℂ) • f ∧ lD 1 f = (u 0 + u 1) • f := ⟨RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin h, lD_one_eq_smul_of_mem_prin h⟩
theorem ri (x y : ℝ) (h : (x : ℂ) + y * I = 0) : x = 0 ∧ y = 0 :=
  ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
theorem no_two {y₀ y₁ t₀ t₁ : ℝ} (b0 : |y₀| < 1 / 2) (b1 : |y₁| < 1 / 2)
    (h1 : (1 / 4 - ((y₀ + t₀ * I - (y₁ + t₁ * I)) / 2) ^ 2 : ℂ) = 0) : False := by
  rw [abs_lt] at b0 b1
  obtain ⟨p, hp⟩ : ∃ p, p = y₀ - y₁ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = t₀ - t₁ := ⟨_, rfl⟩
  have r : (1 / 4 - ((y₀ + t₀ * I - (y₁ + t₁ * I)) / 2) ^ 2 : ℂ) =
      (((1 - p ^ 2 + q ^ 2) / 4 : ℝ) : ℂ) + ((-(p * q) / 2 : ℝ) : ℂ) * I := by
    rw [hp, hq]; push_cast; linear_combination (-((t₀ - t₁ : ℂ) ^ 2 / 4)) * I_sq
  rw [r] at h1
  obtain ⟨r1, r2⟩ := ri _ _ h1
  have pq : p * q = 0 := by linarith
  have pl : p ^ 2 < 1 := by
    have l : |p| < 1 := abs_lt.2 ⟨by linarith [b0.1, b1.2], by linarith [b0.2, b1.1]⟩
    have := sq_lt_one_iff_abs_lt_one p
    exact this.2 l
  rcases mul_eq_zero.1 pq with h | h
  · rw [h] at r1; nlinarith [sq_nonneg q]
  · rw [h] at r1; nlinarith
theorem std_ev (β : SymplecticTransfer.Blocks 2) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ)
    (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim) : ∃ u : Fin 2 → ℂ,
    (∀ f ∈ realStandardModule β a ε, casimir LR f = (1 / 4 - ((u 0 - u 1) / 2) ^ 2 : ℂ) • f ∧ lD 1 f = (u 0 + u 1) • f) ∧
    ((∀ i, |(a i).2| < 1 / 2) → (1 / 4 - ((u 0 - u 1) / 2) ^ 2 : ℂ) = 0 → u 0 + u 1 = 0 →
      Finset.univ.val.map a = {(.inr (1, 0), 0)}) := by
  by_cases e : β.blk 0 = β.blk 1
  · have c2 : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at c2
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at c2
    refine ⟨![y + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, y + c.2 * I - ((c.1 : ℕ) : ℂ) / 2], fun f hf => ?_, fun hx h1 h2 => ?_⟩
    · have le := AutomorphicRepresentationsGL.CM.std_le β a ε hf
      rw [RealLieAlgebraWeight.standard_characters_of_discreteBlock e ha] at le
      exact ⟨RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin le, lD_one_eq_smul_of_mem_prin le⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have hk : (((c.1 : ℕ) : ℂ)) ^ 2 = 1 := by linear_combination (-4 : ℂ) * h1
      have hk' : (c.1 : ℕ) ^ 2 = 1 := by exact_mod_cast hk
      have k1 : (c.1 : ℕ) = 1 := by simpa using hk'
      have z : (y : ℂ) + c.2 * I = 0 := by linear_combination h2 / 2
      obtain ⟨y0, t0⟩ := ri _ _ z
      have cc : c = (1, 0) := Prod.ext (PNat.eq k1) t0
      have all : ∀ i : Fin β.r, i = β.blk 0 := fun i => by
        obtain ⟨j, rfl⟩ := β.surj i
        fin_cases j
        · rfl
        · exact e.symm
      have un : (Finset.univ : Finset (Fin β.r)) = {β.blk 0} := Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_univ _, fun i _ => all i⟩
      rw [un]
      simp [ha, cc, y0]
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
  have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · exact ⟨c, y, rfl⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c y hy using this
  have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat (y i + (c i).2 * I) := funext fun i => by
    simp only [realInducingCharacter, hy]
  refine ⟨fun i => y i + (c i).2 * I, fun f hf => ?_, fun hx h1 h2 => ?_⟩
  · have le := AutomorphicRepresentationsGL.CM.std_le β a ε hf
    rw [ch] at le
    have le' : f ∈ principalSeriesKFinite fun i => chR ((fun i => (c i).1.toNat) i) ((fun i => y i + (c i).2 * I) i) := le
    have r := ev_of le'
    exact r
  · exfalso
    have b0 := hx (β.blk 0)
    have b1 := hx (β.blk 1)
    rw [hy] at b0 b1
    exact no_two b0 b1 h1
end QuaternionJacquetLanglands.RotationCasimirLemmas
end
end
