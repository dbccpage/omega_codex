import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.CompatibleSystem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.BoundedMatrixCoefficient
import Gln.AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.ConditionalTheorems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.EigenformParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

variable [GeneralLinearForms.UnderRamanujan.RamH]

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology
noncomputable section
namespace GeneralLinearForms.Link.A.Coef
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_endI GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound GeneralLinearForms.Main.Top
theorem temperedAE_of_eigen_under_ramanujan {k : Type} [Field k] [NumberField k] (f : Form k) (h : Eigen f) : f.IsTemperedAtAlmostAllPlaces := UnderRamanujan.fl k f.n f rfl h
theorem flat_s (k : Type) [Field k] [NumberField k] (m : ℕ) : HasIwahoriTypePlaces k m := fun T => by
  obtain ⟨u, hu, ϖ, ξ, -, h, -⟩ := s_TemperedEverywhere_St_xi k m T
  exact ⟨u, hu, _, ξ, h, fun f _ ⟨_, h, _⟩ _ => temperedAE_of_eigen_under_ramanujan f (h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)⟩
end GeneralLinearForms.Link.A.Coef
namespace GeneralLinearForms.Link.A
open GeneralLinearForms.Proofs₂.TemperedWhittakerRestriction GeneralLinearForms.Main.Top Coef
theorem s_one_s : St_one := by
  intro k _ _ _ P τ m φ hφ Ξ hP hτ hT hE hΞ
  have kil := globalArchimedeanVectors_kil_holds
  obtain ⟨ν, hν⟩ := (haar_measure_and_test_functions_exist ℂ (m + 1)).1
  obtain ⟨l, h1, h2⟩ := hi kil P hP hτ hT ⟨m + 1, m.succ_pos, φ, hφ⟩ ν hν (temperedAE_of_eigen_under_ramanujan _ hE)
  obtain ⟨r, hr⟩ := s_ArchimedeanBounds_convolutionImprovesBounds ℂ m ν l hν h1 fun h => by
    obtain ⟨ν', hν'⟩ := (haar_measure_and_test_functions_exist ℂ m).1
    obtain ⟨W, w1, w2, w3⟩ := exists_whittakerType_apply_one_ne_zero s_converseTheoremPreliminaries_St_base s_Rw_St_co4 hφ
    obtain ⟨lam, q1, q2⟩ := s_PoincareParseval_St_low0 k ℂ P m h ν' W hP hν' (flat_s k m) (fun φ' h' e => hi kil P hP hτ hT _ ν' hν' e) w1 w2 w3
    exact ⟨lam, q1, s_ArchimedeanBounds_St_low ℂ m ν' lam hν' q1 q2⟩
  exact coef k ℂ P m ν φ hφ l r Ξ hΞ hP hν hE h2 hr
end GeneralLinearForms.Link.A
end
end

section
namespace GeneralLinearForms.Link
open A
theorem allowedExponents_of_halfIntegral : A.Alw := s_allowed (cowling_haagerup_howe_bound s_space s_theta s_one_s (s_dense s_space)) s_smooth s_place s_cls s_ker s_pair
end GeneralLinearForms.Link
end

section
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.DirichletMeans
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
section
variable (K : Type) [Field K] [NumberField K]
end
section
variable {k : Type} [Field k] [NumberField k]
end
structure Pre_s (R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop) : Prop where
  level : ∀ (E : Type) [Field E] [NumberField E], Nonempty (Level E (R E))
  one : R ℚ SatakeSystemBackground.one
  congr : ∀ (E : Type) [Field E] [NumberField E] α β, R E α → α =ᶠ[cofinite] β → R E β
  sum : ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (c : Fin r → Sys E), (∀ i, R E (c i)) → R E (∑ i, c i)
  twist : ∀ (E : Type) [Field E] [NumberField E] α e, R E α → Chr e → R E (tw α e)
  induce : ∀ (E : Type) [Field E] [NumberField E] α, R E α → R ℚ (inductionToRat α)
  restrict : ∀ (E : Type) [Field E] [NumberField E] γ, R ℚ γ → R E (res E γ)
def St_part_s : Prop := ∀ R, Pre_s R → (∀ (K : Type) [Field K] [NumberField K], (∀ α, R K α → IsWeaklyAutomorphic α) → ∀ S c, IsUnimodularCuspidalOff S c →
    Simple (R K) c ∧ ∀ α δ, R K α → IsWeaklyAutomorphic δ → α =ᶠ[cofinite] c + δ → R K c) ∧
  (Irs → (∀ γ, R ℚ γ → IsWeaklyAutomorphic γ) → ∀ (K : Type) [Field K] [NumberField K], (∀ S c, IsUnimodularCuspidalOff S c → R K c) → ∀ S c, IsUnimodularCuspidalOff S c → R ℚ c)
def St_pre_s : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  Pre_s fun _ _ _ => LanglandsGroupTheory.Represents Θ
end GeneralLinearForms.Descent
end
end

section
open RamanujanSelberg
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
theorem unr_s (k : Type) [Field k] [NumberField k] : Main.Unramified k := UnderRamanujan.unr k
end GeneralLinearForms.Descent
end

section
open NumberField Filter Topology Complex RamanujanSelberg Automorphic Automorphic.Primes FormsAsCovers.Close
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
namespace Geo
variable {k : Type} [Field k] [NumberField k]
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L}
end Geo
theorem s_geo_s : St_geo := by
  intro R L _ _ Θ hE k _ _ H n f G
  rcases le_or_gt n 2 with hn | hn
  · exact represents_low hE Θ hn f
  by_contra na
  obtain ⟨g, hg⟩ := (s_eig k).2 n (by omega) (ofReleaseK f)
  have ha : IsUnimodularCuspidalOff f.S (FormsAsCovers.Statement.params f) := ⟨⟨g, hg⟩, fun v hv => unr_s k g v _ (hg v hv)⟩
  have hb : IsUnimodularCuspidalOff f.S (cj (FormsAsCovers.Statement.params f)) := ⟨(Main.Top.s_RankinSelbergIntegrals_satakeTheoryBasicProperties k).cj _ _ ha.1, fun v hv z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact (RCLike.norm_conj _).trans (ha.2 v hv w hw)⟩
  have bA := (auxiliary_assembly_step_holds k).tm _ ha.tm
  have e (v) : tr (cj (FormsAsCovers.Statement.params f)) v = conj (tr (FormsAsCovers.Statement.params f) v) := (map_multiset_sum conj _).symm
  obtain ⟨r1, r2⟩ := R k _ _ _ ha hb
  refine G hn L Θ hE (fun L' _ _ Θ' s => ?_) (Geo.persists (A := tr (FormsAsCovers.Statement.params f)) bA r1 (r2.imp (fun h => by simpa only [e] using h) fun ⟨t, h⟩ =>
    ⟨t, (ev_notMem f.S).mono fun v hv => ?_⟩))
  · have u := Geo.uncorrelated (Θ := Θ') bA fun α h => let ⟨_, _, _, hc, e⟩ := H α (h.transfer s); Geo.orth R ha na hc e
    have u1 := u 1
    have u2 := u (-I)
    simp only [one_mul, neg_mul, neg_re, I_mul_re, neg_neg] at u1 u2
    exact ⟨u1, u2⟩
  · rw [← e]
    refine (congrArg Multiset.sum (h v hv)).trans ?_
    rw [Multiset.sum_map_mul_right, Multiset.map_id']; rfl
end GeneralLinearForms.Descent
end
end

section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.LanglandsGroupStatements.Pair
namespace Part
variable {K : Type} [Field K] [NumberField K] {α β δ c : Sys K} {S : Finset (Pl K)}
end Part
open GeneralLinearForms.Descent.Part
theorem s_part_s : St_part_s := by
  intro R P
  have A : ∀ (K : Type) [Field K] [NumberField K], (∀ α, R K α → IsWeaklyAutomorphic α) → ∀ S c, IsUnimodularCuspidalOff S c →
      Simple (R K) c ∧ ∀ α δ, R K α → IsWeaklyAutomorphic δ → α =ᶠ[cofinite] c + δ → R K c := by
    intro K _ _ ds S c hc
    have M := auxiliary_assembly_step_holds K
    have cc := ((was K).cuspCondition₂ S c hc).2
    have bc := bt hc.wa
    refine ⟨fun β γ hβ hγ h => ?_, fun α δ hα wδ e => ?_⟩
    · rcases two (ds β hβ) (ds γ hγ) (h.mono fun v hv => hv.2.2) cc with z | z
      all_goals obtain ⟨v, -, a, a'⟩ := ((degs K).inf.and_eventually (h.and z)).exists
      exacts [a.1 a', a.2.1 a']
    obtain ⟨Λ⟩ := P.level K
    obtain ⟨-, r, ρ, hρ, s⟩ := spl K _ Λ α hα
    have wρ := fun t => ds _ (hρ t).1
    obtain ⟨t, ht⟩ : ∃ t, ¬ HasMeanInnerProduct (tr c) (tr (ρ t)) 0 := by
      by_contra! h
      have x := sum_r M Finset.univ (fun t => tr (ρ t)) (fun _ => 0) bc fun t _ => ⟨bt (wρ t), h t⟩
      obtain ⟨n, hn⟩ := (waP K _ _ hc.wa wδ).1
      have y := unique (congr M bc (bd_sum _ _ fun t _ => bt (wρ t)) .rfl (s.symm.trans (ta e)) x) (add_r M bc bc (bt wδ) cc hn)
      rw [Finset.sum_const_zero] at y
      have : 0 = 1 + n := by exact_mod_cast y
      omega
    obtain ⟨δ', w', e'⟩ := mem K S c _ hc (wρ t) ht
    refine P.congr K _ _ (hρ t).1 ?_
    filter_upwards [e', (two hc.wa w' e' (hρ t).2).resolve_left (ne hc)] with v h1 h2
    rw [h1, Pi.add_apply, h2, Pi.zero_apply, add_zero]
  refine ⟨A, fun ir ds K _ _ hK S c hc => ?_⟩
  have I := ir K
  have M := auxiliary_assembly_step_holds ℚ
  have wr := I.up c hc.wa
  have wα : IsWeaklyAutomorphic (IR K c) := I.down _ wr
  have rα : R ℚ (IR K c) := by
    obtain ⟨T, r, b, hb, e⟩ := wr.fam
    exact P.induce K _ (P.congr K _ _ (P.sum K r b fun i => hK T _ (hb i)) ((ev_notMem T).mono fun v hv => by rw [e v hv, Finset.sum_apply]))
  have nz : ¬ HasMeanInnerProduct (tr c) (tr (IR K c)) 0 := fun h => by
    have z : HasMeanInnerProduct (tr (IR K c)) (tr (IR K c)) 0 := by
      refine M.zero _ fun ε hε => ⟨_, _, bd_smul (Module.finrank ℚ K : ℂ) (bounded_mul_conj (bt hc.wa) (bt wα)), .of_forall fun v => ?_, M.mul _ _ _ h, by simpa using hε.le⟩
      obtain ⟨m, hm, -, e⟩ := I.pow v 1
      have e1 : tr (IR K c) v = m * tr c v := by simpa [FunctorialLifts₂.ps, tr] using e c
      have e2 : ((Module.finrank ℚ K : ℂ) • fun v => tr c v * conj (tr (IR K c) v)) v = ((Module.finrank ℚ K * (m * ‖tr c v‖ ^ 2) : ℝ) : ℂ) := by
        simp only [Pi.smul_apply, smul_eq_mul, e1, map_mul, map_natCast]
        push_cast
        rw [← mul_conj']
        ring
      rw [e2, ofReal_re, norm_mul, RCLike.norm_conj, e1, norm_mul, Complex.norm_natCast]
      have : (m : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast hm
      have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ m * ‖tr c v‖ ^ 2)
      linarith
    refine ne hc ((zero wα z).mono fun v hv => ?_)
    obtain ⟨m, -, m0, e⟩ := I.pow v 0
    simpa [FunctorialLifts₂.ps, hv, (m0 rfl).ne'] using e c
  obtain ⟨δ, w, e⟩ := mem ℚ S c _ hc wα nz
  exact (A ℚ ds S c hc).2 _ δ rα w e
end GeneralLinearForms.Descent
end

section
open NumberField Filter RamanujanSelberg
namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link
theorem s_pre_s : St_pre_s := by
  intro L _ _ Θ hE
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  have Λ (E : Type) [Field E] [NumberField E] : LanglandsGroupTheory.Labels N E := (UnderRamanujan.labels hE hA E).some
  have chr : ∀ (E : Type) [Field E] [NumberField E] (e : Pl E → ℂ), Chr e → LanglandsGroupTheory.Represents Θ (ch e) := fun E _ _ e he => by
    obtain ⟨χ, hχ⟩ := (allFieldsUnramifiedCharacterRules_holds E).idele e he
    have h : LanglandsGroupTheory.Represents Θ fun v : Pl E => ({charAt v χ} : Multiset ℂ) := hE.character Θ ⟨χ, rfl⟩
    exact h.congr (.of_forall fun v => by rw [hχ]; rfl)
  refine ⟨fun E _ _ => ⟨level hA (Λ E)⟩, chr ℚ _ (allFieldsUnramifiedCharacterRules_holds ℚ).one,
    fun _ _ _ _ _ a e => a.congr e, fun E _ _ r c h => ?_, fun E _ _ α e a he => ?_, fun K _ _ α a => ?_, fun K _ _ γ h => ?_⟩
  · exact Finset.sum_induction c _ (fun _ _ a b => a.add b) ⟨Z, N, Λ E, 0, 1, .of_forall fun v u _ => by simp⟩ fun i _ => h i
  · have h : LanglandsGroupTheory.Represents Θ fun v => tensor (α v) (ch e v) := a.tensor (chr E e he)
    refine h.congr (.of_forall fun v => ?_)
    simp [multiset_tensor_eq_ten, ten, tw, ch, Multiset.bind_singleton]
  · have d := degs K
    refine a.induce ((d.evP _ (indM K α α (spl K _ (level hA (Λ K)) α a).1).2.2).mono fun p hp w hw => ?_)
    replace hw := Maass.Legs.mem_primesAbove.1 hw
    refine ⟨fun h0 => by simpa using hp w hw 0 h0, fun x => ?_⟩
    have : {v : Pl K | v.under (𝓞 ℚ) = w} = Maass.Legs.primesAbove K p := Set.ext fun v => (Maass.Legs.mem_primesAbove.trans (d.mem p w hw v)).symm
    change ((inductionToRat α w).map fun z => 1 - z * x).prod = ∏ v ∈ Maass.Legs.primesAbove K p, ((α v).map fun z => 1 - z * x ^ primeDegreeK v).prod
    rw [inductionToRat, WhittakerExponentBound.ind, this, finsum_mem_coe_finset, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Multiset.coe_mapAddMonoidHom, Multiset.map_bind, Multiset.prod_bind, ← (d.deg v).1]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => prod_nthRoots ?_ z x)
    rw [primeDegreeK, ArithmeticFunction.cardFactors_pos_iff_one_lt]
    exact NumberField.HeightOneSpectrum.one_lt_absNorm v
  · refine h.restrict (Λ K) (.of_forall fun p w hw v hv => ?_)
    change res K γ v = (γ w).map (· ^ primeDegreeK v)
    rw [res, ((degs K).mem p w (Maass.Legs.mem_primesAbove.1 hw) v).1 (Maass.Legs.mem_primesAbove.1 hv), ((degs K).deg v).1]
end GeneralLinearForms.Descent
end
