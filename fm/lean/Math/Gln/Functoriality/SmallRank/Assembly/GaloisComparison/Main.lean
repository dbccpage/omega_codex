import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.LocalIrreducibility
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Main02
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.RamanujanSelberg
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
section

open scoped Matrix

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData

theorem irr_tr {k I : Type} [Field k] {n m : ℕ} {A : Matrix (Fin n) (Fin m) k}
    {B : Matrix (Fin m) (Fin n) k} (h1 : A * B = 1) (h2 : B * A = 1)
    {x : I → Matrix (Fin n) (Fin n) k} {y : I → Matrix (Fin m) (Fin m) k} {c : I → k}
    (e : ∀ i, x i * A = A * (c i • y i))
    (h : ∀ V : Submodule k (Fin n → k), (∀ i, ∀ v ∈ V, x i *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (V : Submodule k (Fin m → k)) (hV : ∀ i, ∀ v ∈ V, y i *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hx : ∀ i, B * x i = c i • (y i * B) := fun i => by
    have : x i = A * (c i • y i) * B := by rw [← e, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.smul_mul]
  have hs : Function.Surjective B.mulVecLin := fun v =>
    ⟨A *ᵥ v, by simp [Matrix.mulVec_mulVec, h2]⟩
  rcases h (V.comap B.mulVecLin) (fun i v hv => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, hx, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact V.smul_mem _ (hV i _ hv)) with h | h
  · left; rw [← Submodule.map_comap_eq_of_surjective hs V, h, Submodule.map_bot]
  · right
    rw [← Submodule.map_comap_eq_of_surjective hs V, h, Submodule.map_top,
      LinearMap.range_eq_top.2 hs]

variable {m : ℕ} {ι : PrimeWithPadicComplexIso} {F K : TotallyRealSubfield}

theorem TwIso.irreducible_generic_of_twistIso {r : MatrixGaloisRep ι K} {ρ : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol ι.l)} (t : TwIso r ρ)
    {H : Subgroup CharactersWithLocalConditions.G} (hH : H ≤ GG K)
    (h : ∀ V : Submodule ι.k (Fin r.n → ι.k),
      (∀ g : GG K, g.1 ∈ H → ∀ v ∈ V, r.ρ g *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    AutomorphyLiftingStatement.Irr H (AutomorphyLiftingStatement.gen ρ) := fun V hV => by
  obtain ⟨A, B, h1, h2, e⟩ := t
  exact irr_tr (I := H) h1 h2 (fun g => e ⟨g, hH g.2⟩)
    (fun U hU => h U fun g hg => hU ⟨g, hg⟩) V fun g => hV g g.2

theorem TwIso.irreducible_of_twistIso {r : MatrixGaloisRep ι K} {ρ : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol ι.l)} (t : TwIso r ρ) (hm : 0 < m)
    (h : AutomorphyLiftingStatement.Irr (CharactersWithLocalConditions.Gal K.K) (AutomorphyLiftingStatement.gen ρ)) : r.Irred := by
  obtain ⟨A, B, h1, h2, e⟩ := t
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, fun V hV => ?_⟩
  · have : IsEmpty (Fin r.n) := h0 ▸ inferInstance
    have := congrFun (congrFun h2 ⟨0, hm⟩) ⟨0, hm⟩
    simp [Matrix.mul_apply] at this
  · refine irr_tr (I := GG K) (x := fun g => (AutomorphyLiftingStatement.gen ρ g).val) (y := r.ρ)
      (c := fun g => (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2))⁻¹) h2 h1 (fun g => ?_)
      (fun U hU => h U fun g hg => hU ⟨g, hg⟩) V hV
    have c0 : AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) ≠ 0 := pow_ne_zero _ (AutomorphyLiftingStatement.eps_ne _)
    have : r.ρ g = A * (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • (AutomorphyLiftingStatement.gen ρ g).val) * B := by
      rw [← e, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [this, Matrix.mul_smul B, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul,
      Matrix.smul_mul, smul_smul, inv_mul_cancel₀ c0, one_smul]

theorem TwIso.iso (h : F ≤ K) {r : MatrixGaloisRep ι F} {r' : MatrixGaloisRep ι K} {ρ ρ' : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol ι.l)}
    (t : TwIso r ρ) (t' : TwIso r' ρ') (i : AutomorphyLiftingStatement.Iso (CharactersWithLocalConditions.Gal K.K) (AutomorphyLiftingStatement.gen ρ) (AutomorphyLiftingStatement.gen ρ')) :
    r'.Iso (r.res h) := by
  obtain ⟨A, B, h1, h2, e⟩ := t
  obtain ⟨A', B', h1', h2', e'⟩ := t'
  obtain ⟨X, i⟩ := i
  change ∃ (A : Matrix (Fin r'.n) (Fin r.n) ι.k) (B : Matrix (Fin r.n) (Fin r'.n) ι.k), A * B = 1 ∧
    B * A = 1 ∧ ∀ g : GG K, r'.ρ g * A = A * r.ρ ⟨g, GG_antitone h g.2⟩
  refine ⟨A' * X.val * B, A * X⁻¹.val * B', ?_, ?_, fun g => ?_⟩
  · calc _ = A' * (X.val * (B * A) * X⁻¹.val) * B' := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [h2, h1']
  · calc _ = A * (X⁻¹.val * (B' * A') * X.val) * B := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [h2', h1]
  · have a : r.ρ ⟨g, GG_antitone h g.2⟩ = A * (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • (AutomorphyLiftingStatement.gen ρ g).val) * B := by
      have := e ⟨g, GG_antitone h g.2⟩
      rw [← this, Matrix.mul_assoc, h1, Matrix.mul_one]
    have b : (AutomorphyLiftingStatement.gen ρ' g).val * X.val = X.val * (AutomorphyLiftingStatement.gen ρ g).val := by
      rw [i g g.2]; simp
    calc _ = r'.ρ g * A' * X.val * B := by simp only [Matrix.mul_assoc]
      _ = A' * (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • ((AutomorphyLiftingStatement.gen ρ' g).val * X.val)) * B := by
        rw [e', Matrix.mul_assoc A', Matrix.smul_mul]
      _ = A' * X.val * (B * A) * (AutomorphyLiftingStatement.eps ι.l g ^ (m / 2) • (AutomorphyLiftingStatement.gen ρ g).val) * B := by
        rw [b, h2, Matrix.mul_one, Matrix.mul_assoc A' X.val, Matrix.mul_smul X.val]
      _ = _ := by rw [a]; simp only [Matrix.mul_assoc]

theorem linkBAll : SelfDualFormsComparison := by
  intro W m W9 C T F K h τ B hB
  obtain ⟨π, hπ, i⟩ := T F.K K.K (C.e F τ).1 h ⟨K.fd, K.tr⟩ (C.e F τ).2
    ⟨B, fun l p e hl => (C.gal F τ ⟨l, p, e⟩).irreducible_generic_of_twistIso le_rfl fun V hV =>
      (hB ⟨l, p, e⟩ hl).2 V fun g => hV g g.2⟩
  refine ⟨(C.e K).symm ⟨π, hπ⟩, fun ι => (C.gal F τ ι).iso h (C.gal K _ ι) ?_⟩
  rw [Equiv.apply_symm_apply]
  exact i ι.l ι.e

theorem galoisComparisonImplication_holds : GaloisComparisonImplication := by
  intro W H F K h τ B hp ho ra sd hB
  obtain ⟨W9, ⟨C⟩, T⟩ := H _ hp (by rintro e; rw [e] at ho; exact absurd ho (by decide))
  obtain ⟨τ', i⟩ := linkBAll W _ W9 C T h ⟨τ, rfl, ra, sd⟩ B hB
  exact ⟨τ'.1, τ'.2.1, τ'.2.2.1, τ'.2.2.2, fun ι _ => i ι⟩

theorem lem12Nine : DictionaryAuxiliaryProperty := by
  intro W m W9 hm h2 C L F π l p e N hπ hi hN hFN
  let F' : TotallyRealSubfield := ⟨F, hπ.1.1, hπ.1.2⟩
  obtain ⟨τ, hτ⟩ := (C.e F').surjective ⟨π, hπ⟩
  have t := C.gal F' τ ⟨l, p, e⟩
  rw [hτ] at t
  refine t.irreducible_generic_of_twistIso (CharactersWithLocalConditions.Gal_anti hFN) fun V hV => ?_
  refine L F' τ.1 ⟨l, p, e⟩ (τ.2.1.symm ▸ hm) (τ.2.1.symm ▸ hm.odd_of_ne_two h2) τ.2.2.1 τ.2.2.2
    (t.irreducible_of_twistIso hm.pos hi) ((CharactersWithLocalConditions.Gal N).subgroupOf _) ?_ V hV
  exact (CharactersWithLocalConditions.isOpen_Gal N).preimage continuous_subtype_val

end GaloisComparison
end
section

namespace GaloisComparison
open AutomorphyLiftingStatement AutomorphyLiftingStatement.World

theorem linkLocal : LinkLocal := fun _ _ _ hm hK C T L =>
  { L with
    st_lift := st_lift hm hK L, st_of_simB := steinberg_of_special_of_similar hm C T L, st_irr := st_irr C L,
    prop72 := prop72_of hm L }

theorem thmB9 {W : SymmetricPowerDeduction.AutomorphicData} (nt : NumberTheoryFacts) (gf : SymmetricPowerDeduction.GalFacts W) (se : Serre W) {m : ℕ}
    (hm : m.Prime) (h2 : m ≠ 2) {W9 : World m} {J : ℕ} {Q : ℕ → ℕ} (C : SelfDualFormsDictionary W9 W)
    (I : GaloisComparisonHypotheses W9 J Q) : W9.SelfDualTotallyRealBaseChange := by
  have h3 : 3 ≤ m := by have := hm.two_le; omega
  have H := section9 m W9 J Q hm h2
    ⟨nt.cheb, nt.a21, nt.pt, nt.chebDen, nt.classCheb, nt.hermite, I.ind, I.compat,
      linkLocal m W9 Q hm.pos nt.kummer I.compat I.printed I.loc, I.printed,
      lem12Nine W m W9 hm h2 C (galoisComparisonOfSerre_holds W gf se),
      link92 m W9 J h3 (link92S m W9 J I.compat (bigImageOfResidualStructure_holds m W9 J h3 I.compat I.p92)), I.p63⟩
  exact I.lift.elim (fun T => (H.1 T).2) fun ⟨p, T⟩ => (H.2 p T).2

theorem thmB_l12 {W : SymmetricPowerDeduction.AutomorphicData} (nt : NumberTheoryFacts) (gf : SymmetricPowerDeduction.GalFacts W) (se : Serre W)
    (h9 : ∀ m : ℕ, m.Prime → m ≠ 2 → ∃ (W9 : World m) (J : ℕ) (Q : ℕ → ℕ),
      Nonempty (SelfDualFormsDictionary W9 W) ∧ GaloisComparisonHypotheses W9 J Q) : SymmetricPowerDeduction.SelfDualPrimeRankBaseChange W ∧ SymmetricPowerDeduction.IrreducibleOnOpenSubgroups W :=
  ⟨galoisComparisonImplication_holds W fun m hm h2 => by
    obtain ⟨W9, J, Q, ⟨C⟩, I⟩ := h9 m hm h2
    exact ⟨W9, ⟨C⟩, thmB9 nt gf se hm h2 C I⟩, galoisComparisonOfSerre_holds W gf se⟩

theorem final : Final := fun W nt lf af gf se A l11 l58 h9 =>
  have B := thmB_l12 nt gf se h9
  have H : SymmetricPowerDeduction.Hyp W := ⟨SymmetricPowerDeduction.main_FieldFacts, nt.brauer, lf, af, gf, A, B.1, l11, B.2, l58⟩
  ⟨H, SymmetricPowerDeduction.main_C1 H, SymmetricPowerDeduction.main_weakTensorProductTransfer H, SymmetricPowerDeduction.main_C2 H, SymmetricPowerDeduction.main_temperedAECriterion H, SymmetricPowerDeduction.main_archimedeanTemperedOfTemperedAE H,
    SymmetricPowerDeduction.main_C3 H, SymmetricPowerDeduction.main_C4 H, SymmetricPowerDeduction.main_ramanujanSelbergRankTwo H⟩

theorem final' : ConclusionOfAutomorphicHypotheses := fun W nt lf af gf se A l11 =>
  final W nt lf af gf se A (link11 W lf af l11)

theorem main : GaloisComparisonImplication ∧ SelfDualFormsComparison ∧ AuxiliaryPropertyOfSerre ∧ DictionaryAuxiliaryProperty ∧ DictionaryConsistent ∧ PolarCheck ∧ AdequacyOfLargeImage ∧
    LargeImageRestriction ∧ BigImageOfResidualStructure ∧ LinkLocal ∧ TransferIrreducibilityReduction ∧ Final ∧ ConclusionOfAutomorphicHypotheses :=
  ⟨galoisComparisonImplication_holds, linkBAll, galoisComparisonOfSerre_holds, lem12Nine, dictionaryConsistent_holds, polarCheck, link92, link92S, bigImageOfResidualStructure_holds,
    linkLocal, link11, final, final'⟩

end GaloisComparison

end
section
namespace GaloisDictionaryForms
open SymmetricPowerDeduction
def Main : Prop := ∀ (W : AutomorphicData) (D : AutomorphicComparison.AutomorphicDictionary W), D.Inputs → GaloisComparison.NumberTheoryFacts → LocalFacts W → AutFacts W →
  GalFacts W → GaloisComparison.Serre W → GaloisComparison.TransferAutomorphicProperties W →
  (∀ m : ℕ, m.Prime → m ≠ 2 → ∃ (W9 : AutomorphyLiftingStatement.World m) (J : ℕ) (Q : ℕ → ℕ),
    Nonempty (GaloisComparison.SelfDualFormsDictionary W9 W) ∧ GaloisComparison.GaloisComparisonHypotheses W9 J Q) →
  (C1 W ∧ WeakTensorProductTransfer W ∧ C2 W ∧ TemperedAECriterion W ∧ ArchimedeanTemperedOfTemperedAE W ∧ RamanujanRankLeFive₂ W ∧ SymmetricPowerIsobaricLift W ∧ RamanujanSelbergRankTwo W) ∧
  (AutomorphicComparison.SquareIntegrableParameterBounded D.R → AutomorphicComparison.RamanujanBoundLowRank)
theorem main : Main := fun W D I nt lf af gf se l h9 =>
  have l11 := GaloisComparison.link11 W lf af l
  have A := AutomorphicComparison.linkA W D I lf af gf l11
  have B := (GaloisComparison.final W nt lf af gf se A.2.1 l11 A.2.2.2 h9).2
  ⟨B, fun h => AutomorphicComparison.ramConc D h B.2.2.2.2.2.1⟩
end GaloisDictionaryForms
end
