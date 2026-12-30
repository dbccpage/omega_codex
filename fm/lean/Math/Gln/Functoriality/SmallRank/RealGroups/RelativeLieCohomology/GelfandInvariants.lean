import Gln.Functoriality.SmallRank.RealGroups.ComplexGLnCohomology.GelfandInvariantsPrincipalSeries
import Gln.Functoriality.SmallRank.LieTheory.CommutingSL2.LowestWeight
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.LocalCalculus
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.LieTheory.CommutingSL2.CochainAlgebra
section
open Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt
open AutomorphicRepresentationsGL hiding ev
open AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.E LocalHarmonicAnalysis.NumberFieldFlath
theorem pp_eq_zero_of_half {lam : Fin (1 + 1) → ℂ} (h : (lam 0 = 1 / 2 ∧ lam 1 = -1 / 2) ∨ (lam 0 = -1 / 2 ∧ lam 1 = 1 / 2)) (k : ℕ) (hk : 1 ≤ k) :
    UnitaryWhittaker.pp lam k = 0 := by
  have z : (PowerSeries.mk fun j : ℕ => (0 : ℂ) ^ j) = 1 := by
    ext j
    cases j <;> simp [PowerSeries.coeff_one]
  have o : (PowerSeries.mk fun j : ℕ => (1 : ℂ) ^ j) * (1 - PowerSeries.X) = 1 := by
    rw [show (PowerSeries.mk fun j : ℕ => (1 : ℂ) ^ j) = PowerSeries.mk 1 by ext; simp]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ
  have key : ∀ a b : ℂ, a = 1 / 2 → b = -1 / 2 → ((1 - PowerSeries.C (a + (2 + 1) / 2) * PowerSeries.X) * PowerSeries.mk fun j => (a + (2 - 1) / 2) ^ j) *
      ((1 - PowerSeries.C (b + (2 + 1) / 2) * PowerSeries.X) * PowerSeries.mk fun j => (b + (2 - 1) / 2) ^ j) =
      (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X : PowerSeries ℂ) := by
    rintro a b rfl rfl
    have e1 : (1 / 2 + (2 + 1) / 2 : ℂ) = 2 := by norm_num
    have e2 : (1 / 2 + (2 - 1) / 2 : ℂ) = 1 := by norm_num
    have e3 : (-1 / 2 + (2 + 1) / 2 : ℂ) = 1 := by norm_num
    have e4 : (-1 / 2 + (2 - 1) / 2 : ℂ) = 0 := by norm_num
    rw [e1, e2, e3, e4, z, mul_one, map_one, one_mul, mul_assoc, o, mul_one]
  have c : ∀ j, 2 ≤ j → PowerSeries.coeff j (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X : PowerSeries ℂ) = 0 := fun j hj => by
    rw [map_sub, PowerSeries.coeff_one, if_neg (by omega), PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega)]
    simp
  have card : ((Fintype.card (Fin (1 + 1)) : ℕ) : ℂ) = 2 := by simp
  rw [UnitaryWhittaker.pp, card, show (∏ i : Fin (1 + 1), ((1 - PowerSeries.C (lam i + (2 + 1) / 2) * PowerSeries.X) *
      PowerSeries.mk fun j => (lam i + (2 - 1) / 2) ^ j)) = (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X : PowerSeries ℂ) from ?_, c _ (by omega), neg_zero]
  rw [Fin.prod_univ_two]
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact key _ _ a b
  · rw [mul_comm]; exact key _ _ b a
variable {σ : SymplecticTransfer.URep (GL (Fin (1 + 1)) ℂ)} {a : σ.E}
theorem half_of {b : Fin (1 + 1) → ℤ × ℂ} (hb : ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)) = Finset.univ.val.map b) :
    (b 0 = (1, 0) ∧ b 1 = (-1, 0)) ∨ (b 0 = (-1, 0) ∧ b 1 = (1, 0)) := by
  have e : (Finset.univ.val.map b) = {b 0, b 1} := by
    simp [Fin.univ_val_map]
    rfl
  rw [e] at hb
  simp only [Multiset.insert_eq_cons] at hb
  rcases Multiset.cons_eq_cons.1 hb with ⟨p, q⟩ | ⟨n, r, p, q⟩
  · left; exact ⟨p.symm, (Multiset.singleton_inj.1 q).symm⟩
  · right
    have h1 : ({(-1, 0)} : Multiset (ℤ × ℂ)) = (b 0) ::ₘ r := p
    have h2 : ({b 1} : Multiset (ℤ × ℂ)) = (1, 0) ::ₘ r := q
    have c : Multiset.card r = 0 := by
      have := congrArg Multiset.card h1
      simpa using this
    have : r = 0 := Multiset.card_eq_zero.1 c
    subst this
    exact ⟨(Multiset.singleton_inj.1 h1).symm, Multiset.singleton_inj.1 h2⟩
theorem val_Q (ha : a ≠ 0) (hp : HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule σ a) {(1, 0), (-1, 0)}) (m : ℕ) (hm : 1 ≤ m) :
    (holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace = 0 ∧ (antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ) ^ m).trace = 0 := by
  obtain ⟨b, -, hb, T, t, f, hf, f0⟩ := hp
  rw [span_principalSeriesKFinite] at t hf
  obtain ⟨S, s1, s2⟩ := S_ex σ (k := fun i => (b i).1) (u := fun i => (b i).2) ha t
  have w0 : S ⟨f, hf⟩ ≠ 0 := fun e => f0 (by rw [← s1 ⟨f, hf⟩, e, map_zero])
  have hh := half_of hb
  have p1 : UnitaryWhittaker.pp (fun i => (b i).2 + ((b i).1 : ℂ) / 2) m = 0 := pp_eq_zero_of_half (by
    rcases hh with ⟨x, y⟩ | ⟨x, y⟩
    · left; simp [x, y]
    · right; simp [x, y]) m hm
  have p2 : UnitaryWhittaker.pp (fun i => (b i).2 - ((b i).1 : ℂ) / 2) m = 0 := pp_eq_zero_of_half (by
    rcases hh with ⟨x, y⟩ | ⟨x, y⟩
    · right; simp [x, y]; norm_num
    · left; simp [x, y]; norm_num) m hm
  constructor
  · have c1 := intertwine_trace_pow S (E := holomorphicPartMatrix (A := End ℂ (PP (fun i => (b i).1) fun i => (b i).2)) (RealLinearDerivedAction (gk _)))
      (E' := holomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_holE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_holE_principalSeries, map_smul, p1, zero_smul] at c1
    refine LinearMap.ext fun v => ?_
    have := eig_all σ (fun k hk => hol_K σ hk m) (fun X => hol_comm (realLieAction_lie σ) m X) w0 (c := 0) (by rw [← c1, zero_smul]) v
    simpa using this
  · have c1 := intertwine_trace_pow S (E := antiholomorphicPartMatrix (A := End ℂ (PP (fun i => (b i).1) fun i => (b i).2)) (RealLinearDerivedAction (gk _)))
      (E' := antiholomorphicPartMatrix (A := End ℂ (KFiniteVectorSpace σ)) (RealLieAction σ)) (fun a' b' v' => intertwines_antiE S s2 a' b' v') m ⟨f, hf⟩
    rw [gelfandInvariant_antiE_principalSeries, map_smul, p2, zero_smul] at c1
    refine LinearMap.ext fun v => ?_
    have := eig_all σ (fun k hk => anti_K σ hk m) (fun X => anti_comm (realLieAction_lie σ) m X) w0 (c := 0) (by rw [← c1, zero_smul]) v
    simpa using this
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Complex Module
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt
section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {E : Matrix (Fin (1 + 1)) (Fin (1 + 1)) A}
theorem s2a {M : Type} [AddCommMonoid M] (g : Fin (1 + 1) → M) : ∑ j, g j = g 0 + g 1 := Fin.sum_univ_two g
theorem tr1 : (E ^ 1).trace = E 0 0 + E 1 1 := by
  simp [Matrix.trace, s2a]
theorem tr2 : (E ^ 2).trace = E 0 0 * E 0 0 + E 0 1 * E 1 0 + (E 1 0 * E 0 1 + E 1 1 * E 1 1) := by
  simp [Matrix.trace, pow_two, Matrix.mul_apply, s2a]
theorem gr3 (h : SatisfiesGlRelations E) : ((1 / 2 : ℂ) • (E 0 0 - E 1 1)) * E 0 1 - E 0 1 * ((1 / 2 : ℂ) • (E 0 0 - E 1 1)) = E 0 1 ∧
    ((1 / 2 : ℂ) • (E 0 0 - E 1 1)) * E 1 0 - E 1 0 * ((1 / 2 : ℂ) • (E 0 0 - E 1 1)) = -E 1 0 ∧
    E 0 1 * E 1 0 - E 1 0 * E 0 1 = (1 / 2 : ℂ) • (E 0 0 - E 1 1) + (1 / 2 : ℂ) • (E 0 0 - E 1 1) := by
  have g1 := h 0 0 0 1
  have g2 := h 1 1 0 1
  have g3 := h 0 0 1 0
  have g4 := h 1 1 1 0
  have g5 := h 0 1 1 0
  simp at g1 g2 g3 g4 g5
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module) (1 / 2 : ℂ) • g1 - (1 / 2 : ℂ) • g2
  · linear_combination (norm := module) (1 / 2 : ℂ) • g3 - (1 / 2 : ℂ) • g4
  · linear_combination (norm := module) g5
end ring
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (D : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ →ₗ[ℝ] End ℂ V)
def NegAntiholomorphicMatrix : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (End ℂ V) := of fun a b => -antiholomorphicPartMatrix D b a
variable {D}
theorem GR_R (h : IsRealLieHom D) : SatisfiesGlRelations (NegAntiholomorphicMatrix D) := fun x y a b => by
  have := satisfiesGlRelations_antiE h y x b a
  simp only [NegAntiholomorphicMatrix, of_apply, neg_mul_neg]
  rw [this]
  split_ifs <;> abel
theorem holomorphic_commute_antiholomorphic (h : IsRealLieHom D) (x y a b) : holomorphicPartMatrix D x y * NegAntiholomorphicMatrix D a b = NegAntiholomorphicMatrix D a b * holomorphicPartMatrix D x y := by
  simp only [NegAntiholomorphicMatrix, of_apply, mul_neg, neg_mul, holE_eq_holomorphicPart, antiE_eq_antiholomorphicPart, holomorphicPart_comm_antiholomorphicPart h]
theorem ad_H (sk : ∀ X u v, ⟪D X u, v⟫_ℂ = -⟪u, D X v⟫_ℂ) (a b) (x y : V) : ⟪holomorphicPartMatrix D a b x, y⟫_ℂ = ⟪x, NegAntiholomorphicMatrix D b a y⟫_ℂ := by
  simp only [NegAntiholomorphicMatrix, of_apply, holE_eq_holomorphicPart, antiE_eq_antiholomorphicPart, Hm_apply₂, Am_ap, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.neg_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right, inner_neg_right, sk]
  simp [map_ofNat]
  ring
structure GelfandInvariantsVanish (D : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ →ₗ[ℝ] End ℂ V) : Prop where
  h1 : (holomorphicPartMatrix D ^ 1).trace = 0
  h2 : (holomorphicPartMatrix D ^ 2).trace = 0
  a1 : (antiholomorphicPartMatrix D ^ 1).trace = 0
  a2 : (antiholomorphicPartMatrix D ^ 2).trace = 0
def mkTw (h : IsRealLieHom D) (sk : ∀ X u v, ⟪D X u, v⟫_ℂ = -⟪u, D X v⟫_ℂ) (g : GelfandInvariantsVanish D) : Tw V where
  a0 := (1 / 2 : ℂ) • (holomorphicPartMatrix D 0 0 - holomorphicPartMatrix D 1 1)
  ap := holomorphicPartMatrix D 0 1
  am := holomorphicPartMatrix D 1 0
  b0 := (1 / 2 : ℂ) • (NegAntiholomorphicMatrix D 0 0 - NegAntiholomorphicMatrix D 1 1)
  bp := NegAntiholomorphicMatrix D 0 1
  bm := NegAntiholomorphicMatrix D 1 0
  a0p := (gr3 (satisfiesGlRelations_holE h)).1
  a0m := (gr3 (satisfiesGlRelations_holE h)).2.1
  raisingLoweringCommutator := (gr3 (satisfiesGlRelations_holE h)).2.2
  b0p := (gr3 (GR_R h)).1
  b0m := (gr3 (GR_R h)).2.1
  bracket_bp_bm := (gr3 (GR_R h)).2.2
  c00 := by simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, holomorphic_commute_antiholomorphic h] <;> module
  c0p := by simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, holomorphic_commute_antiholomorphic h] <;> module
  c0m := by simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, holomorphic_commute_antiholomorphic h] <;> module
  cp0 := by simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, holomorphic_commute_antiholomorphic h] <;> module
  cpp := holomorphic_commute_antiholomorphic h _ _ _ _
  cpm := holomorphic_commute_antiholomorphic h _ _ _ _
  cm0 := by simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, holomorphic_commute_antiholomorphic h] <;> module
  cmp := holomorphic_commute_antiholomorphic h _ _ _ _
  cmm := holomorphic_commute_antiholomorphic h _ _ _ _
  ad0 x y := by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, ad_H sk]
    simp [map_ofNat]
  adp x y := ad_H sk _ _ _ _
  adm x y := ad_H sk _ _ _ _
  casimirA := by
    have t1 := g.h1
    have t2 := g.h2
    rw [tr1] at t1
    rw [tr2] at t2
    have e : holomorphicPartMatrix D 1 1 = -holomorphicPartMatrix D 0 0 := eq_neg_of_add_eq_zero_right t1
    rw [e] at t2 ⊢
    simp only [neg_mul, mul_neg, neg_neg] at t2
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, neg_mul, mul_neg, neg_neg, sub_neg_eq_add]
    linear_combination (norm := module) t2
  casimirB := by
    have t1 := g.a1
    have t2 := g.a2
    rw [tr1] at t1
    rw [tr2] at t2
    have e : antiholomorphicPartMatrix D 1 1 = -antiholomorphicPartMatrix D 0 0 := eq_neg_of_add_eq_zero_right t1
    simp only [NegAntiholomorphicMatrix, of_apply]
    rw [e] at t2 ⊢
    simp only [neg_mul, mul_neg, neg_neg] at t2
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add, neg_mul, mul_neg, neg_neg, sub_neg_eq_add, neg_sub_neg]
    linear_combination (norm := module) t2
variable {h : IsRealLieHom D} {sk : ∀ X u v, ⟪D X u, v⟫_ℂ = -⟪u, D X v⟫_ℂ} {g : GelfandInvariantsVanish D}
theorem Hm_eq_smul_add_smul_add_smul (X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) : HolomorphicPart D X = Tw.tt X • (mkTw h sk g).a0 + X 0 1 • (mkTw h sk g).ap + X 1 0 • (mkTw h sk g).am := by
  have t1 := g.h1
  rw [tr1] at t1
  have e : holomorphicPartMatrix D 1 1 = -holomorphicPartMatrix D 0 0 := eq_neg_of_add_eq_zero_right t1
  rw [holomorphicPart_eq_sum_holE]
  simp only [s2a, mkTw, Tw.tt, e]
  module
theorem Am_T (X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) : AntiholomorphicPart D X =
    -(conj (X 0 0) - conj (X 1 1)) • (mkTw h sk g).b0 - conj (X 1 0) • (mkTw h sk g).bp - conj (X 0 1) • (mkTw h sk g).bm := by
  have t1 := g.a1
  rw [tr1] at t1
  have e : antiholomorphicPartMatrix D 1 1 = -antiholomorphicPartMatrix D 0 0 := eq_neg_of_add_eq_zero_right t1
  rw [Am_sum]
  simp only [s2a, mkTw, NegAntiholomorphicMatrix, of_apply, e]
  module
theorem eq_Jo_of_skewHermitian (X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) (hX : Xᴴ = -X) : D X = (mkTw h sk g).CompactPartAction X := by
  have c : ∀ a b, conj (X a b) = -X b a := fun a b => by
    have := congrFun (congrFun hX b) a
    simpa using this
  rw [D_eq, Hm_eq_smul_add_smul_add_smul (h := h) (sk := sk) (g := g), Am_T (h := h) (sk := sk) (g := g)]
  simp only [Tw.CompactPartAction, Tw.j0, Tw.jp, Tw.jm, c, Tw.tt]
  module
theorem eq_Po_of_hermitian (X : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) (hX : Xᴴ = X) : D X = (mkTw h sk g).NoncompactPartAction X := by
  have c : ∀ a b, conj (X a b) = X b a := fun a b => by
    have := congrFun (congrFun hX b) a
    simpa using this
  rw [D_eq, Hm_eq_smul_add_smul_add_smul (h := h) (sk := sk) (g := g), Am_T (h := h) (sk := sk) (g := g)]
  simp only [Tw.NoncompactPartAction, Tw.c0, Tw.cp, Tw.cm, c, Tw.tt]
  module
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G (I → M2) ι κ) (hg : S.g = ⊤) (π : UnitaryContinuousRep G)
def sg (w : I) (M : M2) : I → M2 := fun i => if i = w then M else 0
theorem singleMatrix_add (w : I) (X Y : M2) : sg w (X + Y) = sg w X + sg w Y := funext fun i => by
  by_cases e : i = w <;> simp [sg, e]
theorem singleMatrix_smul (w : I) (r : ℝ) (X : M2) : sg w (r • X) = r • sg w X := funext fun i => by
  by_cases e : i = w <;> simp [sg, e]
theorem sg_commutator (w : I) (X Y : M2) : sg w (X * Y - Y * X) = sg w X * sg w Y - sg w Y * sg w X := funext fun i => by
  by_cases e : i = w <;> simp [sg, e]
theorem commutator_singleMatrix_of_ne {w w' : I} (h : w ≠ w') (X Y : M2) : sg w X * sg w' Y - sg w' Y * sg w X = 0 := funext fun i => by
  by_cases e : i = w
  · subst e
    simp [sg, h]
  · simp [sg, e]
def pg (w : I) (M : M2) : S.g := ⟨sg w M, hg ▸ Submodule.mem_top⟩
theorem exists_linear_commutator_deriv_eq {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] (S : Sym G A ι κ) (v : SmoothVectors₄ S π) :
    ∃ L : A → π.E, (∀ Z, (D S π Z v).1 = L Z.1) ∧ (∀ x y, L (x + y) = L x + L y) ∧ (∀ (r : ℝ) x, L (r • x) = (r : ℂ) • L x) ∧
    ∀ Z Z' : S.g, (D S π Z (D S π Z' v)).1 - (D S π Z' (D S π Z v)).1 = L (Z.1 * Z'.1 - Z'.1 * Z.1) := by
  obtain ⟨L, B, h1, h2, h3⟩ := jet v.2
  refine ⟨L, h2, map_add L, fun r x => by rw [map_smul, Complex.coe_smul], fun Z Z' => ?_⟩
  show S.DL π Z (S.DL π Z' v) - S.DL π Z' (S.DL π Z v) = _
  rw [h3, h3, h1 Z'.1, map_sub]; abel
def SmoothVectorActionAtPlace (w : I) : M2 →ₗ[ℝ] End ℂ (SmoothVectors₄ S π) := reR (fun M => D S π (pg S hg w M))
  (fun X Y => LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨L, h, a, -, -⟩ := exists_linear_commutator_deriv_eq π S v
    show (D S π (pg S hg w (X + Y)) v).1 = (D S π (pg S hg w X) v).1 + (D S π (pg S hg w Y) v).1
    rw [h, h, h, ← a]
    exact congrArg L (singleMatrix_add w X Y)))
  (fun r X => LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨L, h, -, a, -⟩ := exists_linear_commutator_deriv_eq π S v
    show (D S π (pg S hg w (r • X)) v).1 = (r : ℂ) • (D S π (pg S hg w X) v).1
    rw [h, h, ← a]
    exact congrArg L (singleMatrix_smul w r X)))
theorem Dw_apply_eq_D_pg (w : I) (M : M2) : SmoothVectorActionAtPlace S hg π w M = D S π (pg S hg w M) := rfl
theorem lieR_Dw (w : I) : IsRealLieHom (SmoothVectorActionAtPlace S hg π w) := fun X Y => LinearMap.ext fun v => Subtype.ext (by
  obtain ⟨L, h, -, -, b⟩ := exists_linear_commutator_deriv_eq π S v
  have := b (pg S hg w X) (pg S hg w Y)
  show (D S π (pg S hg w (X * Y - Y * X)) v).1 = (D S π (pg S hg w X) (D S π (pg S hg w Y) v)).1 - (D S π (pg S hg w Y) (D S π (pg S hg w X) v)).1
  rw [this, h]
  exact congrArg L (sg_commutator w X Y))
theorem inner_Dw_left_eq_neg_inner_Dw_right (w : I) (M : M2) (u v : SmoothVectors₄ S π) : ⟪SmoothVectorActionAtPlace S hg π w M u, v⟫_ℂ = -⟪u, SmoothVectorActionAtPlace S hg π w M v⟫_ℂ := skew _ u v
theorem smoothVectorActionAtPlace_comm {w w' : I} (h : w ≠ w') (X Y : M2) : SmoothVectorActionAtPlace S hg π w X * SmoothVectorActionAtPlace S hg π w' Y = SmoothVectorActionAtPlace S hg π w' Y * SmoothVectorActionAtPlace S hg π w X :=
  LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨L, h', a, s, b⟩ := exists_linear_commutator_deriv_eq π S v
    have := b (pg S hg w X) (pg S hg w' Y)
    have z : (pg S hg w X).1 * (pg S hg w' Y).1 - (pg S hg w' Y).1 * (pg S hg w X).1 = 0 := commutator_singleMatrix_of_ne h X Y
    have l0 : L 0 = 0 := by simpa using s 0 0
    rw [z, l0] at this
    exact sub_eq_zero.1 this)
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
section pair
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {D : M2 →ₗ[ℝ] End ℂ V} {D' : M2 →ₗ[ℝ] End ℂ W} {b : V → W → ℂ}
structure OppositePairing (D : M2 →ₗ[ℝ] End ℂ V) (D' : M2 →ₗ[ℝ] End ℂ W) (b : V → W → ℂ) : Prop where
  la : ∀ x y u, b (x + y) u = b x u + b y u
  ls : ∀ (c : ℂ) x u, b (c • x) u = conj c * b x u
  ra : ∀ x u v, b x (u + v) = b x u + b x v
  rs : ∀ (c : ℂ) x u, b x (c • u) = c * b x u
  op : ∀ M x u, b (D M x) u = -b x (D' M u)
variable (P : OppositePairing D D' b)
include P
theorem OppositePairing.pairing_neg_left_eq_neg (x u) : b (-x) u = -b x u := by
  have := P.ls (-1) x u
  simpa using this
theorem OppositePairing.realSesquilinear_neg_right (x u) : b x (-u) = -b x u := by
  have := P.rs (-1) x u
  simpa using this
theorem OppositePairing.hol (a c) (x u) : b (holomorphicPartMatrix D a c x) u = -b x (antiholomorphicPartMatrix D' a c u) := by
  simp only [holE_eq_holomorphicPart, antiE_eq_antiholomorphicPart, Hm_apply₂, Am_ap, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, sub_eq_add_neg,
    P.la, P.ra, P.ls, P.rs, P.pairing_neg_left_eq_neg, P.realSesquilinear_neg_right, P.op]
  simp [map_ofNat]
  ring
theorem OppositePairing.anti (a c) (x u) : b (antiholomorphicPartMatrix D a c x) u = -b x (holomorphicPartMatrix D' a c u) := by
  simp only [holE_eq_holomorphicPart, antiE_eq_antiholomorphicPart, Hm_apply₂, Am_ap, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, sub_eq_add_neg,
    P.la, P.ra, P.ls, P.rs, P.pairing_neg_left_eq_neg, P.realSesquilinear_neg_right, P.op]
  simp [map_ofNat]
  ring
theorem OppositePairing.t1 (h : (antiholomorphicPartMatrix D' ^ 1).trace = 0) (x u) : b ((holomorphicPartMatrix D ^ 1).trace x) u = 0 := by
  have e := LinearMap.congr_fun h u
  rw [tr1] at e
  rw [tr1, LinearMap.add_apply, P.la, P.hol, P.hol]
  have := congrArg (b x) e
  simp only [LinearMap.add_apply, P.ra, LinearMap.zero_apply] at this
  have z : b x 0 = 0 := by simpa using P.rs 0 x 0
  rw [z] at this
  linear_combination -this
theorem OppositePairing.t1' (h : (holomorphicPartMatrix D' ^ 1).trace = 0) (x u) : b ((antiholomorphicPartMatrix D ^ 1).trace x) u = 0 := by
  have e := LinearMap.congr_fun h u
  rw [tr1] at e
  rw [tr1, LinearMap.add_apply, P.la, P.anti, P.anti]
  have := congrArg (b x) e
  simp only [LinearMap.add_apply, P.ra, LinearMap.zero_apply] at this
  have z : b x 0 = 0 := by simpa using P.rs 0 x 0
  rw [z] at this
  linear_combination -this
theorem OppositePairing.t2 (h : (antiholomorphicPartMatrix D' ^ 2).trace = 0) (x u) : b ((holomorphicPartMatrix D ^ 2).trace x) u = 0 := by
  have e := LinearMap.congr_fun h u
  rw [tr2] at e
  rw [tr2]
  simp only [LinearMap.add_apply, Module.End.mul_apply, P.la, P.hol, P.realSesquilinear_neg_right, neg_neg] at e ⊢
  have := congrArg (b x) e
  simp only [LinearMap.add_apply, P.ra, LinearMap.zero_apply, Module.End.mul_apply] at this
  have z : b x 0 = 0 := by simpa using P.rs 0 x 0
  rw [z] at this
  linear_combination this
theorem OppositePairing.t2' (h : (holomorphicPartMatrix D' ^ 2).trace = 0) (x u) : b ((antiholomorphicPartMatrix D ^ 2).trace x) u = 0 := by
  have e := LinearMap.congr_fun h u
  rw [tr2] at e
  rw [tr2]
  simp only [LinearMap.add_apply, Module.End.mul_apply, P.la, P.anti, P.realSesquilinear_neg_right, neg_neg] at e ⊢
  have := congrArg (b x) e
  simp only [LinearMap.add_apply, P.ra, LinearMap.zero_apply, Module.End.mul_apply] at this
  have z : b x 0 = 0 := by simpa using P.rs 0 x 0
  rw [z] at this
  linear_combination this
end pair
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G (I → M2) ι κ) (hg : S.g = ⊤)
  {π : UnitaryContinuousRep G}
theorem r_inv (g : G) (w : I) : S.r g w * S.r g⁻¹ w = 1 ∧ S.r g⁻¹ w * S.r g w = 1 := by
  have a : S.r g * S.r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have b : S.r g⁻¹ * S.r g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact ⟨congrFun a w, congrFun b w⟩
theorem Ad_placeLieElement_conj (g : G) (w : I) (M : M2) : S.Ad g (pg S hg w (S.r g w * M * S.r g⁻¹ w)) = pg S hg w M := Subtype.ext (funext fun i => by
  show (S.r g⁻¹ * sg w (S.r g w * M * S.r g⁻¹ w) * S.r g) i = sg w M i
  by_cases e : i = w
  · subst e
    obtain ⟨a, b⟩ := r_inv S g i
    simp only [Pi.mul_apply, sg, if_true]
    calc S.r g⁻¹ i * (S.r g i * M * S.r g⁻¹ i) * S.r g i = (S.r g⁻¹ i * S.r g i) * M * (S.r g⁻¹ i * S.r g i) := by noncomm_ring
      _ = M := by rw [b, one_mul, mul_one]
  · simp [sg, e])
theorem rV_mul_Dw_mul_rV_inv (g : G) (w : I) (M : M2) : smoothVectorAction S π g * SmoothVectorActionAtPlace S hg π w M * smoothVectorAction S π g⁻¹ = SmoothVectorActionAtPlace S hg π w (S.r g w * M * S.r g⁻¹ w) :=
  LinearMap.ext fun v => Subtype.ext (by
    have h := DL_rho_eq_rho_DL_Ad (smoothVectorAction S π g⁻¹ v).2 (pg S hg w (S.r g w * M * S.r g⁻¹ w)) g
    rw [Ad_placeLieElement_conj] at h
    have e : π.ρ g (smoothVectorAction S π g⁻¹ v).1 = v.1 := by
      rw [coe_rV, ← π.mul, mul_inv_cancel, π.one]
    rw [e] at h
    exact h.symm)
theorem rV_mul_rV_inv_eq_one (g : G) : smoothVectorAction S π g * smoothVectorAction S π g⁻¹ = 1 := LinearMap.ext fun v => Subtype.ext (by
  show π.ρ g (π.ρ g⁻¹ v.1) = v.1
  rw [← π.mul, mul_inv_cancel, π.one])
theorem rV_inv_mul_rV_eq_one (g : G) : smoothVectorAction S π g⁻¹ * smoothVectorAction S π g = 1 := LinearMap.ext fun v => Subtype.ext (by
  show π.ρ g⁻¹ (π.ρ g v.1) = v.1
  rw [← π.mul, inv_mul_cancel, π.one])
theorem rV_comm_trace_holE_pow (g : G) (w : I) (k : ℕ) : smoothVectorAction S π g * (holomorphicPartMatrix (SmoothVectorActionAtPlace S hg π w) ^ k).trace = (holomorphicPartMatrix (SmoothVectorActionAtPlace S hg π w) ^ k).trace * smoothVectorAction S π g :=
  commute_trace_holE_pow_of_conj (D := SmoothVectorActionAtPlace S hg π w) (g := S.r g w) (g' := S.r g⁻¹ w) (R := smoothVectorAction S π g) (R' := smoothVectorAction S π g⁻¹)
    (r_inv S g w).1 (r_inv S g w).2 (rV_mul_rV_inv_eq_one S g) (rV_inv_mul_rV_eq_one S g) (fun X => rV_mul_Dw_mul_rV_inv S hg g w X) k
theorem rV_comm_trace_antiE_pow (g : G) (w : I) (k : ℕ) : smoothVectorAction S π g * (antiholomorphicPartMatrix (SmoothVectorActionAtPlace S hg π w) ^ k).trace = (antiholomorphicPartMatrix (SmoothVectorActionAtPlace S hg π w) ^ k).trace * smoothVectorAction S π g :=
  Am_conj (D := SmoothVectorActionAtPlace S hg π w) (g := S.r g w) (g' := S.r g⁻¹ w) (R := smoothVectorAction S π g) (R' := smoothVectorAction S π g⁻¹)
    (r_inv S g w).1 (r_inv S g w).2 (rV_mul_rV_inv_eq_one S g) (rV_inv_mul_rV_eq_one S g) (fun X => rV_mul_Dw_mul_rV_inv S hg g w X) k
variable {X : SymplecticTransfer.URep G} {Q : SymplecticTransfer.URep (GL (Fin (1 + 1)) ℂ)} {T : Q.E →L[ℂ] X.E}
theorem zero_of (T0 : T ≠ 0) (C : End ℂ (SmoothVectors₄ S (ur X))) (hc : ∀ g, smoothVectorAction S (ur X) g * C = C * smoothVectorAction S (ur X) g)
    (hp : ∀ x (u : NumberFieldFlath.KFiniteVectorSpace Q), ⟪(C x).1, T u.1⟫_ℂ = 0) : C = 0 := by
  let W : Submodule ℂ X.E := Submodule.span ℂ {y | ∃ g, ∃ u : NumberFieldFlath.KFiniteVectorSpace Q, y = X.ρ g (T u.1)}
  have s0 : ∀ g, ∀ x ∈ W, X.ρ g x ∈ W := fun g x hx => by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g', u, rfl⟩
      exact Submodule.subset_span ⟨g * g', u, by rw [map_mul]; rfl⟩
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact W.add_mem ha hb
    · intro c a _ ha; rw [map_smul]; exact W.smul_mem c ha
  have st : ∀ g, ∀ x ∈ Wᗮ, X.ρ g x ∈ Wᗮ := fun g => UnitaryContinuousRep.orth_inv (ur X) (s0 g⁻¹)
  rcases X.irr Wᗮ (Submodule.isClosed_orthogonal _) st with e | e
  · refine LinearMap.ext fun x => Subtype.ext ?_
    have m : (C x).1 ∈ Wᗮ := (Submodule.mem_orthogonal' _ _).2 fun y hy => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨g, u, rfl⟩
        have a : ⟪(C x).1, X.ρ g (T u.1)⟫_ℂ = ⟪(ur X).ρ g⁻¹ (C x).1, T u.1⟫_ℂ := by
          rw [← (X.ρ g⁻¹).inner_map_map (C x).1 (X.ρ g (T u.1))]
          have e : X.ρ g⁻¹ (X.ρ g (T u.1)) = T u.1 := by
            have := (ur X).mul g⁻¹ g (T u.1)
            rw [inv_mul_cancel, (ur X).one] at this
            exact this.symm
          rw [e]
        have b : (ur X).ρ g⁻¹ (C x).1 = (C (smoothVectorAction S (ur X) g⁻¹ x)).1 := by
          have := LinearMap.congr_fun (hc g⁻¹) x
          exact congrArg Subtype.val this
        rw [b, hp] at a
        exact a
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro c a _ ha; rw [inner_smul_right, ha, mul_zero]
    rw [e] at m
    exact (Submodule.mem_bot ℂ).1 m
  · exfalso
    apply T0
    have z : ∀ u : NumberFieldFlath.KFiniteVectorSpace Q, T u.1 = 0 := fun u => by
      have m1 : T u.1 ∈ W := Submodule.subset_span ⟨1, u, by rw [map_one]; rfl⟩
      have m2 : T u.1 ∈ Wᗮ := by rw [e]; trivial
      exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 m2 _ m1)
    have a : ∀ y, ContinuousLinearMap.adjoint T y = 0 := fun y => LocalHarmonicAnalysis.Lr.C.dense_V Q fun u => by
      rw [ContinuousLinearMap.adjoint_inner_right, z u, inner_zero_left]
    refine ContinuousLinearMap.ext fun q => ?_
    refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    rw [← ContinuousLinearMap.adjoint_inner_right, a, inner_zero_right]
variable {w : I} {j : GL (Fin (1 + 1)) ℂ →* G}
theorem oppositePairing_inner_smoothVector (hT : ∀ h u, T (Q.ρ h u) = X.ρ (j h) (T u)) (hj : ∀ M t, S.ex (pg S hg w M) t = j (AutomorphicRepresentationsGL.matrixExpGL M t)) :
    OppositePairing (SmoothVectorActionAtPlace S hg (ur X) w) (RealLieAction Q) (fun (x : SmoothVectors₄ S (ur X)) (u : NumberFieldFlath.KFiniteVectorSpace Q) => ⟪(x.1 : X.E), T u.1⟫_ℂ) where
  la x y u := by
    show ⟪((x + y : SmoothVectors₄ S (ur X)) : X.E), T u.1⟫_ℂ = _
    rw [Submodule.coe_add, inner_add_left]
  ls c x u := by
    show ⟪((c • x : SmoothVectors₄ S (ur X)) : X.E), T u.1⟫_ℂ = _
    rw [Submodule.coe_smul, inner_smul_left]
  ra x u v := by
    show ⟪(x.1 : X.E), T (u + v : NumberFieldFlath.KFiniteVectorSpace Q).1⟫_ℂ = _
    rw [Submodule.coe_add, map_add, inner_add_right]
  rs c x u := by
    show ⟪(x.1 : X.E), T (c • u : NumberFieldFlath.KFiniteVectorSpace Q).1⟫_ℂ = _
    rw [Submodule.coe_smul, map_smul, inner_smul_right]
  op M x u := by
    have hv : HasDerivAt (fun t => (ur X).ρ (S.ex (pg S hg w M) t) (T u.1)) (T (RealLieAction Q M u).1) 0 := by
      have := cL (π := ur Q) T (NumberFieldFlath.hasDerivAt_lieAction Q M u)
      simp only [hT] at this
      have e : HasDerivAt (fun t => (ur X).ρ (S.ex (pg S hg w M) t) (T u.1)) (T (NumberFieldFlath.DL Q M u).1) 0 := by
        simpa only [hj] using this
      exact e
    exact inner_DL_eq_neg_inner x.2 hv
theorem Gl_of (hT : ∀ h u, T (Q.ρ h u) = X.ρ (j h) (T u)) (hj : ∀ M t, S.ex (pg S hg w M) t = j (AutomorphicRepresentationsGL.matrixExpGL M t)) (T0 : T ≠ 0)
    {a : Q.E} (ha : a ≠ 0) (hp : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (LocalHarmonicAnalysis.Lr.MatrixCoefficientModule Q a) {(1, 0), (-1, 0)}) : GelfandInvariantsVanish (SmoothVectorActionAtPlace S hg (ur X) w) := by
  have P := oppositePairing_inner_smoothVector S hg hT hj
  have q1 := val_Q ha hp 1 le_rfl
  have q2 := val_Q ha hp 2 (by norm_num)
  exact ⟨zero_of S T0 _ (rV_comm_trace_holE_pow S hg · w 1) (P.t1 q1.2), zero_of S T0 _ (rV_comm_trace_holE_pow S hg · w 2) (P.t2 q2.2),
    zero_of S T0 _ (rV_comm_trace_antiE_pow S hg · w 1) (P.t1' q1.1), zero_of S T0 _ (rV_comm_trace_antiE_pow S hg · w 2) (P.t2' q2.1)⟩
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (X : SymplecticTransfer.URep G)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
section avg
variable {K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsProbabilityMeasure ν] (u v : X.E)
def cf (b : X.E) (k : K) : ℂ := conj ⟪b, X.ρ k u⟫_ℂ
theorem continuous_matrixCoefficient_compact (b : X.E) : Continuous (cf X u (K := K) b) :=
  Complex.continuous_conj.comp (continuous_const.inner ((X.cont u).comp continuous_subtype_val))
theorem i0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : K → E} (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem c1 (b : X.E) : Continuous fun k : K => cf X u b k • X.ρ k v :=
  (continuous_matrixCoefficient_compact X u b).smul ((X.cont v).comp continuous_subtype_val)
def CoefficientAverage : X.E →ₗ[ℂ] X.E where
  toFun b := ∫ k, cf X u (K := K) b k • X.ρ k v ∂ν
  map_add' b b' := by
    rw [← integral_add (i0 ν (c1 X u v b)) (i0 ν (c1 X u v b'))]
    congr 1; ext k; simp [cf, inner_add_left, add_smul]
  map_smul' c b := by
    rw [RingHom.id_apply, ← integral_smul]
    congr 1; ext k; simp [cf, inner_smul_left, smul_smul, mul_comm]
theorem Ps_ap (b : X.E) : CoefficientAverage X ν u v b = ∫ k, cf X u (K := K) b k • X.ρ k v ∂ν := rfl
theorem Ps_rho [ν.IsMulLeftInvariant] (k' : K) (b : X.E) : X.ρ k' (CoefficientAverage X ν u v b) = CoefficientAverage X ν u v (X.ρ k' b) := by
  rw [Ps_ap, Ps_ap, ← integral_mul_left_eq_self (fun k : K => cf X u (X.ρ k' b) k • X.ρ k v) k']
  have := ((ur X).L k').integral_comp_comm (i0 ν (c1 X u v b))
  rw [show X.ρ k' (∫ k, cf X u (K := K) b k • X.ρ k v ∂ν) = (ur X).L k' (∫ k, cf X u (K := K) b k • X.ρ k v ∂ν) from rfl, ← this]
  congr 1; ext k
  have e : X.ρ (k' * k : K) = X.ρ k' * X.ρ k := by simp [map_mul]
  have e2 : cf X u (X.ρ k' b) (k' * k) = cf X u (K := K) b k := by
    simp only [cf, e, LinearIsometryEquiv.coe_mul, Function.comp_apply, LinearIsometryEquiv.inner_map_map]
  rw [e2, e]
  simp [UnitaryContinuousRep.L_apply]
  rfl
theorem coefficientAverage_mem_smooth (h : v ∈ SmoothVectors₄ S (ur X)) (b : X.E) [SecondCountableTopology K] [BorelSpace K] : CoefficientAverage X ν u v b ∈ SmoothVectors₄ S (ur X) := by
  have := IsLocallySmooth.avg (L := S.toLG) h ν continuous_subtype_val (continuous_matrixCoefficient_compact X u (K := K) b)
  show IsLocallySmooth _ _
  convert this using 2 with z
  have := ((ur X).L z).integral_comp_comm (i0 ν (c1 X u v b))
  refine this.symm.trans ?_
  simp only [map_smul, UnitaryContinuousRep.L_apply, (ur X).mul]
  rfl
theorem Ps_diff (b v' : X.E) : ‖CoefficientAverage X ν u v b - CoefficientAverage X ν u v' b‖ ≤ (‖b‖ * ‖u‖) * ‖v - v'‖ := by
  rw [Ps_ap, Ps_ap, ← integral_sub (i0 ν (c1 X u v b)) (i0 ν (c1 X u v' b))]
  refine (norm_integral_le_of_norm_le_const (C := (‖b‖ * ‖u‖) * ‖v - v'‖) (.of_forall fun k => ?_)).trans (by simp)
  rw [← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [cf, RCLike.norm_conj]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [LinearIsometryEquiv.norm_map]
theorem Ps_self [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] (u0 : u ≠ 0) : CoefficientAverage X ν u u u ≠ 0 := fun e => by
  have a : ⟪u, CoefficientAverage X ν u u u⟫_ℂ = ∫ k : K, ((‖⟪u, X.ρ k u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    rw [Ps_ap, ← integral_inner (i0 ν (c1 X u u u))]
    congr 1; ext k
    rw [inner_smul_right, cf, Complex.conj_mul']
    norm_cast
  have c : Continuous fun k : K => ‖⟪u, X.ρ k u⟫_ℂ‖ ^ 2 :=
    (continuous_const.inner ((X.cont u).comp continuous_subtype_val)).norm.pow 2
  have p : 0 < ∫ k : K, ‖⟪u, X.ρ k u⟫_ℂ‖ ^ 2 ∂ν :=
    c.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun k => by positivity) (x := 1) (by
      have : ⟪u, X.ρ ((1 : K) : G) u⟫_ℂ ≠ 0 := by
        simpa [map_one] using u0
      exact pow_ne_zero _ (norm_ne_zero_iff.2 this))
  rw [e, inner_zero_right, integral_complex_ofReal] at a
  exact p.ne' (by exact_mod_cast a.symm)
end avg
include μ in
theorem exists_smooth_ne_zero_kFinite : ∃ v ∈ SmoothVectors₄ S (ur X), v ≠ 0 ∧ X.IsKFiniteVector S.K v := by
  have : CompactSpace S.K := isCompact_iff_compactSpace.1 S.cpt
  let ν : Measure S.K := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  obtain ⟨u, u0, hu⟩ := LocalHarmonicAnalysis.GlobalFlathSymplectic.ex_kf X S.K S.cpt
  have n0 := Ps_self X ν u u0
  set ε := ‖CoefficientAverage X ν u u u‖ / (‖u‖ * ‖u‖ + 1) with hε
  have ε0 : 0 < ε := by
    have := norm_pos_iff.2 n0
    positivity
  have hW : (ur X).IsClosedInvariant ⊤ := ⟨isClosed_univ, fun _ _ _ => trivial⟩
  obtain ⟨v, ⟨-, vs⟩, d⟩ := Metric.mem_closure_iff.1 (mem_closure_smooth_vectors S μ hW (v := u) trivial) ε ε0
  rw [dist_eq_norm] at d
  have z0 : CoefficientAverage X ν u v u ≠ 0 := fun e => by
    have := Ps_diff X ν u u u v
    rw [e, sub_zero] at this
    have t : (‖u‖ * ‖u‖) * ‖u - v‖ < ‖CoefficientAverage X ν u u u‖ := by
      have a : (‖u‖ * ‖u‖ + 1) * ‖u - v‖ < ‖CoefficientAverage X ν u u u‖ := by
        rw [hε, lt_div_iff₀ (by positivity)] at d
        linarith
      nlinarith [norm_nonneg (u - v)]
    linarith
  refine ⟨_, coefficientAverage_mem_smooth S X ν u v vs u, z0, ?_⟩
  have f : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => X.ρ k u) '' S.K)) := hu
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => X.ρ k u) '' S.K)).map (CoefficientAverage X ν u v)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, (Ps_rho X ν u v ⟨k, hk⟩ u).symm⟩
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
namespace Tw
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {T : Tw V} {v : V}
theorem spinOne_of_hasHighestWeight_one (nk : ∀ x, T.Sl2Killed x → x = 0) (h : T.HasHighestWeight₂ v 1) : T.Gd v := by
  refine ⟨h, ?_⟩
  by_contra g0
  have hg : T.HasHighestWeight₂ (low T v 1) 0 := by
    have := hasHighestWeight_low h zero_le_one
    simpa using this
  generalize low T v 1 = g at hg g0
  by_cases z : low T g 0 = 0
  · rcases stop hg le_rfl g0 z with e | ⟨-, a0⟩
    · norm_num at e
    · apply g0
      refine nk _ ⟨by simpa using hg.wt, hg.up, ?_, ?_, a0, by simpa [low, a0] using z⟩
      · have := hg.nm
        simpa using this
      · have := e1 hg
        rw [a0, map_zero, add_zero] at this
        simpa using this
  · have := (hasHighestWeight_low hg le_rfl).nonneg z
    norm_num at this
def JoL (T : Tw V) : M2 →ₗ[ℂ] End ℂ V where
  toFun := T.CompactPartAction
  map_add' Z Z' := by simp only [CompactPartAction, tt, Matrix.add_apply]; module
  map_smul' c Z := by simp only [CompactPartAction, tt, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module
def PoL (T : Tw V) : M2 →ₗ[ℂ] End ℂ V where
  toFun := T.NoncompactPartAction
  map_add' Z Z' := by simp only [NoncompactPartAction, tt, Matrix.add_apply]; module
  map_smul' c Z := by simp only [NoncompactPartAction, tt, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; module
end Tw
def sk1 (Z : M2) : M2 := (1 / 2 : ℂ) • (Z - Zᴴ)
def sk2 (Z : M2) : M2 := (-Complex.I / 2) • (Z + Zᴴ)
def hm1 (Z : M2) : M2 := (1 / 2 : ℂ) • (Z + Zᴴ)
def hm2 (Z : M2) : M2 := (-Complex.I / 2) • (Z - Zᴴ)
theorem sk1_conjTranspose (Z : M2) : (sk1 Z)ᴴ = -sk1 Z := by
  simp [sk1, conjTranspose_smul, conjTranspose_sub, map_ofNat, ← smul_neg]
theorem sk2_conjTranspose (Z : M2) : (sk2 Z)ᴴ = -sk2 Z := by
  simp [sk2, conjTranspose_smul, conjTranspose_add, map_ofNat, add_comm, ← neg_smul]
  ring_nf
theorem hm1_s (Z : M2) : (hm1 Z)ᴴ = hm1 Z := by
  simp [hm1, conjTranspose_smul, conjTranspose_add, map_ofNat, add_comm]
theorem hm2_s (Z : M2) : (hm2 Z)ᴴ = hm2 Z := by
  simp [hm2, conjTranspose_smul, conjTranspose_sub, map_ofNat, ← neg_smul, ← smul_neg]
  module
theorem sk_eq (Z : M2) : Z = sk1 Z + Complex.I • sk2 Z := by
  simp only [sk1, sk2, smul_smul]
  have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    have := Complex.I_mul_I
    linear_combination (-1 / 2) * this
  rw [this]; module
theorem hm_eq (Z : M2) : Z = hm1 Z + Complex.I • hm2 Z := by
  simp only [hm1, hm2, smul_smul]
  have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    have := Complex.I_mul_I
    linear_combination (-1 / 2) * this
  rw [this]; module
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
section gen
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G A ι κ) (π : UnitaryContinuousRep G)
theorem D_span (Z : S.g) : ∃ (y : ι → ℝ) (x : κ → ℝ), ∀ f : SmoothVectors₄ S π, D S π Z f = ∑ i, (y i : ℂ) • D S π (S.Y i) f + ∑ a, (x a : ℂ) • D S π (S.X a) f := by
  obtain ⟨y, x, e⟩ := S.span Z.1 Z.2
  refine ⟨y, x, fun f => Subtype.ext ?_⟩
  obtain ⟨L, B, h1, h2, h3⟩ := jet f.2
  show S.DL π Z f = _
  simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, D_coe, h2, e, map_add, map_sum, map_smul, Complex.coe_smul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun a _ => ?_)
  · exact congrArg (y i • ·) (h2 _).symm
  · exact congrArg (x a • ·) (h2 _).symm
def Kf : Submodule ℂ (SmoothVectors₄ S π) := (GlobalFlathSymplectic.KFiniteSubmodule π (S.K : Set G)).comap (SmoothVectors₄ S π).subtype
variable {S π}
theorem fd_comap {F : Submodule ℂ π.E} [FiniteDimensional ℂ F] : FiniteDimensional ℂ (F.comap (SmoothVectors₄ S π).subtype) :=
  FiniteDimensional.of_injective (((SmoothVectors₄ S π).subtype.domRestrict (F.comap (SmoothVectors₄ S π).subtype)).codRestrict F fun x => x.2)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun t : F => (t : π.E)) e))
theorem Kf_D (Z : S.g) {v : SmoothVectors₄ S π} (hv : v ∈ Kf S π) : D S π Z v ∈ Kf S π := by
  have f0 : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k v.1) '' (S.K : Set G))) := hv
  let F' := (Submodule.span ℂ ((fun k => π.ρ k v.1) '' (S.K : Set G))).comap (SmoothVectors₄ S π).subtype
  have f1 : FiniteDimensional ℂ F' := fd_comap
  let B : Submodule ℂ (SmoothVectors₄ S π) := (⨆ i, F'.map (D S π (S.Y i))) ⊔ (⨆ a, F'.map (D S π (S.X a)))
  have f2 : FiniteDimensional ℂ B := inferInstance
  have f3 : FiniteDimensional ℂ (B.map (SmoothVectors₄ S π).subtype) := inferInstance
  show FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k (D S π Z v).1) '' (S.K : Set G)))
  refine Submodule.finiteDimensional_of_le (S₂ := B.map (SmoothVectors₄ S π).subtype) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  have e : S.Ad k (S.Ad k⁻¹ Z) = Z := Subtype.ext (by
    show S.r k⁻¹ * (S.r k⁻¹⁻¹ * Z.1 * S.r k⁻¹) * S.r k = Z.1
    rw [inv_inv]
    calc S.r k⁻¹ * (S.r k * Z.1 * S.r k⁻¹) * S.r k = (S.r k⁻¹ * S.r k) * Z.1 * (S.r k⁻¹ * S.r k) := by noncomm_ring
      _ = Z.1 := by rw [← map_mul, inv_mul_cancel, map_one, one_mul, mul_one])
  have r := DL_rho_eq_rho_DL_Ad v.2 (S.Ad k⁻¹ Z) k
  rw [e] at r
  have m : smoothVectorAction S π k v ∈ F' := Submodule.subset_span ⟨k, hk, rfl⟩
  obtain ⟨y, x, h⟩ := D_span S π (S.Ad k⁻¹ Z)
  refine ⟨D S π (S.Ad k⁻¹ Z) (smoothVectorAction S π k v), ?_, r⟩
  rw [h]
  refine B.add_mem (B.sum_mem fun i _ => B.smul_mem _ ?_) (B.sum_mem fun a _ => B.smul_mem _ ?_)
  · exact (le_sup_left : _ ≤ B) (le_iSup (fun i => F'.map (D S π (S.Y i))) i ⟨_, m, rfl⟩)
  · exact (le_sup_right : _ ≤ B) (le_iSup (fun a => F'.map (D S π (S.X a))) a ⟨_, m, rfl⟩)
theorem ex_Kf (S : Sym G A ι κ) (X : SymplecticTransfer.URep G) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] : ∃ v ∈ Kf S (ur X), v ≠ 0 := by
  obtain ⟨v, vs, v0, vk⟩ := exists_smooth_ne_zero_kFinite S X μ
  exact ⟨⟨v, vs⟩, vk, fun e => v0 (congrArg Subtype.val e)⟩
end gen
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
theorem span_app {W : Type} [AddCommGroup W] [Module ℂ W] (s : Set (End ℂ W)) (P : Submodule ℂ W) (x : W) (h : ∀ B ∈ s, B x ∈ P)
    {A : End ℂ W} (hA : A ∈ Submodule.span ℂ s) : A x ∈ P := by
  have : Submodule.span ℂ s ≤ P.comap (LinearMap.applyₗ x) := Submodule.span_le.2 h
  exact this hA
namespace Tw
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (T : Tw V)
abbrev e00 : M2 := Matrix.single 0 0 1
abbrev e01 : M2 := Matrix.single 0 1 1
abbrev e10 : M2 := Matrix.single 1 0 1
theorem f_j0 : T.j0 = T.CompactPartAction e00 := by simp [CompactPartAction, tt]
theorem jp_eq_compactPartAction : T.jp = T.CompactPartAction e01 := by simp [CompactPartAction, tt]
theorem jm_eq_compactPartAction : T.jm = T.CompactPartAction e10 := by simp [CompactPartAction, tt]
theorem f_c0 : T.c0 = T.NoncompactPartAction e00 := by simp [NoncompactPartAction, tt]
theorem cp_eq_noncompactPartAction : T.cp = T.NoncompactPartAction e01 := by simp [NoncompactPartAction, tt]
theorem f_cm : T.cm = T.NoncompactPartAction e10 := by simp [NoncompactPartAction, tt]
end Tw
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] (S : Sym G (I → M2) ι κ) (hg : S.g = ⊤) (π : UnitaryContinuousRep G)
  (gl : ∀ w, GelfandInvariantsVanish (SmoothVectorActionAtPlace S hg π w))
abbrev TT (w : I) : Tw (SmoothVectors₄ S π) := mkTw (lieR_Dw S hg π w) (inner_Dw_left_eq_neg_inner_Dw_right S hg π w) (gl w)
theorem Jo_eq_Dw_add_I_smul_Dw (w : I) (Z : M2) : (TT S hg π gl w).CompactPartAction Z = SmoothVectorActionAtPlace S hg π w (sk1 Z) + Complex.I • SmoothVectorActionAtPlace S hg π w (sk2 Z) := by
  have e : (TT S hg π gl w).CompactPartAction Z = (TT S hg π gl w).JoL (sk1 Z + Complex.I • sk2 Z) := by rw [← sk_eq]; rfl
  rw [e, map_add, map_smul]
  show (TT S hg π gl w).CompactPartAction _ + Complex.I • (TT S hg π gl w).CompactPartAction _ = _
  rw [← eq_Jo_of_skewHermitian _ (sk1_conjTranspose Z), ← eq_Jo_of_skewHermitian _ (sk2_conjTranspose Z)]
theorem Po_eq_Dw_add_I_smul_Dw (w : I) (Z : M2) : (TT S hg π gl w).NoncompactPartAction Z = SmoothVectorActionAtPlace S hg π w (hm1 Z) + Complex.I • SmoothVectorActionAtPlace S hg π w (hm2 Z) := by
  have e : (TT S hg π gl w).NoncompactPartAction Z = (TT S hg π gl w).PoL (hm1 Z + Complex.I • hm2 Z) := by rw [← hm_eq]; rfl
  rw [e, map_add, map_smul]
  show (TT S hg π gl w).NoncompactPartAction _ + Complex.I • (TT S hg π gl w).NoncompactPartAction _ = _
  rw [← eq_Po_of_hermitian _ (hm1_s Z), ← eq_Po_of_hermitian _ (hm2_s Z)]
def PlaceActionComplexSpan (w : I) : Submodule ℂ (End ℂ (SmoothVectors₄ S π)) := Submodule.span ℂ (Set.range (SmoothVectorActionAtPlace S hg π w))
theorem smoothVectorActionAtPlace_mem_Sp (w : I) (M : M2) : SmoothVectorActionAtPlace S hg π w M ∈ PlaceActionComplexSpan S hg π w := Submodule.subset_span ⟨M, rfl⟩
theorem Jo_mem_Sp (w : I) (Z : M2) : (TT S hg π gl w).CompactPartAction Z ∈ PlaceActionComplexSpan S hg π w := by
  rw [Jo_eq_Dw_add_I_smul_Dw]; exact (PlaceActionComplexSpan S hg π w).add_mem (smoothVectorActionAtPlace_mem_Sp S hg π w _) ((PlaceActionComplexSpan S hg π w).smul_mem _ (smoothVectorActionAtPlace_mem_Sp S hg π w _))
theorem Po_mem_Sp (w : I) (Z : M2) : (TT S hg π gl w).NoncompactPartAction Z ∈ PlaceActionComplexSpan S hg π w := by
  rw [Po_eq_Dw_add_I_smul_Dw]; exact (PlaceActionComplexSpan S hg π w).add_mem (smoothVectorActionAtPlace_mem_Sp S hg π w _) ((PlaceActionComplexSpan S hg π w).smul_mem _ (smoothVectorActionAtPlace_mem_Sp S hg π w _))
theorem ops_subset_Sp (w : I) : (TT S hg π gl w).ops ⊆ PlaceActionComplexSpan S hg π w := by
  rintro A (rfl | rfl | rfl | rfl | rfl | rfl)
  · rw [Tw.f_j0]; exact Jo_mem_Sp S hg π gl w _
  · rw [Tw.jp_eq_compactPartAction]; exact Jo_mem_Sp S hg π gl w _
  · rw [Tw.jm_eq_compactPartAction]; exact Jo_mem_Sp S hg π gl w _
  · rw [Tw.f_c0]; exact Po_mem_Sp S hg π gl w _
  · rw [Tw.cp_eq_noncompactPartAction]; exact Po_mem_Sp S hg π gl w _
  · rw [Tw.f_cm]; exact Po_mem_Sp S hg π gl w _
theorem mul_comm_of_mem_Sp_of_ne {w w' : I} (h : w ≠ w') {A B : End ℂ (SmoothVectors₄ S π)} (hA : A ∈ PlaceActionComplexSpan S hg π w) (hB : B ∈ PlaceActionComplexSpan S hg π w') : A * B = B * A := by
  refine Submodule.span_induction (p := fun A _ => A * B = B * A) ?_ (by simp) ?_ ?_ hA
  · rintro _ ⟨X, rfl⟩
    refine Submodule.span_induction (p := fun B _ => SmoothVectorActionAtPlace S hg π w X * B = B * SmoothVectorActionAtPlace S hg π w X) ?_ (by simp) ?_ ?_ hB
    · rintro _ ⟨Y, rfl⟩
      exact smoothVectorActionAtPlace_comm S hg π h X Y
    · intro a b _ _ ea eb
      rw [mul_add, add_mul, ea, eb]
    · intro c a _ ea
      rw [mul_smul_comm, smul_mul_assoc, ea]
  · intro a b _ _ ea eb
    rw [add_mul, mul_add, ea, eb]
  · intro c a _ ea
    rw [smul_mul_assoc, mul_smul_comm, ea]
theorem ops_subset_cen_of_ne {w w' : I} (h : w ≠ w') : (TT S hg π gl w').ops ⊆ (TT S hg π gl w).cen := fun A hA =>
  (Subalgebra.mem_centralizer_iff ℂ).2 fun B hB => mul_comm_of_mem_Sp_of_ne S hg π h (ops_subset_Sp S hg π gl w hB) (ops_subset_Sp S hg π gl w' hA)
variable {S hg π}
theorem apply_mem_Kf_of_mem_Sp {w : I} {A : End ℂ (SmoothVectors₄ S π)} (hA : A ∈ PlaceActionComplexSpan S hg π w) {x : SmoothVectors₄ S π} (hx : x ∈ Kf S π) : A x ∈ Kf S π := by
  refine span_app (Set.range (SmoothVectorActionAtPlace S hg π w)) (Kf S π) x ?_ hA
  rintro _ ⟨X, rfl⟩
  rw [Dw_apply_eq_D_pg]
  exact Kf_D _ hx
theorem F0_st (x : π.E) {Z : S.g} (hZ : ∀ t, S.ex Z t ∈ S.K) {y : SmoothVectors₄ S π}
    (hy : y.1 ∈ Submodule.span ℂ ((fun k => π.ρ k x) '' (S.K : Set G))) [FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k x) '' (S.K : Set G)))] :
    (D S π Z y).1 ∈ Submodule.span ℂ ((fun k => π.ρ k x) '' (S.K : Set G)) := by
  set F := Submodule.span ℂ ((fun k => π.ρ k x) '' (S.K : Set G)) with hF
  have st : ∀ k ∈ S.K, ∀ z ∈ F, π.ρ k z ∈ F := fun k hk z hz => by
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hz
    · rintro _ ⟨k', hk', rfl⟩
      exact Submodule.subset_span ⟨k * k', mul_mem hk hk', by simp [π.mul]⟩
    · intro a b _ _ ea eb
      rw [map_add]; exact add_mem ea eb
    · intro c a _ ea
      rw [map_smul]; exact Submodule.smul_mem _ c ea
  rw [← Submodule.orthogonal_orthogonal F]
  refine (Submodule.mem_orthogonal _ _).2 fun z hz => ?_
  have d := cL (innerSL ℂ z) (hD0 y.2 Z)
  have c : (fun t => innerSL ℂ z (π.ρ (S.ex Z t) y.1)) = fun _ => 0 := funext fun t =>
    (Submodule.mem_orthogonal' _ _).1 hz _ (st _ (hZ t) _ hy) |> fun e => by
      rw [innerSL_apply_apply]; exact e
  rw [c] at d
  have := d.unique (hasDerivAt_const _ _)
  rw [innerSL_apply_apply] at this
  exact this
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G (I → M2) ι κ} {hg : S.g = ⊤} {π : UnitaryContinuousRep G}
  {gl : ∀ w, GelfandInvariantsVanish (SmoothVectorActionAtPlace S hg π w)}
theorem eq_skewHermitianPart_add_hermitianPart (M : M2) : M = sk1 M + hm1 M := by
  simp only [sk1, hm1]; module
theorem smoothVectorActionAtPlace_eq_zero_of_sl2Killed {w : I} {v : SmoothVectors₄ S π} (h : (TT S hg π gl w).Sl2Killed v) (M : M2) : SmoothVectorActionAtPlace S hg π w M v = 0 := by
  have e1 : SmoothVectorActionAtPlace S hg π w (sk1 M) = (TT S hg π gl w).CompactPartAction (sk1 M) := eq_Jo_of_skewHermitian _ (sk1_conjTranspose M)
  have e2 : SmoothVectorActionAtPlace S hg π w (hm1 M) = (TT S hg π gl w).NoncompactPartAction (hm1 M) := eq_Po_of_hermitian _ (hm1_s M)
  have e : SmoothVectorActionAtPlace S hg π w M = SmoothVectorActionAtPlace S hg π w (sk1 M) + SmoothVectorActionAtPlace S hg π w (hm1 M) := by
    rw [← map_add, ← eq_skewHermitianPart_add_hermitianPart]
  rw [e, e1, e2]
  simp [Tw.CompactPartAction, Tw.NoncompactPartAction, h.j0, h.jp, h.jm, h.c0, h.cp, h.cm]
variable (hK : ∀ w X, Xᴴ = -X → ∀ t, S.ex (pg S hg w X) t ∈ S.K) (nf : ∀ w v, (∀ M, SmoothVectorActionAtPlace S hg π w M v = 0) → v = 0)
include hK nf
theorem exists_mem_Kf_ne_zero_forall_mem_Gs_cons {l : List I} {w : I} (hw : w ∉ l) {x : SmoothVectors₄ S π} (hx : x ∈ Kf S π) (x0 : x ≠ 0)
    (hl : ∀ w' ∈ l, x ∈ (TT S hg π gl w').SpinOneVectors) :
    ∃ v ∈ Kf S π, v ≠ 0 ∧ ∀ w' ∈ w :: l, v ∈ (TT S hg π gl w').SpinOneVectors := by
  let P : Submodule ℂ (SmoothVectors₄ S π) := Kf S π ⊓ ⨅ w' : {w' // w' ∈ l}, (TT S hg π gl w'.1).SpinOneVectors
  have mP : ∀ y, y ∈ P ↔ y ∈ Kf S π ∧ ∀ w' ∈ l, y ∈ (TT S hg π gl w').SpinOneVectors := fun y => by
    simp only [P, Submodule.mem_inf, Submodule.mem_iInf, Subtype.forall]
  have hst : ∀ B ∈ (TT S hg π gl w).ops, ∀ y ∈ P, B y ∈ P := fun B hB y hy => by
    rw [mP] at hy ⊢
    exact ⟨apply_mem_Kf_of_mem_Sp (ops_subset_Sp S hg π gl w hB) hy.1, fun w' h' =>
      Tw.apply_mem_spinOne_of_mem_cen (ops_subset_cen_of_ne S hg π gl (fun e : w' = w => hw (e ▸ h')) hB) (hy.2 w' h')⟩
  have fin : ∀ y ∈ P, ∃ F : Submodule ℂ (SmoothVectors₄ S π), FiniteDimensional ℂ F ∧ y ∈ F ∧ F ≤ P ∧
      (∀ z ∈ F, (TT S hg π gl w).j0 z ∈ F) ∧ ∀ z ∈ F, (TT S hg π gl w).jp z ∈ F := fun y hy => by
    have fE : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => π.ρ k y.1) '' (S.K : Set G))) := ((mP y).1 hy).1
    let F0 := (Submodule.span ℂ ((fun k => π.ρ k y.1) '' (S.K : Set G))).comap (SmoothVectors₄ S π).subtype
    have f0 : FiniteDimensional ℂ F0 := fd_comap
    have dsk : ∀ X, Xᴴ = -X → ∀ z ∈ F0, SmoothVectorActionAtPlace S hg π w X z ∈ F0 := fun X hX z hz => F0_st y.1 (hK w X hX) hz
    have jo : ∀ Z, ∀ z ∈ F0, (TT S hg π gl w).CompactPartAction Z z ∈ F0 := fun Z z hz => by
      rw [Jo_eq_Dw_add_I_smul_Dw, LinearMap.add_apply, LinearMap.smul_apply]
      exact F0.add_mem (dsk _ (sk1_conjTranspose Z) z hz) (F0.smul_mem _ (dsk _ (sk2_conjTranspose Z) z hz))
    refine ⟨F0 ⊓ P, Submodule.finiteDimensional_inf_left _ _, ⟨Submodule.subset_span ⟨1, one_mem _, ?_⟩, hy⟩, inf_le_right, ?_, ?_⟩
    · show π.ρ 1 y.1 = y.1
      exact π.one _
    · intro z hz
      refine ⟨?_, hst _ (by simp [Tw.ops]) z hz.2⟩
      rw [Tw.f_j0]
      exact jo _ z hz.1
    · intro z hz
      refine ⟨?_, hst _ (by simp [Tw.ops]) z hz.2⟩
      rw [Tw.jp_eq_compactPartAction]
      exact jo _ z hz.1
  obtain ⟨v, vP, v0, h⟩ := Tw.one_or_killed (T := TT S hg π gl w) P (hst _ (by simp [Tw.ops])) (hst _ (by simp [Tw.ops]))
    (hst _ (by simp [Tw.ops])) fin ((mP x).2 ⟨hx, hl⟩) x0
  have hv := (mP v).1 vP
  rcases h with h | h
  · refine ⟨v, hv.1, v0, fun w' h' => ?_⟩
    rcases List.mem_cons.1 h' with rfl | h'
    · exact Tw.spinOne_of_hasHighestWeight_one (fun y hy => nf w' y (smoothVectorActionAtPlace_eq_zero_of_sl2Killed hy)) h
    · exact hv.2 w' h'
  · exact (v0 (nf w v (smoothVectorActionAtPlace_eq_zero_of_sl2Killed h))).elim
theorem exists_ne_zero_forall_spinOne (h0 : ∃ v ∈ Kf S π, v ≠ 0) : ∃ v : SmoothVectors₄ S π, v ≠ 0 ∧ ∀ w, (TT S hg π gl w).Gd v := by
  have ex : ∀ l : List I, l.Nodup → ∃ v ∈ Kf S π, v ≠ 0 ∧ ∀ w' ∈ l, v ∈ (TT S hg π gl w').SpinOneVectors := fun l => by
    induction l with
    | nil =>
      intro _
      obtain ⟨v, a, b⟩ := h0
      exact ⟨v, a, b, by simp⟩
    | cons w l ih =>
      intro hl
      obtain ⟨x, a, b, c⟩ := ih (List.nodup_cons.1 hl).2
      exact exists_mem_Kf_ne_zero_forall_mem_Gs_cons hK nf (List.nodup_cons.1 hl).1 a b c
  obtain ⟨v, -, v0, h⟩ := ex Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨v, v0, fun w => h w (Finset.mem_toList.2 (Finset.mem_univ _))⟩
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
