import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.IrreducibleProducts
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData UnitaryConverseTheorem.N.B
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n N : ℕ}
theorem hp_out {ι : Type*} (S : Finset (AutomorphicTensorProduct.Pl k)) (X : Multiset ι) (Q : ι → AutomorphicTensorProduct.Pl k → ℂ) (F : ι → ℂ)
    (h : ∀ π ∈ X, HasProd (fun v => (Q π v)⁻¹) (F π)) (h1 : ∀ π ∈ X, ∀ u ∈ S, Q π u = 1)
    (W : SymplecticTransfer.Pf k S → ℂ) (hW : ∀ v, W v = (X.map fun π => Q π v.1).prod) :
    HasProd (fun v => (W v)⁻¹) (X.map F).prod := by
  have a := hasProd_mprod X (fun π v => (Q π v)⁻¹) F h
  have one : ∀ v ∈ S, (X.map fun π => (Q π v)⁻¹).prod = 1 := fun v hv =>
    Multiset.prod_eq_one fun y m => by
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m
      simp [h1 π hπ v hv]
  have b := BaseChangeAndInduction.Ai.hasProd_compl S (x := fun v => (X.map fun π => (Q π v)⁻¹).prod)
    (fun v hv => by simp only [one v hv]; exact one_ne_zero) a
  rw [Finset.prod_eq_one (fun v hv => by simp only [one v hv, inv_one]), mul_one] at b
  convert b using 1
  funext v
  rw [hW, Multiset.prod_map_inv]
theorem finprod_multiset_prod_eq_prod_sdiff {ι : Type*} (S B : Finset (AutomorphicTensorProduct.Pl k)) (X : Multiset ι) (e : ι → AutomorphicTensorProduct.Pl k → ℂ) (h : ∀ π ∈ X, ∀ v ∉ B, e π v = 1) :
    ∏ᶠ v : SymplecticTransfer.Pf k S, (X.map fun π => e π v.1).prod = (X.map fun π => ∏ v ∈ B \ S, e π v).prod := by
  rw [BaseChangeAndInduction.Ai.fpS (S := S) (fun v => (X.map fun π => e π v).prod) B fun v hv _ => Multiset.prod_eq_one fun y m => by
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 m
    exact h π hπ v hv]
  exact Multiset.prod_map_prod_map (B \ S).val X
def mq (X : Multiset (CF k × ℝ)) (a : CF k → ℂ → ℂ) (s : ℂ) : ℂ := (X.map fun π => a π.1 (s + π.2)).prod
theorem d_sh {f : ℂ → ℂ} (h : Differentiable ℂ f) (c : ℂ) : Differentiable ℂ fun s => f (s + c) :=
  h.comp (differentiable_id.add_const c)
theorem ne_sh {f : ℂ → ℂ} (h : f ≠ 0) (c : ℂ) : (fun s => f (s + c)) ≠ 0 := fun e => h (funext fun s => by
  simpa using congrFun e (s - c))
theorem poly_sh {f : ℂ → ℂ} (h : RankinSelbergTheory.Poly f) (c : ℝ) : RankinSelbergTheory.Poly fun s => f (s + c) := fun a b => by
  obtain ⟨C, M, h⟩ := h (a + c) (b + c)
  refine ⟨C, M, fun s h1 h2 => ?_⟩
  simpa using h (s + c) (by simpa using h1) (by simpa using h2)
theorem prod_cpow_neg_eq_cpow_neg_sum {ι : Type*} (X : Multiset ι) {q : ℂ} (hq : q ≠ 0) (a : ι → ℤ) (y : ℂ) :
    (X.map fun i => q ^ (-((a i : ℂ) * y))).prod = q ^ (-((((X.map a).sum : ℤ) : ℂ) * y)) := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons i t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, Int.cast_add]
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    ring
variable [IsCMField k]
def zero {S : Finset (AutomorphicTensorProduct.Pl k)} {b : ℝ} (φ : AutomorphicTensorProduct.Datum S n b) : AutomorphicTensorProduct.Datum S n 0 :=
  ⟨φ.fam, fun _ _ => 0, fun _ _ _ _ => le_rfl, fun _ _ => by simp, φ.unr⟩
def blockShift {S : Finset (AutomorphicTensorProduct.Pl k)} {b : ℝ} (φ : AutomorphicTensorProduct.Datum S n b) (v : SymplecticTransfer.Pf k S) (a : Fin n) : ℂ := φ.z v ((φ.fam v).β.blk a)
def shiftedGlobalLimitFunction {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} (X : Multiset (CF k × ℝ)) (R : Ref T l (X.map Prod.fst)) : ℂ → ℂ :=
  BaseChangeAndInduction.Ai.gLim (mq X R.a) (mq X R.b) fun s => (X.map fun π => H0 T {π.1} R.cc R.ff R.zr (1 - s + π.2)).prod
def kp (X : Multiset (CF k × ℝ)) (ff : CF k → AutomorphicTensorProduct.Pl k → ℤ) (w : AutomorphicTensorProduct.Pl k) : ℤ := (X.map fun π => kap {π.1} ff w).sum
theorem twist (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X : Multiset (CF k × ℝ)}
    (R : Ref T l (X.map Prod.fst)) (hx : ∀ π ∈ X, 0 ≤ π.2 ∧ π.2 < 1 / 2)
    {φ : AutomorphicTensorProduct.Datum T.S n 1} {c : ∀ v : SymplecticTransfer.Pf k T.S, Fin n → Chr (ptV k v.1)} (hφ : UnitaryConverseTheorem.N.IsUnitaryCharacterDatum (zero φ) c)
    (hc : ∀ v i, Continuous (c v i)) (hI : ∀ v ∉ T.S, ∀ π ∈ X, HasIrreducibleSupportProduct (ψv v) (localComponentClass π.1.f v))
    (hS : ∀ v : SymplecticTransfer.Pf k T.S, (X.bind fun π => (supp (localComponentClass π.1.f v.1)).map (tw (nu _ (π.2 : ℂ)))) =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu _ (blockShift φ v i) * c v i)) {τ z} (h : TwZ T l τ z) (D : TwistAnalyticData R τ z) :
    φ.IsFunctionalEquationContinuation τ (fun s => shiftedGlobalLimitFunction X R s * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kp X R.ff w : ℂ) * z w))) (mq X D.f) := by
  have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
  have same := (I.twC k n T l R.τr R.zr τ z R.hr h).1
  have m0 : ∀ π ∈ X, π.1 ∈ X.map Prod.fst := fun π m => Multiset.mem_map_of_mem _ m
  have Gm := fun π m => R.hG π.1 (m0 π m) τ h.1 same
  have hb : Differentiable ℂ (mq X R.b) := diff_mprod X _ fun π m => d_sh (Gm π m).2.1 _
  have hb0 : mq X R.b ≠ 0 := ne_mprod X _ (fun π m => d_sh (Gm π m).2.1 _) fun π m => ne_sh (Gm π m).2.2.2.1 _
  have dE : Differentiable ℂ (mq X D.f) := diff_mprod X _ fun π m => d_sh (D.df _ (m0 π m)) _
  refine ⟨dE, poly_mprod _ _ fun π m => poly_sh (D.pf _ (m0 π m)) _, fun P' Pd' ε' hl s hs => ?_⟩
  have hs2 : 3 ≤ s.re := by linarith
  have O := fun v : SymplecticTransfer.Pf k T.S => out_loc I hA hC τ N0 X v.1 (fun π => D.P π v.1) (fun π => D.Pd π v.1)
    (fun π => D.ε π v.1) (fun π m => D.hJ _ (m0 π m) v.1) (c v) (blockShift φ v) (fun a => P' v ((φ.fam v).β.blk a))
    (fun a => Pd' v ((φ.fam v).β.blk a)) (fun a => ε' v ((φ.fam v).β.blk a)) (hc v) (hI v.1 v.2)
    (fun a => gammaData_characterDatum I hφ τ N0 v a (hc v a) (hl v _)) (hS v)
  have bij : ∀ v, Function.Bijective (φ.fam v).β.blk := fun v => ⟨(hφ v).2.1, (φ.fam v).β.surj⟩
  have W1 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, evq v.1 (P' v i) (t + φ.z v i) =
      (X.map fun π => evq v.1 (D.P π.1 v.1) (t + π.2)).prod := fun v t =>
    ((bij v).prod_comp fun i => evq v.1 (P' v i) (t + φ.z v i)).symm.trans (O v t).1
  have W2 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, evq v.1 (Pd' v i) (t - φ.z v i) =
      (X.map fun π => evq v.1 (D.Pd π.1 v.1) (t - π.2)).prod := fun v t =>
    ((bij v).prod_comp fun i => evq v.1 (Pd' v i) (t - φ.z v i)).symm.trans (O v t).2.1
  have W3 : ∀ (v : SymplecticTransfer.Pf k T.S) t, ∏ i, ε' v i (t + φ.z v i) = (X.map fun π => D.ε π.1 v.1 (t + π.2)).prod := fun v t =>
    ((bij v).prod_comp fun i => ε' v i (t + φ.z v i)).symm.trans (O v t).2.2
  have r1 : ∀ t : ℂ, 3 ≤ t.re → ∀ π ∈ X, 1 < (t + π.2).re ∧ 1 < (t - π.2).re := fun t ht π m => by
    have := hx π m
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    constructor <;> linarith
  refine ⟨(X.map fun π => D.fd π.1 (s - π.2)).prod, ?_, ?_, ?_⟩
  · exact hp_out T.S X (fun π v => evq v (D.P π.1 v) (s + π.2)) (fun π => D.f π.1 (s + π.2))
      (fun π m => (D.hp _ (m0 π m) _ (r1 s hs2 π m).1).1) (fun π m u hu => by simp [(D.p1 _ (m0 π m) u hu).1, evq])
      (fun v => ∏ i, evq v.1 (P' v i) (s + φ.z v i)) fun v => W1 v s
  · exact hp_out T.S X (fun π v => evq v (D.Pd π.1 v) (s - π.2)) (fun π => D.fd π.1 (s - π.2))
      (fun π m => (D.hp _ (m0 π m) _ (r1 s hs2 π m).2).2.2) (fun π m u hu => by simp [(D.p1 _ (m0 π m) u hu).2, evq])
      (fun v => ∏ i, evq v.1 (Pd' v i) (s - φ.z v i)) fun v => W2 v s
  · set Rr : CF k → ℂ → ℂ := fun π x => ∏ v ∈ D.B \ T.S, D.ε π v x with hRr
    have eEp : ∀ x, ∏ᶠ v : SymplecticTransfer.Pf k T.S, ∏ i, ε' v i (x + φ.z v i) = (X.map fun π => Rr π.1 (x + π.2)).prod := fun x => by
      simp only [W3]
      exact finprod_multiset_prod_eq_prod_sdiff T.S D.B X (fun π v => D.ε π.1 v (x + π.2)) fun π m v hv => D.e1 _ (m0 π m) v hv _
    have cR : ∀ π ∈ X, Continuous (Rr π.1) := fun π m => continuous_finsetProd _ fun v _ => (D.ec _ (m0 π m) v).1
    have hc0 : (∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kp X R.ff w : ℂ) * z w))) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => by
      rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => q_ne w h.1
    have dD : Differentiable ℂ fun s => (X.map fun π => D.fd π.1 (s - π.2)).prod :=
      diff_mprod X (fun π s => D.fd π.1 (s - π.2)) fun π m => (D.dfd _ (m0 π m)).comp (differentiable_id.sub_const _)
    refine lim_id (aa := mq X R.a) (bb := mq X R.b)
      (H := fun s => (X.map fun π => H0 T {π.1} R.cc R.ff R.zr (1 - s + π.2)).prod)
      (E := mq X D.f) (Ep := fun s => ∏ᶠ v : SymplecticTransfer.Pf k T.S, ∏ i, ε' v i (1 - s + φ.z v i))
      (D := fun s => (X.map fun π => D.fd π.1 (s - π.2)).prod) (x₀ := 3) hc0 hb hb0 dE.continuous
      dD.continuous.continuousOn ?_ (fun t ht => ⟨?_, ?_⟩) (fun t ht => ?_) s hs2
    · simp only [eEp]
      exact (continuous_multiset_prod _ fun π m => (cR π m).comp
        (by fun_prop : Continuous fun s : ℂ => 1 - s + (π.2 : ℂ))).continuousOn
    · refine Multiset.prod_ne_zero fun e0 => ?_
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 e0
      exact (D.hp _ (m0 π m) _ (r1 t ht π m).2).2.1 e
    · simp only [eEp]
      refine Multiset.prod_ne_zero fun e0 => ?_
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 e0
      exact Finset.prod_ne_zero_iff.2 (fun v _ => (D.ec _ (m0 π m) v).2 _) e
    · have P1 : (X.map fun π => D.f π.1 (1 - t + π.2) * R.b π.1 (1 - t + π.2)).prod =
          (X.map fun π => R.a π.1 (1 - t + π.2) * ((H0 T {π.1} R.cc R.ff R.zr (1 - t + π.2) *
            ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap {π.1} R.ff w : ℂ) * z w))) * Rr π.1 (1 - t + π.2)) *
            D.fd π.1 (t - π.2)).prod :=
        congrArg Multiset.prod (Multiset.map_congr rfl fun π m => by
          have sp := S_part T {π.1} R.cc R.ff R.zr z (fun ρ u => D.ε ρ u (1 - t + π.2)) (1 - t + π.2)
            (fun ρ mρ w hw => by rw [Multiset.mem_singleton.1 mρ]; exact D.w1 _ (m0 π m) w hw _)
            (fun ρ mρ w hw => by rw [Multiset.mem_singleton.1 mρ]; exact D.w2 _ (m0 π m) w hw _)
          rw [Multiset.map_singleton, Multiset.prod_singleton] at sp
          rw [D.fe _ (m0 π m), fin_split (fun v => D.ε π.1 v (1 - t + π.2)) D.hB fun v hv => D.e1 _ (m0 π m) v hv _, sp,
            show 1 - (1 - t + (π.2 : ℂ)) = t - π.2 by ring])
      have P2 : (X.map fun π => ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap {π.1} R.ff w : ℂ) * z w))).prod =
          ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kp X R.ff w : ℂ) * z w)) :=
        (Multiset.prod_map_prod_map X T.S1.val
          (f := fun π w => (SymplecticTransfer.qv w : ℂ) ^ (-((kap {π.1} R.ff w : ℂ) * z w)))).trans
          (Finset.prod_congr rfl fun w _ => prod_cpow_neg_eq_cpow_neg_sum X (q_ne w) _ _)
      simp only [Multiset.prod_map_mul] at P1
      rw [P2] at P1
      simp only [eEp, mq]
      rw [P1]
      ring
theorem core (I : In) (hA : GenericClassSegments) (hC : IrreducibleProductProperties) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (X : Multiset (CF k × ℝ))
    (hx : ∀ π ∈ X, π.1.f.Unitary ∧ π.1.rk ≤ n ∧ 0 ≤ π.2 ∧ π.2 < 1 / 2)
    {φ : AutomorphicTensorProduct.Datum T.S n 1} {c : ∀ v : SymplecticTransfer.Pf k T.S, Fin n → Chr (ptV k v.1)} (hφ : UnitaryConverseTheorem.N.IsUnitaryCharacterDatum (zero φ) c)
    (hc : ∀ v i, Continuous (c v i)) (hI : ∀ v ∉ T.S, ∀ π ∈ X, HasIrreducibleSupportProduct (ψv v) (localComponentClass π.1.f v))
    (hS : ∀ v : SymplecticTransfer.Pf k T.S, (X.bind fun π => (supp (localComponentClass π.1.f v.1)).map (tw (nu _ (π.2 : ℂ)))) =
      Finset.univ.val.map fun i => BaseChangeAndInduction.ch (nu _ (blockShift φ v i) * c v i)) :
    Nice T l φ ∧ ∀ τ z, TwZ T l τ z → (∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2) ≠ 0) →
      ∀ π ∈ X, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ π.1.f P Pd ε → Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (1 / 2 + π.2) ≠ 0 := by
  have uX : AutomorphicTensorProduct.Unit (X.map Prod.fst) := fun ρ m => by
    obtain ⟨π, mπ, rfl⟩ := Multiset.mem_map.1 m; exact (hx π mπ).1
  have rX : ∀ ρ ∈ X.map Prod.fst, ρ.rk ≤ n := fun ρ m => by
    obtain ⟨π, mπ, rfl⟩ := Multiset.mem_map.1 m; exact (hx π mπ).2.1
  by_cases e : ∃ τ z, TwZ T l τ z
  · obtain ⟨τr, zr, h⟩ := e
    obtain ⟨R⟩ := nonempty_referenceTwist I uX h
    refine ⟨⟨shiftedGlobalLimitFunction X R, kp X R.ff, fun τ z hz => ?_⟩, fun τ z hz hL π m P Pd ε f J df lf => ?_⟩
    · obtain ⟨D⟩ := nonempty_twistData I R uX rX hz
      exact ⟨_, twist I hA hC R (fun π m => (hx π m).2.2) hφ hc hI hS hz D⟩
    · obtain ⟨D⟩ := nonempty_twistData I R uX rX hz
      have e0 := hL _ _ (twist I hA hC R (fun π m => (hx π m).2.2) hφ hc hI hS hz D)
      have m0 : π.1 ∈ X.map Prod.fst := Multiset.mem_map_of_mem _ m
      have nz : D.f π.1 (1 / 2 + π.2) ≠ 0 := fun e => e0 (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, m, e⟩))
      have N0 : 0 < 2 * n + 1 := Nat.succ_pos _
      have eP : D.P π.1 = P := funext fun v => by
        have d₀ := gammaData_localComponentClass I τ π.1.f N0 π.1.2 (D.hJ _ m0 v)
        have d := gammaData_localComponentClass I τ π.1.f N0 π.1.2 (J v)
        rw [← lp_eq (standardAddChar_good v) d₀, lp_eq (standardAddChar_good v) d]
      subst eP
      have d1 : Differentiable ℂ (1 : ℂ → ℂ) := differentiable_const (1 : ℂ)
      have := AutomorphicTensorProduct.Ar.completedLFunction_cross_mul_eq d1 d1 df (D.df _ m0) lf (D.lf _ m0) (1 / 2 + π.2)
      simp only [Pi.one_apply, mul_one] at this
      rwa [this]
  · exact ⟨⟨0, 0, fun τ z hz => absurd ⟨τ, z, hz⟩ e⟩, fun τ z hz => absurd ⟨τ, z, hz⟩ e⟩
end CyclicBaseChange.IrreducibleSupportProducts
