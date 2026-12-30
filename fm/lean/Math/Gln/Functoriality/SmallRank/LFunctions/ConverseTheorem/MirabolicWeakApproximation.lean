import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ModerateGrowth
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
open NumberField Filter MeasureTheory Complex Matrix Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp continuous_localComponent₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite mirabolic_decomposition₂ lastBasisVector_vecMul₂ eA_vecMul_emb eA_vecMul_xk)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem continuous_xk {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n m : ℕ} (l : n < m) :
    Continuous (xk l : (Fin n → F) → GL (Fin m) F) := by
  have c : Continuous fun x : Fin n → F => xM l x := by
    refine continuous_matrix fun a b => ?_
    simp only [xM_apply_eq_dite]; split_ifs <;> fun_prop
  exact Units.continuous_iff.2 ⟨c, c.comp continuous_neg⟩
def IsMirabolic {F : Type} [Field F] {n : ℕ} (p : GL (Fin (n + 1)) F) : Prop := SymplecticTransfer.eA (n + 1) F ᵥ* p.val = SymplecticTransfer.eA (n + 1) F
theorem IsMirabolic.mul {F : Type} [Field F] {n : ℕ} {p q : GL (Fin (n + 1)) F} (hp : IsMirabolic p) (hq : IsMirabolic q) : IsMirabolic (p * q) := by
  rw [IsMirabolic, Units.val_mul, ← vecMul_vecMul, hp, hq]
theorem IsMirabolic.inv {F : Type} [Field F] {n : ℕ} {p : GL (Fin (n + 1)) F} (hp : IsMirabolic p) : IsMirabolic p⁻¹ := by
  rw [IsMirabolic]
  conv_lhs => rw [← hp, vecMul_vecMul]
  simp
theorem isMirabolic_of_unitriangular {F : Type} [Field F] {n : ℕ} {u : GL (Fin (n + 1)) F} (h : SymplecticTransfer.UniT u) : IsMirabolic u := funext fun b => by
  rw [lastBasisVector_vecMul₂, h _ _ (Fin.le_last b), Matrix.one_apply]
  simp [SymplecticTransfer.eA, Fin.ext_iff, eq_comm]
variable {k : Fld} [NumberField k] {n : ℕ} {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem mirabolic_weak_approximation (L : D.L) (z : ∀ v : D.S, GLv (Fin (n + 1)) v.1) (hz : ∀ v, IsMirabolic (z v)) :
    ∃ (b : Fin n → k) (δ : GL (Fin n) k), ∀ u (hu : u ∈ D.S),
      (cp u (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b * emb n.le_succ δ)).2)⁻¹ * z ⟨u, hu⟩ ∈ (L u).K' := by
  choose g x hx using fun v => mirabolic_decomposition₂ (hz v)
  let f : ∀ v : D.S, (Fin n → ∀ v : D.S, Fv k v.1) × (∀ v : D.S, GLv (Fin n) v.1) → GLv (Fin (n + 1)) v.1 := fun v p =>
    (xk (Nat.lt_succ_self n) (fun i => p.1 i v) * emb n.le_succ (p.2 v))⁻¹ * z v
  have fc : ∀ v, Continuous (f v) := fun v => (((continuous_xk (Nat.lt_succ_self n)).comp
    (continuous_pi fun i => (continuous_apply v).comp ((continuous_apply i).comp continuous_fst))).mul
    ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont n.le_succ).comp ((continuous_apply v).comp continuous_snd))).inv.mul continuous_const
  have ho : IsOpen {p | ∀ v, f v p ∈ (L v.1).K'} := by
    have : {p | ∀ v, f v p ∈ (L v.1).K'} = ⋂ v, (f v) ⁻¹' ((L v.1).K' : Set _) := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rw [this]
    exact isOpen_iInter_of_finite fun v => (L v.1).op.preimage (fc v)
  have hd : DenseRange (Prod.map (fun (b : Fin n → k) (i : Fin n) (v : D.S) => toV v.1 (b i))
      (fun (δ : GL (Fin n) k) (v : D.S) => cp v.1 (rationalToAdelicGL₄ k _ δ).2)) :=
    DenseRange.prodMap (DenseRange.piMap fun _ => SimpleTraceFormula.Soft.dense_S D.S) (SimpleTraceFormula.Soft.waX D.S)
  obtain ⟨⟨b, δ⟩, h⟩ := hd.exists_mem_open ho ⟨(fun i v => x v i, g), fun v => by
    simp only [f]
    rw [← hx v, inv_mul_cancel]; exact one_mem _⟩
  refine ⟨b, δ, fun u hu => ?_⟩
  have := h ⟨u, hu⟩
  rw [localComponent_rational, map_mul, RankinSelbergTheory.C2.map_xk]
  have e : GeneralLinearGroup.map (toV u) (emb n.le_succ δ) = emb n.le_succ (cp u (rationalToAdelicGL₄ k _ δ).2) := by
    rw [localComponent_rational]; exact RankinSelbergTheory.RootExchange₂.emb_map _ _ _
  rw [e]
  exact this
theorem U_zero (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (hz : ∀ g, InRamifiedLevel L g → ser (GlobalWhittakerProduct₂ L true W ξ) g = 0) (g) :
    ser (GlobalWhittakerProduct₂ L true W ξ) g = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ : ∃ q : RationalUnipotentQuotient k n, GlobalWhittakerProduct₂ L true W ξ (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by unfold ser; simp [hall])
  set y := em n.le_succ (rationalToAdelicGL₄ k _ q.out) * g with hy
  have hw : ∀ u ∈ D.S, (L u).w true (cp u y.2) ≠ 0 := fun u hu =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hq) u hu
  have ex : ∀ v : D.S, ∃ z : GLv (Fin (n + 1)) v.1, IsMirabolic z ∧ ∃ k' ∈ (L v.1).K', cp v.1 g.2 = z * k' := fun v => by
    obtain ⟨x, -, hx⟩ := (L v.1).sup1
    obtain ⟨a, k', hk', ha, e⟩ := hx _ (hw v.1 v.2)
    have hc : IsMirabolic (cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2) := by
      rw [RankinSelbergTheory.RootExchange₂.em_rat, localComponent_rational, show GeneralLinearGroup.map (toV v.1) (emb n.le_succ q.out) = _ from RankinSelbergTheory.RootExchange₂.emb_map _ _ _]
      exact eA_vecMul_emb _
    refine ⟨(cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2)⁻¹ * a * emb n.le_succ x,
      (hc.inv.mul (isMirabolic_of_unitriangular ha)).mul (eA_vecMul_emb _), k', hk', ?_⟩
    have : cp v.1 y.2 = cp v.1 (em n.le_succ (rationalToAdelicGL₄ k _ q.out)).2 * cp v.1 g.2 := by
      rw [hy, Prod.snd_mul, map_mul]
    rw [this] at e
    rw [mul_assoc, mul_assoc, ← mul_assoc a, ← e, inv_mul_cancel_left]
  choose z hz1 k' hk' hzk using ex
  obtain ⟨b, δ, h⟩ := mirabolic_weak_approximation L z hz1
  set p := xk (Nat.lt_succ_self n) b * emb n.le_succ δ
  have hK : InRamifiedLevel L ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := fun u hu => by
    rw [Prod.snd_mul, map_mul, Prod.snd_inv, map_inv, hzk ⟨u, hu⟩, ← mul_assoc]
    exact mul_mem (h u hu) (hk' ⟨u, hu⟩)
  have e : ser (GlobalWhittakerProduct₂ L true W ξ) g = ser (GlobalWhittakerProduct₂ L true W ξ) ((rationalToAdelicGL₄ k _ p)⁻¹ * g) := by
    conv_lhs => rw [show g = rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) b) * (rationalToAdelicGL₄ k _ (emb n.le_succ δ) * ((rationalToAdelicGL₄ k _ p)⁻¹ * g)) by
      simp only [p, map_mul]; group]
    rw [whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ)]
  exact hne (e.trans (hz _ hK))
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
