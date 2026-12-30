import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.WhittakerValues

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms.Values
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.LocalZetaFunction (TA)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.IwahoriForms (NormalizedWhittakerSequence IwahoriHeckeOperator₇)
open GeneralLinearForms.EigenvectorFromZeros (K1F nt)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ} {F : CuspEigenformOfRank k m} {v : Pl k} {L : Loc F v}
open GeneralLinearForms.Proofs₂.HeckeWhittakerAction (chi localChar_eq_one_of_integer superdiagSum_finEmbed hk1)

def Det (L : Loc F v) : Prop := ∀ φ, L.New φ → (∀ y, gv v y = 1 → co L.c 0 φ y = 0) → φ = 0
def Pieri (L : Loc F v) (φ : G k (m + 1) → ℂ) : Prop := ∀ y x, gv v y = 1 → Antitone x → 0 ≤ x → ∀ i,
  L.β.esymm i * L.S L.a.toNat φ y x = ∑ H ∈ Finset.powersetCard i Finset.univ, L.S L.a.toNat φ y (x + ind H)

theorem top {φ} (P : Pieri L φ) {y} (hy : gv v y = 1) : L.β.esymm (m + 1) * co L.c 0 φ y = L.S L.a.toNat φ y 1 := by
  have := P y 0 hy antitone_const le_rfl (m + 1)
  have e := Finset.powersetCard_self (Finset.univ : Finset (Fin (m + 1)))
  rw [Finset.card_univ, Fintype.card_fin] at e
  rw [S_zero, e, Finset.sum_singleton] at this
  rw [this]; congr 1; funext i; simp [ind]

theorem ramified (B : L.Base) (D : Det L) {φ} (N : L.New φ) (ne : φ ≠ 0) (P : Pieri L φ) (a : 0 < L.a) :
    L.β.card ≤ m ∧ ∀ i ≤ m, IwahoriHeckeOperator₇ v L.ϖ i φ = (nt v m i * L.β.esymm i) • φ := by
  have a' : L.a.toNat ≠ 0 := by omega
  refine ⟨not_lt.1 fun c => ne (D φ N fun y hy => ?_), fun i hi => ?_⟩
  · have := top P hy
    rw [Loc.S, ite_eq_right (by simp [a']), ← congrArg L.β.esymm (le_antisymm L.roots.1 c), Multiset.esymm, Multiset.powersetCard_self] at this
    simp only [Multiset.map_singleton, Multiset.sum_singleton] at this
    exact (mul_eq_zero.1 this).resolve_left (Multiset.prod_ne_zero fun h => (L.roots.2 0 h).1 rfl)
  obtain ⟨M, hM⟩ := modulus B L.a.toNat
  have K := (B.fix_lev _ φ N.2).2.2 M (by rw [hM])
  obtain ⟨K', sp⟩ := mirabolic_hecke_keeps_congruence_fixed k v m L.ϖ M i φ L.unif hi
    (by rw [hM, B.pow]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ B.q1 a')) K
  obtain ⟨V, hc⟩ := co_sub B (nt v m i * L.β.esymm i) ((B.local_span_stable φ N.1).2 _ sp).1 N.1
  obtain ⟨c, -⟩ := N.1.resolve_left ne
  refine sub_eq_zero.1 (eq_zero (L := L) (M := M) V ⟨fun x hx hx' y => ?_, fun y g h => ?_⟩ fun y x hy hx h0 => ?_)
  · simp only [Pi.sub_apply, Pi.smul_apply, K.1 x hx hx', K'.1 x hx hx']
  · simp only [Pi.sub_apply, Pi.smul_apply, K.2 y g h, K'.2 y g h]
  have e := (shintani_recursion_mirabolic k v m L.c L.ϖ φ y L.un L.unif c.cont (fun γ g _ => c.inv γ g) K.1 hy).2 x hx h0 i hi
  have p := P y _ hy (snoc_anti hx h0) (snoc_nonneg h0) i
  rw [S_snoc, ← Finset.sum_subset (Finset.powersetCard_mono (Finset.subset_univ (Finset.univ.map Fin.castSuccEmb))) fun H h1 h2 => ?_,
    Finset.powersetCard_map, Finset.sum_map, Finset.sum_congr rfl (g := fun I => NormalizedWhittakerSequence v L.c L.ϖ φ y (x + fun j => if j ∈ I then 1 else 0)) fun I _ => ?_] at p
  · rw [← p] at e
    rw [NormalizedWhittakerSequence, hc, sub_mul]
    unfold NormalizedWhittakerSequence at e
    rw [e]; ring
  · rw [← S_snoc L.a.toNat]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [ind, Fin.castSucc_ne_last]
  · have : Fin.last m ∈ H := by
      by_contra h
      refine h2 (Finset.mem_powersetCard.2 ⟨fun j hj => ?_, (Finset.mem_powersetCard.1 h1).2⟩)
      induction j using Fin.lastCases with
      | last => exact absurd hj h
      | cast j => simp
    exact ite_eq_right (by simp [a', ind, this])

theorem fix_zero (B : L.Base) {φ : G k (m + 1) → ℂ} : Fix v 0 φ ↔ ∀ κ ∈ KO v (m + 1), ∀ g, φ (g * finitePlaceEmbedding v κ) = φ g := by
  refine ⟨fun h κ hκ => (B.fix 0 φ).1 h κ hκ fun b => ?_, fun h _ _ κ hκ _ => h κ hκ⟩
  have N := (s_EigenvectorFromZeros_adelicBasicFactsHold.bas k).nrm v
  rw [pow_zero, norm_one, (N _).1]
  refine sub_mem (ShintaniRecursionProof.mem_integralGL_iff_valuation_le.1 hκ _ b).1 ?_
  split_ifs
  exacts [one_mem _, zero_mem _]

theorem unramified (B : L.Base) (D : Det L) {φ} (N : L.New φ) (ne : φ ≠ 0) (P : Pieri L φ) (a : L.a = 0) : Sat v φ L.β := by
  have a' : L.a.toNat = 0 := by omega
  have fx := (fix_zero B).1 (a' ▸ N.2)
  have st := B.local_span_stable φ N.1
  have VR := fun x => (st.2 _ ((st.2 φ st.1).2 x)).1
  have q0 := one_pos.trans B.q1
  have hQ0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 q0).ne'
  refine ⟨le_antisymm L.roots.1 (not_lt.1 fun c => ne ?_), fx, fun ϖ hϖ i hi => ?_⟩
  · have z : R v (dg fun _ => L.ϖ) φ = 0 := by
      refine D _ ⟨VR _, a' ▸ (fix_zero B).2 fun κ hκ g => ?_⟩ fun y hy => ?_
      · have : κ * dg (fun _ => L.ϖ) = dg (fun _ => L.ϖ) * κ := Units.ext (by ext; simp [dg, mul_comm])
        rw [R, R, mul_assoc, ← map_mul, this, map_mul, ← mul_assoc, fx κ hκ]
      · have := top P hy
        rw [esymm_zero_of_lt c, zero_mul, Loc.S, ite_eq_left (Or.inl a')] at this
        rw [B.whittaker_translate]
        simpa [R] using (mul_eq_zero.1 this.symm).resolve_left (zpow_ne_zero _ hQ0)
    funext g
    have := congrFun z (g * (finitePlaceEmbedding v (dg fun _ => L.ϖ))⁻¹)
    rwa [R, inv_mul_cancel_right] at this
  have K := s_EigenvectorFromZeros_adelicBasicFactsHold
  obtain ⟨h1, h2, -⟩ := spherical_hecke_operators_commute k (m + 1) v L.ϖ i φ L.unif hi fx
  have fin := WhittakerGrowthAction.orb_fin K.cos v L.ϖ L.unif i hi
  have e : hecke v (blockScalarDiagonal i L.ϖ) φ = ∑ h ∈ fin.toFinset, (1 : ℂ) • R v h.out φ := by
    funext g
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_apply]
    simp [R]
  have cs := fun g => co_sum B fin.toFinset (fun _ => 1) (fun h => R v h.out φ) (fun h => VR _) g
  rw [← e] at cs
  obtain ⟨V, hc⟩ := co_sub B (√(q v) ^ (i * (m + 1 - i)) * L.β.esymm i) (cs 1).1 N.1
  rw [h2 ϖ hϖ]
  refine congrFun (sub_eq_zero.1 (D _ ⟨V, a' ▸ (fix_zero B).2 fun κ hκ g => ?_⟩ fun y hy => ?_))
  · simp only [Pi.sub_apply, h1 κ hκ, fx κ hκ]
  obtain ⟨c, -⟩ := N.1.resolve_left ne
  obtain ⟨δ, hδ⟩ := K.dif k
  have cm : ∀ x, finitePlaceEmbedding v x * y = y * finitePlaceEmbedding v x := by
    obtain ⟨g0, -, e, cm, -, -⟩ := RankinSelbergEulerProduct₃.split K v y
    rw [hy, map_one, mul_one] at e
    rw [e]; exact cm
  have hk := hk1 (chi v (K.bas k) K.psi L.c) (fun g => co L.c 0 φ (y * finitePlaceEmbedding v g)) K.cos L.unif (localChar_eq_one_of_integer _ K.psi hδ (L.un.2 δ hδ v (by simp)))
    (fun n g hn => by
      rw [map_mul, ← mul_assoc, ← cm, mul_assoc, ((s_EisensteinSums_St_coC k _ L.c φ (m + 1) c.cont (fun γ g _ => c.inv γ g) 0 (Nat.zero_le _)).2.2.1) _ _
        ((((K.mat (Ad k) (m + 1)).z0 _).2.2.1).1 (RankinSelbergEulerProduct₃.unipotent_localEmbed v n hn)), superdiagSum_finEmbed v (K.bas k)]
      rfl)
    (fun x hx g => by
      have := congrFun (B.whittaker_translate L.c x φ) (y * finitePlaceEmbedding v g)
      rw [show R v x φ = φ from funext (fx x hx)] at this
      rw [this, R, map_mul, mul_assoc]) i hi 0 antitone_const
  have t0 : HeckeWhittakerAction.T L.ϖ (0 : Fin (m + 1) → ℤ) = 1 := Units.ext (by simp [dg])
  have p := P y 0 hy antitone_const le_rfl i
  rw [finsum_mem_eq_finite_toFinset_sum _ fin, t0] at hk
  rw [S_zero] at p
  simp only [one_mul] at hk cs
  refine (hc y).trans ?_
  rw [(cs y).2, mul_assoc, p, sub_eq_zero, Finset.mul_sum]
  simp only [B.whittaker_translate]
  refine hk.trans (Finset.sum_congr rfl fun I hI => ?_)
  rw [Loc.S, ite_eq_left (Or.inl a'), ← mul_assoc]
  congr 1
  have cb := ShintaniRecursionProof.comb I
  rw [(Finset.mem_powersetCard.1 hI).2] at cb
  have hQ2 : ((q v : ℝ) : ℂ) = ((√(q v) : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt q0.le]
  rw [hQ2, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hQ0, zero_add]
  congr 1
  push_cast [Nat.cast_sub hi] at cb ⊢
  exact cb

end Values
open Values

theorem s_new (hB : St_base) (hO : St_ops) (hT : TamagawaFormulaForAll) (hD : St_deg) (hL : St_least) (hb : St_box) : St_new := by
  intro k _ _ _ m F v L
  have B := hB k m F v L
  have O := hO k m F v L
  have T := hT k m F v L
  have D := hD k m F v L
  have a0 := (hL k m F v L).1
  have det : Det L := fun φ N h => vanish B O T D a0 hb 0 φ N.1 N.2 fun y x hy _ h0 h1 => by
    obtain rfl : x = 0 := le_antisymm h1 h0
    rw [← S_snoc 0, show (Fin.snoc (0 : Fin m → ℤ) 0 : Fin (m + 1) → ℤ) = 0 from funext fun i => Fin.lastCases (by simp) (by simp) i, S_zero, h y hy]
  refine ⟨vanish B O T D a0 hb, fun φ N ne => ?_⟩
  have P : Pieri L φ := fun y x hy hx h0 => pieri O T D a0 N hy hx h0
  refine ⟨fun y x hy hx => ?_, unramified B det N ne P, ramified B det N ne P⟩
  rw [show L.S 0 φ y x = L.S (L.a.toNat + 0) φ y x by simp [Loc.S, hx]]
  by_cases a : Antitone x
  · rw [(box (j := 0) B O T D a0 hb N.1 N.2 hy).2 rfl x fun i => hx.ge.trans (a i.le_last), S_zero, mul_comm]
  · rw [((T (L.a.toNat + 0) φ 0 N.1 N.2).2 y x hy).1 a, schur, ite_eq_right a, zero_mul]

end GeneralLinearForms.Newforms
