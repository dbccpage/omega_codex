import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.RankinSelbergPair
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
theorem localFactors_ex' (glob : Glob) {k : Fld} [NumberField k] {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m))
    (hn : 0 < n) (hm : 0 < m) : ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε := by
  have h : ∀ v : AutomorphicTensorProduct.Pl k, ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) P Pd ε := fun v => by
    obtain ⟨g, -, G, d, p, -⟩ := glob k n π v hn
    obtain ⟨g', -, -, d', p', -⟩ := glob k m π' v hm
    obtain ⟨P, Pd, ε, D⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (by rw [d]; exact hn) (by rw [d']; exact hm) p p'
    exact ⟨P, Pd, ε, BaseChangeAndInduction.G.IsClassRankinSelbergData.any g g' D⟩
  choose P Pd ε h using h
  exact ⟨P, Pd, ε, h⟩
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'}
  {η : Hecke k}
theorem same_lift (arch : Arch) (twc : TwistComponentsAgree) (C : CycExt k k' d s σ η) (hd : d.Prime) {m : ℕ} (T : Types k (2 * m + 1))
    (l : ArithProgressionWeights k) {τ τ' : Cusp k (Fin (2 * m + 1))} {z z'} (hz : TwZ T l τ z) (hz' : TwZ T l τ' z')
    {Tk Tk' : Cusp k' (Fin (2 * m + 1))} (hl : Lift C (Nat.succ_pos _) τ Tk) (hl' : Lift C (Nat.succ_pos _) τ' Tk') :
    RankinSelbergTheory.SameInf Tk Tk' := by
  have h1 := (twc k m T l τ z τ' z' hz hz').1
  have e1 := ((arch.1 k (2 * m + 1) τ τ' (Nat.succ_pos _) hz.1 hz'.1).1).2 h1
  have u : ∀ {τ : Cusp k (Fin (2 * m + 1))}, τ.Unitary → AutomorphicTensorProduct.Unit {cf τ (Nat.succ_pos _)} := fun h π hπ => by
    rw [Multiset.mem_singleton.1 hπ]; exact h
  have u' : ∀ {τ : Cusp k' (Fin (2 * m + 1))}, τ.Unitary → AutomorphicTensorProduct.Unit {cf τ (Nat.succ_pos _)} := fun h π hπ => by
    rw [Multiset.mem_singleton.1 hπ]; exact h
  refine ((arch.1 k' (2 * m + 1) Tk Tk' (Nat.succ_pos _) hl.1 hl'.1).1).1 fun φ => ?_
  have a := arch.2 k k' d s σ η C hd inferInstance _ _ (u hz.1) (u' hl.1) hl.2.1 φ
  have a' := arch.2 k k' d s σ η C hd inferInstance _ _ (u hz'.1) (u' hl'.1) hl'.2.1 φ
  simp only [pE, Multiset.singleton_bind] at a a'
  rw [a, a', e1]
theorem nice_red (i1 : I1c) (arch : Arch) (twc : TwistComponentsAgree) (feR : RankinSelbergTheory.GlobalFunctionalEquation₂) (glob : Glob) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part)
    (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (locP : LocalIdentitiesOutsideS) (monoP : GammaFactorShiftOverS) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (hk : IsUnramifiedCMField k) (hk' : IsUnramifiedCMField k') (b : CF k') (hb : b.f.Unitary) (hbad : ∀ v w, ov C.le v = {w} → Split v ∨ (b.f.loc w).Sph)
    {m : ℕ} (T : Types k (2 * m + 1)) (u₀ : AutomorphicTensorProduct.Pl k) (t : SimpleTraceFormula.SimpleSupercuspidalType u₀ (2 * m + 1))
    (ρ₀ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * m + 1)) u₀)) (l₀ : ℂ) (hT : AdmissibleTypes C b T u₀ t ρ₀ l₀)
    (φ : CD T.S (d * b.rk)) (hφ : ∀ v, φ.D v = Dat C.le η d b v) (l : ArithProgressionWeights k) : IsNiceConverseDatum T l φ 2 := by
  have hT' := hT
  obtain ⟨-, -, hm, hu0, hsplit, g₀, hin, hτ0, -, -⟩ := hT'
  have hN0 : 0 < 2 * m + 1 := Nat.succ_pos _
  have hne : 2 * m + 1 ≠ b.rk := by
    have : b.rk ≤ d * b.rk := Nat.le_mul_of_pos_left _ hd.pos
    omega
  obtain ⟨C₀, hloc⟩ := locP k k' d s σ η C hd hk hk' hk hk' b m T u₀ t ρ₀ l₀ hb hbad hT φ hφ l
  obtain ⟨f, z₀, γ₀, hmono⟩ := monoP k k' d s σ η C hd hk hk' hk hk' b m T u₀ t ρ₀ l₀ hb hbad hT l
  have hlift : ∀ τ z, TwZ T l τ z → ∃ Tk, Lift C hN0 τ Tk := fun τ z hz =>
    lift_ex i1 C hd (odd_two_mul_add_one m) hN0 hsplit t g₀ hin τ hz.1 (z u₀) (by rw [hz.2.2.2 u₀ hu0, hτ0])
  by_cases hex : ∃ τ z, TwZ T l τ z
  · obtain ⟨τ₀, z₀', h₀⟩ := hex
    obtain ⟨Tk₀, hl₀⟩ := hlift τ₀ z₀' h₀
    obtain ⟨aa, bb, hab⟩ := feR k' (2 * m + 1) b.rk Tk₀ b.f hN0 b.2 hl₀.1 hb
    have hbb : RankinSelbergTheory.SameInf b.f b.f := ((arch.1 k' b.rk b.f b.f b.2 hb hb).1).1 fun _ => rfl
    have hG : ∀ τ z, TwZ T l τ z → ∀ Tk, Lift C hN0 τ Tk → RankinSelbergTheory.Gam Tk b.f aa bb := fun τ z hz Tk hl =>
      hab Tk b.f hl.1 hb (same_lift arch twc C hd T l h₀ hz hl₀ hl) hbb
    obtain ⟨-, hbd, -, hb0, -⟩ := hG τ₀ z₀' h₀ Tk₀ hl₀
    refine nice_automorphicInduction_datum C.le T l φ 2 aa bb hbd hb0 AutomorphicTensorProduct.conjPlace_conjPlace₂ AutomorphicTensorProduct.qv_conjPlace_eq f z₀ γ₀ C₀ fun τ z hz => ?_
    obtain ⟨Tk, hl⟩ := hlift τ z hz
    obtain ⟨PK, PdK, εK, J⟩ := localFactors_ex' glob Tk b.f hN0 b.2
    obtain ⟨fK, fd, F, a1, a2, a3, a4, a5, a6, a7⟩ :=
      rankinSelberg_pair_functional_equation glob hS hP hE hN hN0 b.2 hne hl.1 hb (hG τ z hz Tk hl) J
    obtain ⟨c, c1, c2, c3, c4⟩ := hloc τ z hz Tk hl PK PdK εK J
    obtain ⟨Δ, d1, d2, d3⟩ := hmono τ z hz Tk hl PK PdK εK J
    exact ⟨fK, fd, PK, PdK, εK, F, c, Δ, a1, a2, a3,
      fun s hs => ⟨(a4 s hs).1, (a4 s hs).2.1, (a4 s hs).2.2.1, fun w _ => (a4 s hs).2.2.2 w⟩,
      a5, a6, a7, c1, c2, c4, c3, d1, d2, d3⟩
  · refine nice_automorphicInduction_datum C.le T l φ 2 (fun _ => 1) (fun _ => 1) (differentiable_const _)
      (fun h => one_ne_zero (congrFun h 0)) AutomorphicTensorProduct.conjPlace_conjPlace₂ AutomorphicTensorProduct.qv_conjPlace_eq (fun _ => 0) (fun _ => 0) (fun _ _ => 1) 1
      fun τ z hz => absurd ⟨τ, z, hz⟩ hex
end Ai
end BaseChangeAndInduction
