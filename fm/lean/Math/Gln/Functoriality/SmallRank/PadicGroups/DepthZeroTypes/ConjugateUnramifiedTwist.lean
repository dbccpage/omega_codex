import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.TowerScalarProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.InertialCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplittingPrescribedPlaces
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.CharacterOrder
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.ConjugateClass
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy unitary_singleton_of_unitary₃ support_singleton_of_supercuspidal)
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.ConjugateUnramifiedTwist
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

theorem not_same {F : Fld} {P P' : Ideal Zb} (hP : P.IsMaximal) (far : Far P P') : ¬ Same F P P' := by
  rintro ⟨g, -, rfl⟩
  obtain ⟨p, hp, m⟩ := @exists_prime_under P hP
  refine far p hp m ?_
  have := Ideal.smul_mem_pointwise_smul g (p : Zb) P m
  rwa [show g • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g) p] at this

theorem tow (hFl : PolarisedDeformation.K.Fl) (hK : Fd K) (B : Finset ℕ) : ∃ K', FieldTower₃ K K' ∧ Fd K' ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off B Q → Spl K' Q ∧ loc K Q ≤ Gal K' := by
  have fK : FiniteDimensional ℚ K := hK.1.fd
  have fF : FiniteDimensional ℚ (kp K) := hu.fd_le hK.1.le
  let D : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P}
  obtain ⟨T, -, hT, hTD, hcov⟩ := hFl.2.2.1 D (kp K) B ∅ fF (fun P h => h)
    ⟨fun P h => absurd h (Finset.notMem_empty _), fun P h => absurd h (Finset.notMem_empty _)⟩
    (fun P h => absurd h (Finset.notMem_empty _))
  obtain ⟨K', hT', hK', -, -, hsp⟩ := hFl.1 K (kp K) T (fun _ => K) hK fF
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ hT
    (fun P _ => ⟨fK, fun g hg h hh => hu.gal_normal hK hg.2 hh.2⟩)
  refine ⟨K', hT', hK', fun P hP hB => ?_⟩
  have := hcov P ⟨hP, hB⟩
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
  obtain ⟨P₀, h₀, g, hg, rfl⟩ := this
  refine ⟨(hsp P₀ h₀ g hg).1, fun x hx => ?_⟩
  have hy : g⁻¹ * x * g ∈ loc K P₀ ⊓ Gal K := by
    have hxK := hx.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (g⁻¹ * x * g) • P₀ = P₀
      have d : x • (g • P₀) = g • P₀ := hx.1
      rw [mul_smul, mul_smul, d, ← mul_smul, inv_mul_cancel, one_smul]
    · simpa using hu.gal_normal hK (inv_mem hg) hxK
    · simpa using hu.gal_normal hK (inv_mem hg) hxK
  have := ((hsp P₀ h₀ g hg).2 _).2 hy
  simp only [mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc g, mul_inv_cancel, one_mul] at this
  exact this.2

theorem tameChar_extend_of_le_gal {e : ℕ} {θ : G → ℂˣ} {P : Ideal Zb} (h : K ≤ K') (s : loc K P ≤ Gal K') (t : Tm K P e θ) : Tm K' P e θ := by
  have : Ine P ⊓ Gal K' = Ine P ⊓ Gal K := le_antisymm (inf_le_inf_left _ (Gal_anti h))
    fun x hx => ⟨hx.1, s ⟨Ine_le_Dec P hx.1, hx.2⟩⟩
  unfold Tm
  rw [this]
  exact t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galoisConjUnramifiedTwist_indep_place {π : Cusp K (Fin n)} {P : Ideal Zb} {hP : P.IsMaximal} {m t : ℕ} :
    BaseChangeAndInduction.GaloisConjUnramifiedTwist (x := pt K P hP) (clP π P hP) m t ↔ BaseChangeAndInduction.GaloisConjUnramifiedTwist (x := ptV K (pt K P hP).v) (localComponentClass π (pt K P hP).v) m t := by
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun s hs => let ⟨z, e⟩ := a s hs; ⟨z, by rw [← kb.nu_eq]; exact e⟩, b⟩
  · rintro ⟨a, b⟩
    exact ⟨fun s hs => let ⟨z, e⟩ := a s hs; ⟨z, by rw [kb.nu_eq]; exact e⟩, b⟩

theorem localComponentClass_baseChange (S : Hy) (hFl : PolarisedDeformation.K.Fl) (t : FieldTower₃ K K') (h : K ≤ K') {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (hn : 0 < n)
    (u : π.Unitary) (u' : π'.Unitary) (b : WBC h {cf π hn} {cf π' hn}) {P : Ideal Zb} (hP : P.IsMaximal) (s : loc K P ≤ Gal K')
    (c : Cu (localComponentClass π (pt K P hP).v)) (c' : Cu (localComponentClass π' (pt K' P hP).v)) :
    ∃ e : (ptV K (pt K P hP).v).K ≃+* (ptV K' (pt K' P hP).v).K, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧
      localComponentClass π' (pt K' P hP).v = BaseChangeAndInduction.pull e.symm.toRingHom (localComponentClass π (pt K P hP).v) := by
  obtain ⟨e, tp, H⟩ := supI_eq_map_pull_of_split_tower S hFl t h P hP s
  have := H _ _ (unitary_singleton_of_unitary₃ hn u) (unitary_singleton_of_unitary₃ hn u') b
  rw [support_singleton_of_supercuspidal hn c, support_singleton_of_supercuspidal hn c', Multiset.map_singleton] at this
  exact ⟨e, tp, Multiset.singleton_inj.1 this⟩

variable {m t : ℕ} {θ : G → ℂˣ} {P : Ideal Zb}

set_option backward.isDefEq.respectTransparency false in
theorem galoisConjUnramifiedTwist_of_depthZeroType₂ (b3l : BaseChangeAndInduction.B3l) (b3ab : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) (seed : Seed) (hFl : PolarisedDeformation.K.Fl) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo)
    (bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (S : Hy) [IsCMField K] {π : Cusp K (Fin m)} (hP : P.IsMaximal) (hm : m.Prime) (m2 : m ≠ 2)
    (hK : Fd K) (u : π.Unitary) (hs : Spl K P) (hd : Dec P ≤ Gal K) (ht : t.Prime) (t1 : m + 1 < t)
    (q1 : m + 1 < GaloisComparison.qq K P) (hy : IsDepthZeroSupercuspidalType π P t θ) : BaseChangeAndInduction.GaloisConjUnramifiedTwist (clP π P hP) m t := by
  have fk : FiniteDimensional ℚ K := inferInstance
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨p, pp, pP⟩ := @exists_prime_under P hP
  obtain ⟨P', p', hP', pp', pP', pB, hsp, ⟨s', θ', sp, -, tm', co', or'⟩, -⟩ :=
    mm2.place_ex hc K fk hm hm {p} (by simpa using pp)
  have far : Far P P' := fun r hr a b => by
    have e := prime_unique hP.ne_top hr pp a pP
    have e' := prime_unique hP'.ne_top hr pp' b pP'
    exact pB (Finset.mem_singleton.2 (e'.symm.trans e))
  have far' : Far P' P := fun r hr a b => far r hr b a
  have ne : P ≠ P' := by
    rintro rfl
    exact far p pp pP pP
  have reps : GreenbergWilesCohomology.Reps (kp K) {P, P'} := ⟨by simp [hP, hP'], fun Q hQ Q' hQ' hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ hQ'
    rcases hQ with rfl | rfl <;> rcases hQ' with rfl | rfl
    · rfl
    · exact absurd hq (not_same hP far)
    · exact absurd hq (not_same hP' far')
    · rfl⟩
  obtain ⟨ss, i0, i1⟩ : ∃ ss : Ideal Zb → ℕ, ss P = t ∧ ss P' = s' :=
    ⟨fun Q => if Q = P then t else s', if_pos rfl, if_neg ne.symm⟩
  obtain ⟨θs, j0, j1⟩ : ∃ θs : Ideal Zb → G → ℂˣ, θs P = θ ∧ θs P' = θ' :=
    ⟨fun Q => if Q = P then θ else θ', if_pos rfl, if_neg ne.symm⟩
  obtain ⟨π₀, w0, ty, -⟩ := seed m K {P, P'} ss θs hm m2 hK reps ⟨P, by simp⟩ fun Q hQ => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · rw [i0, j0]; exact ⟨hd, ht, hy.1, hy.2.1, hy.2.2.1⟩
    · rw [i1, j1]; exact ⟨(hsp _ hP' pP').1, sp, tm', co', or'⟩
  have y0 := (ty P (by simp)).1
  have y1 := (ty P' (by simp)).1
  rw [i0, j0] at y0
  rw [i1, j1] at y1
  have u₀ : π₀.Unitary := w0.1.1
  have hn : 0 < m := hm.pos
  have ab := b3ab m K π₀ P t θ hm hK u₀ y0
  have sc0 : IsSupercuspidalAt₂ π₀ P := ab.1
  have sc1 : IsSupercuspidalAt₂ π₀ P' := (b3ab m K π₀ P' s' θ' hm hK u₀ y1).1
  have ut : IsUnramifiedTwistAt π π₀ P := (ab.2 π u).1 hy
  have L₀ := lo m K π₀ P hn hK u₀
  obtain ⟨B, hB⟩ := L₀.2.2.1
  obtain ⟨K₁, tw, f1, hS⟩ := tow hFl hK (insert p (insert p' B))
  have := da.nf f1
  obtain ⟨_, -⟩ := fd_cm K₁ f1
  have hle : K ≤ K₁ := (ke.fieldTower_isUnramifiedCMField_and_le tw hK).2
  have badP : ¬ Off (insert p (insert p' B)) P := fun o => o p (by simp) pp pP
  have badP' : ¬ Off (insert p (insert p' B)) P' := fun o => o p' (by simp) pp' pP'
  obtain ⟨sP, lP⟩ := hS P hP badP
  obtain ⟨sP', lP'⟩ := hS P' hP' badP'
  obtain ⟨π₁, u₁, b₁⟩ := bc m K K₁ π₀ P hn hK tw u₀ sc0 lP
  obtain ⟨fd₁, cs, -, -, -, ap, H⟩ := up m K K₁ π₀ π₁ hK tw u₀ u₁ b₁
  have L₁ := lo m K₁ π₁ P hn f1 u₁
  have odd : Odd m := hm.odd_of_ne_two m2
  have w1 := (L₀.1.1 w0)
  have rg : Rg π₁ := ⟨odd, hm.one_lt, f1, cs w1.1, L₁.2.1 1 one_pos odd ((ap 1).1 w1.2), fun Q hQ => by
    by_cases o : Off (insert p (insert p' B)) Q
    · exact .inr ((H Q).2.1 (hB Q hQ fun r hr => o r (by simp [hr])))
    · exact .inl (hS Q hQ o).1⟩
  have qe : GaloisComparison.qq K₁ P = GaloisComparison.qq K P := mh1.residueCard_eq_of_split₂ hle hP lP
  have ty1 : IsDepthZeroSupercuspidalType π₁ P t θ := (((H P).2.2.2.2.2.2.2.1 t θ y0).1 (tameChar_extend_of_le_gal hle lP y0.1) (by rw [qe]; exact y0.2.2.1))
  have sc1' : IsSupercuspidalAt₂ π₁ P' := ((H P').2.2.2.2.2.2.2.2 lP').2.1 sc1
  have sc0' : IsSupercuspidalAt₂ π₁ P := ((H P).2.2.2.2.2.2.2.2 lP).2.1 sc0
  have top : BaseChangeAndInduction.GaloisConjUnramifiedTwist (clP π₁ P hP) m t := b3l m K₁ π₁ P P' hP t θ hm rg sP
    (fun x hx => lP ⟨hx, hd hx⟩) ht t1 (by rw [qe]; exact q1) ty1 sP' sc1' (not_same hP far)
  obtain ⟨hle', hn', b₂⟩ := b₁
  obtain ⟨_, c0⟩ := sc0
  obtain ⟨_, c1⟩ := sc0'
  obtain ⟨e, tp, ce⟩ := localComponentClass_baseChange S hFl tw hle' hn' u₀ u₁ b₂ hP lP c0 c1
  have dm0 : 0 < dm (localComponentClass π₀ (pt K P hP).v) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn
  have dm1 : 0 < dm (localComponentClass π₁ (pt K₁ P hP).v) := by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent]; exact hn
  have mid : BaseChangeAndInduction.GaloisConjUnramifiedTwist (localComponentClass π₀ (pt K P hP).v) m t := by
    have := galoisConjUnramifiedTwist_pull tp (galoisConjUnramifiedTwist_indep_place.1 top) dm1
    rwa [ce, BaseChangeAndInduction.pull_symm'] at this
  obtain ⟨_, z, ez⟩ := ut
  refine galoisConjUnramifiedTwist_indep_place.2 ?_
  have : localComponentClass π (pt K P hP).v = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (localComponentClass π₀ (pt K P hP).v) := by
    rw [← kb.nu_eq]; exact ez
  rw [this]
  exact galoisConjUnramifiedTwist_tw_nu mid dm0 z
end BaseChangeAndInduction.ConjugateUnramifiedTwist
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Pointwise WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial DefiniteUnitaryGroup
open WeilDeligneTheory (Mat Irred ptV)
open AutomorphicComparison (Rp)
open PolarisedDeformation
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl Cu cl_eq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ConjugateUnramifiedTwist
section ne
variable {n : ℕ} {E : Fld} [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) (L : LocDiv n B w)
variable {d : ℕ}
include N L
theorem valuation_uniformizer_zpow₂ (k : ℤ) : dv n (L.P ^ k) = k := by
  cases k with
  | ofNat j => simpa using reducedNormOrder_uniformiser_pow N L j
  | negSucc j =>
    rw [zpow_negSucc, reducedNormOrder_inv N, reducedNormOrder_uniformiser_pow N L, Int.negSucc_eq]
    push_cast
    ring
theorem ne_one (hn : 1 < n) {r : (LocalAlgebraAt B w)ˣ →* Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (hnc : ¬ SimpleTraceFormula.IsReducedNormCharacter w n fun g => (r g).trace)
    {η : L.κ →* ℂ} {y : Fin d → ℂ} (y0 : y ≠ 0)
    (hy : ∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O), (g : LocalAlgebraAt B w) = x → L.red x ≠ 0 → r g *ᵥ y = η (L.red x) • y) :
    ∃ u, u ≠ 0 ∧ η u ≠ 1 := by
  by_contra H
  push Not at H
  have fix : ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → r g *ᵥ y = y := fun g h0 => by
    rw [hy g ⟨g, BaseChangeAndInduction.SelfTwistMultiplicities.unit_mem N L h0⟩ rfl (BaseChangeAndInduction.SelfTwistMultiplicities.red_unit N L h0), H _ (BaseChangeAndInduction.SelfTwistMultiplicities.red_unit N L h0), one_smul]
  let V : Submodule ℂ (Fin d → ℂ) :=
    { carrier := {v | ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → r g *ᵥ v = v}
      zero_mem' := fun g _ => Matrix.mulVec_zero _
      add_mem' := fun {a b} ha hb g h => by rw [Matrix.mulVec_add, ha g h, hb g h]
      smul_mem' := fun c v hv g h => by rw [Matrix.mulVec_smul, hv g h] }
  have stab : ∀ (h : (LocalAlgebraAt B w)ˣ), ∀ v ∈ V, r h *ᵥ v ∈ V := fun h v hv g h0 => by
    have e : g * h = h * (h⁻¹ * g * h) := by group
    have k : dv n (h⁻¹ * g * h) = 0 := by rw [reducedNormOrder_mul N, reducedNormOrder_mul N, reducedNormOrder_inv N, h0]; ring
    rw [Matrix.mulVec_mulVec, ← map_mul, e, map_mul, ← Matrix.mulVec_mulVec, hv _ k]
  have top : V = ⊤ := (hr.2.2 V stab).resolve_left fun e => y0 ((Submodule.eq_bot_iff _).1 e y fix)
  have triv : ∀ g : (LocalAlgebraAt B w)ˣ, dv n g = 0 → r g = 1 := fun g h0 => Matrix.toLin'.injective (LinearMap.ext fun v => by
    have hv : v ∈ V := top ▸ Submodule.mem_top
    simpa using hv g h0)
  have red : ∀ g, r g = r (L.P ^ dv n g) := fun g => by
    have k : dv n (g * (L.P ^ dv n g)⁻¹) = 0 := by rw [reducedNormOrder_mul N, reducedNormOrder_inv N, valuation_uniformizer_zpow₂ N L]; ring
    calc r g = r (g * (L.P ^ dv n g)⁻¹) * r (L.P ^ dv n g) := by rw [← map_mul, inv_mul_cancel_right]
      _ = _ := by rw [triv _ k, one_mul]
  have comm : ∀ a b, Commute (r a) (r b) := fun a b => by
    rw [red a, red b]
    show _ * _ = _ * _
    rw [← map_mul, ← map_mul, ← zpow_add, ← zpow_add, add_comm]
  have d1 : d = 1 := by
    have := hr.2.1
    by_contra c
    exact BaseChangeAndInduction.T.not_comm r hr.2 (by omega) comm
  subst d1
  let ρ : (LocalAlgebraAt B w)ˣ →* ℂ :=
    { toFun := fun g => r g 0 0
      map_one' := by simp
      map_mul' := fun a b => by simp [Matrix.mul_apply] }
  have c0 : ρ L.P ≠ 0 := fun h => by
    have := map_mul ρ L.P L.P⁻¹
    simp [h] at this
  obtain ⟨z, hz⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (ptV E w) c0
  refine hnc ⟨BaseChangeAndInduction.nu (ptV E w) z, BaseChangeAndInduction.nu_cont z, fun g a e => ?_⟩
  have od : dv n g = WeilDeligneTheory.E.F.od a := reducedNormOrder_eq_of_valuation N (by
    have := WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ (v := w) a
    rw [← e]; exact this)
  have e1 : ρ g = ρ (L.P ^ dv n g) := congrArg (· 0 0) (red g)
  show (r g).trace = ((BaseChangeAndInduction.nu (ptV E w) z a : ℂˣ) : ℂ)
  rw [Matrix.trace_fin_one, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, hz, ← od]
  show ρ g = _
  rw [e1, map_zpow]
end ne

def IsLevelZeroNontrivialCharacter {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal) (t : ℕ) : Prop :=
  ∀ (B : Type) [DivisionRing B] [Algebra K B] [StarRing B] [StarModule K B] [FiniteDimensional K B] (C : AdConj K)
    (S : Finset (Pl K)), DefiniteUnitaryGroup.Datum B m C S → ∀ w : Pl K, w = (pt K P hP).v → w ∈ S → ∀ L : DefiniteUnitaryGroup.LocDiv m B w,
    ∃ η : L.κ →* ℂ, (∀ u ≠ 0, η u ^ t = 1) ∧ (∃ u, u ≠ 0 ∧ η u ≠ 1) ∧
      ∀ π' : Cusp K (Fin m), IsUnramifiedTwistAt π' π P → ∀ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ),
      SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r → SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (π'.loc w) → ∃ y ≠ 0, ∀ (g : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) (x : L.O),
        (g : DefiniteUnitaryGroup.LocalAlgebraAt B w) = x → L.red x ≠ 0 → r g *ᵥ y = η (L.red x) • y

theorem IsLevelZeroNontrivialCharacter.levelZero_of_nontrivialCharacter {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {π : Cusp K (Fin m)} {P : Ideal Zb} {hP : P.IsMaximal}
    {t : ℕ} (h : IsLevelZeroNontrivialCharacter π P hP t) : BaseChangeAndInduction.JacquetLanglandsLevelZero π P hP t := fun B _ _ _ _ _ C S D w e m L =>
  let ⟨η, a, _, b⟩ := h B C S D w e m L; ⟨η, a, b⟩

variable {m t : ℕ} {K : Fld} [NumberField K] [IsCMField K] {π : Cusp K (Fin m)} {P : Ideal Zb}
theorem iso_of_cl {x : WeilDeligneTheory.Pt} {ρ ρ' : Rp (AutomorphicComparison.GLv (Fin m) x.v)} (e : cl ρ = cl ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨f, hf⟩ := cl_eq.1 e
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso f _)) hf

theorem levelZeroNontrivial_of_galoisConjUnramifiedTwist (hJ : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (hDv : SimpleTraceFormula.DivisionAlgebraUnitsProperties) (hP : P.IsMaximal) (hm : m.Prime) (m2 : m ≠ 2) (hd : Dec P ≤ Gal K)
    (ht : t.Prime) (t1 : m + 1 < t) (q1 : m + 1 < GaloisComparison.qq K P) (co : t.Coprime (GaloisComparison.qq K P)) (cu : Cu (clP π P hP))
    (h : BaseChangeAndInduction.GaloisConjUnramifiedTwist (clP π P hP) m t) : IsLevelZeroNontrivialCharacter π P hP t := by
  intro B _ _ _ _ _ C S dat w₀ hw hS L
  subst hw
  let w : Pl K := (pt K P hP).v
  have qe : Ideal.absNorm w.asIdeal = GaloisComparison.qq K P := (BaseChangeAndInduction.q_pt (pt K P hP)).symm
  obtain ⟨p, pp, pP⟩ := @exists_prime_under P hP
  have qp : GaloisComparison.qq K P = p := (haveI : NumberField (⊥ : Fld) := ⟨⟩; mh1.residueCard_eq_of_split₂ bot_le hP fun g hg => hd hg.1).trans (AutomorphyLiftingStatement.card_bot pp hP pP)
  have := dat.central
  have : IsModuleTopology (AdelicSymplecticBasics.Fv K w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
  have cw := SimpleTraceFormula.DivisionAlgebraAdeles.cen_w (B := B) w
  have fw := SimpleTraceFormula.DivisionAlgebraAdeles.fin_w (B := B) w dat.dim
  have hdiv := dat.div _ hS
  have N := DefiniteUnitaryGroup.reducedNormStatement_holds m K B hm.pos dat.central dat.dim
  have DV := hDv K w m (DefiniteUnitaryGroup.LocalAlgebraAt B w) hm.pos hdiv cw fw
  have hex := DV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ind : BaseChangeAndInduction.SelfTwistMultiplicities.EllipticCharactersLinearIndependent m B w := DV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hσ : AutomorphicRepresentationsGL.SC (π.loc w) := ⟨hm.pos, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu⟩
  have unit : ∀ (z : ℂ) (u : (DefiniteUnitaryGroup.Ew K w)ˣ), Valued.v (u : DefiniteUnitaryGroup.Ew K w) = 1 →
      BaseChangeAndInduction.nu (pt K P hP) z u = 1 := fun z u hu => WeilDeligneTheory.E.normQuasicharacter_eq_one_of_valued_eq_one z hu
  have JL : ∀ σ' : Rp (AutomorphicComparison.GLv (Fin m) w), AutomorphicRepresentationsGL.SC σ' → ∃ (d : ℕ) (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r ∧
      SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ' ∧ ∀ (d' : ℕ) (r' : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d' ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r' →
        SimpleTraceFormula.JLs (v := w) (fun g => (r' g).trace) σ' → ∀ g, (r' g).trace = (r g).trace := fun σ' s' => by
    obtain ⟨d, r, a, b, -, -, c⟩ := hJ K _ m (DefiniteUnitaryGroup.LocalAlgebraAt B w) hm.pos hdiv cw fw σ' s'
    exact ⟨d, r, a, b, c⟩
  have Hc : ∀ s : ℂ ≃+* ℂ, (∀ z : ℂ, z ^ t = 1 → s z = z) → ∃ (σ' : Rp (AutomorphicComparison.GLv (Fin m) w))
      (χ : (DefiniteUnitaryGroup.Ew K w)ˣ →* ℂˣ), SymplecticTransfer.Smooth σ'.π ∧ IsConjugateRep s (π.loc w) σ' ∧ Continuous χ ∧
      (∀ u : (DefiniteUnitaryGroup.Ew K w)ˣ, Valued.v (u : DefiniteUnitaryGroup.Ew K w) = 1 → χ u = 1) ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.twC (π.loc w) (χ.comp Matrix.GeneralLinearGroup.det)) σ' := fun s hs => by
    obtain ⟨z, e⟩ := h.1 s hs
    have e2 : cl (x := pt K P hP) (AutomorphicRepresentationsGL.twC (π.loc w) ((BaseChangeAndInduction.nu (pt K P hP) z).comp Matrix.GeneralLinearGroup.det)) =
        cl (x := pt K P hP) (DefiniteUnitaryGroup.cjR s (π.loc w)) := by
      rw [← conjClass_class (DefiniteUnitaryGroup.isConjugateRep_conjugate s _), ← BaseChangeAndInduction.tw_cl]
      exact e.symm
    exact ⟨DefiniteUnitaryGroup.cjR s _, BaseChangeAndInduction.nu (pt K P hP) z, (DefiniteUnitaryGroup.good_aut (DefiniteUnitaryGroup.isConjugateRep_conjugate s _) hσ.2.1).1, DefiniteUnitaryGroup.isConjugateRep_conjugate s _, BaseChangeAndInduction.nu_cont z,
      unit z, iso_of_cl e2⟩
  have hω := BaseChangeAndInduction.cc_spec (x := pt K P hP) hσ.2.1
  obtain ⟨η, h1, h2⟩ := BaseChangeAndInduction.SelfTwistMultiplicities.levelZero_of_jacquetLanglands N L ind hex hm m2 (qe ▸ qp ▸ pp) ht (qe ▸ co) t1 (qe ▸ q1) dat.dim hdiv JL hσ Hc hω h.2
  refine ⟨η, h1, ?_, fun π' ut d r ir J => ?_⟩
  · obtain ⟨d, r, a, b, nc, -, -⟩ := hJ K _ m (DefiniteUnitaryGroup.LocalAlgebraAt B w) hm.pos hdiv cw fw _ hσ
    obtain ⟨y, y0, hy⟩ := h2 1 continuous_const (fun _ _ => rfl) (π.loc w) ⟨LinearEquiv.refl ℂ _, fun g y => by simp [AutomorphicRepresentationsGL.twC]⟩ hσ d r a b
    exact ne_one N L hm.one_lt a (nc hm.one_lt) y0 hy
  · obtain ⟨_, z, ez⟩ := ut
    have e2 : cl (x := pt K P hP) (AutomorphicRepresentationsGL.twC (π.loc w) ((BaseChangeAndInduction.nu (pt K P hP) z).comp Matrix.GeneralLinearGroup.det)) =
        cl (x := pt K P hP) (π'.loc w) := by
      rw [← BaseChangeAndInduction.tw_cl]
      exact ez.symm
    have c' : Cu (clP π' P hP) := by rw [ez]; exact cu.tw (BaseChangeAndInduction.nu_cont z)
    exact h2 _ (BaseChangeAndInduction.nu_cont z) (unit z) _ (iso_of_cl e2) ⟨hm.pos, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π' _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc c'⟩ d r ir J
end BaseChangeAndInduction.ConjugateUnramifiedTwist
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation
noncomputable section
namespace BaseChangeAndInduction
open ConjugateUnramifiedTwist
def TameTypeNontrivialCharacter : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal)
  (t : ℕ) (θ : G → ℂˣ), m.Prime → m ≠ 2 → Fd K → π.Unitary → Spl K P → Dec P ≤ Gal K → t.Prime → m + 1 < t →
  m + 1 < GaloisComparison.qq K P → IsDepthZeroSupercuspidalType π P t θ → IsLevelZeroNontrivialCharacter π P hP t
theorem galoisConjUnramifiedTwist_of_depthZeroType (b3l : B3l) (b3ab : DepthZeroTypeSupercuspidal) (seed : Seed) (fl : PolarisedDeformation.K.Fl) (up : PolarisedDeformation.K.Up) (lo : PolarisedDeformation.K.Lo) (bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit)
    (smo : UnitaryIsobaricStrongMultiplicityOne) (wops : WeakLiftFormalProperties) (locN : WeakLiftNonSplitProperties) (bcw : BCw) (locS : WeakLiftSplitExactness) (m : ℕ) (K : Fld) [NumberField K] [IsCMField K]
    (π : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal) (t : ℕ) (θ : G → ℂˣ) (hm : m.Prime) (m2 : m ≠ 2) (hK : Fd K)
    (u : π.Unitary) (hs : Spl K P) (hd : Dec P ≤ Gal K) (ht : t.Prime) (t1 : m + 1 < t) (q1 : m + 1 < GaloisComparison.qq K P)
    (hy : IsDepthZeroSupercuspidalType π P t θ) : GaloisConjUnramifiedTwist (clP π P hP) m t :=
  galoisConjUnramifiedTwist_of_depthZeroType₂ b3l b3ab seed fl up lo bc ⟨smo, wops, locN, bcw, locS⟩ hP hm m2 hK u hs hd ht t1 q1 hy
theorem tameTypeNontrivialCharacter_holds (b3l : B3l) (b3ab : DepthZeroTypeSupercuspidal) (seed : Seed) (jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (dv : SimpleTraceFormula.DivisionAlgebraUnitsProperties) (fl : PolarisedDeformation.K.Fl) (up : PolarisedDeformation.K.Up)
    (lo : PolarisedDeformation.K.Lo) (bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (smo : UnitaryIsobaricStrongMultiplicityOne) (wops : WeakLiftFormalProperties) (locN : WeakLiftNonSplitProperties) (bcw : BCw) (locS : WeakLiftSplitExactness) : TameTypeNontrivialCharacter :=
  fun m K _ _ π P hP t θ hm m2 hK u hs hd ht t1 q1 hy => by
    obtain ⟨_, cu⟩ := (b3ab m K π P t θ hm hK u hy).1
    exact levelZeroNontrivial_of_galoisConjUnramifiedTwist jl dv hP hm m2 hd ht t1 q1 hy.2.1 cu
      (galoisConjUnramifiedTwist_of_depthZeroType b3l b3ab seed fl up lo bc smo wops locN bcw locS m K π P hP t θ hm m2 hK u hs hd ht t1 q1 hy)
theorem b3c (b3l : B3l) (b3ab : DepthZeroTypeSupercuspidal) (seed : Seed) (jl : SimpleTraceFormula.LocalJacquetLanglandsTransfer) (dv : SimpleTraceFormula.DivisionAlgebraUnitsProperties) (fl : PolarisedDeformation.K.Fl) (up : PolarisedDeformation.K.Up)
    (lo : PolarisedDeformation.K.Lo) (bc : PolarisedDeformation.K.BaseChangeSupercuspidalSplit) (smo : UnitaryIsobaricStrongMultiplicityOne) (wops : WeakLiftFormalProperties) (locN : WeakLiftNonSplitProperties) (bcw : BCw) (locS : WeakLiftSplitExactness) : B3c :=
  fun m K _ _ π P hP t θ hm m2 hK u hs hd ht t1 q1 hy =>
    (tameTypeNontrivialCharacter_holds b3l b3ab seed jl dv fl up lo bc smo wops locN bcw locS m K π P hP t θ hm m2 hK u hs hd ht t1 q1 hy).levelZero_of_nontrivialCharacter
end BaseChangeAndInduction
end
end
