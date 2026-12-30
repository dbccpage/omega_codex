import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.ActionOnRoots

namespace AbsoluteGrothendieck.PuncturedLineInertia.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem in_nu : Nu_Cut p := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨_, fun k => ⟨algClosureRootOfUnity_prim p k, algClosureRootOfUnity_succ p k⟩⟩, fun d => ⟨exists_place_over_point_of_line p d,
    fun O O' h h' => valuationSubring_conj_of_isGalois O O' (ratFunc_mem_iff_of_same_point p h h'), fun ε O hε hO => ?_⟩⟩
  let C : ℕ → Set (RatFuncAbsGaloisGroup p) := fun k => {γ | stabilisesValuationRing O γ} ∩
    ⋂ r : {r : RatFuncAlgClosure p // r ^ p ^ k = un p d}, {γ : RatFuncAbsGaloisGroup p | γ r.1 = cst p (ε k) * r.1}
  have hcl : ∀ k, IsClosed (C k) := fun k => (isClosed_stabilisesValuationRing O).inter (isClosed_iInter fun r =>
    isClosed_setOf_algEquiv_apply (F := RatFunc (Qb p)) r.1 fun w => w = cst p (ε k) * r.1)
  have hsub : ∀ k, C (k + 1) ⊆ C k := by
    rintro k γ ⟨h1, h2⟩
    refine ⟨h1, Set.mem_iInter.2 fun r => ?_⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r.1 hp.pos
    have h3 : γ s = cst p (ε (k + 1)) * s :=
      Set.mem_iInter.1 h2 ⟨s, by rw [pow_succ', pow_mul, hs, r.2]⟩
    show γ r.1 = _
    rw [← hs, map_pow, h3, mul_pow, ← in_cst_pow, (hε k).2]
  have hne : ∀ k, (C k).Nonempty := by
    intro k
    have hn : 0 < p ^ k := pow_pos hp.pos k
    haveI : NeZero (p ^ k) := ⟨hn.ne'⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (un p d) hn
    obtain ⟨ν, ζ, h1, h2, h3, -⟩ := in_cyc p hO ⊤ isOpen_univ hn hr
    obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one (hε k).1.pow_eq_one
    refine ⟨ν ^ i, (valuationRingStabiliser O).pow_mem h1 i, Set.mem_iInter.2 fun s => ?_⟩
    obtain ⟨a, -, ha⟩ := in_root p hn hr s.2
    show (ν ^ i) s.1 = _
    rw [ha, map_mul, galois_fixes_const₂, in_act_pow p h3, hi, mul_left_comm]
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hsub hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hγ
  exact ⟨γ, hO, (hγ 0).1, fun k r hr => Set.mem_iInter.1 (hγ k).2 ⟨r, hr⟩⟩

theorem in_pow : Pow_Cut p := by
  intro ε O d γ δ k m r P _ _ φ hε hγ hδ hP hφ hr hδr
  have hp : p.Prime := Fact.out
  have hn : 0 < p ^ k := pow_pos hp.pos k
  have hr0 := in_ne p hn hr
  obtain ⟨ν, ζ, -, h2, -, h4⟩ := in_cyc p hγ.1 φ.ker (hφ.isOpen_fiber 1) hn hr
  obtain ⟨a, ha1, ha2⟩ := h4 δ hδ
  obtain ⟨b, hb1, hb2⟩ := h4 γ hγ.2.1
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at ha1 hb1
  rw [hγ.2.2 k r hr] at hb2
  rw [hδr, ← in_cst_pow, in_cst_inj p hr0 hb2, ← pow_mul] at ha2
  have h5 := in_cst_inj p hr0 ha2
  have h6 : b * m ≡ a [MOD p ^ k] := by
    rw [h2.eq_orderOf]
    exact ((isOfFinOrder_iff_pow_eq_one.2 ⟨_, hn, h2.pow_eq_one⟩).pow_eq_pow_iff_modEq).1 h5
  rw [ha1, hb1, ← pow_mul, pow_eq_pow_iff_modEq]
  exact (h6.of_dvd ((orderOf_dvd_natCard _).trans hP)).symm

end
end AbsoluteGrothendieck.PuncturedLineInertia.In
