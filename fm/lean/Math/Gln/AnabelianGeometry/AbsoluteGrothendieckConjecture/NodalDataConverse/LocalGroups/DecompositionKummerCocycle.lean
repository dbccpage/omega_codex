import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.CuspUnitPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.MaximalProcyclicSubgroups

namespace AbsoluteGrothendieck.NodalDataConverse.Lc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

def lc_Dec (pr : B →* Γ) (y : pr.ker) (h : ℤ_[p]ˣ) (K : Subgroup B) (κ : B → ℤ_[p]) : Prop :=
  IsClosed (K : Set B) ∧ ContinuousOn κ K ∧ (∀ e ∈ K, ∀ e' ∈ K, κ (e * e') = κ e + chG p (pr e) * κ e') ∧
  (∀ σ : Γ, ∃ e ∈ K, pr e = σ) ∧ (∀ d : pr.ker, (d : B) ∈ K ↔ d ∈ Cyc y) ∧
  ∀ (a : ℤ_[p]) (w : pr.ker), IsPadicPower₄ p y a w → h * κ w = a

theorem isClosed_valuationSubring_stabilizer {L : Type} [Field L] (Φ : B →* RingAut L) (ho : ∀ z : L, IsOpen {e : B | Φ e z = z})
    (O : ValuationSubring L) : IsClosed {e : B | ∀ z : L, z ∈ O ↔ Φ e z ∈ O} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun z => ?_
  have hl : IsLocallyConstant fun e : B => Φ e z := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun x => e⁻¹ * x) ⁻¹' {x | Φ x z = z},
      (ho z).preimage (continuous_const.mul continuous_id), ?_, fun x hx => ?_⟩
    · show Φ (e⁻¹ * e) z = z
      rw [inv_mul_cancel, map_one]; rfl
    · have hx' : Φ (e⁻¹ * x) z = z := hx
      conv_rhs => rw [← hx']
      conv_lhs => rw [← mul_inv_cancel_left e x, map_mul]
      rfl
  exact ⟨hl {w | z ∈ O ↔ w ∈ O}ᶜ⟩

variable [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

theorem lc_side (hK : KummerCocycleProperties p) (hp : p ≠ 2) {J : Type} {pr : B →* Γ} {C : Cv p pr.ker B J} {ε : ℕ → Qb p}
    {y : J → pr.ker} {h : ℤ_[p]ˣ} {g m : ℕ} {α β : Fin g → pr.ker} {ev : Fin m ≃ J} (c : J) {s : C.M}
    (hε : CurveSurfaceGroup.Eps p ε) (hL : IsProPMarkedCurveGroup pr C ε y h α β ev) (hs : C.Par c s) :
    ∃ (O : ValuationSubring (Fx C.π)) (κ : B → ℤ_[p]) (K : Subgroup B), C.IsPlaceWithCyclicStabiliser pr.ker.subtype c (y c) O ∧
      C.Kap ε O s κ ∧ lc_Dec pr (y c) h K κ := by
  obtain ⟨hI, ⟨-, hc, hsu, hP, hM, hME, -⟩, -⟩ := hL
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_const).isCompact
  obtain ⟨j, rfl⟩ := ev.surjective c
  have hmax : MaxCyc (y (ev j)) := CuspGroups₂.grp_cusp_max p hp hP hM j
  obtain ⟨-, ⟨O, hO, -⟩, hA⟩ := hK pr.ker B J C ε pr.ker.subtype (Γ.subtype.comp pr) y h g (ev j) hI hε
    (by ext e; simp) hmax fun d hd => (ProPTreeDecomposition.DoubleActionExtension.maximalProcyclicMalnormal_holds₂ p pr.ker g m α β _ hP hM).2.1 _ d _ hmax hmax.1
      (CuspGroups₂.grp_self _) (hd ▸ CuspGroups₂.grp_self _)
  obtain ⟨hN, hA⟩ := hA O hO
  obtain ⟨⟨κ, hκ⟩, hA⟩ := hA s hs
  obtain ⟨a1, a2, a3, -⟩ := hA κ hκ
  have hset : ((Subgroup.normalizer ((Cyc (y (ev j))).map pr.ker.subtype : Set B) : Subgroup B) : Set B) =
      {e : B | C.KeepsValuationSubring O e} := Set.ext fun e => (hN e).symm
  refine ⟨O, κ, Subgroup.normalizer ((Cyc (y (ev j))).map pr.ker.subtype : Set B), hO, hκ, ?_, ?_,
    fun e he e' he' => a2 e e' ((hN e).2 he) ((hN e').2 he'), fun σ => ?_, fun d => (hN d).symm.trans (hO.2 d), a3⟩
  · rw [hset]
    exact isClosed_valuationSubring_stabilizer C.Φ hI.2.2.2.2.2.2.1 O
  · rwa [hset]
  · obtain ⟨e, rfl⟩ := hsu σ
    obtain ⟨U, hU, hU1, hUe⟩ := hME j
    obtain ⟨t, ht⟩ := hUe e
    refine ⟨(t : B)⁻¹ * e, ?_, by rw [map_mul, map_inv, MonoidHom.mem_ker.1 t.2, inv_one, one_mul]⟩
    let φ := MulAut.conjNormal (H := pr.ker) ((t : B)⁻¹ * e)
    have h1 : φ (y (ev j)) = U (Multiplicative.ofAdd ((padicCyclotomicChar (pr e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) := by
      refine Subtype.ext ?_
      show (t : B)⁻¹ * e * (y (ev j) : B) * ((t : B)⁻¹ * e)⁻¹ = _
      have h2 : (t : B)⁻¹ * e * (y (ev j) : B) * ((t : B)⁻¹ * e)⁻¹ = (t : B)⁻¹ * (e * (y (ev j) : B) * e⁻¹) * t := by
        group
      rw [h2, ht]
      push_cast
      group
    have h3 : (Cyc (y (ev j))).map φ.toMonoidHom = Cyc (y (ev j)) := by
      rw [← CuspGroups₂.grp_cyc_map φ.toMonoidHom (lc_conj_cont _)]
      exact cyc_eq_of_padicPower_unit ⟨U, hU, hU1, h1.symm⟩
    have h4 : ∀ d : pr.ker, d ∈ Cyc (y (ev j)) ↔ φ d ∈ Cyc (y (ev j)) := fun d => by
      conv_rhs => rw [← h3]
      exact (Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective).symm
    refine Subgroup.mem_normalizer_iff.2 fun z => ⟨?_, ?_⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨φ d, (h4 d).1 hd, rfl⟩
    · rintro ⟨d, hd, hz⟩
      obtain ⟨d, rfl⟩ := φ.surjective d
      refine ⟨d, (h4 d).2 hd, ?_⟩
      exact mul_left_cancel (mul_right_cancel hz)

end
end AbsoluteGrothendieck.NodalDataConverse.Lc
