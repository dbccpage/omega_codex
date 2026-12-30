import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.LocalGroups.DecompositionKummerCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ MkAll)
open AbsoluteGrothendieck.NodalDataConverse.Lc (isClosed_valuationSubring_stabilizer lc_conj_cont)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]

def isKummerDecompositionGroup (pr : B →* Γ) (y : pr.ker) (h : ProfiniteInt₂ˣ) (K : Subgroup B) (κ : B → ProfiniteInt₂) : Prop :=
  IsClosed (K : Set B) ∧ ContinuousOn κ K ∧ (∀ e ∈ K, ∀ e' ∈ K, κ (e * e') = κ e + chA p (pr e) * κ e') ∧
  (∀ σ : Γ, ∃ e ∈ K, pr e = σ) ∧ (∀ d : pr.ker, (d : B) ∈ K ↔ d ∈ Cyc y) ∧
  ∀ (a : ProfiniteInt₂) (w : pr.ker), PwA y a w → h * κ w = a

variable [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]

theorem exists_conj_cusp_cyclotomic_pow (hχ : CyclotomicCharacterLaws p) {pr : B →* Γ} [CompactSpace pr.ker] {n : ℕ} {x : Fin n → pr.ker} (hM : MkAll p pr x)
    (e : B) (c : Fin n) : ∃ f : pr.ker, PwA (x c) (chF pr e) (f * MulAut.conjNormal e (x c) * f⁻¹) := by
  obtain ⟨f, hf⟩ := hM e c
  refine ⟨f, profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_⟩
  have := N.quotient_finite_of_isOpen ho
  let i : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  have h1 := hf N hN ho (ex (chF pr e) (i * m)) fun ζ hζ => (hχ.1 _ _).2 rfl (i * m) ζ (by
    rw [PNat.mul_coe, pow_mul, show ζ ^ (i : ℕ) = 1 from hζ, one_pow])
  have h2 := N.mul_mem h1 (pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_modEq_of_dvd (chF pr e) (m' := i * m) (Dvd.intro_left _ rfl)))
  rwa [mul_assoc, inv_mul_cancel_left] at h2

theorem exists_kummerDecompositionGroup (hχ : CyclotomicCharacterLaws p) (hK : KummerCocycleProperties p) (hCu : Cusp_Cut p) (hp : p ≠ 2) {J : Type} {pr : B →* Γ} {C : Cv p pr.ker B J} {ε : ℕ+ → Qb p}
    {y : J → pr.ker} {h : ProfiniteInt₂ˣ} {g m : ℕ} {α β : Fin g → pr.ker} {ev : Fin m ≃ J} (c : J) {s : C.M}
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hL : IsProfiniteMarkedCurveGroup pr C ε y h α β ev) (hs : C.Par c s) :
    ∃ (O : ValuationSubring (Fx C.π)) (κ : B → ProfiniteInt₂) (K : Subgroup B), C.IsPlaceWithCyclicStabiliser pr.ker.subtype c (y c) O ∧
      IsKummerCocycleAt C ε O s κ ∧ isKummerDecompositionGroup pr (y c) h K κ := by
  obtain ⟨hI, -, hc, hsu, -, h3g, hM, hME⟩ := hL
  have : CompactSpace pr.ker := isCompact_iff_compactSpace.1 (isClosed_eq hc continuous_const).isCompact
  obtain ⟨j, rfl⟩ := ev.surjective c
  have hcu := hCu hp pr.ker g m α β _ hM h3g
  obtain ⟨-, ⟨O, hO, -⟩, hA⟩ := hK pr.ker B J C ε pr.ker.subtype (Γ.subtype.comp pr) y h g (ev j) hI hε
    (by ext e; simp) (hcu.1 j) fun d hd => (hcu.2 j j d 1 one_pos (by
      rw [pow_one]
      exact (ProPCurveIsomorphisms.PlaceStabilisers.mem_cyc_conj_iff₄ _ _ _).1 (hd.symm ▸ CuspGroups₂.grp_self _))).2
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
    obtain ⟨t, ht⟩ := exists_conj_cusp_cyclotomic_pow hχ hME e j
    refine ⟨(t : B) * e, ?_, by rw [map_mul, MonoidHom.mem_ker.1 t.2, one_mul]⟩
    let φ := MulAut.conjNormal (H := pr.ker) ((t : B) * e)
    have h1 : φ (y (ev j)) = t * MulAut.conjNormal e (y (ev j)) * t⁻¹ := by
      refine Subtype.ext ?_
      show (t : B) * e * (y (ev j) : B) * ((t : B) * e)⁻¹ = t * (e * (y (ev j) : B) * e⁻¹) * (t : B)⁻¹
      group
    have h3 : (Cyc (y (ev j))).map φ.toMonoidHom = Cyc (y (ev j)) := by
      rw [← CuspGroups₂.grp_cyc_map φ.toMonoidHom (lc_conj_cont _)]
      exact procyclic_eq_of_profinitePow_unit (u := Units.mkOfMulEqOne (chA p (pr e : padicAbsGaloisGroup p)) (chA p (pr e : padicAbsGaloisGroup p)⁻¹)
        (by rw [← hχ.2.2.1, mul_inv_cancel, hχ.2.1])) (h1.symm ▸ ht : PwA (y (ev j)) (chF pr e) (φ (y (ev j))))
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
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
