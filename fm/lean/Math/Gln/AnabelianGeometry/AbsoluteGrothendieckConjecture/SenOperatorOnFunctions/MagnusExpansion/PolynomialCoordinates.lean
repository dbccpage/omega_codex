import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.CosetCoordinates
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F) [V.Normal]
  [Fintype (F ⧸ V)] [DecidableEq (F ⧸ V)] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  (μ : V → List (Fin R) → ℤ_[p]) (j : ℕ)

theorem cosetMagnusCoordinate_pol (hV : IsOpen (V : Set F)) (hμ : IsMagnusSeries₂ p b μ) (i : (F ⧸ V) × W0 R j) :
    (fun y => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j y i)) ∈ Pol p V (j + 1) := by
  refine ⟨(AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).ι_cont.comp (cosetMagnusCoordinate_cont p V μ j hV hμ.1 i), ?_⟩
  obtain ⟨q', w⟩ := i
  intro l hl hlen y
  obtain ⟨l', rfl⟩ := exists_list_map_val_eq V l hl
  set q : F ⧸ V := (y : F ⧸ V)
  set v0 : V := ⟨y * q.out⁻¹, mul_out_inv_mem V y⟩
  have e : (fun z : V => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j ((z : F) * y) (q', w))) =
      fun z => if q = q' then padicIntToComplexPadic p (μ (z * v0) w.1) else 0 := by
    funext z
    have hz : (z : F) * y = ((z * v0 : V) : F) * q.out := by simp [v0, mul_assoc]
    rw [hz, cosetMagnusCoordinate_coset]
    split_ifs <;> simp [padicIntToComplexPadic]
  have h2 := dif_subtype_val V l' (fun z => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (z * y) (q', w)))
  show dif (l'.map Subtype.val) (fun z => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (z * y) (q', w))) = 0
  rw [← h2]
  show dif l' (fun z : V => padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j ((z : F) * y) (q', w))) = 0
  rw [e]
  split_ifs
  · exact dif_magnusCoeff_mul_eq_zero_of_length_lt p hμ l' _ v0 (by simp only [List.length_map] at hlen; have := w.2; omega)
  · exact AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_zero _

theorem cosetMagnusCoordinate_co_pol (hV : IsOpen (V : Set F)) (hμ : IsMagnusSeries₂ p b μ) (d : (F ⧸ V) × W0 R j → ℂ_[p]) :
    co p d (cosetMagnusCoordinate p V μ j) ∈ Pol p V (j + 1) := by
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (cosetMagnusCoordinate_pol p V μ j hV hμ i).1, ?_⟩
  intro l hl hlen y
  show dif l (fun z => ∑ i, d i * padicIntToComplexPadic p (cosetMagnusCoordinate p V μ j (z * y) i)) = 0
  rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_fun_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂.dif_const_mul]
  exact mul_eq_zero_of_right _ ((cosetMagnusCoordinate_pol p V μ j hV hμ i).2 l hl hlen y)

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cosetMagnusCoordinate_exp (hM : MagnusExpansion p) (hV : IsOpen (V : Set F)) (hP : ProP p V)
    (hF : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (f : F → ℂ_[p]) (hf : f ∈ Pol p V (j + 1)) :
    ∃ d, f = co p d (cosetMagnusCoordinate p V μ j) ∧ ∀ C : ℝ, (∀ y, ‖f y‖ ≤ C) → ∀ i, ‖d i‖ ≤ C := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hexp := ((hM V R b hP hF).2.2 μ hμ j).1
  let g : F ⧸ V → V → ℂ_[p] := fun q v => f ((v : F) * q.out)
  have hg : ∀ q, Continuous (g q) := fun q => hf.1.comp (continuous_subtype_val.mul continuous_const)
  have hg0 : ∀ q (l : List V), l.length = j + 1 → dif l (g q) = 0 := by
    intro q l hl
    have := dif_subtype_val V l (fun z => f (z * q.out))
    rw [show g q = fun z : V => f ((z : F) * q.out) from rfl, this]
    exact hf.2 _ (by intro v hv; obtain ⟨u, _, rfl⟩ := List.mem_map.1 hv; exact u.2) (by simp [hl]) q.out
  let d : (F ⧸ V) × W0 R j → ℂ_[p] := fun i => dif (i.2.1.map fun r => (b r : V)) (g i.1)
  have key : ∀ (v : V) (q : F ⧸ V), f ((v : F) * q.out) = co p d (cosetMagnusCoordinate p V μ j) ((v : F) * q.out) := by
    intro v q
    have h1 : f ((v : F) * q.out) = ∑ s : W0 R j, d (q, s) * padicIntToComplexPadic p (μ v s.1) :=
      hexp (g q) (hg q) (hg0 q) v
    rw [h1]
    symm
    simp only [co, Fintype.sum_prod_type, cosetMagnusCoordinate_coset]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [Ne.symm hq', padicIntToComplexPadic]
    · simp
  refine ⟨d, funext fun y => ?_, fun C hC i => dif_norm p _ _ C fun v => hC _⟩
  have hy : ((⟨y * (y : F ⧸ V).out⁻¹, mul_out_inv_mem V y⟩ : V) : F) * (y : F ⧸ V).out = y := by simp
  have := key ⟨y * (y : F ⧸ V).out⁻¹, mul_out_inv_mem V y⟩ (y : F ⧸ V)
  rwa [hy] at this

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.MagnusCoordinates
