import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdeleClassTwists
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.WhittakerRays.MultisetCounts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.GammaFactorPrincipalSeries

theorem subtype_instBEq_eq {α : Type} {p : α → Prop} [DecidableEq α] [d : DecidableEq (Subtype p)] : (@Subtype.instBEq α p instBEqOfDecidableEq) = @instBEqOfDecidableEq _ d := by
  have : ∀ a b : Subtype p, (@BEq.beq _ (@Subtype.instBEq α p instBEqOfDecidableEq) a b) = (@BEq.beq _ (@instBEqOfDecidableEq _ d) a b) := by
    intro a b
    show (a.1 == b.1) = decide (a = b)
    by_cases h : a = b
    · subst h; simp
    · have h' : a.1 ≠ b.1 := fun e => h (Subtype.ext e)
      simp [h, h']
  cases h1 : (@Subtype.instBEq α p instBEqOfDecidableEq) with
  | mk f =>
    cases h2 : (@instBEqOfDecidableEq _ d) with
    | mk g =>
      congr
      funext a b
      have := this a b
      rw [h1, h2] at this
      exact this

theorem sum_sub {α : Type} (l : List α) (f g : α → ℤ) : (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem main : AdelicAnalysis.AdelesLocallyCompact → IwahoriForms.LocalCharactersFromHeckeCharacters → IwahoriForms.ExistsTwistedOrder → WhittakerRays.St_o0 → ExistsTwistOfEigenform → TwistedOrderUnderTwist → WeakProductTwist → St_X3 → TwistedOrdersFromExponentList → TwistedOrdersMultiplicativity → MultiplicityInListProduct → ShiftedMultiplicityDifferences → LabelledPrincipalSeries.WeakProductMembersLabelled := by
  intro hadl hX0 hX1e ho0 htwE hoxM hwpT hX3 hX4 hXM hcnB hXSc k _ _ _ v ϖ t c d W L L' hLab hW hc hd
  haveI := hadl k
  have hq1 := GeneralLinearForms.Proofs₂.PlaceNormsFirst.main k
  haveI : Infinite (Pl k) := hq1.2.1
  have hq : (1 : ℝ) < q v := by linarith [hq1.1 v]
  have hq0 : (0 : ℝ) < q v := by linarith
  have hqc : (q v : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hEc : Eigen c := hW.mono fun u ⟨a, _, h, _⟩ => ⟨a, h⟩
  have hEW : ∀ i, Eigen (W.f i) := fun i => hW.mono fun u ⟨_, _, _, _, bb, h, _⟩ => ⟨bb i, h i⟩
  choose θ hθc hθv using fun η : CharactersOfLevelTrivialAt v ϖ t => (hX0 k v ϖ t hLab).2 η⁻¹
  have hθv' : ∀ (η : CharactersOfLevelTrivialAt v ϖ t) x, cu (θ η) v x = ((η.1 x)⁻¹ : ℂˣ) := fun η x => by rw [hθv]; rfl
  choose cη hcη using fun η => htwE k c (θ η) (hθc η) hEc
  choose Wη hWη using fun η i => htwE k (W.f i) (θ η) (hθc η) (hEW i)
  have hWP := fun η => hwpT k c d (cη η) W (θ η) (Wη η) hW (hcη η) (hWη η)
  choose oc hoc using fun ζ => hX1e k v ϖ t c ζ hLab hEc
  have hEη : ∀ η i, Eigen (Wη η i) := fun η i => (hWη η i).mono fun u ⟨a, e, _, _, h⟩ => ⟨_, h⟩
  choose o' ho' using fun η i => ho0 k v (Wη η i) (hEη η i)
  have hOxW : ∀ i η, GivesTwistPoleOrders (W.f i) η (o' η i) := fun i η => ⟨θ η, Wη η i, hθc η, hθv' η, hWη η i, ho' η i⟩
  choose γ p hγ0 hp0 hγl hγF _ hγo using fun i => hX4 k v ϖ t (W.f i) (fun η => o' η i) hLab (hEW i) (hOxW i)
  have hx0 : ∀ i, (((q v ^ W.x i : ℝ)) : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (Real.rpow_pos_of_pos hq0 _).ne'
  have hrank : ∑ i, (W.f i).n = c.n * d.n := by
    obtain ⟨u, a, b, ha, hb, bb, hbb, e⟩ := hW.exists
    have := congrArg Multiset.card e
    rw [GeneralLinearForms.Proofs₂.IwahoriExponentProducts.card_tensor_eq_mul₃, ha.1, hb.1, Multiset.card_sum] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hbb i).1]
  have key := hXSc (CharactersOfLevelTrivialAt v ϖ t) (q v) W.r γ W.x p (fun i => (W.f i).n) ((L : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).bind fun x => (L' : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).map fun y => x * y) hq hγ0 (fun i η => hp0 i η)
    (by
      intro y hy
      obtain ⟨x, hx, hy⟩ := Multiset.mem_bind.mp hy
      obtain ⟨x', hx', rfl⟩ := Multiset.mem_map.mp hy
      exact mul_ne_zero (hc.2.1 x (by simpa using hx)) (hd.2.1 x' (by simpa using hx')))
    hγl
    (by
      rw [hrank, Multiset.card_bind]
      have : (Multiset.card ∘ fun x : CharactersOfLevelTrivialAt v ϖ t × ℂ => (L' : Multiset (CharactersOfLevelTrivialAt v ϖ t × ℂ)).map fun y => x * y) = fun _ => d.n := by
        funext x; simp [hd.1]
      rw [this]
      simp [hc.1])
    (by
      intro η z hz
      have h1 : ∑ i, (((γ i).count (η, z * (q v ^ W.x i : ℝ)) : ℤ) - (γ i).count (η, z * (q v ^ W.x i : ℝ) / q v) - (p i η).count (z * (q v ^ W.x i : ℝ))) = ∑ i, o' η i (z * (q v ^ W.x i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => (hγo i η _ (mul_ne_zero hz (hx0 i))).symm
      have h2 := hXM k v ϖ t (cη η) d ⟨W.r, Wη η, W.x⟩ L' (fun ξ => oc (η * ξ)) (o' η) hLab (hWP η) hd
        (fun ξ => hoxM k v ϖ t c (cη η) (θ η) η ξ _ (hθc η) (hθv' η) (hcη η) (hoc (η * ξ))) (ho' η) z hz
      have h3 : (L'.map fun x => oc (η * x.1⁻¹) (z / x.2)) = L'.map fun x => (L.count (η * x.1⁻¹, z / x.2) : ℤ) - L.count (η * x.1⁻¹, z / q v / x.2) := by
        refine List.map_congr_left fun x hx => ?_
        rw [hX3 k v ϖ t c L (η * x.1⁻¹) _ hLab hc (hoc _) _ (div_ne_zero hz (hd.2.1 x hx)), div_right_comm]
      have h4 := hcnB (CharactersOfLevelTrivialAt v ϖ t) L L' η z hd.2.1
      have h5 := hcnB (CharactersOfLevelTrivialAt v ϖ t) L L' η (z / q v) hd.2.1
      have h6 : (L'.map fun x => (L.count (η * x.1⁻¹, z / x.2) : ℤ) - L.count (η * x.1⁻¹, z / q v / x.2)).sum = _ := sum_sub L' _ _
      have goal := h1.trans (h2.trans ((congrArg List.sum h3).trans h6))
      convert goal using 2
      · congr!
      · rw [subtype_instBEq_eq (d := fun a b => Classical.propDecidable (a = b))]; exact h4.symm
      · rw [subtype_instBEq_eq (d := fun a b => Classical.propDecidable (a = b))]; exact h5.symm)
  exact ⟨γ, fun i => hγF i (key.1 i), key.2⟩

end GeneralLinearForms.Proofs₂.GammaFactorPrincipalSeries
