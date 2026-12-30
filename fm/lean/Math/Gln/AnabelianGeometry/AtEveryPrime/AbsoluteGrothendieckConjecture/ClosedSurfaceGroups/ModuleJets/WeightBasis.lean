import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.WeightBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GaloisStability
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.WeightZeroOccurs

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime] {B : BaseAtEveryPrime p} (c : CapAtEveryPrime p B)

theorem eig_pull_atEveryPrime {V : Subgroup c.F} {U : Subgroup B.F} (hU : ∀ v ∈ V, c.pr v ∈ U) {H : Subgroup (padicInertiaSubgroup p)}
    {k : ℤ} {ψ : U → ℂ_[p]} (hψ : isCyclotomicEigenHom p B.ρ U H k ψ) :
    isCyclotomicEigenHom p c.ρ V H k (fun v => ψ ⟨c.pr v, hU v v.2⟩) ∧
      ∀ r : V, (r : c.F) ∈ Up.L0.Rad c.x → ψ ⟨c.pr r, hU r r.2⟩ = 0 := by
  refine ⟨⟨⟨hψ.1.1.comp ((c.pr_cont.comp continuous_subtype_val).subtype_mk _), fun u v => ?_⟩,
    fun σ hσ u h => ?_⟩, fun r hr => ?_⟩
  · rw [← hψ.1.2]; exact congrArg ψ (Subtype.ext (map_mul c.pr (u : c.F) v))
  · rw [← hψ.2 σ hσ ⟨c.pr u, hU u u.2⟩ (c.pr_eq σ u ▸ hU _ h)]
    exact congrArg ψ (Subtype.ext (c.pr_eq σ u))
  · rw [← cl_hom_one p hψ.1]; exact congrArg ψ (Subtype.ext ((c.pr_ker r).2 hr))

theorem exists_weight_basis_homs_killing_rad_atEveryPrime {V : Subgroup c.F} (hVn : V.Normal) (hVo : IsOpen (V : Set c.F)) (hN : Up.L0.Rad c.x ≤ V)
    {k : ℕ} (y : Fin k → V → ℂ_[p]) (hy : ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : c.F) ∈ Up.L0.Rad c.x → φ r = 0) →
      φ ∈ Submodule.span ℂ_[p] (Set.range y)) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (h : ℕ) (x : Fin h → V → ℂ_[p]) (w : Fin h → ℕ) (u : Fin h),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ B.H0 ∧ (∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p c.ρ V H (w i : ℤ) (x i)) ∧ w u = 0 ∧
      (∀ i (r : V), (r : c.F) ∈ Up.L0.Rad c.x → x i r = 0) ∧ LinearIndependent ℂ_[p] x ∧
      ∀ φ, isContinuousHomToCp p V φ → (∀ r : V, (r : c.F) ∈ Up.L0.Rad c.x → φ r = 0) →
        φ ∈ Submodule.span ℂ_[p] (Set.range x) := by
  classical
  have hUo := bar_open_atEveryPrime c hVo hN
  obtain ⟨H1, h1o, h10, -, hG⟩ := B.hyp.1.2.2.2.2.2 _ hUo
  obtain ⟨H2, ψ0, h2o, -, hψ0, hψe⟩ := exists_ne_zero_weight_zero_atEveryPrime B
  have hU : ∀ v ∈ V, c.pr v ∈ V.map c.pr := fun v hv => ⟨v, hv, rfl⟩
  set S : Set (V → ℂ_[p]) := {φ | (isCyclotomicEigenHom p c.ρ V (H1 ⊓ H2) 0 φ ∨ isCyclotomicEigenHom p c.ρ V (H1 ⊓ H2) 1 φ) ∧
    ∀ r : V, (r : c.F) ∈ Up.L0.Rad c.x → φ r = 0}
  obtain ⟨e0, k0⟩ := eig_pull_atEveryPrime c (V := V) (fun _ _ => Subgroup.mem_top _) (cl_eig_mono p B.ρ (inf_le_right (a := H1)) hψe)
  set φ0 : V → ℂ_[p] := fun v => ψ0 ⟨c.pr v, Subgroup.mem_top _⟩ with hφ0
  have hne : φ0 ≠ 0 := fun h0 => hψ0 (funext fun z => by
    obtain ⟨t, ht⟩ := c.pr_surjective₅ z
    have : Finite (c.F ⧸ V) := V.quotient_finite_of_isOpen hVo
    have hp : ∀ n : ℕ, ψ0 (z ^ n) = n * ψ0 z := fun n => by
      induction n with
      | zero => simpa using cl_hom_one p hψe.1
      | succ n ih => rw [pow_succ, hψe.1.2, ih]; push_cast; ring
    have h1 := congrFun h0 ⟨t ^ V.index, V.pow_index_mem t⟩
    rw [hφ0] at h1
    beta_reduce at h1
    rw [show (⟨c.pr (t ^ V.index), Subgroup.mem_top _⟩ : (⊤ : Subgroup B.F)) = z ^ V.index from
      Subtype.ext (by simp [ht]), hp] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 V.index_ne_zero_of_finite))
  obtain ⟨T, hTS, hT0, hTsp, hTli⟩ := exists_linearIndepOn_id_extension (K := ℂ_[p]) (s := {φ0}) (t := S)
    (by simpa using hne) (by simpa using ⟨Or.inl e0, k0⟩)
  have hTli' : LinearIndependent ℂ_[p] ((↑) : T → V → ℂ_[p]) := hTli
  have : Finite T := hTli'.finite_of_le_span_finite _ (Set.range y) (by
    rintro _ ⟨φ, rfl⟩
    exact hy _ ((hTS φ.2).1.elim (·.1) (·.1)) (hTS φ.2).2)
  have : Fintype T := Fintype.ofFinite T
  let e := Fintype.equivFin T
  let x : Fin (Fintype.card T) → V → ℂ_[p] := fun i => (e.symm i : V → ℂ_[p])
  have hxS : ∀ i, x i ∈ S := fun i => hTS (e.symm i).2
  refine ⟨H1 ⊓ H2, Fintype.card T, x, fun i => if isCyclotomicEigenHom p c.ρ V (H1 ⊓ H2) 0 (x i) then 0 else 1,
    e ⟨φ0, hT0 rfl⟩, FiniteFunctionAlgebra.alg_open_inf p h1o h2o, inf_le_left.trans h10, fun i => ?_, if_pos (by simpa [x] using e0),
    fun i => (hxS i).2, hTli'.comp e.symm e.symm.injective, fun φ hφ h0 => ?_⟩
  · by_cases h0 : isCyclotomicEigenHom p c.ρ V (H1 ⊓ H2) 0 (x i)
    · simp only [h0, if_true]; exact ⟨Nat.zero_le 1, by simpa using h0⟩
    · simp only [h0, if_false]; exact ⟨le_rfl, by simpa using (hxS i).1.resolve_left h0⟩
  · have hr : Set.range x = T := by
      ext φ; constructor
      · rintro ⟨i, rfl⟩; exact (e.symm i).2
      · intro hφB; exact ⟨e ⟨φ, hφB⟩, by simp [x]⟩
    let q : V → V.map c.pr := fun v => ⟨c.pr v, hU v v.2⟩
    have hq : Function.Surjective q := by rintro ⟨_, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
    have hqc : Continuous q := (c.pr_cont.comp continuous_subtype_val).subtype_mk _
    have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
    let g : V.map c.pr → ℂ_[p] := fun z => φ (Function.surjInv hq z)
    have hg : ∀ v, g (q v) = φ v := fun v => by
      have h1 : c.pr (Function.surjInv hq (q v) : V) = c.pr v :=
        congrArg Subtype.val (Function.surjInv_eq hq (q v))
      have h2 := hφ.2 (Function.surjInv hq (q v) * v⁻¹) v
      rw [inv_mul_cancel_right, h0 (_ * v⁻¹) ((c.pr_ker _).1 (by simp [h1])), zero_add] at h2
      exact h2
    obtain ⟨n, a, ψ, k, hψ, hge⟩ := hG g ⟨(hqc.isClosedMap.isQuotientMap hqc hq).continuous_iff.2
      (hφ.1.congr fun v => (hg v).symm), fun s t => by
        obtain ⟨s, rfl⟩ := hq s
        obtain ⟨t, rfl⟩ := hq t
        rw [show q s * q t = q (s * t) from Subtype.ext (map_mul c.pr _ _).symm, hg, hg, hg, hφ.2]⟩
    rw [hr, show φ = ∑ i, a i • fun v => ψ i (q v) from funext fun v => by
      rw [← hg, hge]; simp [Finset.sum_apply]]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    by_cases hz : ψ i = 0
    · rw [hz]; exact zero_mem _
    · obtain ⟨e1, e2⟩ := eig_pull_atEveryPrime c hU (cl_eig_mono p B.ρ (inf_le_left (b := H2)) (hψ i))
      refine hTsp ⟨?_, e2⟩
      rcases B.w01 _ H1 _ _ hUo h1o h10 hz (hψ i) with h | h <;> rw [h] at e1
      · exact Or.inl e1
      · exact Or.inr e1

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
