import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.SimplicityFieldIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.ConvergentSequenceRing
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.RankAlongLimit
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (Ql)

theorem rank_of_idem {L : Type} [Field L] [CharZero L] {m : ℕ} (N : Matrix (Fin m) (Fin m) L) (q : ℕ) (hq : q ≠ 0)
    (hN : N * N = (q : L) • N) : ∃ r : ℕ, r ≤ m ∧ N.trace = (q : L) * r ∧ (N ≠ 0 ↔ r ≠ 0) := by
  have hqL : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq
  let P : Module.End L (Fin m → L) := Matrix.toLin' ((q : L)⁻¹ • N)
  have hP : IsIdempotentElem P := by
    show P * P = P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.smul_mul, Matrix.mul_smul, hN, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hqL, mul_one]
  have htr : LinearMap.trace L _ P = (Module.finrank L (LinearMap.range P) : L) :=
    (LinearMap.IsIdempotentElem.isProj_range P hP).trace
  rw [Matrix.trace_toLin'_eq, Matrix.trace_smul] at htr
  refine ⟨Module.finrank L (LinearMap.range P), ?_, ?_, ?_⟩
  · exact (Submodule.finrank_le _).trans (by simp)
  · rw [← htr, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hqL, one_mul]
  · rw [Ne, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    constructor
    · intro hN0 hP0
      apply hN0
      have := (map_eq_zero_iff _ (LinearEquiv.injective Matrix.toLin')).1 hP0
      exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hqL)
    · intro hP0 hN0
      apply hP0
      simp [P, hN0]

theorem ev_eq_of_finite {X : Type} [TopologicalSpace X] [T2Space X] (s : Finset X) (u : ℕ → X) (l : X)
    (hu : ∀ᶠ n in NatHyperfilter₂, u n ∈ s) (hl : Tendsto u NatHyperfilter₂ (𝓝 l)) : ∀ᶠ n in NatHyperfilter₂, u n = l := by
  have hcov : (⋃ x ∈ (s : Set X), {n | u n = x}) ∈ (Filter.hyperfilter ℕ : Ultrafilter ℕ) := by
    refine Filter.mem_of_superset hu fun n hn => ?_
    simp only [Set.mem_iUnion]
    exact ⟨u n, hn, rfl⟩
  obtain ⟨x, -, hx⟩ := (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).1 hcov
  have hx' : ∀ᶠ n in NatHyperfilter₂, u n = x := hx
  have : l = x := tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hx'.mono fun n hn => hn.symm))
  exact this ▸ hx'

end ArtinGaloisProofs.RankAlongLimit

open DworkFamily.St (Ql) in
open ArtinGaloisProofs.RankAlongLimit ArtinGaloisProofs.f7_74 in
theorem ArtinGalois.Fam.rankLimitConstancyOfInputs_holds : ArtinGalois.Fam.RankLimitConstancyOfInputs := by
  unfold ArtinGalois.Fam.RankLimitConstancyOfInputs ArtinGalois.Fam.RkLim
  intro _h61 h62 _h73 B D c H C hC y fs hgood hlim hocc h k hk
  have hl : ∀ t : bT D c, ∃ l, Tendsto (fun n => fs n (t n)) NatHyperfilter₂ (𝓝 l) := fun t => ⟨y t, hlim t⟩
  let τ := tau fs hl
  let 𝔯 : Ideal (ConvergentSequenceSubring B.p) := RingHom.ker (lim B.p)
  haveI : 𝔯.IsPrime := RingHom.ker_isPrime _
  let j : 𝔯.ResidueField →+* Ql B.p := Ideal.ResidueField.lift _ (lim B.p) le_rfl
    (fun x hx => isUnit_iff_ne_zero.2 fun h => hx h)
  have hj : ∀ a, j (algebraMap _ 𝔯.ResidueField a) = lim B.p a := fun a =>
    Ideal.ResidueField.lift_algebraMap _ _ _ _ a
  have hjb : Function.Bijective j := ⟨j.injective, fun z => by
    obtain ⟨a, ha⟩ := lim_surj B.p z
    exact ⟨algebraMap _ _ a, by rw [hj, ha]⟩⟩
  let eqv : 𝔯.ResidueField ≃+* Ql B.p := RingEquiv.ofBijective j hjb
  have hlimτ : (lim B.p).comp τ = y := RingHom.ext fun t => tendsto_nhds_unique (ev_tendsto B.p (τ t)) (hlim t)
  have hy0 : (eqv : 𝔯.ResidueField →+* Ql B.p).comp ((algebraMap _ 𝔯.ResidueField).comp τ) = y := by
    rw [← hlimτ]; ext t; exact hj (τ t)
  have hS : C.Simple D.β ((algebraMap _ 𝔯.ResidueField).comp τ) :=
    simple_comp eqv C _ D.β (by rw [hy0]; exact hgood.2.1.1)
  obtain ⟨A', _, _, _, ρ, E, m, M, hρ, hE, hpt⟩ := chart' τ h62 hC 𝔯 hS hk
  obtain ⟨σ, hσev, hσt⟩ := ArtinGalois.Fam.F8t_cl.pHens_holds B.p (ConvergentSequenceSubring B.p) (ev B.p) (lim B.p) (ev_tendsto B.p)
    (ev_sep B.p) (ev_surj B.p) 𝔯 rfl A' ρ hρ
  have hconv : ∀ a' : A', Tendsto (fun n => σ n a') NatHyperfilter₂ (𝓝 (j (ρ a'))) := by
    intro a'
    obtain ⟨a, ha⟩ := lim_surj B.p (j (ρ a'))
    have hρa : ρ a' = algebraMap _ 𝔯.ResidueField a := hjb.1 (by rw [hj, ha])
    rw [← ha]; exact hσt a' a hρa
  let Y : A' →+* Ql B.p := j.comp ρ
  have hYτ : (Y.comp (algebraMap _ A')).comp τ = y := by
    rw [← hlimτ]; ext t
    show j (ρ (algebraMap _ A' (τ t))) = lim B.p (τ t)
    rw [← RingHom.comp_apply ρ, hρ, hj]
  have hYE : Y E ≠ 0 := by
    show j (ρ E) ≠ 0
    rw [hE, map_one]; exact one_ne_zero
  obtain ⟨hPL, hidL, hdimL⟩ := hpt (Ql B.p) Y hYE (by rw [hYτ]; exact hgood.2.1.1.2.1)
  rw [hYτ] at hPL hdimL
  have hEv : ∀ᶠ n in NatHyperfilter₂, σ n E ≠ 0 := (hconv E).eventually_ne (by rw [hE, map_one]; exact one_ne_zero)
  have hpts : ∀ᶠ n in NatHyperfilter₂, (Pred C h D.β ((fs n).comp (prT D c n)) ↔ M.map (σ n) ≠ 0) ∧
      M.map (σ n) * M.map (σ n) = (B.p : Ql B.p) ^ k • M.map (σ n) ∧
      C.hdim ((fs n).comp (prT D c n)) D.β = m := by
    filter_upwards [hσev, hEv, hocc] with n h1 h2 h3
    have hyn : ((σ n).comp (algebraMap _ A')).comp τ = (fs n).comp (prT D c n) := by
      rw [h1]; exact ev_tau fs hl n
    rw [← hyn]; exact hpt (Ql B.p) (σ n) h2 (by rw [hyn]; exact h3)
  have hq : B.p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero
  obtain ⟨rL, -, htrL, hnzL⟩ := rank_of_idem (M.map Y) (B.p ^ k) hq (by rw [hidL, Nat.cast_pow])
  have hrk : ∀ᶠ n in NatHyperfilter₂, ∃ r ≤ m, (M.map (σ n)).trace = ((B.p ^ k : ℕ) : Ql B.p) * r ∧
      (M.map (σ n) ≠ 0 ↔ r ≠ 0) :=
    hpts.mono fun n hn => rank_of_idem _ _ hq (by rw [hn.2.1, Nat.cast_pow])
  have htrace : ∀ (ψ : A' →+* Ql B.p), (M.map ψ).trace = ψ M.trace := fun ψ =>
    (AddMonoidHom.map_trace ψ.toAddMonoidHom M).symm
  have hlimtr : Tendsto (fun n => (M.map (σ n)).trace) NatHyperfilter₂ (𝓝 (M.map Y).trace) := by
    simp only [htrace]; exact hconv _
  have hfin : ∀ᶠ n in NatHyperfilter₂, (M.map (σ n)).trace ∈
      (Finset.range (m + 1)).image (fun r : ℕ => ((B.p ^ k : ℕ) : Ql B.p) * r) :=
    hrk.mono fun n ⟨r, hr, htr, _⟩ => Finset.mem_image.2 ⟨r, Finset.mem_range.2 (Nat.lt_succ_of_le hr), htr.symm⟩
  have heq := ev_eq_of_finite _ _ _ hfin hlimtr
  filter_upwards [hpts, hrk, heq] with n h1 h2 hteq
  obtain ⟨hP, -, hd⟩ := h1
  obtain ⟨r, -, htr, hnz⟩ := h2
  refine ⟨?_, hd.trans hdimL.symm⟩
  have hqL : ((B.p ^ k : ℕ) : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hr : r = rL := by
    have := htr.symm.trans (hteq.trans htrL)
    exact_mod_cast mul_left_cancel₀ hqL this
  show Pred C h D.β ((fs n).comp (prT D c n)) ↔ Pred C h D.β y
  rw [hP, hPL, hnz, hnzL, hr]
