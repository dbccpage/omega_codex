import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing.LocalConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.RelaxedComplex
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
namespace ArtinSoluble.L.Rep.SelmerVanishing
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.SliceRing p D.d} {y : D.Pt X} {A k : Type} [CommRing A] [CA.IsCNL A]
  [CharP A p] [Field k] [Algebra A k] {S Z : Set (Place p)} {W : MatRep D.GK (ZMod p) k} (hy : D.MemOpenSet y) (hn : D.Near y W)
include hy hn

theorem exists_auxiliaryPrimes_of_indep (hS : Tame D.K S) (hW : W.IsRep A S) (hZ : IsPrimeSet D.K Z)
    (reg : ∀ v ∈ S, localInv W.lin v = ⊥ ∧ localInv (W.tate A).lin v = ⊥) {c : Fin (half D.K (ZMod p)) → _}
    (hc : Indep (K := D.K) A W c) : ∃ (n : ℕ) (q : Fin n → D.Probe), (∀ i, (q i).w ∉ Z ∧ D.Simple y (q i) ∧ toCl _ S (q i).φK = 1) ∧
      IsNew D.K S (fun i => (q i).toMarked) ∧ (∀ i, IsLineMat 1 (W (inK D.K (q i).φ)) (Pi.single 0 1) 0 0) ∧
      ∃ M : LModel (K := D.K) A W S fun i => (q i).toMarked, M.num (fun i => (q i).toMarked) (fun _ => Pi.single 0 1) c .univ ≠ 0 := by
  obtain ⟨x, 𝓕, h𝓕, hsim⟩ := hy.exists_generic
  have ps := hS.level.toIsPrimeSet
  have h𝒞 : W.SeesPairs A S {m | ∃ q : D.Probe, (q.w ∉ Z ∧ D.Simple y q ∧ toCl _ S q.φK = 1) ∧ q.toMarked = m} (Pi.single 0 1) := by
    intro T hT _ h hh h' hh' n n'
    obtain ⟨q, a, b, c, d, e⟩ := h𝓕.exists (((h𝓕.notMem hZ).and (hsim.and (h𝓕.cl ps))).and ((h𝓕.notMem hT.toIsPrimeSet).and
      ((h𝓕.eventually_line hsim hn).and ((h𝓕.detectK hy hn ps hh fun ⟨v, e⟩ => n ⟨v, congrFun e.symm⟩).and
        (h𝓕.detectK hy (hn.tate A) ps hh' fun ⟨v, e⟩ => n' ⟨v, congrFun e.symm⟩)))))
    refine ⟨_, ⟨q, a, rfl⟩, q.isDeep, b, ?_⟩
    rw [show inK D.K.toSubgroup q.φ = q.φK from inK_of_mem _]
    exact ⟨c.1, by simpa using d, _, c.2, by simpa using e⟩
  obtain ⟨n, Q, hQ, new, line, kill⟩ := of_indep h𝒞 D.p_ne_two D.K_le_E hS.level hW
    (eq_bot_iff.2 fun x hx => (reg _ hS.tame.some_mem.1).1.le fun g _ => hx g) (fun v m => (reg v m).2) hc
  choose q hq e using hQ
  obtain rfl : (fun i => (q i).toMarked) = Q := funext e
  obtain ⟨M⟩ := nonempty_lModel hS new hW line
  exact ⟨n, q, hq, new, line, M, ((Point.TotReg.isDet ⟨hS.complex, hS.level, hW, reg⟩ M).ne_zero_iff _
    (Point.rows_closed hW new line (Point.mem_cycles_of_indep hc) .univ)).2 fun h hh a =>
      kill h hh (fun i => a (.inl i)) fun i => by simpa [Point.rows] using a (.inr i)⟩

omit [CharP A p] in
theorem exists_free (hW : W.IsRep A S) (hS : IsLevel D.K S) {n : ℕ} {Q : Fin n → Marked p} (hQ : IsNew D.K S Q) :
    ∃ T, IsLevel D.K T ∧ S ∪ primes D.K Q ⊆ T ∧ System.IsFree D.K T Q ∧
      ∀ w ∈ T \ (S ∪ primes D.K Q), w.IsDeep D.K ∧ ∀ φ : D.GK, w.IsFrob D.K φ → IsUnit (1 - W φ).det := by
  have rich : System.IsRichPrimeClass D.K fun q : Marked p => (1 - W (inK D.K q.φ)).det ≠ 0 := by
    refine .isRichPrimeClass_of_frobenius_mem (hy.rich_isHarmlessFrobenius le_rfl) hS fun a ha m q hq _ _ r => ?_
    lift a to D.GK using m
    rw [← mul_inv_cancel_left a (inK D.K q.φ), map_mul, hW.ramKer hS.stable (g := a⁻¹ * _) (by simpa [Bundle.coe_φ hq] using r), mul_one,
      Ne, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, v0, hv⟩
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    have pw (m : ℕ) : W (a ^ m) *ᵥ v = v := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, map_mul, ← mulVec_mulVec, ← hv, ih]
    exact v0 (funext fun j => hn.apply_eq_zero (g := a ^ (2 * p)) (R.Setting.PointWeights.pow_mem_K1 a.2) (ha.2 j) (pw (2 * p)))
  obtain ⟨T, hT, le, aux, free⟩ := rich.exists_free D.p_ne_two (D.E.complex.mono D.K_le_E) (Bundle.level hS Q)
  refine ⟨T, hT, le, free Q hQ.deep System.mem_add hQ.inj, fun w hw => ?_⟩
  obtain ⟨q, hq, -, ⟨g, hg, rfl⟩, u⟩ := aux w hw
  refine ⟨hq.deep.smul hg, fun φ hφ => Ne.isUnit ?_⟩
  let ψ : D.GK := ⟨g, hg⟩ * inK D.K q.φ * ⟨g, hg⟩⁻¹
  have hψ : (g • q.w).IsFrob D.K ψ := by simpa [ψ, Bundle.coe_φ hq] using hq.isFrob.smul hg
  rwa [← mul_inv_cancel_left ψ φ, map_mul, hW.unr (ψ⁻¹ * φ) ⟨_, fun a => hw.2 (.inl a), (hψ.isFrob_iff.1 hφ).1⟩, mul_one, map_mul,
    det_one_sub_mul_comm, ← map_mul, inv_mul_cancel_left]

end ArtinSoluble.L.Rep.SelmerVanishing
