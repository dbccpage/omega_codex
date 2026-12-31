import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.PowerSums
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TraceApproximation.IntegralNorm

noncomputable section
open Classical Polynomial Filter Topology
namespace PadicSections.G.FiniteImageExtension
open HE HR FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory BoundedFunctionalLimit PowerSums₂
variable {l p d : ℕ} [Fact l.Prime] {K : Type} [Field K] {H : Subgroup (GK K)} {Z : ValuationSubringSet K}

theorem ob (c : PadicAlgClosureIntegers₅ l) : ‖(c : PadicAlgClosure₃ l)‖ ≤ 1 := by
  obtain ⟨f, hf, h⟩ := c.2
  exact FunctionFieldLFunctionRoots.norm_le_one_of_root_monic_padicInt f hf _ (by rw [eval_map]; exact h)

theorem nw (w : GK K →₀ PadicAlgClosureIntegers₅ l) (h : ↑w.support ⊆ H.carrier) : Nice H fun y => w.sum fun g c => (c : PadicAlgClosure₃ l) * y g :=
  Nice.sum _ fun _ hg => (Nice.ev (h hg)).mul (ob _)

theorem frobenius_sum_functional_property (h1 : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite) (h2 : ∀ s ≠ ⊤, fr p H s ∈ H) {n : ℕ} (hn : 1 ≤ n) :
    Nice H fun y : GK K → PadicAlgClosure₃ l => sn p H Z y n := by
  have hf : {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out ∣ n}.Finite :=
    ((Set.finite_le_nat n).biUnion fun m _ => h1 m).subset fun o ho =>
      Set.mem_biUnion (Nat.le_of_dvd hn ho.2) ⟨ho.1.1, rfl⟩
  have e : ∀ y : GK K → PadicAlgClosure₃ l, sn p H Z y n = ∑ o ∈ hf.toFinset, dg p H o.out * y ((fr p H o.out)⁻¹ ^ (n / dg p H o.out)) :=
    fun y => finsum_mem_eq_finite_toFinset_sum _ hf
  simp only [e]
  exact Nice.sum _ fun o ho => (Nice.ev (H.pow_mem (H.inv_mem (h2 _ (hf.mem_toFinset.1 ho).1.1)) _)).mul
    (IsUltrametricDist.norm_natCast_le_one _ _)

theorem key (hp : p ≠ 0) (hS : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ below o.out ∈ Z}.Finite) (h2 : ∀ s ≠ ⊤, fr p H s ∈ H ∧ 1 ≤ dg p H s)
    {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {B B' Bv Bv' : Multiset (PadicAlgClosure₃ l)} {Y Yv : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l)} (hf : IsMultiplicativeOn₄ H f)
    (hB : TraceSumsEqPowerSumDifference p H Z f B B') (hv : TraceSumsEqPowerSumDifference p H Z (du f) Bv Bv') (hY : ∀ s ≠ ⊤, IsInertiaInvariantRoots p H f s (Y s) ∧ IsInertiaInvariantRoots p H (du f) s (Yv s))
    (W : ClosureValuationSubring K → ℕ → PadicAlgClosure₃ l) (hW : ∀ s ≠ ⊤, ∀ k, 1 ≤ k →
      W s k = ((p : PadicAlgClosure₃ l) ^ (dg p H s * k))⁻¹ * psm (Yv s) k - psm ((Y s).map (·⁻¹)) k) :
    pp B * pp (Bv'.map ((p : PadicAlgClosure₃ l) / ·)) * lc p H Z (fun s => (Yv s).map ((p : PadicAlgClosure₃ l) ^ dg p H s / ·)) =
      pp (Bv.map ((p : PadicAlgClosure₃ l) / ·)) * pp B' * lc p H Z Y ↔ ∀ n, 1 ≤ n →
    Tendsto (fun N : ℕ => sn p H Z (fun g => (f g).trace) (N.factorial - n) -
      (((p : PadicAlgClosure₃ l) ^ n)⁻¹ * sn p H Z (fun g => (f g⁻¹).trace) n + ∑ o ∈ hS.toFinset,
        if dg p H o.out ∣ n then (dg p H o.out : PadicAlgClosure₃ l) * W o.out (n / dg p H o.out) else 0)) atTop (𝓝 0) := by
  have hq : (p : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 hp
  have z : ∀ {b : PadicAlgClosure₃ l}, ‖b‖ = 1 → b ≠ 0 := fun h e => by simp [e] at h
  have hlc : ∀ Y : ClosureValuationSubring K → Multiset (PadicAlgClosure₃ l), (∀ s ≠ ⊤, ∀ x ∈ Y s, x ≠ 0) → HasRootPowerSums (lc p H Z Y) fun n => ∑ o ∈ hS.toFinset,
      if dg p H o.out ∣ n then (dg p H o.out : PadicAlgClosure₃ l) * psm ((Y o.out).map (·⁻¹)) (n / dg p H o.out) else 0 := fun Y h => by
    rw [show lc p H Z Y = _ from finprod_mem_eq_finite_toFinset_prod _ hS]
    exact HasRootPowerSums.prod _ fun o ho => ex _ (h _ (hS.mem_toFinset.1 ho).1) (h2 _ (hS.mem_toFinset.1 ho).1).2
  have b1 : ∀ b ∈ B, ‖b‖ = 1 := fun b h => hB.1 b (by simp [h])
  have b2 : ∀ b ∈ B', ‖b‖ = 1 := fun b h => hB.1 b (by simp [h])
  rw [(((ex1 B fun b h => z (b1 b h)).mul (ex1 _ (dv0 Bv' (fun b h => z (hv.1 b (by simp [h]))) hq))).mul
    (hlc _ fun s hs => dv0 _ (ne_zero_of_isY (hm_du hf) (h2 s hs).1 (hY s hs).2) (pow_ne_zero _ hq))).iff
    (((ex1 _ (dv0 Bv (fun b h => z (hv.1 b (by simp [h]))) hq)).mul (ex1 B' fun b h => z (b2 b h))).mul
    (hlc _ fun s hs => ne_zero_of_isY hf (h2 s hs).1 (hY s hs).1))]
  refine forall₂_congr fun n hn => ?_
  have t : Tendsto (fun N : ℕ => sn p H Z (fun g => (f g).trace) (N.factorial - n)) atTop (𝓝 _) :=
    ((tendsto_powerSum_factorial_sub B' b2 n).sub (tendsto_powerSum_factorial_sub B b1 n)).congr' (by
      filter_upwards [eventually_gt_atTop n] with N hN
      exact (hB.2 _ (by have := N.self_le_factorial; omega)).symm)
  rw [tendsto_sub_nhds_zero_iff]
  have e1 := hv.2 n hn
  simp only [du, Matrix.trace_transpose] at e1
  have e2 : (∑ o ∈ hS.toFinset, if dg p H o.out ∣ n then (dg p H o.out : PadicAlgClosure₃ l) * W o.out (n / dg p H o.out) else 0) =
      (∑ o ∈ hS.toFinset, if dg p H o.out ∣ n then (dg p H o.out : PadicAlgClosure₃ l) *
        psm (((Yv o.out).map ((p : PadicAlgClosure₃ l) ^ dg p H o.out / ·)).map (·⁻¹)) (n / dg p H o.out) else 0) -
      ∑ o ∈ hS.toFinset, if dg p H o.out ∣ n then (dg p H o.out : PadicAlgClosure₃ l) * psm ((Y o.out).map (·⁻¹)) (n / dg p H o.out) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    have h3 := (hS.mem_toFinset.1 ho).1
    split_ifs with h
    · rw [hW _ h3 _ (Nat.div_pos (Nat.le_of_dvd hn h) (h2 _ h3).2), PowerSums₂.dv, ← pow_mul, mul_sub]
    · simp
  rw [e1, e2, PowerSums₂.dv Bv, PowerSums₂.dv Bv']
  constructor
  · intro h; convert t using 2; linear_combination h
  · intro h; linear_combination tendsto_nhds_unique h t

theorem ext {k : ℕ} (hH : IsOpenGaloisSubgroup₂ H) (τ : H →* Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l)) (N : OpenNormalSubgroup H) (h1 : ∀ g ∈ N, τ g = 1)
    (h2 : (Set.range τ).Finite) (h3 : ∀ g : H, g.1 ∈ InertiaOff₂ Z → g ∈ N) :
    ∃ f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) k, (∀ g : H, f g = τ g) ∧ IsOpenKernelRepresentation H (InertiaOff₂ Z) f ∧ IsEllAdicRepUnramifiedOff H Set.univ f := by
  let f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) k := fun g => if h : g ∈ H then τ ⟨g, h⟩ else 1
  have e : ∀ g : H, f g = τ g := fun g => dif_pos g.2
  have hm : IsMultiplicativeOn₄ H f := ⟨(e 1).trans τ.map_one, fun a ha b hb => by
    rw [e ⟨a, ha⟩, e ⟨b, hb⟩, ← map_mul]; exact e (⟨a, ha⟩ * ⟨b, hb⟩)⟩
  have ho : IsOpen (τ.ker : Set H) := Subgroup.isOpen_mono (H₁ := N.toSubgroup) h1 N.isOpen
  refine ⟨f, e, ⟨hm, ?_, fun g hg h => (e ⟨g, hg⟩).trans (h1 _ (h3 _ h))⟩, hm, ?_, ?_, fun g _ ⟨s, hs, _⟩ => (hs.2 trivial).elim⟩
  · convert hH.isOpenMap_subtype_val _ ho using 1
    ext g
    exact ⟨fun h => ⟨⟨g, h.1⟩, (e ⟨g, h.1⟩).symm.trans h.2, rfl⟩, by rintro ⟨g, h, rfl⟩; exact ⟨g.2, (e g).trans h⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict, show (H : Set (GK K)).domRestrict f = τ from funext e]
    show Continuous fun g : H => τ g
    refine continuous_iff_continuousAt.2 fun (g : H) => (continuousAt_const (y := τ g)).congr ?_
    filter_upwards [(ho.preimage (continuous_const_mul g⁻¹)).mem_nhds (show g⁻¹ * g ∈ τ.ker by simp)] with x hx
    rw [← mul_inv_cancel_left g x, map_mul τ g, show τ (g⁻¹ * x) = 1 from hx, mul_one]
  · have h4 : (⋃ i, ⋃ j, (fun X : Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l) => X i j) '' Set.range τ).Finite :=
      Set.finite_iUnion fun i => Set.finite_iUnion fun j => h2.image _
    have := h4.to_subtype
    refine ⟨_, IntermediateField.finiteDimensional_adjoin (S := ⋃ i, ⋃ j, (fun X : Matrix (Fin k) (Fin k) (PadicAlgClosure₃ l) => X i j) '' Set.range τ)
      fun x _ => Algebra.IsIntegral.isIntegral x, fun g hg i j => IntermediateField.subset_adjoin _ _ ?_⟩
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, _, ⟨⟨g, hg⟩, rfl⟩, by rw [e ⟨g, hg⟩]⟩⟩

end PadicSections.G.FiniteImageExtension
