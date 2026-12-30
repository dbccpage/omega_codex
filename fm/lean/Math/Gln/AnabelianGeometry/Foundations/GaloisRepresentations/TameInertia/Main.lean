import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.Structure
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.AveragedTraces
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Lemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section
open Matrix
namespace PadicSections.G
open HE FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory InertiaGroupOfValuation

theorem exists_uniformizer_valuation_zpow {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (s : ClosureValuationSubring K) (hs : s ≠ ⊤) : ∃ t : K, t ≠ 0 ∧ ∀ c : K, c ≠ 0 →
      ∃ z : ℤ, s.valuation (algebraMap K (Cl K) c) = s.valuation (algebraMap K (Cl K) t) ^ z := by
  let V : B.HPlace ka K := ⟨below s, algebraMap_finite_mem_below s, below_ne_top₂ s hs⟩
  obtain ⟨⟨t, ht, hn⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hK V
  have h0 : t ≠ 0 := fun h => B.Voc_unif_ne_zero V ht (by simp [h])
  refine ⟨t, h0, fun c hc => ?_⟩
  obtain ⟨z, hz⟩ := hn c hc
  have he : (below s).valuation.IsEquiv (s.valuation.comap (algebraMap K (Cl K))) :=
    Valuation.isEquiv_of_val_le_one fun x => by
      rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]; rfl
  rw [← map_zpow₀] at hz
  have := he.eq_iff.1 hz
  exact ⟨z, by simpa using this⟩

theorem tameInertia_lemma_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.D2 := by
  classical
  rintro l p _ ka K _ _ _ ⟨hp, hlp, _, _, hK⟩ H U s k hH hs hk
  have := Fact.mk hp
  have hl : l.Prime := Fact.out
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have hHc := H.isClosed_of_isOpen hH
  have hlv : s.valuation (l : Cl K) = 1 := by
    have h1 : (l : ZMod p) ≠ 0 := fun h => hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1
      ((ZMod.natCast_eq_zero_iff l p).1 h)).symm
    refine root_val (N := p - 1) (by have := hp.two_le; omega) ?_
    simpa using congrArg (ZMod.castHom (dvd_refl p) (Cl K)) (ZMod.pow_card_sub_one_eq_one h1)
  obtain ⟨hφH, hφ⟩ : fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) := by
    obtain ⟨n, -, g, hg⟩ := PlaceFrobeniusOrbits.frEx p hK s hs
    obtain ⟨N, hN, hgN⟩ := Structure₂.pow_mem H hH g
    exact Classical.epsilon_spec (p := fun g => g ∈ H ∧ Fr p g s (dg p H s))
      (Nat.sInf_mem (s := {n | ∃ g ∈ H, Fr p g s n}) ⟨_, _, hgN, FunctionFieldLFunctionRoots₂.isFrobenius_pow hg N (by omega)⟩)
  have hφk := FunctionFieldLFunctionRoots₂.isFrobenius_pow hφ k hk
  have hφkH := H.pow_mem hφH k
  obtain ⟨t, ht, hv⟩ := exists_uniformizer_valuation_zpow hK s hs
  obtain ⟨P, τ, hP, hτ, hn, hQ, hm, hS⟩ := Structure₂.str hl hlv t ht hv H hH
  have hPH : P ≤ H := hP.trans inf_le_left
  let N : Subgroup P := U.toSubgroup.comap (Subgroup.inclusion hPH)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have : Finite (H ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : N.FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
  have hcard : ¬ l ∣ Fintype.card (P ⧸ N) := AveragedTraces.card N fun a => by
    obtain ⟨m, h1, u, hu, e⟩ := hm a a.2 (Subtype.val '' (U : Set H))
      ((hH.isOpenMap_subtype_val _ U.isOpen).mem_nhds ⟨1, U.toSubgroup.one_mem, rfl⟩)
    refine ⟨m, h1, ?_⟩
    show Subgroup.inclusion hPH (a ^ m) ∈ U.toSubgroup
    rw [show Subgroup.inclusion hPH (a ^ m) = u from Subtype.ext e.symm]; exact hu
  obtain ⟨c, hc⟩ := AveragedTraces.unit hcard
  set Q := p ^ (dg p H s * k) with hQd
  obtain ⟨q, hq⟩ := AveragedTraces.unit (l := l) (n := Q) fun h =>
    hlp ((Nat.prime_dvd_prime_iff_eq hl hp).1 (hl.dvd_of_dvd_pow h))
  set φ := fr p H s ^ k with hφd
  refine ⟨∑ x : P ⧸ N, (Finsupp.single (φ * x.out) (q * c) -
    ∑ i ∈ Finset.range Q, Finsupp.single (τ ^ i * φ * x.out) (q * c)), ?_, ?_⟩
  · refine (Finsupp.mem_supported (PadicAlgClosureIntegers₅ l) _).1 (sum_mem fun x _ => sub_mem ?_ (sum_mem fun i _ => ?_))
    · exact Finsupp.single_mem_supported _ _ (H.mul_mem hφkH (hPH x.out.2))
    · exact Finsupp.single_mem_supported _ _ (H.mul_mem (H.mul_mem (H.pow_mem hτ.1 i) hφkH) (hPH x.out.2))
  rintro d f Y Yv ⟨hf, hfc, -⟩ hU ⟨e, b, A, hb, hr, hA, rfl⟩ ⟨e', b', A', hb', hr', hA', rfl⟩
  let F : P →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) :=
    { toFun := fun a => f a, map_one' := hf.1, map_mul' := fun a b => hf.2 _ (hPH a.2) _ (hPH b.2) }
  have hF : N ≤ F.ker := fun a ha => by
    have hUa := hU (Subgroup.inclusion hPH a) ha
    refine MonoidHom.mem_ker.2 (TopologicallyUnipotent.kill (f a) hUa fun W hW => ?_)
    rw [← hf.1] at hW
    obtain ⟨m, h1, h2⟩ := hm a a.2 (f ⁻¹' W) ((hfc.continuousAt (hH.mem_nhds H.one_mem)).preimage_mem_nhds hW)
    exact ⟨m, h1, by rw [← AveragedTraces.hpow hf (hPH a.2)]; exact h2⟩
  have hdf : IsMultiplicativeOn₄ H (du f) := ⟨by simp [du, hf.1], fun g hg h hh => by
    simp only [du]; rw [_root_.mul_inv_rev, hf.2 _ (H.inv_mem hh) _ (H.inv_mem hg), Matrix.transpose_mul]⟩
  have hdc : ContinuousOn (du f) H := by
    have c1 : Continuous fun X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) => Xᵀ := continuous_id.matrix_transpose
    have c2 : ContinuousOn (fun g : GK K => f g⁻¹) H :=
      hfc.comp (f := fun g : GK K => g⁻¹) continuous_inv.continuousOn fun g hg => H.inv_mem hg
    exact c1.comp_continuousOn c2
  obtain ⟨hu, hAi⟩ := AveragedTraces.isUnit_and_mul_eq_mul_inv_of_intertwining (F := f (fr p H s)) hb
    (by rw [← hf.2 _ hφH _ (H.inv_mem hφH), mul_inv_cancel, hf.1]) hA
  have hm := AveragedTraces.core hPH hτ.1 hφkH (fun g hg a ha => by
      obtain ⟨h1, h2⟩ : g ∈ H ∧ ∀ a, g a ∈ s ↔ a ∈ s := by
        rcases hg with rfl | rfl
        exacts [⟨hτ.1, hτ.2.1⟩, ⟨hφkH, hφk.2.1⟩]
      exact ⟨hn g h1 h2 a ha, by simpa using hn g⁻¹ (H.inv_mem h1) (stab_inv h2) a ha⟩)
    (hQ φ hφkH p _ hφk) (fun x : P ⧸ N => x.out) c hc hf (fun a ha => AveragedTraces.avg N F hF ⟨a, ha⟩)
    b (A⁻¹ ^ k) hb (fun v => by
      rw [hr, ← AveragedTraces.fix hHc inf_le_left hP hτ hS hf hfc v]
      exact ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩)
    (by rw [hφd, AveragedTraces.hpow hf hφH]; exact AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq hAi k)
    b' (A' ^ k) hb' (fun v => by
      have := AveragedTraces.fix hHc inf_le_left hP (inv_mem hτ) (fun S h1 h2 h3 => hS S h1 h2 (inv_mem_iff.1 h3)) hdf hdc v
      rw [hr']
      refine Iff.trans ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩ (this.trans ?_)
      simp only [du, inv_inv]
      exact and_congr_left' ⟨fun h g hg => by simpa only [inv_inv] using h g⁻¹ (P.inv_mem hg),
        fun h g hg => h g⁻¹ (P.inv_mem hg)⟩)
    (by
      rw [hφd, AveragedTraces.hpow hf hφH, Matrix.transpose_pow]
      exact AveragedTraces.pow_mul_eq_mul_pow_of_mul_eq (by simpa only [du, inv_inv] using hA') k)
  rw [← TopologicallyUnipotent.roots_inv A hu, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ k hk, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ k hk, ← Nat.cast_pow, ← hQd,
    ← eq_inv_of_mul_eq_one_left hq]
  rw [← hQd] at hm
  have e1 : ∀ w : GK K →₀ PadicAlgClosureIntegers₅ l, (w.sum fun g c => (c : PadicAlgClosure₃ l) * (f g).trace) =
      Finsupp.linearCombination (PadicAlgClosureIntegers₅ l) (fun g => (f g).trace) w := fun w => rfl
  have e2 : ∀ x : PadicAlgClosure₃ l, (q * c) • x = q * (c * x) := fun x => mul_assoc (q : PadicAlgClosure₃ l) c x
  simp only [e1, map_sum, map_sub, Finsupp.linearCombination_single, e2]
  simp only [← Finset.mul_sum _ _ (q : PadicAlgClosure₃ l), ← mul_sub (q : PadicAlgClosure₃ l)]
  rw [hm, mul_sub, ← mul_assoc, hq, one_mul]

end PadicSections.G
