import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.BoundedFunctionalLimit

noncomputable section
open Matrix
namespace PadicSections.G
open HE FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory InertiaGroupOfValuation

theorem exists_injective_mulVec_range_iff_mul_eq {k : Type} [Field k] {d : ℕ} (V : Submodule k (Fin d → k)) (F : Matrix (Fin d) (Fin d) k)
    (h : ∀ v ∈ V, Matrix.toLin' F v ∈ V) : ∃ (e : ℕ) (b : Matrix (Fin d) (Fin e) k) (A : Matrix (Fin e) (Fin e) k),
      Function.Injective b.mulVec ∧ (∀ v, v ∈ Set.range b.mulVec ↔ v ∈ V) ∧ F * b = b * A := by
  let E := (Module.finBasis k V).equivFun
  have hb : ∀ x, (LinearMap.toMatrix' (V.subtype ∘ₗ E.symm.toLinearMap)).mulVec x = (E.symm x).1 := fun x => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨_, LinearMap.toMatrix' (V.subtype ∘ₗ E.symm.toLinearMap),
    LinearMap.toMatrix' (E.toLinearMap ∘ₗ (Matrix.toLin' F).restrict h ∘ₗ E.symm.toLinearMap), fun x y e => ?_,
    fun v => ⟨?_, fun hv => ⟨E ⟨v, hv⟩, by rw [hb, E.symm_apply_apply]⟩⟩, Matrix.ext_iff_mulVec.2 fun x => ?_⟩
  · rw [hb, hb] at e; exact E.symm.injective (Subtype.ext e)
  · rintro ⟨x, rfl⟩; rw [hb]; exact (E.symm x).2
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb, hb, LinearMap.toMatrix'_mulVec]
    exact (congrArg Subtype.val (E.symm_apply_apply ((Matrix.toLin' F).restrict h (E.symm x)))).symm

section
variable {l p d : ℕ} [Fact l.Prime] {K : Type} [Field K] {H : Subgroup (GK K)} {s : ClosureValuationSubring K} {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d}
theorem exists_isY₂ (hf : IsMultiplicativeOn₄ H f) (h1 : fr p H s ∈ H) (h2 : ∀ a, fr p H s a ∈ s ↔ a ∈ s) : ∃ Y, IsInertiaInvariantRoots p H f s Y := by
  let V : Submodule (PadicAlgClosure₃ l) (Fin d → PadicAlgClosure₃ l) :=
    { carrier := {v | ∀ g ∈ H, InertAt g s → (f g).mulVec v = v}
      zero_mem' := fun _ _ _ => Matrix.mulVec_zero _
      add_mem' := fun hx hy g a b => by rw [Matrix.mulVec_add, hx g a b, hy g a b]
      smul_mem' := fun c x hx g a b => by rw [Matrix.mulVec_smul, hx g a b] }
  have h3 := H.inv_mem h1
  obtain ⟨e, b, A, a1, a2, a3⟩ := exists_injective_mulVec_range_iff_mul_eq V (f (fr p H s)⁻¹) fun v hv g a b => by
    have m := H.mul_mem (H.mul_mem (H.inv_mem h3) a) h3
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← hf.2 _ a _ h3,
      show g * (fr p H s)⁻¹ = (fr p H s)⁻¹ * ((fr p H s)⁻¹⁻¹ * g * (fr p H s)⁻¹) by group, hf.2 _ h3 _ m,
      ← Matrix.mulVec_mulVec, hv _ m (conj (stab_inv h2) b)]
  exact ⟨_, e, b, A, a1, a2, a3, rfl⟩

theorem ne_zero_of_isY (hf : IsMultiplicativeOn₄ H f) (h1 : fr p H s ∈ H) {Y : Multiset (PadicAlgClosure₃ l)} (h : IsInertiaInvariantRoots p H f s Y) : ∀ x ∈ Y, x ≠ 0 := by
  obtain ⟨e, b, A, hb, -, hA, rfl⟩ := h
  obtain ⟨hu, -⟩ := AveragedTraces.isUnit_and_mul_eq_mul_inv_of_intertwining (F := f (fr p H s)) hb
    (by rw [← hf.2 _ h1 _ (H.inv_mem h1), mul_inv_cancel, hf.1]) hA
  rintro x hx rfl
  obtain ⟨v, h0, hv⟩ := MatrixCongruenceSubgroups.eig hx
  exact h0 (Matrix.mulVec_injective_iff_isUnit.2 hu (by simpa using hv))

theorem hm_du (hf : IsMultiplicativeOn₄ H f) : IsMultiplicativeOn₄ H (du f) := ⟨by simp [du, hf.1], fun g hg h hh => by
  simp only [du]; rw [_root_.mul_inv_rev, hf.2 _ (H.inv_mem hh) _ (H.inv_mem hg), Matrix.transpose_mul]⟩
end

theorem duality_three_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.D3 := by
  classical
  rintro l p _ ka K _ _ _ ⟨hp, hlp, _, _, hK⟩ H s d f hH hs ⟨hf, hfc, -⟩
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
  obtain ⟨t, ht, hv⟩ := exists_uniformizer_valuation_zpow hK s hs
  obtain ⟨P, τ, hP, hτ, hn, hQ, hm, hS⟩ := Structure₂.str hl hlv t ht hv H hH
  have hPH : P ≤ H := hP.trans inf_le_left
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  obtain ⟨U, hU, -⟩ := BoundedFunctionalLimit.app (G := H) ⟨⟨fun a => f a, hf.1⟩, fun a b => hf.2 _ a.2 _ b.2⟩ hfc.restrict
  let N : Subgroup P := U.toSubgroup.comap (Subgroup.inclusion hPH)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have : Finite (H ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : N.FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let _ : Fintype (P ⧸ N) := Fintype.ofFinite _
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
  obtain ⟨Y, hY⟩ := exists_isY₂ hf hφH hφ.2.1
  obtain ⟨Yv, hYv⟩ := exists_isY₂ hdf hφH hφ.2.1
  refine ⟨Y, Yv, hY, hYv, ?_, fun h => (Multiset.mem_add.1 h).elim (fun h => ne_zero_of_isY hf hφH hY 0 h rfl)
    fun h => ne_zero_of_isY hdf hφH hYv 0 h rfl⟩
  obtain ⟨e, b, A, hb, hr, hA, rfl⟩ := hY
  obtain ⟨e', b', A', hb', hr', hA', rfl⟩ := hYv
  have hm := AveragedTraces.core (Q := 1) hPH hτ.1 H.one_mem (fun g hg a ha => by
      rcases hg with rfl | rfl
      · exact ⟨hn g hτ.1 hτ.2.1 a ha, by simpa using hn g⁻¹ (H.inv_mem hτ.1) (stab_inv hτ.2.1) a ha⟩
      · simpa using ha)
    (by simp) (fun x : P ⧸ N => x.out) _ (inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) hf
    (fun a ha => AveragedTraces.avg N F hF ⟨a, ha⟩)
    b 1 hb (fun v => by
      rw [hr, ← AveragedTraces.fix hHc inf_le_left hP hτ hS hf hfc v]
      exact ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩)
    (by simp [hf.1])
    b' 1 hb' (fun v => by
      have := AveragedTraces.fix hHc inf_le_left hP (inv_mem hτ) (fun S h1 h2 h3 => hS S h1 h2 (inv_mem_iff.1 h3)) hdf hdc v
      rw [hr']
      refine Iff.trans ⟨fun h g hg => h g hg.1 hg.2, fun h g h1 h2 => h g ⟨h1, h2⟩⟩ (this.trans ?_)
      simp only [du, inv_inv]
      exact and_congr_left' ⟨fun h g hg => by simpa only [inv_inv] using h g⁻¹ (P.inv_mem hg),
        fun h g hg => h g⁻¹ (P.inv_mem hg)⟩)
    (by simp [hf.1])
  simp only [Finset.sum_range_one, pow_zero, one_mul, sub_self, Finset.sum_const_zero, Matrix.trace_one, Nat.cast_one] at hm
  rw [IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,
    Matrix.charpoly_natDegree_eq_dim]
  exact (Nat.cast_injective (sub_eq_zero.1 hm.symm)).symm

end PadicSections.G
