import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.LevelImages.SpanStable

noncomputable section

open Classical

namespace PadicSections.G.RelationsDeterminedByPoints

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.ScaledTranslates PadicSections.G.EigenspaceMonomials PadicSections.G.ScaledTranslatesNonzero PadicSections.G.ScaledTranslatesStable PadicSections.G.RelationExistence PadicSections.G.SectionSpanStability

variable {p h : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω}

theorem det_of (hF3 : F3) (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h)
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hm : 1 ≤ m) {W : AddSubgroup T.M} {β : T.M} {f : T.M → Ω}
    (hSy : IsSymmetricEigenSection k T l (l ^ (2 * m)) W β f) (hMi : IsStableMaximalIsotropic T (l ^ (2 * m)) W) {e : ℕ} (he : e.Prime)
    (hep : e ≠ p) (hel : e ≠ l) {ι : Type} (φ : ι → T.M → Ω)
    (hφ : ∀ i, φ i ∈ EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) e) {N' : ℕ} (c : Fin N' → T.M)
    (hc : Reps k T ((e ^ (jj h + 1)) ^ 2) c) (G : MvPolynomial ι (k0 K k Ω))
    (hG : G.IsHomogeneous (e ^ (2 * jj h)))
    (h0 : ∀ j, MvPolynomial.aeval (fun i => φ i (c j)) G = 0) :
    ∀ X, MvPolynomial.aeval (fun i => φ i X) G = 0 := by
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hν := PadicSections.G.PointSeparation₂.nu_two hl hm
  have hA0 : T.IsFixedOverSubfield (k0 K k Ω) (l ^ (2 * m) • β) := PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _
  set e' := e ^ (jj h + 1) with he'def
  have he' : 2 ≤ e' := le_trans he.two_le (Nat.le_self_pow (by omega) e)
  have hD1 : 1 ≤ e ^ (2 * jj h) := Nat.one_le_pow _ _ he.pos
  have hsq : e' ^ 2 = e ^ 2 * e ^ (2 * jj h) := by rw [he'def, ← pow_mul, ← pow_add]; ring_nf
  have H := hF3 p K k Ω hp hU h T hT l m W β f e' (k0 K k Ω) hl hlp hm hSy hMi
    (not_dvd_pow_of_prime_ne hp he hep _) (not_dvd_pow_of_prime_ne hl he hel _) he' hk0
  set V := Submodule.span (k0 K k Ω) (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) e') with hVdef
  set Fm : T.M → Ω := fun X => MvPolynomial.aeval (fun i => φ i X) G with hFm
  have hφ' : ∀ i, φ i ∈ PowerEigenvalueSections T (l ^ (2 * m)) W β f (k0 K k Ω) (e ^ 2) := fun i => by
    rw [← eigenSections_eq_degree_sq]; exact hφ i
  have hFV : Fm ∈ V := by
    have hG' : G.IsHomogeneous (e ^ (2 * jj h) - 1 + 1) := by rwa [Nat.sub_add_cancel hD1]
    have := hom_mem hS0a hp hU hT hk0 hMi hν hA0 (Nat.one_le_pow _ _ he.pos) φ hφ' _ G hG'
    rwa [Nat.sub_add_cancel hD1, ← hsq, ← eigenSections_eq_degree_sq] at this
  have h2 : 2 ≤ e' ^ 2 * l ^ (2 * m) := le_trans hν (Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2))
  have hA : T.IsFixedOverSubfield (k0 K k Ω) ((e' ^ 2 * l ^ (2 * m)) • β) := PadicSections.G.GaloisMultiplierEven.galoisFixed_nsmul₅ T hSy.1 _
  let U : Submodule (k0 K k Ω) (T.M → Ω) :=
    { carrier := {g | g ∈ V ∧ ∀ z ∈ T.TorsionPreimageSubgroup (e' ^ 2), g z = 0}
      add_mem' := fun {x y} hx hy => ⟨V.add_mem hx.1 hy.1, fun z hz => by
        simp only [Pi.add_apply, hx.2 z hz, hy.2 z hz, add_zero]⟩
      zero_mem' := ⟨V.zero_mem, fun z _ => rfl⟩
      smul_mem' := fun a x hx => ⟨V.smul_mem a hx.1, fun z hz => by
        simp only [Pi.smul_apply, hx.2 z hz, smul_zero]⟩ }
  have hUle : U ≤ V := fun g hg => hg.1
  have hUst : ∀ b ∈ T.TorsionPreimageSubgroup (e' ^ 2), T.IsFixedOverSubfield (k0 K k Ω) b → ∀ g ∈ U, T.Tr (e' ^ 2 * l ^ (2 * m)) b g ∈ U := by
    intro b hb hbF g hg
    refine ⟨span_stab (fun g hg => H.2.1 b hb hbF g hg) g hg.1, fun z hz => ?_⟩
    simp only [ThetaVarietyData.Tr]
    rw [hg.2 (z + b) ((T.TorsionPreimageSubgroup _).add_mem hz hb), zero_div]
  rcases H.2.2 U hUle hUst with hbot | htop
  · have hFU : Fm ∈ U := by
      refine ⟨hFV, fun z hz => ?_⟩
      obtain ⟨j, hy⟩ := hc.2 z hz
      have hsec := span_sec hS0d hp hU hT hk0 h2 hA (fun g hg => hg.1) Fm hFV
      have hper := ((hS0c p K k Ω hp hU h T hT _ hk0).1 _ _ 0 _ h2 hA (fun σ _ => smul_zero σ) hsec).2.2.2
      have := hper (c j) (z - c j) hy
      rw [show c j + (z - c j) = z by abel] at this
      rw [this]
      have hz0 : Fm (c j) = 0 := h0 j
      rw [hz0, mul_zero]
    rw [hbot] at hFU
    intro X
    have := congrFun ((Submodule.mem_bot _).1 hFU) X
    exact this
  · exfalso
    obtain ⟨X₀, hX₀⟩ := Function.ne_iff.1 hSy.2.2.2.1
    have hne : (fun Y => f Y ^ (e' ^ 2)) ≠ 0 := Function.ne_iff.2 ⟨X₀, pow_ne_zero _ hX₀⟩
    have hmem := PadicSections.G.SectionPowerEigenspace.pow_sq_mem_eigenSections hS0a hS0b hp hU hT hSy hMi hν hk0 hk0 le_rfl (e := e') (by omega)
    have hspan : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L →
        Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f (k0 K k Ω) e') =
          Submodule.span L (EigenSectionsOfSquareLevel T (l ^ (2 * m)) W β f L e') := fun L hL hkL =>
      PadicSections.G.BasePointFreeGenerators.span_eq hF3 hp hU hT hl hlp hm hSy hMi (not_dvd_pow_of_prime_ne hp he hep _) (not_dvd_pow_of_prime_ne hl he hel _) he' hL _
        (PadicSections.G.EigenspaceMonotone.eigenSections_base_subset hS0b hp hU hT (l := l) hSy.1 hν hk0 hL hkL (by omega))
        (fun b hb hbF => span_stab fun g hg => H.2.1 b hb hbF g hg) ⟨_, hmem, hne⟩
    obtain ⟨g, hg, hg0⟩ := PadicSections.G.BasePointFreeGenerators.exists_ne_zero_of_span_eq_eigenSections hS0a hS0b hS0c hp hU hT hSy hMi hν he' _ hspan 0
    have : g ∈ U := by rw [htop]; exact Submodule.subset_span hg
    exact hg0 (this.2 0 (T.TorsionPreimageSubgroup _).zero_mem)

end PadicSections.G.RelationsDeterminedByPoints
