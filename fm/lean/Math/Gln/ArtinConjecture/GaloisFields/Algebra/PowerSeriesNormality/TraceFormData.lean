import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.TraceInGenericBasis

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesExtensionFlat
open nonZeroDivisors

attribute [local instance] FractionRing.liftAlgebra

theorem exists_basis_trace_form_data {S T : Type} [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [CommRing T] [IsDomain T]
    [IsIntegrallyClosed T] [Algebra S T] [Module.Finite S T] [FaithfulSMul S T]
    [CharZero (FractionRing S)] :
    ∃ (n : ℕ) (e : Fin n → T) (s0 : S) (C : T → Fin n → S) (m : Matrix (Fin n) (Fin n) S),
      s0 ≠ 0 ∧ (∀ t, s0 • t = ∑ k, C t k • e k) ∧
      (∀ a : Fin n → S, (∑ k, a k • e k) = 0 → a = 0) ∧
      m.det ≠ 0 ∧ (∀ i j, s0 * m i j = ∑ l, C (e i * e j * e l) l) := by
  classical
  haveI : Module.IsTorsionFree S T := by
    refine ⟨fun r hr t t' htt => ?_⟩
    have hr0 : algebraMap S T r ≠ 0 := by
      intro h0
      exact hr.ne_zero ((FaithfulSMul.algebraMap_injective S T) (by rw [h0, map_zero]))
    simp only [Algebra.smul_def] at htt
    exact mul_left_cancel₀ hr0 htt
  let K := FractionRing S
  let L := FractionRing T
  haveI : IsIntegralClosure T S L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  haveI : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing S T ..
  haveI : IsLocalization (Algebra.algebraMapSubmonoid T S⁰) L :=
    IsIntegralClosure.isLocalization _ K _ _
  haveI : FiniteDimensional K L := .of_isLocalization S T S⁰
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨s, b0, hb0⟩ := FiniteDimensional.exists_is_basis_integral S K L
  let n := Fintype.card s
  let b : Module.Basis (Fin n) K L := b0.reindex (Fintype.equivFin s)
  have hb : ∀ i, IsIntegral S (b i) := fun i => by simp [b, hb0]
  have he : ∀ i, ∃ t : T, algebraMap T L t = b i := fun i => IsIntegralClosure.isIntegral_iff.1 (hb i)
  choose e he using he
  have hTL : ∀ (a : S) (t : T), algebraMap T L (a • t) = algebraMap S K a • algebraMap T L t := by
    intro a t
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply]
  have hinjT : Function.Injective (algebraMap T L) := IsFractionRing.injective T L
  have hinjS : Function.Injective (algebraMap S K) := IsFractionRing.injective S K
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := S) (M := T)
  obtain ⟨⟨s0, hs0⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finset (R := S) S⁰
    ((G ×ˢ (Finset.univ : Finset (Fin n))).image (fun p => b.repr (algebraMap T L p.1) p.2))
  have hs00 : s0 ≠ 0 := nonZeroDivisors.ne_zero hs0
  have hP : ∀ t : T, ∃ c : Fin n → S, s0 • t = ∑ k, c k • e k := by
    intro t
    have ht : t ∈ Submodule.span S (G : Set T) := by rw [hG]; trivial
    induction ht using Submodule.span_induction with
    | mem g hg =>
      have hc : ∀ k, ∃ c : S, algebraMap S K c = s0 • b.repr (algebraMap T L g) k := by
        intro k
        exact hint _ (Finset.mem_image.2 ⟨(g, k), Finset.mem_product.2 ⟨hg, Finset.mem_univ _⟩, rfl⟩)
      choose c hc using hc
      refine ⟨c, hinjT ?_⟩
      rw [hTL, map_sum]
      conv_lhs => rw [← b.sum_repr (algebraMap T L g), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hTL, he, hc, smul_smul]
      congr 1
      rw [Algebra.smul_def]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨cx, hx⟩ := hx
      obtain ⟨cy, hy⟩ := hy
      exact ⟨cx + cy, by simp [smul_add, hx, hy, add_smul, Finset.sum_add_distrib]⟩
    | smul a x _ hx =>
      obtain ⟨cx, hx⟩ := hx
      exact ⟨a • cx, by rw [smul_comm, hx, Finset.smul_sum]; simp [smul_smul]⟩
  choose C hC using hP
  have hli : ∀ a : Fin n → S, (∑ k, a k • e k) = 0 → a = 0 := by
    intro a ha
    have h1 := congrArg (algebraMap T L) ha
    rw [map_sum, map_zero] at h1
    simp only [hTL, he] at h1
    have h2 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ h1
    funext k
    exact hinjS (by rw [h2 k, Pi.zero_apply, map_zero])
  let m : Matrix (Fin n) (Fin n) S := fun i j => Algebra.intTrace S T (e i * e j)
  have hm : ∀ i j, algebraMap S K (m i j) = Algebra.trace K L (b i * b j) := by
    intro i j
    rw [← he, ← he, ← map_mul]
    exact Algebra.algebraMap_intTrace_fractionRing _
  have hdet : m.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis K b
    rw [Algebra.discr_def]
    have : Algebra.traceMatrix K b = m.map (algebraMap S K) := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.map_apply, hm]
    rw [this]
    show ((algebraMap S K).mapMatrix m).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  refine ⟨n, e, s0, C, m, hs00, hC, hli, hdet, fun i j => hinjS ?_⟩
  have hf := trace_formula b (algebraMap T L) (algebraMap S K)
    (fun a => by rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    e (fun i => (he i).symm) s0 (fun h0 => hs00 (hinjS (by rw [h0, map_zero]))) C hC (e i * e j)
  have hne : algebraMap S K s0 ≠ 0 := fun h0 => hs00 (hinjS (by rw [h0, map_zero]))
  rw [map_mul, hm, ← he, ← he, ← map_mul, hf, mul_div_cancel₀ _ hne]

end ArtinGaloisProofs.PowerSeriesExtensionFlat
