import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.DerivationKernel

noncomputable section

namespace PadicSections.G.DerivationTranscendenceDegreeOne

open PadicSections.G.DerivationKernelIntermediateField

variable {k F M : Type} [Field k] [Field F] [Algebra k F] [Field M]

theorem kill (e : F →+* M) (D : F → M) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = e x * D y + e y * D x)
    (hk : ∀ c, D (algebraMap k F c) = 0) (s : Set F) (hs : ∀ t ∈ s, D t = 0)
    [Algebra.IsSeparable (IntermediateField.adjoin k s) F] : ∀ x, D x = 0 := by
  intro x
  have hle : IntermediateField.adjoin k s ≤ derivationKernelField₃ e D hadd hmul hk :=
    IntermediateField.adjoin_le_iff.mpr hs
  have hK0 : ∀ c : IntermediateField.adjoin k s, D c = 0 := fun c => hle c.2
  have hsep : (minpoly (IntermediateField.adjoin k s) x).Separable :=
    Algebra.IsSeparable.isSeparable _ x
  have h0 := minpoly.aeval (IntermediateField.adjoin k s) x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := d_aeval e D hadd hmul _ hK0 x (minpoly (IntermediateField.adjoin k s) x)
  rw [h0, d_zero D hadd] at this
  exact (mul_eq_zero.mp this.symm).resolve_left ((map_ne_zero e).mpr hd)

theorem trdeg_one (hF : PadicSections.B.IsFunField k F) : Algebra.trdeg k F = 1 := by
  obtain ⟨-, ⟨x, hx, hxa⟩, -⟩ := hF
  have hbx : IsTranscendenceBasis k ![x] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rw [show Set.range ![x] = {x} by simp]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 hxa
  simpa [eq_comm] using hbx.lift_cardinalMk_eq_trdeg

theorem der_one [IsAlgClosed k] (hF : PadicSections.B.IsFunField k F) (dr : Derivation k F F)
    (hdr : dr ≠ 0) (e : F →+* M) (D : F → M) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = e x * D y + e y * D x)
    (hk : ∀ c, D (algebraMap k F c) = 0) : ∃ b : M, ∀ x, D x = b * e (dr x) := by
  have : Algebra.EssFiniteType k F := IntermediateField.fg_top_iff.mp hF.1
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hc := hs.cardinalMk_eq_trdeg
  rw [trdeg_one hF, Cardinal.mk_fintype, Fintype.card_coe] at hc
  have hc' : s.card = 1 := by exact_mod_cast hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hc'
  rw [Finset.coe_singleton] at hsep
  have hdt : dr t ≠ 0 := by
    intro h
    apply hdr
    ext y
    have := kill (RingHom.id F) dr (fun a b => map_add dr a b)
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
      (fun c => dr.map_algebraMap c) {t} (by simpa using h) y
    simpa using this
  have het : e (dr t) ≠ 0 := (map_ne_zero e).mpr hdt
  refine ⟨D t / e (dr t), fun y => ?_⟩
  have := kill e (fun z => D z - D t / e (dr t) * e (dr z))
    (fun a b => by rw [hadd, map_add, map_add]; ring)
    (fun a b => by
      rw [hmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring)
    (fun c => by rw [hk, Derivation.map_algebraMap, map_zero, mul_zero, sub_zero])
    {t} (by simp only [Set.mem_singleton_iff, forall_eq]; field_simp; ring) y
  exact sub_eq_zero.mp this
