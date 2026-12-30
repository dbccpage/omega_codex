import Gln.ArtinConjecture.AllFields.GaloisPoints.ZariskiTangent
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DerivationsCharP.Main
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {R R' : Type} [CommRing R] [CommRing R'] {y z : Point R}

theorem Point.dim_congr (h : y.ker = z.ker) : y.dim = z.dim := by unfold Point.dim; rw [h]
theorem Point.dim_comap {g : R' →+* R} (hg : Function.Surjective g) (z : Point R) : (z.comap g).dim = z.dim := by
  have hker : RingHom.ker ((Ideal.Quotient.mk z.ker).comp g) = (z.comap g).ker := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]; rfl
  have e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (f := (Ideal.Quotient.mk z.ker).comp g) (Ideal.Quotient.mk_surjective.comp hg))
  unfold Point.dim
  rw [e.ringKrullDim]
theorem Point.exists_comap {g : R' →+* R} (hg : Function.Surjective g) (z : Point R') (h : RingHom.ker g ≤ z.ker) :
    ∃ y : Point R, y.comap g = z := by
  obtain ⟨f', hf'⟩ : ∃ f' : R →+* z.k, f'.comp g = z.f :=
    ⟨g.liftOfSurjective hg ⟨z.f, h⟩, g.liftOfRightInverse_comp _ _ _⟩
  refine ⟨⟨f'⟩, ?_⟩
  obtain ⟨f⟩ := z
  exact congrArg Point.mk hf'

variable [IsCNL R]
theorem Point.coe_dim (z : Point R) : ringKrullDim (R ⧸ z.ker) = z.dim := by
  obtain ⟨n, hn⟩ := ArtinAllFieldsProofs.CharPDerivations.exists_dim z.ker Ideal.IsPrime.ne_top'
  rw [Point.dim, hn]; rfl
theorem Point.dim_lt (h : y.ker < z.ker) : z.dim < y.dim := by
  obtain ⟨a, haz, hay⟩ := SetLike.exists_of_lt h
  have h1 := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor h.le) (Ideal.Quotient.factor_surjective h.le)
    (mem_nonZeroDivisors_of_ne_zero (x := Ideal.Quotient.mk y.ker a) fun e => hay (Ideal.Quotient.eq_zero_iff_mem.1 e))
    ((Ideal.Quotient.factor_mk h.le a).trans (Ideal.Quotient.eq_zero_iff_mem.2 haz))
  rw [coe_dim z, coe_dim y] at h1
  norm_cast at h1
theorem Point.dim_le (h : y.ker ≤ z.ker) : z.dim ≤ y.dim := h.eq_or_lt.elim (dim_congr · |>.ge) (dim_lt · |>.le)
theorem Point.exists_cut (y : Point R) (s : Finset R) (hs : ∀ a ∈ s, a ∈ maximalIdeal R) :
    ∃ z : Point R, y.ker ≤ z.ker ∧ (∀ a ∈ s, a ∈ z.ker) ∧ y.dim ≤ z.dim + s.card := by
  have hle : y.ker ⊔ Ideal.span (s : Set R) ≤ maximalIdeal R :=
    sup_le (le_maximalIdeal Ideal.IsPrime.ne_top') (Ideal.span_le.2 hs)
  obtain ⟨n, hn⟩ := ArtinAllFieldsProofs.CharPDerivations.exists_dim _ (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hle)
  obtain ⟨Q, hQ, hIQ, hnQ⟩ := ArtinAllFieldsProofs.CharPDerivations.exists_prime_dim hn.ge
  have h1 := ArtinAllFieldsProofs.CharPDerivations.dim_quot_le_add y.ker Ideal.IsPrime.ne_top' s hs
  rw [hn, coe_dim y] at h1
  have h2 : y.dim ≤ n + s.card := by exact_mod_cast h1
  have h3 : n ≤ (Point.ofPrime Q).dim := by
    have := coe_dim (Point.ofPrime Q)
    rw [Point.ker_ofPrime] at this
    rw [this] at hnQ
    exact_mod_cast hnQ
  refine ⟨Point.ofPrime Q, ?_, fun a ha => ?_, h2.trans (Nat.add_le_add_right h3 _)⟩
  · rw [Point.ker_ofPrime]; exact le_sup_left.trans hIQ
  · rw [Point.ker_ofPrime]; exact hIQ (le_sup_right (a := y.ker) (Ideal.subset_span ha))

variable [ResFin p R]
theorem finite_Der (hp : (p : R) ∈ z.ker) (s : Set R) : FiniteDimensional z.k (Der z.f s) :=
  ArtinAllFieldsProofs.CharPDerivations.finite_der hp s
theorem Point.tangentDim_anti (hp : (p : R) ∈ z.ker) {s s' : Set R} (h : s ⊆ s') : z.tangentDim s' ≤ z.tangentDim s := by
  have := finite_Der hp s
  exact Submodule.finrank_mono (ArtinAllFieldsProofs.CharPDerivations.der_mono h)
theorem Point.tangentDim_le_union (hp : (p : R) ∈ z.ker) (s : Set R) (a : Finset R) : z.tangentDim s ≤ z.tangentDim (s ∪ a) + a.card := by
  have := finite_Der hp s
  exact ArtinAllFieldsProofs.CharPDerivations.finrank_le_union a
variable (p) in
theorem openOn_tangentDim (s : Set R) (r : ℕ) : OpenOn (.span {(p : R)}) fun z => z.tangentDim s ≤ r := by
  obtain ⟨n, g, hg⟩ := ArtinAllFieldsProofs.CharPDerivations.exists_gen p R
  exact ArtinAllFieldsProofs.CharPDerivations.openOn_of_gen hg s r
theorem Point.tangentDim_ker (hp : (p : R) ∈ z.ker) : z.tangentDim z.ker = z.dim :=
  ArtinAllFieldsProofs.CharPDerivations.finrank_der_ker z hp (coe_dim z)
theorem Point.dim_le_tangentDim (hp : (p : R) ∈ y.ker) (h : y.ker ≤ z.ker) : y.dim ≤ z.tangentDim y.ker :=
  tangentDim_ker hp ▸ (openOn_tangentDim p y.ker _).of_le ((Ideal.span_singleton_le_iff_mem _).2 hp) h le_rfl

end ArtinAllFields.Gal
