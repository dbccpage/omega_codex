import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.AlgebraicElementsAtPlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.ProfiniteNormalisers

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {K : Type} [Field K] [Algebra k K] {Ω : Type} [Field Ω] [Algebra K Ω]
  [Algebra (RatFunc K) Ω] {ι : Kb k →+* Ω} {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N}
  {M : ℕ+} {l : E → ZMod M}

omit [TopologicalSpace E] [IsTopologicalGroup E] [Algebra (RatFunc K) Ω] in
theorem lc_alg (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)) (z : Kb k) :
    IsAlgebraic K (ι z) := by
  obtain ⟨p, hp0, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) z
  refine ⟨p.map (algebraMap k K), Polynomial.map_ne_zero hp0, ?_⟩
  have hc : (algebraMap K Ω).comp (algebraMap k K) = ι.comp (algebraMap k (Kb k)) :=
    RingHom.ext fun c => (hι c).symm
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpz,
    map_zero]

def lc_chi (π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N) (l : E → ZMod M) (γ : Ω ≃ₐ[RatFunc K] Ω) : ZMod M :=
  l (Quotient.out (π γ))

variable (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c))
  (hpr : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (e : E), π γ = (e : E ⧸ N) → ∀ z : Kb k, ι (pr e z) = γ (ι z))
include hι hpr

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem lc_ker {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : γ ∈ Geo K Ω) {e : E} (he : π γ = e) : e ∈ pr.ker := by
  rw [MonoidHom.mem_ker]
  refine AlgEquiv.ext fun z => ι.injective ?_
  rw [hpr γ e he z, AlgEquiv.one_apply]
  exact hγ _ (lc_alg hι z)

omit [IsTopologicalGroup E] in
theorem lc_chi_eq (hl : IsCharacterModOn pr.ker M l) (hN : ∀ u ∈ N, l u = 0) {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : γ ∈ Geo K Ω)
    {e : E} (he : π γ = e) : lc_chi π l γ = l e := by
  have ho : ((Quotient.out (π γ) : E) : E ⧸ N) = π γ := QuotientGroup.out_eq' _
  have h1 := lc_ker hι hpr hγ ho.symm
  have h2 := lc_ker hι hpr hγ he
  have h3 : (Quotient.out (π γ))⁻¹ * e ∈ N := QuotientGroup.eq.1 (ho.trans he)
  have := hl.2 _ h1 _ (pr.ker.mul_mem (pr.ker.inv_mem h1) h2)
  rw [mul_inv_cancel_left] at this
  unfold lc_chi
  rw [this, hN _ h3, add_zero]

omit [IsTopologicalGroup E] in
theorem lc_chi_add (hl : IsCharacterModOn pr.ker M l) (hN : ∀ u ∈ N, l u = 0) {u v : Ω ≃ₐ[RatFunc K] Ω}
    (hu : u ∈ Geo K Ω) (hv : v ∈ Geo K Ω) : lc_chi π l (u * v) = lc_chi π l u + lc_chi π l v := by
  rw [lc_chi_eq hι hpr hl hN ((Geo K Ω).mul_mem hu hv) (e := Quotient.out (π u) * Quotient.out (π v))
    (by rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', map_mul])]
  exact hl.2 _ (lc_ker hι hpr hu (QuotientGroup.out_eq' _).symm) _ (lc_ker hι hpr hv (QuotientGroup.out_eq' _).symm)

theorem isCharacterModOn_lineCharacter [CompactSpace E] [TotallyDisconnectedSpace E] (hc : Continuous π) (hl : IsCharacterModOn pr.ker M l)
    (hN : ∀ u ∈ N, l u = 0) : IsCharacterModOn (Geo K Ω) M (lc_chi π l) := by
  refine ⟨?_, fun u hu v hv => lc_chi_add hι hpr hl hN hu hv⟩
  obtain ⟨N0, -, hN0o, hN0⟩ := exists_open_normal_character_eq_zero hl
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  let V : Set (Ω ≃ₐ[RatFunc K] Ω) := π ⁻¹' ((QuotientGroup.mk : E → E ⧸ N) '' N0)
  have hV : IsOpen V := (QuotientGroup.isOpenMap_coe _ hN0o).preimage hc
  refine ⟨{u | (g : Ω ≃ₐ[RatFunc K] Ω)⁻¹ * u ∈ V}, hV.preimage (by fun_prop), ?_, ?_⟩
  · show (g : Ω ≃ₐ[RatFunc K] Ω)⁻¹ * g ∈ V
    rw [inv_mul_cancel]
    exact ⟨1, N0.one_mem, by rw [map_one]; rfl⟩
  · rintro u ⟨n, hn, hn'⟩
    have hgu : (g : Ω ≃ₐ[RatFunc K] Ω)⁻¹ * u ∈ Geo K Ω := (Geo K Ω).mul_mem ((Geo K Ω).inv_mem g.2) u.2
    have h0 : lc_chi π l ((g : Ω ≃ₐ[RatFunc K] Ω)⁻¹ * u) = 0 := by
      rw [lc_chi_eq hι hpr hl hN hgu hn'.symm]
      exact hN0 n (lc_ker hι hpr hgu hn'.symm) hn
    have := lc_chi_add hι hpr hl hN g.2 hgu
    rw [mul_inv_cancel_left, h0, add_zero] at this
    exact this

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
