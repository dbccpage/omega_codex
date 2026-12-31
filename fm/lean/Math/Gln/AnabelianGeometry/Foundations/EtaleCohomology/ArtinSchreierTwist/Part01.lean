import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.TraceDualBasis
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusCounts.FixedPointPushforward
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution FrobeniusCount.FixedPointPushforward
namespace ArtinSchreierTwistExtensionByZero
variable {ka kb σ τ : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A]
theorem cg {Λ : Subring (PadicAlgCl l)} {h h' : ℕ → (σ → kb) → PadicAlgCl l}
    (e : ∀ n, 1 ≤ n → ∀ z, (∀ i, z i ^ Nat.card ka ^ n = z i) → h' n z = h n z) (H : LocalSystemEquidistribution.IsGenericallySystemCombination ka Λ h) : LocalSystemEquidistribution.IsGenericallySystemCombination ka Λ h' := by
  intro I _
  obtain ⟨a, h1, L, h2, h3⟩ := H I
  exact ⟨a, h1, L, h2, fun n hn z hz => (e n hn _ fun i => hz.2 _).trans (h3 n hn z hz)⟩
theorem fx [Finite ka] {n : ℕ} {z : σ → kb} (h : ∀ i, z i ^ Nat.card ka ^ n = z i) (P : MvPolynomial σ ka) : aeval z P ^ Nat.card ka ^ n = aeval z P := by
  have := Fintype.ofFinite ka
  have e : ∀ x : kb, (FiniteField.frobeniusAlgHom ka kb ^ n) x = x ^ Nat.card ka ^ n := fun x => by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
  rw [← e, ← AlgHom.comp_apply, comp_aeval]
  simp only [e, h]
theorem art (hA : TeichmullerTraceCharacters) (hb : Base ka kb l) [Finite σ] (ψ : AddChar kb (LadicAlgebraicClosure₂ l)) (P : MvPolynomial σ ka) :
    LocalSystemEquidistribution.IsGenericallySystemCombination ka ⊥ fun n (z : σ → kb) => ψ (∑ i ∈ Finset.range n, aeval z P ^ Nat.card ka ^ i) := by
  have := hb.1
  obtain ⟨p, hp⟩ := CharP.exists ka
  have : Fact p.Prime := ⟨CharP.char_is_prime ka p⟩
  have : CharP kb p := charP_of_injective_algebraMap (algebraMap ka kb).injective p
  obtain ⟨f, e, d, hq, H⟩ := TraceDualBasis₂.dual (ka := ka) (kb := kb) p
  refine cg (fun n _ z hz => ?_) (hA ka kb σ l p f ⊥ (List.ofFn fun j => ((ψ.mulShift (algebraMap ka kb (e j))).compAddMonoidHom
    (WittVector.constantCoeff (p := p)).toAddMonoidHom, C (d j) * P)) hb hq fun x hx => ?_)
  · rw [H n _ (fx hz P), List.map_ofFn, List.prod_ofFn]
    refine (map_prod ψ.toMonoidHom (fun j => Multiplicative.ofAdd _) _).trans (Finset.prod_congr rfl fun j _ => ?_)
    simp [map_sum, WittVector.teichmuller_coeff_zero, -map_pow]; rfl
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact ⟨1, fun w => by rw [AddChar.compAddMonoidHom_apply, map_nsmul]; simp⟩
omit [IsDomain A] in
theorem inj {π : MvPolynomial σ ka →ₐ[ka] A} (hπ : Function.Surjective π) : Function.Injective fun (z : A →ₐ[ka] kb) i => z (π (X i)) := fun z z' h => by
  have : z.comp π = z'.comp π := algHom_ext (congrFun h)
  ext x
  obtain ⟨x, rfl⟩ := hπ x
  exact DFunLike.congr_fun this x
theorem ext0 (hp : Pts) (hPu : Pull) (hL : Lin) (hN : LocalSystemEquidistribution.Nrm) (hb : Base ka kb l) [Finite τ] {π : MvPolynomial σ ka →ₐ[ka] A} (hπ : Function.Surjective π)
    (h : Nice ka A 1) {R : LadicGaloisSystem l A} (hR : R.IsNormalizedPureSystem ka kb 1) (e : σ → τ) :
    LocalSystemEquidistribution.IsGenericallySystemCombination ka ⊥ fun n (w : τ → kb) => ∑ᶠ (z : A →ₐ[ka] kb) (_ : (fun i => z (π (X i))) = w ∘ e), R.tr n z := by
  intro I _
  let g := (Ideal.Quotient.mkₐ ka I).comp (rename e)
  have k := (hp ka kb l (MvPolynomial τ ka ⧸ I) hb inferInstance).1
  by_cases c : ∀ P, π P = 0 → g P = 0
  · obtain ⟨b, -, b2, -⟩ := k 1 one_ne_zero
    let u : A →ₐ[ka] _ := (Ideal.Quotient.liftₐ (RingHom.ker π) g c).comp (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom
    have hu : ∀ P, u (π P) = g P := fun P => by
      have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π P) = Ideal.Quotient.mk _ P := (AlgEquiv.symm_apply_eq _).2 rfl
      exact congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) g c) this
    obtain ⟨h1, L, h2, h3⟩ := constructible_trace_comp hp hPu hL hN hb u h b2 (by simp) hR ⊥
    refine ⟨b, h1, L, h2, fun n hn z hz => Eq.trans ?_ (h3 n hn z hz)⟩
    have : (fun i => z (Ideal.Quotient.mk I (X i))) ∘ e = fun i => z.comp u (π (X i)) := funext fun i => by simp [hu, g]
    simp only [this, (inj hπ).eq_iff]
    exact finsum_cond_eq_left
  · push Not at c
    obtain ⟨P, c1, c2⟩ := c
    obtain ⟨b, b1, b2, -⟩ := k _ c2
    refine ⟨b, b2, [], by simp, fun n hn z hz => ?_⟩
    have : ∀ y : A →ₐ[ka] kb, ¬ (fun i => y (π (X i))) = (fun i => z (Ideal.Quotient.mk I (X i))) ∘ e := fun y hy => by
      have : y.comp π = z.comp g := algHom_ext fun i => by simpa [g] using congrFun hy i
      have := DFunLike.congr_fun this P
      rw [AlgHom.comp_apply, c1, map_zero, AlgHom.comp_apply] at this
      exact hz.1 (zero_dvd_iff.1 (this ▸ map_dvd z b1))
    simp [this]
end ArtinSchreierTwistExtensionByZero
open ArtinSchreierTwistExtensionByZero in
theorem artinSchreierTwistExtensionByZero_main : Pts → Pull → Lin → Nrm → TeichmullerTraceCharacters → RPush → F2 := by
  intro hp hPu hL hN hA hR ka kb _ _ _ l _ A _ _ _ R f ψ io hb h _ hm _
  have := hb.1
  obtain ⟨m, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h.2.1
  obtain ⟨P, rfl⟩ := hπ f
  have ae : ∀ (z : A →ₐ[ka] kb) Q, aeval (fun i => z (π (X i))) Q = z (π Q) := fun z Q => (DFunLike.congr_fun (aeval_unique (z.comp π)) Q).symm
  refine cg (fun n hn t ht => ?_) (blk hR hb (σ := Unit) (τ := Fin m) (fun n w => (∑ᶠ (z : A →ₐ[ka] kb) (_ : (fun i => z (π (X i))) = w ∘ Sum.inr), R.tr n z) *
    ψ (∑ i ∈ Finset.range n, (w (Sum.inl ()) * aeval (w ∘ Sum.inr) P) ^ Nat.card ka ^ i)) fun ρ _ e => ?_)
  · have i := inj (kb := kb) hπ
    simp only [Sum.elim_comp_inr, Sum.elim_inl]
    refine Eq.trans ?_ (finsum_mem_inter_support_eq' _ ((fun (z : A →ₐ[ka] kb) i => z (π (X i))) '' RationalPointsOfBasicOpen ka kb (1 : A) n) {w | _} fun w hw => ?_)
    · rw [finsum_mem_image i.injOn]
      refine finsum_mem_congr rfl fun z _ => ?_
      simp only [i.eq_iff, ae]
      rw [finsum_cond_eq_left]
    · obtain ⟨z, rfl⟩ : ∃ z : A →ₐ[ka] kb, (fun i => z (π (X i))) = w := by
        by_contra! c
        exact hw (by simp [c])
      rw [i.mem_set_image]
      refine ⟨fun hz => funext fun j => hz.2 _, fun hz => ⟨by simp, fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := hπ x
      rw [← ae]; exact fx (congrFun hz) x
  · refine cg (fun n _ w _ => ?_) ((hR ka kb ρ l ⊥ hb).2 _ _ 1 1 (ext0 hp hPu hL hN hb hπ h hm (e ∘ Sum.inr))
      (art hA hb ψ (X (e (Sum.inl ())) * rename (e ∘ Sum.inr) P)) one_ne_zero isAlgebraic_one).2.1
    simp only [Pi.mul_apply, map_mul, aeval_X, aeval_rename]
    rfl
end PadicSections.G.PurityGeneralLinear
