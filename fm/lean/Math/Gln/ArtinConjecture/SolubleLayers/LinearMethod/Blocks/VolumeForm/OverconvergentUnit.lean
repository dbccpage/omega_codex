import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Integrality.MaximumPrinciple
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.IwasawaVolume
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

namespace VolumeFormIntegrality
open IsLocalRing
variable {α Λ : Type} [CommRing Λ] {l : Filter α}

theorem exists_lim [UniformSpace Λ] [IsUniformAddGroup Λ] [CompleteSpace Λ] [l.NeBot] (f : α → Λ)
    (h : Tendsto (fun x : α × α => f x.1 - f x.2) (l ×ˢ l) (𝓝 0)) : ∃ v, Tendsto f l (𝓝 v) :=
  CompleteSpace.complete ((IsUniformAddGroup.cauchy_map_iff_tendsto l f).2 ⟨‹_›, h⟩)

theorem adic [t : TopologicalSpace Λ] {I : Ideal Λ} [c : IsAdicComplete I Λ] (h : IsAdic I) [l.NeBot] (f : α → Λ)
    (k : Tendsto (fun x : α × α => f x.1 - f x.2) (l ×ˢ l) (𝓝 0)) : IsTopologicalRing Λ ∧ ∃ v, Tendsto f l (𝓝 v) := by
  obtain rfl : t = _ := h
  let _ : WithIdeal Λ := ⟨I⟩
  have := ((IsAdic.isAdicComplete_iff (I := I) rfl).1 c).1
  exact ⟨(inferInstance : IsTopologicalRing Λ), exists_lim f k⟩

variable [IsLocalRing Λ] [Algebra (Unr p) Λ] (hp : ¬ IsUnit (p : Λ))
include hp

theorem exists_teich {x : Λ} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n - 1 ∈ maximalIdeal Λ) :
    ∃ τ : Unr p, IsOfFinOrder τ ∧ x - algebraMap _ Λ τ ∈ maximalIdeal Λ := by
  have pp : p.Prime := Fact.out
  obtain ⟨e, n, cop, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p pp.ne_one
  have : NeZero n := ⟨right_ne_zero_of_mul n0⟩
  have : CharP (ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero pp).2 ((residue_eq_zero_iff (p : Λ)).2 hp)
  replace h : x ^ n - 1 ∈ maximalIdeal Λ := by
    simpa only [← residue_eq_zero_iff, map_sub, map_pow, map_one, sub_eq_zero, ExpChar.pow_prime_pow_mul_eq_one_iff] using h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  have m : ζ ∈ Unr p := Algebra.subset_adjoin ⟨n.totient, Nat.totient_pos.2 (NeZero.pos n),
    (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient (pp.coprime_iff_not_dvd.2 cop)) hζ.1).trans (pow_one ζ)⟩
  have := congrArg (Polynomial.aeval x) (Polynomial.X_pow_sub_one_eq_prod (NeZero.pos n)
    ((IsPrimitiveRoot.coe_submonoidClass_iff (ζ := (⟨ζ, m⟩ : Unr p))).1 hζ))
  simp only [map_prod, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at this
  obtain ⟨τ, a, b⟩ := Ideal.IsPrime.prod_mem_iff.1 (this ▸ h)
  exact ⟨τ, isOfFinOrder_iff_pow_eq_one.2 ⟨n, NeZero.pos n, (Polynomial.mem_nthRootsFinset (NeZero.pos n) _).1 a⟩, b⟩

variable [TopologicalSpace Λ] (ad : IsAdic (maximalIdeal Λ)) (χ : K.fixingSubgroup →ₜ* Λˣ)
include ad

omit hp in
theorem adic_pow (k : ℕ) : ∃ n ≠ 0, ∀ g, (χ g).1 ^ n - 1 ∈ maximalIdeal Λ ^ k :=
  exists_pow_mem χ (P := (· - 1 ∈ maximalIdeal Λ ^ k)) ((ad.hasBasis_nhds 1).eventually_iff.2 ⟨k, trivial, by rintro _ ⟨x, h, rfl⟩; simpa using h⟩)

variable [T1Space Λˣ]

theorem tendsto_all (Z : Split K) {c : ℕ} (s : α → UnitsGroupRing K) (h : ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ),
    IsGal δ → Near (c + 2) δ → Tendsto (fun a => ev (vl δ) (s a)) l (𝓝 0)) : Tendsto (fun a => ev (vl (onUnits χ)) (s a)) l (𝓝 0) ∧
    ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ), IsGal δ → Tendsto (fun a => ev (vl δ) (s a)) l (𝓝 0) := by
  have fin {m : ℕ} (hm) (ξ : Kˣ →* ℂ_[p]) (e : ∀ x, ξ x ^ m = 1) := maximum Z h (η := ξ) (m := m) ⟨0, by simp [e]⟩ hm
  refine ⟨ad.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ => ?_, fun R _ _ _ δ g => ?_⟩
  · obtain ⟨m, hm, e⟩ := adic_pow ad χ k
    exact eventually_mem hm (fin hm) ((maximalIdeal Λ ^ k).comap (ev (vl (onUnits χ)))) (k := k)
      (by simpa using Ideal.pow_mem_pow (I := maximalIdeal Λ) hp k) fun x => by simpa [onUnits_apply] using e _
  · obtain ⟨m, lev⟩ := (gal_lev g).exists
    exact lev.tendsto m.factorial_ne_zero fun i => fin (mul_ne_zero m.factorial_ne_zero (NeZero.ne _))

theorem Hyp.limit [IsAdicComplete (maximalIdeal Λ) Λ] (Z : Split K) {c} {u : Fn K} (H : Hyp c u) : ∃ l : Filter (UnitsGroupRing K), l.NeBot ∧
    (IsTopologicalRing Λ ∧ ∃ v, Tendsto (ev (vl (onUnits χ))) l (𝓝 v)) ∧ ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ),
      IsGal δ → (∃ v, Tendsto (ev (vl δ)) l (𝓝 v)) ∧ (Near (c + 2) δ → Tendsto (ev (vl δ)) l (𝓝 (u R δ))) := by
  obtain ⟨l, _, h⟩ := H.approx Z
  have k := tendsto_all hp ad χ Z (c := c) (l := l ×ˢ l) (fun x => x.1 - x.2) fun R _ _ _ δ g n => by
    simpa using ((h R δ g n).comp tendsto_fst).sub ((h R δ g n).comp tendsto_snd)
  simp only [map_sub] at k
  exact ⟨l, ‹_›, adic ad _ k.1, fun R _ _ cR δ g => have := cR.complete; ⟨exists_lim _ (k.2 R δ g), h R δ g⟩⟩

end VolumeFormIntegrality

theorem exists_integral [HasQuad K] (hp : p ≠ 2) {Φ : weil K} (hΦ : IsFrob Φ) (c : ℕ)
    (u : ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R], (Kˣ →ₜ* Rˣ) → R)
    (nat : ∀ (R S : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S]
      (f : R →+* S) (δ η), Spec f δ η → IsGal δ → Near c δ → f (u R δ) = u S η)
    (unit : ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ), IsGal δ → Near c δ → IsUnit (u R δ))
    (ext : ∀ A : Fam K, IsGal A.δ → Off A.δ → ∃ a : A.Rˣ, ∀ (B) (k : Hom A B), Near c B.δ → k.f a = u _ B.δ) :
    ∃ c', ∀ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [TopologicalSpace Λ] [T1Space Λ] [Algebra (Unr p) Λ], IsAdic (IsLocalRing.maximalIdeal Λ) → ¬ IsUnit (p : Λ) →
    ∀ χ : K.fixingSubgroup →ₜ* Λˣ, ∃ (τ : Unr p) (v : Λˣ) (V : ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R], (Kˣ →ₜ* Rˣ) → R),
      IsOfFinOrder τ ∧ IsTopologicallyNilpotent ((χ (weilToGalois Φ) : Λ) - algebraMap _ Λ τ) ∧
      ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ),
        IsTopologicallyNilpotent ((δ (recip Φ) : R) - algebraMap _ R τ) → (Near c' δ → V R δ = u R δ) ∧
        (∀ (S : Type) [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] (f : R →+* S) (η), Spec f δ η → f (V R δ) = V S η) ∧
        ∀ f : Λ →ₐ[Unr p] R, Continuous f → (∀ w, f (χ (weilToGalois w)) = δ (recip w)) → f v = V R δ := by
  obtain ⟨Z⟩ := VolumeFormIntegrality.nonempty_split K hp
  refine ⟨c + 2, @fun Λ _ _ _ _ _ _ _ ad np χ => ?_⟩
  have : T1Space Λˣ := t1Space_of_injective_of_continuous Units.val_injective Units.continuous_val
  have H : VolumeFormIntegrality.Hyp c u := ⟨nat, fun A g o B k n => let ⟨a, h⟩ := ext A g o; ⟨a, h B k n⟩⟩
  have inv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {x} (h : IsUnit x) : f (Ring.inverse x) = Ring.inverse (f x) :=
    left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one]) (Ring.mul_inverse_cancel _ (h.map f))
  have H' : VolumeFormIntegrality.Hyp c fun R _ _ _ δ => Ring.inverse (u R δ) := ⟨fun R S _ _ _ _ _ _ f δ η k g n => by rw [inv f (unit R δ g n), nat R S f δ η k g n],
    fun A g o B k n => let ⟨a, h⟩ := ext A g o; ⟨_, (inv k.f a.isUnit).trans (congrArg _ (h B k n))⟩⟩
  obtain ⟨l, _, ⟨_, v, hv⟩, h⟩ := H.limit np ad χ Z
  obtain ⟨l', _, ⟨-, w, hw⟩, h'⟩ := H'.limit np ad χ Z
  have one := (VolumeFormIntegrality.tendsto_all np ad χ Z (c := c) (l := l ×ˢ l') (fun x => x.1 * x.2 - 1) fun R _ _ _ δ g n => by
    simpa [Ring.mul_inverse_cancel _ (unit R δ g (StrictBoundaryNorm.near_mono n (by omega)))] using ((((h R δ g).2 n).comp tendsto_fst).mul (((h' R δ g).2 n).comp tendsto_snd)).sub_const 1).1
  simp only [map_sub, map_mul, map_one, tendsto_sub_nhds_zero_iff] at one
  obtain ⟨n, n0, hn⟩ := VolumeFormIntegrality.adic_pow ad χ 1
  obtain ⟨τ, fin, hτ⟩ := VolumeFormIntegrality.exists_teich np n0 (Ideal.pow_le_self one_ne_zero (hn (weilToGalois Φ)))
  refine ⟨τ, .mkOfMulEqOne v w (tendsto_nhds_unique ((hv.comp tendsto_fst).mul (hw.comp tendsto_snd)) one), fun R _ _ _ δ => limUnder l (VolumeFormIntegrality.ev (VolumeFormIntegrality.vl δ)),
    fin, ad.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ => eventually_atTop.2 ⟨k, fun j le => Ideal.pow_le_pow_right le (Ideal.pow_mem_pow hτ j)⟩,
    fun R _ _ _ δ nil => ?_⟩
  obtain ⟨a, b⟩ := h R δ (isGal_of_frob hΦ fin nil)
  refine ⟨fun n => (b n).limUnder_eq, fun S _ _ _ f η k => ?_, fun f cf e => ?_⟩ <;> refine (Tendsto.limUnder_eq ?_).symm
  · exact ((k.hom.cont.tendsto _).comp (tendsto_nhds_limUnder a)).congr (VolumeFormIntegrality.map_ev f k.hom.comm k.eq)
  · exact ((cf.tendsto _).comp hv).congr (VolumeFormIntegrality.map_ev f.toRingHom f.commutes (recip_surjective.forall.2 fun w => by simpa [onUnits_recip] using e w))

end ArtinSoluble.L.Blk.BlockVolumeForm
