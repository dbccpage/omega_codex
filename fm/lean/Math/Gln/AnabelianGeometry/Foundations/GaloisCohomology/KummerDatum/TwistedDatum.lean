import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Reduction

noncomputable section

namespace PadicSections
namespace G

theorem ratFunc_eval_comp_ringHom {F L : Type} [Field F] [Field L] (φ f : F →+* L) (ψ : L →+* L)
    (hφ : φ = ψ.comp f) (a : L) (h : RatFunc F) :
    RatFunc.eval φ (ψ a) h = ψ (RatFunc.eval f a h) := by
  subst hφ
  unfold RatFunc.eval
  rw [map_div₀, Polynomial.hom_eval₂, Polynomial.hom_eval₂]

theorem monoid_pow_pow_mul_eq_self₃ {M : Type} [Monoid M] (p n : ℕ) (x : M) (hx : x ^ (p ^ n) = x) (j : ℕ) :
    x ^ (p ^ (n * j)) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

theorem exists_ringEquiv_eq_frobenius_pow {A : Type} [Field A] (p : ℕ) [ExpChar A p] (k : Subfield A)
    (hk : ∀ y : A, y ∈ k ↔ ∃ n : ℕ, 1 ≤ n ∧ y ^ (p ^ n) = y) (n : ℕ) :
    ∃ F : k ≃+* k, ∀ c : k, ((F c : k) : A) = (c : A) ^ (p ^ n) := by
  let g : k →+* k := ((iterateFrobenius A p n).comp k.subtype).codRestrict k
    (fun c => by simpa [iterateFrobenius_def] using pow_mem c.2 (p ^ n))
  have hg : ∀ c : k, ((g c : k) : A) = (c : A) ^ (p ^ n) := fun c => by
    simp [g, iterateFrobenius_def]
  have hbij : Function.Bijective g := by
    refine ⟨g.injective, fun c => ?_⟩
    obtain ⟨m, hm, hcm⟩ := (hk c).1 c.2
    refine ⟨⟨(c : A) ^ (p ^ ((m - 1) * n)), pow_mem c.2 _⟩, ?_⟩
    apply Subtype.ext
    rw [hg]
    simp only
    rw [← pow_mul, ← pow_add, show (m - 1) * n + n = m * n by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm; simp [Nat.add_mul, Nat.add_comm]]
    exact monoid_pow_pow_mul_eq_self₃ p m _ hcm n
  exact ⟨RingEquiv.ofBijective g hbij, fun c => hg c⟩

def KummerDatumFrobeniusTwist : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    (∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → HE.P0 p l D m t ∨ HE.GOut p l D io ch t) →
    ∃ (d : KummerDatumOverConstants p l D io) (T : (HE.Cl K → HE.Cl K) →
        (Multiplicative d.DD →* Multiplicative d.DD)),
      (∀ f, Function.Injective (T f)) ∧ (∀ f s x, T f (d.sDD s x) = d.sDD s (T f x)) ∧
      (∀ a a' b b' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair p a a' → HE.IsInverseConstantAutPair p b b' → ∀ n : ℕ,
        (∀ x : HE.Cl K, (∃ j : ℕ, x ^ (l ^ j) = 1) → a x = b (x ^ (p ^ n))) →
        ∀ u, T a u ^ (p ^ n) = T b u) ∧
      ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ y si si', y ∉ HE.kSet (K := K) p →
        HE.IsInverseConstantAutPair p si si' → IsTwistedKummerValue p l D io ch t y si si' →
        ∃ σ : d.k ≃+* d.k, (∀ c : d.k, ((σ c : d.k) : HE.Cl K) = si' c) ∧
          (d.toFree ((T si).comp d.ka)).HasTwistedCharacterValue t y σ

theorem frobenius_iterate_not_mem_constants {K : Type} [Field K] (p : ℕ) [ExpChar (HE.Cl K) p] (y : HE.Cl K) (n : ℕ)
    (hy : y ∉ HE.kSet (K := K) p) : y ^ (p ^ n) ∉ HE.kSet (K := K) p := by
  rintro ⟨m, hm, h⟩
  apply hy
  refine ⟨m, hm, (iterateFrobenius (HE.Cl K) p n).injective ?_⟩
  simp only [iterateFrobenius_def]
  rw [← pow_mul, mul_comm, pow_mul, h]

theorem eq_of_pow_eq_pow_of_torsionFree {G : Type} [AddCommGroup G] (htf : ∀ (n : ℕ) (d : G), n ≠ 0 → n • d = 0 → d = 0)
    (N : ℕ) (hN : N ≠ 0) (a b : Multiplicative G) (h : a ^ N = b ^ N) : a = b := by
  have h1 : N • (Multiplicative.toAdd a : G) = N • (Multiplicative.toAdd b : G) := by
    rw [← toAdd_pow, ← toAdd_pow, h]
  have h' : N • ((Multiplicative.toAdd a : G) - (Multiplicative.toAdd b : G)) = 0 := by
    rw [smul_sub, h1, sub_self]
  exact Multiplicative.toAdd.injective (sub_eq_zero.1 (htf N _ hN h'))

theorem kummerDatumWithTwists_of (h1 : KummerDatumFrobeniusTwist) : KummerDatumWithTwists := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo hCG
  obtain ⟨d, T, hTi, hTs, hFr, hL⟩ := h1 p l hp hl hpl ka K hK D hR io ch hKo hCG
  refine ⟨d, T, hTi, hTs, ?_⟩
  intro si₀ si₀' hau₀ m t ht hk y si si' hy hau hw hfr
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, -, hG⟩ := hL m t ht hk y si si' hy hau hw
  have hGG : ∀ (h : RatFunc d.k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ), (x : D.Om) = RatFunc.eval d.k0.subtype t h →
      (y' : HE.Cl K) = RatFunc.eval (d.k.subtype.comp ((σ : d.k →+* d.k).comp d.io')) y h →
      T si (d.ka x) = d.br y' := hG.2
  have hyk : y ∉ HE.kSet (K := K) p := hy
  obtain ⟨n, hn | hn⟩ := hfr
  all_goals have hψ : ∀ z : HE.Cl K, iterateFrobenius (HE.Cl K) p n z = z ^ (p ^ n) := fun z => rfl
  · have hT := hFr si si' si₀ si₀' hau hau₀ n hn
    obtain ⟨Fk, hFk⟩ := exists_ringEquiv_eq_frobenius_pow p d.k (fun z => d.k_eq z) n
    refine ⟨y ^ (p ^ n), σ.trans Fk, ?_, ?_⟩
    · intro hmem
      exact frobenius_iterate_not_mem_constants p y n hyk ((d.k_eq _).1 hmem)
    · show ∀ (h : RatFunc d.k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ), (x : D.Om) = RatFunc.eval d.k0.subtype t h →
        (y' : HE.Cl K) = RatFunc.eval (d.k.subtype.comp (((σ.trans Fk : d.k ≃+* d.k) : d.k →+* d.k).comp d.io')) (y ^ (p ^ n)) h →
        T si₀ (d.ka x) = d.br y'
      intro h x y' hx hy'
      have hcomp : (d.k.subtype.comp (((σ.trans Fk : d.k ≃+* d.k) : d.k →+* d.k).comp d.io')) =
          (iterateFrobenius (HE.Cl K) p n).comp
            (d.k.subtype.comp ((σ : d.k →+* d.k).comp d.io')) := by
        ext c
        simp [hFk, iterateFrobenius_def]
      have hev := ratFunc_eval_comp_ringHom _ _ (iterateFrobenius (HE.Cl K) p n) hcomp y h
      set v := RatFunc.eval (d.k.subtype.comp ((σ : d.k →+* d.k).comp d.io')) y h with hv
      have hy'v : (y' : HE.Cl K) = v ^ (p ^ n) := by
        rw [hy', ← hψ y, hev, hψ]
      have hv0 : v ≠ 0 := by
        intro h0
        apply y'.ne_zero
        rw [hy'v, h0, zero_pow (pow_ne_zero _ hp.ne_zero)]
      have hG2 := hGG h x (Units.mk0 v hv0) hx rfl
      have hu : y' = (Units.mk0 v hv0) ^ (p ^ n) := Units.ext (by simp [hy'v])
      rw [hu, map_pow, ← hT]
      exact congrArg (· ^ (p ^ n)) hG2
  · have hT := hFr si₀ si₀' si si' hau₀ hau n hn
    obtain ⟨Fk, hFk⟩ := exists_ringEquiv_eq_frobenius_pow p d.k (fun z => d.k_eq z) n
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq y (pow_pos hp.pos n)
    refine ⟨r, σ.trans Fk.symm, ?_, ?_⟩
    · intro hmem
      apply hyk
      rw [← hr]
      exact (d.k_eq _).1 (pow_mem hmem _)
    · show ∀ (h : RatFunc d.k0) (x : D.Omˣ) (y' : (HE.Cl K)ˣ), (x : D.Om) = RatFunc.eval d.k0.subtype t h →
        (y' : HE.Cl K) = RatFunc.eval (d.k.subtype.comp (((σ.trans Fk.symm : d.k ≃+* d.k) : d.k →+* d.k).comp d.io')) r h →
        T si₀ (d.ka x) = d.br y'
      intro h x y' hx hy'
      have hcomp : (d.k.subtype.comp ((σ : d.k →+* d.k).comp d.io')) =
          (iterateFrobenius (HE.Cl K) p n).comp
            (d.k.subtype.comp (((σ.trans Fk.symm : d.k ≃+* d.k) : d.k →+* d.k).comp d.io')) := by
        ext c
        have := hFk (Fk.symm (σ (d.io' c)))
        simp only [RingEquiv.apply_symm_apply] at this
        simp [iterateFrobenius_def, ← this]
      have hev := ratFunc_eval_comp_ringHom _ _ (iterateFrobenius (HE.Cl K) p n) hcomp r h
      rw [hψ r, hr, ← hy'] at hev
      have hG2 := hGG h x (y' ^ (p ^ n)) hx (by rw [hev, hψ]; simp)
      have hG3 : (T si₀ (d.ka x)) ^ (p ^ n) = (d.br y') ^ (p ^ n) := by
        rw [hT, ← map_pow]; exact hG2
      exact eq_of_pow_eq_pow_of_torsionFree d.TorsionFree₂ _ (pow_ne_zero _ hp.ne_zero) _ _ hG3

end G
end PadicSections
