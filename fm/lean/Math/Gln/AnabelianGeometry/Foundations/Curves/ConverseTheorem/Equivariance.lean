import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Statement

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap Polynomial

namespace CapConvA

theorem pow_iter {R : Type} [CommMonoid R] {p a : ℕ} {c : R} (h : c ^ (p ^ a) = c) (b : ℕ) :
    c ^ (p ^ (a * b)) = c := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

variable {K : Type} [Field K] {p : ℕ}

theorem kF_frob [hp : Fact p.Prime] [CharP (HE.Cl K) p] (c : kF (K := K) p) :
    ∃ n : ℕ, 1 ≤ n ∧ (c : HE.Cl K) ^ (p ^ n) = c := by
  obtain ⟨c, hc⟩ := c
  show ∃ n : ℕ, 1 ≤ n ∧ c ^ (p ^ n) = c
  induction hc using Subfield.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨1, le_rfl, one_pow _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [add_pow_char_pow, pow_iter hxa b, mul_comm, pow_iter hyb a]
  | neg x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨a, ha, ?_⟩
    rw [neg_eq_zero_sub, sub_pow_char_pow, hxa, zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  | inv x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨a, ha, by rw [inv_pow, hxa]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * b, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    rw [mul_pow, pow_iter hxa b, mul_comm a b, pow_iter hyb a]

theorem roots_le {F : Type} [Field F] {q : ℕ} (hq : 2 ≤ q) :
    ∃ s : Finset F, s.card ≤ q ∧ ∀ t : F, t ^ q = t → t ∈ s := by
  classical
  have hne : (X ^ q - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    rw [natDegree_X_pow, natDegree_zero] at this; omega
  refine ⟨(X ^ q - X : F[X]).roots.toFinset, ?_, fun t ht => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]; simp
  · rw [Multiset.mem_toFinset, mem_roots hne]
    simp [ht]

theorem roots_eq {F : Type} [Field F] [IsAlgClosed F] [hp : Fact p.Prime] [CharP F p] {n : ℕ}
    (hn : 1 ≤ n) : ∃ s : Finset F, s.card = p ^ n ∧ ∀ t ∈ s, t ^ (p ^ n) = t := by
  classical
  have hq : 2 ≤ p ^ n := by
    have := Nat.one_lt_pow (by omega : n ≠ 0) hp.out.one_lt; omega
  have hne : (X ^ (p ^ n) - X : F[X]) ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)] at this
    rw [natDegree_X_pow, natDegree_zero] at this; omega
  have hsep : (X ^ (p ^ n) - X : F[X]).Separable :=
    galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
  refine ⟨(X ^ (p ^ n) - X : F[X]).roots.toFinset, ?_, fun t ht => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      natDegree_sub_eq_left_of_natDegree_lt (by simp; omega)]
    simp
  · rw [Multiset.mem_toFinset, mem_roots hne] at ht
    simpa [sub_eq_zero] using ht

end CapConvA

namespace CapConvA

variable {K : Type} [Field K] {p : ℕ}

theorem kF_mem_map_galois (g : HE.GK K) {z : HE.Cl K} (hz : z ∈ kF (K := K) p) : g z ∈ kF (K := K) p := by
  have hle : kF (K := K) p ≤ (kF (K := K) p).comap (g : HE.Cl K →+* HE.Cl K) :=
    Subfield.closure_le.2 (fun x hx => Subfield.subset_closure (by
      obtain ⟨n, hn, h⟩ := hx
      exact ⟨n, hn, by rw [← map_pow, h]⟩))
  exact hle hz

theorem const_range [hp : Fact p.Prime] [CharP (HE.Cl K) p] {F : Type} [Field F]
    (j : kF (K := K) p →+* F) {n : ℕ} (hn : 1 ≤ n) (t : F) (ht : t ^ (p ^ n) = t) :
    ∃ c, j c = t := by
  classical
  have hq : 2 ≤ p ^ n := by
    have := Nat.one_lt_pow (by omega : n ≠ 0) hp.out.one_lt; omega
  obtain ⟨s, hs, hsr⟩ := roots_eq (F := HE.Cl K) (p := p) hn
  obtain ⟨sT, hsT, hsTr⟩ := roots_le (F := F) hq
  have hmem : ∀ z ∈ s, z ∈ kF (K := K) p := fun z hz => Subfield.subset_closure ⟨n, hn, hsr z hz⟩
  let f : HE.Cl K → F := fun z => if h : z ∈ kF (K := K) p then j ⟨z, h⟩ else 0
  have hinj : Set.InjOn f s := by
    intro a ha b hb hab
    simp only [f, dif_pos (hmem a ha), dif_pos (hmem b hb)] at hab
    exact congrArg Subtype.val (j.injective hab)
  have hsub : s.image f ⊆ sT := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    apply hsTr
    simp only [f, dif_pos (hmem z hz)]
    rw [← map_pow]
    congr 1
    exact Subtype.ext (by simpa using hsr z hz)
  have heq : s.image f = sT := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn hinj, hs]; exact hsT)
  have : t ∈ s.image f := heq ▸ hsTr t ht
  obtain ⟨z, hz, hzt⟩ := Finset.mem_image.1 this
  refine ⟨⟨z, hmem z hz⟩, ?_⟩
  simpa only [f, dif_pos (hmem z hz)] using hzt

variable {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

theorem e_const [Fact p.Prime] [CharP (HE.Cl K) p] (e : TowerAutomorphismGroup L0 T) (c : kF (K := K) p) :
    ∃ c', e (constantsToIntermediateField (K := K) (p := p) T c) = constantsToIntermediateField (K := K) (p := p) T c' := by
  obtain ⟨n, hn, h⟩ := kF_frob c
  obtain ⟨c', hc'⟩ := const_range (constantsToIntermediateField (K := K) (p := p) T) hn (e (constantsToIntermediateField (K := K) (p := p) T c)) (by
    rw [← map_pow, ← map_pow]
    congr 2
    exact Subtype.ext h)
  exact ⟨c', hc'.symm⟩

theorem aut_preserves_functionField [Fact p.Prime] [CharP (HE.Cl K) p]
    (hgen : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) = ⊤)
    (e : TowerAutomorphismGroup L0 T) (y : L) : ∃ y' : L, e (algebraMap L T y) = algebraMap L T y' := by
  let S : Subfield L := (algebraMap L T).fieldRange.comap ((e : T →+* T).comp (algebraMap L T))
  have hle : Subfield.closure (Set.range (algebraMap (kF (K := K) p) L) ∪ Set.range (algebraMap L0 L)) ≤ S := by
    refine Subfield.closure_le.2 ?_
    rintro _ (⟨c, rfl⟩ | ⟨z, rfl⟩)
    · obtain ⟨c', hc'⟩ := e_const (T := T) (L0 := L0) e c
      exact ⟨algebraMap (kF (K := K) p) L c', by simpa [constantsToIntermediateField] using hc'.symm⟩
    · refine ⟨algebraMap L0 L z, ?_⟩
      show algebraMap L T (algebraMap L0 L z) = e (algebraMap L T (algebraMap L0 L z))
      rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  have : y ∈ S := hle (hgen ▸ Subfield.mem_top y)
  obtain ⟨y', hy'⟩ := this
  exact ⟨y', hy'.symm⟩

theorem liftsOnConstants_inv_mul {e e' : TowerAutomorphismGroup L0 T} {g : HE.GK K} (he : LiftsOnConstants (K := K) (p := p) e g)
    (he' : LiftsOnConstants (K := K) (p := p) e' g) : e⁻¹ * e' ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := by
  intro c
  have hc : g (c : HE.Cl K) ∈ kF (K := K) p := kF_mem_map_galois g c.2
  have h1 := he c ⟨_, hc⟩ rfl
  have h2 := he' c ⟨_, hc⟩ rfl
  show e.symm (e' _) = _
  rw [h2, ← h1, AlgEquiv.symm_apply_apply]

theorem lf_mul_right {e f : TowerAutomorphismGroup L0 T} {g : HE.GK K} (he : LiftsOnConstants (K := K) (p := p) e g)
    (hf : f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : LiftsOnConstants (K := K) (p := p) (e * f) g := by
  intro c c' hc
  show e (f _) = _
  rw [hf c, he c c' hc]

theorem lf_mul_left {e f : TowerAutomorphismGroup L0 T} {g : HE.GK K} (he : LiftsOnConstants (K := K) (p := p) e g)
    (hf : f ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) : LiftsOnConstants (K := K) (p := p) (f * e) g := by
  intro c c' hc
  show f (e _) = _
  rw [he c c' hc, hf c']

end CapConvA

namespace CapConvA

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]
  {T : IntermediateField L A}

theorem eqv_of {PL : Set (ValuationSubring (HE.Cl K))}
    {x : ValuationSubring (HE.Cl K) → HPlace (kF (K := K) p) L} (hD : IsDensePlaceSet p PL) (pi : L →+* HE.Cl K)
    (ha : ∀ (e : TowerAutomorphismGroup L0 T) (g : HE.GK K), LiftsOnConstants (K := K) (p := p) e g → ∀ y y' : L,
      e (algebraMap L T y) = algebraMap L T y' → pi y' = g (pi y))
    (hb : ∀ u ∈ PL, ∀ y : L, y ∈ (x u).1 ↔ pi y ∈ u) :
    Eqv (K := K) (p := p) (L0 := L0) (T := T) PL x := by
  intro u hu e g hL y y' hy
  have hgu : HE.act g u ∈ PL := hD.2.1 g u hu
  rw [hb u hu, hb _ hgu, ha e g hL y y' hy]
  show _ ↔ g (pi y) ∈ u.comap (g.symm : HE.Cl K →+* HE.Cl K)
  rw [ValuationSubring.mem_comap]
  simp

end CapConvA

end G
end PadicSections
