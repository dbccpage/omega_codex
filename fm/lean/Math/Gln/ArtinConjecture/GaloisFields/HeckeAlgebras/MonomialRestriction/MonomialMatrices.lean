import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.HeckeProductConvolution
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.Main
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeConvolutionFinitelyManyPlaces
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.BlockPermutationLemmas ArtinGaloisProofs.f44

variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsMonomialMatrix₄ (ϖ : x.Kˣ) (p : (Fin n → ℤ) × Equiv.Perm (Fin n)) (g : G x n) : Prop :=
  ∀ a c, g.val a c = if p.2 c = a then ((ϖ ^ p.1 a : x.Kˣ) : x.K) else 0

theorem IsMonomialMatrix₄.mono {ϖ : x.Kˣ} {p : (Fin n → ℤ) × Equiv.Perm (Fin n)} {g : G x n} (h : IsMonomialMatrix₄ ϖ p g) : Mono ϖ g := by
  refine ⟨p.2, fun c => p.1 (p.2 c), fun a c => ?_⟩
  rw [h]
  split_ifs with h1
  · simp only [h1]
  · rfl

theorem IsMonomialMatrix₄.eq {ϖ : x.Kˣ} {p : (Fin n → ℤ) × Equiv.Perm (Fin n)} {g g' : G x n} (h : IsMonomialMatrix₄ ϖ p g) (h' : IsMonomialMatrix₄ ϖ p g') :
    g = g' := Units.ext (Matrix.ext fun a c => (h a c).trans (h' a c).symm)

theorem IsMonomialMatrix₄.mul {ϖ : x.Kˣ} {p q : (Fin n → ℤ) × Equiv.Perm (Fin n)} {g g' : G x n} (h : IsMonomialMatrix₄ ϖ p g) (h' : IsMonomialMatrix₄ ϖ q g') :
    IsMonomialMatrix₄ ϖ (p.1 + (fun a => q.1 (p.2⁻¹ a)), p.2 * q.2) (g * g') := by
  intro a c
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (q.2 c)]
  · rw [h, h', if_pos rfl, Equiv.Perm.mul_apply]
    split_ifs with h1
    · have h2 : p.2⁻¹ a = q.2 c := by rw [← h1]; exact p.2.symm_apply_apply _
      simp only [Pi.add_apply, h2, _root_.zpow_add, Units.val_mul]
    · simp
  · intro d _ hd; rw [h', if_neg (Ne.symm hd), mul_zero]
  · simp

theorem exists_isMonomialMatrix {ϖ : x.Kˣ} {g : G x n} (h : Mono ϖ g) : ∃ p, IsMonomialMatrix₄ ϖ p g := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨(fun a => e (s.symm a), s), fun a c => ?_⟩
  rw [h]
  split_ifs with h1
  · subst h1; simp
  · rfl

theorem isMonomialMatrix_mem_J1g {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {i : ℕ} {p : (Fin n → ℤ) × Equiv.Perm (Fin n)} {g : G x n}
    (h : IsMonomialMatrix₄ ϖ p g) : g ∈ J1g (x := x) (n := n) i ↔ p.1 = 0 ∧ p.2 ∈ BlockPermutationGroup n i := by
  have hinv : ∀ a c, (g⁻¹).val a c = if p.2 a = c then ((ϖ ^ (-p.1 (p.2 a)) : x.Kˣ) : x.K) else 0 := fun a c =>
    mono_inv_val (s := p.2) (e := fun c => p.1 (p.2 c)) (fun a c => by
      rw [h]; split_ifs with h1
      · simp only [h1]
      · rfl) a c
  constructor
  · intro hg
    obtain ⟨hk, -, hlow⟩ := mem_parahoricSubgroup.1 hg
    obtain ⟨h1, h2⟩ := mem_integralGL_iff_entries.1 hk
    have he : p.1 = 0 := funext fun a => by
      have ha := h1 a (p.2.symm a)
      have hb := h2 (p.2.symm a) a
      rw [h, if_pos (p.2.apply_symm_apply a), v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp] at ha
      rw [hinv, if_pos (p.2.apply_symm_apply a), v_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp,
        p.2.apply_symm_apply a] at hb
      show p.1 a = 0
      omega
    refine ⟨he, ?_⟩
    have hd : ∀ q : Fin n, (q : ℕ) < i → (p.2 q : ℕ) < i := fun q hq => by
      by_contra hp
      have := hlow (p.2 q) q (not_lt.1 hp) hq
      rw [h, if_pos rfl, he] at this
      simp at this
    let S : Finset (Fin n) := Finset.univ.filter fun q => (q : ℕ) < i
    have hS : S.image p.2 = S := Finset.eq_of_subset_of_card_le
      (fun a ha => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hd q (Finset.mem_filter.1 hq).2⟩)
      (le_of_eq (Finset.card_image_of_injective _ p.2.injective).symm)
    intro a
    refine ⟨fun ha => ?_, hd a⟩
    have : p.2 a ∈ S.image p.2 := by rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 this
    rw [← p.2.injective e]
    exact (Finset.mem_filter.1 hq).2
  · rintro ⟨he, hW⟩
    have h1 : ∀ a c, Valued.v (g.val a c) ≤ 1 := fun a c => by
      rw [h, he]; split_ifs <;> simp
    refine mem_parahoricSubgroup.2 ⟨mem_integralGL_iff_entries.2 ⟨h1, fun a c => ?_⟩, h1, fun a c ha hc => ?_⟩
    · rw [hinv, he]; split_ifs <;> simp
    · rw [h, if_neg]
      · simp
      · rintro rfl
        exact absurd ((hW c).2 hc) (not_lt.2 ha)

variable {B : Type} [CommRing B]

theorem zero_at {P : Type} {x : P → LocalCorrespondence.LF} {i : ℕ} (w0 : P) {ϖ : (x w0).Kˣ} (hϖ : RamanujanSelberg.Unif (x w0).v ϖ)
    (hq : ((x w0).q : B) = 1) (Φ : (∀ w, G (x w) n ⧸ J1g (x := x w) (n := n) i) → B)
    (hinv : ∀ (t : Fin n → (O (x w0))ˣ) u, Φ (Function.update u w0 (D t • u w0)) = Φ u)
    (s : Finset (∀ w, G (x w) n ⧸ J1g (x := x w) (n := n) i))
    (hs : ∀ u ∈ s, ∀ t : Fin n → (O (x w0))ˣ, Function.update u w0 (D t • u w0) ∈ s)
    (hnm : ∀ u ∈ s, ∀ g, Mono ϖ g → u w0 ≠ QuotientGroup.mk g) : ∑ u ∈ s, Φ u = 0 := by
  let r : (∀ w, G (x w) n ⧸ J1g (x := x w) (n := n) i) → (∀ w, G (x w) n ⧸ J1g (x := x w) (n := n) i) :=
    fun u => Function.update u w0 (QuotientGroup.mk 1)
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image r) (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨u0, -, rfl⟩ := Finset.mem_image.1 hv
  set A := (s.filter fun u => r u = r u0).image (fun u => u w0) with hA
  have hback : ∀ u, r u = r u0 → Function.update u0 w0 (u w0) = u := fun u hu => funext fun w => by
    rcases eq_or_ne w w0 with rfl | hw
    · simp
    · have := congrFun hu w
      simp only [r, Function.update_of_ne hw] at this
      rw [Function.update_of_ne hw, this]
  have hinj : Set.InjOn (fun u : (∀ w, G (x w) n ⧸ J1g (x := x w) (n := n) i) => u w0)
      ↑(s.filter fun u => r u = r u0) := fun u hu u' hu' e => by
    rw [← hback u (Finset.mem_filter.1 hu).2, ← hback u' (Finset.mem_filter.1 hu').2]
    exact congrArg _ e
  have hmem : ∀ a, a ∈ A ↔ Function.update u0 w0 a ∈ s := fun a => by
    refine ⟨fun ha => ?_, fun ha => Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨ha, ?_⟩, by simp⟩⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
      rw [hback u (Finset.mem_filter.1 hu).2]; exact (Finset.mem_filter.1 hu).1
    · simp [r]
  have key : ∑ a ∈ A, Φ (Function.update u0 w0 a) = 0 := by
    refine sum_inv_zero hϖ hq (fun a => Φ (Function.update u0 w0 a)) (fun t a => ?_) A (fun a ha t => ?_)
      (fun a ha => ?_)
    · simpa using hinv t (Function.update u0 w0 a)
    · rw [hmem] at ha ⊢
      simpa using hs _ ha t
    · rintro ⟨g, hg, hga⟩
      refine hnm _ ((hmem _).1 ha) g hg ?_
      rw [Function.update_self]
      exact (QuotientGroup.eq.2 hga).symm
  rw [hA, Finset.sum_image hinj] at key
  exact (Finset.sum_congr rfl fun u hu => congrArg Φ (hback u (Finset.mem_filter.1 hu).2).symm).trans key

end ArtinGaloisProofs.HeckeConvolutionFinitelyManyPlaces
