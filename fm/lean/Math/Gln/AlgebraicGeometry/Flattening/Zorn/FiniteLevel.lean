import Gln.AlgebraicGeometry.Flattening.Zorn.LimitLocalRing

open scoped nonZeroDivisors
open MvPolynomial

universe u

namespace FlatteningTheory.Zorn

variable {A O : Type u} [CommRing A] [CommRing O] {I : Ideal A}

lemma map_eq_of_P {φ : A →+* O} {t : A} (ht : t ∈ I) (h : P φ (I, t)) :
    I.map φ = Ideal.span {φ t} :=
  le_antisymm (Ideal.map_le_iff_le_comap.2 fun j hj => Ideal.mem_span_singleton.2 (h.2 j hj))
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem φ ht))

lemma transfer {F : Submonoid (Ideal A × A)} (hM : F ≤ M I) {A' : Type u} [CommRing A']
    (ι : A →+* A') (ψ : A' →+* O) (hι : ι.FinitePresentation)
    (h2 : ∀ z : O, ∃ x ∈ F, ∃ j ∈ x.1, ψ.comp ι x.2 * z = ψ.comp ι j)
    (h3 : ∀ e, ψ.comp ι e = 0 → ∃ x ∈ F, x.2 * e = 0) :
    ∃ x ∈ F, ∀ (E : Type u) [CommRing E] (φ : A →+* E), P φ x →
      ∃ χ : A' →+* E, χ.comp ι = φ := by
  classical
  let _ := ι.toAlgebra
  obtain ⟨m, f, hf, R, hR⟩ := Algebra.FinitePresentation.out (self := hι)
  have hfC : ∀ a, f (C a) = ι a := fun a => f.commutes a
  choose y hy j0 hj0 e0 using fun i : Fin m => h2 (ψ (f (X i)))
  have hx : ∏ i, y i ∈ F := prod_mem fun i _ => hy i
  have hj : ∀ i, ∃ j ∈ (∏ i, y i).1, ψ.comp ι (∏ i, y i).2 * ψ (f (X i)) = ψ.comp ι j := by
    intro i
    rw [← Finset.mul_prod_erase _ y (Finset.mem_univ i)]
    refine ⟨j0 i * (∏ c ∈ Finset.univ.erase i, y c).2, Ideal.mul_mem_mul (hj0 i)
      (hM (prod_mem fun c _ => hy c)).2, ?_⟩
    rw [Prod.snd_mul, map_mul, map_mul, ← e0 i]; ring
  generalize ∏ i, y i = x at hx hj
  choose j hj e using hj
  choose k c hc using eval_clear x.2 j
  have hev : eval₂Hom (ψ.comp ι) (fun i => ψ (f (X i))) = ψ.comp f.toRingHom := by
    ext a
    · simp [hfC]
    · simp
  have hz : ∀ p ∈ R, ∃ z ∈ F, z.2 * c p = 0 := fun p hp => h3 _ (by
    have h0 : f.toRingHom p = 0 := RingHom.mem_ker.1 (hR ▸ Ideal.subset_span hp)
    rw [← hc p O _ _ e, hev, RingHom.comp_apply ψ f.toRingHom, h0, map_zero, mul_zero])
  choose! z hz hz0 using hz
  have hp : ∏ p ∈ R, z p ∈ F := prod_mem hz
  refine ⟨_, mul_mem hx hp, fun E _ φ h => ?_⟩
  have h1 := h.left (hM hp).2
  choose γ hγ using fun i => h1.2 _ (hj i)
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker (eval₂Hom φ γ) := by
    rw [← hR, Ideal.span_le]
    intro p hpR
    have h4 := (P.of_prod (fun q hq => hM (hz q hq)) (h.right (hM hx).2) hpR).1
    have h5 : φ (c p) = 0 := (mem_nonZeroDivisors_iff_left.1 h4) _ (by
      rw [← map_mul, hz0 p hpR, map_zero])
    rw [← hc p E φ γ fun i => (hγ i).symm] at h5
    exact (mem_nonZeroDivisors_iff_left.1 (pow_mem h1.1 _)) _ h5
  refine ⟨f.toRingHom.liftOfSurjective hf ⟨_, hker⟩, RingHom.ext fun a => ?_⟩
  rw [RingHom.comp_apply, ← hfC]
  exact (f.toRingHom.liftOfSurjective_comp_apply hf ⟨_, hker⟩ (C a)).trans (by simp)

end FlatteningTheory.Zorn

namespace FlatteningTheory
open Zorn

theorem rowZorn : RowZorn.{u} := by
  classical
  intro A _ I hI Q hQ hV
  have hIa : Adm I I := ⟨hI, 1, by simp⟩
  suffices h : Res I Q 1 by
    obtain ⟨J, hJ, H⟩ := h
    exact ⟨I * J, (hIa.mul hJ).1, Ideal.mul_le_left, (hIa.mul hJ).2, fun E _ φ hi =>
      H E φ (P_one φ) (inv_of_dvd (map_dvd' φ (dvd_mul_left _ _)) hi)⟩
  by_contra h1
  obtain ⟨F, hM, hN, hF⟩ := exists_prime hQ h1
  obtain ⟨O, _, φ, hP, h2, h3⟩ := exists_lim F hM
  obtain ⟨T, hT⟩ := hI
  obtain ⟨t, -, ht⟩ := hF 1 (one_mem _) I hIa T (hT ▸ Ideal.subset_span)
    fun E _ φ _ => by rw [← hT, Ideal.map_span]
  have htI : t ∈ I := (hM ht).2
  have hval : Valuative (φ t) := by
    refine ⟨(hP _ ht).1, fun z k => ?_⟩
    obtain ⟨x, hx, j, hj, e⟩ := h2 z
    have hy : x * (I, t) ^ k ∈ F := mul_mem hx (pow_mem ht k)
    have hy2 : (x * (I, t) ^ k).2 = x.2 * t ^ k := rfl
    generalize x * (I, t) ^ k = y at hy hy2
    obtain ⟨⟨hfg, m, hm⟩, hy1⟩ := hM hy
    have hjm : j ∈ Ideal.span {j} ⊔ y.1 := Ideal.mem_sup_left (Ideal.mem_span_singleton_self j)
    obtain ⟨b, hb, hbF⟩ := hF y hy (Ideal.span {j} ⊔ y.1)
      ⟨Submodule.FG.sup (Submodule.fg_span_singleton j) hfg, m, hm.trans le_sup_right⟩ {j, y.2}
      (by
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact hjm
        · rw [Finset.mem_singleton.1 hb]; exact Ideal.mem_sup_right hy1)
      (fun E _ φ' h => by
        rw [Ideal.map_sup, map_eq_of_P hy1 h, Ideal.map_span]
        exact sup_le (Ideal.span_mono (by simp)) (Ideal.span_mono (by simp)))
    rcases Finset.mem_insert.1 hb with rfl | hb
    · left
      refine dvd_cancel (hP x hx).1 ?_
      rw [e, ← map_pow, ← map_mul, ← hy2]
      exact (hP _ hbF).2 _ (Ideal.mem_sup_right hy1)
    · right
      refine dvd_cancel (hP x hx).1 ?_
      rw [e, ← map_pow, ← map_mul, ← hy2, ← Finset.mem_singleton.1 hb]
      exact (hP _ hbF).2 _ hjm
  obtain ⟨A', _, ι, ψ, hι, rfl, H⟩ := hV O φ t htI hval (map_eq_of_P htI (hP _ ht))
  obtain ⟨x, hx, hχ⟩ := transfer hM ι ψ hι h2 h3
  refine hN _ (mul_mem hx ht) ⟨1, adm_one I, fun E _ φ h _ => ?_⟩
  obtain ⟨χ, rfl⟩ := hχ E φ (h.left htI)
  have h' := h.right (hM hx).2
  exact H E χ h'.1 (map_eq_of_P htI h')

end FlatteningTheory
