import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped PowerSeries TensorProduct
namespace ArtinAllFieldsProofs.ArcExistence
open IsLocalRing

section lim
variable {T S B : Type} [CommRing T] [CommRing S] [CommRing B]

theorem exists_dense_ext (ψ : T →+* S) (Ψ : T →+* B) (E : ℕ → Ideal S) (J : Ideal B) [IsAdicComplete J B] (mono : Antitone E)
    (dense : ∀ n s, ∃ t, ψ t - s ∈ E n) (kills : ∀ n t, ψ t ∈ E n → Ψ t ∈ J ^ n) :
    ∃ G : S →+* B, ∀ t, G (ψ t) = Ψ t := by
  have ex : ∀ s, ∃ y, ∀ n t, ψ t - s ∈ E n → y - Ψ t ∈ J ^ n := fun s => by
    choose t ht using fun n => dense n s
    have hd : ∀ {m n}, m ≤ n → Ψ (t m) - Ψ (t n) ∈ J ^ m := fun {m n} l => by
      rw [← map_sub]
      refine kills m _ ?_
      rw [map_sub, show ψ (t m) - ψ (t n) = (ψ (t m) - s) - (ψ (t n) - s) by ring]
      exact sub_mem (ht m) (mono l (ht n))
    obtain ⟨y, hy⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J B) (f := fun n => Ψ (t n)) fun {m n} l => by
      rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]; exact hd l
    refine ⟨y, fun n t' h' => ?_⟩
    have h1 := hy n
    rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem] at h1
    have h2 : Ψ (t n) - Ψ t' ∈ J ^ n := by
      rw [← map_sub]
      refine kills n _ ?_
      rw [map_sub, show ψ (t n) - ψ t' = (ψ (t n) - s) - (ψ t' - s) by ring]
      exact sub_mem (ht n) h'
    rw [show y - Ψ t' = (Ψ (t n) - Ψ t') - (Ψ (t n) - y) by ring]
    exact sub_mem h2 h1
  choose g hg using ex
  have uniq : ∀ s y, (∀ n, ∃ t, ψ t - s ∈ E n ∧ y - Ψ t ∈ J ^ n) → g s = y := fun s y h =>
    sub_eq_zero.1 <| IsHausdorff.haus (inferInstance : IsHausdorff J B) _ fun n => by
      obtain ⟨t, a, b⟩ := h n
      rw [smul_eq_mul, Ideal.mul_top, SModEq.zero, show g s - y = (g s - Ψ t) - (y - Ψ t) by ring]
      exact sub_mem (hg s n t a) b
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := fun s s' => ?_, map_zero' := ?_, map_add' := fun s s' => ?_ }, fun t => ?_⟩
  · exact uniq _ _ fun n => ⟨1, by simp, by simp⟩
  · refine uniq _ _ fun n => ?_
    obtain ⟨t, ht⟩ := dense n s
    obtain ⟨t', ht'⟩ := dense n s'
    refine ⟨t * t', ?_, ?_⟩
    · rw [map_mul, show ψ t * ψ t' - s * s' = (ψ t - s) * ψ t' + s * (ψ t' - s') by ring]
      exact add_mem (Ideal.mul_mem_right _ _ ht) (Ideal.mul_mem_left _ _ ht')
    · rw [map_mul, show g s * g s' - Ψ t * Ψ t' = (g s - Ψ t) * g s' + Ψ t * (g s' - Ψ t') by ring]
      exact add_mem (Ideal.mul_mem_right _ _ (hg s n t ht)) (Ideal.mul_mem_left _ _ (hg s' n t' ht'))
  · exact uniq _ _ fun n => ⟨0, by simp, by simp⟩
  · refine uniq _ _ fun n => ?_
    obtain ⟨t, ht⟩ := dense n s
    obtain ⟨t', ht'⟩ := dense n s'
    refine ⟨t + t', ?_, ?_⟩
    · rw [map_add, add_sub_add_comm]; exact add_mem ht ht'
    · rw [map_add, add_sub_add_comm]; exact add_mem (hg s n t ht) (hg s' n t' ht')
  · exact uniq _ _ fun n => ⟨t, by simp, by simp⟩

end lim

section fin
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R] [IsLocalRing R] [IsNoetherianRing R]

theorem exists_span_mod_pow {P : Ideal R} (hP : P ≤ maximalIdeal R) {d : ℕ} {g : Fin d → R}
    (hg : ∀ r, ∃ c : Fin d → A, r - ∑ j, c j • g j ∈ P) (n : ℕ) :
    ∃ s : Finset R, ∀ r, ∃ v ∈ Submodule.span A (s : Set R), r - v ∈ maximalIdeal R ^ n := by
  classical
  induction n with
  | zero => exact ⟨∅, fun r => ⟨0, zero_mem _, by simp⟩⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨q, hq⟩ := IsNoetherian.noetherian (maximalIdeal R ^ n)
    refine ⟨s ∪ (q ×ˢ Finset.univ).image (fun x : R × Fin d => g x.2 * x.1), fun r => ?_⟩
    obtain ⟨v, hv, hr⟩ := hs r
    suffices H : ∀ y ∈ maximalIdeal R ^ n, ∃ u ∈ Submodule.span A (↑((q ×ˢ Finset.univ).image (fun x : R × Fin d => g x.2 * x.1)) : Set R),
        y - u ∈ maximalIdeal R ^ (n + 1) by
      obtain ⟨u, hu, hy⟩ := H _ hr
      refine ⟨v + u, ?_, by rwa [← sub_sub]⟩
      rw [Finset.coe_union, Submodule.span_union]
      exact Submodule.add_mem_sup hv hu
    intro y hy
    have hy' := hq.symm ▸ hy
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hy'
    choose c hc using fun x : R => hg (f x)
    refine ⟨∑ x ∈ q, ∑ j, c x j • (g j * x), ?_, ?_⟩
    · exact sum_mem fun x hx => sum_mem fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(x, j), by simp [hx], rfl⟩)))
    · rw [← hf, ← Finset.sum_sub_distrib]
      refine sum_mem fun x hx => ?_
      rw [smul_eq_mul, show f x * x - ∑ j, c x j • (g j * x) = (f x - ∑ j, c x j • g j) * x by
        simp only [sub_mul, Finset.sum_mul, smul_mul_assoc], pow_succ']
      exact Ideal.mul_mem_mul (hP (hc x)) (hq ▸ Submodule.subset_span (Finset.mem_coe.2 hx))

omit [IsNoetherianRing R] in
theorem mem_map_pow_of_coeff [IsNoetherianRing A] {n : ℕ} (ψ : R ⊗[A] A⟦X⟧ →ₐ[A] R⟦X⟧)
    (hψ : ∀ r a, ψ (r ⊗ₜ a) = PowerSeries.C r * PowerSeries.map (algebraMap A R) a)
    {d : ℕ} {g : Fin d → R} (hg : ∀ r, ∃ c : Fin d → A, r - ∑ j, c j • g j ∈ maximalIdeal R ^ n)
    {t : R ⊗[A] A⟦X⟧} (ht : ∀ i, PowerSeries.coeff i (ψ t) ∈ maximalIdeal R ^ n) :
    t ∈ (maximalIdeal R ^ n).map (Algebra.TensorProduct.includeLeftRingHom (A := R) (R := A) (B := A⟦X⟧)) := by
  set K := (maximalIdeal R ^ n).map (Algebra.TensorProduct.includeLeftRingHom (A := R) (R := A) (B := A⟦X⟧)) with hK
  have hl : ∀ r ∈ maximalIdeal R ^ n, ∀ a : A⟦X⟧, r ⊗ₜ[A] a ∈ K := fun r hr a => by
    have := K.mul_mem_right ((1 : R) ⊗ₜ[A] a) (hK ▸ Ideal.mem_map_of_mem Algebra.TensorProduct.includeLeftRingHom hr)
    simpa using this
  have rep : ∀ t : R ⊗[A] A⟦X⟧, ∃ a : Fin d → A⟦X⟧, t - ∑ j, g j ⊗ₜ[A] a j ∈ K := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul r a =>
      obtain ⟨c, hc⟩ := hg r
      refine ⟨fun j => c j • a, ?_⟩
      have := hl _ hc a
      rw [TensorProduct.sub_tmul, TensorProduct.sum_tmul] at this
      simpa only [TensorProduct.smul_tmul] using this
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib, add_sub_add_comm]
      exact add_mem ha hb
  have hψK : ∀ x ∈ K, ∀ i, PowerSeries.coeff i (ψ x) ∈ maximalIdeal R ^ n := fun x hx i => by
    have hm : PowerSeries.map (Ideal.Quotient.mk (maximalIdeal R ^ n)) (ψ x) = 0 := by
      refine RingHom.mem_ker.1 ((Ideal.map_le_iff_le_comap.2 fun r hr => ?_ : K ≤ RingHom.ker ((PowerSeries.map (Ideal.Quotient.mk _)).comp ψ.toRingHom)) hx)
      simp [hψ, Ideal.Quotient.eq_zero_iff_mem.2 hr]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congrArg (PowerSeries.coeff i) hm)
  obtain ⟨a, ha⟩ := rep t
  let L : (Fin d → A) →ₗ[A] R ⧸ maximalIdeal R ^ n := Fintype.linearCombination A fun j => Ideal.Quotient.mk _ (g j)
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (LinearMap.ker L) : _)
  have hmem : ∀ i, (fun j => PowerSeries.coeff i (a j)) ∈ LinearMap.ker L := fun i => by
    have h2 := sub_mem (ht i) (hψK _ ha i)
    rw [← map_sub, ← map_sub, sub_sub_cancel, map_sum, map_sum] at h2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, ← Ideal.Quotient.eq_zero_iff_mem.2 h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [hψ, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, mul_comm]
  rw [← hs] at hmem
  choose b hb using fun i => Submodule.mem_span_finset.1 (hmem i)
  have he : ∀ j, a j = ∑ v ∈ s, (v : Fin d → A) j • PowerSeries.mk (fun i => b i v) := fun j => PowerSeries.ext fun i => by
    have := congrFun (hb i).2 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this, map_sum]
    simp [mul_comm]
  have e1 : ∑ j, g j ⊗ₜ[A] a j = ∑ v ∈ s, (∑ j, (v : Fin d → A) j • g j) ⊗ₜ[A] PowerSeries.mk (fun i => b i v) := by
    simp only [he, TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    exact Finset.sum_comm
  have e2 : ∑ j, g j ⊗ₜ[A] a j ∈ K := by
    refine e1 ▸ sum_mem fun v hv => hl _ ?_ _
    have : v ∈ LinearMap.ker L := hs ▸ Submodule.subset_span hv
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap]
  simpa using add_mem ha e2

theorem exists_series_ext [IsNoetherianRing A] {B : Type} [CommRing B] (J : Ideal B) [IsAdicComplete J B] (β : A⟦X⟧ →+* B) (γ : R →+* B)
    (compat : γ.comp (algebraMap A R) = β.comp PowerSeries.C) (hγ : ∀ r ∈ maximalIdeal R, γ r ∈ J)
    {P : Ideal R} (hP : P ≤ maximalIdeal R) {d : ℕ} {g : Fin d → R} (hg : ∀ r, ∃ c : Fin d → A, r - ∑ j, c j • g j ∈ P) :
    ∃ G : R⟦X⟧ →+* B, (∀ r, G (PowerSeries.C r) = γ r) ∧ ∀ a, G (PowerSeries.map (algebraMap A R) a) = β a := by
  classical
  let : Algebra A B := (γ.comp (algebraMap A R)).toAlgebra
  let γ' : R →ₐ[A] B := { γ with commutes' := fun a => rfl }
  let β' : A⟦X⟧ →ₐ[A] B := { β with commutes' := fun a => (RingHom.congr_fun compat a).symm }
  let Ψ : R ⊗[A] A⟦X⟧ →ₐ[A] B := Algebra.TensorProduct.lift γ' β' fun _ _ => Commute.all _ _
  let c' : R →ₐ[A] R⟦X⟧ := { (PowerSeries.C : R →+* R⟦X⟧) with commutes' := fun a => PowerSeries.algebraMap_apply.symm }
  let m' : A⟦X⟧ →ₐ[A] R⟦X⟧ := { PowerSeries.map (algebraMap A R) with commutes' := fun a => (PowerSeries.map_C (algebraMap A R) a).trans PowerSeries.algebraMap_apply.symm }
  let ψ : R ⊗[A] A⟦X⟧ →ₐ[A] R⟦X⟧ := Algebra.TensorProduct.lift c' m' fun _ _ => Commute.all _ _
  have hψ : ∀ r a, ψ (r ⊗ₜ a) = PowerSeries.C r * PowerSeries.map (algebraMap A R) a := fun r a => Algebra.TensorProduct.lift_tmul _ _ _ r a
  have hΨ : ∀ r a, Ψ (r ⊗ₜ a) = γ r * β a := fun r a => Algebra.TensorProduct.lift_tmul _ _ _ r a
  choose s hs using exists_span_mod_pow hP hg
  have hgn : ∀ n r, ∃ c : Fin (s n).card → A, r - ∑ j, c j • ((s n).equivFin.symm j : R) ∈ maximalIdeal R ^ n := fun n r => by
    obtain ⟨v, hv, h⟩ := hs n r
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hv
    refine ⟨fun j => f ((s n).equivFin.symm j), ?_⟩
    rw [(s n).equivFin.symm.sum_comp (fun x : (s n : Finset R) => f x • (x : R)), Finset.sum_coe_sort (s n) (fun x => f x • x), hf]
    exact h
  let E : ℕ → Ideal R⟦X⟧ := fun n => RingHom.ker (PowerSeries.map (Ideal.Quotient.mk (maximalIdeal R ^ n)))
  have hE : ∀ n F, F ∈ E n ↔ ∀ i, PowerSeries.coeff i F ∈ maximalIdeal R ^ n := fun n F => by
    simp only [E, RingHom.mem_ker, PowerSeries.ext_iff, PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨G, hG⟩ := exists_dense_ext ψ.toRingHom Ψ.toRingHom E J
    (fun m n l F hF => (hE m F).2 fun i => Ideal.pow_le_pow_right l ((hE n F).1 hF i))
    (fun n F => by
      choose c hc using hgn n
      refine ⟨∑ j, ((s n).equivFin.symm j : R) ⊗ₜ PowerSeries.mk (fun i => c (PowerSeries.coeff i F) j), (hE _ _).2 fun i => ?_⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_sub, map_sum, ← neg_mem_iff, neg_sub]
      simpa [hψ, PowerSeries.coeff_C_mul, Algebra.smul_def, mul_comm] using hc (PowerSeries.coeff i F))
    (fun n t ht => by
      have hm := mem_map_pow_of_coeff ψ hψ (hgn n) ((hE n _).1 ht)
      refine (Ideal.map_le_iff_le_comap.2 ?_ : _ ≤ (J ^ n).comap Ψ.toRingHom) hm
      intro r hr
      have h1 : γ r ∈ J ^ n := by
        refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hγ : (maximalIdeal R).map γ ≤ J) n ?_
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem γ hr
      simpa [Ideal.mem_comap, hΨ] using h1)
  refine ⟨G, fun r => ?_, fun a => ?_⟩
  · simpa [hψ, hΨ] using hG (r ⊗ₜ 1)
  · simpa [hψ, hΨ] using hG (1 ⊗ₜ a)

end fin
end ArtinAllFieldsProofs.ArcExistence
