import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part03

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {S I G : Type} [Fintype S]
def skP (f : S → I) (n : S → ℤ) : I → ℤ := fun t => ∑ s, if f s = t then n s else 0
theorem sum_fiberSum_smul [Fintype I] [AddCommGroup G] (f : S → I) (n : S → ℤ) (g : I → G) : ∑ t, skP f n t • g t = ∑ s, n s • g (f s) := by
  simp only [skP, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => by simp
theorem support_fiberSum_subset_range (f : S → I) (n : S → ℤ) : support (skP f n) ⊆ Set.range f := fun t ht => by
  by_contra h
  exact ht (Finset.sum_eq_zero fun s _ => if_neg fun e => h ⟨s, e⟩)
theorem fiberSum_apply_of_injective {f : S → I} (hf : Injective f) (n : S → ℤ) (s : S) : skP f n (f s) = n s := by simp [skP, hf.eq_iff]
theorem fiberSum_comp_of_injective {f : S → I} (hf : Injective f) (n : I → ℤ) (hn : support n ⊆ Set.range f) : skP f (n ∘ f) = n := funext fun t => by
  by_cases h : t ∈ Set.range f
  · obtain ⟨s, rfl⟩ := h
    exact fiberSum_apply_of_injective hf _ s
  · rw [show n t = 0 from by_contra fun k => h (hn k)]
    exact Finset.sum_eq_zero fun s _ => if_neg fun e => h ⟨s, e⟩
end
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} (M : GaussModel b F)
def skV (i : Fin M.n) (x : PtL a (M.Fb i)) (c : Pt a) : ∀ j, PtL a (M.Fb j) := Function.update (fun j => (ct a c : PtL a (M.Fb j))) i x
theorem singleTuple_apply_same (i : Fin M.n) (x : PtL a (M.Fb i)) (c : Pt a) : skV M i x c i = x := Function.update_self ..
theorem singleTuple_apply_of_ne {i j : Fin M.n} (h : j ≠ i) (x : PtL a (M.Fb i)) (c : Pt a) : skV M i x c j = ct a c := Function.update_of_ne h ..
theorem skV_on {i : Fin M.n} {x : PtL a (M.Fb i)} (c : Pt a) (h : IsNonconstantPoint a x) : MovesOnlyOnPart a M i (skV M i x c) :=
  ⟨by rw [singleTuple_apply_same]; exact h, c, fun _ hj => singleTuple_apply_of_ne M hj x c⟩
variable {M}
theorem formOfMaps_pushforward_eq_formOfMaps_comp {S I : Type} [Fintype S] [Fintype I] (f : S → I) (p : I → Fin M.n) (v : I → ∀ i, PtL a (M.Fb i)) (n n' : S → ℤ) :
    FormOfMaps a M p v (skP f n) (skP f n') = FormOfMaps a M (p ∘ f) (v ∘ f) n n' := by
  simp only [FormOfMaps, mul_smul, ← Finset.smul_sum]
  rw [sum_fiberSum_smul f n fun s => ∑ t, skP f n' t • (pu a (v s (p t))).comp (pl a (v t (p t)))]
  exact Finset.sum_congr rfl fun s _ => by rw [sum_fiberSum_smul f n' fun t => (pu a (v (f s) (p t))).comp (pl a (v t (p t)))]; rfl
theorem eq_zero_of_formOfMaps_eq_zero_of_triangular [IsAlgClosed κ] (ha : IsLegendreParameter a) (ch : (Pt a →+ Pt a) →+ ℚ) (h1 : ch (AddMonoidHom.id _) = 1) {I : Type} [Fintype I] {p : I → Fin M.n}
    {v : I → ∀ i, PtL a (M.Fb i)} (h0 : ∀ t, MovesOnlyOnPart a M (p t) (v t)) (D : Set I) (r : I → ℕ)
    (t1 : ∀ s ∈ D, ∀ t ∈ D, p s = p t → r t < r s → ch ((pu a (v s (p t))).comp (pl a (v t (p t)))) = 0)
    (t2 : ∀ s ∈ D, ∀ t ∈ D, p s = p t → r s = r t → s = t) (n : I → ℤ) (hn : support n ⊆ D)
    (h : (∀ n', FormOfMaps a M p v n' n = 0) ∨ ∀ n', FormOfMaps a M p v n n' = 0) : n = 0 := by
  have od : ∀ s t, p s ≠ p t → ch ((pu a (v s (p t))).comp (pl a (v t (p t)))) = 0 := fun s t k => by
    obtain ⟨c, hc⟩ := (h0 s).2
    rw [hc _ k.symm]
    exact pushforwardPairingHom_constant_eq_zero (M.rd (p t)).1 ha ch _ (const_mem_constantPoints _ ha c) _ ((notMem_constantPoints_iff _ ha).2 (h0 t).1)
  have dg : ∀ t, ch ((pu a (v t (p t))).comp (pl a (v t (p t)))) ≠ 0 := fun t => pushforwardPairingHom_self_ne_zero (M.rd (p t)).1 ha ch h1 _ ((notMem_constantPoints_iff _ ha).2 (h0 t).1)
  have G : ∀ m m' : I → ℤ, ch (FormOfMaps a M p v m m') = ∑ s, ∑ t, ((m s * m' t : ℤ) : ℚ) * ch ((pu a (v s (p t))).comp (pl a (v t (p t)))) := fun m m' => by
    simp only [FormOfMaps, map_sum, map_zsmul, zsmul_eq_mul]
  by_contra hne
  have hS : (Finset.univ.filter fun t => n t ≠ 0).Nonempty := by
    by_contra k
    exact hne (funext fun t => by_contra fun q => k ⟨t, by simpa using q⟩)
  rcases h with h | h
  · obtain ⟨t0, ht0, hm⟩ := Finset.exists_max_image _ r hS
    have e := G (Pi.single t0 1) n
    rw [h, map_zero, Finset.sum_eq_single t0 (fun s _ k => by simp [Pi.single_eq_of_ne k]) (by simp), Finset.sum_eq_single t0 (fun t _ k => ?_) (by simp)] at e
    · simp only [Pi.single_eq_same, one_mul] at e
      exact (mul_ne_zero (Int.cast_ne_zero.2 (Finset.mem_filter.1 ht0).2) (dg t0)) e.symm
    · by_cases z : n t = 0
      · simp [z]
      by_cases q : p t0 = p t
      · rw [t1 t0 (hn (Finset.mem_filter.1 ht0).2) t (hn z) q (lt_of_le_of_ne (hm t (by simp [z])) fun w =>
          k (t2 t0 (hn (Finset.mem_filter.1 ht0).2) t (hn z) q w.symm).symm), mul_zero]
      · rw [od _ _ q, mul_zero]
  · obtain ⟨s0, hs0, hm⟩ := Finset.exists_min_image _ r hS
    have e := G n (Pi.single s0 1)
    rw [h, map_zero, Finset.sum_congr rfl fun s _ => Finset.sum_eq_single s0 (fun t _ k => by simp [Pi.single_eq_of_ne k]) (by simp),
      Finset.sum_eq_single s0 (fun s _ k => ?_) (by simp)] at e
    · simp only [Pi.single_eq_same, mul_one] at e
      exact (mul_ne_zero (Int.cast_ne_zero.2 (Finset.mem_filter.1 hs0).2) (dg s0)) e.symm
    · by_cases z : n s = 0
      · simp [z]
      by_cases q : p s = p s0
      · rw [t1 s (hn z) s0 (hn (Finset.mem_filter.1 hs0).2) q (lt_of_le_of_ne (hm s (by simp [z])) fun w =>
          k (t2 s (hn z) s0 (hn (Finset.mem_filter.1 hs0).2) q w.symm)), mul_zero]
      · rw [od _ _ q, mul_zero]
theorem sk_eqv {S J : Type} [Fintype S] [Fintype J] (e : S ≃ J) {p : S → Fin M.n} {v : S → ∀ i, PtL a (M.Fb i)} (h : Sk a M p v) :
    Sk a M (p ∘ e.symm) (v ∘ e.symm) := by
  obtain ⟨h0, D, i1, i2, i3⟩ := h
  have sf : ∀ m : S → ℤ, skP e.symm (m ∘ e.symm) = m := fun m => fiberSum_comp_of_injective e.symm.injective m fun z _ => e.symm.surjective z
  have G : ∀ m m' : S → ℤ, FormOfMaps a M (p ∘ e.symm) (v ∘ e.symm) (m ∘ e.symm) (m' ∘ e.symm) = FormOfMaps a M p v m m' := fun m m' => by rw [← formOfMaps_pushforward_eq_formOfMaps_comp, sf, sf]
  have ce : ∀ n : J → ℤ, (n ∘ e) ∘ e.symm = n := fun n => funext fun t => by simp
  have sm : ∀ (m : S → ℤ) j, ∑ t, (m ∘ e.symm) t • (v ∘ e.symm) t j = ∑ z, m z • v z j := fun m j => Equiv.sum_comp e.symm fun z => m z • v z j
  have su : ∀ m : S → ℤ, support (m ∘ e.symm) ⊆ e.symm ⁻¹' D ↔ support m ⊆ D := fun m =>
    ⟨fun k z hz => by simpa using k (show e z ∈ support (m ∘ e.symm) by simpa using hz), fun k t ht => k ht⟩
  refine ⟨fun s => h0 _, e.symm ⁻¹' D, fun i u => ?_, fun n hn k => ?_, fun Q hQ hex => ?_⟩
  · obtain ⟨N, hN, n, hs, hj⟩ := i1 i u
    exact ⟨N, hN, n ∘ e.symm, (su n).2 hs, fun j => by rw [sm]; exact hj j⟩
  · rw [← ce n] at hn k ⊢
    rw [i2 (n ∘ e) ((su _).1 hn) (k.imp (fun k m' => by rw [← G]; exact k _) fun k m' => by rw [← G]; exact k _)]
    rfl
  · have hQ' : ∀ m (N : Fin m → S → ℤ), Q m (fun s => N s ∘ e.symm) ↔ (∀ s, support (N s) ⊆ D) ∧ N ≠ 0 ∧ ∑ s, FormOfMaps a M p v (N s) (N s) = 0 := fun m N => by
      rw [hQ]
      simp only [su, G]
      refine and_congr_right fun _ => and_congr_left fun _ => not_congr ⟨fun k => funext fun s => ?_, fun k => by rw [k]; rfl⟩
      rw [← sf (N s), congrFun k s]
      exact funext fun z => Finset.sum_eq_zero fun t _ => by simp
    obtain ⟨m, N, q, hN⟩ := i3 (fun m N => Q m fun s => N s ∘ e.symm) hQ' (by
      obtain ⟨m, n, q⟩ := hex
      exact ⟨m, fun s => n s ∘ e, by simpa only [ce] using q⟩)
    refine ⟨m, fun s => N s ∘ e.symm, q, fun s j k => ?_⟩
    rw [sm] at k
    obtain ⟨z, N', h0', hp, hc⟩ := hN s j k
    exact ⟨e z, N', h0', by simpa using hp, by rw [sm]; simpa using hc⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas
