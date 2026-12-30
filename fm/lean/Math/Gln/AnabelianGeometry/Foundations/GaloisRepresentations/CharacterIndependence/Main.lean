import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CharacterIndependence.TwistedCombinations
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison
theorem exists_card_eq_ringExpChar_pow (ka A : Type) [Field ka] [Finite ka] [CommRing A] [Nontrivial A] [Algebra ka A] : ∃ f, Nat.card ka = ringExpChar A ^ f := by
  have := Fintype.ofFinite ka
  obtain ⟨p, hp, f, hp', hf⟩ := FiniteField.card' ka
  have := charP_of_injective_algebraMap (algebraMap ka A).injective p
  have : ExpChar A p := .prime hp'
  exact ⟨f, by rw [ringExpChar.eq A p, Nat.card_eq_fintype_card, hf]⟩
theorem characterIndependence_of_chebotarev : Pts → Rst → Cheb → Kep := by
  intro hp hr hc ka kb _ _ _ l _ A _ _ _ a φ φ' b N R c ga hb h hφ hR hd H
  have := hb.1
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx =>
    pow_eq_zero_iff (pow_ne_zero b Nat.card_pos.ne') |>.1 (by rw [← (hφ x).2, hx, map_zero])
  obtain ⟨⟨e, he⟩, h2⟩ := hr ka kb A A φ hi
  obtain ⟨r, rc, -, r2, r3⟩ := h2 e he
  obtain ⟨f, hf⟩ := exists_card_eq_ringExpChar_pow ka A
  have rb := r3 fun y => ⟨f * b, φ' y, 1, one_ne_zero, by rw [(hφ y).1, hf, ← pow_mul]; simp⟩
  have hφa : φ a ≠ 0 := fun h0 => h.1 (hi (h0.trans (map_zero _).symm))
  have h' := nice h (dvd_mul_right a (φ a)) (mul_ne_zero h.1 hφa)
  let ψ : Fin N → FractionFieldGaloisGroup A → ℕ → PadicAlgCl l := fun i g n => ga i ^ n * ((R i).ρ g⁻¹).val.trace
  have hd' : ∀ i j, (∀ g n, Deg ka g n → ψ i (r g) n = ψ j (r g) n) → i = j := fun i j hij => hd i j fun n _ z hz => by
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    obtain ⟨g, rfl⟩ := rb.2 g
    rw [tr_eq hp hb h (hR i).1.2.2.1 hz.1 hg, tr_eq hp hb h (hR j).1.2.2.1 hz.1 hg]
    exact hij g n (((r2 g).2 n).1.2 (deg_of hp hb h hz.1 hg))
  have hk : ∀ i, ∃ j, ∀ g n, Deg ka g n → ψ j g n = ψ i (r g) n := fun i => by
    by_contra hn
    have := key hp hc hb h' (Sum.elim (fun i => cmp (R i) r rc) R) (Sum.elim c (-c)) (Sum.elim ga ga) ?_ ?_ ?_ (Sum.inl i)
    · rw [Finset.sum_eq_single_of_mem (Sum.inl i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ _ => rfl⟩)] at this
      · exact (hR i).2.1 this
      · rintro (j | j) hj hne
        · refine (hne (congrArg _ (hd' j i fun g n hg => ?_))).elim
          simp only [ψ, ← map_inv r]
          exact (Finset.mem_filter.1 hj).2 g n hg
        · refine (hn ⟨j, fun g n hg => ?_⟩).elim
          simp only [ψ, ← map_inv r]
          exact (Finset.mem_filter.1 hj).2 g n hg
    · rintro (j | j)
      · exact ⟨(hR j).1.1.1, (congrArg _ (rb.2.range_comp fun g => ((R j).ρ g).val)).trans (hR j).1.1.2⟩
      · exact (hR j).1.1
    · rintro (j | j) <;> exact (hR j).2.2
    · intro n hn z hz g hg
      have hz1 := hz.1
      rw [map_mul] at hz1
      have := H n hn z hz
      simp only [fun i => tr_eq hp hb h (hR i).1.2.2.1 (left_ne_zero_of_mul hz1) hg,
        fun i => tr_eq hp hb h (hR i).1.2.2.1 (z := z.comp φ) (right_ne_zero_of_mul hz1) (((r2 g).2 n).2 z hg)] at this
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, add_neg_eq_zero]
      simp only [← map_inv r] at this
      exact this
  choose σ hσ using hk
  have hσi : Function.Injective σ := fun i j hij => hd' i j fun g n hg => by rw [← hσ i g n hg, ← hσ j g n hg, hij]
  let s : Equiv.Perm (Fin N) := Equiv.ofBijective σ hσi.bijective_of_finite
  have it : ∀ m i g n (z : A →ₐ[ka] kb), Frb z n g → Deg ka g n → Frb (z.comp (φ ^ m)) n (r^[m] g) ∧ ψ ((s ^ m) i) g n = ψ i (r^[m] g) n := fun m => by
    induction m with
    | zero => exact fun i g n z h1 _ => ⟨h1, rfl⟩
    | succ m ih =>
      intro i g n z h1 h2
      have := ih i (r g) n _ (((r2 g).2 n).2 z h1) (((r2 g).2 n).1.1 h2)
      rw [pow_succ', pow_succ']
      exact ⟨this.1, (hσ _ g n h2).trans this.2⟩
  have him : Function.Injective (φ ^ orderOf s : A →ₐ[ka] A) := by rw [AlgHom.coe_pow]; exact hi.iterate _
  refine ⟨orderOf s, orderOf_pos s, a * (φ ^ orderOf s) a, mul_ne_zero h.1 fun h0 => h.1 (him (h0.trans (map_zero _).symm)), fun i n hn z hz => ?_⟩
  have hz1 := hz.1
  rw [map_mul] at hz1
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h (z := z) ⟨left_ne_zero_of_mul hz1, hz.2⟩
  obtain ⟨h1, h2⟩ := it (orderOf s) i g n z hg (deg_of hp hb h (left_ne_zero_of_mul hz1) hg)
  rw [pow_orderOf_eq_one] at h2
  rw [tr_eq hp hb h (hR i).1.2.2.1 (left_ne_zero_of_mul hz1) hg, tr_eq hp hb h (hR i).1.2.2.1 (z := z.comp _) (right_ne_zero_of_mul hz1) h1]
  exact (mul_left_cancel₀ (pow_ne_zero n (hR i).2.2) h2).symm
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
