import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
section
variable {J : Type} [Group J] {N : Subgroup J}
@[to_additive (dont_translate := J)]
theorem ge_prod [Fintype (J ⧸ N)] {M : Type} [CommMonoid M] (F : J → M) (h : ∀ s, ∀ n ∈ N, F (s * n) = F s) (t : J) : ∏ q : J ⧸ N, F (t * q.out) = ∏ q : J ⧸ N, F q.out := by
  refine Fintype.prod_equiv (MulAction.toPerm t) _ _ fun q => ?_
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N (t * q.out)
  have : (MulAction.toPerm t q : J ⧸ N) = (t * q.out : J) := (MulAction.Quotient.mk_smul_out N t q).symm
  rw [this, e, h _ _ n.2]
variable {A : Type} [CommRing A] [MulSemiringAction J A]
theorem span_twisted_invariants_eq_top [N.Normal] [Finite (J ⧸ N)] (sep : ∀ m : Ideal A, m.IsMaximal → ∀ s ∉ N, ∃ b, (∀ n ∈ N, n • b = b) ∧ s • b - b ∉ m)
    (v : J → A) (hv : ∀ s t, v (s * t) = v s * s • v t) (h1 : ∀ n ∈ N, v n = 1) : Ideal.span {g | ∀ s, v s * s • g = g} = ⊤ := by
  have := Fintype.ofFinite (J ⧸ N)
  by_contra ne
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
  let χ : J ⧸ N → (FixedPoints.subring A N →* A ⧸ m) := fun q =>
    ((Ideal.Quotient.mk m).comp ((MulSemiringAction.toRingHom J A q.out).comp (FixedPoints.subring A N).subtype)).toMonoidHom
  have inj : Function.Injective χ := fun q r e => by
    by_contra ne
    have : q.out * r.out⁻¹ ∉ N := fun h => ne (by
      rw [← q.out_eq', ← r.out_eq', eq_comm, QuotientGroup.eq]
      exact Subgroup.Normal.mem_comm inferInstance h)
    obtain ⟨b, f, k⟩ := sep m hm _ this
    have := DFunLike.congr_fun e ⟨r.out⁻¹ • b, fun n => by
      show n.1 • r.out⁻¹ • b = _
      rw [eq_inv_smul_iff, smul_smul, smul_smul]
      exact f _ (Subgroup.Normal.conj_mem inferInstance _ n.2 _)⟩
    replace this : Ideal.Quotient.mk m (q.out • r.out⁻¹ • b) = Ideal.Quotient.mk m (r.out • r.out⁻¹ • b) := this
    rw [smul_inv_smul, smul_smul, Ideal.Quotient.eq] at this
    exact k this
  have li := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (FixedPoints.subring A N) (A ⧸ m)).comp χ inj) (fun q => Ideal.Quotient.mk m (v q.out)) (by
    ext b
    have : ∑ q : J ⧸ N, v q.out * q.out • b.1 ∈ m := le (Ideal.subset_span fun s => by
      refine Eq.trans ?_ (ge_sum (fun s => v s * s • b.1) (fun s n hn => by
        simp only [hv, h1 n hn, smul_one, mul_one, mul_smul]; rw [show n • b.1 = b.1 from b.2 ⟨n, hn⟩]) s)
      rw [Finset.smul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [hv, smul_mul', mul_smul, mul_assoc])
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum] at this
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl fun q _ => (map_mul _ _ _).symm).trans this) (1 : J)
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N (1 : J)
  rw [e, one_mul, h1 _ n.2, map_one] at li
  exact one_ne_zero li
end
theorem ge_ind {A Z : Type} [CommRing A] {ε : A} (he : ε * ε = ε) (π : Z → A) (P : Z → Prop) (L L' : Set A) (nz : ∀ z, P z → ∀ a, π z * a = 0 → a = 0)
    (l1 : ∀ g ∈ L, ∀ z, P z → ∀ g', ε * g = π z * g' → g' ∈ L) (sp : Ideal.span L' = ⊤)
    (d : ∀ g ∈ L, ∀ h ∈ L', ∀ z, P z → ∃ w a, (w = 0 ∨ IsUnit w) ∧ ε * (g * h) = ε * (w + π z * a)) (l : List Z) (hl : ∀ z ∈ l, P z) :
    ∀ g ∈ L, g ∣ ε * (l.map π).prod → ∃ g ∈ L, g ∣ ε := by
  induction l with
  | nil => exact fun g a b => ⟨g, a, by simpa using b⟩
  | cons z l ih =>
    rintro g hg ⟨x, hx⟩
    have pz := hl z (by simp)
    replace ih := ih fun y hy => hl y (by simp [hy])
    rw [List.map_cons, List.prod_cons] at hx
    by_cases c : ∀ h ∈ L', π z ∣ ε * g * h
    · have : ∀ h ∈ Ideal.span L', π z ∣ ε * g * h := fun h hh => Submodule.span_induction c (by simp) (fun a b _ _ u w => mul_add (ε * g) a b ▸ dvd_add u w)
        (fun a b _ u => by rw [smul_eq_mul, mul_left_comm]; exact u.mul_left _) hh
      obtain ⟨g', e⟩ := this 1 (sp ▸ trivial)
      rw [mul_one] at e
      refine ih g' (l1 g hg z pz g' e) ⟨x, sub_eq_zero.1 (nz z pz _ ?_)⟩
      linear_combination ε * hx + x * e - π z * (l.map π).prod * he
    · push Not at c
      obtain ⟨h, hh, c⟩ := c
      obtain ⟨w, a, rfl | ⟨w, rfl⟩, e⟩ := d g hg h hh z pz
      · exact (c ⟨ε * a, by linear_combination e⟩).elim
      · refine ih g hg ⟨w⁻¹.1 * (ε * h * (l.map π).prod - a * x), ?_⟩
        have := w.inv_mul
        linear_combination -(w⁻¹.1 * (l.map π).prod) * e - w⁻¹.1 * a * hx - ε * (l.map π).prod * this
end ProPGrothendieck.PadicSimpsonCocycles
