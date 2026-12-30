import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements

namespace AbsoluteGrothendieck.ConstantClassPlane.Grp
open AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section

variable {K L : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsAlgClosed K] [NontriviallyNormedField L]

theorem gr_closed_range (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) : IsClosed (Set.range φ) := by
  have hi : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφ
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem gr_cont (f : L →+* L) (hf : ∀ a, ‖f a‖ = ‖a‖) : Continuous f :=
  (AddMonoidHomClass.isometry_of_norm f hf).continuous

theorem gr_root (φ : K →+* L) (q : Polynomial K) (hq : q ≠ 0) (t : L) (ht : (q.map φ).eval t = 0) :
    t ∈ Set.range φ := by
  have hc : Multiset.card q.roots = q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have he := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hc
  rw [← he] at ht
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map] at ht
  rcases mul_eq_zero.mp ht with h1 | h1
  · exact absurd h1 (by simpa using hq)
  · rw [Multiset.prod_eq_zero_iff] at h1
    obtain ⟨u, hu, h2⟩ := Multiset.mem_map.mp h1
    refine ⟨u, ?_⟩
    simp only [Function.comp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at h2
    exact (sub_eq_zero.mp h2).symm

theorem gr_desc (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (S : Set K) (F : Subfield K)
    (hF : (F : Set K) = closure (Subfield.closure S : Set K)) (hd : closure {s | isAlgebraicOverSubfield F s} = Set.univ)
    (f : L →+* L) (hf : ∀ a, ‖f a‖ = ‖a‖) (hS : ∀ a ∈ S, f (φ a) ∈ Set.range φ) :
    ∀ a, f (φ a) ∈ Set.range φ := by
  let T : Subfield K := φ.fieldRange.comap (f.comp φ)
  have hT : ∀ a, a ∈ T ↔ f (φ a) ∈ Set.range φ := by
    intro a
    simp only [T, Subfield.mem_comap, RingHom.mem_fieldRange, RingHom.coe_comp, Function.comp_apply,
      Set.mem_range]
  have hTc : IsClosed (T : Set K) := by
    have he : (T : Set K) = (fun a => f (φ a)) ⁻¹' Set.range φ := by
      ext a; exact hT a
    rw [he]
    exact (gr_closed_range φ hφ).preimage
      ((gr_cont f hf).comp (AddMonoidHomClass.isometry_of_norm φ hφ).continuous)
  have h1 : (F : Set K) ⊆ T := by
    rw [hF]
    exact closure_minimal (Subfield.closure_le.mpr (fun a ha => (hT a).mpr (hS a ha))) hTc
  have h2 : {s | isAlgebraicOverSubfield F s} ⊆ T := by
    rintro s ⟨q, hq0, hqF, hqs⟩
    rw [SetLike.mem_coe, hT]
    have hl : q.map (f.comp φ) ∈ Polynomial.lifts φ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact (hT _).mp (h1 (hqF n))
    obtain ⟨q', hq'⟩ := Polynomial.mem_lifts _ |>.mp hl
    refine gr_root φ q' ?_ (f (φ s)) ?_
    · rintro rfl
      rw [Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at hq'
      exact hq0 hq'
    · rw [hq', Polynomial.eval_map]
      have := Polynomial.eval₂_at_apply (p := q) (f.comp φ) s
      rw [RingHom.comp_apply] at this
      rw [this, hqs, map_zero]
  have h3 : Set.univ ⊆ (T : Set K) := hd ▸ closure_minimal h2 hTc
  intro a
  exact (hT a).mp (h3 (Set.mem_univ a))

theorem gr_equiv (φ : K →+* L) (f g : L →+* L) (hfg : ∀ b, f (g b) = b)
    (hf : ∀ a, f (φ a) ∈ Set.range φ) (hg : ∀ a, g (φ a) ∈ Set.range φ) :
    ∃ e : K ≃+* K, ∀ a, φ (e a) = f (φ a) := by
  have hinj : Function.Injective φ := φ.injective
  have hf' : ∀ a, ∃ b, φ b = f (φ a) := hf
  choose u hu using hf'
  let e0 : K →+* K :=
    { toFun := u
      map_one' := hinj (by simp only [hu, map_one])
      map_mul' := fun a b => hinj (by rw [hu, map_mul, map_mul, map_mul, hu, hu])
      map_zero' := hinj (by simp only [hu, map_zero])
      map_add' := fun a b => hinj (by rw [hu, map_add, map_add, map_add, hu, hu]) }
  have hb : Function.Bijective e0 := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have h1 : φ (u a) = φ (u b) := congrArg φ hab
      rw [hu, hu] at h1
      exact hinj (f.injective h1)
    · obtain ⟨c, hc⟩ := hg b
      refine ⟨c, hinj ?_⟩
      change φ (u c) = φ b
      rw [hu, hc, hfg]
  exact ⟨RingEquiv.ofBijective e0 hb, fun a => hu a⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Grp
