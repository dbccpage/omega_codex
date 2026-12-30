import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.ThickeningEmbedding
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet IsLocalRing
variable {k : Type} [Field k] {X : Variety k} {T : Cone k}

theorem exists_tangent {Λ : Type} [CommRing Λ] [Algebra k Λ] (r : Λ →ₐ[k] k) (sq : ∀ a b, r a = 0 → r b = 0 → a * b = 0) {W : Submodule k Λ} (one : 1 ∈ W) {z : Λ} (n : z ∉ W) :
    ∃ f : Λ →ₗ[k] k, f z ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧ ∀ a b, f (a * b) = r a * f b + r b * f a := by
  obtain ⟨f, ne, l⟩ := Submodule.exists_le_ker_of_notMem n
  refine ⟨f, ne, l, fun a b => ?_⟩
  have := congrArg f (sq (a - r a • 1) (b - r b • 1) (by simp) (by simp))
  simp [sub_mul, mul_sub, show f 1 = 0 from l one] at this
  linear_combination this

theorem sq_of_critical [PerfectField k] {A : Type} [CommRing A] [Algebra k A] [Algebra.EssFiniteType k A] {p : Ideal A} [p.IsPrime] {a : A} (m : a ∈ p)
    (h : Smoothness.Critical k p a) : algebraMap A (Localization.AtPrime p) a ∈ (p ^ 2).map (algebraMap ..) := by
  have : Algebra.EssFiniteType k p.ResidueField := .comp k A _
  have key (Q : Type) [CommRing Q] [Algebra k Q] (φ : A →ₐ[k] Q) (r : Q →ₐ[k] p.ResidueField) (s : Surjective r) (e : ∀ a, r (φ a) = algebraMap _ _ a)
      (sq : ∀ a b, r a = 0 → r b = 0 → a * b = 0) : φ a = 0 := by_contra fun n => by
    obtain ⟨σ, hσ⟩ : ∃ σ : p.ResidueField →ₐ[k] Q, ∀ c, r (σ c) = c :=
      ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (.id ..) r s ⟨2, (pow_two _).trans (bot_unique (Ideal.mul_le.2 fun a p b q => sq a b p q))⟩⟩
    let _ := σ.toAlgebra
    have := IsScalarTower.of_algHom σ
    obtain ⟨f, ne, -, mul⟩ := exists_tangent ⟨r.toRingHom, hσ⟩ sq (Submodule.mem_span_singleton_self 1) (z := φ a) fun h => by
      obtain ⟨c, (q : σ c * 1 = _)⟩ := Submodule.mem_span_singleton.1 h
      obtain rfl : c = 0 := by simpa [hσ, e, Ideal.algebraMap_residueField_eq_zero.2 m] using congrArg r q
      exact n (by simp [← q])
    exact ne (h (.mk' (f.restrictScalars k ∘ₗ φ.toLinearMap) fun a b => by simp [mul, e, Algebra.smul_def]))
  rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.Quotient.eq_zero_iff_mem]
  exact key _ (IsScalarTower.toAlgHom k A (Localization.AtPrime p ⧸ maximalIdeal _ ^ 2))
    (Ideal.Quotient.liftₐ _ (IsScalarTower.toAlgHom k _ p.ResidueField) fun _ h => (residue_eq_zero_iff _).2 (Ideal.pow_le_self two_ne_zero h))
    (residue_surjective.forall.2 fun a => ⟨Ideal.Quotient.mk _ a, rfl⟩) (fun _ => rfl) (Ideal.Quotient.mk_surjective.forall₂.2 fun a b p q =>
      Ideal.Quotient.eq_zero_iff_mem.2 ((pow_two (maximalIdeal _)).ge (Ideal.mul_mem_mul ((residue_eq_zero_iff a).1 p) ((residue_eq_zero_iff b).1 q))))

theorem exists_subring {K : Type} [Field K] (z : X.Point) (w : (X.cut z.ideal).Point) (φ : X.A →+* K) (H : ∀ {g a}, a ∈ X.deg g → (a ∈ z.ideal ↔ φ a = 0)) :
    ∃ S : Subring K, Nonempty (w.Local ≃+* S) ∧ ∀ r, r ∈ S ↔ ∃ b : X.Form, b.val ∉ ((X.cutMap z.ideal).pt w).ideal ∧ ∃ a ∈ X.deg b.deg, r * φ b.val = φ a := by
  have : IsDomain (X.cut z.ideal).A := Ideal.Quotient.isDomain _
  let φ' : (X.cut z.ideal).A →+* K := Ideal.Quotient.lift _ φ (le_of_forms (J := RingHom.ker φ) fun s => (H s.mem).1)
  have inj {g} : ∀ a ∈ (X.cut z.ideal).deg g, φ' a = 0 → a = 0 := by rintro _ ⟨a, h, rfl⟩ e; exact Ideal.Quotient.eq_zero_iff_mem.2 ((H h).2 e)
  have ne (s : (X.cut z.ideal).Form) (n : s.val ∉ w.ideal) : φ' s.val ≠ 0 := mt (inj _ s.mem) (ne_zero_of_notMem n)
  obtain ⟨ψ, e⟩ := exists_local w φ' fun s n => (ne s n).isUnit
  refine ⟨ψ.range, ⟨.ofBijective ψ.rangeRestrict ⟨fun _ _ h => (injective_iff_map_eq_zero ψ).2 (fun r q => ?_) (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩⟩, fun r => ⟨?_, ?_⟩⟩
  · obtain ⟨b, nb, a, ha, rfl⟩ := w.exists_frac r
    rw [inj a ha (by rw [← e nb ha, q, zero_mul]), map_zero]
  · rintro ⟨r, rfl⟩
    obtain ⟨⟨g, _, b, hb, rfl⟩, nb, _, ⟨a, ha, rfl⟩, rfl⟩ := w.exists_frac r
    exact ⟨⟨g, b, hb⟩, mt ((X.cutMap z.ideal).mem_pt hb).1 nb, a, ha, e nb ⟨a, ha, rfl⟩⟩
  · rintro ⟨b, nb, a, ha, q⟩
    replace nb : ((X.cutMap z.ideal).form b).val ∉ w.ideal := mt ((X.cutMap z.ideal).mem_pt b.mem).2 nb
    exact ⟨_, mul_right_cancel₀ (ne _ nb) ((e nb ((X.cutMap z.ideal).map_mem ha)).trans q.symm)⟩

variable [IsAlgClosed k] [X.Projective]

theorem pt_eq_of_linear {σ : Type} [Finite σ] (S : X.System σ) {x y : X.Point} (p : IsMax x) (q : IsMax y) {j : σ} (a : S.val j ∉ x.ideal) (b : S.val j ∉ y.ideal)
    (h : ∀ i (c : k), S.val i - c • S.val j ∈ y.ideal → S.val i - c • S.val j ∈ x.ideal) : S.map.pt x = S.map.pt y := by
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (Point.exists_coords p) (Point.exists_coords q)
  rw [Coords.mem_pt _ (S.mem j)] at a b
  obtain ⟨w, e, H⟩ := (v.map S.map).exists_scale (⟨((u.eval (S.val j) / v.eval (S.val j)) ^ ·), zpow_zero _, zpow_add₀ (div_ne_zero a b)⟩ : AddChar ℤ k)
  rw [← Coords.pt_map, ← Coords.pt_map, ← e]
  refine congrArg _ (Coords.ext (MvPolynomial.algHom_ext fun i => .trans ?_ (H (1 : ℤ) _ (MvPolynomial.isWeightedHomogeneous_X k _ i)).symm))
  have m := sub_mem (S.mem i) (Submodule.smul_mem _ (v.eval (S.val i) / v.eval (S.val j)) (S.mem j))
  have := (u.mem_pt m).1 (h _ _ ((v.mem_pt m).2 (by simp [b])))
  change u.eval (MvPolynomial.aeval S.val (.X i : MvPolynomial σ k)) = _ ^ (1 : ℤ) * v.eval (MvPolynomial.aeval S.val (.X i : MvPolynomial σ k))
  simp at this ⊢
  linear_combination this

theorem Chart.smooth_image [IsDomain X.A] (ψ : Chart X T) {z : T.B.Point} (hz : z ∈ T.B.zeros T.core) (s : (T.B.cut z.ideal).SmoothAlong ⊥) :
    (X.cut (ψ.pt z).ideal).SmoothAlong ⊥ := smoothAlong_of_isMax fun x _ max => by
  obtain ⟨y, l, e⟩ := ψ.exists_ge hz ((pt_generic_cut _).ge.trans ((X.cutMap _).pt_mono (generic_le x)))
  obtain ⟨w, -, hw⟩ := (T.B.cutMap z.ideal).exists_ge ((pt_generic_cut z).trans_le l)
  have hy := mem_zeros_of_le hz l
  obtain ⟨S, ⟨i⟩, p⟩ := exists_subring _ x ((Cone.value hz).comp ψ.hom.toRingHom) (ψ.mem_pt_iff hz)
  obtain ⟨S', ⟨j⟩, q⟩ := exists_subring z w (algebraMap _ z.ideal.ResidueField) (by simp)
  obtain rfl : S = S' := Subring.ext fun r => by
    rw [p, q, hw, ← e]
    refine ⟨fun ⟨b, nb, a, ha, (h : r * Cone.value hz (ψ.hom _) = Cone.value hz (ψ.hom _))⟩ => ?_, fun ⟨v, nv, u, hu, h⟩ => ?_⟩
    · obtain ⟨⟨s, hs, m, hm, f, -⟩, t, ht, m', hm', f', iff⟩ := And.intro (ψ.exists_frac ha 1 y) (ψ.exists_frac b.mem 1 y)
      exact ⟨s * ⟨_, m', hm'⟩, y.isPrime.mul_notMem hs (mt (iff y hy ht).2 nb), _, T.B.mul_mem t.mem hm (add_left_comm ..),
        by simp only [Form.val_mul, map_mul, ← Cone.value_frac hz f, ← Cone.value_frac hz f', ← h]; ring⟩
    · obtain ⟨b, nb, a, ha, f⟩ := ψ.exists_ratio hy (ψ.isMax_of_pt hy (e ▸ (X.cutMap _).isMax_pt max)) 1 hu v.mem nv
      rw [← tr_algebraMap, ← tr_algebraMap, ← map_mul, ← map_mul] at f
      have := Cone.value_congr hz f
      rw [map_mul, map_mul, Cone.value_algebraMap, Cone.value_algebraMap, ← h, ← mul_assoc, mul_comm _ r] at this
      exact ⟨b, nb, a, ha, mul_right_cancel₀ (by simpa using mt (@l _) nv) this⟩
  have := w.regular_local_iff.2 (s.regular w (by simp))
  have := x.regular_local_iff.1 (.of_ringEquiv (j.trans i.symm))
  exact RegularLocal.formallySmooth k

end ArthurParameters.Cut
