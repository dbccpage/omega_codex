import Gln.AnabelianGeometry.PadicSection.Excision.Berkovich

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {x y : BerkovichPoint X} {f : X.Ω}

def MapsToGauss (f : X.Ω) (x : BerkovichPoint X) : Prop :=
  ∀ c, IsAlgebraic X.k c → x (f - c) = max 1 (x c)

theorem exists_residue_of_not_mapsToGauss (h : ¬ MapsToGauss f x) (hf : x f ≤ 1) :
    ∃ a, IsAlgebraic X.k a ∧ x (f - a) < 1 := by
  by_contra! H
  refine h fun c hc => ?_
  rcases le_or_gt (x c) 1 with h1 | h1
  · rw [max_eq_left h1]
    exact ((x.map_sub_le f c).trans (max_le hf h1)).antisymm (H c hc)
  · rw [max_eq_right h1.le, x.map_sub_comm, sub_eq_add_neg]
    exact x.map_add_eq_of_lt (by simpa using hf.trans_lt h1)

theorem eventually_residue_iff (h : ¬ MapsToGauss f x) :
    ∀ᶠ y in 𝓝 x, ∀ c, IsAlgebraic X.k c → x c ≤ 1 → (y (f - c) < 1 ↔ x (f - c) < 1) := by
  by_cases hf : 1 < x f
  · have key (y : BerkovichPoint X) (hy : 1 < y f) (c) (hc : y c ≤ 1) : ¬ y (f - c) < 1 := fun h =>
      hy.not_ge (by simpa using (y.map_add_le (f - c) c).trans (max_le h.le hc))
    filter_upwards [(BerkovichPoint.continuous_apply f).continuousAt.eventually_const_lt hf] with y hy c hc h1
    exact iff_of_false (key y hy c (x.apply_eq_of_isAlgebraic y hc ▸ h1)) (key x hf c h1)
  obtain ⟨a, ha, hx⟩ := exists_residue_of_not_mapsToGauss h (not_lt.1 hf)
  have key (y : BerkovichPoint X) (hy : y (f - a) < 1) (c) : y (f - c) < 1 ↔ y (a - c) < 1 :=
    ⟨fun h => by simpa using (y.map_sub_le _ _).trans_lt (max_lt h hy),
      fun h => by simpa using (y.map_add_le _ _).trans_lt (max_lt hy h)⟩
  filter_upwards [(BerkovichPoint.continuous_apply (f - a)).continuousAt.eventually_lt_const hx] with y hy c hc _
  rw [key y hy, key x hx, x.apply_eq_of_isAlgebraic y (ha.sub hc)]

theorem MapsToGauss.apply_eq (hx : MapsToGauss f x) (hy : MapsToGauss f y) {g : X.Ω}
    (hg : g ∈ X.constants⟮f⟯) : x g = y g := by
  have : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k
  have key (P : Polynomial X.constants) : Polynomial.aeval f P ≠ 0 →
      ∃ r, r ≠ 0 ∧ r ≠ ∞ ∧ x (Polynomial.aeval f P) = r ∧ y (Polynomial.aeval f P) = r := by
    have hP := IsAlgClosed.splits P
    induction hP using Submonoid.closure_induction with
    | one => exact fun _ => ⟨1, by simp⟩
    | mul P Q _ _ hP hQ =>
      rw [map_mul]
      intro h
      obtain ⟨r, r0, rt, rx, ry⟩ := hP (left_ne_zero_of_mul h)
      obtain ⟨s, s0, st, sx, sy⟩ := hQ (right_ne_zero_of_mul h)
      exact ⟨r * s, mul_ne_zero r0 s0, ENNReal.mul_ne_top rt st,
        by rw [x.map_mul (rx ▸ rt) (sx ▸ st), rx, sx], by rw [y.map_mul (ry ▸ rt) (sy ▸ st), ry, sy]⟩
    | mem P hP =>
      obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hP <;> have hc := mem_algebraicClosure_iff.1 c.2
      · rw [Polynomial.aeval_C]
        exact fun h => ⟨_, x.ne_zero_of_isAlgebraic hc h, x.ne_top_of_isAlgebraic hc, rfl,
          y.apply_eq_of_isAlgebraic x hc⟩
      · exact fun _ => ⟨max 1 (x c), by simp, by simpa using x.ne_top_of_isAlgebraic hc,
          by simpa using hx _ hc.neg, by simpa [x.apply_eq_of_isAlgebraic y hc] using hy _ hc.neg⟩
  by_cases h0 : g = 0
  · simp [h0]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hg
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 h0
  obtain ⟨r, r0, rt, rx, ry⟩ := key P hP
  obtain ⟨s, -, -, sx, sy⟩ := key Q hQ
  rw [div_eq_mul_inv, x.map_mul_of_ne (rx ▸ r0) (rx ▸ rt), y.map_mul_of_ne (ry ▸ r0) (ry ▸ rt),
    x.map_inv hQ, y.map_inv hQ, rx, ry, sx, sy]

theorem MapsToGauss.isAlgebraic (hx : MapsToGauss f x) : Algebra.IsAlgebraic X.constants⟮f⟯ X.Ω := by
  have hf : Transcendental X.k f := fun h => by simpa using (hx f h).symm
  have hle : X.k⟮f⟯ ≤ X.constants⟮f⟯.restrictScalars X.k :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self X.constants f)
  let i : X.k⟮f⟯ →+* X.constants⟮f⟯ := (IntermediateField.inclusion hle).toRingHom
  exact ⟨fun a => ((X.isCurve.isAlgebraic_adjoin hf).1 a).ringHom_of_comp_eq i (RingHom.id X.Ω)
    i.injective rfl⟩

variable (Z : X.Cover) [FiniteDimensional X.F Z]

private theorem exists_finset_eqOn : ∃ S : Finset Z, ∀ σ τ : X.Ω →ₐ[X.constants] X.Ω,
    (∀ a ∈ S, σ a = τ a) → ∀ a ∈ Z ⊔ X.geometric, σ a = τ a := by
  obtain ⟨t, -, _⟩ := X.isCurve.finite
  have : Algebra.EssFiniteType X.k X.k⟮t⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
  have := Algebra.EssFiniteType.comp X.k X.k⟮t⟯ X.F
  have := Algebra.EssFiniteType.comp X.k X.F Z
  refine ⟨Algebra.EssFiniteType.finset X.k Z, fun σ τ h => ?_⟩
  have hZ (a : Z) : σ a = τ a := DFunLike.congr_fun (Algebra.EssFiniteType.algHom_ext
    (f := (σ.restrictScalars X.k).comp (Z.val.restrictScalars X.k))
    (g := (τ.restrictScalars X.k).comp (Z.val.restrictScalars X.k)) (H := h)) a
  let E : X.Cover := (σ.toRingHom.eqLocusField τ.toRingHom).toIntermediateField fun a =>
    hZ (algebraMap _ _ a)
  refine show Z ⊔ X.geometric ≤ E from
    sup_le (fun a ha => hZ ⟨a, ha⟩) (IntermediateField.adjoin_le_iff.2 fun a ha => ?_)
  exact (σ.commutes ⟨a, mem_algebraicClosure_iff.2 ha⟩).trans
    (τ.commutes ⟨a, mem_algebraicClosure_iff.2 ha⟩).symm

theorem eventually_mem_pointsOver (x₀ : BerkovichPoint X) (f : X.Ω) :
    ∀ᶠ x in 𝓝 x₀, MapsToGauss f x → x ∈ pointsOver (Z ⊔ X.geometric) x₀.ring := by
  by_cases h : ∃ x, MapsToGauss f x
  swap
  · exact .of_forall fun x hx => (h ⟨x, hx⟩).elim
  obtain ⟨x₁, h₁⟩ := h
  have := h₁.isAlgebraic
  have : Normal X.constants⟮f⟯ X.Ω := ⟨fun _ => IsAlgClosed.splits _⟩
  choose! σ hσ using fun x (hx : MapsToGauss f x) =>
    exists_conj (F := X.constants⟮f⟯) (w := x.ring) (w' := x₁.ring) fun a =>
      show x a ≤ 1 ↔ x₁ a ≤ 1 by rw [hx.apply_eq h₁ a.2]
  obtain ⟨S, hS⟩ := exists_finset_eqOn Z
  let Φ (x : BerkovichPoint X) (a : S) : (minpoly X.constants⟮f⟯ (a.1 : X.Ω)).rootSet X.Ω :=
    ⟨σ x a.1, Polynomial.mem_rootSet'.2
      ⟨Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)),
        minpoly.aeval_algHom _ (σ x).toAlgHom _⟩⟩
  suffices ∀ φ, ∀ᶠ x in 𝓝 x₀, Φ x = φ → MapsToGauss f x → x ∈ pointsOver (Z ⊔ X.geometric) x₀.ring from
    (eventually_all.2 this).mono fun x h => h _ rfl
  intro φ
  by_cases H : ∀ x, Φ x = φ → MapsToGauss f x → ∀ g ∈ Z ⊔ X.geometric, g ∈ x₀.ring → x g ≤ 1
  · exact .of_forall H
  push Not at H
  obtain ⟨y, rfl, hy, g, hg, h₀, hgy⟩ := H
  filter_upwards [(BerkovichPoint.continuous_apply g).continuousAt.eventually_lt_const
    (lt_of_le_of_lt h₀ hgy)] with x hlt hΦ hx
  refine (hlt.ne (x.apply_eq_of_le y (w := x.ring) (E := (Z ⊔ X.geometric).toSubfield)
    (fun _ _ h => h) (fun a ha h => (hσ y hy a).1 ?_) hg)).elim
  have e : σ x a = σ y a := hS ((σ x).toAlgHom.restrictScalars _) ((σ y).toAlgHom.restrictScalars _)
    (fun a ha => congrArg Subtype.val (congrFun hΦ ⟨a, ha⟩)) a ha
  exact e ▸ (hσ x hx a).2 h

end MainClauses.AnabelianReciprocity.PadicSection.Excision
