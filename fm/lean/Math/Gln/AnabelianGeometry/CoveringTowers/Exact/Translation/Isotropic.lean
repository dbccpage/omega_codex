import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Translation

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {ι : F →+* F} (B : V →ₗ[F] V →ₛₗ[ι] F)

structure IsPlane (x y : V) : Prop where
  independent : LinearIndependent F ![x, y]
  left : B x x = 0
  right : B y y = 0
  orthogonal : B x y = 0

structure IsUnitarySpace : Prop where
  two_ne_zero : (2 : F) ≠ 0
  involutive : ∀ a, ι (ι a) = a
  exists_imaginary : ∃ w ≠ 0, ι w = -w
  skew : ∀ v w, B w v = -ι (B v w)
  perfect : ∀ f : Module.Dual F V, ∃ w, ∀ v, B v w = f v
  exists_plane : ∃ x y, IsPlane B x y

def rankOne (x y : V) : Module.End F V := (B.flip y).smulRight x

@[simp]
theorem rankOne_apply (x y v : V) : rankOne B x y v = B v y • x := rfl

variable {B} {x y : V}

theorem IsPlane.ne_zero (P : IsPlane B x y) : x ≠ 0 := P.independent.ne_zero 0

theorem IsPlane.notMem (P : IsPlane B x y) : y ∉ F ∙ x := by
  simpa [Submodule.mem_span_singleton] using (LinearIndependent.pair_iff' P.ne_zero).1 P.independent

theorem IsPlane.of_notMem (h₀ : x ≠ 0) (h : y ∉ F ∙ x) (hx : B x x = 0) (hy : B y y = 0)
    (hxy : B x y = 0) : IsPlane B x y :=
  ⟨(LinearIndependent.pair_iff' h₀).2 (by simpa [Submodule.mem_span_singleton] using h), hx, hy, hxy⟩

namespace IsUnitarySpace

variable (h : IsUnitarySpace B)
include h

theorem symm (hxy : B x y = 0) : B y x = 0 := by simp [h.skew x y, hxy]

theorem swap (P : IsPlane B x y) : IsPlane B y x :=
  ⟨LinearIndependent.pair_symm_iff.1 P.independent, P.right, P.left, h.symm P.orthogonal⟩

theorem isotropic_add (P : IsPlane B x y) (a b : F) : B (a • x + b • y) (a • x + b • y) = 0 := by
  simp [P.left, P.right, P.orthogonal, h.symm P.orthogonal]

theorem exists_separating (hx : x ∉ F ∙ y) : ∃ v, B x v = 1 ∧ B y v = 0 := by
  obtain ⟨f, hf, hfx⟩ := LinearMap.exists_extend_of_notMem (0 : (F ∙ y) →ₗ[F] F) hx 1
  obtain ⟨v, hv⟩ := h.perfect f
  exact ⟨v, (hv x).trans hfx,
    (hv y).trans (LinearMap.congr_fun hf ⟨y, Submodule.mem_span_singleton_self y⟩)⟩

theorem exists_isotropic (hx : B x x = 0) (hy : B x y ≠ 0) :
    ∃ c : F, B (y + c • x) (y + c • x) = 0 := by
  have h₂ := h.two_ne_zero
  have h₁ : ι (B y y) = -B y y := by linear_combination h.skew y y
  have h₃ : ι (B x y) ≠ 0 := by simpa using hy
  refine ⟨-B y y / (2 * B x y), ?_⟩
  simp [hx, h.skew x y, h₁, map_ofNat]
  field_simp
  ring

theorem exists_dual (P : IsPlane B x y) (t : F) : ∃ v, B v v = 0 ∧ B x v = 1 ∧ B y v = t := by
  obtain ⟨v, hxv, hyv⟩ := h.exists_separating (h.swap P).notMem
  obtain ⟨w, hyw, hxw⟩ := h.exists_separating P.notMem
  obtain ⟨c, hc⟩ := h.exists_isotropic (y := v + ι t • w) P.left (by simp [hxv, hxw])
  exact ⟨_, hc, by simp [hxv, hxw, P.left], by simp [hyv, hyw, h.symm P.orthogonal, h.involutive]⟩

theorem le_of_isotropic {U N : Submodule F V} (hN : ∀ v ∈ U, B v v = 0 → v ∈ N) (hx : x ∈ U)
    (hy : y ∈ U) (hxx : B x x = 0) (hxy : B x y ≠ 0) : U ≤ N := by
  have key (v) (hv : v ∈ U) (hxv : B x v ≠ 0) : v ∈ N := by
    obtain ⟨c, hc⟩ := h.exists_isotropic hxx hxv
    exact (N.add_mem_iff_left (N.smul_mem c (hN x hx hxx))).1 (hN _ (U.add_mem hv (U.smul_mem c hx)) hc)
  intro v hv
  by_cases hxv : B x v = 0
  · exact (N.add_mem_iff_left (key y hy hxy)).1 (key _ (U.add_mem hv hy) (by simpa [hxv]))
  · exact key v hv hxv

theorem mem_of_isotropic (N : Submodule F V) (hN : ∀ v ≠ 0, B v v = 0 → v ∈ N) (v : V) : v ∈ N := by
  obtain ⟨x, y, P⟩ := h.exists_plane
  obtain ⟨w, -, hw, -⟩ := h.exists_dual P 0
  refine h.le_of_isotropic (U := ⊤) (y := w) (fun v _ hv => ?_) trivial trivial P.left (by simp [hw]) trivial
  by_cases h₀ : v = 0
  exacts [h₀ ▸ N.zero_mem, hN v h₀ hv]

theorem exists_isPlane (h₀ : x ≠ 0) (hx : B x x = 0) : ∃ y, IsPlane B x y := by
  obtain ⟨u, v, P⟩ := h.exists_plane
  by_contra! hn
  have key (a b : F) (hab : a * B u x + b * B v x = 0) : ∃ c : F, c • x = a • u + b • v :=
    Submodule.mem_span_singleton.1 <| by_contra fun hc =>
      hn _ (.of_notMem h₀ hc hx (h.isotropic_add P a b) (h.symm (by simpa using hab)))
  have hind := LinearIndependent.pair_iff.1 P.independent
  have hz : B u x = 0 ∧ B v x = 0 := by
    obtain ⟨c, hc⟩ := key (B v x) (-B u x) (by ring)
    by_cases hc₀ : c = 0
    · simpa [and_comm] using hind _ _ (hc.symm.trans (by simp [hc₀]))
    · exact ⟨by simpa [hc₀, P.left, P.orthogonal] using congrArg (B u) hc,
        by simpa [hc₀, P.right, h.symm P.orthogonal] using congrArg (B v) hc⟩
  obtain ⟨c, hc⟩ := key 1 0 (by simp [hz])
  obtain ⟨d, hd⟩ := key 0 1 (by simp [hz])
  have := (hind (-d) c (by linear_combination (norm := module) d • hc - c • hd)).2
  exact P.ne_zero (by simpa [this] using hc.symm)

theorem connected {Q : V → Prop} (step : ∀ v w, B w w = 0 → B v w ≠ 0 → Q v → Q w) (hQ : Q x)
    (hx : x ≠ 0) (hy : y ≠ 0) (hyy : B y y = 0) : Q y := by
  by_cases hxy : B x y = 0
  swap
  · exact step x y hyy hxy hQ
  obtain ⟨v, hxv, hyv⟩ : ∃ v, B x v ≠ 0 ∧ B y v ≠ 0 := by
    obtain ⟨v, hv, -⟩ := h.exists_separating (x := x) (y := 0) (by simpa)
    obtain ⟨w, hw, -⟩ := h.exists_separating (x := y) (y := 0) (by simpa)
    by_contra! hn
    have h₁ := hn v (by simp [hv])
    have h₂ : B x w = 0 := by_contra fun h₂ => by simpa [hw] using hn w h₂
    simpa [hv, hw, h₁, h₂] using hn (v + w)
  obtain ⟨c, hc⟩ := h.exists_isotropic hyy hyv
  exact step _ y hyy (mt h.symm (by simpa [hyy])) (step x _ hc (by simpa [hxy]) hQ)

theorem map_smul_of_orthogonal (D : Module.End ℤ V) (hD : ∀ x y, IsPlane B x y → B (D x) y = 0) (a : F)
    (v : V) : D (a • v) = a • D v := by
  have line (x) (hx : B x x = 0) : ∃ c : F, c • x = D x := by
    by_cases h₀ : x = 0
    · simp [h₀]
    obtain ⟨y, P⟩ := h.exists_isPlane h₀ hx
    obtain ⟨w, hyw, hxw⟩ := h.exists_separating P.notMem
    have : LinearMap.ker (B x) ≤ LinearMap.ker (B (D x)) := by
      refine h.le_of_isotropic (fun v hxv hv => ?_) P.orthogonal hxw P.right (by simp [hyw])
      by_cases hm : v ∈ F ∙ x
      · have := hD x (v + y) (.of_notMem h₀ (mt (Submodule.add_mem_iff_right _ hm).1 P.notMem) hx
          (by obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hm
              simpa only [one_smul] using h.isotropic_add P c 1) (by simpa [P.orthogonal] using hxv))
        simpa [hD x y P] using this
      · exact hD x v (.of_notMem h₀ hm hx hv hxv)
    refine Submodule.mem_span_singleton.1 (by_contra fun hn => ?_)
    obtain ⟨v, h₁, h₂⟩ := h.exists_separating hn
    exact one_ne_zero (h₁.symm.trans (this h₂))
  refine h.mem_of_isotropic
    { carrier := {v | ∀ a : F, D (a • v) = a • D v}
      zero_mem' := by simp
      add_mem' := fun hv hw a => by simp [hv a, hw a]
      smul_mem' := fun c v hv a => by rw [smul_smul, hv, hv, smul_smul] } (fun x h₀ hx => ?_) v a
  obtain ⟨y, P⟩ := h.exists_isPlane h₀ hx
  obtain ⟨c, hc⟩ := line y P.right
  have key (a : F) : D (a • x) = (c * a) • x := by
    obtain ⟨c₁, h₁⟩ := line (a • x) (by simp [hx])
    obtain ⟨c₂, h₂⟩ := line _ (h.isotropic_add P a 1)
    rw [one_smul, map_add, ← hc, ← h₁] at h₂
    obtain ⟨e, rfl⟩ := P.independent.eq_of_pair (s := c₂ * a) (t := c₂) (s' := c₁ * a) (t' := c)
      (by linear_combination (norm := module) h₂)
    rw [← h₁, e, mul_smul]
  intro a
  rw [key, show D x = c • x by simpa using key 1, smul_smul, mul_comm]

section Ring

variable (L : NonUnitalSubring (Module.End F V)) (real : ∀ a, ι a = a → ∀ Z ∈ L, a • Z ∈ L)
  (lie : ∀ u, B u u = 0 → ∀ Z ∈ L, rankOne B u u * Z - Z * rankOne B u u ∈ L)
include real lie

theorem smul_rankOne_mem {Z : Module.End F V} (hZ : Z ∈ L) (hx : B x x = 0) (hZx : B (Z x) x ≠ 0)
    (hy : B y y = 0) : B (Z x) x • rankOne B y y ∈ L := by
  have h₂ := h.two_ne_zero
  have key (Z) (hZ : Z ∈ L) (u) (hu : B u u = 0) : B (Z u) u • rankOne B u u ∈ L := by
    convert real (-2⁻¹) (by simp [map_ofNat]) _ (lie u hu _ (lie u hu Z hZ)) using 1
    ext v
    simp [hu]
    match_scalars
    field_simp
    ring
  by_cases h₀ : y = 0
  · simp [h₀, rankOne]
  refine h.connected (Q := fun y => B (Z x) x • rankOne B y y ∈ L) (fun v w hw hvw hv => ?_)
    (key Z hZ x hx) (by rintro rfl; simp at hZx) h₀ hy
  have hwv : B w v ≠ 0 := mt h.symm hvw
  convert real (B w v * B v w)⁻¹ (by simp [h.skew v w, h.involutive, mul_comm]) _ (key _ hv w hw) using 1
  rw [smul_smul]
  congr 1
  simp
  field_simp

theorem mem_of_apply_ne_zero [FiniteDimensional F V] {Z : Module.End F V} (hZ : Z ∈ L) (hx : B x x = 0)
    (hZx : B (Z x) x ≠ 0) (A : Module.End F V) : A ∈ L := by
  obtain ⟨f, hf, hY⟩ : ∃ f ≠ (0 : F), ∀ y, B y y = 0 → f • rankOne B y y ∈ L :=
    ⟨_, hZx, fun y => h.smul_rankOne_mem L real lie hZ hx hZx⟩
  let N : Submodule F (Module.End F V) :=
    { carrier := {A | ∀ a : F, a • A ∈ L}
      zero_mem' := by simp
      add_mem' := fun hA hA' a => by simpa using L.add_mem (hA a) (hA' a)
      smul_mem' := fun c A hA a => by simpa [mul_smul] using hA (a * c) }
  obtain ⟨u, u', P⟩ := h.exists_plane
  obtain ⟨v, hv, huv, hu'v⟩ := h.exists_dual P 0
  have base : rankOne B u' v ∈ N := fun a => by
    convert L.mul_mem (L.sub_mem (hY _ (h.isotropic_add P 1 (-a / f ^ 2))) (hY u P.left)) (hY v hv) using 1
    ext w
    simp [h.skew u v, h.skew u' v, huv, hu'v]
    match_scalars
    field_simp
  have left (w) : rankOne B w v ∈ N := by
    refine h.mem_of_isotropic (N.comap (LinearMap.smulRightₗ (B.flip v))) (fun w h₀ hw => ?_) w
    refine h.connected (Q := fun w => rankOne B w v ∈ N) (fun x y hy hxy hx a => ?_) base
      (h.swap P).ne_zero h₀ hw
    convert L.mul_mem (hY y hy) (hx (a / (f * B x y))) using 1
    ext w
    simp [smul_smul]
    congr 1
    field_simp
  have right (w w') : rankOne B w w' ∈ N := by
    refine h.mem_of_isotropic (N.comap ((LinearMap.smulRightₗ.flip w).comp B.flip)) (fun w' h₀ hw' => ?_) w'
    refine h.connected (Q := fun w' => rankOne B w w' ∈ N) (fun x y hy hxy hx a => ?_) (left w)
      (by rintro rfl; simp at huv) h₀ hw'
    have hyx : B y x ≠ 0 := mt h.symm hxy
    convert L.mul_mem (hx (a / (f * B y x))) (hY y hy) using 1
    ext w
    simp [smul_smul]
    congr 1
    field_simp
  let b := Module.finBasis F V
  choose c hc using fun i => h.perfect (b.coord i)
  have : A = ∑ i, rankOne B (A (b i)) (c i) := b.ext fun j => by simp [hc, Finsupp.single_apply]
  simpa [← this] using N.sum_mem (t := .univ) (fun i _ => right (A (b i)) (c i)) 1

end Ring

end IsUnitarySpace

end MainClauses.AnabelianReciprocity.Tower.Exact.Translation
