import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.BoundedExtension
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Nilpotents

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {F : Type} [Field F] [Algebra Qbar F] {X K : IntermediateField Qbar F} {t : Set F} {s f g : F}
  {z : Point F} {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}

def affineForms (C : Coordinates F d) (K : IntermediateField Qbar F) (t : Set F) (s : F) : Submodule Qbar F :=
  .span Qbar {ω | ∃ b ∈ chart K t s, ∃ y : Fin d → F, (∀ i, y i ∈ chart K t s) ∧ b * C.jacobian y = ω}

theorem affineForms_mono {C : Coordinates F d} (h : X ≤ K) : affineForms C X t s ≤ affineForms C K t s :=
  Submodule.span_mono fun _ ⟨b, hb, y, hy, e⟩ => ⟨b, chart_mono h hb, y, fun i => chart_mono h (hy i), e⟩

theorem mul_mem_of_mem_affineForms {C : Coordinates F d} {S : Subalgebra Qbar F} (hS : chart K t s ≤ S)
    (h : ∀ y : Fin d → F, (∀ i, y i ∈ chart K t s) → g * C.jacobian y ∈ S) (hf : f ∈ affineForms C K t s) :
    g * f ∈ S := by
  refine (Submodule.span_le (p := S.toSubmodule.comap (LinearMap.mulLeft Qbar g))).2 ?_ hf
  rintro _ ⟨b, hb, y, hy, rfl⟩
  exact show g * _ ∈ S by rw [mul_left_comm]; exact mul_mem (hS hb) (h y hy)

theorem det_mem {S : Subalgebra Qbar F} {M : Matrix (Fin d) (Fin d) F} (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem value_det {M : Matrix (Fin d) (Fin d) F} (h : ∀ i j, M i j ∈ z.ring) :
    z M.det = (Matrix.of fun j i => z (M i j)).det := by
  let M' : Matrix _ _ z.subalgebra := .of fun i j => ⟨M i j, h i j⟩
  rw [← show (M'.det : F) = M.det from z.subalgebra.val.map_det M', ← Matrix.det_transpose (.of fun j i => z (M i j))]
  exact (z.eval _ le_rfl).map_det M'

open Level in
theorem exists_extension_level (C : Coordinates F d) (hv : IsAbove v ℓ) (hπ : IsProjection t s C.x)
    (hK : IsSmoothLevel K t) (hx : ∀ i, C.x i ∈ K) (hz : ∀ i, C.x i ∈ z.ring ∧ z (C.x i) = 0) {M : Set F}
    (hM : ∀ i, C.x i ∈ M) (hf : f ∈ chart K t s) (hb : IsBoundedModulo v C.x (M ∩ K) f) {ι : Type} [Fintype ι]
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hrad : ∀ w, IsGauss v C.x w → ∀ b ∈ K, HasRadius C w r b) {c : Qbar}
    (hc : c ≠ 0) (hcr : v c < r ^ d) {ν : F} (hν₁ : ν ∈ K ∧ ν ∈ integers v C.x)
    (hν : ∀ y : Fin d → F, (∀ i, y i ∈ chart K t s) → ν * C.jacobian y ∈ regular C.x)
    (hg : g ∈ K ∧ g ∈ integers v C.x) {y : ι → Fin d → F} (hy : ∀ i k, y i k ∈ K ∧ y i k ∈ integers v C.x)
    (hle : ∀ z : Point F, InPolydisc v C.x 1 z → z g ≠ 0 → ∃ i, v (z g) ≤ v c * v (z (ν * C.jacobian (y i))))
    {y₀ : Fin d → F} (hy₀ : ∀ k, y₀ k ∈ K ∧ y₀ k ∈ integers v C.x) (hθ : ν * C.jacobian y₀ ∈ integers v C.x) :
    ∃ δ ∈ affineForms C K t s, HasSimplePole K C.x δ ∧ GaussLE v C.x 1 δ ∧
      (ℓ * ((ℓ * g) ^ (Fintype.card ι + 1) * (ν * C.jacobian y₀))) ^ (Fintype.card ι + 2) * f * C.jacobian y₀ - δ ∈
        Submodule.span Qbar M * affineForms C ⊤ t s := by
  have := Level.essFiniteType hK.fg
  have := Level.isAlgebraic C hx
  have : IsAlgClosure K (AlgebraicClosure F) := ⟨inferInstance, Algebra.IsAlgebraic.trans K F _⟩
  have hch : ∀ {b : K}, b ∈ regular (restrict C hx).x ↔ b.1 ∈ chart K t s := fun {b} => by
    rw [mem_regular_restrict, hπ.mem_chart, and_iff_right b.2]
  have hint : ∀ {b : F} (h : b ∈ K ∧ b ∈ integers v C.x), (⟨b, h.1⟩ : K) ∈ integers v (restrict C hx).x :=
    fun h => (mem_integers_restrict C hx hv).2 h.2
  have hsm : Algebra.Smooth Qbar (regular (restrict C hx).x) :=
    haveI := hK.smooth s hπ.mem
    .of_equiv (A := chart K t s)
      { toFun := fun b => ⟨⟨b, b.2.1⟩, hch.2 b.2⟩
        invFun := fun b => ⟨b.1, hch.1 b.2⟩
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
  have hform : ∀ δ ∈ traceDual (restrict C hx).x, δ.1 ∈ affineForms C K t s := fun δ hδ => by
    obtain ⟨n, b, ω, rfl⟩ := Submodule.mem_span_set'.1 ((mem_traceDual_iff_mem_span _ hsm).1 hδ)
    rw [AddSubmonoidClass.coe_finsetSum]
    refine sum_mem fun i _ => ?_
    obtain ⟨y, hy, e⟩ := (ω i).2
    exact Submodule.subset_span ⟨_, hch.1 (b i).2, _, fun k => hch.1 (hy k), by rw [← coe_jacobian C hx, e]; rfl⟩
  have hN : ∀ m : K, m.1 ∈ M → ∀ δ ∈ traceDual (restrict C hx).x,
      m * δ ∈ (Submodule.span Qbar M * affineForms C ⊤ t s).comap K.val.toLinearMap := fun m hm δ hδ =>
    Submodule.mul_mem_mul (Submodule.subset_span hm) (affineForms_mono le_top (hform δ hδ))
  obtain ⟨σ, hσ, n, m, q, hm, hq, e⟩ := hb
  obtain ⟨δ, hδ, h₁, h₂, h₃⟩ := exists_extension (Ω := AlgebraicClosure F) (restrict C hx) hsm hv
    (z := z.comap K.val) (by simpa using hz) (fun i => hN _ (hM i)) (h := ⟨f, hf.1⟩) (hch.2 hf) (σ := σ) hσ
    (fun k => hN ⟨m k, (hm k).2⟩ (hm k).1) (q := q) hq e hr hr₁ (hasRadius_restrict C hx hrad) hc hcr
    (ν := ⟨ν, hν₁.1⟩)
    (fun δ hδ => (mem_regular_restrict C hx).2 (mul_mem_of_mem_affineForms hπ.chart_le hν (hform δ hδ)))
    ((mem_integers_iff _ hv).1 (hint hν₁)).2 (hint hg) (fun i k => hint (hy i k))
    ((Point.comap_surjective K.val).forall.2 fun z hz => by
      simpa using hle z ((inPolydisc_restrict C hx).1 hz))
    (Submodule.subset_span ⟨_, fun k => hint (hy₀ k), rfl⟩) ((mem_integers_restrict C hx hv).2 (by simpa using hθ))
  refine ⟨δ, hform δ hδ, fun k b hb hbk hbδ => ?_, (gaussLE_restrict C hx).1 h₂, ?_⟩
  · exact (mem_degreeLE_restrict C hx).1
      (h₁ k ⟨b, hb⟩ ((mem_degreeLE_restrict C hx).2 hbk) ((mem_regular_restrict C hx).2 hbδ))
  · rw [Submodule.mem_comap, AlgHom.toLinearMap_apply] at h₃
    simp only [map_sub, map_mul, map_pow, map_natCast] at h₃
    simpa only [IntermediateField.coe_val, coe_jacobian] using h₃

variable {p : ℕ} [Fact p.Prime] (B A : PeriodMap p F)

theorem exists_radius_sup (C : Coordinates F d) (hv : IsAbove v p) (hx : ∀ i, C.x i ∈ B.X) (hX : B.X ≤ A.X) :
    ∃ r > 0, r ≤ 1 ∧ ∀ m, ∃ n, ∀ w, IsGauss v C.x w →
      ∀ b ∈ B.level m ⊔ A.level n, HasRadius C w (r / p ^ n) b := by
  obtain ⟨r, hr, hr₁, κ, h⟩ := Level.exists_radius_level C A fun i => hX (hx i)
  exact ⟨r, hr, hr₁, fun m => by
    simpa [Level.translate] using (h v hv 0 1 le_rfl (by simp) _ (B.level_fg m)).exists⟩

variable (hU : ∀ n, Siegel.Uniqueness p (Fin n)) (hX : B.X ≤ A.X) (hA : IsSmoothLevel A.X B.t)
  (hst : ∀ K, A.X ≤ K → ∀ z : Point F, z.stalk K A.t = z.stalk K B.t)
include hU hX hA hst

theorem isEtaleAt_sup {C : Coordinates F d} (h : C.IsEtaleAt A.X B.t z) :
    C.IsEtaleAt (B.tower ⊔ A.tower) B.t z :=
  haveI := isGalois_of_le A.le_tower
  (((B.isUnramified_tower (hU _) z).mono (hX.trans A.le_tower) le_rfl).sup (.of_le le_rfl)).isEtaleAt
    (hA.isLinearSystem.mono A.le_tower) le_sup_right (isEtaleAt_tower A (hU _) hst h)

theorem exists_local_extension (hL : A.LargeDerivatives) (C : Coordinates F d) (hv : IsAbove v p)
    (hπ : IsProjection B.t s C.x) (hx : ∀ i, C.x i ∈ B.X) (hs : z.InChart B.t s) (hz : ∀ i, z (C.x i) = 0)
    {a : Point F} (ha : ∀ i, C.x i ∈ equations B a s) :
    ∃ C' : Coordinates F d, C'.IsEtaleAt A.X B.t z ∧ ∃ b ∈ z.stalk A.X B.t, z b ≠ 0 ∧
      ∀ f ∈ chart A.X B.t s, IsBoundedModulo v C.x (equations B a s) f →
        ∃ δ ∈ affineForms C (B.tower ⊔ A.tower) B.t s, HasSimplePole A.X C.x δ ∧ GaussLE v C.x 1 δ ∧
          f * b * C.jacobian C'.x - δ ∈ Submodule.span Qbar (equations B a s) * affineForms C ⊤ B.t s := by
  classical
  have ht := hA.isLinearSystem
  have hp : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have hp₀ : (p : Qbar) ≠ 0 := mod_cast hv.prime.ne_zero
  have hvp := v.pos hp₀
  have hch : ∀ {K f}, f ∈ K ∧ f ∈ integers v C.x → f ∈ chart K B.t s := fun h =>
    hπ.mem_chart.2 ⟨h.1, mem_regular_of_mem_integers h.2⟩
  obtain ⟨C', β, hβX, hβ, hzβ, hD, het, ι, _, κ, c, hc, hy⟩ :=
    exists_large_derivatives A (hU _) hst hL ht C hπ hv hs
  replace hy : ∀ n : ℕ, ∃ y : ι → F, (∀ i, y i ∈ A.level n ∧ y i ∈ integers v C.x) ∧
      ∀ z' : Point F, InPolydisc v C.x 1 z' → z' β ≠ 0 → ∃ I : Fin d → ι, z' (C'.jacobian (y ∘ I)) ≠ 0 ∧
        (c * p ^ n * v (z' β) ^ κ) ^ d ≤ v (z' (C'.jacobian (y ∘ I))) := fun n => by
    obtain ⟨y, hy, h⟩ := hy n
    refine ⟨y, hy, fun z' hz' hne => ?_⟩
    obtain ⟨I, M, hM, hle⟩ := h z' hz' hne
    have hs' := hπ.inChart_iff.2 fun i => (hz' i).1
    have hpos := v.pos hne
    have h₁ := pow_le_abv_det hv.isNonarchimedean (by positivity) hM hle
    refine ⟨I, ?_⟩
    rw [Coordinates.jacobian, value_det (M := .of fun i j => C'.D i ((y ∘ I) j)) fun i j =>
      Point.mem_ring_of_mem_stalk ((isEtaleAt_tower A (hU _) hst (het z' hs' hne)).D_mem i _
        (hs'.mem_stalk (chart_mono (A.level_le_tower n) (hch (hy (I j))))))]
    exact ⟨v.pos_iff.1 (lt_of_lt_of_le (by positivity) h₁), h₁⟩
  obtain ⟨y₀, hy₀, hJ₀⟩ : ∃ y₀ : Fin d → F, (∀ i, y₀ i ∈ A.X ∧ y₀ i ∈ integers v C.x) ∧ z (C'.jacobian y₀) ≠ 0 := by
    obtain ⟨y, hy, h⟩ := hy 0
    obtain ⟨I, hI, -⟩ := h z (fun i => ⟨hπ.inChart_iff.1 hs i, by simp [hz]⟩) hzβ
    exact ⟨y ∘ I, fun i => A.level_eq_of_le (Nat.zero_le 2) ▸ hy (I i), hI⟩
  have hdet : ∀ {S : Subalgebra Qbar F} {y : Fin d → F}, (∀ i j, β * C'.D i (y j) ∈ S) →
      β ^ d * C'.jacobian y ∈ S := fun {S y} h => by
    simpa only [Matrix.det_smul, Fintype.card_fin, Coordinates.jacobian] using
      det_mem (M := β • Matrix.of fun i j => C'.D i (y j)) h
  have h₁ := hdet fun i j => hD i _ (hπ.mem_chart.2 ⟨hX (hx j), mem_regular.2 fun _ h => h j⟩)
  have h₂ := hdet fun i j => hD i _ (hch (hy₀ j))
  obtain ⟨r, hr, hr₁, hrad⟩ := exists_radius_sup B A C hv hx hX
  obtain ⟨k, hk, hk₁, hk₂⟩ := ((eventually_pow_lt hv (pow_pos hr d)).and
    ((eventually_smul_mem hv (hπ.chart_le h₁)).and (eventually_smul_mem hv (hπ.chart_le h₂)))).exists
  obtain ⟨π, hπ₀, hπ₁⟩ := hv.exists_btwn le_rfl (show 0 < min 1 (v p ^ k * v p ^ k * c ^ d) by positivity)
  rw [lt_min_iff] at hπ₁
  have hν : ∀ y, (p : Qbar) ^ k • (β ^ d * C'.jacobian C.x) * C.jacobian y =
      (p : Qbar) ^ k • (β ^ d * C'.jacobian y) := fun y => by
    rw [smul_mul_assoc, mul_assoc, ← C'.jacobian_eq_mul]
  let U : Submonoid F :=
    { carrier := {b | b ∈ z.stalk A.X B.t ∧ z b ≠ 0}
      one_mem' := ⟨(z.localRing ht).one_mem, by simp⟩
      mul_mem' := fun h h' => ⟨(z.localRing ht).mul_mem h.1 h'.1, by
        rw [z.value_mul (z.mem_of_value_ne_zero h.2) (z.mem_of_value_ne_zero h'.2)]; exact mul_ne_zero h.2 h'.2⟩ }
  have hUs : ∀ {c : Qbar} {b}, c ≠ 0 → b ∈ U → c • b ∈ U := fun hc h =>
    ⟨(z.localRing ht).smul_mem h.1 _, by rw [z.value_smul]; exact mul_ne_zero hc h.2⟩
  have hUp : (p : F) ∈ U := by simpa [Algebra.smul_def] using hUs hp₀ U.one_mem
  have hUβ : β ∈ U := ⟨hs.mem_stalk (hch ⟨hβX, hβ⟩), hzβ⟩
  have hUJ : C'.jacobian y₀ ∈ U := ⟨(het z hs hzβ).jacobian_mem ht fun i => hs.mem_stalk (hch (hy₀ i)), hJ₀⟩
  have hb := mul_mem (pow_mem (mul_mem hUp (mul_mem (pow_mem (mul_mem hUp (hUs (v.pos_iff.1 hπ₀)
    (pow_mem hUβ (d + κ * d + 1)))) (Fintype.card (Fin d → ι) + 1))
    (hUs (pow_ne_zero k hp₀) (mul_mem (pow_mem hUβ d) hUJ)))) (Fintype.card (Fin d → ι) + 2)) hUJ
  refine ⟨C', het z hs hzβ, _, hb.1, hb.2, fun f hf ⟨σ, hσ, N, m, q, hm, hq⟩ => ?_⟩
  choose l hl using fun i => B.mem_tower.1 (hm i).1.1
  obtain ⟨l₀, hl₀⟩ := Finite.exists_le l
  obtain ⟨n, hn⟩ := hrad l₀
  obtain ⟨y, hy, hJ⟩ := hy n
  have hXK : A.X ≤ B.level l₀ ⊔ A.level n := le_sup_of_le_right (A.le_level n)
  have hKT := sup_le_sup (B.level_le_tower l₀) (A.level_le_tower n)
  have hK : ∀ z' : Point F, ∃ C₁ : Coordinates F d, C₁.IsEtaleAt A.X B.t z' ∧
      C₁.IsEtaleAt (B.level l₀ ⊔ A.level n) B.t z' := fun z' => (hA.exists_isEtaleAt C z').imp fun _ h =>
    ⟨h, (isEtaleAt_sup B A hU hX hA hst h).of_le (ht.mono hXK) hKT fun i => hXK (Point.mem_of_mem_stalk (h.x_mem i))⟩
  have hvc : v (p ^ k * (p ^ n) ^ d) = v p ^ k / (p ^ n) ^ d := by simp [hv.apply_eq, div_eq_mul_inv]
  obtain ⟨δ, hδ, hpole, hG, e⟩ := exists_extension_level C hv hπ
    (isSmoothLevel_of_isEtaleAt (IntermediateField.fg_sup (B.level_fg l₀) (A.level_fg n)) (ht.mono hXK)
      fun z' => (hK z').imp fun _ h => h.2) (fun i => hXK (hX (hx i))) (fun i => ⟨hπ.inChart_iff.1 hs i, hz i⟩) ha
    (chart_mono hXK hf) ⟨σ, hσ, N, m, q, fun i => ⟨hm i, le_sup_of_le_left (B.level_mono (hl₀ i)) (hl i)⟩, hq⟩
    (r := r / p ^ n) (by positivity) ((div_le_self hr.le (one_le_pow₀ hp.le)).trans hr₁) hn
    (c := p ^ k * (p ^ n) ^ d) (by simp [hp₀]) (by rw [hvc, div_pow]; gcongr)
    ⟨hXK (A.X.smul_mem h₁.1), hk₁⟩ (fun y hy => by
      rw [hν]
      refine Subalgebra.smul_mem _ (hdet fun i j => mem_regular.2 fun z' hz' => ?_) _
      obtain ⟨C₁, h, h'⟩ := hK z'
      rw [← hπ.inChart_iff] at hz'
      exact deriv_mem_ring ht hz' h h' (E := β • C'.D i) (hD i) (hz'.mem_stalk (hy j)))
    (g := π • β ^ (d + κ * d + 1)) ⟨hXK (A.X.smul_mem (pow_mem hβX _)), smul_mem_integers hπ₁.1.le (pow_mem hβ _)⟩
    (y := fun I : Fin d → ι => y ∘ I) (fun I j => ⟨le_sup_right (a := B.level l₀) (hy _).1, (hy _).2⟩)
    (fun z' hz' hne => by
      have hβ' : z' β ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨I, hI, hle⟩ := hJ z' hz' hβ'
      refine ⟨I, ?_⟩
      rw [hν, hvc, z'.value_smul, z'.value_smul,
        z'.value_mul (pow_mem (z'.mem_of_value_ne_zero hβ') d) (z'.mem_of_value_ne_zero hI)]
      simp only [map_mul, map_pow, z'.value_pow]
      calc _ ≤ v p ^ k * v p ^ k * c ^ d * v (z' β) ^ (d + κ * d) :=
          mul_le_mul hπ₁.2.le (pow_le_pow_of_le_one (v.nonneg _)
            (((mem_integers_iff_points C hv).1 hβ).2 z' hz') (Nat.le_succ _)) (by positivity) (by positivity)
        _ = v p ^ k / (p ^ n) ^ d * (v p ^ k * (v (z' β) ^ d * (c * p ^ n * v (z' β) ^ κ) ^ d)) := by
          rw [pow_add, pow_mul, mul_pow, mul_pow]; field_simp
        _ ≤ _ := by gcongr)
    (fun j => ⟨hXK (hy₀ j).1, (hy₀ j).2⟩) (by rw [hν]; exact hk₂)
  refine ⟨δ, affineForms_mono hKT hδ, fun m b hb => hpole m b (hXK hb), hG, ?_⟩
  rw [hν, C.jacobian_eq_mul C' y₀] at e
  convert e using 2
  generalize (_ : F) ^ (Fintype.card (Fin d → ι) + 2) = G
  ring

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
