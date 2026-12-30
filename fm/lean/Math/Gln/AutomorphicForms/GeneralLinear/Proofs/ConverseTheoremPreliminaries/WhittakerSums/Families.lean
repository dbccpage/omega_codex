import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.SimpleSupercuspidalTypes

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentFamily
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem uni_map {R R' : Type} [CommRing R] [CommRing R'] {n : ℕ} (f : R →+* R') {y : GL (Fin n) R} (h : Uni y) :
    Uni (GeneralLinearGroup.map f y) := by
  intro a b hab
  show f (y.val a b) = _
  rw [h a b hab]; split_ifs <;> simp

theorem uni_one {R : Type} [CommRing R] {n : ℕ} : Uni (1 : GL (Fin n) R) := by
  intro a b _; simp [Matrix.one_apply]

theorem invTranspose_one_eq {R : Type} [CommRing R] {n : ℕ} : transposeInverse₃ (1 : GL (Fin n) R) = 1 :=
  Units.ext (by show (1 : Matrix (Fin n) (Fin n) R)ᵀ = 1; simp)

variable {k : Type} [Field k] [NumberField k]

theorem uni_cmp (hb : AdeleComponentProperties k) {n : ℕ} {y : G k n} (h0 : Uni (glInfiniteComponent y)) (h : ∀ v, Uni (gv v y)) : Uni y := by
  intro a b hab
  apply hb.ext
  · have := h0 a b hab
    change pinf (y.val a b) = _ at this
    rw [this]; split_ifs <;> simp
  · intro v
    have := h v a b hab
    change pv v (y.val a b) = _ at this
    rw [this]; split_ifs <;> simp

theorem part1 (hw : InverseTransposeLongWeylRules) (T : Finset (Pl k)) (c : k) (n : ℕ) (W : G k n → ℂ) (h : Fam T c W) : Fam T (-c) (du W) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw (Ad k) n
  have t0 : ∀ g : G k n, glInfiniteComponent (transposeInverse₃ g) = transposeInverse₃ (glInfiniteComponent g) := (h6 _ pinf).2
  have tv : ∀ v (g : G k n), gv v (transposeInverse₃ g) = transposeInverse₃ (gv v g) := fun v => (h6 _ (pv v)).2
  have wv : ∀ v : Pl k, gv v (wl n : G k n) = wl n := fun v => (h6 _ (pv v)).1
  refine ⟨fun g g' e0 e => h.1 _ _ ?_ ?_, fun y g hy hT => ?_⟩
  · rw [map_mul, map_mul, t0, t0, e0]
  · intro v hv; rw [map_mul, map_mul, tv, tv, e v hv]
  · have e : wl n * transposeInverse₃ (y * g) = (wl n * transposeInverse₃ y * wl n) * (wl n * transposeInverse₃ g) := by
      rw [(h1 y g).1]; simp only [mul_assoc]; rw [← mul_assoc (wl n) (wl n), h3, one_mul]
    show W (wl n * transposeInverse₃ (y * g)) = _ * W (wl n * transposeInverse₃ g)
    rw [e, h.2 _ _ (h4 y hy).1 ?_, (h4 y hy).2, map_neg]
    · congr 2; ring
    · intro v hv
      rw [map_mul, map_mul, tv, wv, hT v hv, invTranspose_one_eq, mul_one]
      exact (hw _ n).2.2.1

theorem part2 (hB : St_base) (T : Finset (Pl k)) (c : k) (m : ℕ) (W : G k (m + 1) → ℂ) (a : G k m → ℂ)
    (hW : Fam T c W) (ha : IsWhittakerTypeWeight T c a) : IsUnipotentEquivariant₃ c (rs W a) := by
  intro y g hy
  have hc := hB.cmp k m
  have hb := hB.bas k
  have hM := hB.mat (Ad k) m
  have hM1 := hB.mat (Ad k) (m + 1)
  obtain ⟨y1, e0, e1⟩ := hc.ex 1 (fun v => if v ∈ T then gv v y else 1) (by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with v hv
    rw [if_neg (by simpa using hv)]; exact one_mem _)
  have u1 : Uni y1 := uni_cmp hb (by rw [e0]; exact uni_one) (fun v => by
    rw [e1]; split_ifs; exacts [uni_map _ hy, uni_one])
  obtain ⟨y2, ey⟩ : ∃ y2, y = y1 * y2 := ⟨y1⁻¹ * y, by simp⟩
  subst ey
  have u2 : Uni y2 := by
    have : y2 = y1⁻¹ * (y1 * y2) := by simp
    rw [this]
    exact (hM.z0 _).1.2 ((hM.qs 0).2.1 _ _ ((hM.qs 0).2.2 _ ((hM.z0 _).1.1 u1)) ((hM.z0 _).1.1 hy))
  have t2 : ∀ v ∈ T, gv v y2 = 1 := by
    intro v hv
    have := e1 v
    rw [if_pos hv, map_mul] at this
    exact mul_left_cancel (a := gv v y1) (by rw [mul_one]; exact this.symm)
  have on1 : IsTrivialOffPlaces T y1 := ⟨e0, fun v hv => by rw [e1, if_neg (by simpa using hv)]⟩
  have A : a (y1 * y2 * g) = psi (algebraMap k _ c * sup 0 y1) * a g := by
    rw [← ha.eqv y1 g u1 on1]; apply ha.dep; intro v hv
    rw [map_mul, map_mul, map_mul, t2 v hv, mul_one]
  have gu0 : ∀ x : G k m, glInfiniteComponent (up m.le_succ x) = up m.le_succ (glInfiniteComponent x) := (hM1.map _ pinf).2.1 m _
  have guv : ∀ v (x : G k m), gv v (up m.le_succ x) = up m.le_succ (gv v x) := fun v => (hM1.map _ (pv v)).2.1 m _
  have B : W (up m.le_succ (y1 * y2 * g)) = psi (algebraMap k _ c * sup 0 y2) * W (up m.le_succ g) := by
    have := hW.2 (up m.le_succ y2) (up m.le_succ g)
      ((hM1.z0 _).2.1.2 ((hM1.up m _ y2).2.2.1 0 ((hM.z0 _).2.1.1 u2))) (fun v hv => by rw [guv, t2 v hv, map_one])
    rw [(hM1.up m _ y2).2.2.2.1 0] at this
    rw [← this]
    apply hW.1
    · simp only [map_mul, gu0, e0, map_one, one_mul]
    · intro v hv
      have e1' : gv v y1 = 1 := on1.2 v (by simpa using hv)
      simp only [map_mul, guv, e1', map_one, one_mul]
  show W (up m.le_succ (y1 * y2 * g)) * a (y1 * y2 * g) = _ * (W (up m.le_succ g) * a g)
  rw [A, B, hM.sup 0 y1 y2 u1 u2, mul_add, (hB.psi k).1]; ring

theorem main : St_base → InverseTransposeLongWeylRules → St_fam := fun hB hw _ _ _ T c =>
  ⟨fun n W h => part1 hw T c n W h, fun m W a hW ha => part2 hB T c m W a hW ha⟩

end GeneralLinearForms.Proofs₂.UnipotentFamily
