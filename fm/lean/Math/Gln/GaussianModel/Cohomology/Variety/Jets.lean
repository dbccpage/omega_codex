import Gln.GaussianModel.Cohomology.Variety.Ample
import Gln.GaussianModel.Cohomology.Variety.SmoothDivisors
import Gln.GaussianModel.Cohomology.Variety.LinearEquationCount

noncomputable section
namespace RamanujanBound.Variety

variable {k : Type} [CommRing k] {X : Variety k} {h : X.G}

structure Embeds (X : Variety k) (h : X.G) : Prop where
  polarises : X.Polarises h
  deg_eq {n : ℕ} : 0 < n → X.deg (n • h) = X.deg h ^ n
  generated : X.Generated h

theorem VeryAmple.embeds (hh : X.VeryAmple h) : X.Embeds h := ⟨hh.polarises, hh.deg_eq, hh.generated⟩

theorem Embeds.cut (hh : X.Embeds h) (I : Ideal X.A) [X.Homog I] : (X.cut I).Embeds h :=
  ⟨hh.polarises.cut I, fun pos => (congrArg (Submodule.map _) (hh.deg_eq pos)).trans (Submodule.map_pow _ (Ideal.Quotient.mkₐ k I) _),
    hh.generated.comap (X.cutMap I)⟩

end RamanujanBound.Variety

namespace GaussianCohomology.Bertini
open RamanujanBound Variety Module Filter

variable {k L σ : Type} [Field k] [Field L] [Algebra k L] [Fintype σ] {X : Variety k} [X.Projective] {h : X.G}

def Normal (v : X.A →+* L) (h : X.G) : Prop :=
  ∀ g, ∀ b ∈ X.deg g, ∃ n : ℕ, 0 < n ∧ ∃ p ∈ X.deg (n • h), ∃ q ∈ X.deg (n • h), v q ≠ 0 ∧ v b * v q = v p

theorem exists_normal (hh : X.Ample h) (φ : X.Coords L) :
    ∃ (χ : AddChar X.G L) (ψ : X.Coords L), Normal ψ.eval.toRingHom h ∧ ∀ {g a}, a ∈ X.deg g → ψ.eval a = χ g * φ.eval a := by
  obtain ⟨s, hs, c⟩ := φ.pt.exists_chart
  rw [φ.mem_pt s.mem] at hs
  obtain ⟨χ, d⟩ := c.exists_char
  let θ : s.Away →+* L := IsLocalization.Away.lift (g := φ.eval.toRingHom) s.val (Ne.isUnit hs)
  obtain ⟨ψ, -, e⟩ := φ.exists_scale (θ.toMonoidHom.compAddChar χ⁻¹)
  refine ⟨_, ψ, fun g b hb => ?_, e _ _⟩
  obtain ⟨m, a, ha, q⟩ := d (-g)
  obtain ⟨n, ⟨c, hc, r⟩, p⟩ := ((hh φ.pt (-(m • s.deg))).and (eventually_gt_atTop 0)).exists
  rw [φ.mem_pt hc] at r
  have P : a * b * c ∈ X.deg (n • h) := X.mul_mem (X.mul_mem ha hb rfl) hc
  have Q : s.val ^ m * c ∈ X.deg (n • h) := X.mul_mem (X.pow_mem s.mem m) hc
  replace q : θ (χ (-g)) * φ.eval s.val ^ m = φ.eval a := by simpa [θ] using congrArg θ q
  refine ⟨n, p, _, P, _, Q, (e _ _ Q).trans_ne (mul_ne_zero (AddChar.val_isUnit _ _).ne_zero (by simp [hs, r])), ?_⟩
  change ψ.eval _ * ψ.eval _ = ψ.eval _
  rw [e _ _ P, e _ _ Q, e _ _ hb]
  simp [← q]; ring

variable {F : Type} [Field F] [Algebra k F] [Algebra X.A F] [IsScalarTower k X.A F]

omit [X.Projective] in
theorem derivation_eq_zero (hh : X.Embeds h) (N : Normal (algebraMap X.A F) h) (D : Derivation k F F) {c : F}
    (e : ∀ a ∈ X.deg h, D (algebraMap X.A F a) + c * algebraMap X.A F a = 0) (b : X.A) : D (algebraMap X.A F b) = 0 := by
  have pow {n : ℕ} {a} (m : a ∈ X.deg h ^ n) : D (algebraMap X.A F a) + n * c * algebraMap X.A F a = 0 := by
    induction m using Submodule.pow_induction_on_left' with
    | algebraMap r => simp [← IsScalarTower.algebraMap_apply]
    | add _ _ _ _ _ a b => simp only [map_add]; linear_combination a + b
    | mem_mul a m n b _ ih =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, Nat.cast_succ]
      linear_combination algebraMap X.A F a * ih + algebraMap X.A F b * e a m
  refine X.O.induction (fun g b m => ?_) (fun _ _ a b => by rw [map_add, map_add, a, b, add_zero]) b
  obtain ⟨n, pos, p, hp, q, hq, z, r⟩ := N g b m
  have a := pow (hh.deg_eq pos ▸ hp)
  simp only [← r, Derivation.leibniz, smul_eq_mul] at a
  exact mul_left_cancel₀ z (by linear_combination a - algebraMap X.A F b * pow (hh.deg_eq pos ▸ hq))

variable [X.IsSmooth] {s : σ → X.A} {t : σ → L}

theorem le_card (hh : X.Embeds h) (hs : Submodule.span k (.range s) = X.deg h) (ht : AlgebraicIndependent k t) (ψ : X.Coords L)
    (N : Normal ψ.eval.toRingHom h) (S : Finset L) {P : L → Prop}
    (hP : ∀ (F : Type) [Field F] [Algebra F L] (v : X.A → F), (∀ a, ψ.eval a = algebraMap F L (v a)) → ∀ x, P x → x ∈ Algebra.adjoin F (S : Set L))
    (val : P (∑ i, ψ.eval (s i) * t i)) (der : ∀ D : X.VectorField, P (∑ i, ψ.eval (D.val (s i)) * t i)) :
    1 ≤ S.card ∧ ∀ a ∈ X.deg h, ψ.eval a = 0 → ∀ D : X.VectorField, ψ.eval (D.val a) ≠ 0 → 2 ≤ S.card := by
  obtain ⟨F, _, _, _, _, _, _, _, ev, fr⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : Algebra X.A F) (_ : Algebra F L) (_ : IsScalarTower k X.A F)
      (_ : IsScalarTower k F L) (_ : Algebra.EssFiniteType k F), (∀ a, ψ.eval a = algebraMap F L (algebraMap X.A F a)) ∧
      ∀ z, ∃ a b, algebraMap X.A F a / algebraMap X.A F b = z := by
    have := RingHom.ker_isPrime ψ.eval
    let j := Ideal.ResidueField.liftₐ (RingHom.ker ψ.eval) ψ.eval le_rfl fun _ n => Ne.isUnit n
    let := j.toAlgebra
    refine ⟨(RingHom.ker ψ.eval).ResidueField, _, _, _, this, inferInstance, .of_algHom j, .comp k X.A _,
      fun a => (Ideal.ResidueField.liftₐ_algebraMap ..).symm, fun z => ?_⟩
    obtain ⟨⟨a⟩, ⟨b⟩, -, e⟩ := IsFractionRing.div_surjective (A := X.A ⧸ RingHom.ker ψ.eval) z
    exact ⟨a, b, e⟩
  let v := (IsScalarTower.toAlgHom k X.A F).toLinearMap
  have mem {u : σ → X.A} (p : P (∑ i, ψ.eval (u i) * t i)) : (fun i => algebraMap X.A F (u i)) ∈ equations F t S := by
    simpa [equations, Fintype.linearCombination_apply, Algebra.smul_def, ev] using hP F _ ev _ p
  let j : Derivation k F F × F →ₗ[F] σ → F :=
    ⟨⟨fun x i => x.1 (v (s i)) + x.2 * v (s i), fun _ _ => by ext; simp; ring⟩, fun _ _ => by ext; simp; ring⟩
  have key {x} {u : X.A →ₗ[k] F} (e : j x = u ∘ s) (a) (m : a ∈ X.deg h) : x.1 (algebraMap X.A F a) + x.2 * algebraMap X.A F a = u a :=
    LinearMap.eqOn_span (f := x.1.toLinearMap ∘ₗ v + x.2 • v) (g := u) (Set.eqOn_range.2 e) (hs.ge m)
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun x e => by
    have z := derivation_eq_zero hh (by simpa only [Normal, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, ← (algebraMap F L).map_mul, map_ne_zero,
      (algebraMap F L).injective.eq_iff] using N) x.1 (key (u := 0) e)
    obtain ⟨a, m, n⟩ := hh.generated ψ.pt
    rw [ψ.mem_pt m, ev, map_eq_zero] at n
    refine Prod.ext (Derivation.ext fun y => ?_) (by simpa [z, n] using key (u := 0) e a m)
    obtain ⟨a, b, rfl⟩ := fr y
    simp [Derivation.leibniz_div, z]
  have le : j.range ≤ equations F t S := by
    rintro _ ⟨x, rfl⟩
    refine add_mem (a := fun i => x.1 (v (s i))) ?_ (Submodule.smul_mem _ x.2 (mem val))
    obtain ⟨b, n, r, D, m, e⟩ := ψ.pt.exists_vectorFields (x.1.compAlgebraMap X.A)
    rw [ψ.mem_pt b.mem, ev, map_eq_zero] at n
    rw [← Submodule.smul_mem_iff _ n]
    convert Submodule.sum_mem (t := .univ) _ fun l _ => Submodule.smul_mem _ (m l) (mem (der (D l))) using 1
    ext i
    simpa [v, Algebra.smul_def, mul_comm] using e (s i)
  have a := finrank_equations_le (F := F) ht S
  have b : finrank F j.range = finrank F (Derivation k F F) + 1 := by simp [LinearMap.finrank_range_of_inj inj]
  refine ⟨by have := Submodule.finrank_mono le; omega, fun f m z D n => ?_⟩
  have := Submodule.finrank_lt_finrank_of_lt <| le.lt_of_not_ge fun l => by
    obtain ⟨x, e⟩ := l (mem (der D))
    rw [ev, map_eq_zero] at z
    exact n (by simpa [ev, z, v] using (key (u := v ∘ₗ D.val.toLinearMap) e f m).symm)
  omega

omit [X.Projective] [X.IsSmooth] in
theorem sum_scale {χ : AddChar X.G L} {φ ψ : X.Coords L} (e : ∀ {g a}, a ∈ X.deg g → ψ.eval a = χ g * φ.eval a) {g : X.G} (m : ∀ i, s i ∈ X.deg g) :
    ∑ i, ψ.eval (s i) * t i = χ g * ∑ i, φ.eval (s i) * t i := by simp only [e (m _), Finset.mul_sum, mul_assoc]

theorem not_singular (hh : X.Embeds h) (hs : Submodule.span k (.range s) = X.deg h) (ht : AlgebraicIndependent k t) (φ : X.Coords L)
    (val : ∑ i, φ.eval (s i) * t i = 0) (der : ∀ D : X.VectorField, ∑ i, φ.eval (D.val (s i)) * t i = 0) : False := by
  obtain ⟨χ, ψ, N, e⟩ := exists_normal hh.polarises.ample φ
  have m (i) : s i ∈ X.deg h := hs.le (Submodule.subset_span ⟨i, rfl⟩)
  exact Nat.not_succ_le_zero _ (le_card hh hs ht ψ N ∅ (P := (· = 0)) (fun _ _ _ _ _ _ z => z ▸ zero_mem _) (by rw [sum_scale e m, val, mul_zero])
    fun D => by rw [sum_scale e fun i => D.mem (m i), der, mul_zero]).1

theorem not_singular_double {f : X.Form} (hh : X.VeryAmple f.deg) (hf : f.Transversal) (hs : Submodule.span k (.range s) = X.deg (f.deg + f.deg))
    (ht : AlgebraicIndependent k t) (φ : X.Coords L) {w : L} (two : 2 * w = φ.eval f.val) (val : ∑ i, φ.eval (s i) * t i = -w ^ 2)
    (der : ∀ D : X.VectorField, ∑ i, φ.eval (D.val (s i)) * t i = -(w * φ.eval (D.val f.val))) : False := by
  obtain ⟨χ, ψ, N, e⟩ := exists_normal hh.add_self.polarises.ample φ
  have m (i) : s i ∈ X.deg _ := hs.le (Submodule.subset_span ⟨i, rfl⟩)
  have key (S : Finset L) (H : ∀ (F : Type) [Field F] [Algebra F L] (c : F), ψ.eval f.val = algebraMap F L c → χ f.deg * w ∈ Algebra.adjoin F (S : Set L)) :=
    le_card hh.add_self.embeds hs ht ψ N S (P := fun x => x = -(χ f.deg * w) ^ 2 ∨ ∃ a, x = -(χ f.deg * w * ψ.eval a))
      (by
        rintro F _ _ v ev _ (rfl | ⟨a, rfl⟩)
        exacts [neg_mem (pow_mem (H F _ (ev _)) 2), neg_mem (mul_mem (H F _ (ev _)) (ev a ▸ algebraMap_mem ..))])
      (.inl (by rw [sum_scale e m, val, χ.map_add_eq_mul]; ring))
      fun D => .inr ⟨D.val f.val, by rw [sum_scale e fun i => D.mem (m i), der, e (D.mem f.mem)]; simp only [χ.map_add_eq_mul]; ring⟩
  by_cases z : ψ.eval f.val = 0
  · obtain ⟨D, n⟩ := hf _ ((ψ.mem_pt f.mem).2 z)
    obtain ⟨a, ha, r⟩ := hh.generated ψ.pt
    rw [ψ.mem_pt ha] at r
    rw [ψ.mem_pt (D.mem f.mem)] at n
    simpa using (key {χ f.deg * w} fun _ _ _ _ _ => Algebra.subset_adjoin (by simp)).2 _ (X.mul_mem f.mem ha rfl) (by simp [z]) D (by simp [z, r, n])
  · have q : ψ.eval f.val = 2 * (χ f.deg * w) := by rw [e f.mem, ← two]; ring
    refine Nat.not_succ_le_zero _ (key ∅ fun F _ _ c ev => ?_).1
    convert Subalgebra.algebraMap_mem _ (c / 2) using 1
    rw [map_div₀, ← ev, q, map_ofNat, mul_div_cancel_left₀ _ (left_ne_zero_of_mul (q ▸ z))]

end GaussianCohomology.Bertini
