import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.MatrixPoissonSummation
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}

theorem exists_itg_mul_eq_weighted_sum (fs : CuspFormsFiniteSupport) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N} (d : ℤ) {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) :
    ∃ (T : Finset (Cls N k)) (w : Cls N k → Om), (∀ c ∈ T, IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d) ∧
      ∀ f : Fam ka K k → Om, DegreeClassIntegral N d (fun g => φ g * f g) = ∑ c ∈ T, w c * f (Quot.out c) := by
  have H := fs ka K Om gen K0 om ψ k fr N d
  have m := fun c hc => H.mem_toFinset (a := c).1 hc
  refine ⟨H.toFinset, fun c => φ (Quot.out c) / (Nat.card {γ // IsInPrincipalCongruenceLevel N ((Quot.out c)⁻¹ * cst γ * Quot.out c)} : Om),
    fun c hc => ⟨(m c hc).1, (m c hc).2.1⟩, fun f => ?_⟩
  unfold DegreeClassIntegral
  rw [finsum_eq_sum_of_support_subset (s := H.toFinset)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [finsum_eq_if, if_pos ⟨(m c hc).1, (m c hc).2.1⟩]
    ring
  · intro c hc
    rw [Function.mem_support, finsum_eq_if] at hc
    split_ifs at hc with z
    · exact H.mem_toFinset.2 ⟨z.1, z.2, φ, h, fun e => hc (by simp [e])⟩
    · exact absurd rfl hc

theorem finsum_units_eq_finsum_sub_nonunits {f : Matrix (Fin k) (Fin k) K → Om} (h : {y | f y ≠ 0}.Finite) :
    ∑ᶠ γ : GL (Fin k) K, f γ.val = ∑ᶠ y, f y - (∑ᶠ y, if ¬ IsUnit y ∧ y ≠ 0 then f y else 0) -
      if IsUnit (0 : Matrix (Fin k) (Fin k) K) then 0 else f 0 := by
  have s : ∀ (p : Matrix (Fin k) (Fin k) K → Prop) [DecidablePred p], (Function.support fun y => if p y then f y else 0).Finite :=
    fun p _ => h.subset fun y hy e => hy (by simp [e])
  have e0 : (if IsUnit (0 : Matrix (Fin k) (Fin k) K) then 0 else f 0) = ∑ᶠ y, if ¬ IsUnit y ∧ y = 0 then f y else 0 := by
    rw [finsum_eq_single _ 0 fun y hy => if_neg fun z => hy z.2]
    simp
  rw [← finsum_mem_range (f := f) Units.val_injective, e0, sub_sub, ← finsum_add_distrib (s _) (s _), eq_sub_iff_add_eq]
  simp only [finsum_eq_if]
  rw [← finsum_add_distrib (s _) (h.subset fun y hy e => hy (by simp [e]))]
  refine finsum_congr fun y => ?_
  by_cases u : IsUnit y
  · rw [if_pos (show y ∈ Set.range Units.val from u)]
    simp [u]
  · rw [if_neg (show y ∉ Set.range Units.val from u)]
    by_cases z : y = 0
    · rw [if_neg fun e => e.2 z, if_pos ⟨u, z⟩]
      simp
    · simp [u, z]

theorem itg_mul_finsum_singular_eq_zero (sg : SingularTermsVanish) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {N} (d : ℤ) {φ : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N φ) (Φ : AdelicMatrixFamily ka K k → Om) (b : Fam ka K k)
    (h1 : ∀ g : Fam ka K k, IsAdelicFamily g → {y | Φ (fun V => (g V)⁻¹.val * y * (b V).val) ≠ 0}.Finite)
    (h2 : ∀ g h : Fam ka K k, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → ∀ y, Φ (fun V => ((g * h) V)⁻¹.val * y * (b V).val) = Φ fun V => (g V)⁻¹.val * y * (b V).val) :
    DegreeClassIntegral N d (fun g => φ g * ∑ᶠ y, if ¬ IsUnit y ∧ y ≠ 0 then Φ (fun V => (g V)⁻¹.val * y * (b V).val) else 0) = 0 := by
  obtain ⟨V₀⟩ : Nonempty (P ka K) := PadicSections.G.ResidueLiftLayer.nonempty_place_of_isFunField₃ fr.2.1
  refine sg ka K Om gen K0 om ψ k fr N d φ k (fun y g => if ¬ IsUnit y ∧ y ≠ 0 then Φ (fun V => (g V)⁻¹.val * y * (b V).val) else 0) h
    (fun y g e => ?_) fun g a => ⟨(h1 g a).subset fun y hy e => hy (by simp only [e, ite_self]), fun y y' x h _ hh e => if_congr ?_ ?_ rfl⟩
  · have z : ¬ IsUnit y ∧ y ≠ 0 := by_contra fun z => e (if_neg z)
    refine ⟨z.2, lt_of_le_of_ne (rank_le_width y) fun r => z.1 ?_⟩
    rw [← mulVec_surjective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (r.trans (by simp))
  · rw [e V₀, Units.isUnit_units_mul, Ne, Units.mul_right_eq_zero]
  · rw [← h2 g h a hh]
    congr 1
    funext V
    rw [e V, mul_assoc x, Pi.mul_apply x, _root_.mul_inv_rev, Units.val_mul, mul_assoc _ _ (_ * y), Units.inv_mul_cancel_left]

theorem godement_jacquet_implication_holds : GodementJacquetImplication := by
  intro _ g0 fs po vc sg i0 ka K Om _ _ _ _ gen K0 om ψ k fr N φ φ' Φ Φ' d d' c c' ft iv hz
  have z : DegreeClassIntegral N d φ = 0 := hz.elim (i0 ka K Om gen K0 om ψ k fr N d φ c) id
  obtain ⟨G1, -, G3⟩ := g0 ka K Om gen K0 om ψ k fr
  have J := (G3 N c.1).1
  have k1 : IsInPrincipalCongruenceLevel N (1 : Fam ka K k) := (J _).1 (one_mem _)
  have ki : ∀ h : Fam ka K k, IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h⁻¹ := fun h a => (J _).1 (inv_mem ((J _).2 a))
  have dx : ∀ g : Fam ka K k, IsAdelicFamily g → ∃ d, IsDeg g d := fun g a => (G1 g g a a).2.1.exists
  have := fr.1
  have := fr.2.2.1
  have q : ∀ n : ℤ, (Nat.card ka : Om) ^ n ≠ 0 := fun n => zpow_ne_zero _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have v := fun {g g' : Fam ka K k} {d d' : ℤ} (a : IsAdelicFamily g) (a' : IsAdelicFamily g') (b : IsDeg g d) (b' : IsDeg g' d') => fourier_transform_matrix_two_sided_mul vc fr (isMatrixFourierTransform_of_isFT fr ft) a a' b b'
  have p := fun {g g' : Fam ka K k} {d d' : ℤ} (a : IsAdelicFamily g) (a' : IsAdelicFamily g') (b : IsDeg g d) (b' : IsDeg g' d') => matrix_poisson_summation po fr (v a a' b b')
  have f1 : ∀ g' g : Fam ka K k, IsAdelicFamily g' → IsAdelicFamily g → {y | Φ (fun V => (g V)⁻¹.val * y * (g' V).val) ≠ 0}.Finite := fun g' g a' a =>
    (p a a' (dx g a).choose_spec (dx g' a').choose_spec).2.1
  have f2 : ∀ g g' : Fam ka K k, IsAdelicFamily g → IsAdelicFamily g' → {y | Φ' (fun V => (g' V)⁻¹.val * y * (g V).val) ≠ 0}.Finite := fun g g' a a' =>
    (p a a' (dx g a).choose_spec (dx g' a').choose_spec).2.2.1.subset fun y hy => mul_ne_zero (q _) hy
  have s1 := fun g' a' => itg_mul_finsum_singular_eq_zero sg fr d c Φ g' (fun g => f1 g' g a') fun g h _ hh y => by
    rw [← iv (fun V => (g V)⁻¹.val * y * (g' V).val) _ _ (ki h hh) k1]
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_one, mul_one, mul_assoc]
  have s2 := fun g a => itg_mul_finsum_singular_eq_zero sg fr d' c' Φ' g (fun g' => f2 g g' a) fun g' h a' hh y => by
    obtain ⟨e, b⟩ := dx g a
    obtain ⟨e', b'⟩ := dx g' a'
    have w := v a (show IsAdelicFamily (g' * h) from a'.subset fun V hV H => hV (mul_mem H (hh V).1)) b
      (show IsDeg (g' * h) e' by rwa [isDeg_mul_of_mem_Kx g' fun V => (hh V).1])
    have r : (fun y : AdelicMatrixFamily ka K k => Φ fun V => (g V)⁻¹.val * y V * ((g' * h) V).val) = fun y => Φ fun V => (g V)⁻¹.val * y V * (g' V).val := by
      funext y
      rw [← iv (fun V => (g V)⁻¹.val * y V * (g' V).val) _ _ k1 hh]
      simp only [Pi.mul_apply, Pi.one_apply, Units.val_mul, Units.val_one, one_mul, mul_assoc]
    rw [r] at w
    exact mul_left_cancel₀ (q _) ((p a a' b b').1 _ w y)
  obtain ⟨T, w, hT, iT⟩ := exists_itg_mul_eq_weighted_sum fs fr d c
  obtain ⟨T', w', hT', iT'⟩ := exists_itg_mul_eq_weighted_sum fs fr d' c'
  have z' : ∑ c ∈ T, w c = 0 := by simpa [z] using (iT fun _ => 1).symm
  simp only [iT, iT'] at s1 s2 ⊢
  generalize hQ : (Nat.card ka : Om) ^ ((k : ℤ) * (d' - d)) = Q
  let S : (AdelicMatrixFamily ka K k → Om) → Fam ka K k → Fam ka K k → Om := fun Φ g b =>
    ∑ᶠ y, if ¬ IsUnit y ∧ y ≠ 0 then Φ (fun V => (g V)⁻¹.val * y * (b V).val) else 0
  let Z : (AdelicMatrixFamily ka K k → Om) → Om := fun Φ => if IsUnit (0 : Matrix (Fin k) (Fin k) K) then 0 else Φ fun _ => 0
  have key : ∀ x ∈ T, ∀ x' ∈ T', MatrixThetaSeries Φ x.out x'.out = Q * MatrixThetaSeries Φ' x'.out x.out + Q * S Φ' x'.out x.out - S Φ x.out x'.out + (Q * Z Φ' - Z Φ) := fun x hx x' hx' => by
    have a := hT x hx
    have a' := hT' x' hx'
    have e1 := finsum_units_eq_finsum_sub_nonunits (f1 _ _ a'.1 a.1)
    have e2 := finsum_units_eq_finsum_sub_nonunits (f2 _ _ a.1 a'.1)
    have e3 := (p a.1 a'.1 a.2 a'.2).2.2.2
    rw [hQ, ← mul_finsum] at e3
    simp only [Matrix.mul_zero, Matrix.zero_mul] at e1 e2
    simp only [MatrixThetaSeries, S, Z, Units.val_mul]
    rw [e1, e2, e3]
    ring
  have t1 : ∑ x ∈ T, ∑ x' ∈ T', w' x' * (w x * S Φ x.out x'.out) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x' hx' => by rw [← Finset.mul_sum, s1 _ (hT' x' hx').1, mul_zero]
  have t2 : ∑ x ∈ T, ∑ x' ∈ T', Q * w x * (w' x' * S Φ' x'.out x.out) = 0 :=
    Finset.sum_eq_zero fun x hx => by rw [← Finset.mul_sum, s2 _ (hT x hx).1, mul_zero]
  have t3 : ∑ x ∈ T, ∑ x' ∈ T', w x * (w' x' * (Q * Z Φ' - Z Φ)) = 0 := by
    rw [← Finset.sum_mul_sum, z', zero_mul]
  have t : ∀ A : Om, A = A + 0 - 0 + 0 := fun A => by ring
  rw [t (Q * _)]
  nth_rw 1 [← t2]
  nth_rw 1 [← t1]
  rw [← t3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_
  rw [key x hx x' hx']
  ring
end PadicSections.G.FunctionFieldLanglands.B2
