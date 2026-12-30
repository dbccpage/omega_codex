import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.ConstantTerm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.MiddleTerm
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.WhittakerShells
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.LaurentSeriesUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace PairsInductionStep
open BaireCategoryBalls ConstantTermBounds
open scoped Pointwise
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {n m m₁ m₂ : ℕ} {L : Place v}

theorem exists_lift {M : Type} [AddCommGroup M] [Module ℂ M] (T : (GLv v (m₁ + m₂) → ℂ) →ₗ[ℂ] M) (h : ∀ φ ∈ compacts L _, ∀ x, T (fun g => φ (g * lower x)) = T φ) :
    ∃ Λ : (GLv v m₁ → GLv v m₂ → ℂ) →ₗ[ℂ] M, ∀ φ ∈ compacts L _, Λ (constant L φ) = T φ := by
  let c : compactSpace L (m₁ + m₂) →ₗ[ℂ] GLv v m₁ → GLv v m₂ → ℂ := ⟨⟨fun φ => constant L φ, fun φ φ' => funext₂ fun a b => by
    simp [constant, integral_add (integrable φ.2 a b) (integrable φ'.2 a b), mul_add]⟩, fun z φ => funext₂ fun a b => by simp [constant, integral_const_mul, mul_left_comm]⟩
  obtain ⟨Λ, e⟩ := exists_factor c (T ∘ₗ Submodule.subtype _) fun φ z => by
    obtain ⟨r, r0, i⟩ := ((eventually_gt_atTop 0).and (kernel φ.2 z)).exists
    obtain ⟨S, w, -, j, k⟩ := exists_sum φ.2 r
    simpa [h _ φ.2, ← Finset.sum_smul, j, vol_ne r0] using congrArg T (k.symm.trans i)
  exact ⟨Λ, fun φ i => e ⟨φ, i⟩⟩
variable (L) in
def killed (τ : Irr v m) : Submodule ℂ (GLv v m → ℂ) := ⨅ (ℓ : (GLv v m → ℂ) →ₗ[ℂ] τ.V) (_ : ∀ φ ∈ compacts L m, ∀ h, ℓ (fun g => φ (g * h)) = τ.ρ h (ℓ φ)), LinearMap.ker ℓ
variable {τ₁ : Irr v m₁} {τ₂ : Irr v m₂} {F G G' : GLv v m₁ → GLv v m₂ → ℂ} {Λ : (GLv v m₁ → GLv v m₂ → ℂ) →ₗ[ℂ] τ₁.V ⊗[ℂ] τ₂.V}
theorem kills (hΛ : ∀ F ∈ tensors L m₁ m₂, ∀ a' b', Λ (fun a b => F (a * a') (b * b')) = TensorProduct.map (τ₁.ρ a') (τ₂.ρ b') (Λ F)) (h : F ∈ tensors L m₁ m₂)
    (h' : (∀ b, (F · b) ∈ killed L τ₁) ∨ ∀ a, F a ∈ killed L τ₂) : Λ F = 0 := by
  let B : (GLv v m₁ → ℂ) →ₗ[ℂ] (GLv v m₂ → ℂ) →ₗ[ℂ] GLv v m₁ → GLv v m₂ → ℂ := .mk₂ ℂ (fun φ φ' a b => φ a * φ' b) (fun _ _ _ => funext₂ fun _ _ => add_mul ..)
    (fun _ _ _ => funext₂ fun _ _ => mul_assoc ..) (fun _ _ _ => funext₂ fun _ _ => mul_add ..) fun _ _ _ => funext₂ fun _ _ => mul_left_comm ..
  rcases h' with h' | h'
  · refine (Submodule.span_le (p := LinearMap.ker Λ)).2 (Set.image2_subset_iff.2 fun φ i φ' j => by_contra fun k => ?_) (tensors_span h h' (S₂ := compactSpace L _) (tensors_right h))
    obtain ⟨l, o⟩ := exists_contractRight k
    refine o ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 i (contractRight l ∘ₗ Λ ∘ₗ B.flip φ')) fun ξ p a => ?_)
    simpa [contractRight_map, Module.End.one_eq_id, B] using congrArg (contractRight l) (hΛ _ (Submodule.subset_span ⟨ξ, p, φ', j, rfl⟩) a 1)
  · refine (Submodule.span_le (p := LinearMap.ker Λ)).2 (Set.image2_subset_iff.2 fun φ i φ' j => by_contra fun k => ?_) (tensors_span h (S₁ := compactSpace L _) (tensors_left h) h')
    obtain ⟨l, o⟩ := exists_contractLeft k
    refine o ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 j (contractLeft l ∘ₗ Λ ∘ₗ B φ)) fun ξ p b => ?_)
    simpa [contractLeft_map, Module.End.one_eq_id, B] using congrArg (contractLeft l) (hΛ _ (Submodule.subset_span ⟨φ, i, ξ, p, rfl⟩) 1 b)

theorem shells_mem {X Y ι : Type} [DecidableEq ι] {S : Submodule ℂ (X → Y → ℂ)} {F : X → Y → ℂ} (d : X → Y → ι) (h : ∀ k, (fun a b => if d a b = k then F a b else 0) ∈ S) {f : ι → ℂ}
    (hf : f.support.Finite) : (fun a b => f (d a b) * F a b) ∈ S := by
  convert S.sum_mem (t := hf.toFinset) fun k _ => S.smul_mem (f k) (h k) using 1
  ext a b; by_cases f (d a b) = 0 <;> simp [*]
theorem finite_sub (p : ℤ →₀ ℂ) (k : ℤ) : (Function.support fun d => p (k - d)).Finite := p.hasFiniteSupport.preimage sub_right_injective.injOn
theorem shell_mem {A : GLv v m → ℂ} (h : ∀ k, {h | degree h = k}.indicator A ∈ compacts L m) (p : ℤ →₀ ℂ) (k : ℤ) : (fun g => p (k - degree g) * A g) ∈ compacts L m :=
  shells_mem (S := (compactSpace L m).comap (.proj ())) (F := fun _ => A) (fun _ => degree) (fun k => (congrArg (· ∈ compacts L m) (funext fun g => Set.indicator_apply _ A g)).mp (h k)) (finite_sub p k)
theorem constant_degree (f : ℤ → ℂ) (A : GLv v (m₁ + m₂) → ℂ) : constant L (fun g => f (degree g) * A g) = fun a b => f (degree a + degree b) * constant L A a b := by
  ext a b; simp only [constant, degree_mul, degree_blockDiag, degree_lower, add_zero, integral_const_mul, mul_left_comm]
variable (L) in
def Total (G : GLv v m₁ → GLv v m₂ → ℂ) : Prop := ∀ k, (fun a b => if degree a + degree b = k then G a b else 0) ∈ tensors L m₁ m₂
theorem total {A : GLv v (m₁ + m₂) → ℂ} (h : ∀ k, {h | degree h = k}.indicator A ∈ compacts L _) : Total L (constant L A) := fun k => by
  have := constant_mem (shell_mem h (.single 0 1) k)
  rw [constant_degree fun d => Finsupp.single 0 1 (k - d)] at this
  simpa [Finsupp.single_apply, eq_sub_iff_add_eq] using this
theorem Total.shells (h : Total L G) : HasShells L G := fun i j => by
  convert tensors_degree (h (i + j)) fun d e => if d = i ∧ e = j then 1 else 0 using 3 with a b
  split_ifs <;> simp_all
def two (p q : ℤ →₀ ℂ) (i j : ℤ) (G : GLv v m₁ → GLv v m₂ → ℂ) (a : GLv v m₁) (b : GLv v m₂) : ℂ := p (i - degree a) * q (j - degree b) * G a b
theorem two_mem (h : HasShells L G) (p q i j) : two p q i j G ∈ tensors L m₁ m₂ :=
  shells_mem (fun a b => (degree a, degree b)) (fun k => by simpa only [Prod.ext_iff] using h k.1 k.2) (f := fun k => p (i - k.1) * q (j - k.2))
    (((finite_sub p i).prod (finite_sub q j)).subset fun _ => mul_ne_zero_iff.1)
theorem finite_left (h : F ∈ tensors L m₁ m₂) : ∃ D : Finset ℤ, ∀ a b, F a b ≠ 0 → degree a ∈ D := by
  obtain ⟨t, -, C, -, c, -, i, -⟩ := mem_tensors.1 h
  obtain ⟨e, -⟩ := Level.exists_lt (v := v) one_pos
  obtain ⟨S, -, j⟩ := e.cover c
  refine ⟨S.image degree, fun a b k => ?_⟩
  obtain ⟨u, l, o⟩ := (i b).2.2 a k
  obtain ⟨s, p, q, -⟩ := j _ o
  exact Finset.mem_image.2 ⟨s, p, by simpa [degree_mul, degree_inv, degree_uni l, neg_add_eq_zero] using degree_eq_zero_of_mem_maximalCompact q.1⟩
theorem diagonal (h : Total L G) {P Q} (hP : P ∈ laurent v) (hQ : Q ∈ laurent v) (k : ℤ) : ∀ᶠ T : Finset ℤ in atTop,
    (fun a b => coeff v (P * Q) (k - (degree a + degree b)) * G a b) = ∑ i ∈ T, two (coeff v P) (coeff v Q) i (k - i) G := by
  rw [← SeriesExpansions.times_eq hP (Laurent.mul hP hQ) (coeff v Q) 0 fun s _ => ⟨_, SeriesExpansions.hasSum (SeriesExpansions.expands hQ) s, rfl⟩]
  simp only [times]
  generalize coeff v P = p, coeff v Q = q
  obtain ⟨D, hD⟩ := finite_left (shells_mem (fun a b => degree a + degree b) h (finite_sub (.indicator (p.support + q.support) fun _ _ => 1) k))
  filter_upwards [eventually_ge_atTop (D + p.support)] with T hT
  ext a b
  simp only [Finset.sum_apply, two, Finsupp.sum, Finset.sum_mul, smul_eq_mul]
  refine Finset.sum_bij_ne_zero (fun i _ _ => degree a + i) (fun i hi o => hT (Finset.add_mem_add (hD a b ?_) hi)) (by simp) (fun i _ o => ⟨i - degree a, ?_, ?_, by simp⟩) fun i _ _ => by ring_nf
  · rw [Finsupp.indicator_of_mem (Finset.mem_add.2 ⟨i, hi, _, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul (left_ne_zero_of_mul o)), by ring⟩), one_mul]
    exact right_ne_zero_of_mul o
  · exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul o))
  · convert o using 4; ring
theorem obeys {τ : Irr v m} {𝒲 : Set (GLv v n → ℂ)} {P Q W A B} (h : Obeys L τ 𝒲 P Q) (hW : translates W ⊆ 𝒲) (h' : IsPair L W A B) (c : ℂ) (k : ℤ) :
    (fun g => c * (coeff v P (k - degree g) * A g - coeff v Q (k - degree g) * B g)) ∈ killed L τ := by
  obtain ⟨W, i, rfl, rfl⟩ := h'
  exact Submodule.smul_mem _ c ((Submodule.mem_iInf _).2 fun ℓ => (Submodule.mem_iInf _).2 fun j => h.2.2 ℓ j W (hW i) k)
end PairsInductionStep
open PairsInductionStep ConstantTermBounds

theorem s_pairsStep {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_pairsStep L := by
  rintro n m₁ m₂ τ τ₁ τ₂ 𝒲 P₁ Q₁ P₂ Q₂ hn ⟨J, J1, J2, J3⟩ h𝒲 h₁ h₂
  refine ⟨Laurent.mul h₁.1 h₂.1, Laurent.mul h₁.2.1 h₂.2.1, fun ℓ hℓ W hW k => by_contra fun ne => ?_⟩
  obtain ⟨Λ, e⟩ := exists_lift (L := L) (J ∘ₗ ℓ) fun φ i x => (congrArg J (hℓ φ i _)).trans (LinearMap.congr_fun (J2 x) _)
  have hΛ F (i : F ∈ tensors L m₁ m₂) a' b' : Λ (fun a b => F (a * a') (b * b')) = TensorProduct.map (τ₁.ρ a') (τ₂.ρ b') (Λ F) := by
    obtain ⟨φ, j, rfl⟩ := onto i
    refine smul_right_injective _ (modulus_ne_zero a' b') (((map_smul ..).symm.trans (congrArg Λ (funext₂ fun a b => (constant_right φ a b a' b').symm))).trans ?_)
    simp only [e _ j, e _ (compacts_right j _), LinearMap.comp_apply, hℓ φ j, J3]
  have s W (hW : W ∈ 𝒲) := List.forall_mem_cons.1 ((s_shells L n W (h𝒲 W hW).1).2 _ ⟨τ.pos, hn⟩)
  simp only [List.forall_mem_singleton] at s
  have z W (hW : W ∈ 𝒲) k : J (ℓ fun h => coeff v (P₁ * P₂) (k - degree h) * near L _ (m₁ + m₂) W h - coeff v (Q₁ * Q₂) (k - degree h) * far L _ (m₁ + m₂) W h) = 0 := by
    obtain ⟨F, f, f₁, f₂⟩ := s_middle L n m₁ m₂ W τ₁.pos τ₂.pos hn (h𝒲 W hW).1
    obtain ⟨⟨sA, -⟩, sB, -⟩ := s W hW
    obtain ⟨T, eA, eB⟩ := ((diagonal (total sA) h₁.1 h₂.1 k).and (diagonal (total sB) h₁.2.1 h₂.2.1 k)).exists
    refine ((J ∘ₗ ℓ).map_sub _ _).trans ?_
    rw [← e _ (shell_mem sA _ k), ← e _ (shell_mem sB _ k), constant_degree fun d => coeff v _ (k - d), constant_degree fun d => coeff v _ (k - d), eA, eB, map_sum, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => .trans (b := Λ (two (coeff v Q₁) (coeff v P₂) i (k - i) F)) ?_ ?_ <;> rw [← sub_eq_zero, ← map_sub]
    · refine kills hΛ (sub_mem (two_mem (total sA).shells _ _ _ _) (two_mem f _ _ _ _)) (.inl fun b => ?_)
      convert obeys h₁ (h𝒲 W hW).2 (f₁ b) (coeff v P₂ (k - i - degree b)) i using 2
      simp only [Pi.sub_apply, two]; ring
    · refine kills hΛ (sub_mem (two_mem f _ _ _ _) (two_mem (total sB).shells _ _ _ _)) (.inr fun a => ?_)
      convert obeys h₂ (h𝒲 W hW).2 (f₂ a) (coeff v Q₁ (i - degree a)) (k - i) using 1
      ext; simp only [Pi.sub_apply, two]; ring
  have := nontrivial_tensor τ₁ τ₂
  obtain ⟨g, hg⟩ := τ.exists_apply_ne (ℓ := J) (fun c => (exists_ne 0).elim fun y o => (J1 y).elim fun x p => o (by simp [← p, c])) ne
  obtain ⟨⟨sA, rA⟩, sB, rB⟩ := s W hW
  have := z _ ((h𝒲 W hW).2 (right_mem_translates (self_mem_translates W) 1 (spot n 0 g))) (k - degree g)
  rw [← hℓ _ (by exact (compactSpace L _).sub_mem (shell_mem sA _ k) (shell_mem sB _ k))] at hg
  refine smul_ne_zero (absDet_ne_zero g (((n : ℝ) - (m₁ + m₂ : ℕ)) / 2)) hg ?_
  rw [← map_smul, ← map_smul, ← this]
  congr 2; ext h
  simp only [one_mul, rA, rB, Pi.smul_apply, Pi.sub_apply, degree_mul, smul_eq_mul]; ring_nf

end GeneralLinearForms.Deligne
