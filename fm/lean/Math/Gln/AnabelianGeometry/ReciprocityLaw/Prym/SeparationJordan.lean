import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CommutingPowers.WeightsPermuted

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
open Module

def powers (N : Type) [Group N] (m : ℕ) : Subgroup N := Subgroup.closure (Set.range (· ^ m))

theorem pow_mem_powers {N : Type} [Group N] (m : ℕ) (x : N) : x ^ m ∈ powers N m :=
  Subgroup.subset_closure ⟨x, rfl⟩

instance instNormalPowers (N : Type) [Group N] (m : ℕ) : (powers N m).Normal where
  conj_mem _ hx z := by
    refine (Subgroup.closure_le ((powers N m).comap (MulAut.conj z).toMonoidHom)).2 ?_ hx
    rintro _ ⟨y, rfl⟩
    exact Subgroup.subset_closure ⟨z * y * z⁻¹, conj_pow⟩

section regular
variable (k : Type) {A N : Type} [Field k] [Ring A] [Algebra k A] [Group N]

def regularTrace : A →ₗ[k] k := LinearMap.trace k A ∘ₗ (Algebra.lmul k A).toLinearMap

theorem regularTrace_apply (a : A) : regularTrace k a = LinearMap.trace k A (Algebra.lmul k A a) :=
  rfl

theorem regularTrace_comm (a b : A) : regularTrace k (a * b) = regularTrace k (b * a) := by
  rw [regularTrace_apply, regularTrace_apply, map_mul (Algebra.lmul k A), map_mul (Algebra.lmul k A),
    LinearMap.trace_mul_comm]

variable {k} [CharZero k] [FiniteDimensional k A]

open Polynomial in
theorem isNilpotent_of_regularTrace {a : A} (h : ∀ n, regularTrace k (a ^ (n + 1)) = 0) :
    IsNilpotent a := by
  replace h (P : k[X]) : regularTrace k (aeval a (P * X)) = 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [add_mul, map_add, map_add, hP, hQ, add_zero]
    | monomial n c => rw [monomial_mul_X, aeval_monomial, ← Algebra.smul_def, map_smul, h, smul_zero]
  obtain ⟨q, hq, hX⟩ := (minpoly k a).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (minpoly.ne_zero_of_finite k a) 0
  rw [C_0, sub_zero] at hq hX
  generalize (minpoly k a).rootMultiplicity 0 = d at hq
  obtain ⟨P, Q, hPQ⟩ : IsCoprime (X ^ (d + 1)) q := (irreducible_X.coprime_iff_not_dvd.2 hX).pow_left
  have hfix : aeval a (X ^ d : k[X]) * aeval a (P * X ^ d * X) = aeval a (X ^ d : k[X]) := by
    rw [← map_mul, show X ^ d * (P * X ^ d * X) = X ^ d - Q * minpoly k a by
      linear_combination X ^ d * hPQ + Q * hq]
    simp
  have hidem : IsIdempotentElem (aeval a (P * X ^ d * X)) := by
    unfold IsIdempotentElem
    nth_rw 1 3 [mul_right_comm P]
    rw [map_mul, mul_assoc, hfix]
  rw [(map_eq_zero_iff _ Algebra.lmul_injective).1
    (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero (hidem.map (Algebra.lmul k A)) (h _))] at hfix
  exact ⟨d, by simpa using hfix.symm⟩

theorem regularTrace_mul_eq_zero (ρ : N →* A) (U : Subgroup N) [hU : U.Normal] [U.FiniteIndex] {b : A}
    (hb : b ∈ Algebra.adjoin k (ρ '' U))
    (h : ∀ a ∈ Algebra.adjoin k (ρ '' U), regularTrace k (a * b) = 0) (g : N) :
    regularTrace k (ρ g * b) = 0 := by
  set B := Algebra.adjoin k (ρ '' U)
  have hconj : B ≤ B.comap (MulSemiringAction.toAlgHom k A (ConjAct.toConjAct (ρ.toHomUnits g))) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact Algebra.subset_adjoin ⟨_, hU.conj_mem u hu g, by rw [map_mul, map_mul]; rfl⟩
  have hmem (n : ℕ) : (ρ g * b) ^ n * ρ (g⁻¹ ^ n) ∈ B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : ρ g * (b * ((ρ g * b) ^ n * ρ (g⁻¹ ^ n))) * ρ g⁻¹ ∈ B := hconj (mul_mem hb ih)
      rw [pow_succ', pow_succ, map_mul]
      simpa only [mul_assoc] using this
  have hzero (n : ℕ) (hn : n ≠ 0) (hg : g ^ n ∈ U) : regularTrace k ((ρ g * b) ^ n) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have := h _ (mul_mem (hmem n) (Algebra.subset_adjoin ⟨_, hg, rfl⟩))
    rwa [mul_assoc _ (ρ _) (ρ _), ← map_mul, inv_pow, pow_succ, inv_mul_cancel_left, mul_assoc,
      ← pow_succ] at this
  have : IsNilpotent ((ρ g * b) ^ U.index) := isNilpotent_of_regularTrace (k := k) fun n => by
    rw [← pow_mul]
    exact hzero _ (mul_ne_zero Subgroup.FiniteIndex.index_ne_zero n.succ_ne_zero)
      (pow_mul g _ _ ▸ U.pow_mem (U.pow_index_mem g) _)
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (this.of_pow.map (Algebra.lmul k A))).eq_zero

end regular

variable (p : ℕ) [Fact p.Prime] (N : Type) [Group N] (n : ℕ)

theorem exists_exponent_summand : ∃ m ≠ 0, ∀ (V : Type) [AddCommGroup V] [Module ℂ_[p] V]
    [FiniteDimensional ℂ_[p] V] (ρ : Representation ℂ_[p] N V) (U : Subgroup N) [U.FiniteIndex]
    (B C J : Submodule ℂ_[p] V), finrank ℂ_[p] V ≤ n →
    (∀ g c, End.HasEigenvalue (ρ g) c → ‖c - 1‖ < 1) → (∀ g ∈ U, ∀ v ∈ B, ρ g v ∈ B) →
    (∀ g ∈ U, ∀ v ∈ C, ρ g v ∈ C) → (∀ g, J ≤ J.comap (ρ g)) → B ⊔ C = ⊤ → B ⊓ C ≤ J →
    ∀ g ∈ ⁅powers N m, powers N m⁆, ∀ v ∈ B, ∃ b ∈ B, ρ g v - b ∈ J := by
  obtain ⟨m, hm, jordan⟩ := ProPGrothendieck.CurveTowers.smoothVectorsLemma_of ProPGrothendieck.IR.projectivePGroupCommutingPowers_holds p (n * n)
  refine ⟨m, hm, fun V _ _ _ ρ U _ B C J hn hρ hB hC hJ hsup hinf g hg v hv => ?_⟩
  obtain ⟨π, hπB, hπC⟩ : ∃ π : V →ₗ[ℂ_[p]] V, (∀ v, π v ∈ B) ∧ ∀ v, v - π v ∈ C := by
    obtain ⟨s, hs⟩ := (B.subtype.coprod C.subtype).exists_rightInverse_of_surjective
      (by simpa [LinearMap.range_coprod] using hsup)
    refine ⟨B.subtype ∘ₗ LinearMap.fst _ _ _ ∘ₗ s, fun v => (s v).1.2, fun v => ?_⟩
    exact Set.mem_of_eq_of_mem (sub_eq_of_eq_add' (LinearMap.congr_fun hs v).symm) (s v).2.2
  have hunique (v) {b} (hb : b ∈ B) (hc : v - b ∈ C) : b - π v ∈ J :=
    hinf ⟨sub_mem hb (hπB v), by simpa using sub_mem (hπC v) hc⟩
  have hfix (g : N) : ρ.linHom (ρ.quotient J hJ) g (J.mkQ ∘ₗ π) = J.mkQ ∘ₗ π ↔
      ∀ v, ρ g (π (ρ g⁻¹ v)) - π v ∈ J :=
    LinearMap.ext_iff.trans (forall_congr' fun _ => Submodule.Quotient.eq J)
  have := (hfix g).1 (jordan N _ (ρ.linHom (ρ.quotient J hJ)) U _ ?_
    Subgroup.FiniteIndex.index_ne_zero (fun u hu => (hfix u).2 fun v => ?_) (fun u => ?_) _ rfl g hg)
    (ρ g v)
  · exact ⟨π (ρ g v), hπB _, by simpa using J.add_mem (hJ g (hunique v hv (by simp))) this⟩
  · rw [finrank_linearMap]
    exact Nat.mul_le_mul hn (J.finrank_quotient_le.trans hn)
  · exact hunique v (hB u hu _ (hπB _)) (by simpa using hC u hu _ (hπC (ρ u⁻¹ v)))
  · exact ProPGrothendieck.CurveTowers.norm_eigenvalue_sub_one_lt_one_on_linearMap _ (ρ.quotient J hJ u) _ (fun _ _ => rfl) (hρ u⁻¹) fun c hc =>
      hρ u c (ProPGrothendieck.CurveTowers.hasEigenvalue_of_hasEigenvalue_quotient _ _ J.mkQ J.mkQ_surjective (fun _ => rfl) hc)

theorem exists_exponent_isNilpotent : ∃ m ≠ 0, ∀ (A : Type) [Ring A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A] (ρ : N →* A) (U : Subgroup N) [U.Normal] [U.FiniteIndex],
    finrank ℂ_[p] A ≤ n → (∀ g, ∀ c ∈ spectrum ℂ_[p] (ρ g), ‖c - 1‖ < 1) →
    ∀ g ∈ ⁅powers N m, powers N m⁆, ∃ b ∈ Submodule.span ℂ_[p] (ρ '' U), IsNilpotent (ρ g - b) := by
  obtain ⟨m, hm, summand⟩ := exists_exponent_summand p N n
  refine ⟨m, hm, fun A _ _ _ ρ U _ _ hn hρ g hg => ?_⟩
  replace hρ (g) (c : ℂ_[p]) (a : A) (ha : a ≠ 0) (h : ρ g * a = c • a) : ‖c - 1‖ < 1 :=
    hρ g c fun hu => ha (IsUnit.mul_right_eq_zero hu |>.1 (by
      rw [sub_mul, h, Algebra.smul_def, sub_self]))
  wlog hspan : Submodule.span ℂ_[p] (Set.range ρ) = ⊤ generalizing A
  · let M := Algebra.adjoin ℂ_[p] (Set.range ρ)
    obtain ⟨b, hb, hnil⟩ := this M inferInstance inferInstance inferInstance
      (ρ.codRestrict M fun g => Algebra.subset_adjoin ⟨g, rfl⟩) (M.toSubmodule.finrank_le.trans hn)
      (fun g c a ha h => hρ g c a (by simpa using ha) (congrArg Subtype.val h))
      ((Submodule.span_range_subtype_eq_top_iff M.toSubmodule _).2 (by
        rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]))
    refine ⟨b, ?_, hnil.map M.val⟩
    have := Submodule.apply_mem_span_image_of_mem_span M.val.toLinearMap hb
    rwa [Set.image_image] at this
  let B := Algebra.adjoin ℂ_[p] (ρ '' U)
  let β : LinearMap.BilinForm ℂ_[p] A := (LinearMap.mul _ A).compr₂ (regularTrace ℂ_[p])
  have hβ (W : Submodule ℂ_[p] A) (b : A) :
    b ∈ β.orthogonal W ↔ ∀ a ∈ W, regularTrace ℂ_[p] (a * b) = 0 := .rfl
  have hU {u} (hu : u ∈ U) : ρ u ∈ B := Algebra.subset_adjoin ⟨u, hu, rfl⟩
  have hinf : B.toSubmodule ⊓ β.orthogonal B.toSubmodule ≤ β.orthogonal ⊤ := fun b hb a _ =>
    LinearMap.congr_fun (LinearMap.ext_on_range (f := β.flip b) (g := 0) hspan
      (regularTrace_mul_eq_zero ρ U hb.1 hb.2)) a
  have hsup : B.toSubmodule ⊔ β.orthogonal B.toSubmodule = ⊤ := by
    have h₁ := β.finrank_add_finrank_orthogonal (fun a b => (regularTrace_comm _ b a).trans)
      B.toSubmodule
    have h₂ := B.toSubmodule.finrank_sup_add_finrank_inf_eq (β.orthogonal B.toSubmodule)
    have h₃ := Submodule.finrank_mono (le_inf inf_le_left hinf)
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
  obtain ⟨b, hb, h⟩ := summand A ((Algebra.lmul ℂ_[p] A).toMonoidHom.comp ρ) U _ _
    (β.orthogonal ⊤) hn
    (fun g c hc => hc.exists_hasEigenvector.elim fun a ha => hρ g c a ha.2 ha.apply_eq_smul)
    (fun u hu b hb => B.mul_mem (hU hu) hb)
    (fun u hu b hb => (hβ _ (ρ u * b)).2 fun a ha =>
      mul_assoc a _ b ▸ (hβ _ b).1 hb _ (B.mul_mem ha (hU hu)))
    (fun u b hb => (hβ _ (ρ u * b)).2 fun a _ => mul_assoc a _ b ▸ (hβ _ b).1 hb _ trivial)
    hsup hinf g hg 1 B.one_mem
  refine ⟨b, ?_, isNilpotent_of_regularTrace (k := ℂ_[p]) fun j => ?_⟩
  · rwa [Algebra.adjoin_eq_span, show ρ '' U = U.toSubmonoid.map ρ from rfl,
      Submonoid.closure_eq] at hb
  · simpa [pow_succ] using (hβ _ _).1 h ((ρ g - b) ^ j) trivial

theorem exists_exponent_trace : ∃ m ≠ 0, ∀ (V W : Type) [AddCommGroup V] [Module ℂ_[p] V]
    [FiniteDimensional ℂ_[p] V] [AddCommGroup W] [Module ℂ_[p] W] [FiniteDimensional ℂ_[p] W]
    (ρ : N →* End ℂ_[p] V) (σ : N →* End ℂ_[p] W) (U : Subgroup N) [U.Normal] [U.FiniteIndex],
    finrank ℂ_[p] V = n → finrank ℂ_[p] W = n → (∀ g c, (ρ g).HasEigenvalue c → ‖c - 1‖ < 1) →
    (∀ g c, (σ g).HasEigenvalue c → ‖c - 1‖ < 1) →
    (∀ g ∈ U, LinearMap.trace _ _ (ρ g) = LinearMap.trace _ _ (σ g)) →
    ∀ g ∈ ⁅powers N m, powers N m⁆, LinearMap.trace _ _ (ρ g) = LinearMap.trace _ _ (σ g) := by
  obtain ⟨m, hm, H⟩ := exists_exponent_isNilpotent p N (n * n + n * n)
  refine ⟨m, hm, fun V W _ _ _ _ _ _ ρ σ U _ _ hV hW hρ hσ hU g hg => ?_⟩
  obtain ⟨b, hb, hnil⟩ := H _ (ρ.prod σ) U (by simp [finrank_linearMap, hV, hW])
    (fun g c hc => ((Prod.spectrum_eq (ρ g) (σ g)).le hc).elim
      (fun h => hρ g c (.of_mem_spectrum h)) fun h => hσ g c (.of_mem_spectrum h)) g hg
  have h₁ : LinearMap.trace _ _ (ρ g - b.1) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent (hnil.map (RingHom.fst _ _))).eq_zero
  have h₂ : LinearMap.trace _ _ (σ g - b.2) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent (hnil.map (RingHom.snd _ _))).eq_zero
  rw [map_sub, sub_eq_zero] at h₁ h₂
  rw [h₁, h₂]
  exact LinearMap.eqOn_span (f := LinearMap.trace _ V ∘ₗ LinearMap.fst _ _ _)
    (g := LinearMap.trace _ W ∘ₗ LinearMap.snd _ _ _) (Set.forall_mem_image.2 hU) hb

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Separate
