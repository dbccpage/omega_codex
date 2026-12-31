import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.IrreducibleTensorInvariants
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.ContragredientParameter
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CharacterDualTrivial
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF}

def triv (x : LocalCorrespondence.LF) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π := 1
  smooth a := by
    convert isOpen_univ
    exact Set.eq_univ_of_forall fun _ => rfl
  irr := by
    have : Nontrivial (Subrepresentation (1 : Representation ℂ (x.G 1) ℂ)) :=
      ⟨⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)⟩⟩
    exact ⟨fun W => (eq_bot_or_eq_top W.toSubmodule).imp
      (fun h => Subrepresentation.toSubmodule_injective h) (fun h => Subrepresentation.toSubmodule_injective h)⟩

theorem triv_cc : (triv x).IsCentralCharacter 1 := fun _ y => (one_smul ℂ y).symm

theorem triv_gen : (triv x).Generic := by
  intro ψ _ _
  refine ⟨fun _ => 1, ⟨LinearMap.id, (1 : ℂ), fun u hu h1 b => ?_, rfl⟩, fun h => one_ne_zero (α := ℂ) (congrFun h 1)⟩
  have : (∑ i : Fin 1, ∑ j : Fin 1, if i.val + 1 = j.val then u.val i j else 0) = 0 := by simp
  rw [this, AddChar.map_zero_eq_one]
  exact (one_mul _).symm

theorem rec_triv {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (h : LocalCorrespondence.IsLocalLanglandsCorrespondence a ε r) (x : LocalCorrespondence.LF) :
    (r x 1 (triv x)).N = 0 ∧ ∀ w, (r x 1 (triv x)).ρ w = 1 := by
  refine ⟨?_, fun w => ?_⟩
  · have h' := (Matrix.isNilpotent_trace_of_isNilpotent (r x 1 (triv x)).nil).eq_zero
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.trace] using h'
  · have h' := h.cc x 1 (triv x) 1 triv_cc w
    ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using h'

theorem eps_eq {n : ℕ} (V : WD x n) (ε : EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (h : V.inv = ⊥) (s : ℂ) :
    V.eps ε Φ ψ s = ε x ψ (V.tr * nrm s) := by
  rw [WD.eps, ArtinGaloisProofs.LocalConverseTensorDual.detOn_bot h,
    ArtinGaloisProofs.LocalConverseTensorDual.detOn_bot (show V.inertiaInvariantsKerMonodromy = ⊥ by rw [WD.inertiaInvariantsKerMonodromy, h, bot_inf_eq]), div_one, mul_one]

theorem exists_tensor_trivial_line {n l : ℕ} (hl : l = n) (V : WD x n) (T : WD x 1) (hT : ∀ w, T.ρ w = 1) (hN : T.N = 0) :
    ∃ U : WD x l, V.IsTensorProductWD T U ∧ U.tr = V.tr ∧ (U.inv = ⊥ → V.inv = ⊥) := by
  subst hl
  let t : (Fin l → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) →ₗ[ℂ] Fin l → ℂ :=
    LinearMap.mk₂ ℂ (fun a b => b 0 • a) (fun a a' b => smul_add _ _ _) (fun c a b => smul_comm _ _ _)
      (fun a b b' => by simp [add_smul]) (fun c a b => by simp [smul_smul])
  refine ⟨V, ⟨(mul_one l).symm, t, ?_, fun a b => ⟨?_, fun w => ?_⟩⟩, rfl, id⟩
  · rw [eq_top_iff]
    exact fun c _ => Submodule.subset_span ⟨c, 1, by simp [t]⟩
  · simp [t, hN, Matrix.mulVec_smul]
  · simp [t, hT, Matrix.mulVec_smul]

def IsLaurentPolynomialGaloisSide (x : LocalCorrespondence.LF) (e : ℂ → ℂ) : Prop :=
  ∃ (p : Polynomial ℂ) (N : ℕ), ∀ s, e s * ((x.q : ℂ) ^ s) ^ N = p.eval ((x.q : ℂ) ^ s)

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  simpa [LocalCorrespondence.LF.q, Ideal.absNorm_eq_zero_iff] using x.v.ne_bot

theorem q_gt (x : LocalCorrespondence.LF) : 1 < x.q := by
  have h0 : x.q ≠ 0 := by exact_mod_cast q_ne x
  have h1 : x.q ≠ 1 := fun h => x.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem cpow_ne (x : LocalCorrespondence.LF) (s : ℂ) : (x.q : ℂ) ^ s ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, q_ne x]

theorem IsLaurentPolynomialGaloisSide.const (c : ℂ) : IsLaurentPolynomialGaloisSide x (fun _ => c) := ⟨Polynomial.C c, 0, fun s => by simp⟩

theorem IsLaurentPolynomialGaloisSide.add {e f : ℂ → ℂ} (he : IsLaurentPolynomialGaloisSide x e) (hf : IsLaurentPolynomialGaloisSide x f) : IsLaurentPolynomialGaloisSide x (e + f) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  refine ⟨p * Polynomial.X ^ M + q * Polynomial.X ^ N, N + M, fun s => ?_⟩
  simp [← hp s, ← hq s, pow_add]; ring

theorem IsLaurentPolynomialGaloisSide.smul {e : ℂ → ℂ} (c : ℂ) (he : IsLaurentPolynomialGaloisSide x e) : IsLaurentPolynomialGaloisSide x (c • e) := by
  obtain ⟨p, N, hp⟩ := he
  refine ⟨Polynomial.C c * p, N, fun s => ?_⟩
  simp [← hp s]; ring

theorem IsLaurentPolynomialGaloisSide.isLaurentPolynomialGaloisSide_mul_polynomial {e P : ℂ → ℂ} (he : IsLaurentPolynomialGaloisSide x e)
    (hP : ∃ p : Polynomial ℂ, ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s))) : IsLaurentPolynomialGaloisSide x (e * P) := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, hq⟩ := hP
  refine ⟨p * q.reverse, N + q.natDegree, fun s => ?_⟩
  have hu : (x.q : ℂ) ^ (-s) = ((x.q : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
  have : Invertible ((x.q : ℂ) ^ (-s)) := invertibleOfNonzero (cpow_ne x _)
  have key := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) ((x.q : ℂ) ^ (-s)) q
  simp only [Polynomial.eval₂_id, invOf_eq_inv, hu, inv_inv, inv_pow] at key
  simp only [Pi.mul_apply, Polynomial.eval_mul, ← hp s, hq s, hu, pow_add]
  rw [← key]
  field_simp [cpow_ne x s]

theorem IsLaurentPolynomialGaloisSide.eq {e f : ℂ → ℂ} (he : IsLaurentPolynomialGaloisSide x e) (hf : IsLaurentPolynomialGaloisSide x f) (c : ℝ) (h : ∀ s : ℂ, c < s.re → e s = f s)
    (s : ℂ) : e s = f s := by
  obtain ⟨p, N, hp⟩ := he
  obtain ⟨q, M, hq⟩ := hf
  have h2 : p * Polynomial.X ^ M = q * Polynomial.X ^ N := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((x.q : ℂ) ^ ((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ))) ?_ fun k => ?_)
    · intro i j hij
      simp only [Complex.cpow_natCast] at hij
      have hij' : x.q ^ (⌈|c|⌉₊ + 1 + i) = x.q ^ (⌈|c|⌉₊ + 1 + j) := by exact_mod_cast hij
      have := Nat.pow_right_injective (q_gt x) hij'
      omega
    · have hc : c < (((⌈|c|⌉₊ + 1 + k : ℕ) : ℂ)).re := by
        rw [Complex.natCast_re]; push_cast
        have := Nat.le_ceil |c|
        have := le_abs_self c
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      show Polynomial.eval _ _ = Polynomial.eval _ _
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq, h _ hc]
      ring
  have h3 := congrArg (Polynomial.eval ((x.q : ℂ) ^ s)) h2
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp, ← hq] at h3
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero N (cpow_ne x s)) (pow_ne_zero M (cpow_ne x s)))
    (by linear_combination h3)

theorem epsilon_eq_of_functionalEquation_trivial {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd ε ε' : ℂ → ℂ}
    (hP : ∃ p : Polynomial ℂ, ∀ s, P s = p.eval ((x.q : ℂ) ^ (-s)))
    (hPd : ∃ p : Polynomial ℂ, ∀ s, Pd s = p.eval ((x.q : ℂ) ^ (-s)))
    (h : LocalCorrespondence.HasLocalFactors x 𝓘 P Pd ε) (h' : LocalCorrespondence.HasLocalFactors x 𝓘 1 1 ε') (s : ℂ) : ε' s * Pd (1 - s) = ε s * P s := by
  by_contra hne
  obtain ⟨Ψ₀, hΨ₀, -, c₀, hc₀⟩ := h'.1
  have key : ∀ Φ ∈ Submodule.span ℂ (Prod.fst '' 𝓘), ∃ g : ℂ → ℂ, IsLaurentPolynomialGaloisSide x g ∧ g s = 0 ∧
      ∃ c : ℝ, ∀ u : ℂ, c < u.re → g u = Φ u := by
    intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem Φ hΦ =>
      obtain ⟨Ψ, hΨ, rfl⟩ := hΦ
      obtain ⟨e, e', ⟨he, c, hc⟩, ⟨he', c', hc'⟩, hee⟩ := h.2.2 Ψ hΨ
      obtain ⟨f, f', ⟨hf, d, hd⟩, ⟨hf', d', hd'⟩, hff⟩ := h'.2.2 Ψ hΨ
      refine ⟨f, hf, ?_, d, fun u hu => by simpa using hd u hu⟩
      have h1 := IsLaurentPolynomialGaloisSide.eq he (IsLaurentPolynomialGaloisSide.isLaurentPolynomialGaloisSide_mul_polynomial hf hP) (max c d) (fun u hu => by
        rw [hc u (lt_of_le_of_lt (le_max_left _ _) hu), Pi.mul_apply,
          hd u (lt_of_le_of_lt (le_max_right _ _) hu)]; simp) s
      have h2 := IsLaurentPolynomialGaloisSide.eq he' (IsLaurentPolynomialGaloisSide.isLaurentPolynomialGaloisSide_mul_polynomial hf' hPd) (max c' d') (fun u hu => by
        rw [hc' u (lt_of_le_of_lt (le_max_left _ _) hu), Pi.mul_apply,
          hd' u (lt_of_le_of_lt (le_max_right _ _) hu)]; simp) (1 - s)
      simp only [Pi.mul_apply] at h1 h2
      have h3 : f s * (ε' s * Pd (1 - s) - ε s * P s) = 0 := by
        have h4 := hee s
        rw [h1, h2, hff s] at h4
        linear_combination h4
      exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hne)
    | zero => exact ⟨0, IsLaurentPolynomialGaloisSide.const 0, rfl, 0, fun u _ => rfl⟩
    | add Φ Φ' _ _ ha hb =>
      obtain ⟨g, hg, g0, c, hc⟩ := ha
      obtain ⟨g', hg', g0', c', hc'⟩ := hb
      exact ⟨g + g', hg.add hg', by simp [g0, g0'], max c c', fun u hu => by
        simp [hc u (lt_of_le_of_lt (le_max_left _ _) hu), hc' u (lt_of_le_of_lt (le_max_right _ _) hu)]⟩
    | smul z Φ _ ha =>
      obtain ⟨g, hg, g0, c, hc⟩ := ha
      exact ⟨z • g, hg.smul z, by simp [g0], c, fun u hu => by simp [hc u hu]⟩
  obtain ⟨g, hg, g0, c, hc⟩ := key Ψ₀ hΨ₀
  have h1 := IsLaurentPolynomialGaloisSide.eq hg (IsLaurentPolynomialGaloisSide.const 1) (max c c₀) (fun u hu => by
    have e := hc₀ u (lt_of_le_of_lt (le_max_right _ _) hu)
    rw [hc u (lt_of_le_of_lt (le_max_left _ _) hu)]
    simpa using e.symm) s
  rw [g0] at h1
  exact zero_ne_one h1

end ArtinGaloisProofs.CharacterDualTrivial

open LocalCorrespondence LocalCorrespondence.LF in
theorem ArtinGalois.EllipticWhittakerLocal.galoisEpsilonOfGammaFactor_holds : ArtinGalois.EllipticWhittakerLocal.GaloisEpsilonOfGammaFactor := by
  unfold ArtinGalois.EllipticWhittakerLocal.GaloisEpsilonOfGammaFactor ArtinGalois.EllipticWhittakerLocal.EllipticGaloisEpsilonConductor
  intro hSC hGen hE2b a εf rr hL hSan x D n e σ Φ hn hodd hell hψ hΦ
  obtain ⟨c, hc0, hc⟩ := hE2b a εf rr hL x D n e σ (ArtinGaloisProofs.CharacterDualTrivial.triv x) hn hodd hell ArtinGaloisProofs.CharacterDualTrivial.triv_cc hψ
  have R := hL.2.2
  have hsc : σ.SC := hSC x n e σ (by omega) hell
  have hirr : (rr x n σ).Irr := (R.sc x n σ (by omega)).1 hsc
  obtain ⟨hTN, hT⟩ := ArtinGaloisProofs.CharacterDualTrivial.rec_triv R x
  obtain ⟨U, hU, hUt, hUV⟩ := ArtinGaloisProofs.CharacterDualTrivial.exists_tensor_trivial_line (mul_one n) (rr x n σ) (rr x 1 (ArtinGaloisProofs.CharacterDualTrivial.triv x)) hT hTN
  have hUd : U.IsDual (ArtinGaloisProofs.CharacterDualTrivial.dual U) := ArtinGaloisProofs.CharacterDualTrivial.dual_is U
  have iU := ArtinGaloisProofs.LocalConverseTensorDual.tensor_inv_eq_bot_of_irreducible_of_lt hirr (by omega) hU Φ hΦ
  have iUd := ArtinGaloisProofs.LocalConverseTensorDual.dual_inv hirr (by omega) hU hUd Φ hΦ
  have iV : (rr x n σ).inv = ⊥ := hUV iU
  have le := R.pair x D n 1 σ (ArtinGaloisProofs.CharacterDualTrivial.triv x) U (ArtinGaloisProofs.CharacterDualTrivial.dual U) Φ one_pos
    (hGen x n σ (by omega) hsc) ArtinGaloisProofs.CharacterDualTrivial.triv_gen hU hUd hΦ
  rw [(funext (ArtinGaloisProofs.LocalConverseTensorDual.inverseLFactor_eq_one_of_inv_eq_bot U Φ iU) : U.WeilDeligneLFactorInv Φ = 1),
    (funext (ArtinGaloisProofs.LocalConverseTensorDual.inverseLFactor_eq_one_of_inv_eq_bot _ Φ iUd) : (ArtinGaloisProofs.CharacterDualTrivial.dual U).WeilDeligneLFactorInv Φ = 1)] at le
  have fe' := (le 1 ArtinGaloisProofs.CharacterDualTrivial.triv_cc).1 (by omega)
  refine ⟨c, hc0, fun s => ?_⟩
  have hne : c * ((x.q : ℂ) ^ (-s)) ^ (e * n) ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero _ (ArtinGaloisProofs.CharacterDualTrivial.cpow_ne x _))
  have hg := hc s
  unfold ArtinGalois.EllipticWhittakerLocal.rankinSelbergGamma at hg
  split at hg
  · rename_i h
    obtain ⟨hle, ⟨p, -, hp⟩, ⟨p', -, hp'⟩, -⟩ := h.choose_spec.choose_spec.choose_spec
    have fe := (hle 1 ArtinGaloisProofs.CharacterDualTrivial.triv_cc).1 (by omega)
    have key := ArtinGaloisProofs.CharacterDualTrivial.epsilon_eq_of_functionalEquation_trivial ⟨p, hp⟩ ⟨p', hp'⟩ fe fe' s
    simp only [MonoidHom.one_apply, Units.val_one, one_pow, one_mul] at key
    have hPd : h.choose_spec.choose (1 - s) ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hg
      exact hne hg.symm
    rw [← hg, eq_div_iff hPd, ← key]
    congr 1
    rw [ArtinGaloisProofs.CharacterDualTrivial.eps_eq U _ _ _ iU, ArtinGaloisProofs.CharacterDualTrivial.eps_eq _ _ _ _ iV, hUt]
  · exact absurd hg.symm hne
