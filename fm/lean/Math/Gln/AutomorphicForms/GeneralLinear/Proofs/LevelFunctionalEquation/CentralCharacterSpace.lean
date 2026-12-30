import Gln.AutomorphicForms.GeneralLinear.Proofs.LevelFunctionalEquation.FiniteTranslateSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.LastRowFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ModelOfLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.ContinuousOrbitVectors (right_translate_apply right_translate_right_translate closed_co)
open GeneralLinearForms.Proofs₂.RightTranslateSmoothLevel (mul_arch_embedding_comm infinite_part_eq_one_of_norm_sub_one_le)
open GeneralLinearForms.Proofs₂.LevelCuspidalVectors (lev_empty)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem partialScalarDiagonal_mul {R : Type} [CommRing R] (j : ℕ) (a b : Rˣ) : (blockScalarDiagonal j (a * b) : GL (Fin n) R) = blockScalarDiagonal j a * blockScalarDiagonal j b := by
  apply Units.ext
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp
theorem partialScalarDiagonal_one {R : Type} [CommRing R] (j : ℕ) : (blockScalarDiagonal j (1 : Rˣ) : GL (Fin n) R) = 1 := by
  apply Units.ext
  show diagonal _ = 1
  rw [← diagonal_one]
  congr 1; funext i; split_ifs <;> simp

theorem eta (om : (Ad k)ˣ → ℂ) (v : G k n → ℂ) (hv : v ≠ 0) (h : ∀ z g, v (blockScalarDiagonal n z * g) = om z * v g) : ∃ η : (Ad k)ˣ →* ℂ, ∀ z, η z = om z := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hv
  rw [Pi.zero_apply] at hg
  refine ⟨{ toFun := om, map_one' := ?_, map_mul' := fun a b => ?_ }, fun _ => rfl⟩
  · have := h 1 g
    rw [partialScalarDiagonal_one, one_mul] at this
    exact mul_right_cancel₀ hg (by rw [one_mul, ← this])
  · have := h (a * b) g
    rw [partialScalarDiagonal_mul, mul_assoc, h, h] at this
    exact mul_right_cancel₀ hg (by rw [← this]; ring)

theorem modulus_pow_isModulus {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (j : ℕ) : IsModulus₂ S (M ^ j) :=
  ⟨by rw [Units.val_pow_eq_pow_val, map_pow, h.1, one_pow],
   fun v => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v),
   fun v hv => by rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]⟩

theorem unramified_neg_one_of_one {S : Set (Pl k)} (h : IsUnramifiedCharacterOff (1 : k) S) : IsUnramifiedCharacterOff (((-1 : ℤ) : k)) S := by
  refine ⟨by simp, fun D hD u hu => ?_⟩
  rw [← h.2 D hD u hu]
  simp

theorem act_single {H : Type} [Group H] (a : H) (φ : H → ℂ) : act (Finsupp.single a 1) φ = fun g => φ (g * a) := by
  funext g
  simp [act, Finsupp.sum_single_index]

theorem base_pt [AdeleTopologyProperties k] (hc : AdelicGLComponentProperties k n) (hsh : EisensteinSums.St_sh) (S : Finset (Pl k)) (b : Sys k) (c : k) (hU : IsUnramifiedCharacterOff c S) (hb : ∀ u ∉ S, (b u).card = n ∧ (0 : ℂ) ∉ b u)
    (Φ : G k n → ℂ) (h1 : Continuous Φ) (h2 : IsInvariantRationalUnipotentFromRow n Φ) (h3 : ∀ u ∉ S, Sat u Φ (b u)) (y : G k n) (hy : glInfiniteComponent y = 1) (hne : co c 0 Φ y ≠ 0) :
    ∃ y₀ : G k n, IsTrivialOffPlaces S y₀ ∧ co c 0 Φ y₀ ≠ 0 := by
  obtain ⟨Sh, -, -, -, H⟩ := hsh k n c S b (fun _ => 0) hU (fun u hu => ⟨by simpa using (hb u hu).1, (hb u hu).2, by simp⟩)
  obtain ⟨p, x, hp, hx, hx1, rfl⟩ := GeneralLinearForms.Proofs₂.WhittakerSupportGauge.split hc S y
  have hp1 : glInfiniteComponent p = 1 := by rwa [map_mul, hx1, mul_one] at hy
  rw [H 0 Φ h1 h2 (fun u hu => by simpa [EisensteinSums.aZ] using h3 u hu) p x hp ⟨hx1, hx⟩] at hne
  exact ⟨p, ⟨hp1, fun u hu => hp u (by simpa using hu)⟩, left_ne_zero_of_mul hne⟩

theorem fct (hc : AdelicGLComponentProperties k n) (W κ₀ : G k n → ℂ) (P : GL (Fin n) (EE k) → ℂ) (h : ∀ y x, glInfiniteComponent y = 1 → W (y * jE x) = κ₀ y * P x)
    (ν : G k n →₀ ℂ) (hν : ∀ y ∈ ν.support, glInfiniteComponent y = 1) (y₀ : G k n) (h0 : glInfiniteComponent y₀ = 1) (y : G k n) (x : GL (Fin n) (EE k)) (hy : glInfiniteComponent y = 1) :
    act ν (fun g => W (g * y₀)) (y * jE x) = act ν (fun z => κ₀ (z * y₀)) y * P x := by
  unfold act Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  have e : y * jE x * y' * y₀ = y * y' * y₀ * jE x := by
    rw [mul_assoc y, ← mul_arch_embedding_comm hc y' (hν y' hy'), mul_assoc (y * y'), mul_arch_embedding_comm hc y₀ h0]
    simp only [mul_assoc]
  show ν y' * W (y * jE x * y' * y₀) = ν y' * κ₀ (y * y' * y₀) * P x
  rw [e, h _ _ (by rw [map_mul, map_mul, hy, hν y' hy', h0, one_mul, one_mul])]
  ring

theorem in_T [AdeleTopologyProperties k] (hc : AdelicGLComponentProperties k n) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (η : (Ad k)ˣ →* ℂ) (S : Finset (Pl k)) (b : Sys k) (hb : ∀ v ∉ (S : Set (Pl k)), (b v).card = n)
    (ν : G k n →₀ ℂ) (hν : ∀ y ∈ ν.support, IsTrivialOff (S : Set (Pl k)) y) (w : AdelicBoundedContinuous k n) (h : In η (S : Set (Pl k)) b w) : In η (S : Set (Pl k)) b (TT ν w) := by
  obtain ⟨⟨V₀, -, hV₀⟩, hst⟩ := hsp k n η (S : Set (Pl k)) ∅ b 1 hb
  exact ((hV₀ _).1 (TT_mem V₀ ν w fun y hy => (hV₀ _).2 ⟨(hst w).1 y (hν y hy) h, lev_empty hc 1 _⟩)).1

theorem space [AdeleTopologyProperties k] (hcusp : AdelicAnalysis.St_cusp) (hsp : SmoothVectors₃.LevelEigenspaceClosed) (f : Form k) (C : AdelicGLComponentProperties k f.n) (S : Finset (Pl k)) (a : Sys k) (hf : Par f S a) (η : (Ad k)ˣ →* ℂ) (M : (Ad k)ˣ)
    (hMdS : IsModulus₂ (S : Set (Pl k)) M) : ∃ 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n), IsClosedInvariantFormSpace f M 𝒰 ∧ (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (a u)) ∧
      ∀ v : AdelicBoundedContinuous k f.n, In η (S : Set (Pl k)) a v → Lev Set.univ M v → (Continuous fun x : GL (Fin f.n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v) → v ∈ 𝒰 := by
  obtain ⟨⟨V, hVc, hV⟩, hst⟩ := hsp k f.n η (S : Set (Pl k)) Set.univ a M fun v hv => (hf v hv).1
  have hAt : ∀ x : GL (Fin f.n) (EE k), IsTrivialOff (S : Set (Pl k)) (jE x : G k f.n) := fun x v _ => (C.jE x).2 v
  let 𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n) :=
    { carrier := {v | v ∈ V ∧ Continuous fun x : GL (Fin f.n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE x) v}
      add_mem' := fun {u v} hu hv => ⟨V.add_mem hu.1 hv.1, by simp only [map_add]; exact hu.2.add hv.2⟩
      zero_mem' := ⟨V.zero_mem, by simpa only [map_zero] using continuous_const⟩
      smul_mem' := fun c v hv => ⟨V.smul_mem c hv.1, by simp only [map_smul]; exact hv.2.const_smul c⟩ }
  have hMd : IsModulus₂ Set.univ M := ⟨hMdS.1, hMdS.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩
  have hCl : ∀ v : AdelicBoundedContinuous k f.n, v ∈ V → v ≠ 0 → InCuspidalClass f v := by
    intro v hv h0
    obtain ⟨hIn, hL⟩ := (hV v).1 hv
    have hcu : IsCuspForm (v : G k f.n → ℂ) := (hcusp k f.n v).2 v.continuous hIn.1 (fun z => ⟨η z, hIn.2.1 z⟩)
      ⟨‖v‖, fun g => v.norm_coe_le_norm g⟩ fun h => h0 (DFunLike.coe_injective h)
    refine ⟨hcu, ?_, M, hMd, hL⟩
    refine Filter.eventually_cofinite.2 (S.finite_toSet.subset fun u hu => ?_)
    by_contra hn
    exact hu ⟨a u, hf u (by simpa using hn), hIn.2.2 u hn⟩
  refine ⟨𝒰, ⟨hVc.inter closed_co, fun v hv => ?_⟩, fun v hv u hu => ((hV v).1 hv.1).1.2.2 u (by simpa using hu), fun v h1 h2 h3 => ⟨(hV v).2 ⟨h1, h2⟩, h3⟩⟩
  obtain ⟨hIn, hL⟩ := (hV v).1 hv.1
  refine ⟨?_, hL, hv.2, fun x => ⟨(hV _).2 ⟨(hst v).1 _ (hAt x) hIn, (hst v).2 x hL⟩, ?_⟩⟩
  · by_cases h0 : v = 0
    · exact Or.inl h0
    · exact Or.inr (hCl v hv.1 h0)
  · have h1 : Continuous fun x' : GL (Fin f.n) (EE k) => RankinSelbergDefinitions.RightTranslationOperator₂ (jE (x' * x)) v := hv.2.comp (continuous_mul_const x)
    refine h1.congr fun x' => ?_
    rw [right_translate_right_translate, map_mul]

end GeneralLinearForms.Proofs₂.ModelOfLevel
