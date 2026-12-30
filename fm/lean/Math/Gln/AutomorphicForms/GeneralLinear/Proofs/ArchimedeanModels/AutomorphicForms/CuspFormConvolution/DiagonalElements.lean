import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.KernelOperators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.FormOperations.ContinuousOrbitVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CuspConvolutionDiagonalElements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.ContinuousOrbitVectors

theorem partialScalar_mul_units {R : Type} [CommRing R] {n : ℕ} (i : ℕ) (s t : Rˣ) : (blockScalarDiagonal i (s * t) : GL (Fin n) R) = blockScalarDiagonal i s * blockScalarDiagonal i t := by
  refine Units.ext ?_
  show (diagonal fun a : Fin n => if a.val < i then ((s * t : Rˣ) : R) else 1) =
    (diagonal fun a : Fin n => if a.val < i then (s : R) else 1) * diagonal fun a : Fin n => if a.val < i then (t : R) else 1
  rw [diagonal_mul_diagonal]
  congr 1; ext a; split_ifs <;> simp

theorem partialScalar_one_eq_one {R : Type} [CommRing R] {n : ℕ} (i : ℕ) : (blockScalarDiagonal i (1 : Rˣ) : GL (Fin n) R) = 1 := by
  refine Units.ext ?_
  show (diagonal fun a : Fin n => if a.val < i then ((1 : Rˣ) : R) else 1) = 1
  rw [← diagonal_one]
  congr 1; ext a; split_ifs <;> simp

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem eta_ex {φ : G k n → ℂ} (h : IsCuspForm φ) : ∃ η : (Ad k)ˣ →* ℂ, ∀ z g, φ (blockScalarDiagonal n z * g) = η z * φ g := by
  obtain ⟨g0, hg0⟩ : ∃ g, φ g ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h.ne (funext hc)
  choose c hc using h.cen
  refine ⟨⟨⟨c, ?_⟩, fun z z' => ?_⟩, hc⟩
  · have := hc 1 g0
    rw [partialScalar_one_eq_one, one_mul] at this
    exact (mul_right_cancel₀ hg0 (by rw [one_mul]; exact this)).symm
  · have h1 := hc (z * z') g0
    rw [partialScalar_mul_units, mul_assoc, hc z, hc z', ← mul_assoc] at h1
    exact (mul_right_cancel₀ hg0 h1).symm

theorem core (hcusp : AdelicAnalysis.St_cusp) (hcmp : AdelicAnalysis.St_cmp) (hsp : SmoothVectors₃.LevelEigenspaceClosed) : LeastClosedInvariantSpaceExists := by
  intro k _ _ _ f M v hcl hlev hco
  obtain ⟨hcu, hsame, M₀, hMd, hlev₀⟩ := hcl
  obtain ⟨η, hη⟩ := eta_ex hcu
  let S : Set (Pl k) := {u | ¬ ∃ a, Sat u f.φ a ∧ Sat u (v : G k f.n → ℂ) a}
  let a : Sys k := fun u => if h : ∃ a, Sat u f.φ a ∧ Sat u (v : G k f.n → ℂ) a then h.choose else 0
  have ha : ∀ u ∉ S, Sat u f.φ (a u) ∧ Sat u (v : G k f.n → ℂ) (a u) := by
    intro u hu
    have h : ∃ a, Sat u f.φ a ∧ Sat u (v : G k f.n → ℂ) a := not_not.1 hu
    simp only [a, dif_pos h]
    exact h.choose_spec
  have hIn : In η S a (v : G k f.n → ℂ) := ⟨(hcusp k f.n v).1 hcu, hη, fun u hu => (ha u hu).2⟩
  obtain ⟨⟨V, hVc, hV⟩, hst⟩ := hsp k f.n η S Set.univ a M fun u hu => (ha u hu).2.1
  obtain ⟨⟨V₀, hVc₀, hV₀⟩, hst₀⟩ := hsp k f.n η S Set.univ a M₀ fun u hu => (ha u hu).2.1
  have hAt : ∀ x : GL (Fin f.n) (EE k), IsTrivialOff S (jE x : G k f.n) := fun x u _ => ((hcmp k f.n).jE x).2 u
  let W : Submodule ℂ (AdelicBoundedContinuous k f.n) :=
    { carrier := {w | (w ∈ V ∧ w ∈ V₀) ∧ Continuous fun x : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE x) w}
      add_mem' := fun {u w} hu hw => ⟨⟨V.add_mem hu.1.1 hw.1.1, V₀.add_mem hu.1.2 hw.1.2⟩, by simp only [map_add]; exact hu.2.add hw.2⟩
      zero_mem' := ⟨⟨V.zero_mem, V₀.zero_mem⟩, by simpa only [map_zero] using continuous_const⟩
      smul_mem' := fun c w hw => ⟨⟨V.smul_mem c hw.1.1, V₀.smul_mem c hw.1.2⟩, by simp only [map_smul]; exact hw.2.const_smul c⟩ }
  have hW : IsClosedInvariantFormSpace f M W := by
    refine ⟨(hVc.inter hVc₀).inter closed_co, fun w hw => ?_⟩
    obtain ⟨hI, hL⟩ := (hV w).1 hw.1.1
    obtain ⟨-, hL₀⟩ := (hV₀ w).1 hw.1.2
    refine ⟨?_, hL, hw.2, fun x => ⟨⟨(hV _).2 ⟨(hst w).1 _ (hAt x) hI, (hst w).2 x hL⟩,
      (hV₀ _).2 ⟨(hst₀ w).1 _ (hAt x) hI, (hst₀ w).2 x hL₀⟩⟩, ?_⟩⟩
    · by_cases h0 : w = 0
      · exact Or.inl h0
      · right
        have hc2 : IsCuspForm (w : G k f.n → ℂ) := (hcusp k f.n w).2 w.continuous hI.1 (fun z => ⟨η z, hI.2.1 z⟩)
          ⟨‖w‖, fun g => w.norm_coe_le_norm g⟩ fun h => h0 (DFunLike.coe_injective h)
        refine ⟨hc2, ?_, M₀, hMd, hL₀⟩
        refine hsame.mono fun u hu => ?_
        have hu' : u ∉ S := not_not.2 hu
        exact ⟨a u, (ha u hu').1, hI.2.2 u hu'⟩
    · have h1 : Continuous fun x' : GL (Fin f.n) (EE k) => RightTranslationOperator₂ (jE (x' * x)) w := hw.2.comp (continuous_mul_const x)
      refine h1.congr fun x' => ?_
      rw [right_translate_right_translate, map_mul]
  have hvW : v ∈ W := ⟨⟨(hV v).2 ⟨hIn, hlev⟩, (hV₀ v).2 ⟨hIn, hlev₀⟩⟩, hco⟩
  refine ⟨sInf {𝒰' | IsClosedInvariantFormSpace f M 𝒰' ∧ v ∈ 𝒰'}, ⟨?_, fun w hw => ?_⟩, Submodule.mem_sInf.2 fun p hp => hp.2, fun 𝒰' h1 h2 => sInf_le ⟨h1, h2⟩⟩
  · rw [Submodule.coe_sInf]
    exact isClosed_biInter fun p hp => hp.1.1
  · have h := hW.2 w (Submodule.mem_sInf.1 hw W ⟨hW, hvW⟩)
    exact ⟨h.1, h.2.1, h.2.2.1, fun x => Submodule.mem_sInf.2 fun p hp => (hp.1.2 w (Submodule.mem_sInf.1 hw p hp)).2.2.2 x⟩

end GeneralLinearForms.Proofs₂.CuspConvolutionDiagonalElements
