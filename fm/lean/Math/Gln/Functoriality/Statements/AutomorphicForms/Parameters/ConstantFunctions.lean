import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.ConstantFunctions
section lines
variable {X : Type}
theorem eq_span_of_le {U : Submodule ℂ (X → ℂ)} {f : X → ℂ} (hle : U ≤ Submodule.span ℂ {f}) (hne : U ≠ ⊥) :
    U = Submodule.span ℂ {f} := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hle hx)
  have hc : c ≠ 0 := fun h => hx0 (by simp [h])
  refine le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  have := U.smul_mem c⁻¹ hx
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
theorem mem_one {φ : X → ℂ} (h : φ ∈ Submodule.span ℂ {(1 : X → ℂ)}) : ∃ c : ℂ, φ = fun _ => c := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ⟨c, by ext; simp⟩
theorem const_mem (c : ℂ) : (fun _ : X => c) ∈ Submodule.span ℂ {(1 : X → ℂ)} :=
  Submodule.mem_span_singleton.2 ⟨c, by ext; simp⟩
end lines
section ops
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)
theorem lie_const (X : Matrix (Fin n) (Fin n) 𝕜) (c : ℂ) : RamanujanSelberg.lie j X (fun _ : H => c) = 0 := by
  funext g; simp [RamanujanSelberg.lie]
theorem dE_const_eq_zero (a b : Fin n) (c : ℂ) : RamanujanSelberg.elementaryLieDerivative j a b (fun _ : H => c) = 0 := by
  funext g; simp [RamanujanSelberg.elementaryLieDerivative, lie_const]
theorem fold_const (u : ℂ) (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) (c : ℂ) : ∃ d : ℂ,
    L.foldr (fun b f x => RamanujanSelberg.elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0)
      (fun _ : H => c) = fun _ => d := by
  induction L with
  | nil => exact ⟨c, rfl⟩
  | cons b L ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * d else 0, funext fun x => ?_⟩
    rw [List.foldr_cons, hd]
    simp [dE_const_eq_zero]
theorem capelli_const (u c : ℂ) : ∃ d : ℂ, RamanujanSelberg.capelli j u (fun _ : H => c) = fun _ => d := by
  choose d hd using fun σ : Equiv.Perm (Fin n) => fold_const j u σ (List.finRange n) c
  refine ⟨∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) * d σ, funext fun g => ?_⟩
  simp only [RamanujanSelberg.capelli, hd]
end ops
theorem contDiffOn_const_infty {E : Type} (i₁ : NormedAddCommGroup E) (i₂ : NormedSpace ℝ E) (c : ℂ) (s : Set E) :
    ContDiffOn ℝ ∞ (fun _ : E => c) s := contDiffOn_const
section consts
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem smFin_const (c : ℂ) : AutomorphicRepresentation.SmFin (F := F) (n := n) (fun _ => c) := by
  refine ⟨?_, fun g => ⟨fun _ => c, contDiffOn_const_infty _ _ c _, fun h => rfl⟩, ?_⟩
  · have : {k | AutomorphicRepresentation.rt (AutomorphicRepresentation.finiteAdelicInclusion k) (fun _ : RamanujanSelberg.G F n => c) = fun _ => c} = Set.univ := Set.eq_univ_of_forall fun k => rfl
    rw [this]; exact isOpen_univ
  · refine FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton (fun _ : RamanujanSelberg.G F n => c)).subset ?_)
    rintro ψ ⟨k, -, rfl⟩
    rfl
theorem capelli_mem {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* RamanujanSelberg.G F n) (u : ℂ) (ψ : RamanujanSelberg.G F n → ℂ)
    (hψ : ψ ∈ Submodule.span ℂ {(1 : RamanujanSelberg.G F n → ℂ)}) : RamanujanSelberg.capelli j u ψ ∈ Submodule.span ℂ {(1 : RamanujanSelberg.G F n → ℂ)} := by
  obtain ⟨d, rfl⟩ := mem_one hψ
  obtain ⟨d', h⟩ := capelli_const j u d
  rw [h]; exact const_mem d'
theorem isAut_const (c : ℂ) : AutomorphicRepresentation.IsAut (F := F) (n := n) (fun _ => c) := by
  refine ⟨smFin_const c, fun _ _ => rfl, ?_, fun g => ⟨‖c‖, 0, fun h => ?_⟩⟩
  · exact ⟨Submodule.span ℂ {(1 : RamanujanSelberg.G F n → ℂ)}, FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _), const_mem c,
      fun w => ⟨fun e u ψ hψ => capelli_mem _ u ψ hψ, fun e _ u ψ hψ => capelli_mem _ u ψ hψ⟩⟩
  · simp
theorem stable_bot : AutomorphicRepresentation.Stable (F := F) (n := n) ⊥ := by
  intro φ h
  obtain rfl : φ = fun _ => 0 := (Submodule.mem_bot ℂ).1 h
  refine ⟨fun w => ⟨fun e X => ?_, fun e _ X => ?_⟩, fun k _ => (Submodule.mem_bot ℂ).2 rfl, fun h => (Submodule.mem_bot ℂ).2 rfl⟩ <;>
  · rw [lie_const]; exact Submodule.zero_mem _
theorem stable_one : AutomorphicRepresentation.Stable (F := F) (n := n) (Submodule.span ℂ {1}) := by
  intro φ h
  obtain ⟨c, rfl⟩ := mem_one h
  refine ⟨fun w => ⟨fun e X => ?_, fun e _ X => ?_⟩, fun k _ => const_mem c, fun h => const_mem c⟩ <;>
  · rw [lie_const]; exact Submodule.zero_mem _
theorem irr_one : AutomorphicRepresentation.IrrSub (F := F) (n := n) ⊥ (Submodule.span ℂ {1}) := by
  refine ⟨stable_bot, stable_one, bot_lt_iff_ne_bot.2 ?_, fun U _ _ hle => ?_⟩
  · exact fun h => one_ne_zero (Submodule.span_singleton_eq_bot.1 h)
  · by_cases hU : U = ⊥
    · exact Or.inl hU
    · exact Or.inr (eq_span_of_le hle hU)
theorem not_cusp_one (hn : 2 ≤ n) : ¬ AutomorphicRepresentation.HasVanishingConstantTerms (F := F) (n := n) 1 := fun h => by
  obtain ⟨⟨μ, D, hμ, hD⟩, h2⟩ := RamanujanSelberg.sanDom F n 1
  have := hμ
  obtain ⟨h0, ht, -⟩ := h2 μ μ D D hD hD
  have hh := h 1 one_pos (by omega) μ D hD 1
  simp only [Pi.one_apply, setIntegral_const, Measure.real] at hh
  have := ENNReal.toReal_pos h0.ne' ht.ne
  simp at hh
  exact absurd hh (by simpa using this.ne')
theorem constants (n : ℕ) : ∃ π : AutomorphicRepresentation.Rep F n, π.W = ⊥ ∧ π.V = Submodule.span ℂ {1} ∧ (2 ≤ n → ¬ π.Cuspidal) :=
  ⟨⟨Submodule.span ℂ {1}, ⊥, fun φ h => by
      obtain ⟨c, rfl⟩ := mem_one h
      exact isAut_const c, irr_one⟩, rfl, rfl, fun hn h =>
    not_cusp_one hn (h.2.2 1 (Submodule.mem_span_singleton_self _))⟩
end consts
end AutomorphicRepComparison.ConstantFunctions
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
namespace ConstantFunctions
variable {K : Type} [Field K] [NumberField K]
theorem fin_of_char (hU : U1) (π : AutomorphicRepresentationsGL.Cusp K (Fin 1)) (χ : AutomorphicRepresentationsGL.Hecke K) (h : π.IsChar χ) :
    fin π = Submodule.span ℂ {fun g => (χ.χ (AutomorphicRepresentationsGL.adelicDet g) : ℂ)} := by
  obtain ⟨-, -, hne, -⟩ := hU K 1 one_pos π
  refine eq_span_of_le ?_ hne
  rw [← show π.1 = _ from h]
  exact Submodule.span_le.2 fun x hx => hx.1
theorem pl_span_singleton (e : RamanujanSelberg.G K 1 ≃ₜ* RamanujanSelberg.GK K 1) (f : Fa K 1) :
    pl e (Submodule.span ℂ {f}) = Submodule.span ℂ {fun g => f (e g)} := by
  rw [pl, Submodule.map_span, Set.image_singleton]
  rfl
end ConstantFunctions
open ConstantFunctions in
theorem examplesImplication_holds : ExamplesImplication := by
  intro h0 h1 h2 hU hUp hDn hOf F _ _
  refine ⟨fun n => constants n, fun V => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, hc, rfl⟩
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F 1
    obtain ⟨π, -, hV⟩ := hDn F 1 e he ρ hc
    obtain ⟨χ, hχ, -⟩ := AutomorphicRepresentationsGL.gl1.2 F π
    refine ⟨(χ.χ.comp AutomorphicRepresentationsGL.adelicDetHom).comp e.toMulEquiv.toMonoidHom, ?_, fun γ => ?_, ?_⟩
    · exact χ.cont.comp (AutomorphicRepresentationsGL.continuous_adelicDet.comp e.continuous)
    · show χ.χ (AutomorphicRepresentationsGL.adelicDet (e _)) = 1
      rw [(RamanujanSelberg.isoB F 1 e he).1, AutomorphicRepresentationsGL.adelicDet_rational]
      exact χ.triv _
    · rw [hV, fin_of_char hU π χ hχ, pl_span_singleton]
      rfl
  · rintro ⟨χ', hc, ht, rfl⟩
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F 1
    have hb := (RamanujanSelberg.isoB F 1 e he).1
    let c : AutomorphicRepresentationsGL.Hecke F := ⟨(χ'.comp e.symm.toMulEquiv.toMonoidHom).comp AutomorphicRepresentationsGL.scH,
      hc.comp (e.symm.continuous.comp AutomorphicRepresentationsGL.continuous_adelicScalar), fun a => by
        show χ' (e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.principalIdele₂ F a))) = 1
        rw [AutomorphicRepresentationsGL.adelicScalar_principalIdele, ← hb, e.symm_apply_apply]
        exact ht _⟩
    let π : AutomorphicRepresentationsGL.Cusp F (Fin 1) := ⟨AutomorphicRepresentationsGL.chV c, AutomorphicRepresentationsGL.gl1.1 F c⟩
    have hχ : π.IsChar c := rfl
    obtain ⟨ρ, hρ⟩ := hUp F 1 e he one_pos π
    refine ⟨ρ, (hOf F 1 e he one_pos ρ π hρ).1, ?_⟩
    rw [hρ.2, fin_of_char hU π c hχ, pl_span_singleton]
    have hf : (fun g => ((c.χ (AutomorphicRepresentationsGL.adelicDet (e g)) : ℂˣ) : ℂ)) = fun g => ((χ' g : ℂˣ) : ℂ) := funext fun g => by
      show ((χ' (e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.adelicDet (e g)))) : ℂˣ) : ℂ) = _
      rw [AutomorphicRepresentationsGL.adelicScalar_adelicDet, e.symm_apply_apply]
    exact congrArg (fun f : RamanujanSelberg.G F 1 → ℂ => Submodule.span ℂ {f}) hf
end AutomorphicRepComparison
end
end
