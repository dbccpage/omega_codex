import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.OperatorOnCharacters

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Filter Topology IsDedekindDomain ArtinAllFieldsLemmas.TateLocalFunctionalEquation
open ArtinAllFieldsProofs.Z (localAdditiveCharacter)
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)
open scoped Classical Pointwise

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Step

variable {p : ℕ} [Fact p.Prime]

def Fn (G : Subgroup GQ) (S : Set QPlace) : Submodule ℂ_[p] (GQ → ℂ_[p]) where
  carrier := {f | IsFn G S f}
  add_mem' := fun {f f'} h h' => ⟨h.cont.add h'.cont, fun g hg a ha b hb => by simp [h.comm g hg a ha b hb, h'.comm g hg a ha b hb],
    fun v hv g hg i hi hI => by simp [h.unr v hv g hg i hi hI, h'.unr v hv g hg i hi hI]⟩
  zero_mem' := ⟨continuousOn_const, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩
  smul_mem' := fun a f h => ⟨h.cont.const_smul a, fun g hg x hx y hy => by simp [h.comm g hg x hx y hy],
    fun v hv g hg i hi hI => by simp [h.unr v hv g hg i hi hI]⟩

theorem isFn_char {G : Subgroup GQ} {S : Set QPlace} {χ : GQ → ℂ_[p]} (h : IsChar G S χ) : IsFn G S χ where
  cont := h.cont
  comm := fun g hg a ha b hb => by
    rw [h.mul g hg _ (mul_mem ha hb), h.mul g hg _ (mul_mem hb ha), h.mul a ha b hb, h.mul b hb a ha, mul_comm (χ a)]
  unr := fun v hv g hg i hi hI => by rw [h.mul g hg i hi, h.unr v hv i hi hI, mul_one]

theorem congr_on {G : Subgroup GQ} {S : Set QPlace} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (b : ∀ f, IsFn G S f → ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r) {f f' : GQ → ℂ_[p]} (h : IsFn G S f)
    (h' : IsFn G S f') (e : ∀ g ∈ G, f g = f' g) : θ f = θ f' := by
  have := b (f - f') (show f - f' ∈ Fn G S from sub_mem h h') 0 fun g hg => by simp [e g hg]
  rwa [map_sub, norm_le_zero_iff, sub_eq_zero] at this

theorem exists_unif {K : Type} [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    ∃ ϖ : w.adicCompletion K, Valued.v ϖ = WithZero.exp (-1 : ℤ) :=
  ⟨pw w 1, by simpa using valued_uniformiser_zpow (w := w) 1⟩

theorem norm_unif {π : Form} (v : QPlace) {ϖ : AdelicSymplecticBasics.Fv π.K (π.pl v)} (h : Valued.v ϖ = WithZero.exp (-1 : ℤ)) :
    ‖ϖ‖ = ((LocalCorrespondence.lf (π.pl v)).q : ℝ)⁻¹ := by
  rw [PartialLFunctionIdentity.q_eq, NumberField.FinitePlace.norm_def, h]
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero,
    show WithZero.unzero (WithZero.exp_ne_zero (a := (-1 : ℤ))) = Multiplicative.ofAdd (-1 : ℤ) from
      WithZero.coe_inj.1 (WithZero.coe_unzero _)]
  simp

theorem step (B : Base p) (π : Form) (tr : ArtinAllFieldsProofs.Z.G.IsTriv π) {S T : Set QPlace} {v : QPlace} (M : B.IsModulus false π.G S T)
    (hv : v ∈ T) (hp : v.char ≠ p) {θA θB : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (hA : B.IsKatz false π S (T \ primeOf π.G v) θA)
    (hB : B.IsKatz false π (S \ primeOf π.G v) (T \ primeOf π.G v) θB) : ∃ θ, B.IsKatz false π S T θ := by
  obtain ⟨d, hd, hd'⟩ := exists_cond (C.Zeta.pl π.K v)
  obtain ⟨ϖ, hϖ⟩ := exists_unif (C.Zeta.pl π.K v)
  have hι : ∀ n : ℕ, ‖B.ι (idx (C.Zeta.pl π.K v) n)‖ = 1 := RayClassOperator.norm_idx hp
  let A := RayClassOperator.A B.ι v ϖ
  have fA : ∀ (f : Fn (p := p) π.G S) N, IsFn π.G S (A N f.1) := fun f N => RayClassOperator.isFn_A hϖ hι f.2 N
  have fB : ∀ (f : Fn (p := p) π.G S), IsFn π.G (S \ primeOf π.G v) (A d f.1) := fun f => RayClassOperator.isFn_A_last hϖ hι f.2 hd
  have small : ∀ (f : Fn (p := p) π.G S), Tendsto (fun k : ℕ => θA (A (d - 1 - k) f.1)) atTop (𝓝 0) := by
    intro f
    rw [Metric.tendsto_atTop]
    intro ε e0
    obtain ⟨n, hn⟩ := RayClassOperator.A_decay hϖ hι f.2 hd hd' (half_pos e0)
    exact ⟨n, fun k hk => by
      rw [dist_zero_right]
      exact lt_of_le_of_lt (hA.bound _ (fA f _) _ fun g _ => hn _ (by omega) g) (half_lt_self e0)⟩
  have sum : ∀ (f : Fn (p := p) π.G S), Summable fun k : ℕ => θA (A (d - 1 - k) f.1) := fun f =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by rw [Nat.cofinite_eq_atTop]; exact small f)
  let Λ : Fn (p := p) π.G S →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun f => B.ι (sd (C.Zeta.pl π.K v)) * ((∑' k : ℕ, θA (A (d - 1 - k) f.1)) + θB (A d f.1))
      map_add' := fun f f' => by
        simp only [Submodule.coe_add, A, RayClassOperator.A_add hϖ hι f.2 f'.2, map_add]
        rw [(sum f).tsum_add (sum f')]; ring
      map_smul' := fun a f => by
        simp only [SetLike.val_smul, A, RayClassOperator.A_smul hϖ hι f.2, map_smul, smul_eq_mul, RingHom.id_apply, tsum_mul_left]
        ring }
  obtain ⟨θ, hθ⟩ := LinearMap.exists_extend Λ
  have eθ : ∀ (f : GQ → ℂ_[p]) (h : IsFn π.G S f), θ f = Λ ⟨f, h⟩ := fun f h => LinearMap.congr_fun hθ ⟨f, h⟩
  refine ⟨θ, fun f hf r hr => ?_, fun χ π' hχ tw crit => ?_⟩
  · have r0 : 0 ≤ r := (norm_nonneg _).trans (hr 1 π.G.one_mem)
    have b := fun N => RayClassOperator.A_le hϖ hι hf N r0 hr
    rw [eθ f hf]
    show ‖B.ι (sd (C.Zeta.pl π.K v)) * ((∑' k : ℕ, θA (A (d - 1 - k) f)) + θB (A d f))‖ ≤ r
    rw [norm_mul, RayClassOperator.norm_sd hp, one_mul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg r0 fun k => hA.bound _ (fA ⟨f, hf⟩ _) r fun g _ => b _ g)
      (hB.bound _ (fB ⟨f, hf⟩) r fun g _ => b d g))
  · have hf := isFn_char hχ
    obtain ⟨η, k, hη, av⟩ := (ArtinAllFieldsLemmas.PartialEulerProduct.isPadicAvatar_twist_of_trivial tr hχ tw).exists_hecke
    obtain ⟨brA, valA⟩ := hA.val χ π' hχ tw crit
    have valB := fun h => hB.val χ π' h tw crit
    have eK := ArtinAllFieldsLemmas.PartialEulerProduct.field_eq tw.field
    clear tw crit
    obtain ⟨K', φ, x, o, sph, wts, inf⟩ := π'
    dsimp only at eK η hη av
    subst eK
    set π' : Form := ⟨π.K, φ, x, o, sph, wts, inf⟩
    set c := η.loc (C.Zeta.pl π.K v)
    have ϖ0 : ϖ ≠ 0 := fun h => WithZero.exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : WithZero.exp (-1 : ℤ) = 0)
    obtain ⟨m, hm1, hm⟩ := exists_level c (Loc.loc_lc η _)
    have hc := Loc.loc_lc η (C.Zeta.pl π.K v)
    have valN : ∀ N, ∀ g ∈ π.G, A N χ g = (B.ι (quasiCharacterFun c ϖ ^ N * Tate.J c ϖ N) • χ) g := fun N g hg => by
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]; exact RayClassOperator.A_char hϖ hι hχ av hp N hg
    have eA : ∀ N, θA (A N χ) = B.ι (quasiCharacterFun c ϖ ^ N * Tate.J c ϖ N) * θA χ := fun N => by
      rw [congr_on hA.bound (fA ⟨χ, hf⟩ N) ((Fn π.G S).smul_mem _ hf) (valN N), map_smul, smul_eq_mul]
    have eJ : Tate.J c ϖ d = Tate.J0 c := Tate.shellIntegral_eq_of_le hd hϖ le_rfl
    have zero : ∀ k : ℕ, k ∉ Finset.range m.toNat → θA (A (d - 1 - k) χ) = 0 := fun k hk => by
      rw [eA, Tate.J_small hm1 hm hd hd' hϖ hc (by simp at hk; omega), mul_zero, map_zero, zero_mul]
    have esum : ∑' k : ℕ, θA (A (d - 1 - k) χ) =
        (∑ n ∈ Finset.Ico (d - m) d, B.ι (quasiCharacterFun c ϖ ^ n * Tate.J c ϖ n)) * θA χ := by
      rw [tsum_eq_sum zero, Finset.sum_mul]
      refine Finset.sum_bij' (fun k _ => d - 1 - (k : ℤ)) (fun n _ => (d - 1 - n).toNat) (fun k hk => ?_) (fun n hn => ?_)
        (fun k hk => ?_) (fun n hn => ?_) (fun k hk => eA _)
      · simp at hk ⊢; omega
      · simp at hn ⊢; omega
      · simp
      · simp at hn; omega
    let FB := if Tate.J0 c = 0 then π'.bracket S (T \ primeOf π.G v) else
      π'.bracket (S \ primeOf π.G v) (T \ primeOf π.G v)
    have hχB : Tate.J0 c ≠ 0 → IsChar π.G (S \ primeOf π.G v) χ := fun j0 => by
      refine ⟨hχ.cont, hχ.one, hχ.mul, fun u hu i hi hI => ?_⟩
      have a1 := (fB ⟨χ, hf⟩).unr u hu 1 π.G.one_mem i hi hI
      rw [valN d _ π.G.one_mem, one_mul, valN d i hi, Pi.smul_apply, Pi.smul_apply, hχ.one, smul_eq_mul, smul_eq_mul,
        eJ] at a1
      exact mul_left_cancel₀ ((map_ne_zero B.ι).2 (mul_ne_zero (zpow_ne_zero _ (Tate.cfun_ne_zero₂ ϖ0)) j0)) a1
    have dB : Differentiable ℂ FB := by
      by_cases j0 : Tate.J0 c = 0
      · simp only [FB, if_pos j0]; exact brA.1
      · simp only [FB, if_neg j0]; exact (valB (hχB j0)).1.1
    have br := Loc.combine hη v M.finS M.finT M.sub hv hm1 hm hd hd' hϖ (norm_unif v hϖ) brA dB fun j0 => by
      have k : ¬ Tate.J0 c = 0 := j0
      simp only [FB]; rw [if_neg k]; exact (valB (hχB k)).1
    have e : π'.bracket S T 0 = sd (C.Zeta.pl π.K v) * ((∑ n ∈ Finset.Ico (d - m) d, Tate.uniformizerFactor c ϖ 0 ^ n * Tate.J c ϖ n) *
        π'.bracket S (T \ primeOf π.G v) 0 + Tate.J0 c * Tate.uniformizerFactor c ϖ 0 ^ d * FB 0) := congrFun (PartialLFunctionIdentity.bracket_eq br) 0
    refine ⟨(congrArg (π'.IsBracket S T) (PartialLFunctionIdentity.bracket_eq br)).mpr br, ?_⟩
    have eB : θB (A d χ) = π'.Per B.ι (B.type false) (fun _ => B.Ω) * B.ι (quasiCharacterFun c ϖ ^ d * Tate.J0 c * FB 0) := by
      by_cases j0 : Tate.J0 c = 0
      · rw [congr_on hB.bound (fB ⟨χ, hf⟩) (Submodule.zero_mem (Fn π.G _)) fun g hg => by
          rw [valN d g hg, eJ, j0, mul_zero, map_zero, zero_smul], map_zero]
        simp [j0]
      · obtain ⟨-, vB⟩ := valB (hχB j0)
        rw [congr_on hB.bound (fB ⟨χ, hf⟩) ((Fn π.G _).smul_mem _ (isFn_char (hχB j0))) (valN d), map_smul, smul_eq_mul,
          vB, eJ, Form.Val]
        simp only [FB, if_neg j0, map_mul]; ring
    rw [eθ χ hf]
    show B.ι (sd (C.Zeta.pl π.K v)) * ((∑' k : ℕ, θA (A (d - 1 - k) χ)) + θB (A d χ)) = _
    rw [esum, eB, valA, Form.Val, Form.Val, e]
    simp only [Tate.uniformizerFactor, neg_zero, Complex.cpow_zero, mul_one, map_mul, map_add, map_sum, mul_add, Finset.sum_mul, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun n _ => by ring
    · ring

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Step
