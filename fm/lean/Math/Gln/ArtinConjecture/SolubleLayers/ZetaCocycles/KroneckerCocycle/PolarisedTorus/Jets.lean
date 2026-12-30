import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus.ThetaNullstellensatz
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Variety
variable {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' : (J → ℂ) → ℂ} {U U' : Set (J → ℂ)} {G : (J → ℂ) → ℂ}

theorem exists_aff (h : IsPol L H) (A B : Finset (J → ℂ)) (hAB : ∀ a ∈ A, ∀ b ∈ B, a - b ∉ L) :
    ∃ U, IsAff L U ∧ (∀ a ∈ A, a ∈ U) ∧ ∀ b ∈ B, b ∉ U := by
  have key := fun S => Module.Dual.exists_forall_mem_ne_zero_of_forall_exists S
    fun a : A => (LinearMap.proj a.1 : ((J → ℂ) → ℂ) →ₗ[ℂ] ℂ)
  induction B using Finset.induction_on with
  | empty =>
    obtain ⟨θ, hθ, h0⟩ := key (theta L H) fun a => h.exists_ne_zero a
    exact ⟨_, ⟨H, h, θ, hθ, rfl⟩, fun a ha => h0 ⟨a, ha⟩, by simp⟩
  | insert b B _ ih =>
    obtain ⟨U, hU, h1, h2⟩ := ih fun a ha b hb => hAB a ha b (by simp [hb])
    obtain ⟨θ, hθ, h0⟩ := key (theta L (4 • H) ⊓ LinearMap.ker (LinearMap.proj b)) fun a =>
      let ⟨θ, m, x, y⟩ := h.separate (hAB a a.2 b (by simp)); ⟨θ, ⟨m, y⟩, x⟩
    exact ⟨_, hU.inter ⟨_, h.nsmul four_ne_zero, θ, hθ.1, rfl⟩, fun a ha => ⟨h1 a ha, h0 ⟨a, ha⟩⟩,
      (Finset.forall_mem_insert _ _ _).2 ⟨fun h => h.2 hθ.2, fun c hc h => h2 c hc h.1⟩⟩

def regAlg (h : IsAff L U) : Subalgebra ℂ ((J → ℂ) → ℂ) where
  carrier := {G | IsReg L U G}
  mul_mem' := IsReg.mul
  add_mem' := IsReg.add
  algebraMap_mem' := h.isReg_const

theorem reg_separate (hU : IsAff L U) {x y : J → ℂ} (hx : x ∈ U) (hxy : x - y ∉ L) :
    ∃ G, IsReg L U G ∧ G x ≠ 0 ∧ G y = 0 := by
  obtain ⟨H, h, θ, hθ, rfl⟩ := hU
  obtain ⟨f, hf, f1, f2⟩ := h.separate hxy
  exact ⟨fun z => f z / θ z ^ 4, (isReg_iff h hθ).2 ⟨4, f, hf, fun _ _ => rfl⟩, div_ne_zero f1 (pow_ne_zero _ hx), by simp [f2]⟩

theorem reg_tangent (hU : IsAff L U) {x : J → ℂ} (hx : x ∈ U) (l : (J → ℂ) →L[ℂ] ℂ) :
    ∃ G, IsReg L U G ∧ G x = 0 ∧ HasFDerivAt G l x := by
  obtain ⟨H, h, θ, hθ, rfl⟩ := hU
  replace hx : θ x ≠ 0 := hx
  obtain ⟨f, hf, f1, f2⟩ := h.tangent x (θ x ^ 4 • l)
  refine ⟨f * (θ ^ 4)⁻¹, (isReg_iff h hθ).2 ⟨4, f, hf, fun _ _ => by simp [div_eq_mul_inv]⟩, by simp [f1], ?_⟩
  have : AnalyticAt ℂ (θ ^ 4)⁻¹ x := ((hθ.1 x).pow 4).inv (by simpa using hx)
  refine ((hf.1 x).differentiableAt.hasFDerivAt.mul this.differentiableAt.hasFDerivAt).congr_fderiv ?_
  ext; simp [f1, f2, hx]

theorem jet (hU : IsAff L U) {x : J → ℂ} (hx : x ∈ U) {g : (J → ℂ) → ℂ} (hg : AnalyticAt ℂ g x) (r : ℕ) :
    ∃ G, IsReg L U G ∧ (G - g) =O[𝓝 x] fun z => ‖z - x‖ ^ r := by
  classical
  choose t ht t0 td using fun j : J => reg_tangent hU hx (.proj j)
  let T (z : J → ℂ) (j : J) : ℂ := t j z
  have T0 : T x = 0 := funext t0
  have Td : HasFDerivAt T (ContinuousLinearEquiv.refl ℂ (J → ℂ)).toContinuousLinearMap x := hasFDerivAt_pi'.2 td
  have Ta : ContDiffAt ℂ ⊤ T x := contDiffAt_pi.2 fun j => ((ht j).analyticAt (hU.isOpen.mem_nhds hx)).contDiffAt
  obtain ⟨S, Sa, ST⟩ : ∃ S, AnalyticAt ℂ S (T x) ∧ ∀ᶠ z in 𝓝 x, S (T z) = z :=
    ⟨_, (Ta.to_localInverse Td (by simp)).analyticAt, (Ta.hasStrictFDerivAt' Td (by simp)).eventually_left_inverse⟩
  obtain ⟨P, hP⟩ := hg.comp_of_eq Sa ST.self_of_nhds
  refine ⟨fun z => P.partialSum r (T z), ?_, ?_⟩
  · have : (fun z => P.partialSum r (T z)) =
        ∑ n ∈ Finset.range r, ∑ a : Fin n → J, P n (fun i => Pi.single (a i) 1) • ∏ i, t (a i) := by
      ext z
      have : T z = ∑ j, t j z • (Pi.single j 1 : J → ℂ) := by ext; simp [T, Pi.single_apply]
      simp only [FormalMultilinearSeries.partialSum, this, ContinuousMultilinearMap.map_sum,
        ContinuousMultilinearMap.map_smul_univ, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, mul_comm]
    rw [this]
    exact (regAlg hU).sum_mem fun n _ => sum_mem fun a _ => Subalgebra.smul_mem _ ((regAlg hU).prod_mem fun i _ => ht _) _
  · have h1 := ((hP.isBigO_sub_partialSum_pow r).comp_tendsto (T0 ▸ Td.continuousAt.tendsto)).neg_left
    have h2 := Td.isBigO_sub.norm_norm.pow r
    simp only [T0, sub_zero] at h2
    exact (h1.trans h2).congr' (ST.mono fun z hz => by simp [T0, hz]) .rfl

theorem jets (h : IsAff L U) (A : Finset (J → ℂ)) (hA : ∀ a ∈ A, a ∈ U) (hd : ∀ a ∈ A, ∀ b ∈ A, a - b ∈ L → a = b)
    (g : (J → ℂ) → (J → ℂ) → ℂ) (hg : ∀ a ∈ A, AnalyticAt ℂ (g a) a) (r : ℕ) :
    ∃ G, IsReg L U G ∧ ∀ a ∈ A, (G - g a) =O[𝓝 a] fun z => ‖z - a‖ ^ r := by
  have an : ∀ {G}, IsReg L U G → ∀ a ∈ A, AnalyticAt ℂ G a := fun hG a ha => hG.analyticAt (h.isOpen.mem_nhds (hA a ha))
  have : ∀ a ∈ A, ∃ G, IsReg L U G ∧ ∀ b ∈ A, (G - if a = b then g b else 0) =O[𝓝 b] fun z => ‖z - b‖ ^ r := by
    intro a ha
    obtain ⟨e, he, e1, e0⟩ : ∃ e, IsReg L U e ∧ e a ≠ 0 ∧ ∀ b ∈ A.erase a, e b = 0 := by
      choose! e he e1 e0 using fun b (hb : b ∈ A.erase a) => reg_separate h (hA a ha) (y := b)
        fun h => Finset.ne_of_mem_erase hb (hd a ha b (Finset.mem_of_mem_erase hb) h).symm
      refine ⟨∏ b ∈ A.erase a, e b, (regAlg h).prod_mem he, ?_, fun b hb => ?_⟩ <;> rw [Finset.prod_apply]
      exacts [Finset.prod_ne_zero_iff.2 e1, Finset.prod_eq_zero hb (e0 b hb)]
    obtain ⟨G, hG, o⟩ := jet h (hA a ha) ((hg a ha).div ((an he a ha).pow r) (pow_ne_zero r e1)) r
    refine ⟨e ^ r * G, IsReg.mul ((regAlg h).pow_mem he r) hG, fun b hb => ?_⟩
    split_ifs with hab
    · subst hab
      refine ((((an he a ha).pow r).continuousAt.tendsto.isBigO_one ℝ).mul o).congr' ?_ (by simp)
      filter_upwards [(an he a ha).continuousAt.eventually_ne e1] with z hz
      simp [mul_sub, mul_div_cancel₀ _ (pow_ne_zero r hz)]
    · refine (((an he b hb).differentiableAt.isBigO_sub.norm_right.pow r).mul
        ((an hG b hb).continuousAt.tendsto.isBigO_one ℝ)).congr ?_ (by simp)
      simp [e0 b (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩)]
  choose! G hG o using this
  refine ⟨∑ a ∈ A, G a, (regAlg h).sum_mem hG, fun b hb => ?_⟩
  have := Asymptotics.IsBigO.sum fun a ha => o a ha b hb
  simpa only [Finset.sum_sub_distrib, Finset.sum_ite_eq', hb, if_true] using this

end ArtinSoluble.Z.K.Variety
