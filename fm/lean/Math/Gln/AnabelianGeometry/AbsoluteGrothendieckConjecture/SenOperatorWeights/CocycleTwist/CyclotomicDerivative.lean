import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetsAtIdentity

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def sc_q (σ : padicInertiaSubgroup p) : ℂ_[p] := ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹
def sc_l (p : ℕ) [Fact p.Prime] : Filter (padicInertiaSubgroup p) := 𝓝[{σ | inertiaCyclotomicCharVal p σ ≠ 1}] 1

theorem sc_l_mem {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p))) : ∀ᶠ σ in sc_l p, σ ∈ K :=
  mem_nhdsWithin_of_mem_nhds (hK.mem_nhds K.one_mem)

theorem sc_l_eq {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p))) :
    𝓝[{σ | σ ∈ K ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1 = sc_l p :=
  nhdsWithin_inter_of_mem (s := (K : Set (padicInertiaSubgroup p))) (t := {σ | inertiaCyclotomicCharVal p σ ≠ 1}) (sc_l_mem hK)

variable {A B : Type} [AddCommGroup A] [Module ℂ_[p] A] [TopologicalSpace A]
  [AddCommGroup B] [Module ℂ_[p] B] [TopologicalSpace B]

def hasCyclotomicDeriv (a : padicInertiaSubgroup p → A) (x w : A) : Prop :=
  (∃ K : Subgroup (padicInertiaSubgroup p), IsOpen (K : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ K, inertiaCyclotomicCharVal p σ = 1 → a σ = x) ∧
    Tendsto (fun σ => sc_q σ • (a σ - x)) (sc_l p) (𝓝 w)

theorem hasCyclotomicDeriv_congr {a a' : padicInertiaSubgroup p → A} {x w : A} {K : Subgroup (padicInertiaSubgroup p)} (hK : IsOpen (K : Set (padicInertiaSubgroup p)))
    (he : ∀ σ ∈ K, a σ = a' σ) (h : hasCyclotomicDeriv a x w) : hasCyclotomicDeriv a' x w := by
  obtain ⟨⟨L, hL, hf⟩, hl⟩ := h
  refine ⟨⟨K ⊓ L, hK.inter hL, fun σ hσ h1 => by rw [← he σ hσ.1, hf σ hσ.2 h1]⟩, hl.congr' ?_⟩
  filter_upwards [sc_l_mem hK] with σ hσ
  rw [he σ hσ]

theorem hasCyclotomicDeriv_const (x : A) : hasCyclotomicDeriv (fun _ : padicInertiaSubgroup p => x) x 0 :=
  ⟨⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩, by simpa using tendsto_const_nhds⟩

theorem hasCyclotomicDeriv_map {a : padicInertiaSubgroup p → A} {x w : A} (f : A →ₗ[ℂ_[p]] B) (hf : Continuous f) (h : hasCyclotomicDeriv a x w) :
    hasCyclotomicDeriv (fun σ => f (a σ)) (f x) (f w) := by
  obtain ⟨⟨L, hL, hx⟩, hl⟩ := h
  refine ⟨⟨L, hL, fun σ hσ h1 => by beta_reduce; rw [hx σ hσ h1]⟩, ((hf.tendsto w).comp hl).congr fun σ => ?_⟩
  simp only [Function.comp, map_smul, map_sub]

theorem hasCyclotomicDeriv_add [ContinuousAdd A] {a b : padicInertiaSubgroup p → A} {x y w z : A} (h : hasCyclotomicDeriv a x w) (h' : hasCyclotomicDeriv b y z) :
    hasCyclotomicDeriv (fun σ => a σ + b σ) (x + y) (w + z) := by
  obtain ⟨⟨L, hL, hx⟩, hl⟩ := h
  obtain ⟨⟨L', hL', hx'⟩, hl'⟩ := h'
  refine ⟨⟨L ⊓ L', hL.inter hL', fun σ hσ h1 => by beta_reduce; rw [hx σ hσ.1 h1, hx' σ hσ.2 h1]⟩,
    (hl.add hl').congr fun σ => ?_⟩
  rw [← smul_add, add_sub_add_comm]

theorem hasCyclotomicDeriv_sum [ContinuousAdd A] {ι : Type} (s : Finset ι) {a : ι → padicInertiaSubgroup p → A} {x w : ι → A}
    (h : ∀ i ∈ s, hasCyclotomicDeriv (a i) (x i) (w i)) : hasCyclotomicDeriv (fun σ => ∑ i ∈ s, a i σ) (∑ i ∈ s, x i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasCyclotomicDeriv_const (p := p) (0 : A)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact hasCyclotomicDeriv_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem hasCyclotomicDeriv_pi {n : ℕ} {a : padicInertiaSubgroup p → Fin n → A} {x w : Fin n → A}
    (h : ∀ i, hasCyclotomicDeriv (fun σ => a σ i) (x i) (w i)) : hasCyclotomicDeriv a x w := by
  choose K hK hx using fun i => (h i).1
  refine ⟨⟨⨅ i, K i, ?_, fun σ hσ h1 => funext fun i => hx i σ (Subgroup.mem_iInf.1 hσ i) h1⟩,
    tendsto_pi_nhds.2 fun i => (h i).2⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite hK

theorem tendsto_of_hasCyclotomicDeriv [ContinuousAdd A] [ContinuousSMul ℂ_[p] A] {a : padicInertiaSubgroup p → A} {x w : A} (h : hasCyclotomicDeriv a x w) :
    Tendsto a (sc_l p) (𝓝 x) := by
  have h1 : Tendsto (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) - 1) (sc_l p) (𝓝 (1 - 1)) :=
    (AbsoluteGrothendieck.SenDataFromTilt.J.tendsto_coe_inertiaCyclotomicCharVal_one.mono_left nhdsWithin_le_nhds).sub_const 1
  have h2 := (h1.smul h.2).const_add x
  rw [sub_self, zero_smul, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [smul_smul, sc_q, map_sub, map_one, mul_inv_cancel₀ (sub_ne_zero.2 (AbsoluteGrothendieck.SenDataFromTilt.J.coe_inertiaCyclotomicCharVal_ne_one σ hσ)), one_smul,
    add_sub_cancel]

theorem hasCyclotomicDeriv_smul {S : Type} [CommRing S] [Algebra ℂ_[p] S] [TopologicalSpace S] [Module S A]
    [IsScalarTower ℂ_[p] S A] [ContinuousSMul S A] [ContinuousAdd A] [ContinuousSMul ℂ_[p] A]
    {f : padicInertiaSubgroup p → S} {x w : S} {b : padicInertiaSubgroup p → A} {y z : A} (h : hasCyclotomicDeriv f x w) (h' : hasCyclotomicDeriv b y z) :
    hasCyclotomicDeriv (fun σ => f σ • b σ) (x • y) (w • y + x • z) := by
  have hb := tendsto_of_hasCyclotomicDeriv h'
  obtain ⟨⟨L, hL, hx⟩, hl⟩ := h
  obtain ⟨⟨L', hL', hx'⟩, hl'⟩ := h'
  refine ⟨⟨L ⊓ L', hL.inter hL', fun σ hσ h1 => by beta_reduce; rw [hx σ hσ.1 h1, hx' σ hσ.2 h1]⟩,
    ((hl.smul hb).add (hl'.const_smul x)).congr fun σ => ?_⟩
  rw [smul_assoc, smul_comm x, ← smul_add, sub_smul, smul_sub x, sub_add_sub_cancel]

theorem hasCyclotomicDeriv_cyclotomic_zpow (w : ℤ) : hasCyclotomicDeriv (fun σ : padicInertiaSubgroup p => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w) 1 (w : ℂ_[p]) :=
  ⟨⟨⊤, isOpen_univ, fun σ _ h1 => by simp only [h1, map_one, one_zpow]⟩,
    tendsto_iff_norm_sub_tendsto_zero.2 (AbsoluteGrothendieck.OpenSubgroupModule.Sen.tendsto_slope_cyclotomic_zpow w)⟩

theorem hasCyclotomicDeriv_inv {a : padicInertiaSubgroup p → ℂ_[p]} {x w : ℂ_[p]} (hx : x ≠ 0) (h : hasCyclotomicDeriv a x w) :
    hasCyclotomicDeriv (fun σ => (a σ)⁻¹) x⁻¹ (-w * x⁻¹ * x⁻¹) := by
  have ha := tendsto_of_hasCyclotomicDeriv h
  obtain ⟨⟨L, hL, hf⟩, hl⟩ := h
  refine ⟨⟨L, hL, fun σ hσ h1 => by beta_reduce; rw [hf σ hσ h1]⟩, ((hl.neg.mul (ha.inv₀ hx)).mul_const x⁻¹).congr' ?_⟩
  filter_upwards [ha.eventually_ne hx] with σ hσ
  simp only [smul_eq_mul]
  field_simp
  ring

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
