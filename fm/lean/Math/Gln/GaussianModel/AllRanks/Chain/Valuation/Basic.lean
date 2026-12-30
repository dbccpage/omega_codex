import Gln.GaussianModel.AllRanks.Chain.Defs

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j j' : ℕ} {c c' : Chain n} {s t : ℝ} {x : Fin n → 𝔸}

structure Same (c c' : Chain n) : Prop where
  G : c.G = c'.G

namespace Same

variable (h : Same c c')
include h

protected theorem symm : Same c' c := ⟨h.G.symm⟩
protected theorem anomaly : c.anomaly = c'.anomaly := funext fun _ => DFunLike.congr_fun h.G _
protected theorem z : c.z = c'.z := by simp only [Chain.z, h.anomaly]
protected theorem zp : c.zp = c'.zp := by ext; simp only [Chain.zp, h.anomaly]
protected theorem mirror : Same c.mirror c'.mirror := ⟨by ext; simp only [mirror_G, h.G]⟩
protected theorem smul (g : GL (Fin n) 𝔸) : Same (g • c) (g • c') := ⟨by ext; simp only [smul_G, h.G]⟩

end Same

variable (c) (M : ℕ) [NeZero M]

theorem mem_stab_iff_upto : x ∈ c.fwd.stab s ↔ ∀ φ, c.upto s (Test.translate x φ - φ) = c.G (Test.translate x φ - φ) := by
  refine ⟨fun m φ => c.mem_stab_iff.1 m φ s le_rfl, fun h a b l => ?_⟩
  obtain g | g := le_total b a
  · simp [c.fwd.eq_zero g]
  refine (c.isTransform a b).map_add_iff_support.2 fun ξ m => ?_
  obtain ⟨β, B⟩ := exists_bump_at (u := ξ) univ_mem
  obtain ⟨ψ, e⟩ : ∃ ψ, ψ = Test.translate (-x) (Test.mirror β) - Test.mirror β := ⟨_, rfl⟩
  have F (η) : Test.mirror (Test.translate x ψ - ψ) η = (1 - (psi (η ⬝ᵥ x) : ℂ).re) * (β η + β (-η)) := by
    have k : Test.translate x (Test.translate (-x) (Test.mirror β)) = Test.mirror β := by ext; simp
    have := mirror_translate_add (Test.mirror β) x η
    simp only [e, map_sub, k, Test.sub_apply, Test.mirror_mirror] at this ⊢; linarith
  have z := integral_translate_sub x ψ
  have k := h ψ
  generalize Test.translate x ψ - ψ = χ at F z k
  have p (η) : 0 ≤ Test.mirror χ η :=
    F η ▸ mul_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans (Circle.norm_coe _).le)) (add_nonneg (B.1 _) (B.1 _))
  have mono : Monotone (c.upto · χ) := fun _ _ => c.green_nonneg fun η _ => p η
  have i : ∫ η, Test.mirror χ η ∂c.mirror.fwd.green (-b) (-a) = 0 := by
    rw [(c.isTransform a b).eq', ← c.upto_sub g, sub_eq_zero]
    exact (((mono.ge_of_tendsto (c.tendsto_upto_atTop z) b).trans k.ge).trans (mono l)).antisymm (mono g)
  have o : Test.mirror χ ξ = 0 := Measure.support_subset_of_isClosed (isClosed_eq (Test.continuous _) continuous_const)
    ((integral_eq_zero_iff_of_nonneg p (c.mirror.fwd.integrable ..)).1 i) m
  rw [F, B.3 rfl, mul_eq_zero_iff_right (by linarith [B.1 (-ξ)]), sub_eq_zero] at o
  refine Circle.ext (Complex.ext o.symm ?_)
  simpa [Complex.normSq_apply, ← o] using Circle.normSq_coe (psi (ξ ⬝ᵥ x))

theorem mem_core_iff_tailPart_translate : x ∈ c.core ↔ ∀ φ, c.late (Test.translate x φ) = c.late φ := by
  refine ⟨c.tailPart_translate_of_mem_core, fun h => ?_⟩
  obtain ⟨-, k, -⟩ | ⟨e, -, k, z⟩ := c.atomic_cases <;> rw [k]
  · trivial
  exact c.mem_stab_iff_upto.2 fun φ => (sub_eq_zero.1 (by rw [← z _ (integral_translate_sub x φ), map_sub, h, sub_self])).symm

theorem mem_group_iff_before (h : t ∈ c.times M) :
    x ∈ c.group M t ↔ ∀ φ, c.before M t (Test.translate x φ - φ) = c.G (Test.translate x φ - φ) := by
  simp only [c.group_of_mem h, c.mem_stab_iff_upto, c.before_eq_upto M h]

theorem mem_times_iff_measure : t ∈ c.times M ↔ c.measure M t ≠ 0 :=
  ⟨fun h z => by simpa [z] using c.measure_zeroAtom M h, not_imp_comm.1 (c.measure_of_notMem M)⟩

theorem SmoothedBallAction.flow_congr {b : BlurredBall n j} {b' : BlurredBall n j'} (e : b.measure = b'.measure) (a) : (b.flow a).measure = (b'.flow a).measure := by
  obtain ⟨q, k⟩ := SmoothedBallAction.exists_atom_eq e
  choose f F P Q using k
  have B : f.Bijective := ⟨fun t t' e => b.injective_fin (by rw [← F, e, F]), fun t' =>
    ((SmoothedBallAction.exists_atom_eq e.symm).2 t').imp fun t k => b'.injective_fin ((F t).trans k.1)⟩
  ext A m
  rw [SmoothedBallAction.measure_apply _ m, SmoothedBallAction.measure_apply _ m, ← (Equiv.ofBijective f B).tsum_eq]
  refine tsum_congr fun t => ?_
  rw [SmoothedBallAction.quad_flow, SmoothedBallAction.quad_flow, SmoothedBallAction.gauss_flow, SmoothedBallAction.gauss_flow, q, Equiv.ofBijective_apply, Q]
  congr! 6 with v
  exacts [congrArg (· + v) (P t).symm, (F t).symm]

end Grand.Chain
