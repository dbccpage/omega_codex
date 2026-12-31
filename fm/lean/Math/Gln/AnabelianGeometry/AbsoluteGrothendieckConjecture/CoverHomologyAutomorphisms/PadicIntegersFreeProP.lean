import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.PadicPowers

namespace AbsoluteGrothendieck.CrossedHomProP.Inst
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem toZModPow_eq_zero_iff_norm_le₃ {x : ℤ_[p]} {k : ℕ} :
    PadicInt.toZModPow k x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem proP_multiplicative_padicInt₂ : ProP p (Multiplicative ℤ_[p]) := by
  intro N hNo hNn
  have hS : IsOpen (Multiplicative.ofAdd ⁻¹' (N : Set (Multiplicative ℤ_[p])) : Set ℤ_[p]) :=
    hNo.preimage continuous_ofAdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS 0 (by
    show Multiplicative.ofAdd (0 : ℤ_[p]) ∈ N
    rw [ofAdd_zero]; exact N.one_mem)
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let f : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
    AddMonoidHom.toMultiplicative (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toAddMonoidHom
  have hle : f.ker ≤ N := by
    intro y hy
    have h0 : Multiplicative.ofAdd (PadicInt.toZModPow k (Multiplicative.toAdd y)) = 1 :=
      MonoidHom.mem_ker.mp hy
    have h1 : PadicInt.toZModPow k (Multiplicative.toAdd y) = 0 := by simpa using h0
    rw [toZModPow_eq_zero_iff_norm_le₃] at h1
    have h2 : Multiplicative.toAdd y ∈ Metric.ball (0 : ℤ_[p]) ε := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt h1 hk
    exact hball h2
  have h3 : Nat.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
    rw [show Nat.card (Multiplicative (ZMod (p ^ k))) = Nat.card (ZMod (p ^ k)) from rfl,
      Nat.card_zmod]
  have hdvd : N.index ∣ p ^ k := by
    have h4 := Subgroup.index_dvd_of_le hle
    rw [Subgroup.index_ker] at h4
    have h5 := Subgroup.card_subgroup_dvd_card f.range
    rw [h3] at h5
    exact h4.trans h5
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hdvd
  exact ⟨j, hj⟩

theorem padicInt_continuous_hom_ext₃ {X : Type} [Group X] [TopologicalSpace X] [T2Space X]
    (f1 f2 : Multiplicative ℤ_[p] →* X) (h1 : Continuous f1) (h2 : Continuous f2)
    (h : f1 (Multiplicative.ofAdd 1) = f2 (Multiplicative.ofAdd 1)) (a : ℤ_[p]) :
    f1 (Multiplicative.ofAdd a) = f2 (Multiplicative.ofAdd a) := by
  have := (PadicInt.denseRange_natCast (p := p)).equalizer
    (g := fun a => f1 (Multiplicative.ofAdd a)) (h := fun a => f2 (Multiplicative.ofAdd a))
    (h1.comp continuous_ofAdd) (h2.comp continuous_ofAdd)
    (funext fun n => by
      have e1 : Multiplicative.ofAdd ((n : ℕ) : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
        rw [← ofAdd_nsmul, nsmul_one]
      simp only [Function.comp_apply, e1, map_pow, h])
  exact congrFun this a

theorem exists_padicInt_continuous_hom_apply_one {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (hP : ProP p P) (c : P) :
    ∃ e : Multiplicative ℤ_[p] →* P, Continuous e ∧ e (Multiplicative.ofAdd 1) = c := by
  obtain ⟨ψ, hψc, hψn⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_ext p hP c
  have hd := PadicInt.denseRange_intCast (p := p)
  have hadd : ∀ x y : ℤ_[p], ψ (x + y) = ψ x * ψ y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => ψ (x + y) = ψ x * ψ y) ?_ ?_ x y
    · exact isClosed_eq (hψc.comp (continuous_fst.add continuous_snd))
        ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
    · intro a b
      show ψ ((a : ℤ_[p]) + (b : ℤ_[p])) = ψ a * ψ b
      rw [← Int.cast_add, hψn, hψn, hψn, zpow_add]
  have h0 : ψ 0 = 1 := by simpa using hψn 0
  let e : Multiplicative ℤ_[p] →* P :=
    { toFun := fun u => ψ (Multiplicative.toAdd u)
      map_one' := by simp only [toAdd_one]; exact h0
      map_mul' := fun u v => by simp only [toAdd_mul]; exact hadd _ _ }
  refine ⟨e, hψc.comp continuous_toAdd, ?_⟩
  show ψ (Multiplicative.toAdd (Multiplicative.ofAdd 1)) = c
  rw [toAdd_ofAdd]
  simpa using hψn 1

theorem padicInt_freeSystem_one : FreeSys p (⊤ : Subgroup (Multiplicative ℤ_[p])) 1
    (fun _ => ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩) := by
  intro P _ _ hPp α
  letI : TopologicalSpace P := ⊥
  haveI : DiscreteTopology P := ⟨rfl⟩
  have hProp : ProP p P := fun N _ _ => hPp.index N
  obtain ⟨e, hec, he1⟩ := exists_padicInt_continuous_hom_apply_one p hProp (α 0)
  refine ⟨e.comp (⊤ : Subgroup (Multiplicative ℤ_[p])).subtype,
    ⟨(IsLocallyConstant.iff_continuous _).2 (hec.comp continuous_subtype_val), ?_⟩, ?_⟩
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact he1
  · rintro t ⟨ht, hta⟩
    let e' : Multiplicative ℤ_[p] →* P :=
      { toFun := fun x => t ⟨x, Subgroup.mem_top x⟩
        map_one' := t.map_one
        map_mul' := fun x y => t.map_mul ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩ }
    have hc' : Continuous e' := ht.continuous.comp (continuous_id.subtype_mk _)
    have h1 : e' (Multiplicative.ofAdd 1) = e (Multiplicative.ofAdd 1) := by
      rw [he1]; exact hta 0
    ext y
    have := padicInt_continuous_hom_ext₃ p e' e hc' hec h1 (Multiplicative.toAdd (y : Multiplicative ℤ_[p]))
    simp only [ofAdd_toAdd] at this
    exact this

theorem padicInt_freeProP : IsFreeProP p (⊤ : Subgroup (Multiplicative ℤ_[p])) := ⟨1, _, padicInt_freeSystem_one p⟩

end
end AbsoluteGrothendieck.CrossedHomProP.Inst
