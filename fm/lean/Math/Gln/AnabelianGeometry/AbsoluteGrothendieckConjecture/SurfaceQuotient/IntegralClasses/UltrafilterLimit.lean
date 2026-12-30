import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.CosetFunctions

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open Filter Topology

def lm_lim (u : ℕ → ℤ_[p]) : ℤ_[p] := (Ultrafilter.map u (hyperfilter ℕ)).lim

theorem lm_lim_t (u : ℕ → ℤ_[p]) : Tendsto u (hyperfilter ℕ) (𝓝 (lm_lim p u)) :=
  (Ultrafilter.map u (hyperfilter ℕ)).le_nhds_lim

theorem lm_ev (u : ℕ → ℤ_[p]) (k : ℕ) :
    ∀ᶠ n in hyperfilter ℕ, PadicInt.toZModPow k (u n) = PadicInt.toZModPow k (lm_lim p u) := by
  have h := ((LatticeCellBound.toZMod_cont (p := p) k).tendsto _).comp (lm_lim_t p u)
  rw [nhds_discrete, tendsto_pure] at h
  exact h

theorem lm_ge (k : ℕ) : ∀ᶠ n in hyperfilter ℕ, k ≤ n :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop k)

theorem lm_cont {X : Type} [TopologicalSpace X] (f : X → ℤ_[p])
    (h : ∀ k : ℕ, IsLocallyConstant fun y : X => PadicInt.toZModPow k (f y)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun a => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (h k) a] with y hy
  refine lt_of_le_of_lt ?_ hk
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    hy, sub_self]

def ultrafilterLimitLinearForm {E : Type} [AddCommGroup E] [Module ℤ_[p] E] (L : ℕ → E →ₗ[ℤ_[p]] ℤ_[p]) : E →ₗ[ℤ_[p]] ℤ_[p] where
  toFun f := lm_lim p fun n => L n f
  map_add' f f' := tendsto_nhds_unique (lm_lim_t p _) (by
    simpa only [map_add] using (lm_lim_t p fun n => L n f).add (lm_lim_t p fun n => L n f'))
  map_smul' a f := tendsto_nhds_unique (lm_lim_t p _) (by
    simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (lm_lim_t p fun n => L n f).const_mul a)

theorem exists_ultrafilter_limit_crossedHom {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]
    (hP : ProP p Φ) {d : ℕ} {x : Fin d → (⊤ : Subgroup Φ)} (hF : FreeSys p ⊤ d x) (V : Subgroup Φ) [V.Normal]
    (hV : IsOpen (V : Set Φ)) (C : ∀ n : ℕ, Φ → lm_M p V n)
    (hC : ∀ᶠ n in hyperfilter ℕ, IsLocallyConstant (C n) ∧ ∀ y z : Φ, C n (y * z) = C n y + y • C n z) :
    ∃ Cl : Φ → Φ → ℤ_[p], isContinuousCrossedHomToFun p Cl ∧ (∀ z q : Φ, ∀ v ∈ V, Cl z (q * v) = Cl z q) ∧
      ∀ (k : ℕ) (z q : Φ), ∀ᶠ n in hyperfilter ℕ,
        PadicInt.toZModPow k (Cl z q) = ZMod.cast (C n z (q : Φ ⧸ V)) := by
  have : Finite (Φ ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let Cl : Φ → Φ ⧸ V → ℤ_[p] := fun z t => lm_lim p fun n => ((C n z t).val : ℤ_[p])
  have h0 : ∀ (k : ℕ) (z : Φ) (t : Φ ⧸ V), ∀ᶠ n in hyperfilter ℕ,
      PadicInt.toZModPow k (Cl z t) = ZMod.cast (C n z t) := fun k z t => by
    filter_upwards [lm_ev p (fun n => ((C n z t).val : ℤ_[p])) k] with n hn
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    rw [← hn, map_natCast, ZMod.natCast_val]
  have key : ∀ k : ℕ, ∃ D : Φ → lm_M p V k, IsLocallyConstant D ∧ (∀ y z : Φ, D (y * z) = D y + y • D z) ∧
      ∀ (z : Φ) (t : Φ ⧸ V), PadicInt.toZModPow k (Cl z t) = D z t := fun k => by
    have := lm_M_fin p V k
    let D : ∀ n : ℕ, Φ → lm_M p V k := fun n z t => ZMod.cast (C n z t)
    have hB : ∀ᶠ n in hyperfilter ℕ, IsLocallyConstant (D n) ∧ (∀ y z : Φ, D n (y * z) = D n y + y • D n z) ∧
        ∀ (j : Fin d) (t : Φ ⧸ V), PadicInt.toZModPow k (Cl (x j) t) = D n (x j) t := by
      filter_upwards [hC, lm_ge k, eventually_all.2 fun j : Fin d => eventually_all.2 (h0 k (x j))]
        with n h1 h2 h3
      refine ⟨h1.1.comp (fun (f : lm_M p V n) => (fun t => ZMod.cast (f t) : lm_M p V k)), fun y z => ?_, h3⟩
      funext t
      show (ZMod.cast (C n (y * z) t) : ZMod (p ^ k)) = ZMod.cast (C n y t) + ZMod.cast (C n z (y⁻¹ • t))
      rw [h1.2, ← ZMod.cast_add (pow_dvd_pow p h2)]
      rfl
    obtain ⟨n, h1, h2, h3⟩ := hB.exists
    refine ⟨D n, h1, h2, fun z t => ?_⟩
    obtain ⟨m, ⟨g1, g2, g3⟩, g4⟩ := (hB.and (h0 k z t)).exists
    rw [crossedHom_unique_of_free p hP hF ⟨k, lm_M_kill p V k⟩ (lm_M_open p V hV k) (D n) (D m) h1 h2 g1 g2
      fun j => funext fun t => (h3 j t).symm.trans (g3 j t)]
    exact g4
  refine ⟨fun z q => Cl z q, ⟨fun q => lm_cont p _ fun k => ?_, fun y z q => ?_⟩, fun z q v hv => ?_,
    fun k z q => h0 k z q⟩
  · obtain ⟨D, h1, -, h3⟩ := key k
    simp only [h3]
    exact h1.comp fun f => f q
  · refine PadicInt.ext_of_toZModPow.1 fun k => ?_
    obtain ⟨D, -, h2, h3⟩ := key k
    rw [map_add, h3, h3, h3, h2]
    rfl
  · show Cl z _ = Cl z _
    rw [QuotientGroup.mk_mul_of_mem q hv]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
