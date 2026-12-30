import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.ProjectorKernelDimension.FreeBasis

namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {V : Type} [Group V] [TopologicalSpace V] {g m : ℕ} {α β : Fin g → V}
  {x : Fin (m + 1) → V} {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}

theorem bs_ab_eq_basis (i : Fin (g * 2)) : (bs α β x (ab m i) : V) = (surfaceBasisTop (gn α β) i : V) := by
  show ((Fin.append _ _ (Fin.castAdd m i) : (⊤ : Subgroup V)) : V) = _
  rw [Fin.append_left]

theorem bs_cu_eq_castSucc (c : Fin m) : (bs α β x (cu g c) : V) = x c.castSucc := by
  show ((Fin.append _ _ (Fin.natAdd (g * 2) c) : (⊤ : Subgroup V)) : V) = _
  rw [Fin.append_right]

theorem map_ab_inj : Function.Injective (List.map (ab (g := g) m)) :=
  List.map_injective_iff.2 (Fin.castAdd_injective _ _)

theorem isMagnusSeries_magnusCoordHandleWords (hμ : IsMagnusSeries₂ p (bs α β x) μ) : isMagnusSeries p (gn α β) (magnusCoordHandleWords p μ) := by
  refine ⟨fun w => hμ.1 _, fun v => hμ.2.1 v, fun u v => ?_, fun i => ?_⟩
  · funext w
    simp only [magnusCoordHandleWords, hμ.2.2.1, wordSeriesMul, List.length_map, List.map_take, List.map_drop]
  · funext w
    simp only [magnusCoordHandleWords]
    rw [← bs_ab_eq_basis (x := x), hμ.2.2.2 (ab m i)]
    simp only [wordSeriesOnePlusX]
    have e1 : (w.map (ab m) = []) ↔ w = [] := List.map_eq_nil_iff
    have e2 : (w.map (ab m) = [ab m i]) ↔ w = [i] := by
      rw [show [ab m i] = [i].map (ab m) from rfl]
      exact (map_ab_inj).eq_iff
    simp only [e1, e2]

theorem reducedMagnus_cusp (hμ : IsMagnusSeries₂ p (bs α β x) μ) (c : Fin m) : magnusCoordHandleWords p μ (x c.castSucc) = wordSeriesOne := by
  funext w
  simp only [magnusCoordHandleWords]
  rw [← bs_cu_eq_castSucc (α := α) (β := β) (x := x) c, hμ.2.2.2 (cu g c)]
  simp only [wordSeriesOnePlusX, wordSeriesOne, List.map_eq_nil_iff]
  have : w.map (ab m) ≠ [cu g c] := by
    intro h
    rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at h
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      have := congrArg Fin.val h
      simp at this
      omega
    · simp at h
  simp [this]

theorem reducedMagnus_one (hμ : IsMagnusSeries₂ p (bs α β x) μ) : magnusCoordHandleWords p μ 1 = wordSeriesOne := by
  refine wordSeriesMul_left_cancel ((isMagnusSeries_magnusCoordHandleWords hμ).2.1 1) ?_
  rw [← (isMagnusSeries_magnusCoordHandleWords hμ).2.2.1, mul_one, wordSeriesMul_one]

theorem magnusCoordHandleWords_list_prod_eq_one (hμ : IsMagnusSeries₂ p (bs α β x) μ) :
    ∀ l : List V, (∀ v ∈ l, magnusCoordHandleWords p μ v = wordSeriesOne) → magnusCoordHandleWords p μ l.prod = wordSeriesOne
  | [], _ => by rw [List.prod_nil]; exact reducedMagnus_one hμ
  | v :: l, h => by
    rw [List.prod_cons, (isMagnusSeries_magnusCoordHandleWords hμ).2.2.1, h v List.mem_cons_self,
      magnusCoordHandleWords_list_prod_eq_one hμ l fun u hu => h u (List.mem_cons_of_mem _ hu), wordSeriesOne_mul]

end

variable (p) in
def einv {V : Type} [Group V] (e : Multiplicative ℤ_[p] →* V) : Multiplicative ℤ_[p] →* V :=
  e.comp invMonoidHom

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  {ρ : H0 →* MulAut V} {g m : ℕ} {α β : Fin g → V} {x : Fin (m + 1) → V}
  {e : Multiplicative ℤ_[p] →* V} {μ : V → List (Fin (g * 2 + m)) → ℤ_[p]}

theorem reducedMagnus_cusp_padic_power (hμ : IsMagnusSeries₂ p (bs α β x) μ) (c : Fin m) (ec : Multiplicative ℤ_[p] →* V)
    (hc : Continuous ec) (h1 : ec (Multiplicative.ofAdd 1) = x c.castSucc) (z : ℤ_[p]) :
    magnusCoordHandleWords p μ (ec (Multiplicative.ofAdd z)) = wordSeriesOne := by
  funext w
  have hF : Continuous fun z : ℤ_[p] => magnusCoordHandleWords p μ (ec (Multiplicative.ofAdd z)) w :=
    (hμ.1 _).comp (hc.comp continuous_ofAdd)
  have hG : Continuous fun _ : ℤ_[p] => (wordSeriesOne w : ℤ_[p]) := continuous_const
  have hpow : ∀ n : ℕ, magnusCoordHandleWords p μ (x c.castSucc ^ n) = wordSeriesOne := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact reducedMagnus_one hμ
    | succ n ih => rw [pow_succ, (isMagnusSeries_magnusCoordHandleWords hμ).2.2.1, ih, reducedMagnus_cusp hμ, wordSeriesOne_mul]
  have h := PadicInt.denseRange_natCast.equalizer hF hG (funext fun n => by
    simp only [Function.comp_apply]
    have e0 : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [e0, map_pow, h1, hpow n])
  exact congrFun h z

theorem magnusCoordHandleWords_act_cusp (hH : MarkedGroupHypotheses p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) (σ : H0) (c : Fin m) :
    magnusCoordHandleWords p μ (ρ σ (x c.castSucc)) = wordSeriesOne := by
  obtain ⟨ec, hec, hec1, hecρ⟩ := hH.2.2.2.2.2.1 c.castSucc
  obtain ⟨t, ht⟩ := hecρ σ
  have hM := isMagnusSeries_magnusCoordHandleWords hμ
  rw [ht, hM.2.2.1, hM.2.2.1, reducedMagnus_cusp_padic_power hμ c ec hec hec1, wordSeriesMul_one, ← hM.2.2.1, mul_inv_cancel]
  exact reducedMagnus_one hμ

theorem magnusCoordHandleWords_inv_last_cusp (hH : MarkedGroupHypotheses p H0 V ρ α β x e) (hμ : IsMagnusSeries₂ p (bs α β x) μ) :
    magnusCoordHandleWords p μ (x (Fin.last m))⁻¹ = magnusCoordHandleWords p μ (w21_x (gn α β)) := by
  have hr : rel α β x = 1 := hH.2.2.2.1.2.2.1
  rw [AbsoluteGrothendieck.MagnusFoxCusps.ExistsTypeProjector.last_cusp_eq_inv_of_relator_eq_one α β x hr, inv_inv, (isMagnusSeries_magnusCoordHandleWords hμ).2.2.1,
    magnusCoordHandleWords_list_prod_eq_one hμ (List.ofFn fun c : Fin m => x c.castSucc) (fun v hv => by
      obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hv
      exact reducedMagnus_cusp hμ c), wordSeriesMul_one]
  congr 2
  simp [gn, List.ofFn_eq_map]

theorem einv_cont (hH : MarkedGroupHypotheses p H0 V ρ α β x e) : Continuous (einv p e) :=
  hH.2.2.2.2.2.2.1.comp continuous_inv

theorem einv_ofAdd_one_eq_last_inv (hH : MarkedGroupHypotheses p H0 V ρ α β x e) :
    einv p e (Multiplicative.ofAdd 1) = (x (Fin.last m))⁻¹ := by
  simp only [einv, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, map_inv]
  rw [hH.2.2.2.2.2.2.2.1]

theorem map_last_inv_eq_einv_chi (hH : MarkedGroupHypotheses p H0 V ρ α β x e) (σ : H0) :
    ρ σ (x (Fin.last m))⁻¹ = einv p e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  simp only [einv, MonoidHom.coe_comp, Function.comp_apply, invMonoidHom_apply, map_inv]
  rw [hH.2.2.2.2.2.2.2.2.1 σ]

end

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
