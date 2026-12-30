import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Obstruction.ConjugatedTestFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
theorem obstructionMeasureOnOrbits_of_noInvariantFunctional : CocyclePairingFunctionsMeasures → X0 → CocycleZeroOnStabilisersBounds → NoInvariantFunctional → CentralisersProcyclicMalnormal → HyperbolicSurfaceCuspLemma → SurfaceGroupBasicProperties → ObstructionMeasureOnOrbits := by
  intro hP hX hG hC hZ hU hK p _ g n F _ _ _ S j h
  obtain ⟨ν, h1, h2⟩ := hP p g n F S j h
  choose a ξ hξ using exists_isConjCocycle_coordinateOffSubgroup_eq_pow (j := j) hX S h
  have cob : ∀ k z z' o, IsParabolicMeasureCocycle S o → IsParabolicFunctionCocycle S z → IsParabolicFunctionCocycle S z' → (∀ (x : F) t, MulAut.conj x ∘ t = t → z (x, t) = z' (x, t)) → ν k z o = ν k z' o := by
    intro k z z' o ho hz hz' e
    have c : isConjCocycle (z - z') := fun x y t => by simp only [Pi.sub_apply, hz.2.1, hz'.2.1]; ring
    obtain ⟨η, l, hη⟩ := exists_coboundary_of_zero_on_stabilisers hG (ContinuousMonoidHom.id F) (hz.1.sub hz'.1) c fun x t f => sub_eq_zero.2 (e x t f)
    have w : IsParabolicFunctionCocycle S (z - z') := ⟨hz.1.sub hz'.1, c, fun i => ⟨η, l, hη _⟩⟩
    have := ((h1 k z' hz').2 o ho).1 _ w
    rw [add_sub_cancel, ((h1 k _ w).2 o ho).2.2.1 η l hη, add_zero] at this
    exact this
  refine ⟨fun U o k φ => ν k (fun y => φ y.2 * PadicInt.toZModPow k (ξ U y)) o, fun U hO hN => ?_, fun o ho hk H => ?_⟩
  · obtain ⟨c, co, hv⟩ := hξ U hO hN
    have Z := fun k (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) hφ => Zp_mul_toZModPow_of_isConjCocycle hG hZ hU hK S h (U := U) φ.2 hφ c co
    refine ⟨fun o ho hk => ⟨fun k φ ψ hφ hψ => ?_, fun k k' θ φ ψ hφ e => ?_⟩, fun k φ hφ => ⟨(h1 k _ (Z k φ hφ)).1, ?_⟩⟩
    · refine Eq.trans ?_ (((h1 k _ (Z k φ hφ)).2 o ⟨ho.1, hk⟩).1 _ (Z k ψ hψ))
      exact congrArg (ν k · o) (funext fun y => add_mul _ _ _)
    · refine Eq.trans ?_ (((h1 k _ (Z k φ hφ)).2 o ⟨ho.1, hk⟩).2.1 k' θ)
      exact congrArg (ν k' · o) (funext fun y => by rw [e]; exact (addMonoidHom_zmod_mul_toZModPow θ _ _).symm)
    intro σ u o o' ψ cσ eσ hσ ho hk hv' e
    have hs : ∀ x, σ x ∈ U ↔ x ∈ U := fun x => by
      conv_lhs => rw [← hσ]
      exact Subgroup.mem_map_iff_mem (f := σ.toMonoidHom) σ.injective
    have sc : ∀ (x : F) (t : Fin (j + 1) → F), σ ∘ MulAut.conj x ∘ t = MulAut.conj (σ x) ∘ σ ∘ t := fun x t => by ext; simp
    have ct : Continuous fun t : Fin (j + 1) → F => σ ∘ t := continuous_pi fun b => cσ.comp (continuous_apply b)
    have c' : Continuous fun y : F × (Fin (j + 1) → F) => ξ U (σ y.1, σ ∘ y.2) := c.comp ((cσ.comp continuous_fst).prodMk (ct.comp continuous_snd))
    have co' : isConjCocycle fun y : F × (Fin (j + 1) → F) => ξ U (σ y.1, σ ∘ y.2) := fun x y t => by simp only [map_mul, sc]; exact co _ _ _
    have ok : IsInvariantVanishingOn (fun x : F => (MulAut.conj x ∘ ·)) (SubgroupOrCuspTuples S U _) fun t => φ (σ ∘ t) :=
      ⟨fun x t => by simp only [sc]; exact hφ.1 _ _, fun t ht => hφ.2 _ (comp_mem_Zu S cσ eσ hs ht)⟩
    have z1 := Zp_mul_toZModPow_of_isConjCocycle hG hZ hU hK S h (φ.2.comp_continuous ct) ok c' co'
    have z2 := Zp_mul_toZModPow_of_isConjCocycle hG hZ hU hK S h (φ.2.comp_continuous ct) ok c co
    refine (((h1 k _ (Z k φ hφ)).2 o ⟨ho.1, hk⟩).2.2.2.2.2 σ u o' cσ eσ hv').trans ?_
    refine (congrArg (_ * ·) (cob k _ _ o ⟨ho.1, hk⟩ z1 z2 fun x t f => ?_)).trans ?_
    · by_cases ht : ∀ b, t b ∈ U
      · have : φ (σ ∘ t) = 0 := ok.2 t (Or.inl ht)
        exact (mul_eq_zero_of_left this _).trans (mul_eq_zero_of_left this _).symm
      · refine congrArg (fun r => _ * PadicInt.toZModPow k r) (isConjCocycle_eq_on_stabiliser_of_eq_coordinate hZ S h c' c co' co (a := failingIndex fun b => t b ∈ U)
          (fun f => coordinateOffSubgroup_notMem U ht (by unfold coordinateOffSubgroup; rw [f]; exact U.one_mem)) ?_ f)
        refine Eq.trans ?_ (hv t ht).symm
        have := hv (σ ∘ t) fun f => ht fun b => (hs _).1 (f b)
        rw [coordinateOffSubgroup_comp U _ hs] at this
        exact this
    · refine (((h1 k _ z2).2 o ⟨ho.1, hk⟩).2.1 k (AddMonoidHom.mulLeft _)).symm.trans ?_
      exact congrArg (ν k · o) (funext fun y => by rw [e]; exact (mul_assoc _ _ _).symm)
  have zk : IsParabolicMeasureCocycle S o := ⟨ho.1, hk⟩
  refine isMeasureCoboundary_of_exists_measure (h2 o zk fun k z hz => ?_)
  have e1 : ∀ y : F, MulAut.conj y ∘ (1 : Fin (j + 1) → F) = 1 := fun y => by ext; simp
  have z0 : IsParabolicFunctionCocycle S fun y : F × (Fin (j + 1) → F) => -z (y.1, 1) := by
    refine ⟨(hz.1.comp_continuous (continuous_fst.prodMk continuous_const)).neg, fun x y t => by simp only [hz.2.1, e1, neg_add],
      fun i => ⟨0, IsLocallyConstant.zero, fun t => ?_⟩⟩
    obtain ⟨η, -, hη⟩ := hz.2.2 i
    simp [hη, e1]
  have z1 : IsParabolicFunctionCocycle S (z + fun y : F × (Fin (j + 1) → F) => -z (y.1, 1)) := by
    refine ⟨hz.1.add z0.1, fun x y t => by simp only [Pi.add_apply, hz.2.1, e1]; ring, fun i => ?_⟩
    obtain ⟨η, l, hη⟩ := hz.2.2 i
    exact ⟨η, l, fun t => by simp [hη, e1]⟩
  have n1 := ((h1 k z hz).2 o zk).1 _ z0
  rw [((h1 k _ z0).2 o zk).2.2.2.1 (fun _ _ => rfl) ho.2, add_zero] at n1
  obtain ⟨V, hV⟩ := exists_openSubgroup_apply_eq_apply_one hz.1
  obtain ⟨U, le, hO, hN, H⟩ := H V
  obtain ⟨c, co, hv⟩ := hξ U hO hN
  let ε : ℤ_[p] → LocallyConstant (Fin (j + 1) → F) ℤ_[p] := fun b => ⟨fun t => b * indicatorComplSubgroupPower U _ t, (isLocallyConstant_indicatorComplSubgroupPower hO _).comp (b * ·)⟩
  have εi : ∀ b (x : F) t, ε b (MulAut.conj x ∘ t) = ε b t := fun b x t => congrArg (b * ·) (indicatorComplSubgroupPower_comp U _ _ (conj_mem_iff_of_normal hN x) t)
  have εe : ∀ b k t, PadicInt.toZModPow k (ε b t) = PadicInt.toZModPow k b * indicatorComplSubgroupPower U _ t := fun b k t => by
    change PadicInt.toZModPow k (b * indicatorComplSubgroupPower U _ t) = _
    unfold indicatorComplSubgroupPower
    split_ifs <;> simp
  have cut : ∀ b k z, IsParabolicFunctionCocycle S z → ν k z (obC (ε b) o) = ν k (fun y => PadicInt.toZModPow k (ε b y.2) * z y) o := fun b k z hz =>
    ((h1 k z hz).2 o zk).2.2.2.2.1 (fun t => PadicInt.toZModPow k (ε b t)) _ ((ε b).2.comp _) (fun x t => by rw [εi])
      fun x φ ψ e => congrArg (o x k) (LocallyConstant.ext fun t => (e t).symm)
  obtain ⟨m, hm, hb⟩ := h2 _ (isParabolicMeasureCocycle_cutoff S (ε ((p : ℤ_[p]) ^ a U)) (εi _) zk) fun k z hz => by
    obtain ⟨φ, hφ, e⟩ := exists_cocycle_eq_mul_on_fixed_tuples hZ S h hO hN c co hv hz
    rw [cut _ _ _ hz, ← H k φ hφ]
    exact cob k _ _ o zk (isParabolicFunctionCocycle_invariant_mul S hz (e := fun t => PadicInt.toZModPow k (ε _ t)) ((ε _).2.comp _) fun x t => by rw [εi])
      (Zp_mul_toZModPow_of_isConjCocycle hG hZ hU hK S h φ.2 hφ c co) fun x t f => by rw [← e x t f, εe]
  obtain ⟨l, x, ψ, hc, hν⟩ := (h1 k _ z1).1
  have := sum_measureCocycle_eq_zero_of_cycle hC S h (a U) (isParabolicMeasureCocycle_cutoff S (ε 1) (εi _) zk).1.1 hm (fun y k φ χ e => by
    rw [← hb y k φ (conjTestFunction y φ) fun t => by rw [map_one, one_mul]; rfl]
    refine congrArg (o y k) (LocallyConstant.ext fun t => ?_)
    change PadicInt.toZModPow k (ε _ t) * χ t = PadicInt.toZModPow k (ε _ t) * φ t
    rw [εe, εe, e]
    simp only [map_one, map_pow, map_natCast, Nat.cast_pow]
    ring) x ψ hc
  rw [← hν, cut _ _ _ z1] at this
  rw [← n1, ← this]
  refine congrArg (ν k · o) (funext fun y => ?_)
  rw [εe, map_one, one_mul]
  unfold indicatorComplSubgroupPower
  split_ifs with f
  · rw [zero_mul]
    exact add_neg_eq_zero.2 (hV y.1 y.2 fun b => le (f b))
  · rw [one_mul]
end ProPGrothendieck.CuspidalExtension
