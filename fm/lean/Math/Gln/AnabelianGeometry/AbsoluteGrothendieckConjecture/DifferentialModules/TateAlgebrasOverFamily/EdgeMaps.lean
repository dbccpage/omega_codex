import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebrasOverFamily.FaceDerivation

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
noncomputable section

variable {p : ℕ} {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  {μ0 : ℝ} {m k r : ℕ}

section
variable (S : Con p CC μ0 m k r)

def elementOfNormRadius (z : Ix m) (j : Fin (m + 1)) : CC := (exists_norm_eq_connection_radius S z.n z.a j).choose

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem norm_elementOfNormRadius (z : Ix m) (j : Fin (m + 1)) : ‖elementOfNormRadius S z j‖ = S.rad z.n z.a j :=
  (exists_norm_eq_connection_radius S z.n z.a j).choose_spec

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem ϱ_ne (z : Ix m) (j : Fin (m + 1)) : elementOfNormRadius S z j ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_elementOfNormRadius]; exact (connection_radius_pos_and_lt_one S _ _ j).1)

theorem levelMultiIndex_top_apply_self (z : Ix m) (i : Fin m) : (z.top i).a i = ⊤ := Function.update_self _ _ _
theorem levelMultiIndex_top_apply_of_ne (z : Ix m) {i j : Fin m} (h : j ≠ i) : (z.top i).a j = z.a j := Function.update_of_ne h _ _
theorem dead_top_succ (z : Ix m) (i : Fin m) : dead (z.top i).a i.succ := (dead_succ_iff _ _).2 (levelMultiIndex_top_apply_self z i)

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem over_succ_of_adj (z : Ix m) (i : Fin m) (z' : Ix m) (h : Adj i z z') :
    Over i.succ ‖elementOfNormRadius S z i.succ‖ (dead (z.top i).a) (S.rad (z.top i).n (z.top i).a) (dead z'.a)
      (S.rad z'.n z'.a) := by
  refine ⟨dead_top_succ z i, fun j => ?_, fun j => ?_, fun hd => ?_⟩
  · refine Fin.cases (fun _ => ?_) (fun j hj => ?_) j
    · exact iff_of_false (not_dead_index_zero _) (not_dead_index_zero _)
    · have hji : j ≠ i := fun e => hj (congrArg Fin.succ e)
      rw [dead_succ_iff, dead_succ_iff, levelMultiIndex_top_apply_of_ne z hji, h.2.1 j hji]
  · refine Fin.cases (fun _ => ?_) (fun j hj => ?_) j
    · rw [connection_radius_zero, connection_radius_zero, h.1]; rfl
    · have hji : j ≠ i := fun e => hj (e ▸ dead_top_succ z i)
      rw [rad_succ, rad_succ, levelMultiIndex_top_apply_of_ne z hji, h.2.1 j hji, h.1]; rfl
  · rw [dead_succ_iff] at hd
    rw [norm_elementOfNormRadius, rad_succ, rad_succ, h.1]
    exact S.ρ_mono _ (Nat.sub_le_sub_left (ENat.toNat_le_toNat h.2.2 hd) _)

omit [IsUltrametricDist CC] [CompleteSpace CC] in
theorem Cv_update_rad_top (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) {f : PS m CC} (hf : Cv (dead z.a) (S.rad z.n z.a) f) :
    Cv (fun j => dead (z.top i).a j ∧ j ≠ i.succ)
      (Function.update (S.rad (z.top i).n (z.top i).a) i.succ ‖elementOfNormRadius S z i.succ‖) f := by
  have ho := over_succ_of_adj S z i z (adj_refl i z)
  have h1 : ∀ j, (dead (z.top i).a j ∧ j ≠ i.succ) ↔ dead z.a j := fun j =>
    ⟨fun hj => (ho.2.1 j hj.2).2 hj.1, fun hj => by
      have hne : j ≠ i.succ := by
        rintro rfl
        exact hi ((dead_succ_iff _ _).1 hj)
      exact ⟨(ho.2.1 j hne).1 hj, hne⟩⟩
  rw [Cv_congr_pred h1]
  refine (Cv_congr_radius _ (fun j hj => ?_) f).1 hf
  by_cases e : j = i.succ
  · subst e; rw [Function.update_self, norm_elementOfNormRadius]
  · rw [Function.update_of_ne e]
    exact ho.2.2.1 j fun hd => hj ((ho.2.1 j e).2 hd)
end

variable {S : Con p CC μ0 m k r} (W : Tw0 S) (hP : TateAlgebraMapsExist CC m)

def tateEdgeMap (z : Ix m) (i : Fin m) (z' : Ix m) (h : Adj i z z') : T1 (W.fd (z.top i)).Ψ →+* (W.fd z').Ψ :=
  ((hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).1 (W.fd z').Ψ _ _ (W.pl z')
    (over_succ_of_adj S z i z' h)).1.choose

theorem isPhi_tateEdgeMap (z : Ix m) (i : Fin m) (z' : Ix m) (h : Adj i z z') :
    IsPhi (W.pl (z.top i)) (W.pl z') i.succ (elementOfNormRadius S z i.succ) (tateEdgeMap W hP z i z' h) :=
  ((hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).1 (W.fd z').Ψ _ _ (W.pl z')
    (over_succ_of_adj S z i z' h)).1.choose_spec

theorem φ_iso (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) :
    (∀ t, ‖tateEdgeMap W hP z i z (adj_refl i z) t‖ = nT t) ∧
    ∀ (y : (W.fd z).Ψ) (ε : ℝ), 0 < ε → ∃ a b : T1 (W.fd (z.top i)).Ψ,
    (∃ pa : MvPolynomial (Fin 1) (W.fd (z.top i)).Ψ, (a : MvPowerSeries (Fin 1) (W.fd (z.top i)).Ψ) = pa) ∧
    (∃ pb : MvPolynomial (Fin 1) (W.fd (z.top i)).Ψ, (b : MvPowerSeries (Fin 1) (W.fd (z.top i)).Ψ) = pb) ∧ b ≠ 0 ∧
    ‖y - tateEdgeMap W hP z i z (adj_refl i z) a / tateEdgeMap W hP z i z (adj_refl i z) b‖ < ε :=
  ((hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).1 (W.fd z).Ψ _ _ (W.pl z)
    (over_succ_of_adj S z i z (adj_refl i z))).2.2 _ (isPhi_tateEdgeMap W hP z i z _) (fun h => hi ((dead_succ_iff _ _).1 h))
    (norm_elementOfNormRadius S z i.succ).symm

theorem edgeMap_cT_algebraMap (z : Ix m) (i : Fin m) (z' : Ix m) (h : Adj i z z') (c : CC) :
    tateEdgeMap W hP z i z' h (cT _ (algebraMap CC _ c)) = algebraMap CC _ c := by
  have h1 := (isPhi_tateEdgeMap W hP z i z' h).2.1 _ (Cv_C₂ _ _ c)
  rwa [kill_C₂, FaceGaussPointField.ev_C, FaceGaussPointField.ev_C] at h1

theorem tateEdgeMap_top_eq_evalZero (z : Ix m) (i : Fin m) (h : Adj i z (z.top i)) : tateEdgeMap W hP z i (z.top i) h = z0 _ :=
  ((hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).1 (W.fd (z.top i)).Ψ _ _
    (W.pl (z.top i)) (over_succ_of_adj S z i _ h)).2.1 _ _ (isPhi_tateEdgeMap W hP z i _ h)
    ((hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).2.1 (dead_top_succ z i))

theorem exists_tateEdgeMap_eq_ev (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (f : PS m CC) (hf : Cv (dead z.a) (S.rad z.n z.a) f) :
    ∃ t, ∀ z' h, tateEdgeMap W hP z i z' h t = (W.pl z').ev (ik f) := by
  obtain ⟨t, ht⟩ := (hP (W.fd (z.top i)).Ψ _ _ (W.pl (z.top i)) i.succ _ (ϱ_ne S z i.succ)).2.2.1 f
    (dead_top_succ z i) (Cv_update_rad_top S z i hi hf)
  exact ⟨t, fun z' h => (ht (W.fd z').Ψ _ _ (W.pl z') _ (over_succ_of_adj S z i z' h) (isPhi_tateEdgeMap W hP z i z' h)).2⟩

theorem exists_tateEdgeMap_eq_derivation (hIn : OneVariableSeriesInclusion CC m) (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (t : T1 (W.fd (z.top i)).Ψ) :
    ∃ s, ∀ z' h, tateEdgeMap W hP z i z' h s = (W.fd z').D (tateEdgeMap W hP z i z' h t) := by
  obtain ⟨s, hs⟩ := exists_lift_D_of_generators (ι := {z' : Ix m // Adj i z z'}) (fun α => W.fd α.1)
    (fun α => tateEdgeMap W hP z i α.1 α.2) (fun α => (isPhi_tateEdgeMap W hP z i α.1 α.2).1) ⟨z, adj_refl i z⟩
    (φ_iso W hP z i hi).1 (fun a => ⟨cT _ ((W.fd (z.top i)).D a), fun α =>
      map_derivation_comm_of_bounded_kill W hIn (z.top i) α.1 ((tateEdgeMap W hP z i α.1 α.2).comp (cT _))
        (fun b => ((isPhi_tateEdgeMap W hP z i α.1 α.2).1 _).trans (nT_cT b).le) (over_succ_of_adj S z i α.1 α.2).2.2.1
        (isPhi_tateEdgeMap W hP z i α.1 α.2).2.1 a⟩) (by
      obtain ⟨H, hH⟩ := exists_tateEdgeMap_eq_ev W hP z i hi (inV i.succ (S.hh i.succ))
        (Cv_of_isRestricted _ (res_inV hIn _ _ (fun j => (connection_radius_pos_and_lt_one S _ _ j).1)
          (S.coeff_boundedOnClosedDisc _ _ (connection_radius_pos_and_lt_one S _ _ _).1 (connection_radius_pos_and_lt_one S _ _ _).2)))
      refine ⟨cT _ (algebraMap CC _ (elementOfNormRadius S z i.succ)⁻¹) * (H * cT _ ((W.pl (z.top i)).ev (ik S.s))⁻¹),
        fun α => ?_⟩
      have h1 := (isPhi_tateEdgeMap W hP z i α.1 α.2).2.1 _ (Cv_rad_s S hIn _ _ _)
      rw [kill_s S hIn] at h1
      have h2 := map_inv₀ ((tateEdgeMap W hP z i α.1 α.2).comp (cT _)) ((W.pl (z.top i)).ev (ik S.s))
      rw [RingHom.comp_apply, RingHom.comp_apply, h1] at h2
      rw [map_mul, map_mul, edgeMap_cT_algebraMap, hH, h2, (isPhi_tateEdgeMap W hP z i α.1 α.2).2.2 _ Y_coe, Derivation.map_smul,
        ev_D W hIn α.1 (Cv_of_isRestricted _ (isRestricted_mvPowerSeries_X _ _)), faceVectorFieldApply_X, Algebra.smul_def, div_eq_mul_inv]) t
  exact ⟨s, fun z' h => hs ⟨z', h⟩⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
