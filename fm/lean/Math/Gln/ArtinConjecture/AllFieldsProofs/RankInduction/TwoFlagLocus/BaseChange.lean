import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.ClosedConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.RegularityReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.W
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

def LocalToLocusCoordHom : Ser O (LocusLocalCoord D k) →ₐ[O] Ser O (WCo D k) :=
  Ser.ev O (Sum.elim (fun a => Ser.X O (.inl (.loc a))) fun x => Ser.X O (.inr x))
def ιL : 𝕃 O D.K (k + k + 1) →ₐ[O] Ser O (LocusLocalCoord D k) := Ser.ev O fun a => Ser.X O (.inl a)

theorem FW_variables_mem_maximalIdeal : ∀ i : LocusLocalCoord D k, Sum.elim (fun a => Ser.X O (.inl (.loc a))) (fun x => Ser.X O (.inr x)) i ∈
    maximalIdeal (Ser O (WCo D k)) := fun i => by rcases i with i | i <;> exact Ser.X_mem _
theorem FW_X_inl (a : LCo D.K (k + k + 1)) : LocalToLocusCoordHom O k (Ser.X O (Sum.inl a)) = Ser.X O (Sum.inl (SCo.loc a)) := by
  unfold LocalToLocusCoordHom; exact Ser.ev_X (FW_variables_mem_maximalIdeal O k) (Sum.inl a)
theorem FW_X_inr (x : LocusNewCoordinate D k) : LocalToLocusCoordHom O k (Ser.X O (Sum.inr x)) = Ser.X O (Sum.inr x) := by
  unfold LocalToLocusCoordHom; exact Ser.ev_X (FW_variables_mem_maximalIdeal O k) (Sum.inr x)
theorem ιL_X (a : LCo D.K (k + k + 1)) : ιL O k (D := D) (Ser.X O a) = Ser.X O (Sum.inl a) := by
  unfold ιL; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem toLoc_X (a : LCo D.K (k + k + 1)) : toLoc O D.K (k + k + 1) (Ser.X O a) = Ser.X O (SCo.loc a) := by
  unfold toLoc Loc.hom
  rw [Ser.ev_X (a := (uS O D.K (k + k + 1)).toLoc.co) (fun a => Rep.universalSolution_coord_mem_maximalIdeal (.loc a))]
  exact Rep.sol_co_of _ (.loc a)

theorem restrL_mem : ∀ i : LocusLocalCoord D k, Sum.elim (Ser.X O) (fun _ => 0) i ∈ maximalIdeal (𝕃 O D.K (k + k + 1)) := fun i => by
  rcases i with i | i; exacts [Ser.X_mem _, zero_mem _]
theorem restrL_inl (a : LCo D.K (k + k + 1)) : restrL O k (D := D) (Ser.X O (Sum.inl a)) = Ser.X O a := by
  unfold restrL; exact Ser.ev_X (restrL_mem O k) (Sum.inl a)
theorem restrL_inr (x : LocusNewCoordinate D k) : restrL O k (D := D) (Ser.X O (Sum.inr x)) = 0 := by
  unfold restrL; exact Ser.ev_X (restrL_mem O k) (Sum.inr x)

theorem comm : (solutionInclusion O k (D := D)).comp (toLoc O D.K (k + k + 1)) = (LocalToLocusCoordHom O k).comp (ιL O k) :=
  Ser.hom_ext _ _ fun a => by simp only [AlgHom.comp_apply, toLoc_X, solutionInclusion_X_eq_inl, ιL_X, FW_X_inl]

theorem restr_comm : (restrW O k (D := D)).comp (LocalToLocusCoordHom O k) = (toLoc O D.K (k + k + 1)).comp (restrL O k) :=
  Ser.hom_ext _ _ fun i => by
    rcases i with a | x
    · simp only [AlgHom.comp_apply, FW_X_inl, restrL_inl, toLoc_X, restrW_inl]
    · simp only [AlgHom.comp_apply, FW_X_inr, restrL_inr, restrW_inr, map_zero]

theorem restrL_ιL (r : 𝕃 O D.K (k + k + 1)) : restrL O k (D := D) (ιL O k r) = r := by
  have : (restrL O k (D := D)).comp (ιL O k) = AlgHom.id O _ := Ser.hom_ext _ _ fun a => by
    simp only [AlgHom.comp_apply, ιL_X, restrL_inl, AlgHom.id_apply]
  exact congrArg (fun f : 𝕃 O D.K (k + k + 1) →ₐ[O] 𝕃 O D.K (k + k + 1) => f r) this

theorem gL_X (i : LocusBaseVariable (k + k + 1)) : gL O k (D := D) (Ser.X O i) = match i with
    | .beta => Ser.X O (Sum.inr .beta)
    | .tau => Ser.X O (Sum.inr .tau)
    | .t j => Ser.X O (Sum.inl (.t j)) := by
  unfold gL; exact Ser.ev_X (fun i => by cases i <;> exact Ser.X_mem _) i

theorem localToLocusCoordHom_comp : (LocalToLocusCoordHom O k).comp (gL O k) = gW (D := D) O k :=
  Ser.hom_ext _ _ fun i => by
    rcases i with _ | _ | j
    · rw [AlgHom.comp_apply, gL_X, gW_apply_X, FW_X_inr]; rfl
    · rw [AlgHom.comp_apply, gL_X, gW_apply_X, FW_X_inr]; rfl
    · rw [AlgHom.comp_apply, gL_X, gW_apply_X, FW_X_inl]

theorem localIdeal_le_comap_wLocCore : locs O D.K (k + k + 1) ≤ (wLocCore O k (D := D)).comap (ιL O k) := by
  intro x hx
  rw [Ideal.mem_comap, wLocCore_eq]
  simp only [Rep.ideal, Ideal.mem_iInf]
  intro B _ _ _ f _ hf
  have : IsLocalHom (f.comp (ιL O k (D := D))) := Rep.local_comp f (ιL O k)
  have hloc : IsLoc ((uL O D.K (k + k + 1)).map (f.comp (ιL O k))) := by
    rw [uL, Rep.loc_map_of]
    simpa only [AlgHom.comp_apply, ιL_X] using hf.loc
  exact (locs_le_ker_iff_isLoc (f.comp (ιL O k))).2 hloc hx

theorem sols_le (S : D.K.Lev) : sols O (k + k + 1) S ≤ (wCore O k S).comap (solutionInclusion O k) := by
  intro x hx
  rw [Ideal.mem_comap, wCore_eq]
  simp only [Rep.ideal, Ideal.mem_iInf]
  intro B _ _ _ f _ hf
  have : IsLocalHom (f.comp (solutionInclusion O k (D := D))) := Rep.local_comp f (solutionInclusion O k)
  have hsol : IsSol S ((uS O D.K (k + k + 1)).map (f.comp (solutionInclusion O k))) := by
    rw [uS, Rep.sol_map_of]
    simpa only [AlgHom.comp_apply, solutionInclusion_X_eq_inl] using hf.sol
  exact (sols_le_ker (f.comp (solutionInclusion O k))).2 hsol hx

theorem wLocCore_le (S : D.K.Lev) : wLocCore O k (D := D) ≤ (wCore O k S).comap (LocalToLocusCoordHom O k) := by
  intro x hx
  rw [Ideal.mem_comap, wCore_eq]
  simp only [Rep.ideal, Ideal.mem_iInf]
  intro B _ _ _ f _ hf
  have : IsLocalHom (f.comp (LocalToLocusCoordHom O k (D := D))) := Rep.local_comp f (LocalToLocusCoordHom O k)
  rw [wLocCore_eq] at hx
  refine Rep.ideal_le (Φ := ΦL k O) (f.comp (LocalToLocusCoordHom O k)) ?_ hx
  simp only [ΦL, AlgHom.comp_apply, FW_X_inl, FW_X_inr]
  exact ⟨hf.sol.toIsLoc, hf.X, hf.V, hf.tri, hf.mul, hf.cont⟩

theorem wLoc_le (S : D.K.Lev) (b₀ : ℕ) : wLoc O k b₀ ≤ (wAll O k S b₀ (D := D)).comap (LocalToLocusCoordHom O k) := by
  refine sup_le ((wLocCore_le O k S).trans (Ideal.comap_mono le_sup_left)) ?_
  rw [← Ideal.map_le_iff_le_comap, Cond.map_ideal]
  have : (tautologicalLocalData O k (D := D)).map (LocalToLocusCoordHom O k) = (tautologicalSolution₂ O k).toLoc := by
    rw [tautologicalLocalData, Rep.loc_map_of]
    simp only [FW_X_inl]; rfl
  rw [this]
  exact le_sup_right

theorem comap_centre {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} {S : D.K.Lev} (b₀ : ℕ) :
    (centre O k 𝔶 S b₀).comap (LocalToLocusCoordHom O k) =
      (((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1))).comap (restrL O k) := by
  ext x
  simp only [centre, Ideal.mem_comap]
  rw [← AlgHom.comp_apply, restr_comm, AlgHom.comp_apply]

theorem wReg_of_loc (HW : WLocHead O D k)
    (BC : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b b₀ : ℕ, b + 2 * D.b ≤ k →
      (b₀ = b ∨ b₀ = k + 1 + b) →
      SmoothAt (gL O k) ⊥ (wLoc O k b₀) ((((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1))).comap (restrL O k)) →
      SmoothAt (LocalToLocusCoordHom O k) (wLoc O k b₀) (wAll O k S b₀) (centre O k 𝔶 S b₀)) :
    WRegHead O D k := by
  refine wReg_of O k fun 𝔶 S U b b₀ hb hb₀ => ?_
  have hAt : (tied D b₀).At 𝔶 := U.at_of_std (tied_std hb hb₀)
  have N := U.nice hAt
  have := N.prime
  have hP : (((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1))).IsPrime := Ideal.comap_isPrime _ _
  have hp : (p : 𝕃 O D.K (k + k + 1)) ∉ ((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1)) := fun m => by
    rw [Ideal.mem_comap, map_natCast] at m
    exact absurd ((U.p_mem hAt).1 m) (by simp [tied, RankInduction₂.blk])
  have ht : ∀ j, (uL O D.K (k + k + 1)).t j ∉ ((tied D b₀).locus 𝔶 S).comap (toLoc O D.K (k + k + 1)) := fun j m => by
    rw [Ideal.mem_comap, FlaggedLoci.toLoc_t] at m
    exact absurd ((U.t_mem hAt j).1 m) (by simp [tied, RankInduction₂.blk])
  have HL := HW b b₀ hb hb₀ _ hP (U.loc_le hAt) (FlaggedLoci.avoids_comap.2 N.avoids) hp ht
  have hB := BC 𝔶 S U b b₀ hb hb₀ HL
  rw [← localToLocusCoordHom_comp]
  exact hB.comp (by rw [comap_centre]; exact HL)

end ArtinAllFieldsProofs.TwoFlagLocus.W
