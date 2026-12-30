import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.CommutingWeights
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)
open Module.End
open scoped Matrix

section wd
variable {z : LocalCorrespondence.LF} {m : ℕ}

theorem wt_scal {ι : Type} (T : WD z m) (hT : T.Irr) (f : ι → z.W) (χ : ι → ℂ)
    (hinv : ∀ w, Set.MapsTo (lin (T.ρ w)) (CommutingFamilyWeightSpace (fun i => T.ρ (f i)) χ) (CommutingFamilyWeightSpace (fun i => T.ρ (f i)) χ))
    (hne : CommutingFamilyWeightSpace (fun i => T.ρ (f i)) χ ≠ ⊥) : ∀ i, T.ρ (f i) = χ i • 1 := by
  have htop : CommutingFamilyWeightSpace (fun i => T.ρ (f i)) χ = ⊤ := (hT.2 _ (fun w a ha => hinv w ha)).resolve_left hne
  intro i
  refine scal (T.ss _) (eq_top_iff.2 ?_)
  rw [← htop]
  exact iInf_le (fun i => (lin (T.ρ (f i))).maxGenEigenspace (χ i)) i

theorem irr_comm (T : WD z m) (hT : T.Irr) (hc : ∀ u v, T.ρ u * T.ρ v = T.ρ v * T.ρ u) : m = 1 := by
  have htop := wt_top (fun u : z.W => T.ρ u) hc
  set v0 : Fin m → ℂ := Pi.single (⟨0, hT.1⟩ : Fin m) (1 : ℂ) with hv0
  have hv0' : v0 ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hT.1⟩
    simp [hv0] at this
  obtain ⟨χ, hχ⟩ : ∃ χ, CommutingFamilyWeightSpace (fun u : z.W => T.ρ u) χ ≠ ⊥ := by
    by_contra h
    push Not at h
    have h1 : (⊤ : Submodule ℂ (Fin m → ℂ)) = ⊥ := by rw [← htop]; simp [h]
    have h0 : v0 ∈ (⊥ : Submodule ℂ (Fin m → ℂ)) := by rw [← h1]; exact Submodule.mem_top
    exact hv0' ((Submodule.mem_bot ℂ).1 h0)
  have hs : ∀ w, T.ρ w = χ w • 1 := wt_scal T hT id χ (fun w => wt_maps _ _ (fun u => hc w u) χ) hχ
  set S := Submodule.span ℂ {v0}
  have hS : ∀ w, ∀ a ∈ S, T.ρ w *ᵥ a ∈ S := fun w a ha => by
    have := S.smul_mem (χ w) ha
    rw [hs w, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact this
  rcases hT.2 S hS with h | h
  · simp only [S, Submodule.span_singleton_eq_bot] at h
    exact absurd h hv0'
  · have := congrArg (fun S : Submodule ℂ (Fin m → ℂ) => Module.finrank ℂ S) h
    rw [finrank_span_singleton hv0', finrank_top, Module.finrank_fin_fun] at this
    omega

theorem maps_comp {A B : Matrix (Fin m) (Fin m) ℂ} {s : Set (Fin m → ℂ)} (hA : Set.MapsTo (lin A) s s)
    (hB : Set.MapsTo (lin B) s s) : Set.MapsTo (lin (A * B)) s s := by
  rw [lin_mul, Module.End.coe_mul]
  exact hA.comp hB

theorem tr_zero (T : WD z m) (hT : T.Irr) (hm : m ≠ 1) (H : Subgroup z.W)
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, T.ρ h₁ * T.ρ h₂ = T.ρ h₂ * T.ρ h₁) (w : z.W)
    (hn : ∀ h ∈ H, w⁻¹ * h * w ∈ H) (hg : ∀ u, ∃ a : ℕ, ∃ h ∈ H, u = w ^ a * h) : T.tr w = 0 := by
  set f : H → Matrix (Fin m) (Fin m) ℂ := fun h => T.ρ h with hf
  have hc : ∀ i j, f i * f j = f j * f i := fun i j => hH _ i.2 _ j.2
  set c : H → H := fun h => ⟨w⁻¹ * h * w, hn h h.2⟩ with hcdef
  have hcw : ∀ i, T.ρ w * f (c i) = f i * T.ρ w := fun i => by
    simp only [hf, hcdef]
    rw [← map_mul, ← map_mul]
    congr 1
    group
  have hfix : ∀ χ : H → ℂ, χ ∘ c = χ → CommutingFamilyWeightSpace f χ = ⊥ := by
    intro χ hχ
    by_contra hne
    have hF : Set.MapsTo (lin (T.ρ w)) (CommutingFamilyWeightSpace f χ) (CommutingFamilyWeightSpace f χ) := by
      have := wt_move f (T.ρ w) c hcw χ
      rwa [hχ] at this
    have hpow : ∀ a : ℕ, Set.MapsTo (lin (T.ρ (w ^ a))) (CommutingFamilyWeightSpace f χ) (CommutingFamilyWeightSpace f χ) := by
      intro a
      induction a with
      | zero => simp only [pow_zero, map_one, Matrix.mulVecLin_one]; exact Set.mapsTo_id _
      | succ a ih => rw [pow_succ, map_mul]; exact maps_comp ih hF
    have hinv : ∀ u, Set.MapsTo (lin (T.ρ u)) (CommutingFamilyWeightSpace f χ) (CommutingFamilyWeightSpace f χ) := by
      intro u
      obtain ⟨a, h, hh, rfl⟩ := hg u
      rw [map_mul]
      exact maps_comp (hpow a) (wt_maps f _ (fun i => hc ⟨h, hh⟩ i) χ)
    have hs := wt_scal T hT (fun i : H => (i : z.W)) χ hinv hne
    apply hm
    refine irr_comm T hT fun u v => ?_
    obtain ⟨a, h, hh, rfl⟩ := hg u
    obtain ⟨b, h', hh', rfl⟩ := hg v
    rw [map_mul, map_mul, hs ⟨h, hh⟩, hs ⟨h', hh'⟩]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, ← map_mul, ← pow_add, add_comm, mul_comm]
  rw [LocalCorrespondence.WD.tr, ← tr_lin]
  refine LinearMap.trace_eq_zero_of_mapsTo_ne (N := CommutingFamilyWeightSpace f)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (wt_ind f hc) (wt_top f hc))
    (fun χ => if χ ∘ c = χ then χ + 1 else χ ∘ c) ?_ ?_
  · intro χ
    split_ifs with h
    · intro e
      have := congrFun e 1
      simp at this
    · exact h
  · intro χ
    split_ifs with h
    · rw [hfix χ h]
      intro v hv
      rw [SetLike.mem_coe, Submodule.mem_bot] at hv
      rw [hv, map_zero]
      exact Submodule.zero_mem _
    · exact wt_move f (T.ρ w) c hcw χ

theorem inter_comm {n : ℕ} (R : WD z n) (T : WD z m) (hT : T.Irr) (h0 : hom R T ≠ 0) (a b : z.W)
    (hab : R.ρ a * R.ρ b = R.ρ b * R.ρ a) : T.ρ a * T.ρ b = T.ρ b * T.ρ a := by
  obtain ⟨M, hM, hM0⟩ : ∃ M ∈ Hom R T, M ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => h0 (by rw [hom, h, finrank_bot]))
  have hMw : ∀ w, R.ρ w * M = M * T.ρ w := hM
  have hker : LinearMap.ker M.mulVecLin = ⊥ := by
    have hinv : ∀ w, ∀ v ∈ LinearMap.ker M.mulVecLin, T.ρ w *ᵥ v ∈ LinearMap.ker M.mulVecLin := by
      intro w v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.mulVec_mulVec, ← hMw, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rcases hT.2 (LinearMap.ker M.mulVecLin) hinv with h | h
    · exact h
    · exfalso
      apply hM0
      refine mat_ext fun v => ?_
      have : v ∈ LinearMap.ker M.mulVecLin := h ▸ Submodule.mem_top
      simpa using this
  have hinj : Function.Injective M.mulVecLin := LinearMap.ker_eq_bot.1 hker
  have e1 : M * (T.ρ a * T.ρ b) = R.ρ a * R.ρ b * M := by
    rw [← Matrix.mul_assoc, ← hMw, Matrix.mul_assoc, ← hMw, ← Matrix.mul_assoc]
  have e2 : R.ρ b * R.ρ a * M = M * (T.ρ b * T.ρ a) := by
    rw [Matrix.mul_assoc, hMw, ← Matrix.mul_assoc, hMw, Matrix.mul_assoc]
  have e : M * (T.ρ a * T.ρ b) = M * (T.ρ b * T.ρ a) := by rw [e1, hab, e2]
  refine mat_ext fun v => hinj ?_
  show M *ᵥ ((T.ρ a * T.ρ b) *ᵥ v) = M *ᵥ ((T.ρ b * T.ρ a) *ᵥ v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e]

def weilCharacterOfDimOne (T : WD z 1) : z.W →* ℂ where
  toFun w := T.ρ w 0 0
  map_one' := by simp
  map_mul' a b := by rw [map_mul, Matrix.mul_apply]; simp

def chr (T : WD z 1) : z.W →* ℂˣ := (weilCharacterOfDimOne T).toHomUnits

theorem chr_tr (T : WD z 1) : T.tr = fun w => ((chr T w : ℂˣ) : ℂ) := by
  funext w
  simp [chr, weilCharacterOfDimOne, LocalCorrespondence.WD.tr, Matrix.trace_fin_one]

theorem chr_open (T : WD z 1) : IsOpen {w | chr T w = 1} := by
  have e : {w | chr T w = 1} = {w | T.ρ w = 1} := by
    ext w
    show chr T w = 1 ↔ T.ρ w = 1
    rw [← Units.val_eq_one]
    simp only [chr, weilCharacterOfDimOne, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h; ext i j; fin_cases i; fin_cases j; simpa using h
    · intro h; rw [h]; simp
  rw [e]
  exact T.smooth

end wd
end ArtinGaloisProofs.WeilGroupInducedCharacters
