import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section flag
variable {K : Type} [Field K] {N : ℕ} {σ : Set (CoordSubspace K N)}

theorem isChain_insert_top (ch : IsChain (· ≤ ·) σ) : IsChain (· ≤ ·) (insert (⊤ : CoordSubspace K N) σ) :=
  ch.insert fun _ _ _ => Or.inr le_top

theorem le_of_finrank_le_of_isChain (ch : IsChain (· ≤ ·) σ) {F G : CoordSubspace K N} (hF : F ∈ insert ⊤ σ) (hG : G ∈ insert ⊤ σ)
    (h : Module.finrank K F ≤ Module.finrank K G) : F ≤ G := by
  rcases eq_or_ne F G with rfl | ne
  · exact le_rfl
  rcases isChain_insert_top ch hF hG ne with h' | h'
  · exact h'
  · exact (Submodule.eq_of_le_of_finrank_le h' h).symm ▸ le_rfl

theorem finite_insert_top_of_isChain (ch : IsChain (· ≤ ·) σ) : (insert (⊤ : CoordSubspace K N) σ).Finite := by
  refine Set.Finite.of_finite_image (f := fun F : CoordSubspace K N => Module.finrank K F) ((Set.finite_Iic N).subset ?_) ?_
  · rintro _ ⟨F, -, rfl⟩
    exact (Submodule.finrank_le F).trans (Module.finrank_fin_fun K).le
  · intro F hF G hG e
    exact le_antisymm (le_of_finrank_le_of_isChain ch hF hG e.le) (le_of_finrank_le_of_isChain ch hG hF e.ge)

theorem exists_adapted_linearIndepOn (ch : IsChain (· ≤ ·) σ) : ∃ B : Set (Fin N → K), LinearIndepOn K id B ∧
    ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, Submodule.span K (B ∩ F) = F := by
  have key : ∀ s : Finset (CoordSubspace K N), (↑s ⊆ insert (⊤ : CoordSubspace K N) σ) → ∃ B : Set (Fin N → K), LinearIndepOn K id B ∧
      (∀ F ∈ s, Submodule.span K (B ∩ F) = F) ∧ ∀ x ∈ B, ∃ F ∈ s, x ∈ F := by
    intro s
    induction s using Finset.induction_on_max_value (fun F : CoordSubspace K N => Module.finrank K F) with
    | empty => exact fun _ => ⟨∅, linearIndepOn_empty K id, by simp, by simp⟩
    | insert a s ha hmax ih =>
      intro hs
      have hs' : (↑s : Set (CoordSubspace K N)) ⊆ insert ⊤ σ := fun F hF => hs (Finset.mem_insert_of_mem hF)
      have haσ : a ∈ insert ⊤ σ := hs (Finset.mem_insert_self a s)
      obtain ⟨B, hB, hspan, hsub⟩ := ih hs'
      have hBa : B ⊆ (a : Set (Fin N → K)) := fun x hx => by
        obtain ⟨F, hF, hxF⟩ := hsub x hx
        exact le_of_finrank_le_of_isChain ch (hs' hF) haσ (hmax F hF) hxF
      obtain ⟨B', hB'a, hBB', haB', hB'⟩ := exists_linearIndepOn_id_extension hB hBa
      refine ⟨B', hB', fun F hF => ?_, fun x hx => ⟨a, Finset.mem_insert_self a s, hB'a hx⟩⟩
      rcases Finset.mem_insert.1 hF with rfl | hF
      · refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) ?_
        rw [Set.inter_eq_left.2 hB'a]
        exact haB'
      · refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) ?_
        calc F = Submodule.span K (B ∩ F) := (hspan F hF).symm
          _ ≤ Submodule.span K (B' ∩ F) := Submodule.span_mono (Set.inter_subset_inter_left _ hBB')
  obtain ⟨B, hB, hspan, -⟩ := key (finite_insert_top_of_isChain ch).toFinset (by simp)
  exact ⟨B, hB, fun F hF => hspan F (by simpa using hF)⟩

theorem exists_adapted_basis (ch : IsChain (· ≤ ·) σ) : ∃ v : Module.Basis (Fin N) K (Fin N → K),
    ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, F ≤ Submodule.span K (v '' {j | v j ∈ F}) := by
  obtain ⟨B, hB, hspan⟩ := exists_adapted_linearIndepOn ch
  have htop : Submodule.span K B = ⊤ := by simpa using hspan ⊤ (Set.mem_insert _ _)
  let bB : Module.Basis B K (Fin N → K) :=
    Module.Basis.mk (v := fun x : B => (x : Fin N → K)) hB.linearIndependent (by rw [Subtype.range_coe, htop])
  have : Finite B := Module.Finite.finite_basis bB
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = N := (Module.finrank_eq_card_basis bB).symm.trans (Module.finrank_fin_fun K)
  let v := bB.reindex (Fintype.equivFinOfCardEq hcard)
  have hv : ∀ j, v j ∈ B := fun j => by simp [v, bB]
  have hB' : ∀ x ∈ B, ∃ j, v j = x := fun x hx =>
    ⟨Fintype.equivFinOfCardEq hcard ⟨x, hx⟩, by simp [v, bB]⟩
  refine ⟨v, fun F hF => ?_⟩
  refine (hspan F hF).symm.le.trans (Submodule.span_mono fun x ⟨hxB, hxF⟩ => ?_)
  obtain ⟨j, rfl⟩ := hB' x hxB
  exact ⟨j, hxF, rfl⟩

end flag

section adapted
variable {K : Type} [Field K] {N : ℕ} {σ : Set (CoordSubspace K N)}

def basisColumnMatrix (v : Module.Basis (Fin N) K (Fin N → K)) : GeneralLinearOver K N :=
  ⟨(Pi.basisFun K (Fin N)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin N)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩

theorem conj_basisColumnMatrix_apply (v : Module.Basis (Fin N) K (Fin N → K)) (h : GeneralLinearOver K N) (j l : Fin N) :
    ((basisColumnMatrix v)⁻¹ * h * basisColumnMatrix v).val j l = v.repr (h.val.mulVec (v l)) j := by
  have e1 : (basisColumnMatrix v).val.mulVec (Pi.single l 1) = v l := by
    ext i; simp [basisColumnMatrix, Module.Basis.toMatrix_apply]
  have e2 : ∀ w : Fin N → K, ((basisColumnMatrix v)⁻¹).val.mulVec w = ⇑(v.repr w) := fun w => by
    have h1 := Module.Basis.toMatrix_mulVec_repr (Pi.basisFun K (Fin N)) v w
    have h2 : ⇑((Pi.basisFun K (Fin N)).repr w) = w := funext (Pi.basisFun_repr K (Fin N) w)
    rw [h2] at h1
    exact h1
  have e3 : ((basisColumnMatrix v)⁻¹ * h * basisColumnMatrix v).val j l =
      (((basisColumnMatrix v)⁻¹ * h * basisColumnMatrix v).val.mulVec (Pi.single l 1)) j := by
    simp
  rw [e3, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, e2]

theorem exists_adapted (ch : IsChain (· ≤ ·) σ) : ∃ (g0 : GeneralLinearOver K N) (b : Fin N → Fin (N+1)),
    (∀ h ∈ flagStabilizer σ, ∀ j l, b l < b j → (g0⁻¹ * h * g0).val j l = 0) ∧
    (∀ y : GeneralLinearOver K N, (∀ j l, b j ≠ b l → y.val j l = 0) → g0 * y * g0⁻¹ ∈ flagStabilizer σ) ∧
    (∀ h ∈ flagStabilizer σ, h ∈ flagUnipotentRadical σ ↔
      ∀ j l, b j = b l → (g0⁻¹ * h * g0).val j l = (1 : Matrix (Fin N) (Fin N) K) j l) := by
  obtain ⟨v, hv⟩ := exists_adapted_basis ch
  have fin := finite_insert_top_of_isChain ch
  have hS : ∀ j, ∃ F ∈ insert (⊤ : CoordSubspace K N) σ, v j ∈ F ∧
      ∀ G ∈ insert (⊤ : CoordSubspace K N) σ, v j ∈ G → Module.finrank K F ≤ Module.finrank K G := by
    intro j
    obtain ⟨F, ⟨hF, hjF⟩, hmin⟩ := Set.exists_min_image {F | F ∈ insert (⊤ : CoordSubspace K N) σ ∧ v j ∈ F}
      (fun F : CoordSubspace K N => Module.finrank K F) (fin.subset fun F hF => hF.1)
      ⟨⊤, Set.mem_insert _ _, Submodule.mem_top⟩
    exact ⟨F, hF, hjF, fun G hG hjG => hmin G ⟨hG, hjG⟩⟩
  choose Fj hFj hvF hmin using hS
  have rkN : ∀ F : CoordSubspace K N, Module.finrank K F < N + 1 := fun F =>
    Nat.lt_succ_of_le ((Submodule.finrank_le F).trans (Module.finrank_fin_fun K).le)
  let b : Fin N → Fin (N+1) := fun j => ⟨Module.finrank K (Fj j), rkN _⟩
  have hb : ∀ j, (b j : ℕ) = Module.finrank K (Fj j) := fun j => rfl
  have memIff : ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, ∀ j, v j ∈ F ↔ (b j : ℕ) ≤ Module.finrank K F := fun F hF j =>
    ⟨fun h => hmin j F hF h, fun h => le_of_finrank_le_of_isChain ch (hFj j) hF h (hvF j)⟩
  have reprZero : ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, ∀ w ∈ F, ∀ j,
      ¬ (b j : ℕ) ≤ Module.finrank K F → v.repr w j = 0 := by
    intro F hF w hw j hj
    have hs := (Module.Basis.mem_span_image v).1 (hv F hF hw)
    by_contra hne
    exact hj ((memIff F hF j).1 (hs (Finsupp.mem_support_iff.2 hne)))
  have stabMem : ∀ h ∈ flagStabilizer σ, ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, ∀ w ∈ F, h.val.mulVec w ∈ F := by
    intro h hh F hF w hw
    rcases hF with rfl | hF
    · exact Submodule.mem_top
    · rw [← (mem_flagStabilizer.1 hh) F hF]; exact ⟨w, hw, rfl⟩
  have LA1 : ∀ h ∈ flagStabilizer σ, ∀ j l, b l < b j → ((basisColumnMatrix v)⁻¹ * h * basisColumnMatrix v).val j l = 0 := by
    intro h hh j l hlt
    rw [conj_basisColumnMatrix_apply]
    refine reprZero (Fj l) (hFj l) _ (stabMem h hh _ (hFj l) _ (hvF l)) j ?_
    rw [← hb]; exact not_le.2 hlt
  refine ⟨basisColumnMatrix v, b, LA1, ?_, ?_⟩
  · intro y hy
    rw [mem_flagStabilizer]
    intro F hF
    have hF' : F ∈ insert (⊤ : CoordSubspace K N) σ := Set.mem_insert_of_mem _ hF
    set h := basisColumnMatrix v * y * (basisColumnMatrix v)⁻¹ with hh
    have coord : ∀ k i, v.repr (h.val.mulVec (v i)) k = y.val k i := by
      intro k i
      rw [← conj_basisColumnMatrix_apply]
      rw [hh]; group
    have le : F.map h.val.mulVecLin ≤ F := by
      rw [Submodule.map_le_iff_le_comap]
      refine (hv F hF').trans (Submodule.span_le.2 ?_)
      rintro _ ⟨i, hi, rfl⟩
      show h.val.mulVec (v i) ∈ F
      rw [← v.sum_repr (h.val.mulVec (v i))]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [coord]
      by_cases hk : b k = b i
      · refine Submodule.smul_mem _ _ ((memIff F hF' k).2 ?_)
        rw [hk]; exact (memIff F hF' i).1 hi
      · rw [hy k i hk, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.eq_of_le_of_finrank_eq le ?_
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Matrix.mulVec_injective_of_isUnit (Units.isUnit h)) F)).symm
  · intro h hh
    have belowLe : ∀ F ∈ insert (⊤ : CoordSubspace K N) σ,
        below σ F ≤ Submodule.span K (v '' {i | (b i : ℕ) < Module.finrank K F}) := by
      intro F hF
      refine iSup₂_le fun F' hF' => iSup_le fun lt =>
        (hv F' (Set.mem_insert_of_mem _ hF')).trans (Submodule.span_mono ?_)
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨i, lt_of_le_of_lt ((memIff F' (Set.mem_insert_of_mem _ hF') i).1 hi)
        (Submodule.finrank_lt_finrank_of_lt lt), rfl⟩
    have memBelow : ∀ F ∈ insert (⊤ : CoordSubspace K N) σ, ∀ i, (b i : ℕ) < Module.finrank K F → v i ∈ below σ F := by
      intro F hF i hi
      have le : Fj i ≤ F := le_of_finrank_le_of_isChain ch (hFj i) hF (hb i ▸ hi.le)
      have lt : Fj i < F := lt_of_le_of_ne le fun e => by rw [hb, e] at hi; exact lt_irrefl _ hi
      have hσ : Fj i ∈ σ := by
        rcases hFj i with e | hσ
        · rw [e] at lt; exact absurd lt (not_lt_of_ge le_top)
        · exact hσ
      have e : Fj i ≤ below σ F := by
        unfold below; exact le_iSup₂_of_le (Fj i) hσ (le_iSup_of_le lt le_rfl)
      exact e (hvF i)
    have coordSub : ∀ j l, v.repr (h.val.mulVec (v l) - v l) j =
        ((basisColumnMatrix v)⁻¹ * h * basisColumnMatrix v).val j l - (1 : Matrix (Fin N) (Fin N) K) j l := by
      intro j l
      rw [map_sub, Finsupp.sub_apply, conj_basisColumnMatrix_apply, v.repr_self, Finsupp.single_apply, Matrix.one_apply]
      by_cases e : j = l
      · subst e; simp
      · simp [e, Ne.symm e]
    constructor
    · intro hu j l hjl
      have hu' : h ∈ flagStabilizer σ ∧ ∀ F ∈ insert ⊤ σ, ∀ x ∈ F,
          (h : Matrix (Fin N) (Fin N) K).mulVec x - x ∈ below σ F := hu
      have hmem := belowLe (Fj l) (hFj l) (hu'.2 (Fj l) (hFj l) (v l) (hvF l))
      have hsupp := (Module.Basis.mem_span_image v).1 hmem
      have z : v.repr (h.val.mulVec (v l) - v l) j = 0 := by
        by_contra hne
        have hj := hsupp (Finsupp.mem_support_iff.2 hne)
        simp only [Set.mem_ofPred_eq] at hj
        rw [← hb, hjl] at hj
        exact lt_irrefl _ hj
      rw [coordSub] at z
      exact sub_eq_zero.1 z
    · intro hd
      show h ∈ flagStabilizer σ ∧ ∀ F ∈ insert ⊤ σ, ∀ x ∈ F, (h : Matrix (Fin N) (Fin N) K).mulVec x - x ∈ below σ F
      refine ⟨hh, fun F hF x hx => ?_⟩
      let T : (Fin N → K) →ₗ[K] (Fin N → K) := (h : Matrix (Fin N) (Fin N) K).mulVecLin - LinearMap.id
      have hT : ∀ x, T x = (h : Matrix (Fin N) (Fin N) K).mulVec x - x := fun x => rfl
      rw [← hT]
      refine (show F ≤ (below σ F).comap T from (hv F hF).trans (Submodule.span_le.2 ?_)) hx
      rintro _ ⟨i, hi, rfl⟩
      show T (v i) ∈ below σ F
      rw [hT]
      have hs : (h : Matrix (Fin N) (Fin N) K).mulVec (v i) - v i ∈ Submodule.span K (v '' {k | b k < b i}) := by
        rw [Module.Basis.mem_span_image]
        intro k hk
        rw [Finset.mem_coe, Finsupp.mem_support_iff, coordSub] at hk
        simp only [Set.mem_ofPred_eq]
        rcases lt_trichotomy (b k) (b i) with lt | eq | gt
        · exact lt
        · exact absurd (sub_eq_zero.2 (hd k i eq)) hk
        · refine absurd ?_ hk
          have ne : k ≠ i := fun e => by rw [e] at gt; exact lt_irrefl _ gt
          rw [LA1 h hh k i gt, Matrix.one_apply_ne ne, sub_zero]
      refine (Submodule.span_le.2 ?_) hs
      rintro _ ⟨k, hk, rfl⟩
      exact memBelow F hF k (lt_of_lt_of_le (Fin.lt_def.1 hk) ((memIff F hF i).1 hi))

end adapted
end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
