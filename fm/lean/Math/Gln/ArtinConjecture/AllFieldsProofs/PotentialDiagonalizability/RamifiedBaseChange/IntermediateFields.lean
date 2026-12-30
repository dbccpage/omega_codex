import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RamifiedBaseChangeFields
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem fix_le {K K' : PField p} (h : K ≤ K') {s : PadicAbsoluteGaloisGroup₂ p} (hs : s ∈ K'.fixingSubgroup) : s ∈ K.fixingSubgroup :=
  IntermediateField.fixingSubgroup_antitone h hs

theorem plain_between {K K' M : PField p} (hK : Plain K) (hM : PlainI M) (h1 : K ≤ K') (h2 : K' ≤ M)
    [FiniteDimensional ℚ_[p] K'] : Plain K' where
  fd := inferInstance
  mu s hs := hK.mu s (fix_le h1 hs)
  ex := by
    obtain ⟨s, hs, h0, hp⟩ := hM.ex
    exact ⟨s, fix_le h2 hs, h0, hp⟩

theorem kummerPlainAt_of_fixingSubgroup_fixes {K' M : PField p} {x : PadicHodge.Fl p} (hK' : Plain K') (hM : PlainI M) (h2 : K' ≤ M)
    (hfix : ∀ s ∈ M.fixingSubgroup, PadicHodge.σF s x = x) : KPlainAt K' x := by
  obtain ⟨s, hs, h0, hp⟩ := hM.ex
  exact { toPlain := hK', kummer := ⟨s, fix_le h2 hs, h0, hfix s hs, hp⟩ }

theorem stable_sup {a b c : PField p} (hab : ∀ s ∈ a.fixingSubgroup, ∀ x ∈ b, s x ∈ b) :
    ∀ s ∈ (a ⊔ c).fixingSubgroup, ∀ x ∈ b ⊔ c, s x ∈ b ⊔ c := by
  intro s hs x hx
  have hsa : s ∈ a.fixingSubgroup := fix_le le_sup_left hs
  have hsc : s ∈ c.fixingSubgroup := fix_le le_sup_right hs
  have hle : b ⊔ c ≤ IntermediateField.map (s⁻¹ : PadicAbsoluteGaloisGroup₂ p).toAlgHom (b ⊔ c) := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · exact (IntermediateField.mem_map _).2 ⟨s y, (le_sup_left : b ≤ b ⊔ c) (hab s hsa y hy), by simp⟩
    · refine (IntermediateField.mem_map _).2 ⟨s y, (le_sup_right : c ≤ b ⊔ c) ?_, by simp⟩
      rw [(IntermediateField.mem_fixingSubgroup_iff c s).1 hsc y hy]; exact hy
  obtain ⟨y, hy, hxy⟩ := (IntermediateField.mem_map _).1 (hle hx)
  have : s x = y := by rw [← hxy]; simp
  rw [this]; exact hy

theorem tower_sup_right {K K'' c : PField p} (h : IsGaloisTower₂ K K'') : IsGaloisTower₂ (K ⊔ c) (K'' ⊔ c) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    exact ih.tail ⟨sup_le_sup_right hst.1 _, stable_sup hst.2⟩

theorem towers_between {K K' M : PField p} (hM : PlainI M) (h1 : K ≤ K') (h2 : K' ≤ M) [FiniteDimensional ℚ_[p] K']
    (ht : ∀ y ∈ M, ∃ K'' : PField p, IsGaloisTower₂ K K'' ∧ Plain K'' ∧ K'' ≤ M ∧ y ∈ K'') :
    ∀ y ∈ M, ∃ K'' : PField p, IsGaloisTower₂ K' K'' ∧ Plain K'' ∧ K'' ≤ M ∧ y ∈ K'' := by
  intro y hy
  obtain ⟨K'', hT, hP, hle, hyK⟩ := ht y hy
  have := hP.fd
  refine ⟨K'' ⊔ K', ?_, ?_, sup_le hle h2, (le_sup_left : K'' ≤ K'' ⊔ K') hyK⟩
  · have := tower_sup_right (c := K') hT
    rwa [sup_eq_right.2 h1] at this
  · have : FiniteDimensional ℚ_[p] (K'' ⊔ K' : PField p) := IntermediateField.finiteDimensional_sup K'' K'
    exact plain_between hP hM le_sup_left (sup_le hle h2)

end ArtinAllFieldsProofs.RamifiedBaseChangeFields
