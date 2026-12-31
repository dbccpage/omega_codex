import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.Integration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.FreeProLGroups.FixedClass

namespace AbsoluteGrothendieck.GenusZeroProLGluing
variable (l : ℕ) [Fact l.Prime]

theorem freeProL_pol_cont {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] :
    ∀ {m : ℕ} {f : F → ℤ_[l]}, Pol l m f → Continuous f
  | 0, f, h => by rw [pol_zero_iff.1 h]; exact continuous_const
  | _ + 1, _, h => h.1

theorem free_pro_l_separation : Sep_Cut l := by
  intro F _ _ _ _ _ _ r b hF g hg
  classical
  have hl : l.Prime := Fact.out
  haveI : NeZero (l ^ 1) := ⟨pow_ne_zero _ hl.ne_zero⟩
  haveI : Fact (1 < l ^ 1) := ⟨by rw [pow_one]; exact hl.one_lt⟩
  obtain ⟨N, hNn, hNo, hNU⟩ := exists_open_normal_subset (isOpen_compl_singleton (x := g))
    (Set.mem_compl_singleton_iff.mpr fun h => hg h.symm)
  have := hNn
  obtain ⟨hfin, hpg, hlc⟩ := open_normal_quotient_isPGroup l hF.1 N hNo
  let S : AddSubgroup (F ⧸ N → ZMod (l ^ 1)) :=
    { carrier := {φ | ∃ (m : ℕ) (f : F → ℤ_[l]), Pol l m f ∧
        ∀ y : F, PadicInt.toZModPow 1 (f y) = φ (y : F ⧸ N)}
      zero_mem' := ⟨0, 0, polynomialFun_zero 0, fun y => by simp⟩
      add_mem' := fun {φ ψ} ⟨m, f, hf, hfe⟩ ⟨m', f', hf', hfe'⟩ =>
        ⟨m + m', f + f', polynomialFun_add (polynomialFun_of_le (Nat.le_add_right _ _) hf)
          (polynomialFun_of_le (Nat.le_add_left _ _) hf'), fun y => by simp [hfe, hfe']⟩
      neg_mem' := fun {φ} ⟨m, f, hf, hfe⟩ =>
        ⟨m, 0 - f, polynomialFun_sub (polynomialFun_zero m) hf, fun y => by simp [hfe]⟩ }
  have hS : ∀ (a : F ⧸ N) (φ : F ⧸ N → ZMod (l ^ 1)), φ ∈ S → rightTranslationHom₃ a φ ∈ S := by
    rintro a φ ⟨m, f, hf, hfe⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨m, fun y => f (y * x), pol_right_translate x hf, fun y => by rw [hfe]; rfl⟩
  have hStop : S = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hd⟩ := exists_not_mem_translationDiff_mem l hpg (A := ZMod (l ^ 1)) (e := 1) (Nat.card_zmod (l ^ 1)) S hS hne
    choose m f hf hfe using fun i => hd (b i : F ⧸ N)
    let M := Finset.univ.sup m
    obtain ⟨F0, hF0c, -, hF0d⟩ := exists_continuous_basis_diff l hF f fun i => freeProL_pol_cont l (hf i)
    have hP : Pol l (M + 1) F0 := pol_succ_of_basis_rightDiff l hF F0 hF0c M fun i => by
      have : rightDiff (b i) F0 = f i := funext fun y => by simp [rightDiff, hF0d]
      rw [this]; exact polynomialFun_of_le (Finset.le_sup (Finset.mem_univ i)) (hf i)
    have hδlc : IsLocallyConstant fun y : F => PadicInt.toZModPow 1 (F0 y) - φ (y : F ⧸ N) :=
      ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ l 1).comp_continuous hF0c).comp₂ (hlc.comp φ) fun a c => a - c
    have hδ := const_of_basis_invariant l hF _ hδlc fun i y => by
      show PadicInt.toZModPow 1 (F0 (y * b i)) - φ ((y * b i : F) : F ⧸ N) =
        PadicInt.toZModPow 1 (F0 y) - φ (y : F ⧸ N)
      rw [hF0d, map_add, hfe i y]
      simp only [translationDiff, QuotientGroup.mk_mul]
      abel
    apply hφ
    let d : ZMod (l ^ 1) := PadicInt.toZModPow 1 (F0 1) - φ ((1 : F) : F ⧸ N)
    refine ⟨M + 1, F0 - fun _ => ((d.val : ℕ) : ℤ_[l]), polynomialFun_sub hP (polynomialFun_const M _), fun y => ?_⟩
    have hy := hδ y
    simp only [Pi.sub_apply, map_sub, map_natCast, ZMod.natCast_zmod_val, d]
    rw [← hy]
    abel
  let δ1 : F ⧸ N → ZMod (l ^ 1) := fun q => if q = 1 then 1 else 0
  obtain ⟨m, f, hf, hfe⟩ : δ1 ∈ S := hStop ▸ AddSubgroup.mem_top δ1
  refine ⟨m, f, hf, fun heq => ?_⟩
  have h1 := hfe g
  rw [heq, hfe 1] at h1
  have hg' : (g : F ⧸ N) ≠ 1 := fun h => hNU ((QuotientGroup.eq_one_iff g).1 h) rfl
  simp [δ1, hg'] at h1

end AbsoluteGrothendieck.GenusZeroProLGluing
