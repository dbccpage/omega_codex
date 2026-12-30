import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Places
noncomputable section
open scoped Classical
namespace ArtinSoluble.X.Fr.InertNorm
open NumberField ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G) {m : ℕ}

theorem norm_f (d : Module.finrank F k = 2) (a : Q.y.K) : ‖Q.e.f a‖ = ‖a‖ ^ 2 := by
  have h : Q.w ∈ AutomorphicRepresentationsGL.placesOver₃ k Q.v := by rw [_root_.CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq]; exact WeilDeligneDictionary.WeilDeligneExtensionRestriction.under_eq _ Q.hover
  have q : SymplecticTransfer.qv Q.w = SymplecticTransfer.qv Q.v ^ 2 := by unfold SymplecticTransfer.qv; exact_mod_cast Q.inert
  have f : Q.v.asIdeal.inertiaDeg' Q.w.asIdeal = 2 := (pow_right_strictMono₀ (SymplecticTransfer.one_lt_residueCard₇ Q.v)).injective ((_root_.CMBaseChange.qv_eq_pow_inertiaDeg ⟨Q.w, h⟩).symm.trans q)
  have : Q.w.asIdeal.LiesOver Q.v.asIdeal := ⟨(AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 h).symm⟩
  have ne := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.w.asIdeal Q.v.ne_bot
  have s := _root_.CMBaseChange.sum_ramificationIdx_mul_inertiaDeg_placesOver (L := k) Q.v
  rw [d, ← Finset.add_sum_erase _ _ h, f] at s
  have ex := (AutomorphicRepresentationsGL.exists_completion_hom_of_mem_plOv h).choose_spec
  have e : ⇑(_root_.CMBaseChange.lcm ⟨Q.w, h⟩) = Q.e.f :=
    (Q.v.denseRange_algebraMap F).equalizer ex.1 Q.e.cont (funext fun a => (ex.2 a).trans (Q.hover a).symm)
  rw [← e, ← f]
  exact _root_.CMBaseChange.nrm_f ⟨Q.w, h⟩ (show Q.v.asIdeal.ramificationIdx' Q.w.asIdeal = 1 by omega) a

theorem exists_emb (n : ∀ a : Q.y.K, ‖Q.e.f a‖ = ‖a‖ ^ 2) (m : ℕ) : ∃ j : Q.y.G m →* Q.x.G (m + 1), (∀ h, QL.d1 (Q.up h.val) = (j h).val) ∧
    (∀ h, (∀ a b, ‖h.val a b‖ ≤ 1) → ∀ a b, ‖(j h).val a b‖ ≤ 1) ∧
    ∀ A : Fin m → Q.y.Kˣ, j (SymplecticTransfer.dg A) = SymplecticTransfer.dg (Fin.snoc (fun i => Units.map Q.e.f.toMonoidHom (A i)) 1) := by
  obtain ⟨j, hj⟩ : ∃ j : Q.y.G m →* Q.x.G (m + 1), ∀ h : Q.y.G m, QL.d1 (Q.up h.val) = (j h).val :=
    ⟨(LocalHarmonicAnalysis.MirabolicRankinSelberg.emb m.le_succ).comp (Matrix.GeneralLinearGroup.map Q.e.f), fun h => A12.Norm.d1_eq (Matrix.GeneralLinearGroup.map Q.e.f h)⟩
  refine ⟨j, hj, fun h i a b => ?_, fun A => Units.ext (Matrix.ext fun a b => ?_)⟩
  · rw [← hj, QL.d1, Matrix.of_apply]
    split_ifs
    · exact (n _).trans_le (pow_le_one₀ (norm_nonneg _) (i _ _))
    all_goals simp
  · rw [← hj, SymplecticTransfer.diagonalGL_val, SymplecticTransfer.diagonalGL_val, QL.up, Matrix.diagonal_map (map_zero _)]
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp [QL.d1, Matrix.diagonal_apply, Fin.val_inj]

end ArtinSoluble.X.Fr.InertNorm
