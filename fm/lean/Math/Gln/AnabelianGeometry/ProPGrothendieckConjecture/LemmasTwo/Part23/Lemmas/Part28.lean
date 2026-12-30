import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.SO.C
theorem locallyConstant_character_eq_of_padic_hom_eq (uv : IR.UV) : Z.A0 fun p _ _ n _ _ P _ _ _ _ _ _ _ _ _ _ => n = 0 → ∀ (O : OpenSubgroup P) (ψ : O.toSubgroup →* ℂ_[p]) x y, IsLocallyConstant ψ → (∀ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l → l x = l y) → ψ x = ψ y := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hg rfl O ψ x y c h
  have hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p P := fun U o _ => X.S.pro ⟨U, o⟩
  obtain ⟨_, z, χ, u⟩ := uv p P g X.S.a X.S.b _ p2 hQ ⟨by omega, by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using X.S.one, fun D _ _ d u v e => by simpa [funext_iff] using X.S.univ D d u v 1 (by simpa [CuspidalExtension.rel, ProPGrothendieck.rel] using e)⟩ le_rfl
    (by rintro _ ⟨q, rfl⟩; exact ⟨IsTopologicalGroup.continuous_conj q, fun l m _ _ => by simp [om]⟩) O.toSubgroup O.isOpen
  obtain ⟨F, f⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  rw [← (f ψ c.continuous).2, ← (f ψ c.continuous).2, universal_character_eq_of_padicInt_homs_eq u (exists_powerSeries_ringHom_comp_character p2 hQ u) h]
theorem exists_characteristic_subgroup_five_le_index (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (U : OpenSubgroup Y.Q) : ∃ O ≤ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O.toSubgroup ∧ 5 ≤ O.toSubgroup.index := by
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y (U := ⊤) isOpen_univ
  obtain ⟨f, -, e⟩ := b.1 (.inl ⟨0, by have := s.1; omega⟩)
  replace e := (e _).trans (if_pos rfl)
  generalize l _ = l, (Subtype.val ∘ x) _ = a at f e
  have w : ∀ n : ℕ, l (a ^ n) = n := fun n => n.rec (by simpa using f.2.2 1 trivial 1 trivial) fun n q => by rw [pow_succ, f.2.2 _ trivial _ trivial, q, e]; simp
  obtain ⟨N, c, n⟩ := exists_Cr_subset_of_isOpen Y (U.isOpen.inter (((Set.finite_Ioo 0 5).image (a ^ ·)).isClosed.isOpen_compl)) ⟨U.one_mem, fun ⟨k, u, v⟩ => u.1.ne' (Nat.cast_injective (R := ℤ_[p]) ((w k).symm.trans ((congrArg l (v.trans (pow_zero a).symm)).trans (w 0))))⟩
  have := normal_of_Cr c
  have := N.quotient_finite_of_isOpen c.1
  exact ⟨⟨N, c.1⟩, fun _ m => (n m).1, c, not_lt.1 fun o => (n (N.pow_index_mem a)).2 ⟨_, ⟨N.index_ne_zero_of_finite.bot_lt, o⟩, rfl⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
