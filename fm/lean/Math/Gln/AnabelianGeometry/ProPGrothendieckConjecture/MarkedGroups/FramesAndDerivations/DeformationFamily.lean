import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ThickFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem exists_family_one_add_X_smul_on_handles {p : ℕ} [Fact p.Prime] {X : Fr p} (M : FramedMarkedGroup X) {n : Type} [Fintype n] [DecidableEq n] (Y : HandleIndex M.N.g → Matrix n n ℂ_[p]) (b : ∀ j k l, ‖Y j k l‖ ≤ 1) :
    ∃ α : X.Q →* Matrix n n (PS p Unit), IsIntegralFamily₂ α ∧ α.comp M.q = α ∧ ∀ j, α (M.a j) = 1 + (MvPowerSeries.X () : PS p Unit) • (Y j).map MvPowerSeries.C := by
  have o : ∀ k l I, ‖(1 : Matrix n n (PS p Unit)) k l I‖ ≤ 1 := fun k l I => by
    change ‖MvPowerSeries.coeff I ((1 : Matrix n n (PS p Unit)) k l)‖ ≤ 1
    rw [one_apply, apply_ite (MvPowerSeries.coeff I), MvPowerSeries.coeff_one]
    split_ifs <;> simp
  have u : ∀ c k l I, ((MvPowerSeries.X () : PS p Unit) • (Y c).map MvPowerSeries.C) k l I = if I = .single () 1 then Y c k l else 0 := fun c k l I => by
    change MvPowerSeries.coeff I (MvPowerSeries.X () * MvPowerSeries.C (Y c k l)) = _
    simp [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_X]
  obtain ⟨α, ⟨a, e⟩, un⟩ := unipotent_rp_holds.1 p X Unit n (fun i => if h : ∃ j, i = M.e (.inl (M.N.e (.inl j))) then 1 + (MvPowerSeries.X () : PS p Unit) • (Y h.choose).map MvPowerSeries.C else 1) fun j k l I => by
    split_ifs with h
    · refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le (o k l I) ((congrArg _ (u _ k l I)).trans_le ?_)), ?_⟩
      · split_ifs
        exacts [b _ k l, by simp]
      · rw [add_sub_cancel_left, u, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
    · exact ⟨o k l I, by rw [sub_self]; exact norm_zero.trans_lt one_pos⟩
  refine ⟨α, a, un _ ⟨fun k l I => ⟨(a k l I).1.comp M.con.2.2.2, fun q => (a k l I).2 _⟩, funext fun i => ?_⟩, fun j => ?_⟩
  · have := congrFun e i
    show α (M.q (X.z i)) = _
    rw [M.gen.2.2.2]
    split_ifs with h
    · exact this.trans (dif_pos h)
    · exact map_one α
  · have h : ∃ j', M.e (.inl (M.N.e (.inl j))) = M.e (.inl (M.N.e (.inl j'))) := ⟨j, rfl⟩
    have := (congrFun e _).trans (dif_pos h)
    rwa [show h.choose = j by simpa using h.choose_spec.symm] at this
theorem deformationFamily_of_lemmas (sy : SymbolCalculus) (sd : SymbolsPositiveGenus) (co : SmallGoodPointsExist) (ld : MarkedLeadingTerms₂) (id : GoodFamilyIdentityPrinciple₂) : GoodForCommutatorWords := by
  intro p _ X σ n _ _ _ _ ρ f M ρ' g1 n3 h
  obtain ⟨sa, nn, bk, dp⟩ := sy p X M g1
  have k : ∀ (Y : HandleIndex M.N.g → Matrix n n ℂ_[p]) 𝒵 𝒲 b, (∀ j k l, ‖Y j k l‖ ≤ 1) → IsGoodConePoint Y 𝒵 b → (∀ s ∈ 𝒵, ∃ m, ∃ w ∈ 𝒲, M.CappedLeadingTerms w m s) → M.Gd ρ' 𝒲 b := fun Y 𝒵 𝒲 b y c z => by
    obtain ⟨α, a, e, v⟩ := exists_family_one_add_X_smul_on_handles M Y y
    obtain ⟨t, r, m, g⟩ := (id p X Unit n α a M 𝒲 b).2 (ld p X M n α Y 𝒵 𝒲 b a e v c z)
    obtain ⟨s, m'⟩ := exists_isSpecialisationAt_of_thickening unipotent_rp_holds h (isIntegralFamily_of_isSpecialisationAt unipotent_rp_holds a m)
    exact (id p X _ n ρ' h.1 M 𝒲 b).1 s r m' g
  have c := co p _ _ _ sa (sd p X M g1) nn n
  refine ⟨?_, fun i => ?_⟩
  · obtain ⟨Y, -, c0, y⟩ := c 0 n3
    exact k Y _ _ _ y c0 bk
  · obtain ⟨m₀, hm⟩ := eventually_atTop.1 (dp i)
    obtain ⟨Y, c1, -, y⟩ := c m₀ n3
    refine k Y _ _ _ y c1 ?_
    rintro _ ⟨m, m', l, s, a, s', a', rfl⟩
    exact ⟨m + m', hm _ l _ (((sa.2 m).2 s a).2.1 m' s' a')⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
