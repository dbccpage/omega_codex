import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedDegreePoints.InvariantDivisors
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TraceAlongCover.DivisorSum
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical Filter
namespace PadicSections.G.LtL_XTo_C
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_XTo_A PadicSections.G.LtL_XTo_B
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem near (c : b.O) (hrc : b.r c = 0) (c' : Ω) (h : ‖b.j (c' - c)‖ < 1) :
    ∃ h' : c' ∈ b.O, b.r ⟨c', h'⟩ = 0 := by
  have h1 : ‖b.j c‖ < 1 := PadicSections.G.LocalCurveModels.DivisorPointSums.small_of_r b c hrc
  have h2 : ‖b.j c'‖ < 1 := by
    have e : b.j c' = b.j (c' - c) + b.j c := by rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h h1)
  exact ⟨PadicSections.G.LocalCurveModels.LtL_D1_PtA.mem_O h2, PadicSections.G.LocalCurveModels.LtL_D1_PtA.r_zero h2⟩

theorem gen_mem (M : GaussModel b F) (w : M.SpecialFibrePlace) (hw : M.Gd w) {X Y : HPlace Ω F} (hX : M.PlaceReducesTo₂ X w) (hY : M.PlaceReducesTo₂ Y w) :
    df X Y ∈ M.SameComponentClasses :=
  AddSubgroup.subset_closure ⟨X, Y, w, w, hw, hw, hX, hY, rfl, rfl⟩

theorem two_in {S : Set ℕ} (hS : S ∈ (hyperfilter ℕ : Filter ℕ)) : ∃ n₁ ∈ S, ∃ n₂ ∈ S, n₁ < n₂ := by
  have hinf : S.Infinite := fun hf => notMem_hyperfilter_of_finite hf hS
  obtain ⟨n₁, h1⟩ := hinf.nonempty
  obtain ⟨n₂, h2, h12⟩ := hinf.exists_gt n₁
  exact ⟨n₁, h1, n₂, h2, h12⟩


theorem pic_key (Q Q' : HPlace Ω F) (g0 : ℕ) (A : ℕ → HDiv Ω F) (P : ℕ → Fin g0 → HPlace Ω F)
    (hP : ∀ n, A n = ∑ i, Finsupp.single (P n i) 1) (hpr : ∀ n : ℕ, ∃ f, IsPrincipalDivisorOf f (A n - D Q Q' n g0))
    (L : Fin g0 → HPlace Ω F) (n₁ n₂ : ℕ) (h : n₁ < n₂) :
    (n₂ - n₁) • df Q Q' = ∑ i, (df (P n₂ i) (L i) - df (P n₁ i) (L i)) := by
  let π := QuotientAddGroup.mk' (Prin Ω F)
  have hz : ∀ n : ℕ, π (A n - D Q Q' n g0) = 0 := fun n => by
    obtain ⟨f, hf⟩ := hpr n
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨f, hf.1, hf.2⟩
  have hdf : ∀ X Y : HPlace Ω F, df X Y = π (Finsupp.single X 1 - Finsupp.single Y 1) := fun _ _ => rfl
  have eD : ∀ n : ℕ, D Q Q' n g0 = (n : ℤ) • (Finsupp.single Q 1 - Finsupp.single Q' 1) + (g0 : ℤ) • Finsupp.single Q' 1 := by
    intro n; unfold D; simp [smul_sub, Finsupp.smul_single]
  have r1 : ∑ i, (df (P n₂ i) (L i) - df (P n₁ i) (L i)) = π (A n₂ - A n₁) := by
    rw [hP, hP, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdf, hdf, ← map_sub]
    congr 1
    abel
  have r2 : π (A n₂ - A n₁) = π (D Q Q' n₂ g0 - D Q Q' n₁ g0) := by
    have e : A n₂ - A n₁ = (A n₂ - D Q Q' n₂ g0) - (A n₁ - D Q Q' n₁ g0) + (D Q Q' n₂ g0 - D Q Q' n₁ g0) := by abel
    rw [e, map_add, map_sub, hz, hz, sub_zero, zero_add]
  have r3 : D Q Q' n₂ g0 - D Q Q' n₁ g0 = ((n₂ - n₁ : ℕ) : ℤ) • (Finsupp.single Q 1 - Finsupp.single Q' 1) := by
    rw [eD, eD, Nat.cast_sub h.le, sub_smul]; abel
  rw [r1, r2, r3, map_zsmul, natCast_zsmul, hdf]

end PadicSections.G.LtL_XTo_C

namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels PadicSections.G.LtL_XTo_A PadicSections.G.LtL_XTo_B PadicSections.G.LtL_XTo_C
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

theorem To_of (hUL : BoundedDegreePointsHaveLimits) (hLz : LocalElementsAreFractions) (hSq : PadicSections.G.LocalCurveModels.GaussModelSubfieldStatementA) (hOnB : OnB) : BoundedDegreeModelStatementB := by
  intro l _ Ω κ F _ _ _ _ b M k τ Q Q' hAc hSt
  have hΩ : IsAlgClosed Ω := hAc.ff.1
  have hF : IsFunField Ω F := hAc.ff.2.1
  obtain ⟨-, -, -, -, -, hd, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨g0, iota_sec1_eq_coord, -⟩ := riemannRoch_exists_section_basePointFree hF
  obtain ⟨k1, hk1⟩ := fix_pt hF τ hAc.smooth₅ Q
  obtain ⟨k2, hk2⟩ := fix_pt hF τ hAc.smooth₅ Q'
  set k' := sup (sup k k1) k2
  have e1 : k.1 ≤ k'.1 := (le_sup_l k k1).trans (le_sup_l _ k2)
  have e2 : k1.1 ≤ k'.1 := (le_sup_r k k1).trans (le_sup_l _ k2)
  have e3 : k2.1 ≤ k'.1 := le_sup_r _ k2
  have hAc' := ac_mono b hAc k' e1
  have hfix : ∀ σ, IsIsometryFixingField k' σ → HPlace.push (τ σ) Q = Q ∧ HPlace.push (τ σ) Q' = Q' :=
    fun σ hσ => ⟨hk1 σ (fixingGroup_antitone e2 hσ), hk2 σ (fixingGroup_antitone e3 hσ)⟩
  choose A hA0 hMeanInnerSubDegree hApr hAfix using fun n : ℕ => eff Q Q' hF g0 iota_sec1_eq_coord (n : ℤ)
  choose P hP using fun n => decomp hd g0 (A n) (hA0 n) (hMeanInnerSubDegree n)
  have horb : ∀ i n, {X | ∃ σ, IsIsometryFixingField k' σ ∧ X = HPlace.push (τ σ) (P n i)}.encard ≤ g0 := by
    intro i n
    have hsub : {X | ∃ σ, IsIsometryFixingField k' σ ∧ X = HPlace.push (τ σ) (P n i)} ⊆ Set.range (P n) := by
      rintro X ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hfix σ hσ
      have h3 := hAfix n (τ σ) h1 h2
      rw [hP n] at h3
      exact orb g0 (P n) (τ σ) h3 i
    refine (Set.encard_le_encard hsub).trans ?_
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    simp [Set.encard_univ]
  have hL : ∀ i : Fin g0, ∃ Lp : HPlace Ω F, ∀ x c, Val Lp x c →
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ c', Val (P n i) x c' ∧ ‖b.j (c' - c)‖ < 1 :=
    fun i => hUL l Ω κ F b k' τ g0 (fun n => P n i) (hyperfilter ℕ) hAc' (fun n => horb i n)
  choose L hLi using hL
  have hS : ∀ i : Fin g0, ∃ (M' : GaussModel b F) (w : M'.SpecialFibrePlace), M.ValuationRangeLe M' ∧ M'.Gd w ∧ M'.PlaceReducesTo₂ (L i) w := by
    intro i
    obtain ⟨M', w, h1, -, h3, h4⟩ := hSq l Ω κ F b M k' τ (L i) hAc'
    exact ⟨M', w, h1, h3, h4⟩
  choose M' w hLe hGd hOv using hS
  have hev : ∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (M' i).PlaceReducesTo₂ (P n i) (w i) := by
    intro i
    obtain ⟨-, T, hT⟩ := hLz l Ω κ F b (M' i) (w i)
    have hx := (hT (L i)).1 (hOv i)
    have h5 : ∀ x ∈ T, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ c : b.O, Val (P n i) x c.1 ∧ b.r c = 0 := by
      intro x hxT
      obtain ⟨c, hc, hrc⟩ := hx x hxT
      filter_upwards [hLi i x c.1 hc] with n hn
      obtain ⟨c', hc', hcc⟩ := hn
      obtain ⟨h6, h7⟩ := near c hrc c' hcc
      exact ⟨⟨c', h6⟩, hc', h7⟩
    filter_upwards [(Filter.eventually_all_finset T).2 h5] with n hn
    exact (hT _).2 hn
  have hall : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ i, (M' i).PlaceReducesTo₂ (P n i) (w i) :=
    Filter.eventually_all.2 hev
  obtain ⟨n₁, hn₁, n₂, hn₂, h12⟩ := two_in hall
  refine ⟨n₂ - n₁, by omega, ?_⟩
  rw [pic_key Q Q' g0 A P hP hApr L n₁ n₂ h12]
  refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.sub_mem _ ?_ ?_
  · exact (hOnB l Ω κ F b M).2.2 hSt (M' i) (hLe i) (gen_mem (M' i) (w i) (hGd i) (hn₂ i) (hOv i))
  · exact (hOnB l Ω κ F b M).2.2 hSt (M' i) (hLe i) (gen_mem (M' i) (w i) (hGd i) (hn₁ i) (hOv i))

end PadicSections.G.LocalCurveModels.X
