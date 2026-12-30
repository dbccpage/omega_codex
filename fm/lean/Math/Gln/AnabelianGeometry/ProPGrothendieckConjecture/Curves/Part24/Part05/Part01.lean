import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section01.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.AddedCuspUniqueness

noncomputable section
namespace ProPGrothendieck.CurveTowers.X.P
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.V AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem discOfPole_of_padicSubfieldFreeCriterion (fr : TowerFrameLemma) (fl : V.HyperellipticLayerLemma) : DiscOfPole := by
  rintro p hp Y T v D x auxiliaryFullCondition na vc xL dx N oy ⟨⟨B₀, hN⟩, hL, nm⟩ nu xN _ W s sN rfl pt lr un xW uq
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have g2 := Y.sf.1
  have r : ∀ {G : Type} [Group G] (a b : Fin Y.g → G) (c : Fin 0 → G), CuspidalExtension.rel a b c = rel a b := fun _ _ _ => by simp [CuspidalExtension.rel, rel]
  let R : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, (r _ _ _).trans Y.sf.2.1, fun G _ _ h a b c e => by simpa [funext_iff] using Y.sf.2.2 G h a b ((r _ _ _).symm.trans e)⟩
  let Z : A.P.Su p := { Q := Y.Q, g := Y.g, nn := fun O => max 2 (O.index * (2 * Y.g - 2)), odd := Y.odd, pro := Y.pro, sf := ⟨fun _ => le_max_left _ _, (CuspidalExtension.unitriangular_CU_holds p _ _ _ R (by omega)).1,
    (((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).toFinset, by rw [Set.Finite.coe_toFinset]; exact R.dense⟩ }
  obtain ⟨iv, -, ex⟩ := fr p Y T v D x auxiliaryFullCondition na vc xL dx oy
  obtain ⟨t, rt, kt, -⟩ := ex ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  have f := fl p Z T Y.a Y.b Y.sf auxiliaryFullCondition
  obtain ⟨R', K⟩ := exists_disc_ring_special_fibre (Y := Z) f na vc xL dx auxiliaryFullCondition oy.1 oy.2 rt.1 kt pt lr un
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have n0 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N := fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
  have i := algEquiv_mem_and_abv_eq ((A.P.both_charts_of_level_good_reduction s0_holds p Z T v D x f na vc xL dx ⊤ oy.1).2 x (.inl rfl)).1 hL n0 xN
  obtain ⟨g, -, hg⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, n0 c⟩, rfl⟩
  have H : ∀ τ : T.KK ≃ₐ[N] T.KK, ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, τ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W := fun τ a m => by
    obtain ⟨d, -, k⟩ := CurveTowers.T.B.hu_one (Y := Z) (T := T) na (U := ⊤) isClosed_univ τ.toRingEquiv fun a o => (i τ a o).2
    replace k : ∀ a, v (τ a) = v a := fun a => (k a).trans (iv d a)
    have τx : τ x = x := τ.commutes ⟨x, xN⟩
    have n : x ∉ W.comap (τ : T.KK →+* T.KK) := fun o => xW (τx ▸ o)
    obtain ⟨y, yW, e, b, mb, o, ma⟩ := (uq (W.comap (τ : T.KK →+* T.KK)) ⟨fun a o => (k a).ge.trans (pt.1 _ o), fun a o => pt.2.1 _ ((k a).trans_lt o), fun c o => show τ _ ∈ W from hg τ c ▸ pt.2.2.1 _ ((isom_bar (g τ) c).trans_le o), x, oy.1.1.1.2.1, n⟩ n).ge m
    have τy : τ y = y := by rcases e with rfl | rfl; exacts [τx, by rw [map_inv₀, τx]]
    have ch : ∀ a ∈ G.ModelChart (fx (Qb p) T.af ⊤) y, τ a ∈ G.ModelChart (fx (Qb p) T.af ⊤) y := fun a o => ⟨(i τ a o.1).1, c4_int (τ : T.KK →+* T.KK) (by
      rintro _ (rfl | ⟨c, l, rfl⟩)
      exacts [.inl τy, .inr ⟨g τ c, (isom_bar (g τ) c).trans_le l, hg τ c⟩]) o.2⟩
    refine ⟨y, τy ▸ yW, e, τ b, ch b mb, ((W.valuation_le_one_iff (τ b)).2 (((W.comap (τ : T.KK →+* T.KK)).valuation_le_one_iff b).1 o.le)).eq_of_not_lt fun l => o.not_lt ?_, map_mul τ a b ▸ ch _ ma⟩
    rwa [valuation_lt_one_iff_eq_zero_or_inv_notMem, map_eq_zero, ← map_inv₀, show τ b⁻¹ ∈ W ↔ b⁻¹ ∈ W.comap (τ : T.KK →+* T.KK) from .rfl, ← valuation_lt_one_iff_eq_zero_or_inv_notMem] at l
  exact ⟨⟨W, R'⟩, rfl, K.dk, nu, sN, fun τ => ⟨Set.Subset.antisymm (Set.image_subset_iff.2 fun a o => K.hA.ge (H τ a (K.hA.le o))) fun a o => ⟨_, K.hA.ge (H τ.symm a (K.hA.le o)), τ.apply_symm_apply a⟩, fun a o => (i τ a o).2⟩⟩
end ProPGrothendieck.CurveTowers.X.P
