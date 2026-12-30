import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaFormComparison.GammaFactor
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

theorem Places.IsFrame.exists_isZeta {fr : Frame (halfSystemType B t) K} {e} (h : P.IsFrame t fr e) (hK : Ground B K) (hW : ∀ v, Big (P.F v) W)
    (z : ArtinSoluble.P.Roots p) (u : WeightSign B) : ∃ u', IsWtUnit u' ∧ ∀ T, IsLevel K T → ∀ d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T)), P.IsDets d →
    ∃ δ, IsUnit δ ∧ ∀ F x, P.IsForm F → P.Values z t u 1 d F x → fr.IsZeta z u' x fun g => δ * F (g ∘ e) := by
  choose w hw loc using fun v => ZetaFormComparison.exists_local z t hK (hW v)
  have hu : IsWtUnit fun k => ((u.u k : ℤ) : ℂ_[p]) :=
    ⟨fun k => by rcases Int.units_eq_one_or (u.u k) with e | e <;> simp [e], fun k l => by simp [AddChar.map_add_eq_mul]⟩
  refine ⟨_, Zeta.Flip.Join.wtUnit_prod hu hw, fun T hT d hd => ?_⟩
  choose δ uδ loc using fun v => loc v T hT d hd
  refine ⟨∏ v, δ v, IsUnit.prod_univ_iff.2 uδ, fun F x hF V => ⟨h.isForm_iff.2 (hF.mul _), fun χ k S χ' c pt cr sq st x0 mono => ?_⟩⟩
  obtain ⟨E, hE⟩ := hd.exists_isCharacterMultivector z hK hT ⟨pt, cr, _, _, sq⟩
  choose ne r step det using fun v => loc v pt cr sq hE fun q => by
    obtain ⟨i, -⟩ := (P.list v).bij.2 (P.F v).val
    simpa only [ZetaFormComparison.H_eq h, ZetaFormComparison.loc_eq h] using mono q (e ⟨v, i.2⟩)
  obtain ⟨y, ey, vy⟩ := ZetaFormComparison.exists_cond h st
  have key : Mix.val (fr := fr) (fun g => (∏ v, δ v) * F (g ∘ e)) χ c = algebraMap ℂ_[p] _ (∏ v, r v) * Gal.app (Mix.ev T W χ ∘ F) (P.glue E) := by
    rw [map_prod, ← ZetaFormComparison.app_eq h hT pt ne hF y E (fun v => Mix.ev T W χ (δ v)), ← ey, ← WedgeDagger.app_reindex, ← Gal.app_mul, ← map_prod]
    · exact congrArg (Gal.app · c) (funext fun g => map_mul ..)
    intro v b m
    rw [← det v b m, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun i j => vy v i _ (m j))
  have f0 : P.weightFactorialProduct t k ≠ 0 := by unfold Places.weightFactorialProduct; positivity
  refine (congrArg (Ultra.HasLim _) ?_).mpr (((Ultra.HasLim.const ((∏ v, r v) / P.weightFactorialProduct t k)).mul (V χ χ k S χ' E pt (by simp) cr sq hE x0)).congr ?_)
  · rw [key, map_div₀, map_natCast]; field_simp
  filter_upwards [Zeta.Flip.Join.ev_isLev hK.fixed hT sq.level, eventually_all.2 step] with m hS s
  have q := Zeta.Flip.Join.prod_steps (V := fun I => (halfSystemType B t).val (fixedGrp K) (S m) I (χ' m)) (fun _ => B.toZ.char_inducedPlace _) (ZetaFormComparison.qplace_primeOf_iUnion_eq h hK).1
    ⟨by simp, by simp⟩ (Set.empty_subset _) hS fun v I a b n => s v I a b n.1
  rw [(ZetaFormComparison.qplace_primeOf_iUnion_eq h hK).2, Set.empty_union, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    show ∏ v, ∏ i, ((k (P.emb t ⟨v, i⟩) - 1).toNat.factorial : ℂ_[p]) = P.weightFactorialProduct t k by rw [Places.weightFactorialProduct, Nat.cast_prod, Fintype.prod_sigma]] at q
  rw [← e.prod_comp, Fintype.prod_sigma, mul_left_comm, div_mul_eq_mul_div, q]
  simp only [h.s, h.base, Places.emb, B.dec₀_eq]
  field_simp

end ArtinSoluble.L.CharacterCase
