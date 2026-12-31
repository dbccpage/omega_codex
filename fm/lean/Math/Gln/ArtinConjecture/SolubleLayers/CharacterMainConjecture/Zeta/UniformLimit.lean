import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Distribution

namespace ArtinSoluble.C.Zeta
open Z Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} (t : Typ B)

def HeckeUniform : Prop :=
  ∀ n : ℕ, ∀ N > 0, ∀ δ > (0 : ℝ), ∀ᶠ j in atTop, ∀ (F : IntermediateField ℚ Qb) [NumberField F] (σ : Fin (n + 1) → GQ),
    grp F ≤ t.k → t.IsEnum (grp F) σ → ∀ φ, IsTest (pl F '' t.conn) (pl F '' t.mixed) N φ → (∀ y, φ (0, y) = 0) →
      (∀ g : UnitsAt (pl F '' t.conn), g.1 ∈ UnitsAt .univ → pull g φ = φ) → (∀ z, ‖B.ι (φ z)‖ ≤ 1) →
        ∀ j' ≥ j, ‖heckeSeq F t σ φ j - heckeSeq F t σ φ j'‖ ≤ δ

def ValUniform : Prop :=
  ∀ n : ℕ, ∀ N > 0, ∀ δ > (0 : ℝ), ∀ᶠ j in atTop, ∀ G : Subgroup GQ, IsOpen (G : Set GQ) → G ≤ t.k → G.index = n →
    ∀ S, IsLev p G S → ¬ S ⊆ t.conn → ∀ χ, Z.IsChar G S χ → IsStep t G S N χ → ‖t.valSeq G S χ j - t.val₀ G S χ‖ ≤ δ

theorem TateFactors.unr_up {K F : IntermediateField ℚ Qb} [NumberField K] [NumberField F] (h : K ≤ F) {η : AutomorphicRepresentationsGL.Hecke K} {μ : AutomorphicRepresentationsGL.Hecke F}
    {χ : GQ → ℂ_[p]} (a : IsPadicAvatar₂ B.ι η χ) (b : IsPadicAvatar₂ B.ι μ χ) {m : ℤ} (u : ∀ v, (η.pow m).Unr v) (w) : (μ.pow m).Unr w := by
  obtain rfl : μ = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η := b.unique ⟨b.char, fun v n w => by
    have l := LocalCoefficients.BaseChangeRankOne.lePt h v.ideal v.isMaximal
    have m : w.1 ∈ (PadicHeckeCharacter.pt K v).W := ((WeilDeligneTheory.weil.sub _ _ l).1.le w.2).1
    refine (a.loc v n ⟨w, m⟩).trans (congrArg (fun z : ℂˣ => B.ι z) (.trans ?_ (DFunLike.congr_fun (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h η _ v.isMaximal) _).symm))
    exact congrArg (η.loc _) (Units.ext ((LocalCoefficients.Loc.WeilGroupRankOne.rc.norm _ _ l ⟨w, m⟩ w rfl).trans (LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).symm))⟩
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  obtain ⟨v, o⟩ : ∃ v : Pl K, w ∈ AutomorphicRepresentationsGL.placesOver₃ F v := by
    obtain ⟨v, rfl⟩ := place_surjective_of_field F w
    exact ⟨_, LocalCoefficients.BaseChangeRankOne.ovP (LocalCoefficients.BaseChangeRankOne.lePt h v.ideal v.isMaximal)⟩
  intro x e
  rw [TateFactors.loc_pow, LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm, η.hecke_norm_local o, ← TateFactors.loc_pow]
  refine u v _ ((AutomorphicRepresentationsGL.norm_localNorm_le_one o e.le).antisymm ?_)
  have : ‖(Units.map (AutomorphicRepresentationsGL.nmL v w) x⁻¹).1‖ ≤ 1 := AutomorphicRepresentationsGL.norm_localNorm_le_one o (by simp [e])
  rwa [map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (Units.norm_pos _)] at this

open ArtinSoluble.C.Zeta.Dist in
variable {t} in
theorem HasCochains.valUniform (H : HasCochains t) (U : HeckeUniform t) (h : t.Good) : ValUniform t := by
  intro n N N0 δ δ0
  obtain ⟨C, H⟩ := H (n / 2 - 1)
  obtain ⟨K, _, eK⟩ := exists_field t.k.isOpen
  obtain ⟨η₀, -, v₀, -⟩ := TateFactors.exists_hecke (F := K) (eK ▸ h.isEta.alg)
  have M0 : 0 < max δ (C N) := lt_max_of_lt_left δ0
  filter_upwards [U (n / 2 - 1) N N0 δ δ0, TateFactors.unr_pow η₀, eventually_ge_atTop 3,
    eventually_pow t.k.isOpen h.isEta.char (div_pos δ0 M0)] with j U u j3 near G hG le idx S hS et χ hχ st
  obtain ⟨d, σ, e, en⟩ := h.exists_enum le hG
  rw [show n / 2 - 1 = d by omega] at H U
  obtain ⟨F, _, rfl⟩ := exists_field hG
  obtain ⟨E, Θ, w, _, hE, lim, bdΘ, -⟩ := H F σ le en
  have := h.isTotallyComplex F le
  have hT := finite_place_image F hS.finite
  have hC : pl F '' t.conn ⊆ pl F '' S := Set.image_mono fun v m => hS.above v (char_of_conn m)
  have ne : (pl F '' S \ pl F '' t.conn).Nonempty :=
    (Set.not_subset.1 et).elim fun v m => ⟨_, ⟨v, m.1, rfl⟩, (place_mem_image_iff (conn_fin h le)).not.2 m.2⟩
  obtain ⟨R, pR, bR⟩ := exists_classes hT
  have hR : IsClasses (pl F '' t.conn) R := ⟨fun a m v c => pR a m v (hC c), bR⟩
  obtain ⟨A, _, _, q, r, sq, k, m⟩ := (isRay_per st.1 st.2).exists_ray hS.1
  obtain ⟨f, e⟩ := exists_complex B.ι hχ st.2 sq k.le
  obtain ⟨_, pos, pow⟩ := exists_pow hχ st.2
  have al : IsAlg B (grp F) χ 0 := .of_finite hG { hχ with unr := by simp } pos pow
  have frob (v) (n : v ∉ S) : ∃ φ, Z.IsFrob (grp F) v φ ∧ χ φ = B.ι (f (r.frob (pl F v))) := by
    obtain ⟨x, hx⟩ := exists_unif (pl F v)
    exact ⟨_, (isArt F).frob v x hx, by rw [m.frob ((place_mem_image_iff hS.1).not.2 n) hx, e]; rfl⟩
  have cond := m.cond (t := t) (N := N) fun v m i hi => k.ge fun g => st.cond v m g g.2 i ⟨hi, i.2⟩
  have hM : pl F '' t.mixed ⊆ pl F '' t.conn := Set.image_mono Set.inter_subset_left
  have lim (a) := lim _ (r.isTest hT hC (Set.empty_subset _) ne nofun f a) (fun _ => dif_neg fun e => e.1 rfl) (r.pull_test hT hC f a)
  obtain ⟨η, κ, vη, aη, eη⟩ := TateFactors.exists_hecke (h.isEta.alg.res le hG)
  have KF : K ≤ F := ((IntermediateField.le_iff_le _ _).2 (le.trans eK.ge)).trans (InfiniteGalois.fixedField_fixingSubgroup F).le
  rw [show t.val₀ (grp F) S χ = _ from (TateFactors.tendsto_valSeq h le en hS hχ al r f frob hR fun a _ => lim a).limUnder_eq,
    ← TateFactors.valSeq_eq h le en hS hχ al r f frob hR vη aη eη (TateFactors.unr_up KF v₀ vη u) j3, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg δ0.le fun a ma => ?_
  have one (z) : ‖B.ι (r.test (pl F '' t.conn) f a z)‖ ≤ 1 := by
    rw [Ray.test]; split_ifs
    exacts [((B.ι.toMonoidHom.comp f).isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one.le, by simp]
  have b1 := le_of_tendsto ((lim a).const_sub _).norm (eventually_atTop.2
    ⟨j, U F σ le en _ (r.isTest hT hC hM ne cond f a) (fun _ => dif_neg fun e => e.1 rfl) (r.pull_test hT hC f a) one⟩)
  have b2 := bdΘ N N0 (B.ι ∘ r.test _ f a) (fun _ => (map_eq_zero B.ι).2 (dif_neg fun e => e.1 rfl))
    fun g m => congrArg (B.ι ∘ ·) (r.pull_test hT hC f a g m)
  replace b2 := (fun h => (b2 h).2) (by
    refine (congrArg _ ?_).mpr (r.isTest hT hC hM ne cond (B.ι ∘ f) a)
    exact funext fun z => by simp only [Ray.test, Function.comp_apply, apply_dite B.ι, map_zero]) 1 one
  let ψ : grp F →* ℂ_[p] := ⟨⟨fun g => t.eta g, vη.char.one⟩, fun a b => vη.char.mul a a.2 b b.2⟩
  obtain ⟨g, hg⟩ : B.ι (a.prod fun v n => (TateFactors.fr η v : ℂ) ^ n) ∈ MonoidHom.mrange ψ := by
    rw [Finsupp.prod, map_prod]
    refine prod_mem ((place_surjective_of_field F).forall.2 fun v s => ?_)
    have n : v ∉ S := fun c => Finsupp.mem_support_iff.1 s (pR a ma _ ⟨v, c, rfl⟩)
    have ne := mt (hS.above v) n
    obtain ⟨φ, c, -⟩ := frob v n
    refine ⟨⟨φ, c.1⟩ ^ a (pl F v), ?_⟩
    rw [map_zpow, map_zpow₀]
    exact congrArg (· ^ a (pl F v)) (vη.frob ne ((vη.unr_iff ne).2 fun i m => h.isEta.char.unr v ne i (le m)) c (SymplecticTransfer.norm_unif _))
  generalize heckeSeq F t σ _ j = x at b1 ⊢
  generalize Θ _ = z at b1 b2 ⊢
  have b3 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max b1 b2)
  rw [sub_add_cancel, mul_one] at b3
  rw [← hg, ← sub_add_sub_cancel _ x, ← sub_one_mul]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((norm_mul_le_of_le (near g (le g.2)).le b3).trans_eq (div_mul_cancel₀ _ M0.ne')) b1)

end ArtinSoluble.C.Zeta
