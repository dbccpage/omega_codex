import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.OrdinaryMainConjecture
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.FunctionalEquationInterpolation
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.KatzFunctionalEquation

open ArtinSoluble ArtinSoluble.C ArtinSoluble.C.Ord
open Ultra (HasLim hasLim_const_iff)
open ArtinSoluble.Z (WittSubring IsFn IsFnSeq IsSetSeq)
open Mix Wt0 Iwasawa System Filter Topology Lines
open ArtinSoluble.Z (Twist Coords)
open PadicHodge (Qp)
open ArtinAllFieldsProofs.C (Seq1 RankOneKatzMeasure)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {K : LimitField p} {T : Set (Place p)}

theorem functional_equation_coefficient_rank_one {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W]
    [Coef p W] (star : Bool) {π : ℕ → Z.Form} (z : RankOneKatzMeasure B) (s : Seq1 B K π T)
    (hW : ∀ c : ℕ → WittSubring p, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (av : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1)
    (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (deep : ∀ w ∈ T \ pPlaces p, w.IsDeep K) {d}
    (hd : IsDagger (W := W) (K := K) (T := T) d) :
    ∃ θ θ', B.IsMeas star π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ ∧ B.IsMeas (!star) π T (algebraMap W _) 1 (toCl K.toSubgroup T) θ' ∧ Associated θ (d θ') := by
  have hT := s.level
  have hS := MixedFunctionalEquation.sq_spec hT.1
  have ht := Typ.good_katz B star
  have bar : (Typ.katz B star).bar = .katz B (!star) := by cases star <;> simp [Typ.bar, Typ.katz, Z.Base.type, Set.ext_iff]
  obtain ⟨k, crit, alg⟩ : ∃ k, (Typ.katz B star).Crit k ∧ IsAlg B B.E (Typ.katz B star).eta k :=
    ⟨_, fun g => by by_cases h : g ∈ (Typ.katz B star).Φ <;> simp [h], ht.isEta.alg⟩
  have crit' : (Typ.katz B (!star)).Crit (1 - k) := bar ▸ fun g => .trans (show 1 ≤ 1 - k g ↔ _ by omega) (crit g).not
  obtain ⟨θ, m, i⟩ := exists_interp1 z s hW av crit
  obtain ⟨θ', m', i'⟩ := exists_interp1 z s hW av crit'
  obtain ⟨u, I, hu, hI, i'⟩ := MixedFunctionalEquation.induct (K := K) (I := ∅) (fun U => ∃ u I, IsUnit u ∧ IsSetSeq U I ∧ Interp B (1 - k) (!star) π (u * θ') I)
    (by simpa using hT.1.diff hT.stable) (hT.1.diff (isLevel_pPlaces _).stable) (fun w _ => Crit.exists_seq K w)
    ⟨1, fun _ => ∅, isUnit_one, fun _ => (eventually_const (p := False)).symm, by rwa [one_mul]⟩ fun U v hU sub a n _ ⟨u, I, hu, hI, h⟩ =>
      (interp_step z s hW av crit' h hU hI (by rwa [Set.empty_union] at sub) a n (deep _ a)).elim fun r h =>
        ⟨r * u, _, h.1.mul hu, hI.union (s.field.prime v), mul_assoc r u θ' ▸ h.2⟩
  have eI := hI.unique (T' := fun m => MixedFunctionalEquation.sq T m \ {v | v.char = p}) fun v => by
    rw [Set.empty_union]; exact (and_congr (hS v) (setSeq_p.not_mem v)).trans eventually_and.symm
  have op : ∀ m, IsOpen ((π m).G : Set GQ) := fun m => (π m).K.fixingSubgroup_isOpen
  have lev := (ae_le s).and (Zeta.LimitFieldCharacters.ae_lev s.field hS hT)
  obtain ⟨c, fe⟩ := (lev.mono fun m h => (Subtype.exists' (p := (· ∈ WittSubring p))).1 (bex_def.2 (ht.val_functional_equation (I := B.P star) (op m) h.1 h.2 (B.isModulus star h.1 h.2.1 h.2.2).finT
    (B.isModulus star h.1 h.2.1 h.2.2).sub crit))).choice
  obtain ⟨y, fe'⟩ := (eventually_and.1 fe).2.choice
  obtain ⟨r, hr, H⟩ := exists_isUnit_hasLim_rank_one s hW (fun m => .single (y m) (c m)) ((fe.and fe').mono fun m h =>
    ⟨fun g a => Finset.mem_singleton.1 (Finsupp.support_single_subset a) ▸ h.2.1, by simpa using h.1.1⟩)
  suffices e : θ = r * d (u * θ') from ⟨θ, θ', m, m', by rw [e, map_mul, ← mul_assoc]; exact associated_unit_mul_left _ _ (hr.mul (hu.map d))⟩
  obtain ⟨η, e, pη, pe, eη, ee⟩ := exists_twists ht s.le_E mu
  have const : ∀ {χ : Twist K} {f k}, IsPt (pPlaces p) χ → IsAlg B B.E f k → Z.IsChar B.E {v | v.char = p} f →
      (∀ g, emb (χ g : Qp p) = algebraMap ℂ_[p] _ (f (toAbsoluteGalois p g))) → IsLim B T k χ π fun _ => f := fun pt a c e =>
    ⟨pt_mono pt hT.2, fun g h => by
      simp only [e]; exact hasLim_const_iff.2 ((c.cont.continuousAt (B.E.isOpen.mem_nhds (s.le_E _ h))).tendsto.comp (by rw [toAbsGaloisRat_ofSeq]; exact tendsto_ultralimit g)),
      lev.mono fun m ⟨le, l⟩ => ⟨c.cont.mono le, c.one, fun a x b y => c.mul a (le x) b (le y), fun v n i x => c.unr v (n ∘ l.above v) i (le x)⟩,
      lev.mono fun m h => a.res h.1 (op m)⟩
  have div : ∀ {χ ψ : Twist K} {X Y k l}, IsLim B T k χ π X → IsLim B T l ψ π Y → IsLim B T (k - l) (χ / ψ) π (X / Y) := fun {χ ψ X Y k l} a b => by
    refine ⟨pt_div a.pt b.pt, fun g h => ?_, (a.char.and b.char).mono fun m ⟨a, b⟩ =>
      ⟨a.cont.div b.cont fun g hg z => by simpa [b.one, z] using b.mul g hg _ (inv_mem hg), by simp [a.one, b.one],
        fun x hx y hy => by simp only [Pi.div_apply, a.mul x hx y hy, b.mul x hx y hy, div_mul_div_comm], fun v n i x y => by simp [a.unr v n i x y, b.unr v n i x y]⟩,
      (a.alg.and b.alg).mono fun m h => by simpa [div_eq_mul_inv, sub_eq_add_neg] using h.1.mul (h.2.zpow (-1))⟩
    beta_reduce
    rw [tdiv, div_eq_mul_inv (χ _), ← map_inv, Units.val_mul, map_mul]
    refine ((a.lim g h).mul (b.lim.of_eq g⁻¹ ⟨_, h⟩⁻¹ (map_inv _ _))).congr ((b.char.and ((s.field g).1 h)).mono fun m h => ?_)
    simp [div_eq_mul_inv, eq_inv_of_mul_eq_one_right ((h.1.mul _ h.2 _ (inv_mem h.2)).symm.trans (by rw [mul_inv_cancel, h.1.one]))]
  refine eq_of_twists hT (pt_mono pη hT.2) fun ψ pt fin => ?_
  obtain ⟨n, n0, pow⟩ := PointsOnArcs.fin_iff.1 fin
  replace pow : ∀ g, MixedFunctionalEquation.cc ψ g ^ n = 1 := fun g => by rw [← map_pow, MixedFunctionalEquation.cc_eq_one, map_pow, pow]
  obtain ⟨Y, ch, eY⟩ := Z.exists_charSeq (MixedFunctionalEquation.cc ψ) ((IsLocallyConstant.iff_continuous _).2 ((MixedFunctionalEquation.continuous_cc ψ).subtype_mk
    (p := (· ∈ Polynomial.nthRootsFinset n (1 : ℂ_[p]))) fun g => (Polynomial.mem_nthRootsFinset n0 _).2 (pow g)) |>.comp Subtype.val)
    (fun w hw g hg => MixedFunctionalEquation.cc_eq_one.2 (pt.unr w hw g hg)) s.field hS
  have pY : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, Y m g ^ n = 1 := Z.los_eventually_forall fun g h => (eY g ⟨_, (s.field g).2 h⟩ rfl).mono fun m e => e ▸ pow _
  have a := div (const pη alg ht.isEta.char fun g => congrArg (algebraMap ℂ_[p] (𝕌 p)) (eη g)) (l := 0)
    ⟨pt, .of_exact eY, ch, (ch.and pY).mono fun m h => .of_finite (op m) { h.1 with unr := by simp } n0 h.2⟩
  rw [sub_zero] at a
  generalize η / ψ = χ, (fun _ => (Typ.katz B star).eta) / Y = X at a ⊢
  have b := div (const pe (isAlg_cyc.res le_top B.E.isOpen) ⟨MixedFunctionalEquation.continuous_cyc.continuousOn, by simp [MixedFunctionalEquation.cyc_eq], by simp [MixedFunctionalEquation.cyc_eq],
    fun v n i _ h => by simp [MixedFunctionalEquation.cyc_eq, Cheb.padicCyclotomicCharacter_inertia (p := p) n h]⟩ fun g => (ee g).trans (by rw [MixedFunctionalEquation.cyc_eq]; rfl)) a
  have dual : ∀ x, ev T W χ (d x) = ev T W (e / χ) x := AlgHom.congr_fun (b.pt.eq_ev hT ((ev T W χ).comp d.toAlgHom) fun g => by
    change ev T W χ (d _) = _
    rw [hd, map_mul, AlgHom.commutes, Coef.zp, ← ee, ← map_inv, a.pt.ev_of hT]; simp [up, tdiv]; rfl)
  rw [map_mul, dual]
  refine (i χ X a).unique (((H k χ X a).mul (i' _ _ b)).congr ?_)
  filter_upwards [fe', eI, a.char, a.alg, modulus s star hS] with m fe eI ch al mod
  rw [Set.union_empty, fe.2 _ ch al, bar, Finsupp.sum_single_index (by simp), eI]
  congr 2
  refine (Set.union_subset mod.ConjugatePlaces_subset fun v h => ⟨h.1, fun a => h.2 (Z.char_of_mem_placesOf a)⟩).antisymm fun v h => or_iff_not_imp_left.2 fun n => ⟨h.1, fun c => ?_⟩
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace c
  have := h.2
  rw [Zeta.Flip.Join.mem_P] at n this
  clear * - n this; cases star <;> simp_all

open IsLocalRing in
theorem katzFE (z : RankOneKatzMeasure B) : KatzFE B := by
  intro W _ _ _ _ x c star K π T tr hT gd θ θ' d m m' hd
  have s : Seq1 B K π T := ⟨tr.le, tr.field, hT, tr.eventuallyIsPadicAvatar.mono fun _ h => h.rank⟩
  have := System.zpFinite hT
  have nu : ∀ g, ¬ IsUnit (d (of W g) - 1) := fun g => by rw [← map_one d, ← map_sub, isUnit_map_iff]; simp [Iwasawa.isUnit_iff (p := p)]
  have mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1 := fun g h => (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 fun u =>
    nu (toCl _ T ⟨g, h⟩) (by simpa [Iwasawa.isUnit_iff (p := p), hd ⟨g, h⟩] using u.map (algebraMap _ W)))
  obtain ⟨V, _, _, _, _, _, _, _, hV, surj⟩ := Mix.exists_coef_ultra (Z.WittSubring p).subtype Subtype.val_injective (fun a => Crit.wr_le_integers a.2)
    (fun a => ⟨fun u => le_antisymm (Crit.wr_le_integers a.2) (not_lt.1 (Z.WittSubring.not_isUnit · u)), fun e => Z.WittSubring.isUnit (mt Z.WittSubring.dvd_iff.1 e.not_lt)⟩)
    (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ Z.algebraMap_mem_wittSubring) fun _ => rfl
  obtain ⟨j, hj⟩ : ∃ j : V →+* W, ∀ a, x (j a) = algebraMap V _ a := by
    have : ∀ a, ∃ b, x b = algebraMap V _ a := fun a => (surj a).elim fun y h => (c.consts y).imp fun _ k => k.unique h
    choose j e using this
    refine ⟨⟨⟨⟨j, ?_⟩, ?_⟩, ?_, ?_⟩, e⟩ <;> intros <;> exact c.inj (by simp [e])
  obtain ⟨d₀, h₀⟩ := exists_dagger V mu hT
  obtain ⟨θ₀, θ₁, m₀, m₁, e⟩ := functional_equation_coefficient_rank_one star z s hV tr.eventuallyIsPadicAvatar mu (fun w h => (gd w h).1) h₀
  have up : ∀ {star θ θ₀}, B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ → B.IsMeas star π T (algebraMap V _) 1 (toCl K.toSubgroup T) θ₀ → θ = mapCoeff _ j θ₀ :=
    fun a b => ext_coeff fun U g => c.inj (by
      rw [coeff_proj_mapCoeff, hj, (isMeas_iff_coeff z s (.const 1) Z.unrOut_toCl).1 a, (isMeas_iff_coeff z s (.const 1) Z.unrOut_toCl).1 b])
  have zp : ∀ a : ℤ_[p], j (algebraMap _ _ a) = algebraMap _ _ a := fun a => c.inj (by rw [hj, Mix.Coef.zp, Zeta.MeasureMoments.map_algebraMap_padicInt c.lt])
  have comm := ringHom_ext' (p := p) (F := d.toRingHom.comp (mapCoeff _ j)) (F' := (mapCoeff _ j).comp d₀.toRingHom) (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (by simpa using nu) (by simp) ((toCl_surjective _ _).forall.2 fun g => by simp [hd g, h₀ g, zp])
  rw [up m m₀, up m' m₁, show d (mapCoeff _ j θ₁) = _ from RingHom.congr_fun comm θ₁]
  exact e.map (mapCoeff _ j)

end ArtinAllFieldsLemmas.KatzFunctionalEquation

theorem ArtinAllFieldsProofs.C.katzFunctionalEquationRankOne_holds : ArtinAllFieldsProofs.C.KatzFunctionalEquationRankOne := by
  unfold ArtinAllFieldsProofs.C.KatzFunctionalEquationRankOne
  intro p _ B z
  exact ArtinAllFieldsLemmas.KatzFunctionalEquation.katzFE z
