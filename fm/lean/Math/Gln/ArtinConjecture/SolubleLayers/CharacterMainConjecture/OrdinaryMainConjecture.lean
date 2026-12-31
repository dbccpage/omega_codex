import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzFunctionalEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Cochains

namespace ArtinSoluble.C
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p}

open Iwasawa IsLocalRing in
theorem Ord.fe (z : Z.OneFormMeasureTheorem B) : KatzFE B := by
  intro W _ _ _ _ x c star K π T tr hT gd θ θ' d m m' hd
  have s : Z.Seq B K π T := ⟨z, tr.le, tr.field, hT⟩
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
  obtain ⟨θ₀, θ₁, m₀, m₁, e⟩ := functionalEquation_coefficient star s hV tr.eventuallyIsPadicAvatar mu (fun w h => (gd w h).1) h₀
  have up : ∀ {star θ θ₀}, B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ → B.IsMeas star π T (algebraMap V _) 1 (toCl K.toSubgroup T) θ₀ → θ = mapCoeff _ j θ₀ :=
    fun a b => ext_coeff fun U g => c.inj (by
      rw [coeff_proj_mapCoeff, hj, (s.isMeas_iff_coeff (.const 1) Z.unrOut_toCl).1 a, (s.isMeas_iff_coeff (.const 1) Z.unrOut_toCl).1 b])
  have zp : ∀ a : ℤ_[p], j (algebraMap _ _ a) = algebraMap _ _ a := fun a => c.inj (by rw [hj, Mix.Coef.zp, Zeta.MeasureMoments.map_algebraMap_padicInt c.lt])
  have comm := ringHom_ext' (p := p) (F := d.toRingHom.comp (mapCoeff _ j)) (F' := (mapCoeff _ j).comp d₀.toRingHom) (maximalIdeal _) (PComplete.mem_maximalIdeal p _)
    (by simpa using nu) (by simp) ((toCl_surjective _ _).forall.2 fun g => by simp [hd g, h₀ g, zp])
  rw [up m m₀, up m' m₁, show d (mapCoeff _ j θ₁) = _ from RingHom.congr_fun comm θ₁]
  exact e.map (mapCoeff _ j)

theorem c01 (h : B.IsStd) (z : Z.OneFormMeasureTheorem B) : KatzTypeMainConjecture B :=
  ImportsOrd.c01 ⟨B.odd, z, fun s => Zeta.hasCochains h (Typ.good_katz B s) (Typ.isStd_katz h s), Ord.fe z⟩

end ArtinSoluble.C
