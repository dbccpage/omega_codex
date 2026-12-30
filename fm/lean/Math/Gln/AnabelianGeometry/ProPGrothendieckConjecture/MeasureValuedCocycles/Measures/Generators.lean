import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]

theorem dense_closure_pair_of_isFreeProPOnPair {a b : P} (h : Fr p a b) : Dense (Subgroup.closure {a, b} : Set P) := by
  rw [dense_iff_inter_open]
  rintro O hO ⟨g, hg⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hO.preimage (continuous_const_mul g)) (by simpa using hg)
  have hfin : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨e, he⟩ := h.1 U.toOpenSubgroup
  have hD : IsPGroup p (P ⧸ U.toSubgroup) := IsPGroup.of_card (n := e) he
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (P ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  let H := (Subgroup.closure {a, b}).map q
  obtain ⟨t, ⟨h1, h2, h3⟩, -⟩ := h.2 H (hD.to_subgroup H) ⟨q a, Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))⟩
    ⟨q b, Subgroup.mem_map_of_mem _ (Subgroup.subset_closure (by simp))⟩
  have := (h.2 _ hD (q a) (q b)).unique (y₁ := H.subtype.comp t) (y₂ := q)
    ⟨h1.comp H.subtype, by simp [h2], by simp [h3]⟩ ⟨hq, rfl, rfl⟩
  have hm : q g ∈ H := by rw [← this]; exact (t g).2
  obtain ⟨k, hk, hkg⟩ := hm
  refine ⟨k, ?_, hk⟩
  have : g⁻¹ * k ∈ U.toSubgroup := QuotientGroup.eq.1 hkg.symm
  simpa using hU this

theorem exists_continuousHom_padicInt_of_isFreeProPOnPair {a b : P} (h : Fr p a b) (u v : ℤ_[p]) :
    ∃ e : P →ₜ* Multiplicative ℤ_[p], e a = ofAdd u ∧ e b = ofAdd v := by
  have hD : ∀ k, IsPGroup p (Multiplicative (ZMod (p ^ k))) := fun k => IsPGroup.of_card (n := k) (by simp)
  have H := fun k => h.2 _ (hD k) (ofAdd (PadicInt.toZModPow k u)) (ofAdd (PadicInt.toZModPow k v))
  choose t ht using fun k => (H k).exists
  have hc : ∀ g k k' (hk : k ≤ k'), ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (toAdd (t k' g)) = toAdd (t k g) := by
    intro g k k' hk
    have := (H k).unique (y₁ := (AddMonoidHom.toMultiplicative
      (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k))).toAddMonoidHom).comp (t k')) (y₂ := t k)
      ⟨(ht k').1.comp _, by simp [(ht k').2.1, PadicInt.cast_toZModPow _ _ hk],
        by simp [(ht k').2.2, PadicInt.cast_toZModPow _ _ hk]⟩ (ht k)
    rw [← this]; rfl
  choose f hf using fun g => exists_padicInt_of_compatible_residues₂ (fun k => toAdd (t k g)) (hc g)
  have hcont : Continuous f := continuous_of_isLocallyConstant_toZModPow₂ f fun k => by
    simp only [hf]; exact (ht k).1.comp toAdd
  refine ⟨⟨MonoidHom.mk' (fun g => ofAdd (f g)) fun g g' => ?_, continuous_ofAdd.comp hcont⟩, ?_, ?_⟩
  · rw [← ofAdd_add]; congr 1
    exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf]
  · change ofAdd (f a) = _; congr 1
    exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf, (ht k).2.1]
  · change ofAdd (f b) = _; congr 1
    exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf, (ht k).2.2]

theorem free_pair_existence : FreePairExistence := by
  intro p _ P _ _ _ x y h
  obtain ⟨ex, h1, h2⟩ := exists_continuousHom_padicInt_of_isFreeProPOnPair h 1 0
  obtain ⟨ey, h3, h4⟩ := exists_continuousHom_padicInt_of_isFreeProPOnPair h 0 1
  have hid : ∀ (e : P →ₜ* Multiplicative ℤ_[p]) (c : Multiplicative ℤ_[p] →ₜ* P), e (c (ofAdd 1)) = ofAdd 1 → ∀ t, e (c t) = t :=
    fun e c H t => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.comp c).toMonoidHom (MonoidHom.id _) (e.comp c).continuous_toFun continuous_id H) t
  have hz : ∀ (e : P →ₜ* Multiplicative ℤ_[p]) (c : Multiplicative ℤ_[p] →ₜ* P), e (c (ofAdd 1)) = ofAdd 0 → ∀ t, e (c t) = 1 :=
    fun e c H t => DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.comp c).toMonoidHom 1 (e.comp c).continuous_toFun continuous_const H) t
  exact ⟨⟨x, y, ex, ey, h, dense_closure_pair_of_isFreeProPOnPair h, hid _ _ h1, hz _ _ h2, hz _ _ h3, hid _ _ h4⟩, rfl, rfl⟩
end ProPGrothendieck.MeasureValuedCocycles
