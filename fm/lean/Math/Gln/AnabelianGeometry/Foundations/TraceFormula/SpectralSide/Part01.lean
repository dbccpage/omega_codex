import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.RankOne
import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TrivialCharacter
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
open DegreeCharacterDensity

theorem spectralSide_lemma_of_reciprocity : E0 → PointsAreDegreeOnePlaces → Rec → B3 := by
  intro hE hP hR l _ ka K _ _ _ C _ S j sq h hl hs X ⟨c, d, hc, ρ, cont, ⟨E, fE, mE⟩, unr⟩ T hT hX rfl rfl hfin S'
  have h' : IsAdmissibleCurveCoordinates (ExtensionChart₂ C X) X.kb S' := extensionChart_ok hE h hX
  obtain ⟨e⟩ := nonempty_algClosure_algEquiv hX
  obtain ⟨-, hn, -, -, -, hu, hx⟩ := hE ka K X ℚ 1 hX le_rfl
  let φ : ConstantExtensionFixingSubgroup (ExtensionChart₂ C X) 1 →* ConstantExtensionFixingSubgroup C X.n := ((GaloisRestrictHom e).comp (Subgroup.subtype _)).codRestrict _ (galoisRestrictHom_mem e)
  have cφ : Continuous φ := ((continuous_galoisRestrictHom e).comp continuous_subtype_val).subtype_mk _
  let R : Sys (ExtensionChart₂ C X) l S' := ⟨1, 1, le_rfl, MonoidHom.mk' (fun g => ρ (φ g)⁻¹) fun a b => by rw [map_mul, _root_.mul_inv_rev, map_mul, gl_one_mul_comm],
    fun a b => (cont a b).comp cφ.inv, ⟨E, fE, fun g => mE _⟩, fun s a b g c => by
      obtain ⟨s, rfl⟩ := comapValuationSubring_surjective e s
      have := unr s (fun t => a ((comapValuationSubring_eq_top_iff e s).2 t)) (by rwa [← below_comapValuationSubring_comap e]) (φ g) (inertAt_galoisRestrictHom e s _ c)
      simp [this]⟩
  refine ⟨R.sat X.kb, hR l X.kb X.L _ S' j _ h' hl (by rw [← pow_mul, mul_comm, pow_mul, hs, pow_mul]; push_cast; rfl) R rfl rfl
    (hfin.subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)), fun A A' hB n h1 => ?_⟩
  set ta : Sys C l S := ⟨X.n, 1, hc, ρ, cont, ⟨E, fE, mE⟩, unr⟩
  have key : ∀ z ∈ RationalChartPoints (ExtensionChart₂ C X) S' n, ∀ s (V : P X.kb X.L), ValuationLiesOverPoint (ExtensionChart₂ C X) s z → below s = V.1 →
      A.av C (X.n * n) (e ∘ z) * ta.tr (X.n * n) (e ∘ z) = psm ((A'.mul (R.sat X.kb).inv) V) (n / V.deg) := fun z hz s V a b => by
    obtain ⟨m, rfl⟩ := (ncard_rationalChartPoints_over_place hE hP h' h1 V).1 z hz s a b
    obtain ⟨g, g1, g2⟩ := exists_frobenius_satake_eq_charpoly_roots h' R rfl b
    obtain ⟨s, rfl⟩ := comapValuationSubring_surjective e s
    have a' := (ov_extensionChart_comap_iff e s z).1 a
    have z' := (mem_xq_extensionChart_iff e _ z).1 hz
    obtain ⟨x, o, -⟩ := (hu V).1
    have bx : below s = x.1 := by rw [← below_comapValuationSubring_comap e, b]; exact o
    have g3 := FrobeniusValuationPowers.fr_pow _ _ _ _ (frobenius_galoisRestrictHom e s _ g1) m (Nat.pos_of_ne_zero (by rintro rfl; simp at h1))
    have e1 := ((hx x).2.1 _ o).1
    have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_left X.n x.deg)
    have e3 : X.n * (V.deg * m) / x.deg = X.n / Nat.gcd X.n x.deg * m := Nat.div_eq_of_eq_mul_left (one_le_place_deg₃ h x) (by
      generalize X.n / Nat.gcd X.n x.deg = a at *
      generalize Nat.gcd X.n x.deg = g at *
      rw [← e1, ← e2]; ring)
    rw [sat_av_eq_psm h A _ a' bx, Sys.tr, ev_eq h ta z' a' (φ g ^ m) (by rw [← mul_assoc, ← mul_assoc]; exact g3), Nat.mul_div_cancel_left _ (one_le_place_deg₃ h' V), e3, ← powerSum_map_pow,
      ← hB x (by rw [hT, ← bx]; exact off h z' a') V o]
    have t1 := roots_charpoly_gl_one (ρ (φ g ^ m)⁻¹)
    have t2 : R.sat X.kb V = _ := g2.trans (roots_charpoly_gl_one (ρ (φ g⁻¹)⁻¹))
    erw [t1]
    simp only [Sat.mul, Sat.inv, t2, psm, Multiset.map_singleton, Multiset.bind_singleton, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right,
      Multiset.sum_singleton, map_inv, map_pow, inv_inv, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, _root_.inv_pow]
  have sj : ∀ z : ClosureCoordinateTuple C, ∃ z' : Fin C.m → Cl X.L, e ∘ z' = z := fun z => ⟨e.symm ∘ z, by ext; simp⟩
  refine ⟨Eq.trans ?_ (finsum_points_eq_finsum_places hE hP h' h1 _ _ key), fun z hz => ?_⟩
  · refine (finsum_mem_eq_of_bijOn (fun z => e ∘ z) ⟨fun z hz => (mem_xq_extensionChart_iff e _ z).1 hz, fun z _ z' _ t => funext fun i => e.injective (congrFun t i), fun z hz => ?_⟩ fun _ _ => rfl).symm
    obtain ⟨z, rfl⟩ := sj z
    exact ⟨z, (mem_xq_extensionChart_iff e _ z).2 hz, rfl⟩
  · obtain ⟨z, rfl⟩ := sj z
    have hz' := (mem_xq_extensionChart_iff e _ z).2 hz
    obtain ⟨s, a, b⟩ := hz'.1
    obtain ⟨V, hV⟩ := exists_place_below_eq h' a.1
    exact ⟨V, hV ▸ b, (ncard_rationalChartPoints_over_place hE hP h' h1 V).1 z hz' s a hV, key z hz' s V a hV⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
