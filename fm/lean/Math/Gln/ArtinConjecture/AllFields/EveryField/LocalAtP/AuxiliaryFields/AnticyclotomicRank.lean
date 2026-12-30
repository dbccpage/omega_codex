import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Anticyclotomic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem cont_of_eq {S : Subgroup (𝔾 p)} {f : 𝔾 p → ℤ_[p]} (φ : S → ℤ_[p]) (hφ : Continuous φ)
    (h : ∀ y : S, f y = φ y) : ContinuousOn f S :=
  continuousOn_iff_continuous_restrict.2 ((continuous_congr fun y => h y).2 hφ)

theorem exists_local (D : Setting p) {w : Place p} (hw : w ∈ pPlaces p) (hs : ∀ x ∈ w.D, x ∈ D.F → x ∈ D.E.E) {n : ℕ}
    (hn : n ≤ D.k.toSubgroup.relIndex w.D) : ∃ (g : Fin n → 𝔾 p) (a : Fin n → 𝔾 p → ℤ_[p]),
      (∀ i, g i ∈ w.I ∧ g i ∈ D.F ∧ g i ∈ D.E.E) ∧ (∀ i j, a i (g j) = 0 ↔ i ≠ j) ∧ (∀ i, Anti D D.F ∅ (a i)) ∧
      (∀ i x, ¬ (x ∈ D.F ∧ x ∈ D.E.E) → a i x = 0) ∧
      ∀ i (u : Place p), u ∉ w.prime D.F.toSubgroup → ∀ x, x ∈ u.I → a i x = 0 := by
  have fixk : IsFixedField D.k.toSubgroup := fun g h => ⟨D.galois.le (D.fixed g h), D.L₀_le_E (D.fixed g h)⟩
  have fixF : IsFixedField D.F.toSubgroup := fun g h => D.galois.le (D.fixed g h)
  obtain ⟨F, -, eF⟩ := R.Setting.Aux.exists_comap (U := D.F) fixF
  obtain ⟨M, hM, eM⟩ := R.Setting.Aux.exists_comap (U := D.k) fixk
  have mF : ∀ g, toAbsoluteGalois p g ∈ F ↔ g ∈ D.F := SetLike.ext_iff.1 eF
  have mM : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ D.F ∧ g ∈ D.E.E := fun g => (SetLike.ext_iff.1 eM g).trans Iff.rfl
  have cF : complexConjugation p ∈ D.F := by simpa using D.real 1
  have cE : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1
  obtain ⟨v, hv, ⟨g₀, hg₀, hw₀⟩, hD, hI, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
  have hvp : v.char = p := Filter.Germ.const_inj.1 (hv.symm.trans hw)
  obtain ⟨g, a, h1, h2, h3, h4⟩ := ClassicalResults.anticyclotomic_rank (p := p) (F := F) (n := n) hM
    ((toAbsGaloisRat_surjective (p := p)).forall.2 fun x h => (mF x).2 ((mM x).1 h).1)
    (Subgroup.relIndex_eq_two_iff.2 ⟨_, (mF _).2 cF, (toAbsGaloisRat_surjective (p := p)).forall.2 fun x hx => by
      have hx := (mF x).1 hx
      have e : x * complexConjugation p ∈ D.E.E ↔ (x ∈ D.E.E ↔ complexConjugation p ∈ D.E.E) :=
        Subgroup.mul_mem_iff_of_index_two D.E.index_eq
      rw [← map_mul, mM, mM, e]
      simp [hx, mul_mem hx cF, cE]⟩)
    (fun c hc => by
      obtain ⟨s, rfl⟩ := R.Setting.Aux.isComplexConjugation_iff.1 hc
      have : s * Qb.conj * s⁻¹ = toAbsoluteGalois p (ofAbsGaloisRat p s * complexConjugation p * (ofAbsGaloisRat p s)⁻¹) := by simp [complexConjugation]
      rw [this, mF, mM]
      exact ⟨D.real _, fun h => D.E.complex _ h.2⟩) hvp
    (by
      rintro y ⟨hy, hF⟩
      obtain ⟨x, hx, rfl⟩ := hD.surjOn hy
      exact (mM x).2 ⟨(mF x).1 hF, hs x hx ((mF x).1 hF)⟩)
    (by
      have : v.D = w.D.map (toAbsoluteGalois p).toMonoidHom := SetLike.ext' hD.image_eq.symm
      rw [this, ← Subgroup.relIndex_comap, eM]
      exact hn)
  have hg : ∀ j, ∃ x, x ∈ w.I ∧ (x ∈ D.F ∧ x ∈ D.E.E) ∧ toAbsoluteGalois p x = g j := fun j => by
    obtain ⟨x, hx, e⟩ := hI.surjOn (h1 j)
    exact ⟨x, hx, (mM x).1 (e ▸ (g j).2), e⟩
  choose x hx hxk e using hg
  let b : Fin n → 𝔾 p → ℤ_[p] := fun i y => if hy : y ∈ D.F ∧ y ∈ D.E.E then (a i ⟨toAbsoluteGalois p y, (mM y).2 hy⟩).toAdd else 0
  have hb : ∀ i y (hy : y ∈ D.F ∧ y ∈ D.E.E), b i y = (a i ⟨toAbsoluteGalois p y, (mM y).2 hy⟩).toAdd := fun i y hy => dif_pos hy
  have hb' : ∀ i y, ¬ (y ∈ D.F ∧ y ∈ D.E.E) → b i y = 0 := fun i y hy => dif_neg hy
  clear_value b
  have unr : ∀ i (u : Place p), u ∉ pPlaces p → ∀ y, y ∈ u.I → b i y = 0 := fun i u hu y hyI => by
    by_cases hy : y ∈ D.F ∧ y ∈ D.E.E
    · rw [hb i y hy]
      rcases R.Setting.Aux.toAbsGaloisRat_eq_one_or_mem_inertia hu hyI with e | ⟨z, hz, e⟩
      · rw [show (⟨toAbsoluteGalois p y, (mM y).2 hy⟩ : M) = 1 from Subtype.ext e, map_one, toAdd_one]
      · rw [h4 i z (fun s _ e' => hz (by rw [← e', QPlace.char_smul, hvp])) _ e, toAdd_one]
    · exact hb' i y hy
  have unr' : ∀ i (u : Place p), u ∉ w.prime D.F.toSubgroup → ∀ y, y ∈ u.I → b i y = 0 := fun i u hu y hyI => by
    by_cases hup : u ∈ pPlaces p
    · by_cases hy : y ∈ D.F ∧ y ∈ D.E.E
      · obtain ⟨v', -, ⟨g', hg', hu'⟩, -, hI', -⟩ := Place.IsFixed.exists_qPlace (w := u) ⟨p, hup⟩
        rw [hb i y hy]
        refine (congrArg Multiplicative.toAdd (h4 i v' (fun s hs e => hu ?_) _ (hI'.mapsTo hyI))).trans toAdd_one
        refine ⟨g' * ofAbsGaloisRat p s * g₀⁻¹, mul_mem (mul_mem (fixF _ hg') ((mF _).1 (by rwa [toAbsGaloisRat_ofAbsGaloisRat])))
          (inv_mem (fixF _ hg₀)), ?_⟩
        rw [hw₀, mul_smul, mul_smul, inv_smul_smul,
          show ofAbsGaloisRat p s • Place.ofQ p v = Place.ofQ p (s • v) from Place.ofSeq_smul _ _, e, ← hu']
      · exact hb' i y hy
    · exact unr i u hup y hyI
  have nE : (D.E.E.toSubgroup).Normal := Subgroup.normal_of_index_eq_two D.E.index_eq
  refine ⟨x, b, fun i => ⟨hx i, hxk i⟩, fun i j => ?_, fun i => ⟨?_, ?_, ?_, ?_⟩, hb', unr'⟩
  · rw [hb i _ (hxk j), ← h2 i j, show (⟨toAbsoluteGalois p (x j), _⟩ : M) = g j from Subtype.ext (e j)]
    exact toAdd_eq_zero
  · intro y hy z hz
    have hy' := Subgroup.mem_inf.1 hy
    have hz' := Subgroup.mem_inf.1 hz
    have hyz : y * z ∈ D.F ∧ y * z ∈ D.E.E := ⟨mul_mem hy'.1 hz'.1, mul_mem hy'.2 hz'.2⟩
    rw [hb i _ hyz, hb i _ hy', hb i _ hz',
      show (⟨toAbsoluteGalois p (y * z), (mM _).2 hyz⟩ : M) = ⟨toAbsoluteGalois p y, (mM y).2 hy'⟩ * ⟨toAbsoluteGalois p z, (mM z).2 hz'⟩ from
        Subtype.ext (map_mul _ _ _), map_mul, toAdd_mul]
  · exact cont_of_eq (fun y => (a i ⟨toAbsoluteGalois p y.1, (mM y.1).2 (Subgroup.mem_inf.1 y.2)⟩).toAdd)
      (continuous_toAdd.comp ((a i).continuous.comp (((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _)))
      fun y => hb i y.1 (Subgroup.mem_inf.1 y.2)
  · intro y hy
    have hy' := Subgroup.mem_inf.1 hy
    have hc : complexConjugation p * y * (complexConjugation p)⁻¹ ∈ D.F ∧ complexConjugation p * y * (complexConjugation p)⁻¹ ∈ D.E.E :=
      ⟨mul_mem (mul_mem cF hy'.1) (inv_mem cF), nE.conj_mem _ hy'.2 _⟩
    rw [hb i _ hc, hb i _ hy', h3 i (toAbsoluteGalois p (complexConjugation p)) ((mF _).2 cF) (fun h => cE ((mM _).1 h).2)
      ⟨toAbsoluteGalois p y, (mM y).2 hy'⟩ ⟨_, (mM _).2 hc⟩ (by simp only [map_mul, map_inv]), toAdd_inv]
  · intro u hu y _ hyI
    exact unr i u (fun h => hu (Or.inl h)) y hyI

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
