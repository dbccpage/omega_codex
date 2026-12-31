import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Complexes.Axis
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.Anticyclotomic
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}

namespace Aux
omit [Fact p.Prime] in
theorem exists_comap {U : LimitField p} (h : IsFixedField U.toSubgroup) :
    ∃ M : Subgroup GQ, IsOpen (M : Set GQ) ∧ M.comap (toAbsoluteGalois p).toMonoidHom = U := by
  have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := U.toSubgroup) h
  refine ⟨_, ?_, e⟩
  rw [← ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage]
  have := U.isOpen
  change IsOpen (U.toSubgroup : Set (𝔾 p)) at this
  rwa [← e] at this

theorem toAbsGaloisRat_eq_one_or_mem_inertia (hw : w ∉ pPlaces p) (hg : g ∈ w.I) : toAbsoluteGalois p g = 1 ∨ ∃ v : QPlace, v.char ≠ p ∧ toAbsoluteGalois p g ∈ v.I := by
  by_cases hf : w.IsFixed
  · obtain ⟨v, hv, -, -, hI, -⟩ := hf.exists_qPlace
    exact .inr ⟨v, fun e => hw (hv.trans (by rw [e])), hI.mapsTo hg⟩
  · exact .inl (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hf hg)

theorem isComplexConjugation_conj₇ : GQ.IsComplexConjugation Qb.conj := by
  let _ := Qb.toC.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨Qb.toC, Classical.epsilon_spec (p := fun c : GQ => ∀ x, Qb.toC (c x) = starRingEnd ℂ (Qb.toC x))
    ⟨(Complex.conjAe.restrictScalars ℚ).restrictNormal Qb, AlgEquiv.restrictNormal_commutes _ Qb⟩⟩

theorem isComplexConjugation_iff {c : GQ} : GQ.IsComplexConjugation c ↔ ∃ s : GQ, c = s * Qb.conj * s⁻¹ := by
  obtain ⟨j, hj⟩ := isComplexConjugation_conj₇
  constructor
  · rintro ⟨ι, h⟩
    obtain ⟨s, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) j ι (Subsingleton.elim _ _)
    refine ⟨s, AlgEquiv.ext fun x => s.symm.injective (j.injective ((h x).trans ?_))⟩
    simp [hj]
  · rintro ⟨s, rfl⟩
    exact ⟨j.comp (s.symm : Qb →+* Qb), fun x => by simp [hj]⟩
end Aux

theorem local_rank (hw : w ∈ pPlaces p) {n : ℕ} (hn : n ≤ 2 * p) :
    ∃ (g : Fin n → D.GK) (a : Fin n → D.Γ →ₜ* Multiplicative ℤ_[p]),
      (∀ i, (g i : 𝔾 p) ∈ w.I) ∧ ∀ i j, a i (D.toΓ (g j)) = 1 ↔ i ≠ j := by
  obtain ⟨F, -, eF⟩ := Aux.exists_comap (U := D.F) fun g h => D.K_le_F (D.K_fixed g h)
  obtain ⟨M, hM, eM⟩ := Aux.exists_comap (U := D.kF) fun g h => D.K_le_kF (D.K_fixed g h)
  have mF : ∀ g, toAbsoluteGalois p g ∈ F ↔ g ∈ D.F := SetLike.ext_iff.1 eF
  have mM : ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ D.F ∧ g ∈ D.E.E := SetLike.ext_iff.1 eM
  obtain ⟨v, hv, -, hD, hI, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨p, hw⟩
  have hvp : v.char = p := Filter.Germ.const_inj.1 (hv.symm.trans hw)
  have hK : ∀ x ∈ w.D, x ∈ D.F → x ∈ D.K := fun x a b => D.K1_le_K (D.K1_split w hw ⟨a, b⟩)
  obtain ⟨g, a, h1, h2, h3, h4⟩ := ClassicalResults.anticyclotomic_rank (p := p) (F := F) (n := n) hM
    ((toAbsGaloisRat_surjective (p := p)).forall.2 fun x h => (mF x).2 ((mM x).1 h).1)
    (Subgroup.relIndex_eq_two_iff.2 ⟨_, (mF _).2 D.c_mem_F, (toAbsGaloisRat_surjective (p := p)).forall.2 fun x hx => by
      have hx := (mF x).1 hx
      have e : x * D.c ∈ D.E.E ↔ (x ∈ D.E.E ↔ D.c ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
      rw [← map_mul, mM, mM, e]
      simp [hx, mul_mem hx D.c_mem_F, D.c_notMem_E]⟩)
    (fun c hc => by
      obtain ⟨s, rfl⟩ := Aux.isComplexConjugation_iff.1 hc
      have : s * Qb.conj * s⁻¹ = toAbsoluteGalois p (ofAbsGaloisRat p s * complexConjugation p * (ofAbsGaloisRat p s)⁻¹) := by simp [complexConjugation]
      rw [this, mF, mM]
      exact ⟨D.F_real _, fun h => D.E.complex _ h.2⟩) hvp
    (by
      rintro y ⟨hy, hF⟩
      obtain ⟨x, hx, rfl⟩ := hD.surjOn hy
      exact (mM x).2 (D.K_le_kF (hK x hx ((mF x).1 hF))))
    (by
      have : v.D = w.D.map (toAbsoluteGalois p).toMonoidHom := SetLike.ext' hD.image_eq.symm
      rw [this, ← Subgroup.relIndex_comap, eM]
      refine hn.trans ((D.le_locDeg w hw).trans (congrArg Subgroup.index ?_).le)
      ext x
      exact ⟨fun h => D.K_le_kF h, fun h => hK x x.2 h.1⟩)
  let r : D.GK →ₜ* M := ⟨((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict M fun x => (mM _).2 (D.K_le_kF x.2),
    ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have ha : ∀ i, IsAnticyclotomicChar D.K.toSubgroup D.c (pPlaces p) fun x => (a i (r x)).toAdd := fun i => by
    refine ⟨((a i).comp r).continuous, fun _ _ => by simp, fun u hu x hx => ?_, fun x y e =>
      h3 i _ ((mF _).2 D.c_mem_F) (fun h => D.c_notMem_E ((mM _).1 h).2) (r x) (r y) ?_⟩
    · rcases Aux.toAbsGaloisRat_eq_one_or_mem_inertia hu hx with e | ⟨z, hz, e⟩
      · rw [show r x = 1 from Subtype.ext e]; simp
      · exact h4 i z (fun s _ e => hz (by rw [← e, QPlace.char_smul, hvp])) (r x) e
    · change toAbsoluteGalois p y = _ * toAbsoluteGalois p x * _
      simp [e]
  have hg : ∀ j, ∃ x : D.GK, (x : 𝔾 p) ∈ w.I ∧ r x = g j := fun j => by
    obtain ⟨x, hx, e⟩ := hI.surjOn (h1 j)
    exact ⟨⟨x, hK x (w.I_le_D hx) ((mM x).1 (e ▸ (g j).2)).1⟩, hx, Subtype.ext e⟩
  choose x hx e using hg
  refine ⟨x, fun i => ⟨QuotientGroup.lift _ ((a i).comp r).toMonoidHom fun y hy => mem_torKer.1 hy _ (ha i),
    continuous_quot_lift _ ((a i).comp r).continuous⟩, hx, fun i j => ?_⟩
  rw [← h2, ← e]; rfl

end ArtinSoluble.R.Setting
