import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.EF.Setting
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {w : Place p} (D : Setting p)

theorem degOn_prime {E : ImagQuad p} (K : Fld E) {H : Subgroup (𝔾 p)} (l : K.G ≤ H) (h : w.D ≤ H) :
    K.degOn (w.prime H) = K.G.relIndex H := by
  obtain ⟨s, hs, e⟩ := Fld.exists_degOn_eq ((w.isPrimeSet_prime H).mono l)
  have r : IsReps K.G (w.prime H) fun v : s => v.1.place := ⟨fun v => (hs _).1 (by simp),
    fun v m => ⟨⟨_, (hs v).2 m⟩, K.prime_eq_iff.1 (by simp)⟩,
    fun i j g m e => Subtype.ext (by simpa only [Fld.prime_place] using (K.prime_eq_iff.2 ⟨g, m, e⟩).symm)⟩
  rw [e, ← r.sum_relIndex l, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun v _ => congrArg K.G.relIndex (left_eq_inf.2 fun x k => ?_)
  obtain ⟨g, m, e⟩ := r.mem v
  rw [← e, Place.mem_D_smul] at k
  simpa [mul_assoc] using mul_mem (mul_mem m (h k)) (inv_mem m)

theorem exists_sgn (t) (P : Prop) : ∃ g, D.sgn g = t ∧ (g ∈ D.E.E.toSubgroup ↔ P) := by
  obtain ⟨g, rfl⟩ := D.sgn_onto t
  by_cases h : g ∈ D.E.E.toSubgroup ↔ P
  · exact ⟨g, rfl, h⟩
  have : complexConjugation p ∉ D.E.E.toSubgroup := by simpa using D.E.complex 1
  exact ⟨g * complexConjugation p, by simp [D.sgn_F _ D.c_mem], by rw [Subgroup.mul_mem_iff_of_index_two D.E.index_eq]; tauto⟩

theorem sub_sgn {M : Type} [Group M] (f : (Fin 3 → ℤˣ) →* M) (o : Function.Surjective f) :
    letI H := (f.comp D.sgn).ker ⊓ D.E.E.toSubgroup
    D.K.G ≤ H ∧ (∀ w ∈ pPlaces p, w.D ≤ H) ∧ D.K.d = D.K.G.relIndex H * Nat.card M := by
  have l : D.K.G ≤ (f.comp D.sgn).ker ⊓ D.E.E.toSubgroup := fun g m => ⟨by simp [D.sgn_F g (D.K_le_F m)], D.K.le m⟩
  refine ⟨l, fun w h x m => ?_, ?_⟩
  · obtain ⟨g, -, rfl⟩ := D.B.exists_place h
    obtain ⟨s, rfl⟩ := D.B.mem_D.1 m
    exact ⟨by simp [D.sgn_dec], D.E_eq ▸ D.B.auxElement_mem_limitFieldOfE⟩
  have : D.E.E.toSubgroup.map (f.comp D.sgn) = ⊤ := eq_top_iff.2 <| o.forall.2 fun t _ =>
    let ⟨g, e, m⟩ := D.exists_sgn t True; ⟨g, m.2 trivial, congrArg f e⟩
  rw [Fld.d, ← Subgroup.relIndex_mul_relIndex _ _ _ l inf_le_right, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker, this, Subgroup.card_top]

theorem isStable_image (P : (Fin 3 → ℤˣ) → Prop) : IsStable D.F (D.B.place '' {g | P (D.sgn g)}) := by
  rintro x m _ ⟨g, h, rfl⟩
  exact ⟨g * x⁻¹, by simpa [D.sgn_F x m] using h, by simp [D.B.place_mul]⟩
theorem isStable_V : IsStable D.F D.V := D.isStable_image (· = 1)
theorem isStable_half : IsStable D.F D.half := D.isStable_image (· 0 = -1)

theorem degOn_half (P : Prop) {Z : Set (Place p)} (z : ∀ g, D.B.place g ∈ Z ↔ (g ∈ D.E.E.toSubgroup ↔ P)) :
    D.K.d = D.K.degOn (D.half ∩ Z) * 2 := by
  obtain ⟨l, d, e⟩ := D.sub_sgn (Pi.evalMonoidHom _ 0) (Function.surjective_eval 0)
  obtain ⟨g, s, m⟩ := D.exists_sgn (-1) P
  rw [e, ← degOn_prime D.K l (d _ (D.B.place_mem g))]
  refine congrArg₂ (D.K.degOn · * ·) (Set.ext fun w => ?_) (by simp)
  have k (x : 𝔾 p) : x • D.B.place g ∈ D.half ∩ Z ↔ D.sgn x 0 = 1 ∧ x ∈ D.E.E.toSubgroup := by
    conv_lhs => rw [← inv_inv x, ← D.B.place_mul]
    rw [Set.mem_inter_iff, z, D.place_mem_half, Subgroup.mul_mem_iff_of_index_two D.E.index_eq, m, inv_mem_iff]
    exact and_congr (by simp [s]) (by clear * -; tauto)
  refine ⟨fun ⟨x, m, e⟩ => e ▸ (k x).2 m, fun h => ?_⟩
  obtain ⟨x, rfl⟩ := Place.char_eq_iff.1 (Eq.trans (D.B.place_mem g) (D.half_subset h.1).symm)
  exact ⟨x, (k x).1 h, rfl⟩

theorem isBase {n : ℕ} (h : n ≤ 3 * D.N) : D.K.IsBase n D.half := by
  have a := D.degOn_half True (Z := D.E.P) fun g => by simp [D.place_mem_P]
  have b := D.degOn_half False (Z := D.E.ConjugatePlaces) fun g => by simp [ImagQuad.ConjugatePlaces, D.place_mem_P, D.B.place_mem]
  refine ⟨D.f1, fun w m => ?_, fun w m => ?_, D.half_subset, D.isStable_half.mono D.K_le_F, by omega, by omega, by omega⟩
  · exact le_trans (by gcongr) (D.le_locDeg D.L_le_K D.K_le_F m)
  obtain ⟨-, d, e⟩ := D.sub_sgn (.id _) Function.surjective_id
  rw [e, mul_comm]
  exact Nat.mul_le_mul (Subgroup.relIndex_le_of_le_right (d w m) Subgroup.FiniteIndex.index_ne_zero) (by simp)

end ArtinAllFields.EF.Setting
