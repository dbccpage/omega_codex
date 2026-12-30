import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Steps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting

noncomputable section
namespace ArtinSoluble.L.Fam.LevelDescent₂
open IsLocalRing Polynomial

variable {p : ℕ} [Fact p.Prime] {G H A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A] {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H}

theorem good_inf {D : R.Setting p} {L : LimitField p} (le : L ≤ D.K) {S : Set (Place p)} (hS : pPlaces p ⊆ S) {w} (h : D.Good w) {φ : L.toSubgroup}
    (hφ : w.IsFrob L φ) : ¬ IsOfFinOrder (toCl _ S φ) := fun f => by
  obtain ⟨n, n0, e⟩ := ((Cl.map (K := D.K.toSubgroup) le hS).toMonoidHom.isOfFinOrder f).exists_pow_eq_one
  have k (g : D.GK) (e : toCl _ (pPlaces p) g = 1) : D.toΓ g = 1 := (congrArg (Tor.ofCl _ D.c _) e).trans (map_one _)
  have sub := hφ.D_le (H := D.toΓ.toMonoidHom.ker.map (Subgroup.subtype _))
    (D.K.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage D.toΓ.continuous))
    (fun g m => ⟨⟨g, le m.2⟩, k _ (Z.unrOut_toCl w h.1 _ m.1), rfl⟩)
    ⟨⟨φ, le φ.2⟩, by_contra fun ne => ((D.goodElt_pow (le φ.2) n0.ne').2 ⟨_, ne⟩).2 (k (⟨φ, le φ.2⟩ ^ n) (by rwa [map_pow, ← FamilyComparison.map_toCl le hS])), rfl⟩
  obtain ⟨g, m, good⟩ := h.2
  obtain ⟨j, j0, -, hj⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  obtain ⟨x, a, b⟩ := sub ⟨pow_mem m j, hj⟩
  exact (b ▸ (D.goodElt_pow good.1 j0.ne').2 good).2 a

theorem map_twist (k : E.IsHom E' φ) (η : G →* Aˣ) (hη) (η' : H →* Aˣ) (hη') (e : ∀ g, η' (φ g) = η g) (x) :
    Edge.map k (.id A) (E.twist η hη x) = E'.twist η' hη' (Edge.map k (.id A) x) := by
  suffices (E'.twist η' hη').comp (Edge.map k (.id A)) = (Edge.map k (.id A)).comp (E.twist η hη) from (RingHom.congr_fun this x).symm
  have := Iwasawa.ringHom_ext' (p := p) (maximalIdeal (Iwasawa A H)) (F := (Edge.twist₀ η' hη').comp (Iwasawa.push A φ).toRingHom)
    (F' := (Iwasawa.push A φ).toRingHom.comp (Edge.twist₀ η hη)) (PComplete.mem_maximalIdeal p _)
    (fun g h => hη' (φ g) (by simpa using IsUnit.map (Iwasawa.aug A H) h)) (by simp) (by simp [e])
  refine Bdry.hom_ext (E'.𝕀 A) (fun a h => ?_) fun a => ?_ <;> simp only [RingHom.comp_apply, Edge.map_algebraMap, Edge.twist_algebraMap]
  · exact Ideal.mem_map_of_mem _ ((E'.extends_twist η' hη').le (k.I_le (.id A) h))
  · rw [Iwasawa.mapCoeff_id, Iwasawa.mapCoeff_id]; exact congrArg _ (RingHom.congr_fun this a)

theorem twist_eul (η : G →* Aˣ) (hη P) {g} (e : η g = 1) : E.twist η hη (eul E P g) = eul E P g := by
  rw [eul, Edge.twist_algebraMap, ← aeval_algHom_apply]; simp [e]

theorem map_map {K : Type} [CommGroup K] [TopologicalSpace K] [IsFiniteZpModule p K] {E'' : Edge p K} {ψ χ} (h : E.IsHom E' φ) (h' : E'.IsHom E'' ψ)
    (k : E.IsHom E'' χ) (e : ∀ g, ψ (φ g) = χ g) (x) : Edge.map h' (.id A) (Edge.map h (.id A) x) = Edge.map k (.id A) x := by
  obtain rfl : ψ.comp φ = χ := ContinuousMonoidHom.ext e
  exact Edge.map_map _ _ _ _ k x

def Mult (F F' : E.𝔸 A) : Prop := ∃ (b : E.units.𝔸 A) (v : (Iwasawa A G)ˣ), F' = E.ofD A b * algebraMap _ _ v.1 * F

variable {F F' : E.𝔸 A}

theorem Mult.map (h : Mult F F') (k : E.IsHom E' φ) : Mult (Edge.map k (.id A) F) (Edge.map k (.id A) F') := by
  obtain ⟨b, v, rfl⟩ := h
  let ψ : E.D →ₜ* E'.D := ⟨(φ.comp E.incl).toMonoidHom.codRestrict E'.D fun d => k.mem d d.2, (φ.comp E.incl).continuous.subtype_mk _⟩
  have k' : E.units.IsHom E'.units ψ := ⟨fun _ _ => trivial, fun d _ => k.ker d d.2⟩
  refine ⟨Edge.map k' (.id A) b, v.map (Iwasawa.push A φ), ?_⟩
  rw [map_mul, map_mul, map_map _ k (k.comp E.isHom_incl) fun _ => rfl, map_map k' E'.isHom_incl (k.comp E.isHom_incl) fun _ => rfl]; simp

theorem Mult.cancel {P Q : A[X]} {n : ℕ} {a : A} {g : G} (h : Mult (eul E (Q.comp (.C a * X)) g * F) (eul E (P.comp (.C a * X)) g⁻¹ * F'))
    (ha : a * a = 1) (inf : ¬ IsOfFinOrder g) (hP : (P.comp (.C a * X)).coeff 0 = 1) (hQ : (Q.comp (.C a * X)).coeff 0 = 1)
    (deg : P.natDegree ≤ n) (e : P.reflect n = .C (P.coeff n) * Q) : Mult F F' := by
  obtain ⟨b, v, h⟩ := h
  let x := Units.mkOfMulEqOne (algebraMap A _ a * Iwasawa.of A g⁻¹) (algebraMap A _ a * Iwasawa.of A g)
    (by rw [mul_mul_mul_comm, ← map_mul, ← map_mul]; simp [ha])
  let _ := x.invertible
  have un : IsUnit (P.coeff n) := .of_mul_eq_one (Q.coeff n) (by rw [← coeff_C_mul, ← e]; simpa using hP)
  obtain ⟨u, hu⟩ := (un.map (algebraMap A (Iwasawa A G))).mul (x.isUnit.pow n)
  have : eul E (P.comp (.C a * X)) g⁻¹ = algebraMap _ _ u.1 * eul E (Q.comp (.C a * X)) g := by
    rw [eul, eul, ← map_mul, hu]; congr 1
    have := eval₂_reflect_mul_pow (algebraMap A _) x.1 n P deg
    rw [e, eval₂_mul, eval₂_C, mul_right_comm] at this
    simp only [aeval_comp, map_mul, aeval_C, aeval_X]; exact this.symm
  obtain ⟨v, rfl⟩ := mul_left_surjective u v
  refine ⟨b, v, (mul_cancel_left_mem_nonZeroDivisors (regular_eul hP (mt isOfFinOrder_inv_iff.1 inf)).mem_nonZeroDivisors).1 (h.trans ?_)⟩
  rw [this, Units.val_mul, map_mul]; ring

theorem Mult.unit {φ} (k : E.IsHom E φ) (h : Mult F (Edge.map k (.id A) F)) (e : ∀ g, φ (φ g) = g) :
    ∃ (u : (E.units.𝔸 A)ˣ) (v : (Iwasawa A G)ˣ), Edge.map k (.id A) F = E.ofD A u.1 * algebraMap _ _ v.1 * F := by
  obtain ⟨b, v, h⟩ := h
  by_cases u : IsUnit b
  · exact ⟨u.unit, v, h⟩
  have m := IsAdicComplete.le_jacobson_bot (E.𝕀 A) ((Edge.extends_map (.id A) E.isHom_incl).mem ((E.units.isUnit_iff rfl).not_left.1 u))
  have q := (map_map k k E.isHom_id e F).trans (E.spec_id F)
  rw [h, map_mul, h] at q
  generalize Edge.map k (.id A) (_ * _) = y at q
  have : F = 0 := (Ideal.mem_jacobson_bot.1 m (-y * algebraMap _ _ v.1)).mul_right_eq_zero.1 (by linear_combination -q)
  exact ⟨1, 1, by simp [this]⟩

variable {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p} [B.Over L.toSubgroup] {S U U' U₁ U₁' : Set (Place p)}
  [Fact (IsLevel L.toSubgroup U)] [Fact (IsLevel L.toSubgroup U')] [Fact (IsLevel L.toSubgroup U₁)] [Fact (IsLevel L.toSubgroup U₁')]

theorem map_toCl {S T : Set (Place p)} (h : S ⊆ T) (g : L.toSubgroup) : Cl.map le_rfl h (toCl _ T g) = toCl _ S g := FamilyComparison.map_toCl le_rfl h g

theorem down_id (x : (edge B L U).𝔸 A) : down B le_rfl (subset_refl U) (.id A) x = x := by
  have := map_map (isHom_map B (le_refl L) (subset_refl U)) (Edge.isHom_id _) (Edge.isHom_id _) ((toCl_surjective _ _).forall.2 (map_toCl (subset_refl U))) x
  simpa only [Edge.spec_id] using this

theorem down_down {K M : LimitField p} [B.Over K.toSubgroup] [B.Over M.toSubgroup] [Fact (IsLevel K.toSubgroup U)] [Fact (IsLevel M.toSubgroup U)]
    (h : L ≤ K) (k : M ≤ L) (x) :
    down B h (subset_refl U) (.id A) (down B k (subset_refl U) (.id A) x) = down B (k.trans h) (subset_refl U) (.id A) x :=
  map_map _ _ _ ((toCl_surjective _ _).forall.2 fun g => by rw [FamilyComparison.map_toCl k, FamilyComparison.map_toCl h, FamilyComparison.map_toCl (k.trans h)]) x

theorem down_flip {c : 𝔾 p} (hc) (h : ∀ w, c • w ∈ U → w ∈ U₁) (h' : ∀ w, c • w ∈ U' → w ∈ U₁') (le : U ⊆ U') (le₁ : U₁ ⊆ U₁') (x) :
    down B le_rfl le (.id A) (Edge.map (isHom_conj_inv B (L := L) (L₁ := L) c hc h') (.id A) x) =
      Edge.map (isHom_conj_inv B (L := L) (L₁ := L) c hc h) (.id A) (down B le_rfl le₁ (.id A) x) := by
  have k := (isHom_conj_inv B (L := L) (L₁ := L) c hc h).comp (isHom_map B (le_refl L) le₁)
  refine (map_map _ _ k ((toCl_surjective _ _).forall.2 fun g => ?_) x).trans (map_map _ _ k (fun _ => rfl) x).symm
  change Cl.map le_rfl le (toCl _ U' ⟨_, hc g g.2⟩)⁻¹ = (Cl.conj c hc h (Cl.map le_rfl le₁ (toCl _ _ g)))⁻¹
  rw [map_inv, map_toCl, map_toCl]; rfl

variable (B) (η : Cl L.toSubgroup S →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A)

abbrev centre (le : S ⊆ U) := (edge B L U).twist (η.comp (Cl.map le_rfl le).toMonoidHom) fun _ => hη _

end ArtinSoluble.L.Fam.LevelDescent₂
