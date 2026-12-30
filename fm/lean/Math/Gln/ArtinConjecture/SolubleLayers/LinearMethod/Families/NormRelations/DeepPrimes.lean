import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.ClassicalPoint
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence

noncomputable section
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Ultra Topology
open Z (Form)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {S T S₀ : Set (Place p)}
  {A G H : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  {ν χ : Ch L} {w : Place p} {τ φ : L.toSubgroup} {P : Polynomial A} {π π' : ℕ → Form} {C : Coef p} {x : A →+* Ultra ℂ_[p]} {δ : A}

theorem near_dvd (a : G →ₜ* Multiplicative ℤ_[p]) (n : ℕ) : ∀ᶠ g in 𝓝 1, (a g).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ n} :=
  (((continuous_toAdd.comp a.continuous).norm.tendsto 1).eventually_le_const (u := (p : ℝ) ^ (-n : ℤ)) (by simp [hp.1.pos])).mono
    fun _ => (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1

theorem exists_char {τ φ : G} (free : IsFreeFamily p ![τ, φ]) (h : δ - 1 ∈ maximalIdeal A) :
    ∃ η : G →* Aˣ, (∀ g, (η g).1 - 1 ∈ maximalIdeal A) ∧ δ * η τ = 1 ∧ (η φ).1 = 1 ∧ ∀ (y : Pt p A) (n : ℕ), y.x δ ^ p ^ n = 1 →
      ∃ ξ : Chars G ℂ_[p], IsOfFinOrder ξ ∧ ∀ g, algebraMap ℂ_[p] _ (ξ g) = y.x (η g) := by
  obtain ⟨f, rfl, m⟩ := exists_power p h
  obtain ⟨a, aτ, aφ⟩ : ∃ a : G →ₜ* Multiplicative ℤ_[p], a τ = (Multiplicative.ofAdd 1)⁻¹ ∧ a φ = 1⁻¹ :=
    (free 0).elim fun a h => ⟨a⁻¹, congrArg Inv.inv h.1, congrArg Inv.inv (h.2 1 (by simp))⟩
  let η := f.toMonoidHom.comp a.toMonoidHom
  refine ⟨η.toHomUnits, fun _ => m _, by simp [η, aτ, ← f.map_add_eq_mul], by simp [η, aφ], fun y n e => ?_⟩
  have pw : ∀ b, y.x (f b) ^ p ^ n = 1 := fun b => congrArg Subtype.val <|
    power_eq_one (y.f.toMonoidHom.compAddChar f) (fun b => by simpa using map_nonunit y.f _ (m b)) (m := p ^ n) (Subtype.ext e) b
  refine descend (y.x.toMonoidHom.comp η) (continuous_of_continuousAt_one _ (tendsto_nhds_of_eventually_eq
    ((near_dvd a n).mono fun g h => ?_))) (NeZero.pos (p ^ n)) fun _ => pw _
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 h
  rw [map_one, ← pw b, ← map_pow, ← f.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, ← e]; rfl

theorem sub_mem_of_pt (y : Pt p A) {n : ℕ} (e : y.x δ ^ p ^ n = 1) : δ - 1 ∈ maximalIdeal A := fun u => by
  have : CharP (ResidueField y.C.WW) p := (CharP.charP_iff_prime_eq_zero hp.1).2 ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p _))
  refine pow_ne_zero (p ^ n) (u.map ((residue _).comp y.f)).ne_zero ?_
  rw [map_sub, map_one, sub_pow_char_pow, RingHom.comp_apply, ← map_pow, show y.f δ ^ p ^ n = 1 from Subtype.ext e, map_one, one_pow, sub_self]

open Iwasawa in
theorem not_finOrder {τ φ : G} (free : IsFreeFamily p ![τ, φ]) {f : G →ₜ* H} (ker : ∀ r, push A f r = 0 → of A τ - 1 ∣ r) :
    ¬ IsOfFinOrder (f φ) := fun hf => by
  obtain ⟨b, b1 : b φ = _, b2⟩ := free 1
  replace b2 : b τ = 1 := b2 0 (by simp)
  obtain ⟨m, hm, e⟩ := hf.exists_pow_eq_one
  let c : G →* Multiplicative (ZMod (p ^ m)) := (PadicInt.toZModPow m).toAddMonoidHom.toMultiplicative.comp b.toMonoidHom
  have := map_dvd (toGroupRing A c (c.ker.isOpen_of_mem_nhds ((near_dvd b m).mono fun _ h => (PadicInt.ker_toZModPow m).ge h)))
    (ker (of A (φ ^ m) - 1) (by rw [map_sub, push_of, map_pow, e]; simp))
  rw [map_sub, map_sub, toGroupRing_of, toGroupRing_of, map_one, MonoidAlgebra.one_def, show c τ = 1 by simp [c, b2], sub_self,
    zero_dvd_iff, sub_eq_zero] at this
  have := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective (R := A) this)
  have : (m : ZMod (p ^ m)) = 0 := by simpa [b1, c] using this
  exact (Nat.lt_pow_self hp.1.one_lt).not_ge (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).1 this))

theorem span_of_dvd {E : Edge p G} {E' : Edge p H} {f} (h : E.IsHom E' f) (s : Function.Surjective f) (hD : E'.D ≤ E.D.map f.toMonoidHom)
    {τ φ : G} (ker : ∀ r, Iwasawa.push A f r = 0 → Iwasawa.of A τ - 1 ∣ r) {η : G →* Aˣ} (hη) (eτ : δ * η τ = 1) (eφ : (η φ).1 = 1) {Θ : E.𝔸 A}
    {g} (eg : f φ = g) (d : eul E' P g ∣ Edge.map h (.id A) (E.twist η hη Θ)) :
    Θ ∈ Ideal.span {algebraMap A _ δ * (E.univ A τ).1 - 1, eul E P φ} := by
  obtain ⟨η, rfl⟩ := inv_surjective η
  have hη' : ∀ g, (η g).1 - 1 ∈ maximalIdeal A := fun g => by simpa using hη g⁻¹
  obtain rfl := Units.mul_inv_eq_one.1 eτ
  have eφ : η φ = 1 := inv_eq_one.1 (Units.ext eφ)
  rw [← eg, ← map_eul h] at d
  rw [← twist_inv (Θ := Θ) η hη' hη, ← Ideal.mem_comap]
  refine mem_of_dvd h s hD (fun a k => Ideal.mem_of_dvd _ (map_dvd (algebraMap _ (E.𝔸 A)) (ker a k)) (Ideal.mem_comap.2 (Ideal.subset_span (.inl ?_))))
    (Ideal.mem_comap.2 (Ideal.subset_span (.inr ?_))) d
  · simp [← IsScalarTower.algebraMap_apply]
  · rw [eul, Edge.twist_algebraMap, ← Polynomial.aeval_algHom_apply (F := Iwasawa A G ≃ₐ[A] Iwasawa A G)]; simp [eφ]

variable (B) in
theorem D_le [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L.toSubgroup T)] (le : T ⊆ S) :
    (edge B L T).D ≤ (edge B L S).D.map (Cl.map (le_refl L.toSubgroup) le).toMonoidHom := by
  change unitsIn _ _ ≤ (unitsIn _ _).map _
  simp only [unitsIn, Subgroup.map_iSup, Subgroup.map_map]
  exact iSup₂_mono fun w _ _ ⟨g, m, e⟩ => ⟨g, m, (DFunLike.congr_fun (Z.map_comp_toCl le_rfl le) g).trans e⟩

theorem exists_level (hS : IsLevel L.toSubgroup S) {q : Marked p} (hq : q.IsDeep L) (hw : q.w ∈ S) :
    ∃ (T : _) (le : T ⊆ S), Fact (IsLevel L.toSubgroup T) ∧ q.w ∉ T ∧ S = T ∪ q.w.prime L ∧
      ∀ r, Iwasawa.push A (Cl.map (le_refl L.toSubgroup) le) r = 0 → Iwasawa.of A (cl L S q.τ) - 1 ∣ r := by
  let T := S \ ⋃ i ∈ ({()} : Finset Unit), q.w.prime L
  have eT : T = S \ q.w.prime L := by simp [T, Set.iUnion_const]
  have hT : IsLevel L T := eT ▸ level_diff hS hq.moving.not_mem_pPlaces
  refine ⟨T, Set.diff_subset, ⟨hT⟩, by simp [eT, q.w.mem_prime_self], by rw [eT, Set.diff_union_of_subset (System.prime_subset hS.stable hw)],
    fun r hr => ?_⟩
  simpa [Iwasawa.augIdeal, Ideal.mem_span_singleton] using System.ker_lower_le (Q := fun _ : Unit => q) hS (fun _ => hq) {()} hT hr

end ArtinSoluble.L.Fam.NormRelations
