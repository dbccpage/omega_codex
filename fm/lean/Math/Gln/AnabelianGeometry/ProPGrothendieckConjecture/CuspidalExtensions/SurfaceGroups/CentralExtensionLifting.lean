import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.SeparatingCharacter

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

section
variable {Q : Type} [Group Q] [TopologicalSpace Q]
def F2P (y z : Q) {D : Type} [Group D] (u v : D) : Prop :=
  ∃ (O : OpenSubgroup Q) (hy : y ∈ O) (hz : z ∈ O) (t : O →* D), IsLocallyConstant t ∧ t ⟨y, hy⟩ = u ∧ t ⟨z, hz⟩ = v
variable {y z : Q} {D D' : Type} [Group D] [Group D']

theorem f2_map (f : D →* D') {u v : D} (h : F2P y z u v) : F2P y z (f u) (f v) := by
  obtain ⟨O, hy, hz, t, ht, rfl, rfl⟩ := h
  exact ⟨O, hy, hz, f.comp t, ht.comp f, rfl, rfl⟩

theorem f2_prod {u v : D} {u' v' : D'} (h : F2P y z u v) (h' : F2P y z u' v') : F2P y z (u, u') (v, v') := by
  obtain ⟨O, hy, hz, t, ht, rfl, rfl⟩ := h
  obtain ⟨O', hy', hz', t', ht', rfl, rfl⟩ := h'
  let i : (O ⊓ O' : OpenSubgroup Q) →* O := MonoidHom.mk' (fun x => ⟨x, x.2.1⟩) fun _ _ => rfl
  let i' : (O ⊓ O' : OpenSubgroup Q) →* O' := MonoidHom.mk' (fun x => ⟨x, x.2.2⟩) fun _ _ => rfl
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hi' : Continuous i' := continuous_subtype_val.subtype_mk _
  exact ⟨O ⊓ O', ⟨hy, hy'⟩, ⟨hz, hz'⟩, (t.comp i).prod (t'.comp i'),
    (ht.comp_continuous hi).prodMk (ht'.comp_continuous hi'), rfl, rfl⟩

theorem f2_cen {p : ℕ} [Fact p.Prime] {a b : Multiplicative (ZMod p)} (ha : a ≠ 1) (hb : b ≠ 1) (h : F2P y z a 1) (h' : F2P y z 1 b)
    {u v : D} (hD : F2P y z u v) (c c' : Subgroup.center D) (hc : c ^ p = 1) (hc' : c' ^ p = 1) : F2P y z (u * c) (v * c') := by
  obtain ⟨f, rfl⟩ := exists_zmod_hom_apply_eq_of_pow_eq_one c hc a ha
  obtain ⟨f', rfl⟩ := exists_zmod_hom_apply_eq_of_pow_eq_one c' hc' b hb
  have h1 := f2_map (f.noncommCoprod f' fun r s => Subtype.ext (Subgroup.mem_center_iff.1 (f' s).2 (f r))) (f2_prod h h')
  have h2 := f2_map ((MonoidHom.id D).noncommCoprod (Subgroup.center D).subtype
    fun d c => Subgroup.mem_center_iff.1 c.2 d) (f2_prod hD h1)
  change F2P y z (u * ↑(f a * f' 1)) (v * ↑(f 1 * f' b)) at h2
  simpa using h2
end

theorem f2_kill {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (y z : Q) :
    ∃ e : Q →* Multiplicative (ZMod p), IsLocallyConstant e ∧ e ≠ 1 ∧ e y = 1 ∧ e z = 1 := by
  have hM : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  choose E hE _ using fun w : (Fin (g + 2) → Multiplicative (ZMod p)) × (Fin (g + 2) → Multiplicative (ZMod p)) =>
    S.univ _ hM w.1 w.2 (fun _ => 1) (relator_eq_one_of_commGroup _ _ _)
  obtain ⟨w, w', hw, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun w => (E w y, E w z)) (by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have : p < p ^ (g + 2) := lt_self_pow₀ hp (by omega)
    simpa using Nat.mul_lt_mul'' this this)
  refine ⟨E w / E w', (hE w).1.div (hE w').1, fun h1 => hw ?_, ?_, ?_⟩
  · have h2 : E w = E w' := div_eq_one.1 h1
    ext1 <;> funext i
    · rw [← (hE w).2.1, ← (hE w').2.1, h2]
    · rw [← (hE w).2.2.1, ← (hE w').2.2.1, h2]
  · exact div_eq_one.2 (congrArg Prod.fst h)
  · exact div_eq_one.2 (congrArg Prod.snd h)

theorem f2_lift (hO : OpenSubgroupCupFormIndex) (hX : CentralExtensionSplitsIndexP) {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q)
    {y z : Q} {D D' : Type} [Group D] [Finite D] [Group D'] (π : D →* D') (c : D) (hD : IsPGroup p D) (hπ : Function.Surjective π)
    (hc : c ∈ Subgroup.center D) (hp : c ^ p = 1) (hk : π.ker = Subgroup.zpowers c) {u v : D'} (h : F2P y z u v) :
    ∃ u' v', π u' = u ∧ π v' = v ∧ F2P y z u' v' := by
  obtain ⟨O, hy, hz, t, ht, rfl, rfl⟩ := h
  obtain ⟨h, T, -⟩ := hO p g Q S O
  have := profinite_openSubgroup O
  obtain ⟨e, he, he1, ey, ez⟩ := f2_kill T ⟨y, hy⟩ ⟨z, hz⟩
  obtain ⟨s, hs, hπs⟩ := hX p _ O T e D D' π c t he he1 hD hπ hc hp hk ht
  let O' : OpenSubgroup Q := ⟨e.ker.map (SubgroupClass.subtype O), O.isOpen.isOpenMap_subtype_val _ (he {1})⟩
  have h1 : ∀ x : O', (x : Q) ∈ O := fun ⟨_, x, _, rfl⟩ => x.2
  have h2 : ∀ x : O', (⟨x, h1 x⟩ : O) ∈ e.ker := fun ⟨_, _, h, rfl⟩ => h
  let i : O' →* e.ker := MonoidHom.mk' (fun x => ⟨⟨x, h1 x⟩, h2 x⟩) fun _ _ => rfl
  have hi : Continuous i := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact ⟨s ⟨⟨y, hy⟩, ey⟩, s ⟨⟨z, hz⟩, ez⟩, hπs _, hπs _, O', ⟨⟨y, hy⟩, ey, rfl⟩, ⟨⟨z, hz⟩, ez, rfl⟩, s.comp i,
    hs.comp_continuous hi, rfl, rfl⟩
end ProPGrothendieck.CuspidalExtension
