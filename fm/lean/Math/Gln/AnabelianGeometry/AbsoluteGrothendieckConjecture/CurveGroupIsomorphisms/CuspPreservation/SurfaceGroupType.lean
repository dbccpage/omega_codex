import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.MarkedCharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Heis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Defs

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']

theorem card_characters_surfaceGroup {g : ℕ} {α β : Fin g → F} {x : Fin 0 → F} (h : CurveSurfaceGroup.Pre p α β x) :
    Nat.card (locallyConstantZModChars p F) = p ^ (2 * g) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  have hr : ∀ (a b : Fin g → Multiplicative (ZMod p)) (ξ : Fin 0 → Multiplicative (ZMod p)), rel a b ξ = 1 :=
    fun a b ξ => by rw [gr_comm_triv]; rfl
  let f : locallyConstantZModChars p F → (Fin g → Multiplicative (ZMod p)) × (Fin g → Multiplicative (ZMod p)) := fun χ =>
    (fun i => (χ : F →* Multiplicative (ZMod p)) (α i), fun i => (χ : F →* Multiplicative (ZMod p)) (β i))
  have hf : Function.Bijective f := by
    constructor
    · intro χ χ' hχ
      simp only [f, Prod.mk.injEq] at hχ
      obtain ⟨t, -, hu⟩ := h.2 _ (isPGroup_multiplicative_zmod_prime p) _ _ Fin.elim0 (hr (fun i => χ.1 (α i)) (fun i => χ.1 (β i)) _)
      have e1 := hu χ.1 ⟨χ.2, fun i => rfl, fun i => rfl, fun c => c.elim0⟩
      have e2 := hu χ'.1 ⟨χ'.2, fun i => (congrFun hχ.1 i).symm, fun i => (congrFun hχ.2 i).symm,
        fun c => c.elim0⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨a, b⟩
      obtain ⟨t, ⟨ht, hta, htb, -⟩, -⟩ := h.2 _ (isPGroup_multiplicative_zmod_prime p) a b Fin.elim0 (hr _ _ _)
      exact ⟨⟨t, ht⟩, Prod.ext (funext hta) (funext htb)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod]
  simp only [Nat.card_fun, Nat.card_fin, gr_card_A]
  rw [← pow_add, two_mul]

theorem card_characters_eq_of_continuous_mulEquiv (φ : F ≃* F') (h1 : Continuous φ) (h2 : Continuous φ.symm) :
    Nat.card (locallyConstantZModChars p F) = Nat.card (locallyConstantZModChars p F') :=
  Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp φ.symm.toMonoidHom, (show IsLocallyConstant χ.1 from χ.2).comp_continuous h2⟩
      invFun := fun χ => ⟨χ.1.comp φ.toMonoidHom, (show IsLocallyConstant χ.1 from χ.2).comp_continuous h1⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => by simp)
      right_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => by simp) }

def heisenbergFirstCoord : grp_Heis p →* Multiplicative (ZMod p) := MonoidHom.mk' (fun v => Multiplicative.ofAdd v.a) fun _ _ => rfl
def heisenbergSecondCoord : grp_Heis p →* Multiplicative (ZMod p) := MonoidHom.mk' (fun v => Multiplicative.ofAdd v.b) fun _ _ => rfl

theorem heisenberg_commutator_eq (v w : grp_Heis p) : v * w * v⁻¹ * w⁻¹ = ⟨0, 0, v.a * w.b - w.a * v.b⟩ := by
  simp only [grp_heis_mul, grp_heis_inv]
  ext <;> dsimp only <;> ring

theorem closedSurfaceGroup_not_freeProP {g : ℕ} {α β : Fin g → F} {x : Fin 0 → F} (h : CurveSurfaceGroup.Pre p α β x) (hg : 1 ≤ g)
    (hF : IsFreeProP p (⊤ : Subgroup F')) (φ : F ≃* F') (h2 : Continuous φ.symm) : False := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  have := grp_heis_finite p
  have hr : ∀ (a b : Fin g → Multiplicative (ZMod p)) (ξ : Fin 0 → Multiplicative (ZMod p)), rel a b ξ = 1 :=
    fun a b ξ => by rw [gr_comm_triv]; rfl
  let i0 : Fin g := ⟨0, hg⟩
  let δ : Fin g → Multiplicative (ZMod p) := fun i => Multiplicative.ofAdd (if i = i0 then 1 else 0)
  obtain ⟨l, ⟨l1, l2, l3, -⟩, -⟩ := h.2 _ (isPGroup_multiplicative_zmod_prime p) δ 1 Fin.elim0 (hr _ _ _)
  obtain ⟨m, ⟨m1, m2, m3, -⟩, -⟩ := h.2 _ (isPGroup_multiplicative_zmod_prime p) 1 δ Fin.elim0 (hr _ _ _)
  obtain ⟨k, e, he⟩ := hF
  let j : (⊤ : Subgroup F') →* F := φ.symm.toMonoidHom.comp (⊤ : Subgroup F').subtype
  have hj : Continuous j := h2.comp continuous_subtype_val
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := he _ (grp_heis_pgroup p)
    fun i => ⟨Multiplicative.toAdd (l (j (e i))), Multiplicative.toAdd (m (j (e i))), 0⟩
  have hA : heisenbergFirstCoord.comp t = l.comp j := (he _ (isPGroup_multiplicative_zmod_prime p) fun i => l (j (e i))).unique
    ⟨t1.comp heisenbergFirstCoord, fun i => by rw [MonoidHom.comp_apply, t2]; rfl⟩ ⟨l1.comp_continuous hj, fun i => rfl⟩
  have hB : heisenbergSecondCoord.comp t = m.comp j := (he _ (isPGroup_multiplicative_zmod_prime p) fun i => m (j (e i))).unique
    ⟨t1.comp heisenbergSecondCoord, fun i => by rw [MonoidHom.comp_apply, t2]; rfl⟩ ⟨m1.comp_continuous hj, fun i => rfl⟩
  let s : F →* grp_Heis p := t.comp (φ.trans Subgroup.topEquiv.symm).toMonoidHom
  have sa : ∀ d : F, (s d).a = Multiplicative.toAdd (l d) := fun d => by
    have k1 := DFunLike.congr_fun hA (Subgroup.topEquiv.symm (φ d))
    have k2 : j (Subgroup.topEquiv.symm (φ d)) = d := φ.symm_apply_apply d
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, k2] at k1
    exact congrArg Multiplicative.toAdd k1
  have sb : ∀ d : F, (s d).b = Multiplicative.toAdd (m d) := fun d => by
    have k1 := DFunLike.congr_fun hB (Subgroup.topEquiv.symm (φ d))
    have k2 : j (Subgroup.topEquiv.symm (φ d)) = d := φ.symm_apply_apply d
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, k2] at k1
    exact congrArg Multiplicative.toAdd k1
  have k := gr_map_rel s α β x
  rw [h.1, map_one, rel, grp_list_single _ i0 fun i hi => by
    rw [heisenberg_commutator_eq, sa, sa, sb, sb, l2, l3, m2, m3, grp_heis_one]; simp [δ, hi],
    heisenberg_commutator_eq, sa, sa, sb, sb, l2, l3, m2, m3] at k
  refine grp_heis_ne p ?_
  simpa [δ] using k.symm

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CuspPreservation
