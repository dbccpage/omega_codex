import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.CharacterCounting.OpenSubgroupPowers

namespace AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
variable (p : ℕ) [Fact p.Prime]
structure GraphActionData (G : Type) [Group G] (a b : ℕ) where
  St : Fin a → Subgroup G
  R : Fin b → Subgroup G
  i1 : Fin b → Fin a
  i2 : Fin b → Fin a
  n1 : Fin b → G
  n2 : Fin b → G
namespace GraphActionData
variable {G : Type} [Group G] {a b : ℕ} (D : GraphActionData G a b)
def FixesEnds (j : Fin b) (t : G) : Prop :=
  (D.n1 j)⁻¹ * t * D.n1 j ∈ D.St (D.i1 j) ∧ (D.n2 j)⁻¹ * t * D.n2 j ∈ D.St (D.i2 j)
def SwapsEnds (j : Fin b) (t : G) : Prop :=
  D.i1 j = D.i2 j ∧ (D.n1 j)⁻¹ * t * D.n2 j ∈ D.St (D.i1 j) ∧ (D.n2 j)⁻¹ * t * D.n1 j ∈ D.St (D.i1 j)
variable [TopologicalSpace G]
def Con : Prop := ∀ (U : Subgroup G) (f : Fin a → G → ZMod p), IsOpen (U : Set G) →
  (∀ (i : Fin a) (g : G), ∀ s ∈ D.St i, f i (g * s) = f i g) → (∀ (i : Fin a) (g : G), ∀ u ∈ U, f i (u * g) = f i g) →
  (∀ (j : Fin b) (g : G), f (D.i2 j) (g * D.n2 j) = f (D.i1 j) (g * D.n1 j)) →
  ∀ (i i' : Fin a) (g g' : G), f i g = f i' g'
def InvariantFamilyCondition : Prop := ∀ (U : Subgroup G) (η : Fin b → G → ZMod p), IsOpen (U : Set G) →
  (∀ (j : Fin b) (g : G), ∀ u ∈ U, η j (u * g) = η j g) →
  (∀ (j : Fin b) (g : G), ∀ t ∈ D.R j, (D.FixesEnds j t → η j (g * t) = η j g) ∧ (D.SwapsEnds j t → η j (g * t) = - η j g)) →
  ∃ (f : Fin a → G → ZMod p) (U2 : Subgroup G), IsOpen (U2 : Set G) ∧
    (∀ (i : Fin a) (g : G), ∀ s ∈ D.St i, f i (g * s) = f i g) ∧ (∀ (i : Fin a) (g : G), ∀ u ∈ U2, f i (u * g) = f i g) ∧
    ∀ (j : Fin b) (g : G), f (D.i2 j) (g * D.n2 j) - f (D.i1 j) (g * D.n1 j) = η j g
end GraphActionData
section
variable {G : Type} [Group G]
def rightInvarianceSubgroup {Z : Type} (f : G → Z) : Subgroup G where
  carrier := {h | ∀ g : G, f (g * h) = f g}
  one_mem' := fun g => by rw [mul_one]
  mul_mem' := fun {h k} hh hk g => by rw [← mul_assoc, hk, hh]
  inv_mem' := fun {h} hh g => by rw [← hh, inv_mul_cancel_right]
theorem rightInvarianceSubgroup_le {Z : Type} {f : G → Z} {U : Subgroup G} [hU : U.Normal] (h : ∀ g : G, ∀ u ∈ U, f (u * g) = f g) :
    U ≤ rightInvarianceSubgroup f := fun u hu g => by rw [← h g _ (hU.conj_mem u hu g), inv_mul_cancel_right]
theorem rightInvarianceSubgroup_out {Z : Type} {f : G → Z} {H : Subgroup G} (h : H ≤ rightInvarianceSubgroup f) {z : Z}
    (hz : ∀ q : G ⧸ H, f q.out = z) (g : G) : f g = z := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [← hz (g : G ⧸ H), hu, h u.2]
variable {p}
open Classical in
def characterExtendZero {S : Subgroup G} (χ : S →* Multiplicative (ZMod p)) (g : G) : ZMod p :=
  if h : g ∈ S then (χ ⟨g, h⟩).toAdd else 0
theorem characterExtendZero_of_mem {S : Subgroup G} (χ : S →* Multiplicative (ZMod p)) {g : G} (h : g ∈ S) :
    characterExtendZero χ g = (χ ⟨g, h⟩).toAdd := dif_pos h
theorem characterExtendZero_map_mul {S : Subgroup G} (χ : S →* Multiplicative (ZMod p)) {g h : G} (hg : g ∈ S) (hh : h ∈ S) :
    characterExtendZero χ (g * h) = characterExtendZero χ g + characterExtendZero χ h := by
  rw [characterExtendZero_of_mem χ hg, characterExtendZero_of_mem χ hh, characterExtendZero_of_mem χ (S.mul_mem hg hh), ← toAdd_mul, ← map_mul]; rfl
theorem characterExtendZero_mul {S : Subgroup G} (χ χ' : S →* Multiplicative (ZMod p)) (g : G) :
    characterExtendZero (χ * χ') g = characterExtendZero χ g + characterExtendZero χ' g := by
  unfold characterExtendZero; split_ifs <;> simp
theorem characterExtendZero_one {S : Subgroup G} (g : G) : characterExtendZero (1 : S →* Multiplicative (ZMod p)) g = 0 := by
  unfold characterExtendZero; split_ifs <;> simp
theorem characterExtendZero_eq_zero_iff {S : Subgroup G} (χ : S →* Multiplicative (ZMod p)) {g : G} (h : g ∈ S) :
    characterExtendZero χ g = 0 ↔ χ ⟨g, h⟩ = 1 := by rw [characterExtendZero_of_mem χ h]; exact toAdd_eq_zero
theorem characterExtendZero_inj {S : Subgroup G} {χ χ' : S →* Multiplicative (ZMod p)} (h : ∀ g ∈ S, characterExtendZero χ g = characterExtendZero χ' g) :
    χ = χ' := MonoidHom.ext fun g => Multiplicative.toAdd.injective (by
  rw [← characterExtendZero_of_mem χ g.2, ← characterExtendZero_of_mem χ' g.2, h g g.2])
variable (p) [TopologicalSpace G]
def Fam (W : Subgroup G) : Prop := W.Normal ∧ IsOpen (W : Set G) ∧ ∃ b : ℕ, W.index = p ^ b
variable {p} [IsTopologicalGroup G] [CompactSpace G]
theorem openNormalFamily_of_pow_mem {W : Subgroup G} (h1 : W.Normal) (h2 : IsOpen (W : Set G)) (h3 : ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ W) :
    Fam p W := by
  have := W.quotient_finite_of_isOpen h2
  refine ⟨h1, h2, IsPGroup.iff_card.1 fun q => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, hk⟩ := h3 g
  exact ⟨k, by rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 hk⟩
omit [Fact p.Prime] [IsTopologicalGroup G] [CompactSpace G] in
theorem fam_pow {W : Subgroup G} (h : Fam p W) : ∃ k : ℕ, ∀ (g : G) (l : ℕ), g ^ p ^ (k + l) ∈ W := by
  obtain ⟨h1, -, k, hk⟩ := h
  exact ⟨k, fun g l => by rw [pow_add, pow_mul, ← hk]; exact W.pow_mem (W.pow_index_mem g) _⟩
theorem openNormalFamily_inf {W W' : Subgroup G} (h : Fam p W) (h' : Fam p W') : Fam p (W ⊓ W') := by
  obtain ⟨k, hk⟩ := fam_pow h
  obtain ⟨l, hl⟩ := fam_pow h'
  have := h.1
  have := h'.1
  exact openNormalFamily_of_pow_mem inferInstance (h.2.1.inter h'.2.1) fun g => ⟨k + l, hk g l, add_comm l k ▸ hl g k⟩
theorem isOpen_normalCore_of_isOpen₃ {W : Subgroup G} (h : IsOpen (W : Set G)) : IsOpen (W.normalCore : Set G) := by
  have := W.quotient_finite_of_isOpen h
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (W.normalCore_isClosed (W.isClosed_of_isOpen h))
theorem fam_chr {U : Subgroup G} (hU : Fam p U) (χ : U →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) :
    ∃ W : Subgroup G, Fam p W ∧ W ≤ U ∧ ∀ w ∈ W, characterExtendZero χ w = 0 := by
  have ho : IsOpen ((χ.ker.map U.subtype : Subgroup G) : Set G) :=
    hU.2.1.isOpenEmbedding_subtypeVal.isOpenMap _ (hχ.isOpen_fiber 1)
  refine ⟨(χ.ker.map U.subtype).normalCore, openNormalFamily_of_pow_mem inferInstance (isOpen_normalCore_of_isOpen₃ ho) fun g => ?_,
    (Subgroup.normalCore_le _).trans (Subgroup.map_subtype_le _), fun w hw => ?_⟩
  · obtain ⟨k, hk⟩ := fam_pow hU
    refine ⟨k + 1, fun c => ⟨⟨_, hk (c * g * c⁻¹) 0⟩ ^ p, ?_, ?_⟩⟩
    · show χ _ = 1
      rw [map_pow]; exact Multiplicative.toAdd.injective (by simp)
    · simp [pow_succ, pow_mul]
  · obtain ⟨u, hu, rfl⟩ := Subgroup.normalCore_le _ hw
    exact (characterExtendZero_eq_zero_iff χ u.2).2 hu
end
end
end AbsoluteGrothendieck.LevelTreeComparison.CharacterCounting₂
