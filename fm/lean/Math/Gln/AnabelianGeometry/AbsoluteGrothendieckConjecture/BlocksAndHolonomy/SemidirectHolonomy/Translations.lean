import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SemidirectHolonomy.Triples
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.SemidirectHolonomy.OrbitCount

namespace AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
noncomputable section
open AbsoluteGrothendieck.HolonomyTower

variable {F A Γ B Ω : Type} [Group F] [AddCommGroup A] [Group Γ] [DistribMulAction Γ A] [AddCommGroup B]
  {N : AddSubgroup B} {mul : B → ℕ} {ed : B → Ω → Prop} {tn : A → Ω → Ω} {ν : Set B → ℕ}

lemma classPreserving_of_symmetryGroup (g : classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) : Gd N mul ed tn ν (fun a => g.1.s • a) g.1.t g.1.w := g.2

lemma edge_symmetry_invariant (g : classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) {x : B} {y : Ω} (h : ed x y) :
    ed (g.1.t⁻¹ x) (g.1.w⁻¹ y) := ((classPreserving_of_symmetryGroup g).2.2.1 _ _).1 (by simpa using h)

def translationSymmetrySubgroup (W : Subgroup F) (ζ : F → A) (hζ : ∀ v ∈ W, ∀ v' ∈ W, ζ (v * v') = ζ v + ζ v')
    (t0 : ∀ y, tn 0 y = y) (ta : ∀ a a' y, tn (a + a') y = tn a (tn a' y)) :
    Subgroup (classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) where
  carrier := {g | g.1.s = 1 ∧ (∃ v ∈ W, g.1.a = ζ v) ∧ ∀ x y, ed x y → g.1.w y = tn g.1.a y}
  one_mem' := ⟨rfl, ⟨1, W.one_mem, (apply_one_eq_zero_of_additive_on hζ).symm⟩, fun _ y _ => (t0 y).symm⟩
  mul_mem' := by
    rintro g h ⟨g1, ⟨v, hv, g2⟩, g3⟩ ⟨h1, ⟨v', hv', h2⟩, h3⟩
    refine ⟨by simp [g1, h1], ⟨v * v', W.mul_mem hv hv', by simp [g1, g2, h2, hζ v hv v' hv']⟩,
      fun x y e => ?_⟩
    show g.1.w (h.1.w y) = tn (g.1.a + g.1.s • h.1.a) y
    rw [h3 x y e, (classPreserving_of_symmetryGroup g).2.2.2.1, g3 x y e, add_comm, ta]
  inv_mem' := by
    rintro g ⟨g1, ⟨v, hv, g2⟩, g3⟩
    refine ⟨by simp [g1], ⟨v⁻¹, W.inv_mem hv, by simp [g1, g2, apply_inv_eq_neg_of_additive_on hζ hv]⟩, fun x y e => ?_⟩
    show g.1.w⁻¹ y = tn (-(g.1.s⁻¹ • g.1.a)) y
    have h := g3 _ _ (edge_symmetry_invariant g e)
    rw [g1, inv_one, one_smul]
    conv_rhs => rw [← (show g.1.w (g.1.w⁻¹ y) = y by simp), h, ← ta, neg_add_cancel, t0]

lemma G0_normal (W : Subgroup F) (ζ : F → A) (hζ : ∀ v ∈ W, ∀ v' ∈ W, ζ (v * v') = ζ v + ζ v')
    (t0 : ∀ y, tn 0 y = y) (ta : ∀ a a' y, tn (a + a') y = tn a (tn a' y))
    (hσ : ∀ σ : Γ, ∀ v ∈ W, ∃ v' ∈ W, σ • ζ v = ζ v') :
    (translationSymmetrySubgroup (Γ := Γ) (N := N) (mul := mul) (ed := ed) (ν := ν) W ζ hζ t0 ta).Normal := by
  refine ⟨?_⟩
  rintro g ⟨g1, ⟨v, hv, g2⟩, g3⟩ h
  have ha : (h * g * h⁻¹).1.a = h.1.s • g.1.a := by simp [g1]
  obtain ⟨v', hv', e'⟩ := hσ h.1.s v hv
  refine ⟨by simp [g1], ⟨v', hv', by rw [ha, g2, e']⟩, fun x y e => ?_⟩
  rw [ha]
  show h.1.w (g.1.w (h.1.w⁻¹ y)) = _
  rw [g3 _ _ (edge_symmetry_invariant h e), (classPreserving_of_symmetryGroup h).2.2.2.1]
  simp

def supportCongruenceSetoid (N : AddSubgroup B) (mul : B → ℕ) : Setoid {x : B // 0 < mul x} where
  r x x' := x'.1 - x.1 ∈ N
  iseqv := ⟨fun x => by simp, fun h => by simpa using N.neg_mem h,
    fun h h' => by simpa using N.add_mem h' h⟩

def supportClassQuotient (N : AddSubgroup B) (mul : B → ℕ) : Type := Quotient (supportCongruenceSetoid N mul)

def supportClassOf (N : AddSubgroup B) {x : B} (h : 0 < mul x) : supportClassQuotient N mul := Quotient.mk _ ⟨x, h⟩

lemma supportClassOf_eq_iff {x x' : B} (h : 0 < mul x) (h' : 0 < mul x') : supportClassOf N h = supportClassOf N h' ↔ x' - x ∈ N :=
  Quotient.eq

lemma exists_eq_supportClassOf (c : supportClassQuotient N mul) : ∃ (x : B) (h : 0 < mul x), c = supportClassOf N h := by
  obtain ⟨⟨x, h⟩, rfl⟩ := Quotient.exists_rep c
  exact ⟨x, h, rfl⟩

lemma semidirectHolonomy_pos (g : classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) {x : B} (h : 0 < mul x) : 0 < mul (g.1.t x) := by
  rw [(classPreserving_of_symmetryGroup g).1]; exact h

instance instMulActionClassSymmetry : MulAction (classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) (supportClassQuotient N mul) where
  smul g := Quotient.map (fun x => ⟨g.1.t x.1, semidirectHolonomy_pos g x.2⟩) (fun x x' h => ((classPreserving_of_symmetryGroup g).2.1 _ _).2 h)
  one_smul c := by
    obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
    rfl
  mul_smul g g' c := by
    obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
    rfl

lemma smul_supportClassOf (g : classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) {x : B} (h : 0 < mul x) :
    g • supportClassOf N h = supportClassOf N (semidirectHolonomy_pos g h) := rfl

def supportClassEdge (ed : B → Ω → Prop) (c : supportClassQuotient N mul) (y : Ω) : Prop :=
  ∃ (x : B) (h : 0 < mul x), c = supportClassOf N h ∧ ed x y

lemma edge_class_iff (he : ∀ x x' y, x' - x ∈ N → ed x y → ed x' y) {x : B} (h : 0 < mul x) (y : Ω) :
    supportClassEdge ed (supportClassOf N h) y ↔ ed x y :=
  ⟨fun ⟨_, h', e, e'⟩ => he _ _ y ((supportClassOf_eq_iff h' h).1 e.symm) e', fun e => ⟨x, h, rfl, e⟩⟩

def supportClassUnion (S : Set (supportClassQuotient N mul)) : Set B := {x | ∃ h : 0 < mul x, supportClassOf N h ∈ S}

lemma pre_clN (hm : ∀ x x', x' - x ∈ N → mul x' = mul x) (hp : ∀ x y, ed x y → 0 < mul x)
    {S : Set (supportClassQuotient N mul)} (hS : IsUnionOfBlocks (supportClassEdge ed) S) : ClN N ed (supportClassUnion S) := by
  rintro x ⟨h, hx⟩ x' (e | ⟨y, e, e'⟩)
  · have h' : 0 < mul x' := by rw [hm x x' e]; exact h
    exact ⟨h', by rw [← (supportClassOf_eq_iff h h').2 e]; exact hx⟩
  · exact ⟨hp x' y e', hS _ hx _ y ⟨x, h, rfl, e⟩ ⟨x', _, rfl, e'⟩⟩

lemma supportClassUnion_smul (g : classSymmetrySubgroup (Γ := Γ) N mul ed tn ν) (S : Set (supportClassQuotient N mul)) :
    supportClassUnion ((fun c => g • c) '' S) = g.1.t '' supportClassUnion S := by
  ext x
  constructor
  · rintro ⟨h, c, hc, e⟩
    refine ⟨g⁻¹.1.t x, ⟨semidirectHolonomy_pos g⁻¹ h, ?_⟩, by simp⟩
    rw [← smul_supportClassOf g⁻¹ h, ← e, inv_smul_smul]
    exact hc
  · rintro ⟨z, ⟨h, hz⟩, rfl⟩
    exact ⟨semidirectHolonomy_pos g h, _, hz, rfl⟩

lemma supportClassUnion_union (S S' : Set (supportClassQuotient N mul)) : supportClassUnion (S ∪ S') = supportClassUnion S ∪ supportClassUnion S' := by
  ext x
  constructor
  · rintro ⟨h, e | e⟩
    · exact Or.inl ⟨h, e⟩
    · exact Or.inr ⟨h, e⟩
  · rintro (⟨h, e⟩ | ⟨h, e⟩)
    · exact ⟨h, Or.inl e⟩
    · exact ⟨h, Or.inr e⟩

lemma disjoint_supportClassUnion {S S' : Set (supportClassQuotient N mul)} (h : Disjoint S S') : Disjoint (supportClassUnion S) (supportClassUnion S') := by
  rw [Set.disjoint_left] at h ⊢
  rintro x ⟨h1, e⟩ ⟨_, e'⟩
  exact h e e'

def supportClassMultiplicity (hm : ∀ x x', x' - x ∈ N → mul x' = mul x) : supportClassQuotient N mul → ℕ :=
  Quotient.lift (fun x => mul x.1) (fun _ _ h => (hm _ _ h).symm)

lemma bijective_supportClassOf_representatives {XX : Finset B} (h1 : ∀ x ∈ XX, 0 < mul x) (h2 : ∀ x ∈ XX, ∀ x' ∈ XX, x' - x ∈ N → x = x')
    (h3 : ∀ x, 0 < mul x → ∃ x0 ∈ XX, x - x0 ∈ N) :
    Function.Bijective (fun x : XX => supportClassOf N (h1 x.1 x.2)) := by
  refine ⟨fun x x' e => Subtype.ext (h2 _ x.2 _ x'.2 ((supportClassOf_eq_iff _ _).1 e)), fun c => ?_⟩
  obtain ⟨x, h, rfl⟩ := exists_eq_supportClassOf c
  obtain ⟨x0, h0, e⟩ := h3 x h
  exact ⟨⟨x0, h0⟩, (supportClassOf_eq_iff _ _).2 e⟩

end
end AbsoluteGrothendieck.HolonomyTower.SemidirectHolonomy
