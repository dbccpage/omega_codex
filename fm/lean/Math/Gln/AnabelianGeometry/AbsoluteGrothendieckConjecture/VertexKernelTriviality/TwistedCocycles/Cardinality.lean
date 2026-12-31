import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.TwistedCocycles.HomomorphismLifts

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section

@[ext] structure affineGroupOfField (K : Type) [Field K] where
  b : K
  u : Kˣ

instance instGroupAffineGroupOfField (K : Type) [Field K] : Group (affineGroupOfField K) where
  mul x y := ⟨x.b + x.u * y.b, x.u * y.u⟩
  one := ⟨0, 1⟩
  inv x := ⟨-((x.u⁻¹ : Kˣ) * x.b), x.u⁻¹⟩
  mul_assoc x y z := affineGroupOfField.ext (by
    show (x.b + x.u * y.b) + ((x.u * y.u : Kˣ) : K) * z.b = x.b + x.u * (y.b + y.u * z.b)
    rw [Units.val_mul]; ring) (mul_assoc x.u y.u z.u)
  one_mul x := affineGroupOfField.ext (by
    show (0 : K) + ((1 : Kˣ) : K) * x.b = x.b
    simp) (one_mul x.u)
  mul_one x := affineGroupOfField.ext (by
    show x.b + (x.u : K) * 0 = x.b
    simp) (mul_one x.u)
  inv_mul_cancel x := affineGroupOfField.ext (by
    show -(((x.u⁻¹ : Kˣ) : K) * x.b) + ((x.u⁻¹ : Kˣ) : K) * x.b = 0
    simp) (inv_mul_cancel x.u)

instance instFiniteAffineGroupOfField (K : Type) [Field K] [Finite K] : Finite (affineGroupOfField K) :=
  Finite.of_injective (fun x : affineGroupOfField K => (x.b, x.u)) fun _ _ h =>
    affineGroupOfField.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

def affineLinearPart₂ (K : Type) [Field K] : affineGroupOfField K →* Kˣ where
  toFun x := x.u
  map_one' := rfl
  map_mul' _ _ := rfl

theorem card_ker_affineLinearPart (K : Type) [Field K] : Nat.card (affineLinearPart₂ K).ker = Nat.card K :=
  Nat.card_congr
    { toFun := fun x => x.1.b
      invFun := fun b => ⟨⟨b, 1⟩, rfl⟩
      left_inv := fun x => Subtype.ext (affineGroupOfField.ext rfl (MonoidHom.mem_ker.1 x.2).symm)
      right_inv := fun _ => rfl }

section
variable {F : Type} [Group F] {K : Type} [Field K]

open Classical in
def extendByZeroSubgroup (N : Subgroup F) (c : N → K) (g : F) : K := if h : g ∈ N then c ⟨g, h⟩ else 0

theorem extendByZeroSubgroup_of_mem (N : Subgroup F) (c : N → K) (g : F) (h : g ∈ N) : extendByZeroSubgroup N c g = c ⟨g, h⟩ := dif_pos h

theorem ext_not (N : Subgroup F) (c : N → K) (g : F) (h : g ∉ N) : extendByZeroSubgroup N c g = 0 := dif_neg h

def isTwistedCocycleOn (N : Subgroup F) (L c : F → K) : Prop := ∀ g ∈ N, ∀ h ∈ N, c (g * h) = c g + L g * c h

variable [TopologicalSpace F]
def locallyConstantTwistedCocycles (N : Subgroup F) (L : F → K) : AddSubgroup (F → K) where
  carrier := {c | isTwistedCocycleOn N L c ∧ (∀ g : F, g ∉ N → c g = 0) ∧ IsLocallyConstant fun u : N => c u}
  zero_mem' := ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, IsLocallyConstant.const _⟩
  add_mem' := fun {c c'} hc hc' => ⟨fun g hg h hh => by
      simp only [Pi.add_apply]; rw [hc.1 g hg h hh, hc'.1 g hg h hh]; ring,
    fun g hg => by simp only [Pi.add_apply]; rw [hc.2.1 g hg, hc'.2.1 g hg, add_zero],
    hc.2.2.add hc'.2.2⟩
  neg_mem' := fun {c} hc => ⟨fun g hg h hh => by
      simp only [Pi.neg_apply]; rw [hc.1 g hg h hh]; ring,
    fun g hg => by simp only [Pi.neg_apply]; rw [hc.2.1 g hg, neg_zero],
    (hc.2.2.comp (fun w : K => -w) : _)⟩

def characterExtendByZero (N : Subgroup F) (t : N →* Kˣ) : F → K := extendByZeroSubgroup N fun u => t u

omit [TopologicalSpace F] in
theorem L_coe (N : Subgroup F) (t : N →* Kˣ) (u : N) : characterExtendByZero N t u = t u := extendByZeroSubgroup_of_mem N _ u u.2

def affineLiftsEquivCocycles (N : Subgroup F) (t : N →* Kˣ) (ht : IsLocallyConstant t) :
    {s : N →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : N, affineLinearPart₂ K (s u) = t u} ≃ locallyConstantTwistedCocycles N (characterExtendByZero N t) where
  toFun s := ⟨extendByZeroSubgroup N fun u => (s.1 u).b, fun g hg h hh => by
      rw [extendByZeroSubgroup_of_mem N _ g hg, extendByZeroSubgroup_of_mem N _ h hh, extendByZeroSubgroup_of_mem N _ _ (N.mul_mem hg hh), L_coe N t ⟨g, hg⟩,
        ← s.2.2]
      exact congrArg affineGroupOfField.b (map_mul s.1 ⟨g, hg⟩ ⟨h, hh⟩),
    fun g hg => ext_not N _ g hg, by
      have : (fun u : N => extendByZeroSubgroup N (fun u : N => (s.1 u).b) u) = affineGroupOfField.b ∘ s.1 :=
        funext fun u => extendByZeroSubgroup_of_mem N _ u u.2
      rw [this]; exact s.2.1.comp _⟩
  invFun c := ⟨MonoidHom.mk' (fun u => ⟨c.1 u, t u⟩) fun u v => affineGroupOfField.ext (by
      show c.1 (u * v) = c.1 u + (t u : K) * c.1 v
      rw [c.2.1 u u.2 v v.2, L_coe]) (map_mul t u v),
    (c.2.2.2.prodMk ht).comp (fun z : K × Kˣ => (⟨z.1, z.2⟩ : affineGroupOfField K)), fun _ => rfl⟩
  left_inv s := Subtype.ext (MonoidHom.ext fun u => affineGroupOfField.ext
    (extendByZeroSubgroup_of_mem N (fun u : N => (s.1 u).b) u u.2) (s.2.2 u).symm)
  right_inv c := Subtype.ext (funext fun g => by
    by_cases h : g ∈ N
    · exact extendByZeroSubgroup_of_mem N (fun u : N => c.1 u) g h
    · exact (ext_not N (fun u : N => c.1 u) g h).trans (c.2.2.1 g h).symm)

variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] [Finite K]

theorem Z_finite {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (t : N →* Kˣ) (ht : IsLocallyConstant t) : Finite (locallyConstantTwistedCocycles N (characterExtendByZero N t)) := by
  have := finite_locallyConstant_hom_of_free N e he hN (affineGroupOfField K)
  have : Finite {s : N →* affineGroupOfField K // IsLocallyConstant s ∧ ∀ u : N, affineLinearPart₂ K (s u) = t u} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : {s : N →* affineGroupOfField K // IsLocallyConstant s}))
      fun s s' h => Subtype.ext (Subtype.mk.inj h)
  exact Finite.of_equiv _ (affineLiftsEquivCocycles N t ht)

theorem card_pow_le_card_twistedCocycles {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (N : Subgroup F) (hN : IsOpen (N : Set F))
    (t : N →* Kˣ) (ht : IsLocallyConstant t) :
    Nat.card K ^ (N.index * r + 1) ≤ Nat.card (locallyConstantTwistedCocycles N (characterExtendByZero N t)) := by
  rw [← Nat.card_congr (affineLiftsEquivCocycles N t ht), ← card_ker_affineLinearPart K]
  exact card_ker_pow_le_card_lifts N e he hN _ _ (affineLinearPart₂ K) (fun u => ⟨⟨0, u⟩, rfl⟩) t ht
end

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
