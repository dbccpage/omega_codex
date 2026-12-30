import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassCombinationCoefficients
open ArtinSoluble ArtinAllFields ArtinAllFields.BaseChange₃ ArtinAllFields.BaseChange₃.UnitsAndCharacters Function Module

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem mem_prime_place {w : Place p} (h : w ∈ S) : (F.prime w).place ∈ S :=
  F.mover_smul w ▸ S.isLevel.stable _ (F.mover_mem w) _ h

theorem mem_of_place {w : Place p} (h : (F.prime w).place ∈ S) : w ∈ S := by
  have := S.isLevel.stable _ (inv_mem (F.mover_mem w)) _ h
  rwa [← F.mover_smul w, inv_smul_smul] at this

theorem proj_loc (v : T.primes) (w : Place p) (g : 𝔾 p) (h : F.prime w ≠ v.1) : T.proj v (T.loc w g) = 1 :=
  Pi.mulSingle_eq_of_ne (Ne.symm h) _

theorem exists_sep' {V : Type} [AddCommGroup V] [Module (ZMod p) V] {x : V}
    (h : ∀ ν : V →+ ZMod p, ν x = 0) : x = 0 := by
  have P : Module.Projective (ZMod p) V := Module.Projective.of_free
  exact (Module.forall_dual_apply_eq_zero_iff (ZMod p) x).1 fun ν => h ν.toAddMonoidHom

theorem exists_sep {M : Type} [CommGroup M] {x : M} (h : ∀ χ ∈ Ch M (ZMod p), χ x = 0) : ∃ y, y ^ p = x := by
  letI : Module (ZMod p) (Additive (M ⧸ (powMonoidHom p : M →* M).range)) := AddCommGroup.zmodModule fun q => by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective q.toMul
    apply Additive.toMul.injective
    rw [toMul_nsmul, ← hy, ← QuotientGroup.mk_pow, toMul_zero, QuotientGroup.eq_one_iff]
    exact ⟨y, rfl⟩
  refine (QuotientGroup.eq_one_iff (N := (powMonoidHom p : M →* M).range) x).1 (congrArg Additive.toMul
    (exists_sep' (p := p) (x := Additive.ofMul (QuotientGroup.mk x : M ⧸ (powMonoidHom p : M →* M).range)) ?_))
  exact fun ν => h (fun y => ν (Additive.ofMul (QuotientGroup.mk y : M ⧸ (powMonoidHom p : M →* M).range)))
    fun a b => by simp

theorem extend (hT : T.HasSplitArtinAndInjectiveUnits) {G : T.H → ZMod p} (hG : G ∈ Ch T.H (ZMod p))
    (h : ∀ a ∈ T.U, (∀ w ∈ S, w ∈ T → Van (T.kummerClass a) w) → G a = 0) :
    ∃ κ ∈ T.homs (ZMod p), ∀ w ∈ T, w ∉ S → ∀ g : F.G, ↑g ∈ w.D → κ g = G (T.loc w g) := by
  classical
  have s := UnitsAndCharacters.surjective_art_of_hypU hT
  let O : Submodule (ZMod p) (T.H → ZMod p) := Ch T.H (ZMod p) ⊓
    { carrier := {χ | ∀ w ∈ T, w ∉ S → ∀ g : F.G, ↑g ∈ w.D → χ (T.loc w g) = 0}
      zero_mem' := fun _ _ _ _ _ => rfl
      add_mem' := fun a b w i o g m => by simp [a w i o g m, b w i o g m]
      smul_mem' := fun r a ha w i o g m => by simp [ha w i o g m] }
  let C := Ch T.H (ZMod p)
  have : Finite C := Module.finite_of_finite (ZMod p)
  let ev : T.U → C → ZMod p := fun a χ => χ.1 a.1
  have : Finite (Set.range ev) := inferInstance
  let X : AddSubgroup (C → ZMod p) :=
    { carrier := Set.range ev
      zero_mem' := ⟨1, funext fun χ => additiveCharacter_one χ.2⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, funext fun χ => additiveCharacter_mul χ.2 _ _⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, funext fun χ => additiveCharacter_inv χ.2 _⟩ }
  obtain ⟨y, hy⟩ := exists_of_ker (X := X) (Y := O) (fun y x => x.1 ⟨y.1, y.2.1⟩)
    (fun y y' x => by
      obtain ⟨_, a, rfl⟩ := x
      rfl)
    (fun y x x' => rfl) (fun x => x.1 ⟨G, hG⟩) (fun x x' => rfl) fun x z => by
      obtain ⟨_, a, rfl⟩ := x
      refine h a.1 a.2 fun w hw hw' => ?_
      have hv : F.prime w ∈ T.primes := T.mem_primes.2 (mem_prime_place hw')
      refine UnitsAndCharacters.van_of_prime (F.prime_place _) (c := (UnitsAndCharacters.isKummer_kummerClass s a.2).1.1) ((UnitsAndCharacters.van_kummerClass_iff_exists_pow_eq s a.2 ⟨_, hv⟩).2 ?_)
      refine exists_sep fun χ hχ => ?_
      refine z ⟨fun b => χ (T.proj ⟨_, hv⟩ b), comp_mem_additiveCharacters hχ (T.proj ⟨_, hv⟩), fun w' i o g m => ?_⟩
      show χ (T.proj ⟨_, hv⟩ (T.loc w' g)) = 0
      rw [proj_loc _ _ _ fun e => o (mem_of_place ?_), additiveCharacter_one hχ]
      exact (show F.prime w' = F.prime w from e) ▸ mem_prime_place hw
  let D : T.H → ZMod p := G - y.1
  have hD : D ∈ Ch T.H (ZMod p) := sub_mem hG y.2.1
  have zero (a) (ha : a ∈ T.U) : D a = 0 := sub_eq_zero.2 (hy ⟨ev ⟨a, ha⟩, ⟨a, ha⟩, rfl⟩).symm
  obtain ⟨κ, ch, hκ⟩ : ∃ κ ∈ UnitsAndCharacters.Ch T.LevelClassGroup (ZMod p), ∀ a, κ (T.art a) = D a :=
    ⟨_, UnitsAndCharacters.toAdd_hom_mem_Ch (T.art.toMonoidHom.liftOfSurjective s ⟨UnitsAndCharacters.additiveCharacterHom hD, fun a ha => zero a ha⟩),
      fun a => congrArg Multiplicative.toAdd (T.art.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ a)⟩
  refine ⟨_, UnitsAndCharacters.comp_mem_homs ch, fun w i o g m => ?_⟩
  show κ (T.toCl g) = _
  rw [← T.artin_loc i g m, hκ]
  simp [D, y.2.2 w i o g m]

end ArtinAllFieldsProofs.ClassCombinationCoefficients
