import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLifting.DescendedObstruction
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CharacterLinearization.Algebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftOfKilledObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinAllFields.Gal.Pres ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem chars {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (S : D.K.Lev)
    (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (hp : (p : C) ∈ maximalIdeal C)
    (N : Ideal C) (hN : N * N = ⊥) [Module R₀ N] (t : Fin n → C) (ht : ∀ j, ∀ z ∈ N, t j * z = 0)
    (x₀ : D.K.G → El n C) (hlc : IsLocallyConstant x₀) (h1 : x₀ 1 = 1)
    (hinv : ∀ a, ∀ j ∈ inertiaOff D.K.G S.set, x₀ (a * j) = x₀ a)
    (hoff : ∀ w ∉ S.set, ∀ j : D.K.G, (j : 𝔾 p) ∈ w.I → ∀ a : D.K.G, a⁻¹ * j * a ∈ inertiaOff D.K.G S.set)
    (hres : ∀ a, Resid N (x₀ a) (X a)) (hunit : ∀ a j, IsUnit (tail j (x₀ a).y)) (hXu : ∀ a j, IsUnit (tail j (X a).y))
    (hx₀ : ∀ a, x₀ a - 1 ∈ el (maximalIdeal C))
    (N₀ : Submodule R₀ N) [Finite N₀] (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hc : ∀ a b, groupLaw₂ t (x₀ a) (x₀ b) = groupLaw₂ t (1 + ι₀ N N₀ (c a b)) (x₀ (a * b)))
    {σ : Type} [Fintype σ] (v : σ → Place p) (hv : ∀ i, (D.K.prime (v i)).place = v i)
    (y : σ → D.K.G → El n C) (hylc : ∀ i, IsLocallyConstant (y i))
    (hyh : ∀ i a b, ↑a ∈ (v i).D → ↑b ∈ (v i).D → y i (a * b) = groupLaw₂ t (y i a) (y i b))
    (s : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (hs : ∀ i a, ↑a ∈ (v i).D → x₀ a = groupLaw₂ t (1 + ι₀ N N₀ (s i a)) (y i a))
    (htors : ∀ i, Wild (D.K.prime (v i)) → ∀ a : D.K.G, a ∈ Tors (D.K.prime (v i)) →
      Matrix.det (toMat t (y i a).y) = 1 ∧ ∀ j, El.a t (y i a) j = 1) :
    ∃ (M₁ : Type) (_ : AddCommGroup M₁) (_ : Finite M₁) (π : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ M₁) (u₁ : D.K.G → M₁) (e : ℕ),
      (∀ m : M₁, p ^ e • m = 0) ∧ (∀ m : N₀, p ^ e • m = 0) ∧ (∀ g m, π (obstructionRep X N₀ g m) = π m) ∧ SmoothOn ⊤ u₁ ∧
      (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
      (∀ a b, π (c a b) = u₁ b - u₁ (a * b) + u₁ a) ∧
      (∀ i, Wild (D.K.prime (v i)) → ∃ χ : D.K.G → M₁, (∀ a b : Dec (D.K.prime (v i)), χ (a * b) = χ a + χ b) ∧
        SmoothOn (v i).D χ ∧ (∀ a : Dec (D.K.prime (v i)), ↑a ∈ Tors (D.K.prime (v i)) → χ a = 0) ∧
        ∀ a : D.K.G, ↑a ∈ (v i).D → π (s i a) - u₁ a = χ a) ∧
      ∀ (ē : N₀ →+ ZMod (p ^ e)) (j : Fin (n + 1)), ∃ ê : M₁ →+ ZMod (p ^ e), ∀ (x : MatrixVectorAlgebra n R₀) (z : N₀),
        ê (π (x ⊗ₜ[R₀] z)) = ē ((∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z) := by
  classical
  open ArtinAllFieldsProofs.KernelCharLinearisation in
  obtain ⟨e, he, hpow⟩ := exists_exponent (C := C) hp
  have hq : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have : NeZero (p ^ e) := ⟨hq.ne'⟩
  have hq0 : ((p ^ e : ℕ) : C) = 0 := by rw [Nat.cast_pow, he]
  have hu₀ : ∀ a j, IsUnit (chars' t (x₀ a) j) := fun a j =>
    IsUnit.of_pow_eq_one (hpow _ (chars'_res t (hx₀ a) j)) hq.ne'
  let U : El n C → Additive (Fin (n + 1) → Cˣ) := fun g => toUnits (chars' t g)
  let P := charsKer N hN N₀ (n := n)
  have key : ∀ (g : El n C) (m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) (h : El n C), g = groupLaw₂ t (1 + ι₀ N N₀ m) h →
      (∀ j, IsUnit (chars' t g j)) → U g = P m + U h := by
    intro g m h hg hgu
    obtain ⟨hm, em⟩ := toUnits_one_add N hN t ht N₀ m
    have hh : ∀ j, IsUnit (chars' t h j) := fun j => by
      have := hgu j
      rw [hg, characters_gmul] at this
      exact isUnit_of_mul_isUnit_right this
    simp only [U, P, hg, characters_gmul, toUnits_mul hm hh, em]
  have fin : (Set.range (U ∘ x₀) ∪ Set.range P).Finite :=
    (hlc.comp U).range_finite.union (charsKer_range_finite N hN N₀)
  obtain ⟨hfin, hkill⟩ := closure_finite fin hq (by
    rintro _ (⟨a, rfl⟩ | ⟨m, rfl⟩)
    · exact toUnits_nsmul (hu₀ a) fun j => hpow _ (chars'_res t (hx₀ a) j)
    · exact charsKer_nsmul N hN N₀ hq0 m)
  let H := AddSubgroup.closure (Set.range (U ∘ x₀) ∪ Set.range P)
  let π : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ H := P.codRestrict H fun m => AddSubgroup.subset_closure (.inr ⟨m, rfl⟩)
  let u₁ : D.K.G → H := fun a => ⟨U (x₀ a), AddSubgroup.subset_closure (.inl ⟨a, rfl⟩)⟩
  refine ⟨H, inferInstance, hfin, π, u₁, e, fun m => Subtype.ext (hkill _ m.2),
    fun m => Subtype.ext (Subtype.ext (by simp [he])), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g m
    refine Subtype.ext ?_
    show P (obstructionRep X N₀ g m) = P m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      have e1 : obstructionRep X N₀ g (x ⊗ₜ z) = (X g * x * X g⁻¹) ⊗ₜ z := by
        simp [obstructionRep, adX]
      have hg : X g * X g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [e1]
      exact congrArg Additive.ofMul (funext fun j => by rw [tailTraceContraction_conj N N₀ hg j x z])
    | add a b ha hb => simp [map_add, ha, hb]
  · exact ArtinSoluble.Selmer.smoothOn_of (hlc.comp fun g => U g) ⊤ |>.imp fun _ h a b ha hb hb' => Subtype.ext (h a b ha hb hb')
  · intro w hw a j hj
    refine Subtype.ext (congrArg U (hinv a j ?_))
    simpa using hoff w hw j hj 1
  · intro a b
    refine Subtype.ext ?_
    show P (c a b) = U (x₀ b) - U (x₀ (a * b)) + U (x₀ a)
    have e1 : U (groupLaw₂ t (x₀ a) (x₀ b)) = U (x₀ a) + U (x₀ b) := by
      simp only [U, characters_gmul, toUnits_mul (hu₀ a) (hu₀ b)]
    have e2 := key _ _ _ (hc a b) fun j => by rw [characters_gmul]; exact (hu₀ a j).mul (hu₀ b j)
    rw [e1] at e2
    calc P (c a b) = (P (c a b) + U (x₀ (a * b))) - U (x₀ (a * b)) := (add_sub_cancel_right _ _).symm
      _ = U (x₀ a) + U (x₀ b) - U (x₀ (a * b)) := by rw [← e2]
      _ = _ := by abel
  · intro i hi
    have mem : ∀ a : D.K.G, a ∈ Dec (D.K.prime (v i)) → (a : 𝔾 p) ∈ (v i).D := fun a ha => by
      have h : (a : 𝔾 p) ∈ (D.K.prime (v i)).place.D := ha
      rwa [hv] at h
    have val : ∀ a : D.K.G, (a : 𝔾 p) ∈ (v i).D → P (s i a) - U (x₀ a) = -U (y i a) := fun a ha => by
      rw [key _ _ _ (hs i a ha) (hu₀ a)]; abel
    have hy : ∀ a : D.K.G, (a : 𝔾 p) ∈ (v i).D → ∀ j, IsUnit (chars' t (y i a) j) := fun a ha j => by
      have := hu₀ a j
      rw [hs i a ha, characters_gmul] at this
      exact isUnit_of_mul_isUnit_right this
    refine ⟨fun a => π (s i a) - u₁ a, ?_, ?_, ?_, fun a _ => rfl⟩
    · rintro ⟨a, ha⟩ ⟨b, hb⟩
      refine Subtype.ext ?_
      show P (s i (a * b)) - U (x₀ (a * b)) = (P (s i a) - U (x₀ a)) + (P (s i b) - U (x₀ b))
      have ha' := mem a ha
      have hb' := mem b hb
      rw [val a ha', val b hb', val (a * b) (mul_mem ha' hb'), hyh i a b ha' hb']
      simp only [U, characters_gmul, toUnits_mul (hy a ha') (hy b hb'), neg_add]
    · obtain ⟨V, hV⟩ := ArtinSoluble.Selmer.smoothOn_of ((hylc i).comp fun g => U g) (v i).D
      refine ⟨V, fun a b ha hb hb' => Subtype.ext ?_⟩
      show P (s i (a * b)) - U (x₀ (a * b)) = P (s i a) - U (x₀ a)
      rw [val a ha, val (a * b) (mul_mem ha hb)]
      exact congrArg Neg.neg (hV a b ha hb hb')
    · rintro ⟨a, ha⟩ hat
      refine Subtype.ext ?_
      show P (s i a) - U (x₀ a) = 0
      obtain ⟨hd, hA⟩ := htors i hi a hat
      rw [val a (mem a ha)]
      simp only [U, chars'_eq_one t hd hA, toUnits_one, neg_zero]
  · intro ē j
    obtain ⟨f, hf⟩ := exists_factor (fun b : H => Subtype.ext (hkill _ b.2)) π (ē.comp (tailTraceContraction N N₀ j).toAddMonoidHom)
      fun m hm => by
        have h0 : P m = 0 := congrArg Subtype.val hm
        simp [tailTraceContraction_eq_zero N hN N₀ h0 j]
    exact ⟨f, fun x z => hf (x ⊗ₜ z)⟩

end ArtinAllFieldsProofs.LiftOfKilledObstruction
