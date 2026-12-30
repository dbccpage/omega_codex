import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.Main
noncomputable section
open scoped Polynomial ArtinSoluble.L.Vec.CoefficientExtension₂
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {F : Model 𝔈 K} {s : Bool}
  {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A} {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} {𝒱 : Weight N}

variable (F 𝒱) in
def HasNebentypus (ϰ : (Z2 p)ˣ →* Λˣ) (f : GL (Fin N) K → Λ) : Prop :=
  ∀ (z : (Z2 p)ˣ) x, ϰ z * algebraMap _ Λ (cycPow (∑ i, (𝒱.wt i + i)) (Vec.ofUnramifiedQuadraticIntegers F z)) * f (Vec.cen N F z * x) = f x

variable (s S) in
theorem exists_unit [IsDomain Λ] [CharZero Λ] (V : Vec.Vectors F 𝒱) (ϰ : (Z2 p)ˣ →* Λˣ) :
    ∃ l, IsUnit l ∧ ∀ f : Vec.lat K Λ 𝒱, HasNebentypus F 𝒱 ϰ f.1 → ∀ α, l * mu F s S Λ (algebraMap Λ _ ∘ f.1) α = V.a S Λ s f α :=
  (ClassicalWeights.exists_unit s S V ϰ).imp fun _ h => ⟨h.1, fun f n => h.2 f (ClassicalWeights.hasNebentypus_iff.2 n)⟩

variable (Λ s S) in
theorem exists_scal_vectors (V : Vec.Vectors F 𝒱) : ∃ l, IsUnit l ∧ ∀ f ∈ Vec.lat K (Z2 p) 𝒱, HasNebentypus F 𝒱 1 f →
    (∃ m, ∀ α, l * mu F s S Λ (algebraMap Λ _ ∘ algebraMap _ Λ ∘ f) α = V.a S Λ s ⟨algebraMap _ Λ ∘ f, m⟩ α) ∧
    ∀ ι : Λ →+* A, IsPt p ι → IsScal C F S s (1 - 𝒱.low) ι l (fun x => algebraMap _ A (V.u s 1 x.n x.χ)) (algebraMap _ Λ ∘ f) := by
  obtain ⟨l, u, e⟩ := ClassicalWeights.exists_unit (Λ := Z2 p) s S V 1
  refine ⟨_, u.map (Edge.map (ClassicalWeights.hom_id E) (algebraMap _ Λ)), fun f h n => ?_⟩
  replace n : ClassicalWeights.HasNebentypus₂ F 𝒱 1 ⟨f, h⟩ := ClassicalWeights.hasNebentypus_iff.2 n
  have m : algebraMap _ Λ ∘ f ∈ Vec.lat K Λ 𝒱 := (Vec.CoefficientExtension₂.gen Λ ⟨f, (Submodule.span_le (p := Vec.CoefficientExtension₂.integralCoefficients₂ K 𝒱)).2 (by rintro _ ⟨_, h, rfl⟩; exact h) h⟩).2
  refine ⟨⟨m, fun α => ?_⟩, fun ι => ClassicalWeights.isScal s S V u n (e _ n)⟩
  rw [← V.map S S (ClassicalWeights.hom_id E) (fun _ _ => rfl) (algebraMap (Z2 p) Λ) (fun _ => rfl) s ⟨f, h⟩ ⟨_, m⟩ fun _ => rfl, ← e _ n, map_mul,
    ClassicalWeights.map_μ (S' := S) (f := ⟨f, h⟩) (f' := ⟨_, m⟩) s S _ (fun _ _ => rfl) (algebraMap (Z2 p) Λ) (fun _ => rfl) fun _ => rfl]; rfl

theorem ClassicalWeights.IsPrimitiveReferenceFunction.hasNeb {φ} (r : ClassicalWeights.IsPrimitiveReferenceFunction F 𝒱 φ) : HasNebentypus F 𝒱 1 φ := fun z x => by
  rw [MonoidHom.one_apply, Units.val_one, one_mul]; exact congrFun (r.neb z) x

theorem reference_mem_lat_and_hasNebentypus : ref (Z2 p) 𝒱.wt ∈ Vec.lat K (Z2 p) 𝒱 ∧ HasNebentypus F 𝒱 1 (ref (Z2 p) 𝒱.wt) :=
  have r := ClassicalWeights.isPrimitiveReferenceFunction_ref F 𝒱
  ⟨(Vec.CoefficientExtension₂.gen (Z2 p) ⟨_, r.mem⟩).2, r.hasNeb⟩

variable (Λ C A F s S) in
theorem exists_isScal_reference {w : Fin N → ℤ} (hw : StrictAnti w) (hb : ∀ i, 1 ≤ w i + b) :
    ∃ (l : _) (c : Vec.Pt K → ℂ_[p]), ∀ ι : Λ →+* A, IsPt p ι → IsScal C F S s b ι l (algebraMap _ A ∘ c) (ref Λ w) := by
  obtain ⟨𝒱, rfl⟩ := Weight.exists_of_wt (NeZero.pos N) hw
  obtain ⟨V⟩ := Vec.nonempty_vectors Fact.out F 𝒱
  obtain ⟨l, -, h⟩ := exists_scal_vectors (C := C) (A := A) s Λ S V
  obtain ⟨i, e⟩ := 𝒱.isLeast.1
  rw [show ref (K := K) Λ 𝒱.wt = algebraMap _ Λ ∘ ref (Z2 p) 𝒱.wt from funext fun x => by
    simp only [Function.comp_apply, ref, apply_ite (algebraMap (Z2 p) Λ), map_zero, Algebra.algebraMap_self_apply]]
  exact ⟨l, fun x => V.u s 1 x.n x.χ, fun ι hι => ((h _ (reference_mem_lat_and_hasNebentypus (F := F)).1 reference_mem_lat_and_hasNebentypus.2).2 ι hι).mono (by linarith [hb i])⟩

theorem Par.strictAnti_wts (P : Par N) : StrictAnti P.twistedWeights := fun i j h => by
  have := P.𝒱.anti h; have := P.𝒱.anti (Fin.rev_lt_rev.2 h)
  have := P.𝒱.highestWeightEq i; have := P.𝒱.highestWeightEq j; have := P.𝒱.highestWeightEq i.rev; have := P.𝒱.highestWeightEq j.rev
  have := i.val_rev; have := j.val_rev
  unfold Par.twistedWeights; cases P.o <;> dsimp only [cond] <;> omega
theorem Par.one_le_wts_add_big (P : Par N) (i) : 1 ≤ P.twistedWeights i + P.big := by
  have le (i) : P.𝒱.hw i ≤ ∑ i, P.𝒱.hw i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := le i.rev; have := le_abs_self P.k
  unfold Par.twistedWeights Par.big; cases P.o <;> dsimp only [cond] <;> omega

theorem Par.isScal_iff [Algebra (NormalClosureIntegers K)[X] Λ] [HasQuad K] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] Λ] (P : Par N) (h0 : algebraMap (NormalClosureIntegers K)[X] Λ .X = 0) (hι : IsPt p ι)
    (hb : P.big ≤ b) : IsScal C F S P.s b ι l c (P.hiIn Λ) ↔ IsScal C F S P.s b ι l c (ref Λ P.twistedWeights) := by
  obtain ⟨𝒱, w⟩ := Weight.exists_of_wt (NeZero.pos N) P.strictAnti_wts
  obtain ⟨V⟩ := Vec.nonempty_vectors Fact.out F 𝒱
  obtain ⟨l₀, -, h⟩ := exists_scal_vectors (C := C) (A := A) P.s Λ S V
  have le : 1 - 𝒱.low ≤ b := by obtain ⟨i, e⟩ := 𝒱.isLeast.1; linarith [P.one_le_wts_add_big i, congrFun w i]
  have key {φ} (r : ClassicalWeights.IsPrimitiveReferenceFunction F 𝒱 φ) := (((h φ (Vec.CoefficientExtension₂.gen (Z2 p) ⟨_, r.mem⟩).2 r.hasNeb).2 ι hι).mono le).iff (l' := l) (c' := c) hι.1
    (mu_unit (x := 1) (ClassicalWeights.cont_lat (Vec.CoefficientExtension₂.gen Λ ⟨_, r.mem⟩).2) (ClassicalWeights.supp_lat (Vec.CoefficientExtension₂.gen Λ ⟨_, r.mem⟩).2) (r.unit.map (algebraMap _ Λ)))
  obtain ⟨φ, r, e⟩ := ClassicalWeights.exists_hiIn F 𝒱 (lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)) P w h0
  rw [e, key r, ← key (ClassicalWeights.isPrimitiveReferenceFunction_ref F 𝒱), w]
  exact Eq.to_iff (congrArg _ (funext fun x => by simp only [Function.comp_apply, ref, apply_ite (algebraMap (Z2 p) Λ), map_zero, Algebra.algebraMap_self_apply]))

end ArtinAllFields.EF.An
