import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates.BaseChange
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
open scoped Classical Matrix TensorProduct
namespace ArtinAllFields.EF.Companions₂.HyperplaneSections
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
open ArtinSoluble.L.Rep.Minors (Frames)
variable {Λ A A' I C R G ν : Type} [CommRing Λ] [IsCNL Λ] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A'] [Fintype I] [Fintype ν] [DecidableEq ν] [NormedField C] [IsUltrametricDist C]

section
variable [CommRing R] [Algebra C R] (β : Module.Basis ν C R)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
include β in
theorem exists_norm [Nontrivial R] : ∃ f : RingNorm R, IsNonarchimedean f ∧ f 1 = 1 ∧ ∀ (c : C) (x : R), f (c • x) ≤ ‖c‖ * f x := by
  have := β.index_nonempty
  have L := Algebra.leftMulMatrix_injective β
  generalize Algebra.leftMulMatrix β = l at L
  obtain ⟨f, e⟩ : ∃ f : R → ℝ, ∀ x, f x = ‖l x‖ := ⟨_, fun _ => rfl⟩
  have k : IsNonarchimedean f ∧ f 1 = 1 ∧ ∀ (c : C) (x : R), f (c • x) ≤ ‖c‖ * f x := ⟨fun a b => by
    rw [e, e, e, map_add, Matrix.norm_le_iff (by positivity)]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (l a i j) (l b i j)).trans (max_le_max (l a).norm_entry_le_entrywise_sup_norm (l b).norm_entry_le_entrywise_sup_norm),
    by simp [e], by simp [e, norm_smul]⟩
  refine ⟨{ toFun := f, map_zero' := by simp [e], add_le' := by simp [e, norm_add_le], neg' := by simp [e], mul_le' := fun a b => ?_, eq_zero_of_map_eq_zero' := by simp [e, map_eq_zero_iff _ L] }, k⟩
  rw [e, e, e, map_mul, Matrix.norm_le_iff (by positivity)]
  intro i j; rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    norm_mul_le_of_le (l a).norm_entry_le_entrywise_sup_norm (l b).norm_entry_le_entrywise_sup_norm

theorem exists_lift [Algebra Λ A] [IsLocalHom (algebraMap Λ A)] (b : Module.Basis I Λ A) (i : A →+* R) (ι : 𝕆 Λ →+* R) (h : ∀ a : Λ, ι (algebraMap _ _ a) = i (algebraMap _ _ a)) :
    ∃ e : 𝕆 A →+* R, (∀ a, e (algebraMap _ _ a) = i a) ∧ ∀ a, e (𝕆.map (algebraMap Λ A) a) = ι a := by
  have lift {R : Type} [CommRing R] (i : A →+* R) (ι : 𝕆 Λ →+* R) (h : ∀ a : Λ, ι (algebraMap _ _ a) = i (algebraMap _ _ a)) :
      ∃ f : A ⊗[Λ] 𝕆 Λ →+* R, ∀ a x, f (a ⊗ₜ x) = i a * ι x := letI := (i.comp (algebraMap Λ A)).toAlgebra
    ⟨(Algebra.TensorProduct.productMap (R := Λ) ⟨i, fun _ => rfl⟩ ⟨ι, h⟩).toRingHom, fun _ _ => rfl⟩
  obtain ⟨f, hf⟩ := lift _ _ (map_alg (algebraMap Λ A))
  obtain ⟨g, hg⟩ := lift i ι h
  obtain ⟨e, he⟩ : ∃ e : 𝕆 A →+* R, ∀ x, e (f x) = g x := by
    suffices bij : Function.Bijective f from ⟨g.comp (RingEquiv.ofBijective f bij).symm.toRingHom, fun x => congrArg g ((RingEquiv.ofBijective f bij).symm_apply_apply x)⟩
    refine ⟨(injective_iff_map_eq_zero f).2 fun x z => ?_, fun y => ((frames𝕆 b).span y).elim fun r e => ⟨∑ i, b i ⊗ₜ r i, by simp only [map_sum, hf, ← e, one_mul]⟩⟩
    obtain ⟨r, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    rw [Finsupp.sum_fintype _ _ (by simp)] at z ⊢
    simp only [map_sum, hf] at z
    simp [(frames𝕆 b).indep _ z]
  exact ⟨e, fun a => by simpa only [hf, hg, map_one, mul_one] using he (a ⊗ₜ 1), fun a => by simpa only [hf, hg, map_one, one_mul] using he (1 ⊗ₜ a)⟩
end

theorem isPoint_thick [NormedCommRing R] [IsUltrametricDist R] {f : Λ →+* A} {r : A →+* Λ} [IsLocalHom r] (h : Thick f r) {b : I → A} (F : Frames f 1 b) {e : A →+* R}
    (pt : IsPoint (e.comp f)) : IsPoint e := by
  obtain ⟨M, s, s0, s1, H⟩ := pt
  obtain ⟨ρ, lt, r1⟩ := exists_between s1
  have r0 := s0.trans_lt lt
  have bd (a) : ‖e (f a)‖ ≤ M := by simpa using H 0 a
  have M0 := (norm_nonneg _).trans (bd 0)
  obtain ⟨B, le⟩ : ∃ B, ∀ y, ‖e y‖ ≤ B := ⟨∑ i, ‖e (b i)‖ * M, fun y => (F.span y).elim fun a k => by
    rw [← one_mul y, k, map_sum]; exact norm_sum_le_of_le _ fun i _ => by rw [map_mul]; exact norm_mul_le_of_le le_rfl (bd _)⟩
  have B0 := (norm_nonneg _).trans (le 0)
  obtain ⟨n, nil⟩ := h.nil
  refine ⟨B * M / ρ ^ n, ρ, r0.le, r1, fun k a m => ?_⟩
  have sup : maximalIdeal A ≤ (maximalIdeal Λ).map f ⊔ RingHom.ker r := fun a m =>
    Submodule.mem_sup.2 ⟨f (r a), Ideal.mem_map_of_mem f (map_nonunit r a m), a - f (r a), by simp [h.inv], by simp⟩
  have m : a ∈ (maximalIdeal Λ ^ (k - n)).map f := by
    obtain l | l := le_total k n
    · simp [Nat.sub_eq_zero_of_le l, Ideal.map_top]
    rw [← Nat.sub_add_cancel l] at m
    simpa [nil, Ideal.map_pow] using Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono sup _ m)
  obtain ⟨d, y, x, rfl⟩ := Submodule.mem_span_set'.1 m
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  obtain ⟨z, m, eq⟩ := (x i).2
  rw [← eq, smul_eq_mul, map_mul, div_mul_eq_mul_div, mul_div_assoc, mul_assoc]
  refine norm_mul_le_of_le (le _) ((H _ z m).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ s0 lt.le _).trans ?_) M0))
  rw [le_div_iff₀ (by positivity), ← pow_add]; exact pow_le_pow_of_le_one r0.le r1.le (by omega)

theorem spec_inv {p : ℕ} [Fact p.Prime] [PComplete p Λ] [PComplete p A] {f : Λ →+* A} {r : A →+* Λ} [IsLocalHom f] [IsLocalHom r] (h : Thick f r)
    [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : L.Edge p G) (x) : E.spec r (E.spec f x) = x := by
  have : RingHom.id _ = (E.spec r).comp (E.spec f) := L.Bdry.hom_ext (E.𝕀 Λ) (fun _ m => Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) m) fun a => by
    rw [RingHom.comp_apply, (E.extends_spec f).eq, (E.extends_spec r).eq, h.mapCoeff_mapCoeff_eq_self]; rfl
  exact (RingHom.congr_fun this x).symm

theorem injective𝕆 (p : ℕ) [Fact p.Prime] [PComplete p Λ] [IsDomain Λ] [IsPrincipalIdealRing Λ] [CharZero C] (ι : 𝕆 Λ →+* C) : Function.Injective ι := by
  have : (maximalIdeal (𝕆 Λ)).IsPrincipal := by rw [𝕆.maximalIdeal_eq]; exact .map_ringHom _ inferInstance
  have : IsPrincipalIdealRing (𝕆 Λ) := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (𝕆 Λ)).out 1 5).2 this
  refine (RingHom.injective_iff_ker_eq_bot ι).2 (by_contra fun ne => ?_)
  simpa [NeZero.ne p] using (eq_maximalIdeal ((RingHom.ker_isPrime ι).isMaximal ne)).ge (PComplete.mem_maximalIdeal p (𝕆 Λ))

variable [Group G] [TopologicalSpace G] {V : MatRep G ν Λ}
theorem map_mem_contCocycles₂ (φ : Λ →+* A) [IsLocalHom φ] {z} (h : z ∈ contCocycles Λ V.lin ∅) : (fun g i => φ (z g i)) ∈ contCocycles A (V.map φ).lin ∅ :=
  ⟨fun g k => by rw [h.1]; exact funext fun i => (map_add φ _ _).trans (congrArg _ (φ.map_mulVec (V g) (z k) i)), .pi fun i => (h.2.apply i).localHom φ, nofun⟩

theorem map_mem_contCocycles [CompactSpace G] {J : Type} [Fintype J] [DecidableEq J] [DecidableEq I] {D : Matrix J I Λ} {u} (P : Presents (V.cocycleFam Λ ∅) D u) (φ : Λ →+* A) (ψ : A →+* A') (l : IsLocalHom (ψ.comp φ))
    {z} (h : z ∈ contCocycles A (V.map φ).lin ∅) : (fun g i => ψ (z g i)) ∈ contCocycles A' (V.map (ψ.comp φ)).lin ∅ := by
  let _ := φ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have mul {B : Type} [CommRing B] (ψ : A →+* B) (g k) : ψ ∘ z (g * k) = ψ ∘ z g + (V.map φ g).map ψ *ᵥ ψ ∘ z k := by
    rw [h.1]; exact funext fun i => (map_add ψ _ _).trans (congrArg _ (ψ.map_mulVec (V.map φ g) (z k) i))
  suffices IsCont Λ z from ⟨mul ψ, .pi fun i => ((this.apply i).map (AlgHom.toLinearMap (R := Λ) ⟨ψ, fun _ => rfl⟩)).extend (IsCont.jacobson_le (ψ.comp φ)), nofun⟩
  choose x hx e using fun k : ℕ => (P (A ⧸ maximalIdeal A ^ k)).surjOn (a := fun g => Ideal.Quotient.mk _ ∘ z g)
    ⟨fun g a => (mul _ g a).trans (congrArg _ (matVec_map_algebraMap (R' := A ⧸ maximalIdeal A ^ k) (V g) (Ideal.Quotient.mk (maximalIdeal A ^ k) ∘ z a))),
      .of_isLocallyConstant <| (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
      (Filter.eventually_all.2 fun i => isCont_self_iff.1 (h.2.apply i) k g).mono fun _ h => funext fun i => Ideal.Quotient.eq.2 (h i), nofun⟩
  let j : A →ₗ[Λ] ∀ k : ℕ, A ⧸ maximalIdeal A ^ k := .pi fun k => (Ideal.Quotient.mkₐ Λ _).toLinearMap
  have inj : Function.Injective j := fun a b e => sub_eq_zero.1 <|
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top).le (Ideal.mem_iInf.2 fun k => Ideal.Quotient.eq.1 (congrFun e k))
  obtain ⟨L, LD, Lu⟩ : ∃ L : (I → Λ) →ₗ[Λ] ∀ k : ℕ, A ⧸ maximalIdeal A ^ k, (∀ i, L (D i) = j 0) ∧ ∀ g i, L (u g i) = j (z g i) :=
    ⟨.pi fun k => Fintype.linearCombination Λ (x k), fun i => funext fun k => congrFun (hx k) i, fun g i => funext fun k => congrFun₂ (e k) g i⟩
  have top : (j.range.comap L).map (Submodule.mkQ _) = (⊤ : Submodule Λ (RowCoker D)) :=
    top_unique (P.span_univ.ge.trans (Submodule.span_le.2 fun _ ⟨g, i, e⟩ => ⟨u g i, ⟨_, (Lu g i).symm⟩, e⟩))
  rw [Submodule.map_mkQ_eq_top, sup_eq_right.2 (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨0, (LD i).symm⟩))] at top
  choose y hy using fun l => Submodule.eq_top_iff'.1 top (Pi.single l 1)
  obtain rfl : j ∘ₗ Fintype.linearCombination Λ y = L := (Pi.basisFun Λ I).ext fun l => by simp [hy]
  exact ((P A).mapsTo (x := y) (funext fun i => inj (LD i))).2.congr fun g => funext fun i => inj (Lu g i)

theorem map_cpt_mem_contCocycles {p : ℕ} [Fact p.Prime] [PComplete p Λ] {E : ImagQuad p} {B : Base p} {F : Fld E} {u : B.PrimesAboveP F.K} {ρ : MatRep F.G ν A} {T : F.Lev} (h : ρ.IsRep A T.set)
    {V : MatRep _ ν Λ} {φ : Λ →+* A} (eq : cpt ρ u = V.map φ) (r : A →+* Λ) [IsLocalHom r] (inv : ∀ a, r (φ a) = a) {f : Λ →+* C} (reg : Regular f V fun g => padicIntHom p Λ (fixingCyclotomicCharacter g))
    (ψ : A →+* A') (χ : Λ →+* A') [l : IsLocalHom χ] (com : ψ.comp φ = χ) (z : contCocycles A (cpt ρ u).lin ∅) : (fun g i => ψ (z.1 g i)) ∈ contCocycles A' (V.map χ).lin ∅ := by
  have : CompactSpace u.K.fixingSubgroup := isCompact_iff_compactSpace.1 u.K.fixingSubgroup_isClosed.isCompact
  let _ := r.toAlgebra
  let _ := f.toAlgebra
  have : IsLocalHom (algebraMap A Λ) := ‹_›
  obtain rfl : cpt (ρ.base Λ) u = V := (congrArg (MatRep.map · r) eq).trans (by ext; exact inv _)
  obtain ⟨_, _, _, _, _, _, P, -⟩ := Det.exists_local (A := C) ((h.base Λ).extend Λ) reg
  subst com; exact map_mem_contCocycles P φ ψ l (eq ▸ z.2)

end ArtinAllFields.EF.Companions₂.HyperplaneSections
