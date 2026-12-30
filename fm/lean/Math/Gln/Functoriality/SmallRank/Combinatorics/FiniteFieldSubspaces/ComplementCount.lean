import Mathlib
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LatticeOperatorsResultant
section
open Module
noncomputable section
namespace MiddleDegreeVanishing
namespace ComplementCount
variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]

theorem card_compl [FiniteDimensional k E] (p : Submodule k E) :
    Nat.card {q : Submodule k E // IsCompl p q} = Nat.card k ^ (finrank k (E ⧸ p) * finrank k p) := by
  obtain ⟨q₀, h₀⟩ := p.exists_isCompl
  rw [Nat.card_congr p.isComplEquivProj]
  have e : {f : E →ₗ[k] p // ∀ x : p, f x = x} ≃ (q₀ →ₗ[k] p) :=
    { toFun := fun f => f.1.comp q₀.subtype
      invFun := fun ψ => ⟨LinearMap.ofIsCompl h₀ LinearMap.id ψ, fun x => LinearMap.ofIsCompl_apply_left h₀ x⟩
      left_inv := fun f => Subtype.ext (LinearMap.ofIsCompl_eq h₀ (fun u => (f.2 u).symm) (fun u => rfl))
      right_inv := fun ψ => LinearMap.ext fun u => LinearMap.ofIsCompl_apply_right h₀ u }
  have h1 := Submodule.finrank_add_eq_of_isCompl h₀
  have h2 := p.finrank_quotient_add_finrank
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := k), Module.finrank_linearMap]
  congr 2
  omega

theorem compl_iff {P : Submodule k E} (q₁ q₂ : Submodule k P) :
    IsCompl q₁ q₂ ↔ q₁.map P.subtype ⊓ q₂.map P.subtype = ⊥ ∧ q₁.map P.subtype ⊔ q₂.map P.subtype = P := by
  have hi := Submodule.map_injective_of_injective P.injective_subtype
  rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← Submodule.map_sup, ← Submodule.map_inf _ P.injective_subtype]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Submodule.map_bot, Submodule.map_subtype_top]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hi ?_, hi ?_⟩
    · rw [h1, Submodule.map_bot]
    · rw [h2, Submodule.map_subtype_top]

def relativeComplementEquiv (W P : Submodule k E) (hWP : W ≤ P) :
    {S : Submodule k E // S ⊓ W = ⊥ ∧ S ⊔ W = P} ≃ {q : Submodule k P // IsCompl (W.comap P.subtype) q} where
  toFun S := ⟨S.1.comap P.subtype, by
    have hS : S.1 ≤ P := le_sup_left.trans S.2.2.le
    rw [compl_iff, Submodule.map_comap_subtype, Submodule.map_comap_subtype, inf_eq_right.2 hWP,
      inf_eq_right.2 hS, inf_comm, sup_comm]
    exact S.2⟩
  invFun q := ⟨q.1.map P.subtype, by
    have h := (compl_iff _ _).1 q.2
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hWP] at h
    rw [inf_comm, sup_comm]
    exact h⟩
  left_inv S := by
    have hS : S.1 ≤ P := le_sup_left.trans S.2.2.le
    exact Subtype.ext (by simp only [Submodule.map_comap_subtype, inf_eq_right.2 hS])
  right_inv q := Subtype.ext (Submodule.comap_map_eq_of_injective P.injective_subtype _)

theorem card_zero [FiniteDimensional k E] (W P : Submodule k E) (hWP : W ≤ P) :
    Nat.card {S : Submodule k E // S ⊓ W = ⊥ ∧ S ⊔ W = P} =
      Nat.card k ^ ((finrank k P - finrank k W) * finrank k W) := by
  rw [Nat.card_congr (relativeComplementEquiv W P hWP), card_compl]
  have h1 := (W.comap P.subtype).finrank_quotient_add_finrank
  have h2 : finrank k (W.comap P.subtype) = finrank k W := (Submodule.comapSubtypeEquivOfLe hWP).finrank_eq
  congr 2
  · omega

theorem comap_map_of_le {A X : Submodule k E} (h : A ≤ X) : (X.map A.mkQ).comap A.mkQ = X := by
  rw [Submodule.comap_map_mkQ, sup_eq_right.2 h]

theorem inf_iff {A W X : Submodule k E} (hW : A ≤ W) (hX : A ≤ X) :
    X ⊓ W = A ↔ X.map A.mkQ ⊓ W.map A.mkQ = ⊥ := by
  have hc : Function.Injective (Submodule.comap A.mkQ) :=
    Submodule.comap_injective_of_surjective A.mkQ_surjective
  rw [← hc.eq_iff, Submodule.comap_inf, comap_map_of_le hX, comap_map_of_le hW, Submodule.comap_bot,
    Submodule.ker_mkQ]

theorem sup_iff {A W X P : Submodule k E} (hX : A ≤ X) (hP : A ≤ P) :
    X ⊔ W = P ↔ X.map A.mkQ ⊔ W.map A.mkQ = P.map A.mkQ := by
  rw [← Submodule.map_sup]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg (Submodule.comap A.mkQ) h
    rwa [comap_map_of_le (hX.trans le_sup_left), comap_map_of_le hP] at this

theorem le_comapQ (A : Submodule k E) (S' : Submodule k (E ⧸ A)) : A ≤ S'.comap A.mkQ := fun x hx => by
  rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).2 hx]
  exact zero_mem _

def quotientComplementEquiv (A W P : Submodule k E) (hAW : A ≤ W) (hWP : W ≤ P) :
    {S : Submodule k E // S ⊓ W = A ∧ S ⊔ W = P} ≃
      {S' : Submodule k (E ⧸ A) // S' ⊓ W.map A.mkQ = ⊥ ∧ S' ⊔ W.map A.mkQ = P.map A.mkQ} where
  toFun S := ⟨S.1.map A.mkQ, by
    have hX : A ≤ S.1 := S.2.1.ge.trans inf_le_left
    exact ⟨(inf_iff hAW hX).1 S.2.1, (sup_iff hX (hAW.trans hWP)).1 S.2.2⟩⟩
  invFun S' := ⟨S'.1.comap A.mkQ, by
    have hX := le_comapQ A S'.1
    have hm : (S'.1.comap A.mkQ).map A.mkQ = S'.1 := Submodule.map_comap_eq_of_surjective A.mkQ_surjective _
    refine ⟨(inf_iff hAW hX).2 ?_, (sup_iff hX (hAW.trans hWP)).2 ?_⟩
    · rw [hm]; exact S'.2.1
    · rw [hm]; exact S'.2.2⟩
  left_inv S := Subtype.ext (comap_map_of_le (S.2.1.ge.trans inf_le_left))
  right_inv S' := Subtype.ext (Submodule.map_comap_eq_of_surjective A.mkQ_surjective _)

theorem finrank_mapQ [FiniteDimensional k E] {A W : Submodule k E} (h : A ≤ W) :
    finrank k (W.map A.mkQ) + finrank k A = finrank k W := by
  have e1 : LinearMap.range (A.mkQ.comp W.subtype) = W.map A.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have e2 : LinearMap.ker (A.mkQ.comp W.subtype) = A.comap W.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have := LinearMap.finrank_range_add_finrank_ker (A.mkQ.comp W.subtype)
  rw [e1, e2, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at this
  exact this

theorem card_sub [FiniteDimensional k E] (A W P : Submodule k E) (hAW : A ≤ W) (hWP : W ≤ P) :
    Nat.card {S : Submodule k E // S ⊓ W = A ∧ S ⊔ W = P} =
      Nat.card k ^ ((finrank k P - finrank k W) * (finrank k W - finrank k A)) := by
  rw [Nat.card_congr (quotientComplementEquiv A W P hAW hWP), card_zero _ _ (Submodule.map_mono hWP)]
  have h1 := finrank_mapQ hAW
  have h2 := finrank_mapQ (hAW.trans hWP)
  congr 2 <;> omega

theorem img_iff (W S : Submodule k E) (B : Submodule k (E ⧸ W)) : S.map W.mkQ = B ↔ S ⊔ W = B.comap W.mkQ := by
  constructor
  · intro h; rw [← h, Submodule.comap_map_mkQ, sup_comm]
  · intro h
    rw [← Submodule.map_comap_eq_of_surjective W.mkQ_surjective B, ← h, Submodule.map_sup, Submodule.mkQ_map_self,
      sup_bot_eq]

theorem card_img [FiniteDimensional k E] (W A : Submodule k E) (hA : A ≤ W) (B : Submodule k (E ⧸ W)) :
    Nat.card {S : Submodule k E // S ⊓ W = A ∧ S.map W.mkQ = B} =
      Nat.card k ^ (finrank k B * (finrank k W - finrank k A)) := by
  have hWP : W ≤ B.comap W.mkQ := le_comapQ W B
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun S => and_congr_right_iff.2 fun _ => img_iff W S B),
    card_sub A W _ hA hWP]
  have h := finrank_mapQ hWP
  rw [Submodule.map_comap_eq_of_surjective W.mkQ_surjective] at h
  congr 2
  omega

end ComplementCount
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Module
noncomputable section
namespace MiddleDegreeVanishing
namespace SubspaceFibreCount
open UnitarySimilitudeShimura.CC ComplementCount
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def cand (W : Submodule k (Fin m → k)) (d : ℕ) : Finset (Submodule k (Fin m → k) × Submodule k (Fin m → k)) :=
  (Set.toFinite {p : Submodule k (Fin m → k) × Submodule k (Fin m → k) |
    p.1 ≤ W ∧ W ≤ p.2 ∧ finrank k p.1 + finrank k p.2 = d + finrank k W}).toFinset

theorem mem_cand_iff_le_and_finrank {W : Submodule k (Fin m → k)} {d : ℕ} {p : Submodule k (Fin m → k) × Submodule k (Fin m → k)} :
    p ∈ cand W d ↔ p.1 ≤ W ∧ W ≤ p.2 ∧ finrank k p.1 + finrank k p.2 = d + finrank k W := by
  simp [cand]

theorem card_fibre (W : Submodule k (Fin m → k)) (d : ℕ) {p : Submodule k (Fin m → k) × Submodule k (Fin m → k)}
    (hp : p ∈ cand W d) :
    ((subs k m d).filter fun S => (S ⊓ W, S ⊔ W) = p).card =
      Fintype.card k ^ ((finrank k p.2 - finrank k W) * (finrank k W - finrank k p.1)) := by
  obtain ⟨h1, h2, h3⟩ := mem_cand_iff_le_and_finrank.1 hp
  have hs : (Set.toFinite {S : Submodule k (Fin m → k) | S ⊓ W = p.1 ∧ S ⊔ W = p.2}).toFinset =
      (subs k m d).filter fun S => (S ⊓ W, S ⊔ W) = p := by
    ext S
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, mem_subspacesOfDim_iff]
    constructor
    · rintro ⟨e1, e2⟩
      have := Submodule.finrank_sup_add_finrank_inf_eq S W
      rw [e1, e2] at this
      exact ⟨by omega, by rw [e1, e2]⟩
    · rintro ⟨_, e⟩
      rw [← e]
      exact ⟨rfl, rfl⟩
  rw [← hs, ← Nat.card_eq_card_finite_toFinset, ← Nat.card_eq_fintype_card]
  exact card_sub p.1 W p.2 h1 h2

theorem sum_split {M : Type} [AddCommMonoid M] (W : Submodule k (Fin m → k)) (d : ℕ)
    (f : Submodule k (Fin m → k) → Submodule k (Fin m → k) → M) :
    ∑ S ∈ subs k m d, f (S ⊓ W) (S ⊔ W) =
      ∑ p ∈ cand W d, (Fintype.card k ^ ((finrank k p.2 - finrank k W) * (finrank k W - finrank k p.1))) •
        f p.1 p.2 := by
  have hm : ∀ S ∈ subs k m d, (S ⊓ W, S ⊔ W) ∈ cand W d := fun S hS => by
    have := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [mem_subspacesOfDim_iff] at hS
    exact mem_cand_iff_le_and_finrank.2 ⟨inf_le_right, le_sup_right, by simp only; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_congr rfl (fun S hS => by rw [show f (S ⊓ W) (S ⊔ W) = f p.1 p.2 by
    rw [← (Finset.mem_filter.1 hS).2]]), Finset.sum_const, card_fibre W d hp]

end SubspaceFibreCount
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Module
noncomputable section
namespace MiddleDegreeVanishing
namespace SubspaceFibreSum
open UnitarySimilitudeShimura.CC SubspaceFibreCount
variable {k : Type} [Field k] [Fintype k]

theorem split {M : Type} [AddCommMonoid M] (W : Submodule k (Fin 4 → k)) (hW : finrank k W = 2) (d : ℕ)
    (h : Submodule k (Fin 4 → k) × Submodule k (Fin 4 → k) → M) :
    ∑ p ∈ cand W d, h p = ∑ i ∈ Finset.range 3, ∑ p ∈ (cand W d).filter (fun p => finrank k p.1 = i), h p := by
  have hm : ∀ p ∈ cand W d, (fun p : Submodule k (Fin 4 → k) × Submodule k (Fin 4 → k) => finrank k p.1) p ∈
      Finset.range 3 := fun p hp => by
    have := Submodule.finrank_mono (mem_cand_iff_le_and_finrank.1 hp).1
    simp only [Finset.mem_range]; omega
  exact (Finset.sum_fiberwise_of_maps_to hm h).symm

theorem dims {W : Submodule k (Fin 4 → k)} (hW : finrank k W = 2) {d i : ℕ}
    {p : Submodule k (Fin 4 → k) × Submodule k (Fin 4 → k)}
    (hp : p ∈ (cand W d).filter (fun p => finrank k p.1 = i)) :
    finrank k p.2 = d + 2 - i ∧ i ≤ d ∧ d + 2 ≤ i + 4 := by
  obtain ⟨hp, hi⟩ := Finset.mem_filter.1 hp
  obtain ⟨_, h2, h3⟩ := mem_cand_iff_le_and_finrank.1 hp
  have a1 := Submodule.finrank_mono h2
  have a2 := Submodule.finrank_le p.2
  rw [Module.finrank_fin_fun] at a2
  omega

theorem fibSum {M : Type} [AddCommMonoid M] {W : Submodule k (Fin 4 → k)} (hW : finrank k W = 2) (d i : ℕ)
    (g : Submodule k (Fin 4 → k) → Submodule k (Fin 4 → k) → M) :
    ∑ p ∈ (cand W d).filter (fun p => finrank k p.1 = i),
      (Fintype.card k ^ ((finrank k p.2 - finrank k W) * (finrank k W - finrank k p.1))) • g p.1 p.2 =
      (Fintype.card k ^ ((d - i) * (2 - i))) • ∑ p ∈ (cand W d).filter (fun p => finrank k p.1 = i), g p.1 p.2 := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨e, _, _⟩ := dims hW hp
  rw [e, hW, (Finset.mem_filter.1 hp).2]
  congr 3
  omega

theorem sum_filter_finrank_eq_zero {W : Submodule k (Fin 4 → k)} (hW : finrank k W = 2) {d i : ℕ} (h : d < i ∨ i + 4 < d + 2)
    {M : Type} [AddCommMonoid M] (g : Submodule k (Fin 4 → k) × Submodule k (Fin 4 → k) → M) :
    ∑ p ∈ (cand W d).filter (fun p => finrank k p.1 = i), g p = 0 := by
  refine Finset.sum_eq_zero fun p hp => ?_
  have := dims hW hp
  omega

end SubspaceFibreSum
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Module
noncomputable section
namespace MiddleDegreeVanishing
namespace EichlerShimuraSubspace
open UnitarySimilitudeShimura.CC EichlerShimuraSatake EichlerShimuraLattice SubspaceFibreCount SubspaceFibreSum

def oneFirstSecondSequence {R : Type} [Ring R] (u₁ u₂ : R) : ℕ → R
  | 0 => 1
  | 1 => u₁
  | _ => u₂

def EichlerShimuraSubspaceDecomp : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') →
  (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∃ u₁ u₂ v₁ v₂ : Module.End ℤ (α →₀ ℤ), (∀ a ∈ ({u₁, u₂, v₁, v₂} : Set _), ∀ b ∈ ({u₁, u₂, v₁, v₂} : Set _),
    a * b = b * a) ∧
    (∀ y, Finsupp.lmapDomain ℤ ℤ π (Finsupp.lmapDomain ℤ ℤ φ y) = v₂ (Finsupp.lmapDomain ℤ ℤ π y)) ∧
    ∀ x : LocalGL4 w ⧸ KLf w, ∃ (Wb : Submodule (kw w) (Fin 4 → kw w)) (cl : Submodule (kw w) (Fin 4 → kw w) →
      Submodule (kw w) (Fin 4 → kw w) → α), finrank (kw w) Wb = 2 ∧
      (∀ j, 1 ≤ j → j ≤ 4 → Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single x 1)) =
        ∑ S ∈ subs (kw w) 4 (4 - j), Finsupp.single (cl (S ⊓ Wb) (S ⊔ Wb)) 1) ∧
      ∀ a b, a ≤ 2 → b ≤ 2 → 1 ≤ a + b → oneFirstSecondSequence u₁ u₂ a (oneFirstSecondSequence v₁ v₂ b (Finsupp.single (π x) 1)) =
        ∑ p ∈ (cand Wb (4 - a - b)).filter (fun p => finrank (kw w) p.1 = 2 - a), Finsupp.single (cl p.1 p.2) 1

theorem keySum {k M : Type} [Field k] [Fintype k] [AddCommMonoid M] (Wb : Submodule k (Fin 4 → k))
    (hW : finrank k Wb = 2) (j : ℕ) (g : Submodule k (Fin 4 → k) → Submodule k (Fin 4 → k) → M) :
    ∑ S ∈ subs k 4 (4 - j), g (S ⊓ Wb) (S ⊔ Wb) = ∑ i ∈ Finset.range 3, (Fintype.card k ^ ((4 - j - i) * (2 - i))) •
      ∑ p ∈ (cand Wb (4 - j)).filter (fun p => finrank k p.1 = i), g p.1 p.2 := by
  rw [sum_split Wb (4 - j) g, split Wb hW]
  exact Finset.sum_congr rfl fun i _ => fibSum hW (4 - j) i g

theorem eichlerShimuraLatticeDecomp_of_subspace (h : EichlerShimuraSubspaceDecomp) : EichlerShimuraLatticeDecomp := by
  intro E _ _ w W α π φ hW hπ hπ' hφ
  obtain ⟨u₁, u₂, v₁, v₂, hc, hF, hx⟩ := h E w W α π φ hW hπ hπ' hφ
  refine ⟨u₁, u₂, v₁, v₂, hc, fun j hj1 hj4 y => ?_, hF⟩
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single x c =>
    rw [← Finsupp.smul_single_one, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    obtain ⟨Wb, cl, hW2, hT, hUV⟩ := hx x
    rw [hT j hj1 hj4, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      keySum Wb hW2 j (fun A P => Finsupp.single (cl A P) (1 : ℤ)), ← card_residueField_eq (w := w)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    interval_cases j
    · have h10 := hUV 1 0 (by norm_num) (by norm_num) (by norm_num)
      have h01 := hUV 0 1 (by norm_num) (by norm_num) (by norm_num)
      simp only [oneFirstSecondSequence, Module.End.one_apply, Nat.reduceSub] at h10 h01
      rw [sum_filter_finrank_eq_zero hW2 (d := 4 - 1) (i := 0) (by norm_num)]
      simp only [tSat, LinearMap.add_apply, Module.End.mul_apply, ← Nat.cast_pow, Module.End.natCast_apply,
        Nat.reduceSub, Nat.reduceMul, pow_zero, one_smul, smul_zero, zero_add, h10, h01]
    · have h20 := hUV 2 0 (by norm_num) (by norm_num) (by norm_num)
      have h11 := hUV 1 1 (by norm_num) (by norm_num) (by norm_num)
      have h02 := hUV 0 2 (by norm_num) (by norm_num) (by norm_num)
      simp only [oneFirstSecondSequence, Module.End.one_apply, Nat.reduceSub] at h20 h11 h02
      simp only [tSat, LinearMap.add_apply, Module.End.mul_apply, ← Nat.cast_pow, Module.End.natCast_apply,
        Nat.reduceSub, Nat.reduceMul, pow_zero, pow_one, one_smul, h20, h11, h02]
    · have h21 := hUV 2 1 (by norm_num) (by norm_num) (by norm_num)
      have h12 := hUV 1 2 (by norm_num) (by norm_num) (by norm_num)
      simp only [oneFirstSecondSequence, Nat.reduceSub] at h21 h12
      rw [sum_filter_finrank_eq_zero hW2 (d := 4 - 3) (i := 2) (by norm_num)]
      simp only [tSat, LinearMap.add_apply, Module.End.mul_apply, ← Nat.cast_pow, Module.End.natCast_apply,
        Nat.reduceSub, Nat.reduceMul, pow_zero, one_smul, smul_zero, add_zero, h21, h12]
    · have h22 := hUV 2 2 (by norm_num) (by norm_num) (by norm_num)
      simp only [oneFirstSecondSequence, Nat.reduceSub] at h22
      rw [sum_filter_finrank_eq_zero hW2 (d := 4 - 4) (i := 1) (by norm_num), sum_filter_finrank_eq_zero hW2 (d := 4 - 4) (i := 2) (by norm_num)]
      simp only [tSat, Module.End.mul_apply, Nat.reduceSub, Nat.reduceMul, pow_zero, one_smul, smul_zero,
        add_zero, h22]

end EichlerShimuraSubspace
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix
noncomputable section
namespace MiddleDegreeVanishing
namespace IntegralVectorInvariant
open UnitarySimilitudeShimura.CC

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem integralVector_add₂ {x y : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : IsIntegralLocalVector₂ (x + y) := fun i =>
  (Valuation.map_add _ _ _).trans (max_le (hx i) (hy i))

theorem integralVector_sub₃ {x y : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : IsIntegralLocalVector₂ (x - y) := fun i =>
  (Valuation.map_sub _ _ _).trans (max_le (hx i) (hy i))

theorem reduceVector_add₃ {x y : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : residueVector₂ (x + y) = residueVector₂ x + residueVector₂ y := by
  funext i
  have e : integralLiftVector (x + y) i = integralLiftVector x i + integralLiftVector y i := by
    apply Subtype.ext
    simp only [integralLiftVector, Pi.add_apply, dif_pos (hx i), dif_pos (hy i)]
    rw [dif_pos (show Valued.v (x i + y i) ≤ 1 from integralVector_add₂ hx hy i)]
    rfl
  simp only [residueVector₂, e, Pi.add_apply, map_add]

theorem reduceVector_sub₃ {x y : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) (hy : IsIntegralLocalVector₂ y) : residueVector₂ (x - y) = residueVector₂ x - residueVector₂ y := by
  funext i
  have e : integralLiftVector (x - y) i = integralLiftVector x i - integralLiftVector y i := by
    apply Subtype.ext
    simp only [integralLiftVector, Pi.sub_apply, dif_pos (hx i), dif_pos (hy i)]
    rw [dif_pos (show Valued.v (x i - y i) ≤ 1 from integralVector_sub₃ hx hy i)]
    rfl
  simp only [residueVector₂, e, Pi.sub_apply, map_sub]

theorem integralVector_smul₃ (o : LocalIntegerRing w) {x : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) : IsIntegralLocalVector₂ (co w o • x) := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, Valuation.map_mul]
  exact mul_le_one' (int_co o) (hx i)

theorem reduceVector_smul₂ (o : LocalIntegerRing w) {x : Fin 4 → DefiniteUnitaryGroup.Ew E w} (hx : IsIntegralLocalVector₂ x) :
    residueVector₂ (co w o • x) = IsLocalRing.residue _ o • residueVector₂ x := by
  funext i
  have e : integralLiftVector (co w o • x) i = o * integralLiftVector x i := by
    apply Subtype.ext
    simp only [integralLiftVector, Pi.smul_apply, smul_eq_mul, dif_pos (hx i)]
    rw [dif_pos (show Valued.v (co w o * x i) ≤ 1 from integralVector_smul₃ o hx i)]
    rfl
  simp only [residueVector₂, e, Pi.smul_apply, smul_eq_mul, map_mul]

theorem integralVector_zero_four : IsIntegralLocalVector₂ (0 : Fin 4 → DefiniteUnitaryGroup.Ew E w) := fun i => by simp

theorem reduceVector_zero_four : residueVector₂ (0 : Fin 4 → DefiniteUnitaryGroup.Ew E w) = 0 := by
  have := reduceVector_sub₃ (integralVector_zero_four (w := w)) integralVector_zero_four
  rwa [sub_zero, sub_self] at this

def reducedSubspace (g : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : Submodule (kw w) (Fin 4 → kw w) where
  carrier := {s | ∃ y, IsIntegralLocalVector₂ y ∧ g.val *ᵥ y ∈ W ∧ residueVector₂ y = s}
  zero_mem' := ⟨0, integralVector_zero_four, by rw [mulVec_zero]; exact W.zero_mem, reduceVector_zero_four⟩
  add_mem' := by
    rintro _ _ ⟨y₁, h₁, m₁, rfl⟩ ⟨y₂, h₂, m₂, rfl⟩
    exact ⟨y₁ + y₂, integralVector_add₂ h₁ h₂, by rw [mulVec_add]; exact W.add_mem m₁ m₂, reduceVector_add₃ h₁ h₂⟩
  smul_mem' := by
    rintro c _ ⟨y, h, m, rfl⟩
    obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective c
    exact ⟨co w o • y, integralVector_smul₃ o h, by rw [mulVec_smul]; exact W.smul_mem _ m, reduceVector_smul₂ o h⟩

theorem inter_sub (g : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {S S' : Submodule (kw w) (Fin 4 → kw w)}
    (h : S ⊓ reducedSubspace g W = S' ⊓ reducedSubspace g W) :
    (g.val *ᵥ ·) '' Lam S ∩ (W : Set (VLf w)) ⊆ (g.val *ᵥ ·) '' Lam S' ∩ (W : Set (VLf w)) := by
  rintro _ ⟨⟨y, ⟨hy, hs⟩, rfl⟩, hw⟩
  have hm : residueVector₂ y ∈ S ⊓ reducedSubspace g W := ⟨hs, y, hy, hw, rfl⟩
  rw [h] at hm
  exact ⟨⟨y, ⟨hy, hm.1⟩, rfl⟩, hw⟩

theorem img_sub (g : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {S S' : Submodule (kw w) (Fin 4 → kw w)}
    (h : S ⊔ reducedSubspace g W = S' ⊔ reducedSubspace g W) :
    W.mkQ '' ((g.val *ᵥ ·) '' Lam S) ⊆ W.mkQ '' ((g.val *ᵥ ·) '' Lam S') := by
  rintro _ ⟨_, ⟨y, ⟨hy, hs⟩, rfl⟩, rfl⟩
  have h1 : residueVector₂ y ∈ S' ⊔ reducedSubspace g W := by rw [← h]; exact Submodule.mem_sup_left hs
  obtain ⟨s', hs', t, ⟨z, hz, hzw, rfl⟩, e⟩ := Submodule.mem_sup.1 h1
  refine ⟨g.val *ᵥ (y - z), ⟨y - z, ⟨integralVector_sub₃ hy hz, ?_⟩, rfl⟩, ?_⟩
  · rw [reduceVector_sub₃ hy hz, ← e, add_sub_cancel_right]; exact hs'
  · rw [mulVec_sub, map_sub, Submodule.mkQ_apply, Submodule.mkQ_apply (p := W) (g.val *ᵥ z),
      (Submodule.Quotient.mk_eq_zero W).2 hzw, sub_zero]

theorem sameInv_of (g γ γ' : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {S S' : Submodule (kw w) (Fin 4 → kw w)}
    (hγ : UnitarySimilitudeShimura.lat w 4 γ = Lam S) (hγ' : UnitarySimilitudeShimura.lat w 4 γ' = Lam S') (h1 : S ⊓ reducedSubspace g W = S' ⊓ reducedSubspace g W)
    (h2 : S ⊔ reducedSubspace g W = S' ⊔ reducedSubspace g W) (hd : Valued.v γ.val.det = Valued.v γ'.val.det) :
    SameInv W W (g * γ) (g * γ') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lat_mul, lat_mul, hγ, hγ']
    exact (inter_sub g W h1).antisymm (inter_sub g W h1.symm)
  · rw [lat_mul, lat_mul, hγ, hγ']
    exact (img_sub g W h2).antisymm (img_sub g W h2.symm)
  · rw [Units.val_mul, Units.val_mul, det_mul, det_mul, map_mul, map_mul, hd]

end IntegralVectorInvariant
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix Module
noncomputable section
namespace MiddleDegreeVanishing
namespace LatticeInvariantPushforward
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC IntegralVectorInvariant

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem finrank_submodule_le_four (S : Submodule (kw w) (Fin 4 → kw w)) : finrank (kw w) S ≤ 4 :=
  (Submodule.finrank_le S).trans (by rw [Module.finrank_fin_fun])

theorem v_det_Lam (γ : LocalGL4 w) (S : Submodule (kw w) (Fin 4 → kw w)) (h : UnitarySimilitudeShimura.lat w 4 γ = Lam S) :
    Valued.v γ.val.det = WithZero.exp (-((4 - finrank (kw w) S : ℕ) : ℤ)) := by
  have hS := finrank_submodule_le_four S
  obtain ⟨δ, hδ, hl⟩ := exists_mem_Tset_lat_eq_Lam (n := 4) (j := 4 - finrank (kw w) S) (by omega) S (by omega)
  have hk := lat_inj (h.trans hl.symm)
  rw [show γ = δ * (δ⁻¹ * γ) by group, Units.val_mul, det_mul, map_mul, v_det_K hk, mul_one,
    v_det_T (by omega) hδ]

theorem sameInv_sub (g γ γ' : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) {S S' : Submodule (kw w) (Fin 4 → kw w)}
    (hγ : UnitarySimilitudeShimura.lat w 4 γ = Lam S) (hγ' : UnitarySimilitudeShimura.lat w 4 γ' = Lam S') (h1 : S ⊓ reducedSubspace g W = S' ⊓ reducedSubspace g W)
    (h2 : S ⊔ reducedSubspace g W = S' ⊔ reducedSubspace g W) : SameInv W W (g * γ) (g * γ') := by
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq S (reducedSubspace g W)
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq S' (reducedSubspace g W)
  rw [h1, h2] at e1
  have hd : finrank (kw w) S = finrank (kw w) S' := by omega
  refine sameInv_of g γ γ' W hγ hγ' h1 h2 ?_
  rw [v_det_Lam γ S hγ, v_det_Lam γ' S' hγ', hd]

theorem push_T {α : Type} (π : LocalGL4 w ⧸ KLf w → α) (x : LocalGL4 w ⧸ KLf w) {j : ℕ} (hj : j ≤ 4) :
    Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single x 1)) =
      ∑ S ∈ subs (kw w) 4 (4 - j),
        Finsupp.single (π ((x.out * hh w 4 (Lam S) : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) (1 : ℤ) := by
  have hfin : {δ : LocalGL4 w ⧸ KLf w | HeckeIndicator₂ w 4 j δ.out ≠ 0}.Finite := (UnitarySimilitudeShimura.LocalHeckeLift.heckeFunction_heckeIndicator (w := w) (N := 4) j).2
  rw [hkT, CosetHeckeOperator, Finsupp.linearCombination_single, one_smul,
    ← finsum_Tset_eq_sum_subspaces hj (fun L => Finsupp.single (π ((x.out * hh w 4 L : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) (1 : ℤ))]
  rw [map_finsum _ (hfin.subset fun δ hδ h0 => hδ (by simp only [h0, zero_smul]))]
  refine finsum_congr fun δ => ?_
  rw [LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  by_cases h : δ.out ∈ HeckeDoubleCoset₂ w 4 j
  · rw [if_pos h, show HeckeIndicator₂ w 4 j δ.out = 1 by simp [HeckeIndicator₂, h], one_smul]
    congr 2
    rw [mk_eq_iff, show (x.out * δ.out)⁻¹ * (x.out * hh w 4 (UnitarySimilitudeShimura.lat w 4 δ.out)) =
      δ.out⁻¹ * hh w 4 (UnitarySimilitudeShimura.lat w 4 δ.out) by group]
    exact lat_inj (lattice_representative_lattice δ.out)
  · rw [if_neg h, show HeckeIndicator₂ w 4 j δ.out = 0 by simp [HeckeIndicator₂, h], zero_smul]

end LatticeInvariantPushforward
end MiddleDegreeVanishing
end
end
section
open scoped Classical
open Matrix Module
noncomputable section
namespace MiddleDegreeVanishing
namespace EichlerShimuraClassOperators
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC SubspaceFibreCount EichlerShimuraSubspace IntegralVectorInvariant LatticeInvariantPushforward

variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem lattice_representative_preimageLattice (S : Submodule (kw w) (Fin 4 → kw w)) : UnitarySimilitudeShimura.lat w 4 (hh w 4 (Lam S)) = Lam S := by
  have hS := finrank_submodule_le_four S
  obtain ⟨δ, _, hl⟩ := exists_mem_Tset_lat_eq_Lam (n := 4) (j := 4 - finrank (kw w) S) (by omega) S (by omega)
  rw [← hl, lattice_representative_lattice]

def clsOf {α : Type} (π : LocalGL4 w ⧸ KLf w → α) (g : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
    (A P : Submodule (kw w) (Fin 4 → kw w)) : α :=
  if h : ∃ S : Submodule (kw w) (Fin 4 → kw w), S ⊓ reducedSubspace g W = A ∧ S ⊔ reducedSubspace g W = P then
    π ((g * hh w 4 (Lam h.choose) : LocalGL4 w) : LocalGL4 w ⧸ KLf w) else π (g : LocalGL4 w ⧸ KLf w)

def ReducedPlaneFinrankTwo : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (g : LocalGL4 w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 → finrank (kw w) (reducedSubspace g W) = 2

def EichlerShimuraClassOperators₂ : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w))
  (α : Type) (π : LocalGL4 w ⧸ KLf w → α) (φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w), Module.finrank (DefiniteUnitaryGroup.Ew E w) W = 2 →
  (∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') → (∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') →
  (∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out) →
  ∃ u₁ u₂ v₁ v₂ : Module.End ℤ (α →₀ ℤ), (∀ a ∈ ({u₁, u₂, v₁, v₂} : Set _), ∀ b ∈ ({u₁, u₂, v₁, v₂} : Set _),
    a * b = b * a) ∧
    (∀ y, Finsupp.lmapDomain ℤ ℤ π (Finsupp.lmapDomain ℤ ℤ φ y) = v₂ (Finsupp.lmapDomain ℤ ℤ π y)) ∧
    ∀ x : LocalGL4 w ⧸ KLf w, ∀ a b, a ≤ 2 → b ≤ 2 → 1 ≤ a + b →
      oneFirstSecondSequence u₁ u₂ a (oneFirstSecondSequence v₁ v₂ b (Finsupp.single (π x) 1)) =
        ∑ p ∈ (cand (reducedSubspace x.out W) (4 - a - b)).filter (fun p => finrank (kw w) p.1 = 2 - a),
          Finsupp.single (clsOf π x.out W p.1 p.2) 1

theorem eichlerShimuraSubspaceDecomp_of_ops (hW : ReducedPlaneFinrankTwo) (hO : EichlerShimuraClassOperators₂) : EichlerShimuraSubspaceDecomp := by
  intro E _ _ w W α π φ hW2 hπ hπ' hφ
  obtain ⟨u₁, u₂, v₁, v₂, hc, hF, hUV⟩ := hO E w W α π φ hW2 hπ hπ' hφ
  refine ⟨u₁, u₂, v₁, v₂, hc, hF, fun x => ⟨reducedSubspace x.out W, clsOf π x.out W, hW E w W x.out hW2,
    fun j _ hj4 => ?_, hUV x⟩⟩
  rw [push_T π x hj4]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hex : ∃ S' : Submodule (kw w) (Fin 4 → kw w), S' ⊓ reducedSubspace x.out W = S ⊓ reducedSubspace x.out W ∧
      S' ⊔ reducedSubspace x.out W = S ⊔ reducedSubspace x.out W := ⟨S, rfl, rfl⟩
  rw [clsOf, dif_pos hex]
  congr 1
  exact hπ _ _ (sameInv_sub _ _ _ W (lattice_representative_preimageLattice S) (lattice_representative_preimageLattice _) hex.choose_spec.1.symm hex.choose_spec.2.symm)

end EichlerShimuraClassOperators
end MiddleDegreeVanishing
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance 

section coords
variable {R : Type}

def sp : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

def em (u v : Fin 2 → R) : Fin 4 → R := Sum.elim u v ∘ sp.symm
def firstHalf (x : Fin 4 → R) : Fin 2 → R := fun i => x (sp (Sum.inl i))
def secondHalf (x : Fin 4 → R) : Fin 2 → R := fun i => x (sp (Sum.inr i))

@[simp] theorem em_inl (u v : Fin 2 → R) (i : Fin 2) : em u v (sp (Sum.inl i)) = u i := by simp [em]
@[simp] theorem em_inr (u v : Fin 2 → R) (i : Fin 2) : em u v (sp (Sum.inr i)) = v i := by simp [em]
@[simp] theorem firstHalf_append (u v : Fin 2 → R) : firstHalf (em u v) = u := by funext i; simp [firstHalf]
@[simp] theorem secondHalf_append (u v : Fin 2 → R) : secondHalf (em u v) = v := by funext i; simp [secondHalf]

theorem ext_of_halves_eq {f g : Fin 4 → R} (h1 : ∀ i, f (sp (Sum.inl i)) = g (sp (Sum.inl i)))
    (h2 : ∀ i, f (sp (Sum.inr i)) = g (sp (Sum.inr i))) : f = g := by
  funext i
  obtain ⟨s, rfl⟩ := sp.surjective i
  rcases s with s | s
  · exact h1 s
  · exact h2 s

@[simp] theorem em_eta (x : Fin 4 → R) : em (firstHalf x) (secondHalf x) = x :=
  ext_of_halves_eq (fun i => by simp [firstHalf]) (fun i => by simp [secondHalf])

theorem em_inj {u u' v v' : Fin 2 → R} (h : em u v = em u' v') : u = u' ∧ v = v' :=
  ⟨by rw [← firstHalf_append u v, h, firstHalf_append], by rw [← secondHalf_append u v, h, secondHalf_append]⟩

theorem em_add [Add R] (u u' v v' : Fin 2 → R) : em (u + u') (v + v') = em u v + em u' v' :=
  ext_of_halves_eq (fun i => by simp) (fun i => by simp)
theorem em_sub [Sub R] (u u' v v' : Fin 2 → R) : em (u - u') (v - v') = em u v - em u' v' :=
  ext_of_halves_eq (fun i => by simp) (fun i => by simp)
theorem em_zero [Zero R] : em (0 : Fin 2 → R) 0 = 0 := ext_of_halves_eq (fun i => by simp) (fun i => by simp)
theorem em_smul {S : Type} [SMul S R] (c : S) (u v : Fin 2 → R) : c • em u v = em (c • u) (c • v) :=
  ext_of_halves_eq (fun i => by simp) (fun i => by simp)

def blockDiagonalTwoTwo [Zero R] (a b : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex sp sp (Matrix.fromBlocks a 0 0 b)

theorem blockDiagonalTwoTwo_mul [CommRing R] (a b a' b' : Matrix (Fin 2) (Fin 2) R) :
    blockDiagonalTwoTwo a b * blockDiagonalTwoTwo a' b' = blockDiagonalTwoTwo (a * a') (b * b') := by
  simp [blockDiagonalTwoTwo, Matrix.fromBlocks_multiply]

theorem blockDiagonalTwoTwo_one [CommRing R] : blockDiagonalTwoTwo (1 : Matrix (Fin 2) (Fin 2) R) 1 = 1 := by
  simp [blockDiagonalTwoTwo]

theorem blockDiagonalTwoTwo_mulVec [CommRing R] (a b : Matrix (Fin 2) (Fin 2) R) (u v : Fin 2 → R) :
    blockDiagonalTwoTwo a b *ᵥ em u v = em (a *ᵥ u) (b *ᵥ v) := by
  have : blockDiagonalTwoTwo a b *ᵥ em u v = (Matrix.fromBlocks a 0 0 b *ᵥ Sum.elim u v) ∘ sp.symm := by
    simp only [blockDiagonalTwoTwo, em, Matrix.reindex_apply]
    exact Matrix.submatrix_mulVec_equiv _ _ _ _
  rw [this, Matrix.fromBlocks_mulVec]
  refine ext_of_halves_eq (fun i => ?_) (fun i => ?_) <;> simp [Function.comp_def]
end coords

section gl
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

def iot (a b : GLw w 2) : LocalGL4 w :=
  ⟨blockDiagonalTwoTwo a.val b.val, blockDiagonalTwoTwo (a⁻¹).val (b⁻¹).val, by
    rw [blockDiagonalTwoTwo_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel, Units.val_one,
      blockDiagonalTwoTwo_one], by
    rw [blockDiagonalTwoTwo_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel, Units.val_one,
      blockDiagonalTwoTwo_one]⟩

theorem leviEmbedding_val (a b : GLw w 2) : (iot a b).val = blockDiagonalTwoTwo a.val b.val := rfl

theorem leviEmbedding_mul (a b a' b' : GLw w 2) : iot (a * a') (b * b') = iot a b * iot a' b' :=
  Units.ext (blockDiagonalTwoTwo_mul _ _ _ _).symm

theorem leviEmbedding_mulVec_append (a b : GLw w 2) (u v : Fin 2 → DefiniteUnitaryGroup.Ew E w) :
    (iot a b).val *ᵥ em u v = em (a.val *ᵥ u) (b.val *ᵥ v) := blockDiagonalTwoTwo_mulVec _ _ _ _

theorem integralVector_append_iff {u v : Fin 2 → DefiniteUnitaryGroup.Ew E w} : IsIntegralLocalVector₂ (em u v) ↔ IsIntegralLocalVector₂ u ∧ IsIntegralLocalVector₂ v := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h (sp (Sum.inl i)), fun i => by simpa using h (sp (Sum.inr i))⟩
  · rintro ⟨h1, h2⟩ i
    obtain ⟨s, rfl⟩ := sp.surjective i
    rcases s with s | s
    · simpa using h1 s
    · simpa using h2 s

theorem reduceVector_append (u v : Fin 2 → DefiniteUnitaryGroup.Ew E w) : residueVector₂ (em u v) = em (residueVector₂ u) (residueVector₂ v) :=
  ext_of_halves_eq (fun i => by simp [residueVector₂, integralLiftVector]) (fun i => by simp [residueVector₂, integralLiftVector])

theorem append_mem_lattice_leviEmbedding {a b : GLw w 2} {u v : Fin 2 → DefiniteUnitaryGroup.Ew E w} :
    em u v ∈ lat w 4 (iot a b) ↔ u ∈ lat w 2 a ∧ v ∈ lat w 2 b := by
  rw [lat_eq, lat_eq, lat_eq]
  constructor
  · rintro ⟨y, hy, e⟩
    rw [← em_eta y] at hy e
    obtain ⟨h1, h2⟩ := integralVector_append_iff.1 hy
    obtain ⟨e1, e2⟩ := em_inj ((leviEmbedding_mulVec_append a b _ _).symm.trans e)
    exact ⟨⟨_, h1, e1⟩, ⟨_, h2, e2⟩⟩
  · rintro ⟨⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩
    exact ⟨em y z, integralVector_append_iff.2 ⟨hy, hz⟩, leviEmbedding_mulVec_append a b _ _⟩

theorem mk_eq_of_lat {n : ℕ} {x y : GLw w n} (e : lat w n x = lat w n y) :
    (x : GLw w n ⧸ KOs w n) = y := mk_eq_iff.2 (lat_inj e.symm)

theorem lattice_leviEmbedding_congr {a b a' b' : GLw w 2} (h1 : lat w 2 a = lat w 2 a') (h2 : lat w 2 b = lat w 2 b') :
    lat w 4 (iot a b) = lat w 4 (iot a' b') := by
  ext z
  rw [← em_eta z, append_mem_lattice_leviEmbedding, append_mem_lattice_leviEmbedding, h1, h2]

def MapsStandardPlaneOnto (g : LocalGL4 w) (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) : Prop :=
  ∀ u v : Fin 2 → DefiniteUnitaryGroup.Ew E w, g.val *ᵥ em u v ∈ W ↔ v = 0

theorem mv2_zero (b : GLw w 2) {v : Fin 2 → DefiniteUnitaryGroup.Ew E w} : b.val *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have : (b⁻¹).val *ᵥ (b.val *ᵥ v) = (b⁻¹).val *ᵥ 0 := congrArg _ h
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl; simp

theorem MapsStandardPlaneOnto.mul {g : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (h : MapsStandardPlaneOnto g W) (a b : GLw w 2) :
    MapsStandardPlaneOnto (g * iot a b) W := fun u v => by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, leviEmbedding_mulVec_append, h, mv2_zero]

variable {g γ γ' : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)}

theorem img_half (hg : MapsStandardPlaneOnto g W)
    (h2 : ∀ v, (∃ u, em u v ∈ lat w 4 γ) → ∃ u, em u v ∈ lat w 4 γ') :
    W.mkQ '' lat w 4 (g * γ) ⊆ W.mkQ '' lat w 4 (g * γ') := by
  rw [lat_mul, lat_mul]
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  rw [← em_eta y] at hy ⊢
  obtain ⟨u', hu'⟩ := h2 _ ⟨_, hy⟩
  refine ⟨_, ⟨_, hu', rfl⟩, (Submodule.Quotient.eq W).2 ?_⟩
  rw [← Matrix.mulVec_sub, ← em_sub]
  exact (hg _ _).2 (sub_self _)

theorem tr_half (hg : MapsStandardPlaneOnto g W) (h1 : ∀ u, em u 0 ∈ lat w 4 γ → em u 0 ∈ lat w 4 γ') :
    lat w 4 (g * γ) ∩ W ⊆ lat w 4 (g * γ') ∩ W := by
  rw [lat_mul, lat_mul]
  rintro _ ⟨⟨y, hy, rfl⟩, hw⟩
  rw [← em_eta y] at hy hw ⊢
  have e := (hg _ _).1 hw
  rw [e] at hy hw ⊢
  exact ⟨⟨_, h1 _ hy, rfl⟩, hw⟩

theorem same_of (hg : MapsStandardPlaneOnto g W) (h1 : ∀ u, em u 0 ∈ lat w 4 γ ↔ em u 0 ∈ lat w 4 γ')
    (h2 : ∀ v, (∃ u, em u v ∈ lat w 4 γ) ↔ ∃ u, em u v ∈ lat w 4 γ') : SameInv W W (g * γ) (g * γ') := by
  have i1 : lat w 4 (g * γ) ∩ W = lat w 4 (g * γ') ∩ W :=
    (tr_half hg fun u => (h1 u).1).antisymm (tr_half hg fun u => (h1 u).2)
  have i2 : W.mkQ '' lat w 4 (g * γ) = W.mkQ '' lat w 4 (g * γ') :=
    (img_half hg fun v => (h2 v).1).antisymm (img_half hg fun v => (h2 v).2)
  exact ⟨i1, i2, v_det_eq i1 i2⟩

theorem tr_of_same (hg : MapsStandardPlaneOnto g W) (h : lat w 4 (g * γ) ∩ W = lat w 4 (g * γ') ∩ W) {u : Fin 2 → DefiniteUnitaryGroup.Ew E w}
    (hu : em u 0 ∈ lat w 4 γ) : em u 0 ∈ lat w 4 γ' := by
  have h1 : g.val *ᵥ em u 0 ∈ lat w 4 (g * γ) ∩ W :=
    ⟨by rw [lat_mul]; exact ⟨_, hu, rfl⟩, (hg _ _).2 rfl⟩
  rw [h] at h1
  obtain ⟨h2, -⟩ := h1
  rw [lat_mul] at h2
  obtain ⟨y, hy, e⟩ := h2
  rwa [← mv_inj g e]

theorem img_of_same (hg : MapsStandardPlaneOnto g W) (h : W.mkQ '' lat w 4 (g * γ) = W.mkQ '' lat w 4 (g * γ'))
    {u v : Fin 2 → DefiniteUnitaryGroup.Ew E w} (hu : em u v ∈ lat w 4 γ) : ∃ u', em u' v ∈ lat w 4 γ' := by
  have h1 : W.mkQ (g.val *ᵥ em u v) ∈ W.mkQ '' lat w 4 (g * γ) :=
    ⟨_, by rw [lat_mul]; exact ⟨_, hu, rfl⟩, rfl⟩
  rw [h] at h1
  obtain ⟨z, hz, e⟩ := h1
  rw [lat_mul] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  have e' := (Submodule.Quotient.eq W).1 e
  rw [← em_eta y, ← Matrix.mulVec_sub, ← em_sub, hg] at e'
  rw [← em_eta y] at hy
  rw [sub_eq_zero.1 e'] at hy
  exact ⟨_, hy⟩

end gl
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance 

section maps
variable (O M : Type) [Semiring O] [AddCommMonoid M] [Module O M]

def inclusionFirstBlock : (Fin 2 → M) →ₗ[O] (Fin 4 → M) where
  toFun u := em u 0
  map_add' u u' := by rw [← em_add, add_zero]
  map_smul' c u := by rw [RingHom.id_apply, em_smul, smul_zero]

def prL : (Fin 4 → M) →ₗ[O] (Fin 2 → M) where
  toFun x := secondHalf x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {O M}
@[simp] theorem inclusionFirstBlock_apply (u : Fin 2 → M) : inclusionFirstBlock O M u = em u 0 := rfl
@[simp] theorem projectionSecondBlock_apply (x : Fin 4 → M) : prL O M x = secondHalf x := rfl

theorem inclusionFirstBlock_injective : Function.Injective (inclusionFirstBlock O M) := fun _ _ h => (em_inj h).1

theorem projectionSecondBlock_surjective : Function.Surjective (prL O M) := fun v => ⟨em 0 v, secondHalf_append _ _⟩
end maps

section field
variable {K : Type} [Field K]

theorem finrank_ker : finrank K (LinearMap.ker (prL K K)) = 2 := by
  have := LinearMap.finrank_range_add_finrank_ker (prL K K)
  rw [LinearMap.range_eq_top.2 projectionSecondBlock_surjective, finrank_top] at this
  simp only [finrank_fin_fun] at this
  omega

theorem equiv_of_finrank (S S' : Submodule K (Fin 4 → K)) (h : finrank K S = finrank K S') :
    ∃ e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K), S.map e.toLinearMap = S' := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl S'
  have hfC : finrank K C = finrank K C' := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    have := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  let e₁ := LinearEquiv.ofFinrankEq S S' h
  let e₂ := LinearEquiv.ofFinrankEq C C' hfC
  let e := (Submodule.prodEquivOfIsCompl S C hC).symm ≪≫ₗ (e₁.prodCongr e₂) ≪≫ₗ
    Submodule.prodEquivOfIsCompl S' C' hC'
  have key : ∀ y : S, e (y : Fin 4 → K) = (e₁ y : Fin 4 → K) := fun y => by
    simp [e]
  refine ⟨e, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, key ⟨y, hy⟩]; exact (e₁ ⟨y, hy⟩).2
  · intro hx
    refine ⟨e₁.symm ⟨x, hx⟩, (e₁.symm ⟨x, hx⟩).2, ?_⟩
    rw [LinearEquiv.coe_toLinearMap, key, LinearEquiv.apply_symm_apply]
end field

section lattices
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem exists_ad (W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)) (hW : finrank (DefiniteUnitaryGroup.Ew E w) W = 2) : ∃ g : LocalGL4 w, MapsStandardPlaneOnto g W := by
  obtain ⟨e, he⟩ := equiv_of_finrank (LinearMap.ker (prL (DefiniteUnitaryGroup.Ew E w) (DefiniteUnitaryGroup.Ew E w))) W (by rw [finrank_ker, hW])
  let g : LocalGL4 w := ⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap, by
      rw [← LinearMap.toMatrix'_comp]; simp, by
      rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨g, fun u v => ?_⟩
  have e1 : g.val *ᵥ em u v = e (em u v) := LinearMap.toMatrix'_mulVec _ _
  rw [e1, ← he]
  constructor
  · rintro ⟨y, hy, e2⟩
    have : y = em u v := e.injective e2
    subst this
    simpa using hy
  · rintro rfl
    exact ⟨_, by simp, rfl⟩

theorem lat_of (L : Submodule (LocalIntegerRing w) (Fin 2 → DefiniteUnitaryGroup.Ew E w)) (hf : L.FG) (hs : HasTorsionQuotient L) :
    ∃ a : GLw w 2, lat w 2 a = L := by
  have := isTorsionFree_of_fractionField_module (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w) (Fin 2 → DefiniteUnitaryGroup.Ew E w)
  have : Module.Finite (LocalIntegerRing w) L := Module.Finite.iff_fg.2 hf
  have : Module.Free (LocalIntegerRing w) L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (LocalIntegerRing w) L
  let c : Module.Free.ChooseBasisIndex (LocalIntegerRing w) L → (Fin 2 → DefiniteUnitaryGroup.Ew E w) := fun i => (b i : Fin 2 → DefiniteUnitaryGroup.Ew E w)
  have li : LinearIndependent (LocalIntegerRing w) c := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have liE : LinearIndependent (DefiniteUnitaryGroup.Ew E w) c := (LinearIndependent.iff_fractionRing (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w)).1 li
  have hc : ∀ x : L, (x : Fin 2 → DefiniteUnitaryGroup.Ew E w) = ∑ i, b.repr x i • c i := fun x => by
    have h := congrArg L.subtype (b.sum_repr x)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at h
    exact h.symm
  have hsp : ⊤ ≤ Submodule.span (DefiniteUnitaryGroup.Ew E w) (Set.range c) := fun v _ => by
    obtain ⟨r, h0, hr⟩ := hs v
    have h1 : r • v ∈ Submodule.span (DefiniteUnitaryGroup.Ew E w) (Set.range c) := by
      have h2 : r • v = ∑ i, b.repr ⟨_, hr⟩ i • c i := hc ⟨_, hr⟩
      rw [h2]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [← algebraMap_smul (DefiniteUnitaryGroup.Ew E w)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [← algebraMap_smul (DefiniteUnitaryGroup.Ew E w)] at h1
    refine (Submodule.smul_mem_iff _ ?_).1 h1
    rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
  let bE := Basis.mk liE hsp
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (LocalIntegerRing w) L) = 2 := by
    rw [← finrank_eq_card_basis bE, finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  let bF := bE.reindex e
  have hbF : ∀ j, bF j = c (e.symm j) := fun j => by simp [bF, bE]
  let P := Pi.basisFun (DefiniteUnitaryGroup.Ew E w) (Fin 2)
  let a : GLw w 2 := ⟨P.toMatrix bF, bF.toMatrix P, Basis.toMatrix_mul_toMatrix_flip _ _,
    Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have ha : ∀ y, a.val *ᵥ y = ∑ j, y j • bF j := fun y => by
    funext i
    simp [a, P, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, Finset.sum_apply, mul_comm]
  refine ⟨a, ?_⟩
  rw [lat_eq]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show a.val *ᵥ y ∈ L
    rw [ha]
    refine L.sum_mem fun j _ => ?_
    rw [hbF]
    exact L.smul_of_tower_mem (⟨y j, mem_adicCompletionIntegers_iff_valuation_le_one.2 (hy j)⟩ : LocalIntegerRing w) (b _).2
  · intro hx
    refine ⟨fun j => co w (b.repr ⟨x, hx⟩ (e.symm j)), fun j => int_co _, ?_⟩
    show a.val *ᵥ _ = x
    have h2 : x = ∑ i, b.repr ⟨x, hx⟩ i • c i := hc ⟨x, hx⟩
    rw [ha]
    conv_rhs => rw [h2]
    simp only [hbF]
    exact Fintype.sum_equiv e.symm _ _ fun j => rfl

theorem exists_ab (δ : LocalGL4 w) : ∃ a b : GLw w 2, (∀ u, em u 0 ∈ lat w 4 δ ↔ u ∈ lat w 2 a) ∧
    ∀ v, (∃ u, em u v ∈ lat w 4 δ) ↔ v ∈ lat w 2 b := by
  have hfA : ((latticeSubmodule δ).comap (inclusionFirstBlock (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w))).FG :=
    Submodule.fg_of_fg_map_injective _ inclusionFirstBlock_injective (fg_le (latticeSubmodule_fg δ) (Submodule.map_comap_le _ _))
  have hfB : ((latticeSubmodule δ).map (prL (LocalIntegerRing w) (DefiniteUnitaryGroup.Ew E w))).FG := (latticeSubmodule_fg δ).map _
  obtain ⟨a, ha⟩ := lat_of _ hfA fun v => by
    obtain ⟨c, h0, hc⟩ := isTorsionSpanning_lattice δ (em v 0)
    exact ⟨c, h0, by rw [Submodule.mem_comap, map_smul]; exact hc⟩
  obtain ⟨b, hb⟩ := lat_of _ hfB fun v => by
    obtain ⟨c, h0, hc⟩ := isTorsionSpanning_lattice δ (em 0 v)
    exact ⟨c, h0, ⟨_, hc, by rw [map_smul]; simp⟩⟩
  refine ⟨a, b, fun u => ?_, fun v => ?_⟩
  · rw [ha, ← mem_latticeSubmodule]; rfl
  · rw [hb]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨_, mem_latticeSubmodule.2 hu, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨firstHalf x, ?_⟩
      simpa using mem_latticeSubmodule.1 hx
end lattices
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance MiddleDegreeVanishing.SubspaceFibreCount MiddleDegreeVanishing.IntegralVectorInvariant MiddleDegreeVanishing.LatticeInvariantPushforward MiddleDegreeVanishing.EichlerShimuraClassOperators

section sub
variable {k : Type} [Field k] [Fintype k]

abbrev wb (k : Type) [Field k] : Submodule k (Fin 4 → k) := LinearMap.ker (prL k k)

theorem range_inclusionFirstBlock : LinearMap.range (inclusionFirstBlock k k) = wb k := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    simp
  · intro hx
    have hx' : secondHalf x = 0 := hx
    exact ⟨firstHalf x, by rw [inclusionFirstBlock_apply, ← hx', em_eta]⟩

theorem finrank_comap_projectionSecondBlock (S : Submodule k (Fin 2 → k)) : finrank k (S.comap (prL k k)) = finrank k S + 2 := by
  have hle : wb k ≤ S.comap (prL k k) := LinearMap.ker_le_comap _
  have h := LinearMap.finrank_range_add_finrank_ker ((prL k k).domRestrict (S.comap (prL k k)))
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective projectionSecondBlock_surjective, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_ker] at h
  exact h.symm

theorem finrank_map_inclusionFirstBlock (S : Submodule k (Fin 2 → k)) : finrank k (S.map (inclusionFirstBlock k k)) = finrank k S :=
  (Submodule.equivMapOfInjective _ inclusionFirstBlock_injective S).finrank_eq.symm

theorem comap_map_projectionSecondBlock {P : Submodule k (Fin 4 → k)} (h : wb k ≤ P) : (P.map (prL k k)).comap (prL k k) = P := by
  rw [Submodule.comap_map_eq, sup_eq_left.2 h]

theorem map_comap_inclusionFirstBlock {A : Submodule k (Fin 4 → k)} (h : A ≤ wb k) : (A.comap (inclusionFirstBlock k k)).map (inclusionFirstBlock k k) = A := by
  rw [Submodule.map_comap_eq, range_inclusionFirstBlock, inf_eq_right.2 h]

theorem finrank_le2 (S : Submodule k (Fin 2 → k)) : finrank k S ≤ 2 :=
  (Submodule.finrank_le S).trans (by rw [finrank_fin_fun])

theorem sum_cand_eq_sum_subs {M : Type} [AddCommMonoid M] {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (f : Submodule k (Fin 4 → k) → Submodule k (Fin 4 → k) → M) :
    ∑ p ∈ (cand (wb k) (4 - a - b)).filter (fun p => finrank k p.1 = 2 - a), f p.1 p.2 =
      ∑ S₁ ∈ subs k 2 (2 - a), ∑ S₂ ∈ subs k 2 (2 - b), f (S₁.map (inclusionFirstBlock k k)) (S₂.comap (prL k k)) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (p.1.comap (inclusionFirstBlock k k), p.2.map (prL k k)))
    (fun s => (s.1.map (inclusionFirstBlock k k), s.2.comap (prL k k))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4, h5⟩ := mem_cand_iff_le_and_finrank.1 h1
    have e1 := finrank_map_inclusionFirstBlock (p.1.comap (inclusionFirstBlock k k))
    have e2 := finrank_comap_projectionSecondBlock (p.2.map (prL k k))
    rw [map_comap_inclusionFirstBlock h3] at e1
    rw [comap_map_projectionSecondBlock h4] at e2
    rw [finrank_ker] at h5
    refine Finset.mem_product.2 ⟨mem_subspacesOfDim_iff.2 (by simp only; omega), mem_subspacesOfDim_iff.2 (by simp only; omega)⟩
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hs
    have h1' := mem_subspacesOfDim_iff.1 h1
    have h2' := mem_subspacesOfDim_iff.1 h2
    refine Finset.mem_filter.2 ⟨mem_cand_iff_le_and_finrank.2 ⟨?_, LinearMap.ker_le_comap _, ?_⟩, ?_⟩
    · simp only
      rw [← range_inclusionFirstBlock]; exact LinearMap.map_le_range
    · simp only
      rw [finrank_map_inclusionFirstBlock, finrank_comap_projectionSecondBlock, finrank_ker]; omega
    · simp only
      rw [finrank_map_inclusionFirstBlock]; exact h1'
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4, h5⟩ := mem_cand_iff_le_and_finrank.1 h1
    exact Prod.ext (map_comap_inclusionFirstBlock h3) (comap_map_projectionSecondBlock h4)
  · intro s _
    exact Prod.ext (Submodule.comap_map_eq_of_injective inclusionFirstBlock_injective _)
      (Submodule.map_comap_eq_of_surjective projectionSecondBlock_surjective _)
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨h3, h4, h5⟩ := mem_cand_iff_le_and_finrank.1 h1
    simp only [map_comap_inclusionFirstBlock h3, comap_map_projectionSecondBlock h4]

theorem comap_inclusionFirstBlock_inf (S : Submodule k (Fin 4 → k)) : (S ⊓ wb k).comap (inclusionFirstBlock k k) = S.comap (inclusionFirstBlock k k) := by
  ext u
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker, inclusionFirstBlock_apply, projectionSecondBlock_apply, secondHalf_append, and_true]

theorem map_projectionSecondBlock_sup (S : Submodule k (Fin 4 → k)) : (S ⊔ wb k).map (prL k k) = S.map (prL k k) := by
  rw [Submodule.map_sup, sup_eq_left]
  rintro _ ⟨x, hx, rfl⟩
  have e : prL k k x = 0 := hx
  rw [e]
  exact Submodule.zero_mem _
end sub

section lam
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E}

theorem integralVector_zero₃ {n : ℕ} : IsIntegralLocalVector₂ (0 : Fin n → DefiniteUnitaryGroup.Ew E w) := fun i => by
  rw [Pi.zero_apply, map_zero]; exact zero_le'

theorem reduceVector_zero {n : ℕ} : residueVector₂ (0 : Fin n → DefiniteUnitaryGroup.Ew E w) = 0 := by
  funext i
  have e : integralLiftVector (0 : Fin n → DefiniteUnitaryGroup.Ew E w) i = 0 := Subtype.ext (by rw [integralLiftVector, dif_pos (integralVector_zero₃ i)]; rfl)
  rw [residueVector₂, e, map_zero]; rfl

theorem lat_hh2 (S : Submodule (kw w) (Fin 2 → kw w)) : lat w 2 (hh w 2 (Lam S)) = Lam S := by
  have hS := finrank_le2 S
  obtain ⟨δ, _, hl⟩ := exists_mem_Tset_lat_eq_Lam (n := 2) (j := 2 - finrank (kw w) S) (by omega) S (by omega)
  rw [← hl, lattice_representative_lattice]

theorem append_mem_preimageLattice_iff {S : Submodule (kw w) (Fin 4 → kw w)} {u v : Fin 2 → DefiniteUnitaryGroup.Ew E w} :
    em u v ∈ Lam S ↔ IsIntegralLocalVector₂ u ∧ IsIntegralLocalVector₂ v ∧ em (residueVector₂ u) (residueVector₂ v) ∈ S := by
  simp only [Lam, Set.mem_setOf_eq, integralVector_append_iff, reduceVector_append, and_assoc]

theorem core {g : LocalGL4 w} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)} (hg : MapsStandardPlaneOnto g W) (S : Submodule (kw w) (Fin 4 → kw w)) :
    SameInv W W (g * hh w 4 (Lam S)) (g * iot (hh w 2 (Lam (S.comap (inclusionFirstBlock _ _)))) (hh w 2 (Lam (S.map (prL _ _))))) := by
  refine same_of hg (fun u => ?_) (fun v => ?_)
  · rw [lattice_representative_preimageLattice, append_mem_lattice_leviEmbedding, lat_hh2, lat_hh2, append_mem_preimageLattice_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, ?_⟩, h2, ?_⟩
      · rw [reduceVector_zero] at h3
        exact h3
      · rw [reduceVector_zero]
        exact Submodule.zero_mem _
    · rintro ⟨⟨h1, h3⟩, h2, -⟩
      refine ⟨h1, h2, ?_⟩
      rw [reduceVector_zero]
      exact h3
  · simp only [lattice_representative_preimageLattice, append_mem_lattice_leviEmbedding, lat_hh2, append_mem_preimageLattice_iff]
    constructor
    · rintro ⟨u, h1, h2, h3⟩
      refine ⟨0, ⟨integralVector_zero₃, ?_⟩, h2, ⟨_, h3, by simp⟩⟩
      rw [reduceVector_zero]
      exact Submodule.zero_mem _
    · rintro ⟨-, -, h2, s, hs, e⟩
      obtain ⟨u, hu, e2⟩ := exists_integral_residueVector_eq (firstHalf s)
      refine ⟨u, hu, h2, ?_⟩
      have e' : secondHalf s = residueVector₂ v := e
      rw [e2, ← e', em_eta]
      exact hs
end lam
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance MiddleDegreeVanishing.SubspaceFibreCount MiddleDegreeVanishing.IntegralVectorInvariant MiddleDegreeVanishing.LatticeInvariantPushforward MiddleDegreeVanishing.EichlerShimuraClassOperators

section hecke
variable {E : Type} [Field E] [NumberField E] (w : AutomorphyLiftingStatement.Pl E)

abbrev X2 : Type := GLw w 2 ⧸ KOs w 2
def hop (a : ℕ) : Module.End ℤ (X2 w →₀ ℤ) := CosetHeckeOperator (KOs w 2) (HeckeIndicator₂ w 2 a)

variable {w}

theorem heckeEnd_zero_eq_one : hop w 0 = 1 := by
  refine Finsupp.lhom_ext fun x b => ?_
  rw [← Finsupp.smul_single_one, LinearMap.map_smul, Module.End.one_apply]
  congr 1
  ext z
  rw [hop, UnitarySimilitudeShimura.D.heckeIndicator_zero_eq_heckeAlgebraUnit, UnitarySimilitudeShimura.CC.Hk_single_one_apply UnitarySimilitudeShimura.D.heckeFunction_heckeAlgebraUnit, UnitarySimilitudeShimura.D.heckeAlgebraUnit, Finsupp.single_apply]
  rw [← UnitarySimilitudeShimura.CC.mk_eq_iff, QuotientGroup.out_eq', QuotientGroup.out_eq']
  split_ifs <;> simp_all

theorem heckeEnd_mul_comm (a b : ℕ) : hop w a * hop w b = hop w b * hop w a := Hk_Tj_comm a b

theorem hop_single_eq_sum_subs (x : X2 w) {a : ℕ} (ha : a ≤ 2) :
    hop w a (Finsupp.single x 1) = ∑ S ∈ subs (kw w) 2 (2 - a),
      Finsupp.single ((x.out * hh w 2 (Lam S) : GLw w 2) : X2 w) (1 : ℤ) := by
  rw [hop, CosetHeckeOperator, Finsupp.linearCombination_single, one_smul,
    ← finsum_Tset_eq_sum_subspaces ha (fun L => Finsupp.single ((x.out * hh w 2 L : GLw w 2) : X2 w) (1 : ℤ))]
  refine finsum_congr fun δ => ?_
  by_cases h : δ.out ∈ HeckeDoubleCoset₂ w 2 a
  · rw [if_pos h, show HeckeIndicator₂ w 2 a δ.out = 1 by simp [HeckeIndicator₂, h], one_smul]
    have e : ((x.out * δ.out : GLw w 2) : X2 w) = ((x.out * hh w 2 (lat w 2 δ.out) : GLw w 2) : X2 w) := by
      rw [mk_eq_iff, show (x.out * δ.out)⁻¹ * (x.out * hh w 2 (lat w 2 δ.out)) =
        δ.out⁻¹ * hh w 2 (lat w 2 δ.out) by group]
      exact lat_inj (lattice_representative_lattice δ.out)
    rw [e]
  · rw [if_neg h, show HeckeIndicator₂ w 2 a δ.out = 0 by simp [HeckeIndicator₂, h], zero_smul]

end hecke

section tensor
open TensorProduct
variable {R X α : Type} [CommRing R] (r : X × X → α)

def piM : ((X →₀ R) ⊗[R] (X →₀ R)) →ₗ[R] (α →₀ R) :=
  TensorProduct.lift (Finsupp.linearCombination R fun a =>
    Finsupp.linearCombination R fun b => Finsupp.single (r (a, b)) (1 : R))

theorem tensorToFinsupp_single_tmul_single (a b : X) :
    piM r (Finsupp.single a (1 : R) ⊗ₜ Finsupp.single b (1 : R)) = Finsupp.single (r (a, b)) (1 : R) := by
  simp [piM]

def finsuppToTensor : (α →₀ R) →ₗ[R] ((X →₀ R) ⊗[R] (X →₀ R)) :=
  Finsupp.linearCombination R fun c =>
    if h : ∃ p, r p = c then Finsupp.single h.choose.1 (1 : R) ⊗ₜ[R] Finsupp.single h.choose.2 (1 : R) else 0

theorem lin_ext {M : Type} [AddCommGroup M] [Module R M] {f g : ((X →₀ R) ⊗[R] (X →₀ R)) →ₗ[R] M}
    (h : ∀ a b, f (Finsupp.single a 1 ⊗ₜ Finsupp.single b 1) = g (Finsupp.single a 1 ⊗ₜ Finsupp.single b 1)) :
    f = g :=
  TensorProduct.ext (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Finsupp.lhom_ext' fun b =>
    LinearMap.ext_ring (by simpa using h a b)))

variable {r}

theorem psi_pi (hr : Function.Injective r) (y : (X →₀ R) ⊗[R] (X →₀ R)) : finsuppToTensor r (piM r y) = y := by
  have : finsuppToTensor (R := R) r ∘ₗ piM r = LinearMap.id := by
    refine lin_ext (R := R) (X := X) (M := (X →₀ R) ⊗[R] (X →₀ R)) fun a b => ?_
    have hx : ∃ p, r p = r (a, b) := ⟨_, rfl⟩
    have e : hx.choose = (a, b) := hr hx.choose_spec
    rw [LinearMap.comp_apply, tensorToFinsupp_single_tmul_single r, LinearMap.id_apply, finsuppToTensor, Finsupp.linearCombination_single, one_smul,
      dif_pos hx, e]
  exact LinearMap.congr_fun this y

variable (r) in
def conjugation₂ (A : Module.End R ((X →₀ R) ⊗[R] (X →₀ R))) : Module.End R (α →₀ R) := piM r ∘ₗ A ∘ₗ finsuppToTensor r

theorem conjugateEnd_tensorToFinsupp (hr : Function.Injective r) (A : Module.End R ((X →₀ R) ⊗[R] (X →₀ R))) (y) :
    conjugation₂ r A (piM r y) = piM r (A y) := by
  simp only [conjugation₂, LinearMap.comp_apply, psi_pi hr]

theorem conjugateEnd_mul (hr : Function.Injective r) (A B : Module.End R ((X →₀ R) ⊗[R] (X →₀ R))) :
    conjugation₂ r A * conjugation₂ r B = conjugation₂ r (A * B) := by
  refine LinearMap.ext fun y => ?_
  simp only [conjugation₂, Module.End.mul_apply, LinearMap.comp_apply, psi_pi hr]

def opT (r : X × X → α) (A B : Module.End R (X →₀ R)) : Module.End R (α →₀ R) := conjugation₂ r (TensorProduct.map A B)

theorem tensorOperator_mul_comm (hr : Function.Injective r) {A B C D : Module.End R (X →₀ R)} (h1 : A * C = C * A)
    (h2 : B * D = D * B) : opT r A B * opT r C D = opT r C D * opT r A B := by
  simp only [opT, conjugateEnd_mul hr]
  congr 1
  refine TensorProduct.ext' fun x y => ?_
  have e1 := LinearMap.congr_fun h1 x
  have e2 := LinearMap.congr_fun h2 y
  simp only [Module.End.mul_apply, TensorProduct.map_tmul] at e1 e2 ⊢
  rw [e1, e2]

theorem tensorOperator_tensorToFinsupp_tmul (hr : Function.Injective r) (A B : Module.End R (X →₀ R)) (x y : X →₀ R) :
    opT r A B (piM r (x ⊗ₜ y)) = piM r (A x ⊗ₜ B y) := by
  rw [opT, conjugateEnd_tensorToFinsupp hr, TensorProduct.map_tmul]

theorem gen (hr : Function.Injective r) (H : ℕ → Module.End R (X →₀ R)) (h0 : H 0 = 1)
    (hc : ∀ a b, H a * H b = H b * H a) :
    ∃ cn : ℕ → ℕ → Module.End R (α →₀ R), (∀ a b c d, cn a b * cn c d = cn c d * cn a b) ∧
      ∀ (a b : ℕ), a ≤ 2 → b ≤ 2 → ∀ (x y : X) {I J : Type} (s : Finset I) (t : Finset J) (f : I → X) (g : J → X),
        H a (Finsupp.single x 1) = ∑ i ∈ s, Finsupp.single (f i) 1 →
        H b (Finsupp.single y 1) = ∑ j ∈ t, Finsupp.single (g j) 1 →
        MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence (cn 1 0) (cn 2 0) a (MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence (cn 0 1) (cn 0 2) b (Finsupp.single (r (x, y)) 1)) =
          ∑ i ∈ s, ∑ j ∈ t, Finsupp.single (r (f i, g j)) 1 := by
  refine ⟨fun a b => opT r (H a) (H b), fun a b c d => tensorOperator_mul_comm hr (hc a c) (hc b d), ?_⟩
  intro a b ha hb x y I J s t f g hx hy
  have hV : ∀ p q : X →₀ R, MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence (opT r (H 0) (H 1)) (opT r (H 0) (H 2)) b (piM r (p ⊗ₜ q)) =
      piM r (p ⊗ₜ H b q) := fun p q => by
    interval_cases b
    · simp [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence, h0]
    · simp only [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence]; rw [tensorOperator_tensorToFinsupp_tmul hr, h0]; rfl
    · simp only [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence]; rw [tensorOperator_tensorToFinsupp_tmul hr, h0]; rfl
  have hU : ∀ p q : X →₀ R, MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence (opT r (H 1) (H 0)) (opT r (H 2) (H 0)) a (piM r (p ⊗ₜ q)) =
      piM r (H a p ⊗ₜ q) := fun p q => by
    interval_cases a
    · simp [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence, h0]
    · simp only [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence]; rw [tensorOperator_tensorToFinsupp_tmul hr, h0]; rfl
    · simp only [MiddleDegreeVanishing.EichlerShimuraSubspace.oneFirstSecondSequence]; rw [tensorOperator_tensorToFinsupp_tmul hr, h0]; rfl
  simp only
  rw [← tensorToFinsupp_single_tmul_single r, hV, hU, hx, hy, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => tensorToFinsupp_single_tmul_single r _ _

end tensor
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance MiddleDegreeVanishing.SubspaceFibreCount MiddleDegreeVanishing.IntegralVectorInvariant MiddleDegreeVanishing.LatticeInvariantPushforward MiddleDegreeVanishing.EichlerShimuraClassOperators MiddleDegreeVanishing.OrdinaryNonOrdinaryFamilies

section
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {α : Type} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)}

theorem lat_out {n : ℕ} (a : GLw w n) : lat w n ((a : GLw w n ⧸ KOs w n).out) = lat w n a := by
  obtain ⟨κ, hκ, e⟩ := out_mk (K := KOs w n) a
  rw [e, lat_mul_K _ hκ]

def rho (π : LocalGL4 w ⧸ KLf w → α) (g₀ : LocalGL4 w) (p : X2 w × X2 w) : α :=
  π ((g₀ * iot p.1.out p.2.out : LocalGL4 w) : LocalGL4 w ⧸ KLf w)

theorem mk_mul_leviEmbedding_congr (g₀ : LocalGL4 w) {a b a' b' : GLw w 2} (h1 : lat w 2 a = lat w 2 a') (h2 : lat w 2 b = lat w 2 b') :
    ((g₀ * iot a b : LocalGL4 w) : LocalGL4 w ⧸ KLf w) = ((g₀ * iot a' b' : LocalGL4 w) : LocalGL4 w ⧸ KLf w) :=
  mk_eq_of_lat (by rw [lat_mul, lat_mul, lattice_leviEmbedding_congr h1 h2])

theorem rho_mk (π : LocalGL4 w ⧸ KLf w → α) (g₀ : LocalGL4 w) (a b : GLw w 2) :
    rho π g₀ ((a : X2 w), (b : X2 w)) = π ((g₀ * iot a b : LocalGL4 w) : LocalGL4 w ⧸ KLf w) :=
  congrArg π (mk_mul_leviEmbedding_congr g₀ (lat_out a) (lat_out b))

theorem zero_mem_lattice_two (a : GLw w 2) : (0 : Fin 2 → DefiniteUnitaryGroup.Ew E w) ∈ lat w 2 a := by
  rw [lat_eq]
  exact ⟨0, integralVector_zero₃, by simp⟩

theorem append_zero_mem_lattice_leviEmbedding {a b : GLw w 2} {u : Fin 2 → DefiniteUnitaryGroup.Ew E w} :
    em u 0 ∈ lat w 4 (iot a b) ↔ u ∈ lat w 2 a := by
  rw [append_mem_lattice_leviEmbedding]
  exact ⟨fun h => h.1, fun h => ⟨h, zero_mem_lattice_two b⟩⟩

theorem exists_append_mem_lattice_leviEmbedding {a b : GLw w 2} {v : Fin 2 → DefiniteUnitaryGroup.Ew E w} :
    (∃ u, em u v ∈ lat w 4 (iot a b)) ↔ v ∈ lat w 2 b := by
  simp only [append_mem_lattice_leviEmbedding]
  exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨0, zero_mem_lattice_two a, h⟩⟩

theorem rho_inj {π : LocalGL4 w ⧸ KLf w → α} {g₀ : LocalGL4 w} (hg : MapsStandardPlaneOnto g₀ W)
    (hπ' : ∀ δ δ' : LocalGL4 w, π δ = π δ' → SameInv W W δ δ') : Function.Injective (rho π g₀) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  obtain ⟨h1, h2, -⟩ := hπ' _ _ h
  have i1 : ∀ {c d c' d' : GLw w 2}, lat w 4 (g₀ * iot c d) ∩ W = lat w 4 (g₀ * iot c' d') ∩ W →
      lat w 2 c ⊆ lat w 2 c' := fun e u hu =>
    append_zero_mem_lattice_leviEmbedding.1 (tr_of_same hg e (append_zero_mem_lattice_leviEmbedding.2 hu))
  have i2 : ∀ {c d c' d' : GLw w 2}, W.mkQ '' lat w 4 (g₀ * iot c d) = W.mkQ '' lat w 4 (g₀ * iot c' d') →
      lat w 2 d ⊆ lat w 2 d' := fun e v hv =>
    exists_append_mem_lattice_leviEmbedding.1 (img_of_same hg e (u := 0) (append_mem_lattice_leviEmbedding.2 ⟨zero_mem_lattice_two _, hv⟩))
  have e1 : a = a' := by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a']
    exact mk_eq_of_lat ((i1 h1).antisymm (i1 h1.symm))
  have e2 : b = b' := by
    rw [← QuotientGroup.out_eq' b, ← QuotientGroup.out_eq' b']
    exact mk_eq_of_lat ((i2 h2).antisymm (i2 h2.symm))
  rw [e1, e2]

theorem exists_cls {g₀ : LocalGL4 w} (hg : MapsStandardPlaneOnto g₀ W) (δ : LocalGL4 w) :
    ∃ p : X2 w × X2 w, SameInv W W δ (g₀ * iot p.1.out p.2.out) := by
  obtain ⟨a, b, h1, h2⟩ := exists_ab (g₀⁻¹ * δ)
  refine ⟨((a : X2 w), (b : X2 w)), ?_⟩
  have := same_of hg (γ := g₀⁻¹ * δ) (γ' := iot (a : X2 w).out (b : X2 w).out) (fun u => ?_) (fun v => ?_)
  · rwa [mul_inv_cancel_left] at this
  · rw [h1, append_zero_mem_lattice_leviEmbedding, lat_out]
  · rw [h2, exists_append_mem_lattice_leviEmbedding, lat_out]

theorem out_same {π : LocalGL4 w ⧸ KLf w → α}
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') {x : LocalGL4 w ⧸ KLf w} {g : LocalGL4 w}
    (h : SameInv W W x.out g) : π x = π (g : LocalGL4 w ⧸ KLf w) := by
  have := hπ _ _ h
  rwa [QuotientGroup.out_eq'] at this

theorem push_same {π : LocalGL4 w ⧸ KLf w → α} (hπ : ∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ')
    {x : LocalGL4 w ⧸ KLf w} {g : LocalGL4 w} (h : SameInv W W x.out g) {j : ℕ} (hj : j ≤ 4) :
    Finsupp.lmapDomain ℤ ℤ π (hkT w j (Finsupp.single x 1)) =
      ∑ S ∈ subs (kw w) 4 (4 - j), Finsupp.single (π ((g * hh w 4 (Lam S) : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) (1 : ℤ) := by
  have e := facT E w W W α π le_rfl hπ j hj x.out g h
  rw [QuotientGroup.out_eq'] at e
  rw [e, push_T π _ hj]
  obtain ⟨κ, hκ, e2⟩ := out_mk (K := KLf w) g
  rw [e2, ← image_reindex hκ (4 - j)
    (fun A => Finsupp.single (π ((g * hh w 4 A : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) (1 : ℤ))]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e3 : (κ.val *ᵥ ·) '' Lam S = lat w 4 (κ * hh w 4 (Lam S)) := by rw [lat_mul, lattice_representative_preimageLattice]
  rw [e3]
  congr 2
  refine mk_eq_of_lat ?_
  rw [mul_assoc, lat_mul g (κ * _), lat_mul g, lattice_representative_lattice]

end
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
section
open scoped Classical Matrix
open Matrix Module
noncomputable section
namespace UniformisedCompactification
namespace HeckeTensorDecomposition
open UnitarySimilitudeShimura UnitarySimilitudeShimura.CC MiddleDegreeVanishing MiddleDegreeVanishing.AdaptedLatticeSplitting MiddleDegreeVanishing.LatticeDeterminantValuation MiddleDegreeVanishing.HeckeLeftInvariance MiddleDegreeVanishing.SubspaceFibreCount MiddleDegreeVanishing.EichlerShimuraSubspace MiddleDegreeVanishing.IntegralVectorInvariant MiddleDegreeVanishing.LatticeInvariantPushforward MiddleDegreeVanishing.EichlerShimuraClassOperators MiddleDegreeVanishing.OrdinaryNonOrdinaryFamilies

section
variable {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {α : Type} {W : Submodule (DefiniteUnitaryGroup.Ew E w) (VLf w)}

theorem dj_val_eq_smul_one : (dj w 2 2).val = (pw w).val • (1 : Matrix (Fin 2) (Fin 2) (DefiniteUnitaryGroup.Ew E w)) := by
  rw [diagUniformizer_val]
  refine Matrix.ext fun i j => ?_
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, if_pos i.2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]

theorem dj_mulVec_eq_smul (v : Fin 2 → DefiniteUnitaryGroup.Ew E w) : (dj w 2 2).val *ᵥ v = (pw w).val • v := by
  rw [dj_val_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem dj_mul_comm (b : GLw w 2) : dj w 2 2 * b = b * dj w 2 2 :=
  Units.ext (by rw [Units.val_mul, Units.val_mul, dj_val_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])

theorem adjointTwist_two : VanishingFirstCoords (w := w) (n := 2) 2 = ⊥ := by
  refine le_antisymm (fun s hs => ?_) bot_le
  exact (Submodule.mem_bot _).2 (funext fun i => hs i i.2)

theorem lattice_diagonal_eq_lattice_preimage_bot : lat w 2 (dj w 2 2) = lat w 2 (hh w 2 (Lam ⊥)) := by
  rw [lat_hh2, lattice_diagUniformizer, adjointTwist_two]

theorem subs_zero_eq_singleton_bot {k : Type} [Field k] [Fintype k] : subs k 2 0 = {⊥} := by
  ext S
  rw [mem_subspacesOfDim_iff, Finset.mem_singleton]
  exact Submodule.finrank_eq_zero

theorem flat_block {π : LocalGL4 w ⧸ KLf w → α} {φ : LocalGL4 w ⧸ KLf w → LocalGL4 w ⧸ KLf w}
    (hπ : ∀ δ δ' : LocalGL4 w, SameInv W W δ δ' → π δ = π δ') (hφ : ∀ δ : LocalGL4 w, IsFLat W δ (φ δ).out)
    {g₀ : LocalGL4 w} (hg : MapsStandardPlaneOnto g₀ W) {x : LocalGL4 w ⧸ KLf w} {a b : GLw w 2} (h : SameInv W W x.out (g₀ * iot a b)) :
    π (φ x) = π ((g₀ * iot a (b * hh w 2 (Lam ⊥)) : LocalGL4 w) : LocalGL4 w ⧸ KLf w) := by
  set γ : LocalGL4 w := g₀ * iot a b with hγ
  let G : LocalGL4 w := g₀ * iot 1 (dj w 2 2) * g₀⁻¹
  have hG : ∀ u v, G.val *ᵥ (g₀.val *ᵥ em u v) = g₀.val *ᵥ em u ((pw w).val • v) := fun u v => by
    have e : G * g₀ = g₀ * iot 1 (dj w 2 2) := by simp [G]
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, e, Units.val_mul, ← Matrix.mulVec_mulVec, leviEmbedding_mulVec_append, dj_mulVec_eq_smul,
      Units.val_one, Matrix.one_mulVec]
  have hz : ∀ z : VLf w, ∃ u v, z = g₀.val *ᵥ em u v := fun z =>
    ⟨firstHalf ((g₀⁻¹).val *ᵥ z), secondHalf ((g₀⁻¹).val *ᵥ z), by rw [em_eta, mv_inv]⟩
  have hfix : ∀ z ∈ W, G.val *ᵥ z = z := fun z hz' => by
    obtain ⟨u, v, rfl⟩ := hz z
    have e := (hg u v).1 hz'
    rw [hG, e, smul_zero]
  have hm : ∀ z : VLf w, G.val *ᵥ z - (pw w).val • z ∈ W := fun z => by
    obtain ⟨u, v, rfl⟩ := hz z
    rw [hG, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub, em_smul, ← em_sub]
    exact (hg _ _).2 (sub_self _)
  have s1 : π (φ x) = π (φ (γ : LocalGL4 w ⧸ KLf w)) := by
    have h1 := hφ x.out
    rw [QuotientGroup.out_eq'] at h1
    have := hπ _ _ (flatInv E w W _ _ _ _ h h1 (hφ γ))
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  have s2 : π (φ (γ : LocalGL4 w ⧸ KLf w)) = π ((G * γ : LocalGL4 w) : LocalGL4 w ⧸ KLf w) := by
    have hF := hφ γ
    have i1 := (flat_trace hF).trans (trace_of hfix γ).symm
    have i2 := (mkQ_image_lattice_mul_eq hF hm).symm
    have := hπ _ _ ⟨i1, i2, v_det_eq i1 i2⟩
    rwa [QuotientGroup.out_eq'] at this
  have e3 : G * γ = g₀ * iot (1 * a) (dj w 2 2 * b) := by
    rw [leviEmbedding_mul]; simp [G, hγ, mul_assoc]
  rw [s1, s2, e3]
  refine congrArg π (mk_mul_leviEmbedding_congr g₀ (by rw [one_mul]) ?_)
  rw [dj_mul_comm, lat_mul, lat_mul, lattice_diagonal_eq_lattice_preimage_bot]

def clB (π : LocalGL4 w ⧸ KLf w → α) (g : LocalGL4 w) (A P : Submodule (kw w) (Fin 4 → kw w)) : α :=
  π ((g * iot (hh w 2 (Lam (A.comap (inclusionFirstBlock _ _)))) (hh w 2 (Lam (P.map (prL _ _)))) : LocalGL4 w) : LocalGL4 w ⧸ KLf w)

theorem eichlerShimuraSubspaceDecomp_holds : EichlerShimuraSubspaceDecomp := by
  intro E _ _ w W α π φ hW hπ hπ' hφ
  obtain ⟨g₀, hg⟩ := exists_ad W hW
  have hr := rho_inj hg hπ'
  obtain ⟨cn, hcn, hUV⟩ := gen (R := ℤ) hr (hop w) heckeEnd_zero_eq_one heckeEnd_mul_comm
  have hK : ∀ (p : X2 w × X2 w) (a b : ℕ), a ≤ 2 → b ≤ 2 →
      oneFirstSecondSequence (cn 1 0) (cn 2 0) a (oneFirstSecondSequence (cn 0 1) (cn 0 2) b (Finsupp.single (rho π g₀ p) 1)) =
        ∑ S₁ ∈ subs (kw w) 2 (2 - a), ∑ S₂ ∈ subs (kw w) 2 (2 - b), Finsupp.single (π
          ((g₀ * iot p.1.out p.2.out * iot (hh w 2 (Lam S₁)) (hh w 2 (Lam S₂)) : LocalGL4 w) : LocalGL4 w ⧸ KLf w)) 1 := by
    intro p a b ha hb
    rw [show rho π g₀ p = rho π g₀ (p.1, p.2) from rfl,
      hUV a b ha hb p.1 p.2 _ _ _ _ (hop_single_eq_sum_subs p.1 ha) (hop_single_eq_sum_subs p.2 hb)]
    refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
    rw [rho_mk, leviEmbedding_mul, mul_assoc]
  refine ⟨cn 1 0, cn 2 0, cn 0 1, cn 0 2, ?_, ?_, fun x => ?_⟩
  · intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> exact hcn _ _ _ _
  · intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single x c =>
      rw [← Finsupp.smul_single_one, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      obtain ⟨p, hp⟩ := exists_cls hg x.out
      have e1 := hUV 0 2 (by norm_num) le_rfl p.1 p.2 ({()} : Finset Unit) ({()} : Finset Unit) (fun _ => p.1)
        (fun _ => (((p.2.out * hh w 2 (Lam ⊥) : GLw w 2)) : X2 w)) (by simp [heckeEnd_zero_eq_one])
        (by rw [hop_single_eq_sum_subs p.2 (by norm_num), Nat.sub_self, subs_zero_eq_singleton_bot]; simp)
      simp only [oneFirstSecondSequence, Module.End.one_apply, Finset.sum_singleton] at e1
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have e2 : rho π g₀ (p.1, (((p.2.out * hh w 2 (Lam ⊥) : GLw w 2)) : X2 w)) =
          π ((g₀ * iot p.1.out (p.2.out * hh w 2 (Lam ⊥)) : LocalGL4 w) : LocalGL4 w ⧸ KLf w) :=
        congrArg π (mk_mul_leviEmbedding_congr g₀ rfl (lat_out _))
      rw [e2] at e1
      rw [out_same hπ hp, flat_block hπ hφ hg hp]
      exact e1.symm
  · obtain ⟨p, hp⟩ := exists_cls hg x.out
    have hg' : MapsStandardPlaneOnto (g₀ * iot p.1.out p.2.out) W := hg.mul _ _
    refine ⟨wb (kw w), clB π (g₀ * iot p.1.out p.2.out), finrank_ker, fun j _ hj => ?_, fun a b ha hb _ => ?_⟩
    · rw [push_same hπ hp hj]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [clB, comap_inclusionFirstBlock_inf, map_projectionSecondBlock_sup, hπ _ _ (core hg' S)]
    · have e : π x = rho π g₀ p := out_same hπ hp
      rw [e, hK p a b ha hb, sum_cand_eq_sum_subs ha hb fun A P => Finsupp.single (clB π (g₀ * iot p.1.out p.2.out) A P) (1 : ℤ)]
      refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun S₂ _ => ?_
      rw [clB, Submodule.comap_map_eq_of_injective inclusionFirstBlock_injective, Submodule.map_comap_eq_of_surjective projectionSecondBlock_surjective]

theorem ordinaryVanishing_holds : MiddleDegreeVanishing.OrdinaryNonOrdinaryFamilies.OrdinaryHeckeProductVanishing := MiddleDegreeVanishing.EichlerShimuraLattice.ordinaryVanishing_of_heckeTensorDecomp (eichlerShimuraLatticeDecomp_of_subspace eichlerShimuraSubspaceDecomp_holds)

end
end HeckeTensorDecomposition
end UniformisedCompactification
end
end
