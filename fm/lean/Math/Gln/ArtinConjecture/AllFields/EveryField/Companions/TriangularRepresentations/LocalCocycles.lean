import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Lift
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
noncomputable section
namespace ArtinAllFields.EF.Companions₂.TriangularRepresentations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC Matrix
open Module (finrank)
variable {Γ ι κ σ τ Λ Λ' A k : Type} [Field k] [CommRing Λ] [CommRing Λ'] [CommRing A]

theorem rank_add {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'] (W : Submodule k V) [FiniteDimensional k W] (L : V →ₗ[k] V') :
    finrank k (W.map L) + finrank k ↥(W ⊓ L.ker) = finrank k W := by
  rw [← (L ∘ₗ W.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, W.range_subtype, LinearMap.ker_comp, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

def vals (c : σ → Form Γ ι k) : (Γ → ι → k) →ₗ[k] σ → k := .pi fun s => Det.formValueLinear (c s)
variable (Γ k) in
def coordinateRestriction₃ (e : κ → ι) : (Γ → ι → k) →ₗ[k] Γ → κ → k := ⟨⟨fun z g a => z g (e a), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def GradedPiece₂ [LT ι] (W : Submodule k (Γ → ι → k)) (c : σ → Form Γ ι k) (i : ι) : Submodule k (Γ → Unit → k) :=
  (W ⊓ (vals c).ker ⊓ (coordinateRestriction₃ Γ k (Subtype.val (p := (i < ·)))).ker).map (coordinateRestriction₃ Γ k fun _ => i)

theorem mem_Gr [LT ι] {W} {c : σ → Form Γ ι k} {i y} : y ∈ GradedPiece₂ W c i ↔ ∃ z ∈ W, vals c z = 0 ∧ (∀ g j, i < j → z g j = 0) ∧ (fun g _ => z g i) = y :=
  exists_congr fun _ => ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, fun g j l => congrFun₂ c g ⟨j, l⟩, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, funext₂ fun g j => c g _ j.2⟩, d⟩⟩

theorem exists_form (W : Submodule k (Γ → ι → k)) [FiniteDimensional k W] (l : W →ₗ[k] k) : ∃ c : Form Γ ι k, ∀ z : W, c.val z.1 = l z := by
  have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (K := l) (L := fun a : Γ × ι => ⟨⟨fun z : W => z.1 a.1 a.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    fun z m => (congrArg l (Subtype.ext (funext₂ fun g i => (Submodule.mem_iInf _).1 m (g, i)) : z = 0)).trans l.map_zero
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
  exact ⟨c, fun z => by simp [Form.val]⟩

variable [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {f : Λ →+* k} {f' : Λ' →+* k}

def Z (f : Λ →+* k) (r : MatRep Γ ι Λ) : Submodule k (Γ → ι → k) := .span k (.range fun (z : contCocycles Λ r.lin ∅) g => f ∘ z.1 g)

structure Same (f : Λ →+* k) (r : MatRep Γ ι Λ) (f' : Λ' →+* k) (r' : MatRep Γ ι Λ') : Prop where
  rep : ∀ g, (r' g).map f' = (r g).map f
  eq : Z f' r' = Z f r

section
variable {r : MatRep Γ ι Λ} {c : σ → Form Γ ι k}

theorem cond_map {f : Λ →+* A} {c : σ → Form Γ ι A} (h : IsCond f r c) (a : A →+* k) : IsCond (a.comp f) r fun s => (c s).map a := by
  refine ⟨fun s v => ?_, h.indep.imp fun z u => ?_⟩
  · let _ := a.toModule
    exact (Det.val_map ..).trans (XiInduction.mval_coboundary_eq_zero (h.cycle s) v)
  · refine (congrArg IsUnit ?_).mp (u.map a)
    rw [a.map_det]; congr 1; ext s l; exact Det.map_val (c s) a fun g => f ∘ (z l).1 g

theorem onto (h : IsCond f r c) : (Z f r).map (vals c) = ⊤ := top_unique fun x _ => by
  obtain ⟨z, u⟩ := h.indep
  obtain ⟨y, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) x
  refine ⟨∑ l, y l • fun g => f ∘ (z l).1 g, sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), funext fun i => ?_⟩
  simp only [map_sum, map_smul, Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm ..

variable (σ) in
theorem exists_cond [FiniteDimensional k (Z f r)] {P} (le : P ≤ Z f r) (bd : ∀ v, (fun g => (r g).map f *ᵥ v - v) ∈ P)
    (h : finrank k P + Fintype.card σ ≤ finrank k (Z f r)) : ∃ c : σ → _, IsCond f r c ∧ P ≤ (vals c).ker := by
  obtain ⟨L, su, ze⟩ : ∃ L : Z f r →ₗ[k] σ → k, Function.Surjective L ∧ ∀ z, z.1 ∈ P → L z = 0 := by
    let Q := P.comap (Z f r).subtype
    have a := Q.finrank_quotient_add_finrank
    have b : finrank k Q = _ := (Submodule.comapSubtypeEquivOfLe le).finrank_eq
    obtain ⟨e⟩ : Nonempty (σ ↪ Fin (finrank k (_ ⧸ Q))) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    exact ⟨LinearMap.funLeft k k e ∘ₗ (Module.finBasis k (_ ⧸ Q)).equivFun.toLinearMap ∘ₗ Q.mkQ,
      (LinearMap.funLeft_surjective_of_injective k k _ e.injective).comp ((Module.finBasis k (_ ⧸ Q)).equivFun.surjective.comp Q.mkQ_surjective),
      fun z m => by simp only [LinearMap.comp_apply, show Q.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero Q).2 m, map_zero]⟩
  choose c hc using fun s => exists_form _ (LinearMap.proj s ∘ₗ L)
  have e (z : Z f r) : vals c z.1 = L z := funext (hc · z)
  have ker : P ≤ (vals c).ker := fun z m => (e ⟨z, le m⟩).trans (ze _ m)
  have top : (Z f r).map (vals c) = ⊤ := top_unique fun x _ => (su x).elim fun z k => ⟨z, z.2, (e z).trans k⟩
  rw [Z, Submodule.map_span, ← Set.range_comp] at top
  obtain ⟨b, mem, -, ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (.range (vals c ∘ fun (z : contCocycles Λ r.lin ∅) g => f ∘ z.1 g))
  choose z hz using mem
  obtain rfl := funext hz
  have i := Fintype.equivFinOfCardEq (α := σ) (.trans (by simp) (congrArg (fun W : Submodule k (σ → k) => finrank k W) top).symm)
  exact ⟨c, ⟨fun s v => congrFun (ker (bd v)) s, z ∘ i, (isUnit_iff_isUnit_det _).1 <| linearIndependent_cols_iff_isUnit.1 (ind.comp i i.injective)⟩, ker⟩

theorem contCocycle_map_mul (φ : Λ →+* A) (z : contCocycles Λ r.lin ∅) (g h) : φ ∘ z.1 (g * h) = φ ∘ z.1 g + (r g).map φ *ᵥ φ ∘ z.1 h := by
  ext; simp only [Function.comp, z.2.1, Pi.add_apply, map_add, MatRep.lin_apply, RingHom.map_mulVec]
end

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [IsCNL Λ] [IsCNL Λ'] {r : MatRep K.fixingSubgroup ι Λ}

variable (f r) in
structure Nice : Prop where
  cont : r.Cont Λ
  fin : FiniteDimensional k (Z f r)
  rank : finrank k (Z f r) = (finrank ℚ_[p] K + 1) * Fintype.card ι
  eq : letI := f.toAlgebra; Z f r = contCocycles Λ (r.map f).lin ∅

theorem nice_of (c : r.Cont Λ) {m n} {D : Matrix (Fin m) (Fin n) Λ} {u} (P : Presents (r.cocycleFam Λ ∅) D u) {X : Matrix (Fin n) (Fin m) Λ} {δ : Λ}
    (e : D * X = δ • 1) (ne : f δ ≠ 0) (card : n = m + (finrank ℚ_[p] K + 1) * Fintype.card ι) : Nice f r := by
  let _ := f.toAlgebra
  have eq : Z f r = contCocycles Λ (r.base k).lin ∅ := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun z => ⟨contCocycle_map_mul f z, z.2.2.map ((Algebra.linearMap Λ k).compLeft ι), by simp⟩)) fun z m => ?_
    obtain ⟨y, L, H⟩ := CohomologyPosition.CocycleGenerators.exists_gens P e
    rw [← Submodule.smul_mem_iff _ ne, show f δ • z = ∑ l, Det.moduleFormValue (L l) z • fun g => f ∘ (y l).1 g from funext₂ fun g i =>
      (H k z (isContCocycle_base.1 m) g i).trans (by simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm (f _) _)]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let d := (D.map f).mulVecLin
  have b : Set.BijOn (LinearMap.pi fun g => ((u g).map f).mulVecLin) d.ker (Z f r) := by rw [eq]; exact P.base_cocycle k k
  have E : d.ker ≃ₗ[k] Z f r := .ofBijective (LinearMap.restrict _ b.mapsTo) b.bijective
  refine ⟨c, E.finiteDimensional, ?_, eq⟩
  have := d.finrank_range_add_finrank_ker
  rw [E.finrank_eq, LinearMap.range_eq_top.2 fun y => ⟨X.map f *ᵥ (f δ)⁻¹ • y, by
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, e]; ext; simp [smul_one_eq_diagonal, ne]⟩] at this
  simp only [finrank_top, Module.finrank_fin_fun] at this; omega

namespace Nice
variable (n : Nice f r)
include n

theorem same {φ : Λ →+* Λ'} [IsLocalHom φ] {r'} (n' : Nice f' r') (h : r' = r.map φ) (e : f'.comp φ = f) : Same f r f' r' := by
  subst h e
  have := n'.fin
  refine ⟨fun _ => rfl, (Submodule.eq_of_le_of_finrank_eq (S₂ := Z f' (r.map φ)) (Submodule.span_mono ?_) (n.rank.trans n'.rank.symm)).symm⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨⟨fun g => φ ∘ z.1 g, contCocycle_map_mul φ z, .pi fun i => (z.2.2.apply i).localHom φ, by simp⟩, rfl⟩

theorem bd (v) : (fun g => (r g).map f *ᵥ v - v) ∈ Z f r :=
  let _ := f.toAlgebra
  n.eq.ge (IsContCocycle.cobd (π := (r.map f).lin) ((n.cont.base k).orbit v) (by simp))

theorem mem {r₁ : MatRep K.fixingSubgroup κ Λ} (n₁ : Nice f r₁) (L : (ι → k) →ₗ[k] κ → k) {z} (m : z ∈ Z f r)
    (e : ∀ g h, L ((r g).map f *ᵥ z h) = (r₁ g).map f *ᵥ L (z h)) : (fun g => L (z g)) ∈ Z f r₁ :=
  let _ := f.toAlgebra
  n₁.eq.ge ⟨fun g h => by rw [(n.eq.le m).1, map_add]; exact congrArg _ (e g h), (n.eq.le m).2.map (L.restrictScalars Λ), by simp⟩

theorem rank_ker {c : σ → _} (h : IsCond f r c) : Fintype.card σ + finrank k ↥(Z f r ⊓ (vals c).ker) = (finrank ℚ_[p] K + 1) * Fintype.card ι := by
  have := n.fin
  rw [← n.rank, ← rank_add (Z f r) (vals c), onto h]; simp
end Nice

variable [PComplete p Λ]

theorem nice_map [IsCNL A] {f : Λ →+* A} (h : AtEdge f r) (a : A →+* k) (φ : Λ →+* Λ') [IsLocalHom φ] (e : f'.comp φ = a.comp f) : Nice f' (r.map φ) := by
  obtain ⟨g, u⟩ := CohomologyPosition.CocycleGenerators.exists_det h
  obtain ⟨m, n, D, w, P, c, H⟩ := CohomologyPosition.CocycleGenerators.exists_presents (by simpa using map_nonunit φ _ (CohomologyPosition.CocycleGenerators.p_mem h)) (h.cont.localHom φ) (φ.comp (padicIntHom p Λ))
  refine nice_of (h.cont.localHom φ) P (H g).choose_spec (ne_of_eq_of_ne (.trans (congrArg f' ?_) congr($e _)) ((u (padicIntHom p Λ) (fixingCyclotomicCharacter g)).map a).ne_zero) c
  rw [φ.map_det]; congr 1; ext; simp [one_apply, apply_ite φ]

theorem nice_edge [IsCNL A] {f : Λ →+* A} (h : AtEdge f r) (a : A →+* k) : Nice (a.comp f) r := nice_map h a (.id _) rfl

theorem nice_cpt {E : ImagQuad p} {B : Base p} {F : Fld E} {S : F.Lev} {ρ : MatRep F.G ι Λ} {v : B.PrimesAboveP F.K} (h : ρ.IsRep Λ S.set)
    (reg : Regular f (cpt ρ v) fun g => padicIntHom p Λ (fixingCyclotomicCharacter g)) : Nice f (cpt ρ v) := by
  let _ := f.toAlgebra
  obtain ⟨m, n, D, u, X, δ, P, e, un, c⟩ := Det.exists_local (A := k) h reg
  exact nice_of (h.cont.pull (B.loc F.K v.emb).continuous) P e un.ne_zero (by rwa [add_comm _ 1])

end ArtinAllFields.EF.Companions₂.TriangularRepresentations
