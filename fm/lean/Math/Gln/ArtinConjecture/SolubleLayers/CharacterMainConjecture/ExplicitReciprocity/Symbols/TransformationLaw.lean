import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.Pullback
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec
variable {p : ℕ} [Fact p.Prime] {ι κ X Y Z : Type} {R : Subring ℂ_[p]}

namespace M
instance : IsUltrametricDist (M p ι) := Symb.isUltra
theorem tendsto (α : M p ι) : Tendsto α cofinite (𝓝 0) := Symb.null α
theorem norm_le_iff {α : M p ι} {ε : ℝ} : ‖α‖ ≤ ε ↔ ∀ a, ‖α a‖ ≤ ε := Symb.norm_le
theorem ofFun_apply {c : Pole p ι → ℂ_[p]} (h : Tendsto c cofinite (𝓝 0)) : ⇑(ofFun c) = c := Symb.ofFun_apply h
open Classical in
theorem single_apply (a b : Pole p ι) : single a b = if b = a then 1 else 0 := Symb.single_apply a b
theorem hasSum_single (α : M p ι) : HasSum (fun a => α a • single a) α := Symb.hasSum_single α
theorem exists_clm {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ_[p] N] [IsUltrametricDist N] [CompleteSpace N]
    (v : Pole p ι → N) {B : ℝ} (h : ∀ a, ‖v a‖ ≤ B) :
    ∃ L : M p ι →L[ℂ_[p]] N, (∀ a, L (single a) = v a) ∧ ∀ α, ‖L α‖ ≤ B * ‖α‖ := Symb.exists_clm v h
theorem tmul_apply (α : M p ι) (β : M p κ) (a : Pole p (ι ⊕ κ)) :
    α.tmul β a = α ⟨a.e ∘ .inl, fun _ => a.pos _⟩ * β ⟨a.e ∘ .inr, fun _ => a.pos _⟩ := Symb.tmul_apply α β a
end M

namespace Disc
variable [Fintype ι] [Fintype κ] {D : Disc p ι X} {f g : X → ℂ_[p]} {P Q : ι → X → ℂ_[p]}
  {A : Matrix ι ι (X → ℂ_[p])} {ε : ℝ}

theorem hasSum_mul (hg : g ∈ D.int) (α : M p ι) (a : Pole p ι) :
    HasSum (fun b => D.coeff g b * α (a.add b)) (D.mul g α a) := Symb.hasSum_mul hg α a
theorem exists_mulHom (D : Disc p ι X) : ∃ L : D.int →+* M p ι →L[ℂ_[p]] M p ι, ∀ g α, L g α = D.mul g α := ⟨Symb.act D, fun _ _ => rfl⟩
theorem mul_const (c : ℂ_[p]) (α : M p ι) : D.mul (fun _ => c) α = c • α := Symb.mul_const c α
theorem norm_mul_le (hg : g ∈ D.hol) (h : ∀ x, ‖g x‖ ≤ ε) (α : M p ι) : ‖D.mul g α‖ ≤ ε * ‖α‖ := Symb.norm_mul_le' hg h α

theorem isSys_iff [IsRingOfIntegersOfClosed R] (P : ι → D.holIn R) :
    D.IsSys (fun i => P i) ↔ D.defIdeal R ≤ (Ideal.span (insert (p : D.holIn R) (Set.range P))).radical := 
  ⟨Symb.radical_of_isSys P, Symb.isSys_of_radical P⟩
theorem IsSys.exists_near (h : D.IsSys P) (hε : 0 < ε) : ∃ a A, D.Near P ε a A := Symb.exists_near h hε
theorem isSys_pows (a : Pole p ι) : D.IsSys (D.pows a.e) := Symb.isSys_pows a
theorem IsSys.pow (h : D.IsSys P) (n : ι → ℕ) : D.IsSys fun i => P i ^ n i := Symb.isSys_pow h n
theorem IsSys.exists_le (h : D.IsSys P) (h' : D.IsSys Q) : ∃ A B : Matrix ι ι (X → ℂ_[p]),
    (∀ i j, A i j ∈ D.int) ∧ (∀ i j, B i j ∈ D.int) ∧ A.mulVec P = B.mulVec Q ∧ D.IsSys (A.mulVec P) := Symb.exists_le h h'
theorem IsSys.prod {E : Disc p κ Y} {Q : κ → Y → ℂ_[p]} (h : D.IsSys P) (h' : E.IsSys Q) :
    (D.prod E).IsSys (Sum.elim (P · ∘ Prod.fst) (Q · ∘ Prod.snd)) := Symb.isSys_prod h h'

variable [DecidableEq ι] [DecidableEq κ]

theorem IsSys.norm_inv_sub (h : D.IsSys P) {a : Pole p ι} (hA : D.Near P ε a A) :
    ‖D.inv P - D.mul A.det (.single a)‖ ≤ ε := Symb.norm_inv_sub h hA
theorem inv_pows (a : Pole p ι) : D.inv (D.pows a.e) = .single a := Symb.inv_pows a
theorem IsSys.inv_mem [IsRingOfIntegersOfClosed R] (h : D.IsSys P) (hP : ∀ i, P i ∈ D.holIn R) (a : Pole p ι) : D.inv P a ∈ R := Symb.inv_mem' h hP a
theorem IsSys.mul_inv (h : D.IsSys P) (i : ι) : D.mul (P i) (D.inv P) = 0 := Symb.mul_inv' h i
theorem inv_eq_mul_det (hP : ∀ i, P i ∈ D.int) (hA : ∀ i j, A i j ∈ D.int) (h : D.IsSys (A.mulVec P)) :
    D.inv P = D.mul A.det (D.inv (A.mulVec P)) := Symb.inv_eq_mul_det hP hA h
theorem IsSys.inv_prod {E : Disc p κ Y} {Q : κ → Y → ℂ_[p]} (h : D.IsSys P) (h' : E.IsSys Q) :
    (D.prod E).inv (Sum.elim (P · ∘ Prod.fst) (Q · ∘ Prod.snd)) = (D.inv P).tmul (E.inv Q) := Symb.inv_prod h h'

variable {E : Disc p ι Y} {F : Disc p ι Z} {φ : X → Y}

theorem IsMor.isAdic {ψ : Y → X} (h : D.IsMor E R φ) (h' : E.IsMor D R ψ) (e : ∀ x, ψ (φ x) = x) : D.IsAdic E φ := Symb.isAdic h h' e
theorem IsAdic.isSys (h : D.IsAdic E φ) {P : ι → Y → ℂ_[p]} (hP : E.IsSys P) : D.IsSys (P · ∘ φ) := Symb.adic_isSys h hP
theorem IsAdic.pull_inv (h : D.IsAdic E φ) {P : ι → Y → ℂ_[p]} (hP : E.IsSys P) :
    D.pull E φ (E.inv P) = D.inv (P · ∘ φ) := Symb.pull_inv h hP
theorem IsAdic.pull_mul (h : D.IsAdic E φ) {g : Y → ℂ_[p]} (hg : g ∈ E.int) (α : M p ι) :
    D.pull E φ (E.mul g α) = D.mul (g ∘ φ) (D.pull E φ α) := Symb.pull_mul h hg α
theorem IsAdic.norm_pull_le (h : D.IsAdic E φ) (α : M p ι) : ‖D.pull E φ α‖ ≤ ‖α‖ := Symb.norm_pull_le h α
theorem IsAdic.isOver [IsRingOfIntegersOfClosed R] (h : D.IsAdic E φ) (hR : D.IsMor E R φ) : M.IsOver R (D.pull E φ) := Symb.isOver h hR
theorem pull_id : D.pull D id = 1 := Symb.pull_id
theorem IsAdic.comp {ψ : Y → Z} (h' : E.IsAdic F ψ) (h : D.IsAdic E φ) : D.IsAdic F (ψ ∘ φ) := Symb.adic_comp h' h
theorem IsAdic.pull_comp {ψ : Y → Z} (h' : E.IsAdic F ψ) (h : D.IsAdic E φ) :
    D.pull F (ψ ∘ φ) = D.pull E φ * E.pull F ψ := Symb.pull_comp h' h

variable {X' Y' : Type} {D' : Disc p κ X'} {E' : Disc p κ Y'} {φ' : X' → Y'}

theorem IsAdic.prodMap (h : D.IsAdic E φ) (h' : D'.IsAdic E' φ') : (D.prod D').IsAdic (E.prod E') (Prod.map φ φ') := Symb.adic_prodMap h h'
theorem IsAdic.pull_tmul (h : D.IsAdic E φ) (h' : D'.IsAdic E' φ') (α : M p ι) (β : M p κ) :
    (D.prod D').pull (E.prod E') (Prod.map φ φ') (α.tmul β) = (D.pull E φ α).tmul (D'.pull E' φ' β) := Symb.pull_tmul h h' α β

end Disc
end ArtinSoluble.C.Rec
