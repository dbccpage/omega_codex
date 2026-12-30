import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
namespace ArtinAllFieldsProofs.MeasureFamilyLimit
open CategoryTheory
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {A : Type} [CommRing A] (x : StageRingProduct R →+* A)

def Near {M : StageIndex₂ → Type*} [∀ i, AddCommGroup (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] (T T' : ∀ i, M i) : Prop :=
  ∃ (s : ℕ) (c : Fin s → StageRingProduct R) (U : Fin s → ∀ i, M i), (∀ a, x (c a) = 0) ∧ ∀ i, T i = T' i + ∑ a, c a i • U a i

theorem whiskerRight_pi_add_smul {𝒟 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒟 i)] {Φ Ψ : ∀ i : StageIndex₂, 𝒟 i ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)}
    (a : StageRingProduct R) (t t' : ∀ i, Φ i ⟶ Ψ i) :
    Functor.whiskerRight (NatTrans.pi fun i => t i + a i • t' i) (patchingFunctor x) =
      Functor.whiskerRight (NatTrans.pi t) (patchingFunctor x) + x a • Functor.whiskerRight (NatTrans.pi t') (patchingFunctor x) := by
  refine NatTrans.ext (funext fun V => ?_)
  exact (patF_map_add x (fun i => (t i).app (V i)) (fun i => a i • (t' i).app (V i))).trans (congrArg₂ _ rfl (patF_map_smul x a fun i => (t' i).app (V i)))

theorem whiskerRight_pi_eq_of_near {𝒟 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒟 i)] {Φ Ψ : ∀ i : StageIndex₂, 𝒟 i ⥤ ArtinAllFields.OperatorCalculus.Cx (R i.1)}
    {M : StageIndex₂ → Type*} [∀ i, AddCommGroup (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] (ν : ∀ i, M i → (Φ i ⟶ Ψ i))
    (add : ∀ i a b, ν i (a + b) = ν i a + ν i b) (sm : ∀ (i : StageIndex₂) (r : R i.1) a, ν i (r • a) = r • ν i a)
    {T T' : ∀ i, M i} (h : Near x T T') :
    Functor.whiskerRight (NatTrans.pi fun i => ν i (T i)) (patchingFunctor x) = Functor.whiskerRight (NatTrans.pi fun i => ν i (T' i)) (patchingFunctor x) := by
  obtain ⟨s, c, U, z, e⟩ := h
  rw [show T = fun i => T' i + ∑ a, c a i • U a i from funext e]
  clear e T
  induction (Finset.univ : Finset (Fin s)) using Finset.cons_induction with
  | empty => simp
  | cons b t _ ih =>
    simp only [Finset.sum_cons, add_comm (c b _ • U b _), ← add_assoc]
    simp only [add _ _ (c b _ • U b _), sm]
    rw [whiskerRight_pi_add_smul, z, zero_smul, add_zero, ih]

theorem Near.symm {M : StageIndex₂ → Type*} [∀ i, AddCommGroup (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] {T T' : ∀ i, M i}
    (h : Near x T T') : Near x T' T := by
  obtain ⟨s, c, U, z, e⟩ := h
  exact ⟨s, c, fun a i => -U a i, z, fun i => by simp [e i]⟩

end

section
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S T : F.Lev} {W : Type} [CommRing W] [Algebra ℤ_[p] W]
  {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra W (R j)] [∀ j, IsSt p (R j)]
  [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)] [∀ j, Algebra W (R' j)]
  {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  (κ : ℕ → D.X.KroneckerData W) (le : S ≤ T) {x : StageRingProduct R →+* A}

include le

omit le in
theorem isStdZ [NeZero N] (i : StageIndex₂) {la : (Af D.K)ˣ → R i.1} (h : IsClassFn (D.lev T i.2) la) :
    D.X.IsStdZ (N := N) (D.lev T i.2) (fun s U => algebraMap W (R i.1) (Zeta.kernel (κ i.2) N N s U)) la :=
  Side.isStdZ (D.isLev T i.2) (IsSt.nil (p := p)) (StageRingComparison.isKernel (κ i.2) (IsSt.nil (p := p))) h

theorem katz_linear [NeZero N] (a : StageRingProduct R) (la la' : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1)
    (h : ∀ i, IsClassFn (D.lev T i.2) (la i)) (h' : ∀ i, IsClassFn (D.lev T i.2) (la' i)) (i : StageIndex₂) :
    D.katz N S κ T (fun i => a i • la i + la' i) i = a i • D.katz N S κ T la i + D.katz N S κ T la' i :=
  Oper.zeta_linear (isStdZ D κ i (h i)) (isStdZ D κ i (h' i)) (D.lev_mono S le _) (a i)

theorem katz_push [NeZero N] (φ : ∀ i : StageIndex₂, R i.1 →ₐ[W] R' i.1) (la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1)
    (h : ∀ i, IsClassFn (D.lev T i.2) (la i)) (i : StageIndex₂) :
    (D.katz N S κ T la i).push (φ i).toRingHom (D.lev S i.2) = D.katz N S κ T (fun i => φ i ∘ la i) i := by
  refine (Oper.zeta_push (isStdZ D κ i (h i)) (D.lev_mono S le _) _ subset_rfl).trans ?_
  refine congrArg (fun c => Oper.zeta D.X (D.lev S i.2) (D.lev T i.2) c (φ i ∘ la i)) ?_
  funext s U
  exact (φ i).commutes _

omit le in
theorem lin_sum {K R₀ : Type} [Field K] [NumberField K] [CommRing R₀] {M₀ : Type*} [AddCommGroup M₀] [Module R₀ M₀] {V : Set (Pl K)} {Z : ((Af K)ˣ → R₀) → M₀}
    (lin : ∀ f g, IsClassFn V f → IsClassFn V g → ∀ a : R₀, Z (a • f + g) = a • Z f + Z g) {ι : Type} (s : Finset ι) (a : ι → R₀) {f : ι → (Af K)ˣ → R₀} {g}
    (hf : ∀ t, IsClassFn V (f t)) (hg : IsClassFn V g) :
    IsClassFn V (∑ t ∈ s, a t • f t + g) ∧ Z (∑ t ∈ s, a t • f t + g) = ∑ t ∈ s, a t • Z (f t) + Z g := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons t s _ ih =>
    simp only [Finset.sum_cons, add_assoc, ← ih.2]
    exact ⟨Pat.cls_comp₂ (hf t) ih.1 (a t * · + ·), lin _ _ (hf t) ih.1 _⟩

theorem katz_near [NeZero N] (l : Pat.IsLim StageUltrafilter₃ x) {la la' : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1}
    (h : ∀ i, IsClassFn (D.lev T i.2) (la i)) (h' : ∀ i, IsClassFn (D.lev T i.2) (la' i))
    (e : ∀ a : StageIndex₂ → (Af D.K)ˣ, x (fun i => la i (a i)) = x fun i => la' i (a i)) :
    Near x (D.katz N S κ T la) (D.katz N S κ T la') := by
  obtain ⟨r, g, z, m⟩ := l.exists_gen (𝔟 := ⊥) (f := fun i a => la i a - la' i a) fun a => by
    refine Ideal.mem_bot.2 ?_
    rw [show (fun i => la i (a i) - la' i (a i)) = (fun i => la i (a i)) - fun i => la' i (a i) from rfl, map_sub, e a, sub_self]
  let c (i : StageIndex₂) : R i.1 → Fin r → R i.1 := Function.invFun fun c : Fin r → R i.1 => ∑ t, c t * g t i
  let d (t : Fin r) (i : StageIndex₂) : (Af D.K)ˣ → R i.1 := fun a => c i (la i a - la' i a) t
  refine ⟨r, g, fun t => D.katz N S κ T (d t), fun t => Ideal.mem_bot.1 (z t), fun i => ?_⟩
  let Z (f : (Af D.K)ˣ → R i.1) := Oper.zeta (N := N) D.X (D.lev S i.2) (D.lev T i.2) (fun s U => algebraMap W (R i.1) (Zeta.kernel (κ i.2) N N s U)) f
  have key := (lin_sum (Z := Z) (fun f g hf hg q => Oper.zeta_linear (isStdZ D κ i hf) (isStdZ D κ i hg) (D.lev_mono S le _) q) Finset.univ (fun t => g t i)
    (f := fun t => d t i) (g := la' i) (fun t => Pat.cls_comp₂ (h i) (h' i) fun u v => c i (u - v) t) (h' i)).2
  refine (Eq.trans ?_ key).trans (add_comm _ _)
  refine congrArg Z ?_
  funext a
  have := Function.invFun_eq (f := fun c : Fin r → R i.1 => ∑ t, c t * g t i) (Ideal.mem_span_range_iff_exists_fun.1 (m i a))
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← sub_add_cancel (la i a) (la' i a), ← this]
  exact congrArg (· + _) (Finset.sum_congr rfl fun t _ => mul_comm _ _)

end
end ArtinAllFieldsProofs.MeasureFamilyLimit
