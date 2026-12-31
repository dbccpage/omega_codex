import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.FinitePresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Opposite
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Model
variable {W : Type} [CommRing W] (C : ChainComplex (ModuleCat.{0} W) ℕ)

abbrev ModelCochains (i : ℕ) := C.X i ⟶ ModuleCat.of W W

structure Pres where
  m : ℕ → ℕ
  z : ∀ i, Fin (m i) → ModelCochains C i
  r : ℕ → ℕ
  b : ∀ i, Fin (r i) → Fin (m i) → W
  y : ∀ i, Fin (r (i + 1)) → ModelCochains C i
  hz : ∀ i l, C.d (i + 1) i ≫ z i l = 0
  hy : ∀ i k, C.d (i + 1) i ≫ y i k = ∑ l, b (i + 1) k l • z (i + 1) l
  hspan : ∀ i (φ : ModelCochains C i), C.d (i + 1) i ≫ φ = 0 →
    ∃ (a : Fin (m i) → W) (w : ModelCochains C (i - 1)), C.d i (i - 1) ≫ w = ∑ l, a l • z i l - φ
  hrel : ∀ i (a : Fin (m i) → W) (w : ModelCochains C (i - 1)), C.d i (i - 1) ≫ w = ∑ l, a l • z i l →
    ∃ β : Fin (r i) → W, a = ∑ k, β k • b i k
  hli : ∀ i (β : Fin (r i) → W), ∑ k, β k • b i k = 0 → β = 0
  r0 : r 0 = 0
  bdd : ∃ d, ∀ i, d ≤ i → m i = 0 ∧ r i = 0

variable {C}

theorem prev_eq (i : ℕ) : (ComplexShape.up ℕ).prev i = i - 1 := by cases i <;> simp
theorem next_eq (i : ℕ) : (ComplexShape.up ℕ).next i = i + 1 := by simp

theorem coh_isIso_iff {D : ChainComplex (ModuleCat.{0} W) ℕ} (u : C ⟶ D) (i : ℕ) :
    IsIso ((ArtinAllFields.Tr.coh W i).map u.op) ↔
    (∀ φ : C.X i ⟶ ModuleCat.of W W, C.d (i + 1) i ≫ φ = 0 → ∃ ψ : D.X i ⟶ ModuleCat.of W W,
      D.d (i + 1) i ≫ ψ = 0 ∧ ∃ w : C.X (i - 1) ⟶ ModuleCat.of W W, C.d i (i - 1) ≫ w = u.f i ≫ ψ - φ) ∧
    (∀ ψ : D.X i ⟶ ModuleCat.of W W, D.d (i + 1) i ≫ ψ = 0 → ∀ w : C.X (i - 1) ⟶ ModuleCat.of W W,
      C.d i (i - 1) ≫ w = u.f i ≫ ψ → ∃ v : D.X (i - 1) ⟶ ModuleCat.of W W, D.d i (i - 1) ≫ v = ψ) :=
  HomologicalComplexElementwise.isIso_iff ((ArtinAllFields.Tr.cochains W).map u.op) (i - 1) i (i + 1) (prev_eq i) (next_eq i)

theorem coh_subsingleton_iff (i : ℕ) : Subsingleton ((ArtinAllFields.Tr.coh W i).obj (op C)) ↔
    ∀ φ : C.X i ⟶ ModuleCat.of W W, C.d (i + 1) i ≫ φ = 0 →
      ∃ w : C.X (i - 1) ⟶ ModuleCat.of W W, C.d i (i - 1) ≫ w = φ :=
  HomologicalComplexElementwise.subsingleton_iff (K := (ArtinAllFields.Tr.cochains W).obj (op C)) (i - 1) i (i + 1) (prev_eq i) (next_eq i)

theorem pres_exists [IsDomain W] [IsPrincipalIdealRing W] (hC : ArtinAllFields.Tr.FiniteCoh C) : Nonempty (Pres C) := by
  classical
  let K := (ArtinAllFields.Tr.cochains W).obj (op C)
  have key := fun i => @HomologicalComplexElementwise.exists_pres W _ _ _ _ _ K (i - 1) i (i + 1) (prev_eq i) (next_eq i) (hC.finite i)
  choose m z r b hz hspan hrel hb hli hsub h0 using key
  have hy : ∀ i (k : Fin (r (i + 1))), ∃ w : ModelCochains C i, C.d (i + 1) i ≫ w = ∑ l, b (i + 1) k l • z (i + 1) l :=
    fun i k => hb (i + 1) k
  choose y hy using hy
  obtain ⟨d, hd⟩ := hC.bounded
  refine ⟨Pres.mk m z r b y hz hy hspan hrel hli ?_ ⟨d, fun i hi => hsub i (hd i hi)⟩⟩
  apply h0 0
  · intro w
    show (K.d 0 0).hom w = 0
    rw [K.shape 0 0 (by simp)]; rfl
  · intro x a hax
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have aux : ∀ g : ModelCochains C 0, (∀ t, g.hom t = 0) → g = 0 := fun g hg => by ext t; exact hg t
      refine aux x (fun t => ?_)
      have := congrArg (fun g : ModelCochains C 0 => g.hom t) hax
      have h2 : a * (x : ModelCochains C 0).hom t = 0 := this
      exact (mul_eq_zero.1 h2).resolve_left ha

namespace Pres
variable (p : Pres C)

abbrev Pt (i : ℕ) := Fin (p.m i) ⊕ Fin (p.r (i + 1))

abbrev FiniteModelTerm (i : ℕ) : ModuleCat.{0} W := ModuleCat.of W (p.Pt i → W)

def dl (n : ℕ) : (p.Pt (n + 1) → W) →ₗ[W] (p.Pt n → W) :=
  LinearMap.pi (fun t => Sum.elim (fun _ => 0) (fun k => ∑ l, p.b (n + 1) k l • LinearMap.proj (Sum.inl l)) t)

@[simp] theorem dl_apply_inl (n : ℕ) (v : p.Pt (n + 1) → W) (l : Fin (p.m n)) : p.dl n v (Sum.inl l) = 0 := rfl
@[simp] theorem dl_apply_inr (n : ℕ) (v : p.Pt (n + 1) → W) (k : Fin (p.r (n + 1))) :
    p.dl n v (Sum.inr k) = ∑ l, p.b (n + 1) k l * v (Sum.inl l) := by
  simp [dl]

def P : ChainComplex (ModuleCat.{0} W) ℕ :=
  ChainComplex.of p.FiniteModelTerm (fun n => ModuleCat.ofHom (p.dl n)) (fun n => by
    ext v t; cases t <;> simp)

theorem P_d (n : ℕ) : p.P.d (n + 1) n = ModuleCat.ofHom (p.dl n) := by simp [P]

def ul (i : ℕ) : C.X i →ₗ[W] (p.Pt i → W) :=
  LinearMap.pi (fun t => Sum.elim (fun l => (p.z i l).hom) (fun k => (p.y i k).hom) t)

@[simp] theorem ul_apply_inl (i : ℕ) (x : C.X i) (l : Fin (p.m i)) : p.ul i x (Sum.inl l) = (p.z i l).hom x := rfl
@[simp] theorem ul_apply_inr (i : ℕ) (x : C.X i) (k : Fin (p.r (i + 1))) : p.ul i x (Sum.inr k) = (p.y i k).hom x := rfl

def u : C ⟶ p.P where
  f i := ModuleCat.ofHom (p.ul i)
  comm' i j hij := by
    simp only [ComplexShape.down_Rel] at hij
    subst hij
    rw [P_d]
    ext x
    funext t
    cases t with
    | inl l =>
      change p.dl j (p.ul (j + 1) x) (Sum.inl l) = p.ul j ((C.d (j + 1) j).hom x) (Sum.inl l)
      have := congrArg (fun g : C.X (j + 1) ⟶ ModuleCat.of W W => g.hom x) (p.hz j l)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
      simp [this]
    | inr k =>
      change p.dl j (p.ul (j + 1) x) (Sum.inr k) = p.ul j ((C.d (j + 1) j).hom x) (Sum.inr k)
      have := congrArg (fun g : C.X (j + 1) ⟶ ModuleCat.of W W => g.hom x) (p.hy j k)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
      simp [this]
end Pres

namespace Pres
variable (p : Pres C)

instance (i : ℕ) : Module.Free W (p.P.X i) := inferInstanceAs (Module.Free W (p.Pt i → W))
instance (i : ℕ) : Module.Finite W (p.P.X i) := inferInstanceAs (Module.Finite W (p.Pt i → W))

theorem bounded : ∃ d, ∀ i, d ≤ i → Subsingleton (p.P.X i) := by
  obtain ⟨d, hd⟩ := p.bdd
  refine ⟨d, fun i hi => ?_⟩
  have h1 : IsEmpty (Fin (p.m i)) := by rw [(hd i hi).1]; infer_instance
  have h2 : IsEmpty (Fin (p.r (i + 1))) := by rw [(hd (i + 1) (by omega)).2]; infer_instance
  show Subsingleton (p.Pt i → W)
  infer_instance

theorem hom_expand {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ψ : (α ⊕ β → W) →ₗ[W] W) (v : α ⊕ β → W) :
    ψ v = ∑ l, v (Sum.inl l) * ψ (Pi.single (Sum.inl l) 1) +
      ∑ k, v (Sum.inr k) * ψ (Pi.single (Sum.inr k) 1) := by
  have e : v = ∑ t, v t • Pi.single t (1 : W) := by
    funext s; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum, Fintype.sum_sum_type]
  simp [smul_eq_mul]

theorem cohIso (i : ℕ) : IsIso ((ArtinAllFields.Tr.coh W i).map p.u.op) := by
  classical
  rw [coh_isIso_iff]
  constructor
  · intro φ hφ
    obtain ⟨a, w, hw⟩ := p.hspan i φ hφ
    refine ⟨(ModuleCat.ofHom (∑ l, a l • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inl l)) :
      p.P.X i ⟶ ModuleCat.of W W), ?_, w, ?_⟩
    · rw [P_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (v : p.Pt (i + 1) → W) => ?_)
      change (∑ l, a l • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inl l)) (p.dl i v) = 0
      simp
    · rw [hw]; congr 1; ext x
      change _ = (∑ l, a l • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inl l)) (p.ul i x)
      simp
  · intro ψ hψ w hw
    let ψl : (p.Pt i → W) →ₗ[W] W := ψ.hom
    set a : Fin (p.m i) → W := fun l => ψl (Pi.single (Sum.inl l) 1) with ha
    set β : Fin (p.r (i + 1)) → W := fun k => ψl (Pi.single (Sum.inr k) 1) with hβ
    have hβ0 : β = 0 := by
      apply p.hli (i + 1)
      funext l
      have := congrArg (fun g : p.P.X (i + 1) ⟶ ModuleCat.of W W => g.hom (Pi.single (Sum.inl l) 1)) hψ
      rw [P_d] at this
      change ψl (p.dl i (Pi.single (Sum.inl l) 1)) = 0 at this
      rw [hom_expand] at this
      simpa [Finset.sum_apply, Pi.single_apply, mul_comm] using this
    have hψe : ∀ v, ψl v = ∑ l, v (Sum.inl l) * a l := by
      intro v; rw [hom_expand]
      have : ∀ k, ψl (Pi.single (Sum.inr k) 1) = 0 := fun k => congrFun hβ0 k
      simp [this, ha]
    have hw' : C.d i (i - 1) ≫ w = ∑ l, a l • p.z i l := by
      rw [hw]; ext x
      change ψl (p.ul i x) = _
      simp [hψe, mul_comm]
    obtain ⟨γ, hγ⟩ := p.hrel i a w hw'
    cases i with
    | zero =>
      refine ⟨0, ?_⟩
      change p.P.d 0 0 ≫ 0 = ψ
      have : IsEmpty (Fin (p.r 0)) := by rw [p.r0]; infer_instance
      have ha0 : a = 0 := by rw [hγ]; simp
      rw [Limits.comp_zero]
      refine ModuleCat.hom_ext (LinearMap.ext fun (v : p.Pt 0 → W) => ?_)
      change 0 = ψl v
      rw [hψe]; simp [ha0]
    | succ n =>
      refine ⟨(ModuleCat.ofHom (∑ k, γ k • LinearMap.proj (R := W) (φ := fun _ : p.Pt n => W) (Sum.inr k)) :
        p.P.X n ⟶ ModuleCat.of W W), ?_⟩
      change p.P.d (n + 1) n ≫ _ = ψ
      rw [P_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (v : p.Pt (n + 1) → W) => ?_)
      change (∑ k, γ k • LinearMap.proj (R := W) (φ := fun _ : p.Pt n => W) (Sum.inr k)) (p.dl n v) = ψl v
      rw [hψe, hγ]
      simp [Finset.sum_apply, Finset.mul_sum, mul_comm, mul_left_comm]
      rw [Finset.sum_comm]
end Pres

namespace Pres
variable (p : Pres C)

theorem hom_eval {X : ModuleCat.{0} W} {φ ψ : X ⟶ ModuleCat.of W W} (h : φ = ψ) (x : X) : φ.hom x = ψ.hom x := by
  rw [h]

theorem lift (f : C ⟶ C) : ∃ g : p.P ⟶ p.P, Nonempty (Homotopy (f ≫ p.u) (p.u ≫ g)) := by
  classical
  have h1 : ∀ i (j : Fin (p.m i)), ∃ (A : Fin (p.m i) → W) (w : ModelCochains C (i - 1)),
      C.d i (i - 1) ≫ w = ∑ l, A l • p.z i l - f.f i ≫ p.z i j := by
    intro i j
    apply p.hspan i
    rw [← Category.assoc, ← f.comm (i + 1) i, Category.assoc, p.hz, Limits.comp_zero]
  choose A w hAw using h1
  let ws : ∀ i, Fin (p.m (i + 1)) → ModelCochains C i := fun i j => w (i + 1) j
  have hcob : ∀ i (k : Fin (p.r (i + 1))), C.d (i + 1) i ≫ (f.f i ≫ p.y i k + ∑ j, p.b (i + 1) k j • ws i j) =
      ∑ l, (∑ j, p.b (i + 1) k j • A (i + 1) j) l • p.z (i + 1) l := by
    intro i k
    have e1 : C.d (i + 1) i ≫ f.f i ≫ p.y i k = ∑ j, p.b (i + 1) k j • (f.f (i + 1) ≫ p.z (i + 1) j) := by
      rw [← Category.assoc, ← f.comm (i + 1) i, Category.assoc, p.hy]
      simp [Preadditive.comp_sum]
    have e2 : ∀ j, C.d (i + 1) i ≫ ws i j = ∑ l, A (i + 1) j l • p.z (i + 1) l - f.f (i + 1) ≫ p.z (i + 1) j :=
      fun j => hAw (i + 1) j
    rw [Preadditive.comp_add, e1, Preadditive.comp_sum]
    simp only [Linear.comp_smul, e2, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [add_sub_cancel, Finset.sum_comm]
    simp [Finset.sum_smul, Finset.sum_apply]
  have h2 : ∀ i (k : Fin (p.r (i + 1))), ∃ G : Fin (p.r (i + 1)) → W,
      ∑ j, p.b (i + 1) k j • A (i + 1) j = ∑ k', G k' • p.b (i + 1) k' :=
    fun i k => p.hrel (i + 1) _ (f.f i ≫ p.y i k + ∑ j, p.b (i + 1) k j • ws i j) (hcob i k)
  choose G hG using h2
  have h3 : ∀ i (k : Fin (p.r (i + 1))), ∃ (E : Fin (p.m i) → W) (w' : ModelCochains C (i - 1)),
      C.d i (i - 1) ≫ w' = ∑ l, E l • p.z i l -
        (f.f i ≫ p.y i k + ∑ j, p.b (i + 1) k j • ws i j - ∑ k', G i k k' • p.y i k') := by
    intro i k
    apply p.hspan i
    rw [Preadditive.comp_sub, hcob, hG, Preadditive.comp_sum]
    simp only [Linear.comp_smul, p.hy, Finset.smul_sum, smul_smul]
    rw [sub_eq_zero, Finset.sum_comm]
    simp [Finset.sum_smul, Finset.sum_apply]
  choose E w' hEw using h3
  let gl : ∀ i, (p.Pt i → W) →ₗ[W] (p.Pt i → W) := fun i => LinearMap.pi (fun t => Sum.elim
    (fun j => ∑ l, A i j l • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inl l))
    (fun k => ∑ k', G i k k' • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inr k') +
      ∑ l, E i k l • LinearMap.proj (R := W) (φ := fun _ : p.Pt i => W) (Sum.inl l)) t)
  have gl_inl : ∀ i v j, gl i v (Sum.inl j) = ∑ l, A i j l * v (Sum.inl l) := by
    intro i v j; simp [gl]
  have gl_inr : ∀ i v k, gl i v (Sum.inr k) = ∑ k', G i k k' * v (Sum.inr k') + ∑ l, E i k l * v (Sum.inl l) := by
    intro i v k; simp [gl]
  let g : p.P ⟶ p.P :=
    { f := fun i => ModuleCat.ofHom (gl i)
      comm' := by
        intro i j hij
        simp only [ComplexShape.down_Rel] at hij
        subst hij
        rw [P_d]
        refine ModuleCat.hom_ext (LinearMap.ext fun (v : p.Pt (j + 1) → W) => ?_)
        funext t
        change p.dl j (gl (j + 1) v) t = gl j (p.dl j v) t
        cases t with
        | inl l => simp [gl_inl]
        | inr k =>
          rw [dl_apply_inr, gl_inr]
          simp only [dl_apply_inl, mul_zero, Finset.sum_const_zero, add_zero, dl_apply_inr, gl_inl, Finset.mul_sum]
          have hk := congrFun (hG j k)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
          rw [Finset.sum_comm]
          simp_rw [← mul_assoc, ← Finset.sum_mul, hk]
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul] }
  let Hl : ∀ i, C.X i →ₗ[W] (p.Pt (i + 1) → W) := fun i => LinearMap.pi (fun t => Sum.elim
    (fun j => -(ws i j).hom) (fun k => -((w' (i + 1) k : ModelCochains C i)).hom) t)
  have Hl_inl : ∀ i x j, Hl i x (Sum.inl j) = -(ws i j).hom x := fun i x j => rfl
  have Hl_inr : ∀ i x k, Hl i x (Sum.inr k) = -((w' (i + 1) k : ModelCochains C i)).hom x := fun i x k => rfl
  let hmap : ∀ i j, (ComplexShape.down ℕ).Rel j i → (C.X i ⟶ p.P.X j) := fun i j hij =>
    (ModuleCat.ofHom (Hl i) : C.X i ⟶ p.P.X (i + 1)) ≫ eqToHom (congrArg p.P.X hij)
  have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
  have heq : f ≫ p.u - p.u ≫ g = Homotopy.nullHomotopicMap' hmap := by
    apply HomologicalComplex.hom_ext
    intro i
    rw [HomologicalComplex.sub_f_apply, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    cases i with
    | zero =>
      rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (c := ComplexShape.down ℕ) (k₁ := 1) (k₀ := 0) rfl
        (by intro l; simp)]
      simp only [hmap]
      rw [P_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : C.X 0) => ?_)
      funext t
      change p.ul 0 (f.f 0 |>.hom x) t - gl 0 (p.ul 0 x) t = p.dl 0 (Hl 0 x) t
      cases t with
      | inl j =>
        have e := hom_eval (hAw 0 j) x
        simp at e
        simp [gl_inl]
        linear_combination e
      | inr k =>
        have e := hom_eval (hEw 0 k) x
        simp at e
        simp [gl_inr, Hl_inl, ws]
        linear_combination e
    | succ n =>
      rw [Homotopy.nullHomotopicMap'_f (c := ComplexShape.down ℕ) (k₂ := n + 2) (k₁ := n + 1) (k₀ := n) rfl rfl]
      simp only [hmap]
      rw [P_d]
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : C.X (n + 1)) => ?_)
      funext t
      change p.ul (n + 1) (f.f (n + 1) |>.hom x) t - gl (n + 1) (p.ul (n + 1) x) t =
        Hl n ((C.d (n + 1) n).hom x) t + p.dl (n + 1) (Hl (n + 1) x) t
      cases t with
      | inl j =>
        have e : (ws n j).hom ((C.d (n + 1) n).hom x) = _ := hom_eval (hAw (n + 1) j) x
        simp at e
        simp [gl_inl, Hl_inl]
        linear_combination e
      | inr k =>
        have e : (w' (n + 1) k : ModelCochains C n).hom ((C.d (n + 1) n).hom x) = _ := hom_eval (hEw (n + 1) k) x
        simp at e
        simp [gl_inr, Hl_inl, Hl_inr, ws]
        linear_combination e
  exact ⟨g, ⟨Homotopy.equivSubZero.symm ((Homotopy.ofEq heq).trans (Homotopy.nullHomotopy' hmap))⟩⟩
end Pres

theorem exists_model [IsDomain W] [IsPrincipalIdealRing W] (hC : ArtinAllFields.Tr.FiniteCoh C) :
    ∃ (P : ChainComplex (ModuleCat.{0} W) ℕ) (u : C ⟶ P), (∀ i, Module.Free W (P.X i)) ∧ (∀ i, Module.Finite W (P.X i)) ∧
      (∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)) ∧ (∀ i, IsIso ((ArtinAllFields.Tr.coh W i).map u.op)) ∧
      ∀ f : C ⟶ C, ∃ g : P ⟶ P, Nonempty (Homotopy (f ≫ u) (u ≫ g)) := by
  obtain ⟨p⟩ := pres_exists hC
  exact ⟨p.P, p.u, fun i => inferInstance, fun i => inferInstance, p.bounded, p.cohIso, p.lift⟩

end ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Model
