import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.KFiniteSmoothness.KFiniteMembership
set_option autoImplicit false
open NumberField Filter Topology
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.KTypeSmoothness
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (P : AutomorphicRepresentationsGL.Cusp K (Fin n))

def KFiniteSpan : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) := Submodule.span ℂ P.fin

def HasRightDerivAtComplexPlace (w : AutomorphicRepresentationsGL.CP K) (ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (ψ' : Matrix (Fin n) (Fin n) ℂ → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop :=
  (∀ X, ψ' X ∈ KFiniteSpan P) ∧ (∀ X g, HasDerivAt (fun t : ℝ => ψ (g * AutomorphicRepresentationsGL.jC w (AutomorphicRepresentationsGL.matrixExpGL X t))) (ψ' X g) 0) ∧
    ∀ g, IsLinearMap ℝ (fun X => ψ' X g)

theorem hasRightDerivAtComplexPlace_zero (w : AutomorphicRepresentationsGL.CP K) : HasRightDerivAtComplexPlace P w 0 0 :=
  ⟨fun _ => zero_mem _, fun _ _ => hasDerivAt_const (0 : ℝ) (0 : ℂ),
    fun _ => ⟨fun _ _ => by simp, fun _ _ => by simp⟩⟩

theorem hasRightDerivAtComplexPlace_add {w : AutomorphicRepresentationsGL.CP K} {x y : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} {a b} (ha : HasRightDerivAtComplexPlace P w x a) (hb : HasRightDerivAtComplexPlace P w y b) :
    HasRightDerivAtComplexPlace P w (x + y) (fun X => a X + b X) :=
  ⟨fun X => add_mem (ha.1 X) (hb.1 X), fun X g => (ha.2.1 X g).add (hb.2.1 X g),
    fun g => ⟨fun X Y => by simp only [Pi.add_apply, (ha.2.2 g).map_add, (hb.2.2 g).map_add]; ring,
      fun c X => by simp only [Pi.add_apply, (ha.2.2 g).map_smul, (hb.2.2 g).map_smul, smul_add]⟩⟩

theorem hasRightDerivAtComplexPlace_smul {w : AutomorphicRepresentationsGL.CP K} {x : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} {a} (c : ℂ) (ha : HasRightDerivAtComplexPlace P w x a) :
    HasRightDerivAtComplexPlace P w (c • x) (fun X => c • a X) :=
  ⟨fun X => Submodule.smul_mem _ c (ha.1 X), fun X g => (ha.2.1 X g).const_mul c,
    fun g => ⟨fun X Y => by simp only [Pi.smul_apply, (ha.2.2 g).map_add, smul_eq_mul]; ring,
      fun r X => by simp only [Pi.smul_apply, (ha.2.2 g).map_smul, smul_eq_mul, Complex.real_smul]; ring⟩⟩

theorem exists_hasRightDerivAtComplexPlace_of_mem_span (w : AutomorphicRepresentationsGL.CP K) {φ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
    (hφ : φ ∈ Submodule.span ℂ {φ | ∃ M T, AutomorphicRepresentationsGL.IsGK M ∧ AutomorphicRepresentationsGL.IsGKModuleMap (AutomorphicRepresentationsGL.jC w) M P.1 T ∧ (∀ f ∈ M, T f ∈ P.fin) ∧
      φ ∈ M.map T}) : ∃ ψ', HasRightDerivAtComplexPlace P w φ ψ' := by
  induction hφ using Submodule.span_induction with
  | mem φ' hφ' =>
    obtain ⟨M, T, hM, hT, hTf, f, hf, rfl⟩ := hφ'
    obtain ⟨A, hA⟩ := RamanujanSelberg.Bd.exists_linearMap_lieDeriv_eq (hM f hf).1
    have e1 : ∀ X Y, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (X + Y) f = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f + AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) Y f :=
      fun X Y => funext fun g => by simp only [Pi.add_apply, hA, map_add]
    have e2 : ∀ (c : ℝ) X, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (c • X) f = (c : ℂ) • AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f :=
      fun c X => funext fun g => by simp only [Pi.smul_apply, hA, map_smul, Complex.real_smul, smul_eq_mul]
    refine ⟨fun X => T (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f), fun X => Submodule.subset_span (hTf _ ((hM f hf).2.2.2 X)),
      fun X g => (hT f hf).2.2 X g, fun g => ⟨fun X Y => ?_, fun c X => ?_⟩⟩
    · simp only [e1, map_add, Pi.add_apply]
    · simp only [e2, map_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  | zero => exact ⟨0, hasRightDerivAtComplexPlace_zero P w⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨_, hasRightDerivAtComplexPlace_add P ha hb⟩
  | smul c x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨_, hasRightDerivAtComplexPlace_smul P c ha⟩

theorem exists_hasRightDerivAtComplexPlace (w : AutomorphicRepresentationsGL.CP K) {ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hψ : ψ ∈ KFiniteSpan P) : ∃ ψ', HasRightDerivAtComplexPlace P w ψ ψ' := by
  induction hψ using Submodule.span_induction with
  | mem φ hφ => exact exists_hasRightDerivAtComplexPlace_of_mem_span P w ((((RamanujanSelberg.jAll K n P).2 w).1).2 hφ)
  | zero => exact ⟨0, hasRightDerivAtComplexPlace_zero P w⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨_, hasRightDerivAtComplexPlace_add P ha hb⟩
  | smul c x _ hx => obtain ⟨a, ha⟩ := hx; exact ⟨_, hasRightDerivAtComplexPlace_smul P c ha⟩

theorem continuous_of_mem_VV (hn : 0 < n) (hu : P.Unitary) {ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hψ : ψ ∈ KFiniteSpan P) : Continuous ψ := by
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    by_cases h0 : φ = 0
    · rw [h0]; exact continuous_const
    · exact (RamanujanSelberg.bdd K n P hn hu φ hφ h0).cont
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact continuous_const.mul hx

def eT (T : Finset (AutomorphicRepresentationsGL.CP K)) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ :=
  fun w => if w ∈ T then AutomorphicRepresentationsGL.matrixExpGL (X w) t else 1

theorem eT_add (T : Finset (AutomorphicRepresentationsGL.CP K)) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ) (s t : ℝ) :
    eT T X (s + t) = eT T X s * eT T X t := by
  funext w; simp only [eT, Pi.mul_apply]; split_ifs
  · exact AutomorphicRepresentationsGL.Loc.expG_add _ _ _
  · simp

theorem eT_zero (T : Finset (AutomorphicRepresentationsGL.CP K)) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ) : eT T X 0 = 1 := by
  funext w; simp only [eT, Pi.one_apply]; split_ifs
  · exact AutomorphicRepresentationsGL.Loc.expG_zero _
  · rfl

theorem jAll_apply (h : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) : jAll K n h = ((1, h), 1) := rfl
theorem jC_eq_mulSingle (w : AutomorphicRepresentationsGL.CP K) (x : GL (Fin n) ℂ) : AutomorphicRepresentationsGL.jC w x = ((1, Pi.mulSingle w x), 1) := rfl

theorem eT_insert {T : Finset (AutomorphicRepresentationsGL.CP K)} {w0 : AutomorphicRepresentationsGL.CP K} (hw : w0 ∉ T) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : jAll K n (eT (insert w0 T) X t) = jAll K n (eT T X t) * AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) t) := by
  rw [jAll_apply, jAll_apply, jC_eq_mulSingle]
  refine Prod.ext (Prod.ext (by simp) (funext fun w => ?_)) (by simp)
  simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply]
  by_cases e : w = w0
  · subst e; simp [eT, hw]
  · simp [eT, e, Pi.mulSingle_eq_of_ne e]

theorem jAll_comm {T : Finset (AutomorphicRepresentationsGL.CP K)} {w0 : AutomorphicRepresentationsGL.CP K} (hw : w0 ∉ T) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (x : GL (Fin n) ℂ) : jAll K n (eT T X t) * AutomorphicRepresentationsGL.jC w0 x = AutomorphicRepresentationsGL.jC w0 x * jAll K n (eT T X t) := by
  rw [jAll_apply, jC_eq_mulSingle]
  refine Prod.ext (Prod.ext (by simp) (funext fun w => ?_)) (by simp)
  simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply]
  by_cases e : w = w0
  · subst e; simp [eT, hw]
  · simp [eT, e, Pi.mulSingle_eq_of_ne e]

theorem der_at {G : Type} [Group G] (e : ℝ → G) (he : ∀ s t, e (s + t) = e s * e t) {f f' : G → ℂ}
    (h : ∀ g, HasDerivAt (fun t => f (g * e t)) (f' g) 0) (g : G) (s : ℝ) :
    HasDerivAt (fun t => f (g * e t)) (f' (g * e s)) s := by
  have h1 := h (g * e s)
  rw [← sub_self s] at h1
  refine (h1.comp_sub_const s s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
  show f (g * e r) = f (g * e s * e (r - s))
  rw [mul_assoc, ← he, add_sub_cancel]

theorem cont_eT (T : Finset (AutomorphicRepresentationsGL.CP K)) (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ) : Continuous (eT T X) :=
  continuous_pi fun w => by
    simp only [eT]; split_ifs
    · exact AutomorphicRepresentationsGL.Loc.continuous_expG _
    · exact continuous_const

theorem cont_jAll : Continuous (jAll K n) := (continuous_const.prodMk continuous_id).prodMk continuous_const

theorem continuous_complexPlaceInclusion₃ (w : AutomorphicRepresentationsGL.CP K) : Continuous (AutomorphicRepresentationsGL.jC (K := K) (ι := Fin n) w) := by
  show Continuous fun x : GL (Fin n) ℂ => (((1 : AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ), Pi.mulSingle (M := fun _ : AutomorphicRepresentationsGL.CP K => GL (Fin n) ℂ) w x), (1 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))
  exact (continuous_const.prodMk (continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.CP K => GL (Fin n) ℂ) w)).prodMk continuous_const

theorem multi (hn : 0 < n) (hu : P.Unitary) {ψ : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ}
    {Dw : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ → AutomorphicRepresentationsGL.GA K (Fin n) → ℂ} (hD : ∀ w, HasRightDerivAtComplexPlace P w ψ (Dw w))
    (X : AutomorphicRepresentationsGL.CP K → Matrix (Fin n) (Fin n) ℂ) (T : Finset (AutomorphicRepresentationsGL.CP K)) :
    ∀ g, HasDerivAt (fun t => ψ (g * jAll K n (eT T X t))) (∑ w ∈ T, Dw w (X w) g) 0 := by
  induction T using Finset.induction_on with
  | empty =>
    intro g
    have : (fun t : ℝ => ψ (g * jAll K n (eT ∅ X t))) = fun _ => ψ g := by
      funext t
      have : eT ∅ X t = 1 := funext fun w => by simp [eT]
      rw [this, map_one, mul_one]
    rw [this, Finset.sum_empty]; exact hasDerivAt_const _ _
  | insert w0 T hw IH =>
    intro g
    have cD : ∀ w X', Continuous (Dw w X') := fun w X' => continuous_of_mem_VV P hn hu ((hD w).1 X')
    let Pt : ℝ → ℝ → AutomorphicRepresentationsGL.GA K (Fin n) := fun a b => g * jAll K n (eT T X b) * AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) a)
    have hPt : Continuous (Function.uncurry Pt) :=
      (continuous_const.mul (cont_jAll.comp ((cont_eT T X).comp continuous_snd))).mul
        ((continuous_complexPlaceInclusion₃ w0).comp ((AutomorphicRepresentationsGL.Loc.continuous_expG _).comp continuous_fst))
    let S1 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := Dw w0 (X w0)
    let S2 : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ := fun h => ∑ w ∈ T, Dw w (X w) h
    have cS2 : Continuous S2 := continuous_finsetSum _ fun w _ => cD w _
    let Ψ : ℝ → ℝ → ℂ := fun a b => ψ (Pt a b)
    let L1 := ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)
    have df1 : ∀ a b, HasFDerivAt (Ψ · b) (L1 (S1 (Pt a b))) a := fun a b => by
      have := der_at (fun t => AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) t)) (fun s t => by rw [AutomorphicRepresentationsGL.Loc.expG_add, map_mul])
        (f := ψ) (f' := S1) (fun g' => (hD w0).2.1 (X w0) g') (g * jAll K n (eT T X b)) a
      exact this.hasFDerivAt
    have df2 : ∀ a b, HasFDerivAt (Ψ a ·) (L1 (S2 (Pt a b))) b := fun a b => by
      have := der_at (fun t => jAll K n (eT T X t)) (fun s t => by rw [eT_add, map_mul])
        (f := ψ) (f' := S2) IH (g * AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) a)) b
      have e1 : ∀ b', Pt a b' = g * AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) a) * jAll K n (eT T X b') := fun b' => by
        simp only [Pt, mul_assoc, jAll_comm hw]
      have e2 : (Ψ a ·) = fun b' => ψ (g * AutomorphicRepresentationsGL.jC w0 (AutomorphicRepresentationsGL.matrixExpGL (X w0) a) * jAll K n (eT T X b')) :=
        funext fun b' => by simp only [Ψ, e1]
      rw [e2, e1]; exact this.hasFDerivAt
    have hs := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := ((0 : ℝ), (0 : ℝ))) (f := Ψ)
      (f₁ := fun a b => L1 (S1 (Pt a b))) (f₂ := fun a b => L1 (S2 (Pt a b)))
      (Filter.Eventually.of_forall fun v => df1 v.1 v.2) (Filter.Eventually.of_forall fun v => df2 v.1 v.2)
      (L1.continuous.comp ((cD w0 (X w0)).comp hPt)).continuousAt (L1.continuous.comp (cS2.comp hPt)).continuousAt
    have hd : HasFDerivAt (fun t : ℝ => (t, t)) ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_id 0).prodMk (hasFDerivAt_id 0)
    have hs' : HasFDerivAt (Function.uncurry Ψ) _ ((fun t : ℝ => (t, t)) 0) := hs.hasFDerivAt
    have hc := (HasFDerivAt.comp (f := fun t : ℝ => (t, t)) (0 : ℝ) hs' hd).hasDerivAt
    have P00 : Pt 0 0 = g := by simp [Pt, eT_zero, AutomorphicRepresentationsGL.Loc.expG_zero]
    have e_fun : (Function.uncurry Ψ ∘ fun t : ℝ => (t, t)) = fun t => ψ (g * jAll K n (eT (insert w0 T) X t)) := by
      funext t; simp only [Function.comp, Function.uncurry, Ψ, Pt, eT_insert hw, mul_assoc]
    have e_val : (((Function.uncurry fun a b => L1 (S1 (Pt a b))) (0, 0)).coprod
        ((Function.uncurry fun a b => L1 (S2 (Pt a b))) (0, 0)) ∘L
          (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) 1 = ∑ w ∈ insert w0 T, Dw w (X w) g := by
      simp [L1, S1, S2, P00, Finset.sum_insert hw]
    rw [e_fun] at hc
    exact hc.congr_deriv e_val
end ArtinGaloisProofs.KTypeSmoothness
