import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.RelativeCocycle
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.SymbolVanishing
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings complexTwistedRep)
attribute [-simp] coe_units_inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {S : Set (Pl K)} {𝒱 : Weight N} (w : AllEmbeddings 𝒦 → ℤ) {Y : Set (Mat K N N)}
open ArtinSoluble.L.Op.Ker (Data)
open ArtinSoluble.L.Op (ZetaOperatorExistence.sigmaTensorMatrix)
open Kron (IsTest)
variable {d d' m : ℕ} {Sy : SquareMatrix₁₃ N K → (Idx F N → ℂ) → Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ}
  {fr : (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] (Idx F N → ℂ) × (Idx F N → ℂ) → ℂ_[p]}

variable (𝒦 𝒱) in
structure Ent where
  Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ
  cc : ∀ v, IsCc (Φ v)
  (a b : AllEmbeddings 𝒦 → 𝒱.d)

def Ent.wl (ι : ℂ →+* ℂ_[p]) (E : Ent 𝒦 𝒱) : WildTestFunctions 𝒦 𝒱 where
  Φ v g := single (E.b ⟨v, ·⟩) (E.a ⟨v, ·⟩) (ι (E.Φ v g))
  cc v := ⟨(E.cc v).1.comp fun c => single _ _ (ι c), (E.cc v).2.comp_left (g := fun c => single _ _ (ι c)) (by simp)⟩

theorem wildPlacesProduct_loc_eq_complexTwistedRep (g : GeneralLinearOver K N) : ZetaOperatorExistence.sigmaTensorMatrix (fun v => 𝒱.loc (algHom (w ⟨v, ·⟩)) (lg 𝔰 v g)) = (complexTwistedRep 𝔰.X.emb 𝒱 w g).map Q.ι := by
  have e (σ) : Q.ι.comp (𝔰.X.emb σ) = (ArtinSoluble.L.Loc.embIn ℂ_[p] σ.2).comp (Tm.lo 𝔰.X σ.1) := RingHom.ext fun x => congrArg (algebraMap _ ℂ_[p]) (𝔰.X.j_emb σ x)
  simp only [complexTwistedRep, 𝒱.map_twist, e]
  refine Matrix.ext fun a b => ?_
  simp only [ZetaOperatorExistence.sigmaTensorMatrix, Weight.loc, Weight.twist, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_apply, of_apply, smul_eq_mul, Finset.prod_mul_distrib]
  refine congrArg₂ _ ?_ (by rw [Fintype.prod_sigma]; rfl)
  have e' (σ x) : Q.ι (𝔰.X.emb σ x) = _ := RingHom.congr_fun (e σ) x
  have dt (v) : (lg 𝔰 v g).val.det = _ := ArtinSoluble.L.Op.ThetaComparison.det_map' (Tm.lo 𝔰.X v) g.val
  simp [e', ArtinSoluble.L.Loc.algHom_apply, Fintype.prod_sigma, dt]

variable (S Sy fr) in
structure IsFr : Prop where
  off : ∀ h z u, (∀ l : GeneralLinearOver K N, pos 𝔰 l.val ≠ z) → fr h (z, u) = 0
  eq : ∀ Y, IsTest (invOn N S) Y → ∀ (W : WildTestFunctions 𝒦 𝒱) (l : GeneralLinearOver K N) u,
    fr (fn 𝔰 w Y W) (pos 𝔰 l.val, u) = 𝔰.fourier Y l.val * (ZetaOperatorExistence.sigmaTensorMatrix (fun v => W.Φ v (lg 𝔰 v l)) * (Sy l.val u).map Q.ι).trace

variable {𝔰 w} (hS : 𝔰.IsModulus S)
include hS

theorem ent_ind {C : (Mat K N N → ℂ_[p]) → Prop} (mem : ∀ Y, IsTest (invOn N S) Y → ∀ E : Ent 𝒦 𝒱, C (fn 𝔰 w Y (E.wl Q.ι))) (zero : C 0)
    (add : ∀ f g, C f → C g → C (f + g)) (smul : ∀ (c : ℂ_[p]) f, C f → C (c • f)) : ∀ h ∈ alg 𝔰 S 𝒱 w, C h := by
  refine alg_ind hS (fun Y t W => ?_) zero add smul
  have this (v) : ∃ (I : Type) (_ : Fintype I) (c : I → ℂ_[p]) (A : I → GL (Fin N) (𝒦 v) → ℂ) (a b : I → _), (∀ i, IsCc (A i)) ∧
      ∀ g, W.Φ v g = ∑ i, c i • single (b i) (a i) (Q.ι (A i g)) := by
    have := (Lc.IsSch.finite (O := .univ) ⟨(W.cc v).1, (W.cc v).2, Set.subset_univ _⟩).fintype
    let δ (r x : 𝒱.End (𝒦 v) ℂ_[p]) : ℂ := if r = x ∧ x ≠ 0 then 1 else 0
    refine ⟨Set.range (W.Φ v) × (ArtinSoluble.L.Emb p (𝒦 v) → 𝒱.d) × (ArtinSoluble.L.Emb p (𝒦 v) → 𝒱.d), inferInstance, fun i => i.1.1 i.2.1 i.2.2, fun i => δ i.1 ∘ W.Φ v, (·.2.2), (·.2.1),
      fun i => ⟨(W.cc v).1.comp _, (W.cc v).2.comp_left (by simp [δ])⟩, fun g => ?_⟩
    by_cases z : W.Φ v g = 0
    · simp [δ, z]
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single ⟨_, g, rfl⟩ fun r n => by simp [δ, show r.1 ≠ W.Φ v g from fun e => n (Subtype.ext e)], Fintype.sum_prod_type]
    exact (matrix_eq_sum_single _).trans (by simp [δ, z])
  choose I _ c A a b cc e using this
  have : fn 𝔰 w Y W = ∑ i : ∀ v, I v, (∏ v, c v (i v)) •
      fn 𝔰 w Y (Ent.wl Q.ι ⟨fun v => A v (i v), fun v => cc v _, fun σ => a σ.1 (i σ.1) σ.2, fun σ => b σ.1 (i σ.1) σ.2⟩) := funext fun y => by
    simp only [Finset.sum_apply, Pi.smul_apply, fn_apply, Ent.wl, smul_eq_mul]
    split_ifs; swap
    · simp
    simp only [← Finset.prod_mul_distrib]
    refine .trans (Finset.prod_congr rfl fun v _ => ?_)
      (Fintype.prod_sum fun v i => c v i * ext0 (fun g => mc 𝒱 w v (single (b v i) (a v i) (Q.ι (A v i g))) g) (y.map (𝔰.X.π v)))
    generalize y.map (𝔰.X.π v) = x
    by_cases u : IsUnit x
    · obtain ⟨g, rfl⟩ := u
      simp only [extendByZero_val₄, mc, e, Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul]
    · simp [extendByZero_of_not_isUnit₅ _ u]
  rw [this]
  exact Finset.sum_induction _ C add zero fun i _ => smul _ _ (mem Y t _)

variable (w Sy) in
theorem exists_fr : ∃ fr, IsFr 𝔰 S w Sy fr := by
  have this (v g a b) : ∃ ℓ : (GL (Fin N) (𝒦 v) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ W : WildTestFunctions 𝒦 𝒱, ℓ (ArtinSoluble.L.Vec.coef 𝒱 (W.Φ v)) = W.Φ v g a b := by
    let f : LocallyConstant (GL (Fin N) (𝒦 v)) (𝒱.End (𝒦 v) ℂ_[p]) →ₗ[ℂ_[p]] GL (Fin N) (𝒦 v) → ℂ_[p] :=
      ⟨⟨fun Φ => ArtinSoluble.L.Vec.coef 𝒱 Φ, fun _ _ => funext fun _ => by simp [ArtinSoluble.L.Vec.coef, add_mul]⟩, fun _ _ => funext fun _ => by simp [ArtinSoluble.L.Vec.coef]⟩
    obtain ⟨ℓ, h⟩ := ArtinSoluble.L.Op.Ker.fac_linear (ι := .id ℂ_[p]) f (fun x y e => DFunLike.coe_injective (ArtinSoluble.L.Vec.coef_injective 𝒱 x.2 y.2 e)) (a := (· g a b))
      (fun _ _ => rfl) fun _ _ => rfl
    exact ⟨ℓ, fun W => h ⟨_, (W.cc v).1⟩⟩
  choose ℓ hℓ using this
  have this (l : GeneralLinearOver K N) (a b : AllEmbeddings 𝒦 → 𝒱.d) := ArtinSoluble.L.Op.Ker.fac_of_rel (ι := .id ℂ_[p]) (f := fun x : {Y // IsTest (invOn N S) Y} × WildTestFunctions 𝒦 𝒱 => fn 𝔰 w x.1.1 x.2)
    (a := fun x => 𝔰.fourier x.1.1 l.val * ZetaOperatorExistence.sigmaTensorMatrix (fun v => x.2.Φ v (lg 𝔰 v l)) a b) fun s c h => by
      refine .trans ?_ (rel hS h (·.1.2) (μ := (𝔰.fourier · l.val)) (fun U V a b c => congrFun (𝔰.isDist_fourier N U V a b c) _)
        (fun U _ h => congrFun (𝔰.fourier_zero h) _) fun v => ℓ v (lg 𝔰 v l) (a ⟨v, ·⟩) (b ⟨v, ·⟩))
      simp only [hℓ, mul_assoc]; rfl
  choose T hT using this
  have inj : Injective fun l : GeneralLinearOver K N => pos 𝔰 l.val := (pos_inj 𝔰).comp Units.val_injective
  refine ⟨.pi fun x => extend (fun l : GeneralLinearOver K N => pos 𝔰 l.val) (fun l => ∑ a, ∑ b, Q.ι (Sy l.val x.2 b a) • T l a b) 0 x.1, fun h z u n => ?_, fun Y t W l u => ?_⟩
  · rw [LinearMap.pi_apply, extend_apply' _ _ _ (not_exists.2 n)]; rfl
  · have this (a b) : T l a b (fn 𝔰 w Y W) = _ := hT l a b (⟨Y, t⟩, W)
    simp only [LinearMap.pi_apply, inj.extend_apply, LinearMap.sum_apply, LinearMap.smul_apply, this, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum,
      smul_eq_mul, mul_comm (Q.ι _), mul_assoc, map_apply]

variable (sy : IsSymbol 𝔰 𝒱 w d d' m Sy) (hf : IsFr 𝔰 S w Sy fr)
include sy hf

theorem IsFr.eqv (γ : GeneralLinearOver K N × GeneralLinearOver K N) (z u) : ∀ h ∈ alg 𝔰 S 𝒱 w,
    fr h ((rc 𝔰 γ).val *ᵥ z, u) = Q.ι (rc 𝔰 γ).val.det * fr (h ∘ move .univ γ) (z, u ᵥ* (rc 𝔰 γ).val) := by
  refine alg_ind hS (fun Y t W => ?_) (by simp) (by simp +contextual [Pi.add_comp, mul_add]) fun c f e => by
    simp only [Pi.smul_comp, _root_.map_smul, Pi.smul_apply, e, mul_smul_comm]
  by_cases n : ∀ l : GeneralLinearOver K N, pos 𝔰 l.val ≠ z
  · rw [hf.off _ _ _ n, mul_zero]
    refine hf.off _ _ _ fun l e => n (γ.2⁻¹ * l * γ.1) (mulVec_injective_of_isUnit (rc 𝔰 γ).isUnit ?_)
    rw [rc_pos, ← e]; simp [mul_assoc]
  obtain ⟨l, rfl⟩ := not_forall_not.1 n
  rw [rc_pos, ← Units.val_mul, ← Units.val_mul, fn_move, hf.eq Y t, hf.eq _ (test_move γ t), ← 𝔰.fourier_move (test_dom hS (test_move γ t)) γ,
    (move_inv γ).2.surjective.image_preimage, mul_left_comm]
  refine congrArg _ ?_
  simp only [mv, _root_.map_mul (lg 𝔰 _), ← ArtinSoluble.L.Op.ZetaOperatorExistence.sigmaTensorMatrix_mul, wildPlacesProduct_loc_eq_complexTwistedRep]
  generalize ZetaOperatorExistence.sigmaTensorMatrix (fun v => W.Φ v (lg 𝔰 v γ.2 * lg 𝔰 v l * lg 𝔰 v γ.1⁻¹)) = A
  rw [← smul_eq_mul (Q.ι _), ← trace_smul, mul_assoc (_ * A), ← Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_smul' _ _ _ (_root_.map_mul Q.ι), ← sy.eqv,
    mul_assoc _ A, trace_mul_comm _ (A * _), mul_assoc A, ← Matrix.map_mul, mul_assoc (Sy _ _), ← _root_.map_mul, mul_inv_cancel, _root_.map_one, mul_one]
  rfl

theorem IsFr.entry (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) (E : Ent 𝒦 𝒱) : ∃ x : Data p (Idx F N) d d', 𝔈.pull (𝔰.chart N) (vec 𝔰 w (E.wl Q.ι)) = x.vec Q 𝔰.s ∧
    (∀ Y, IsTest (invOn N S) Y → ∀ (n : ℕ) (ψ : Fin n → (Idx F N → k) → ℤ) (r : Fin n → Witt p), (𝔰.fourier Y ∘ (𝔰.basis N).equivFun.symm = fun l => ∑ i, ψ i l * r i) →
      fr (fn 𝔰 w Y (E.wl Q.ι)) = ∑ i, (r i : ℂ_[p]) • Q.ι ∘ uncurry (x.fr Q 𝔰.s (ψ i))) ∧
    ∀ V ≠ (⊥ : CoordSubspace K N), ∃ f ∈ van 𝔰 V ^ m, ∀ ψ, x.fr Q 𝔰.s ψ = ArtinSoluble.L.Op.frac (Q.emb 𝔰.s) (fun l => (ψ l : ℤ) * x.Ψ (Q.e ∘ l)) f x.R := by
  obtain ⟨x, W, h1, h2, h3⟩ := sy.entry E.Φ E.cc E.a E.b
  have at' (ψ l u) : x.fr Q 𝔰.s ψ (pos 𝔰 l) u = ψ ((𝔰.basis N).equivFun l) * x.fn (Q.e ∘ (𝔰.basis N).equivFun l) u (star (pos 𝔰 l)) := Data.fr_apply ..
  have off {z} (n : ¬ ∃ l, pos 𝔰 l = z) (ψ u) : x.fr Q 𝔰.s ψ z u = 0 := x.fr_eq_zero Q 𝔰.s ψ (by rwa [(𝔰.basis N).equivFun.surjective.exists]) u
  refine ⟨x, .trans (congrArg _ (DFunLike.ext _ _ fun α => ?_)) h1, fun Y t n ψ r e => funext fun ⟨z, u⟩ => ?_, fun V ne => ?_⟩
  · rw [h2, vec_apply]
    refine Finset.prod_congr rfl fun v _ => DFunLike.congr_fun ?_ _
    simpa [Ent.wl, single_apply, ite_and, ite_smul] using ArtinSoluble.L.Vec.TwoAux.tf_sum_smul_eq_sum_tM (posOn lop v) (T := {()}) (A := fun _ => Q.ι ∘ E.Φ v)
      (fun _ _ => ⟨(E.cc v).1.comp _, (E.cc v).2.comp_left Q.ι.map_zero⟩) fun _ => single (E.b ⟨v, ·⟩) (E.a ⟨v, ·⟩) 1
  · simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, uncurry_apply_pair, smul_eq_mul]
    obtain n | ⟨l, rfl⟩ := em' (∃ l, pos 𝔰 l = z)
    · simp [off n, hf.off _ z u fun l e => n ⟨_, e⟩]
    simp only [at', h3]
    obtain n | ⟨l, rfl⟩ := em' (IsUnit l)
    · obtain ⟨v, -⟩ := Tm.nonempty_idx F N 𝔰.X
      rw [hf.off _ _ u fun g e => n ⟨g, pos_inj 𝔰 e⟩, Finset.prod_eq_zero (f := fun v => ext0 (E.Φ v) (l.map (Tm.lo 𝔰.X v))) (Finset.mem_univ v) (extendByZero_of_not_isUnit₅ _ (by rwa [ArtinSoluble.L.Op.ThetaComparison.isUnit_map']))]; simp
    have e1 (v) : ext0 (E.Φ v) (l.val.map (Tm.lo 𝔰.X v)) = _ := extendByZero_val₄ _ (lg 𝔰 v l)
    have e2 : ZetaOperatorExistence.sigmaTensorMatrix (fun v => (E.wl Q.ι).Φ v (lg 𝔰 v l)) = single E.b E.a (Q.ι (∏ v, E.Φ v (lg 𝔰 v l))) := Matrix.ext fun a b => by
      simp only [ZetaOperatorExistence.sigmaTensorMatrix, Ent.wl, of_apply, single_apply, Fintype.prod_ite_zero, funext_iff, Sigma.forall, forall_and, map_prod]
    have e3 := congrFun e ((𝔰.basis N).equivFun l.val)
    rw [Function.comp_apply, LinearEquiv.symm_apply_apply] at e3
    rw [hf.eq Y t, e2, trace_single_mul, e3, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e1, _root_.map_mul, _root_.map_intCast, map_apply, smul_eq_mul]; push_cast; ring
  · by_cases h : ∀ l, x.Ψ (Q.e ∘ (𝔰.basis N).equivFun l) * x.R.eval (star (pos 𝔰 l)) = 0
    · refine ⟨0, zero_mem _, fun ψ => funext₂ fun z u => ?_⟩
      rw [ArtinSoluble.L.Op.frac, _root_.map_zero, mul_zero, zero_mul]
      obtain n | ⟨l, rfl⟩ := em' (∃ l, pos 𝔰 l = z)
      exacts [off n _ _, by rw [at', Data.fn, mul_left_comm (x.Ψ _), h, mul_zero, mul_zero]]
    obtain ⟨l, h⟩ := not_forall.1 h
    obtain ⟨f, mem, e⟩ := sy.poly l E.a E.b V ne
    refine ⟨x.P, (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit h).map MvPolynomial.C)).1 ?_, fun _ => rfl⟩
    refine (congrArg (· ∈ _) (MvPolynomial.funext fun u => ?_)).mp (Ideal.mul_mem_left _ (.C (∏ v, ext0 (E.Φ v) (l.map (Tm.lo 𝔰.X v)))) mem)
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_C, e, ← h3, Data.fn]; ring

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
