import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.V
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {S : Finset (Pl E)}

def vf (hc : ∀ w, w ∉ S → cP w ∉ S) (x : Pf E S) : RealSubfieldPlacesOutside S := ⟨orb x.1, fun w hw => by
  have h : w = x.1 ∨ w = cP x.1 := by simpa [orb] using hw
  rcases h with rfl | rfl
  · exact x.2
  · exact hc _ x.2⟩

theorem self_mem (x : Pl E) : x ∈ (orb x).1 := by simp [orb]

def placesFibreEquiv (hc : ∀ w, w ∉ S → cP w ∉ S) : (Σ v : RealSubfieldPlacesOutside S, Ov v.1) ≃ Pf E S where
  toFun p := p.1.pf p.2
  invFun x := ⟨vf hc x, ⟨x.1, self_mem x.1⟩⟩
  left_inv := by
    rintro ⟨v, w⟩
    have e : vf hc (v.pf w) = v := Subtype.ext (orb_val w)
    dsimp only
    refine Sigma.ext e ?_
    have : ∀ (v' : RealSubfieldPlacesOutside S) (_ : v' = v) (h : w.1 ∈ v'.1.1), HEq (⟨w.1, h⟩ : Ov v'.1) w := by
      rintro v' rfl h; rfl
    exact this _ e _
  right_inv x := rfl

theorem hasProd_grp (hc : ∀ w, w ∉ S → cP w ∉ S) {f : Pf E S → ℂ} {a : ℂ} (h : HasProd f a) :
    HasProd (fun v : RealSubfieldPlacesOutside S => ∏ w : Ov v.1, f (v.pf w)) a := by
  have h' : HasProd (f ∘ placesFibreEquiv hc) a := (Equiv.hasProd_iff (placesFibreEquiv hc)).2 h
  exact h'.sigma fun v => hasProd_fintype _

theorem finite_grp (hc : ∀ w, w ∉ S → cP w ∉ S) {f : Pf E S → ℂ} (h : (Function.mulSupport f).Finite) :
    (Function.mulSupport fun v : RealSubfieldPlacesOutside S => ∏ w : Ov v.1, f (v.pf w)).Finite := by
  refine (h.image (vf hc)).subset fun v hv => ?_
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_one_of_prod_ne_one hv
  exact ⟨v.pf w, hw, Subtype.ext (orb_val w)⟩

theorem finprod_grp (hc : ∀ w, w ∉ S → cP w ∉ S) {f : Pf E S → ℂ} (h : (Function.mulSupport f).Finite) :
    ∏ᶠ x, f x = ∏ᶠ v : RealSubfieldPlacesOutside S, ∏ w : Ov v.1, f (v.pf w) := by
  have a : HasProd f (∏ᶠ x, f x) := by
    rw [← tprod_eq_finprod (L := SummationFilter.unconditional _) h]; exact (multipliable_of_hasFiniteMulSupport (L := SummationFilter.unconditional _) h).hasProd
  have b := hasProd_grp hc a
  have c := finite_grp hc h
  rw [← tprod_eq_finprod (L := SummationFilter.unconditional _) c]
  exact b.tprod_eq.symm

theorem ev_orb {Q : V E → Prop} (h : ∀ᶠ v in cofinite, Q v) : ∀ᶠ x : Pf E S in cofinite, Q (orb x.1) := by
  rw [eventually_cofinite] at h ⊢
  refine (h.biUnion (t := fun v => {x : Pf E S | x.1 ∈ v.1}) fun v _ => ?_).subset fun x hx =>
    Set.mem_biUnion hx (self_mem x.1)
  exact (Finset.finite_toSet v.1).preimage Subtype.val_injective.injOn

theorem ev_conj (hc : ∀ w, w ∉ S → cP w ∉ S) {Q : Pf E S → Prop} (h : ∀ᶠ x in cofinite, Q x) :
    ∀ᶠ x : Pf E S in cofinite, Q ⟨cP x.1, hc _ x.2⟩ := by
  rw [eventually_cofinite] at h ⊢
  refine h.preimage (f := fun x : Pf E S => (⟨cP x.1, hc _ x.2⟩ : Pf E S)) (fun a _ b _ e => ?_)
  have e' : cP a.1 = cP b.1 := congrArg Subtype.val e
  exact Subtype.ext (by simpa [AutomorphyLiftingStatement.cPl_cPl] using congrArg cP e')

theorem exp_of_poly {f : ℂ → ℂ} (h : RankinSelbergTheory.Poly f) (a b : ℝ) :
    ∃ C c : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * Real.exp (c * |s.im|) := by
  obtain ⟨C, N, hC⟩ := h a b
  refine ⟨|C|, N, fun s h1 h2 => (hC s h1 h2).trans ?_⟩
  have h0 : (0 : ℝ) ≤ (1 + |s.im|) ^ N := by positivity
  have h3 : (1 + |s.im|) ^ N ≤ Real.exp (N * |s.im|) := by
    rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp |s.im|]) _
  calc C * (1 + |s.im|) ^ N ≤ |C| * (1 + |s.im|) ^ N := by gcongr; exact le_abs_self C
    _ ≤ _ := by gcongr
end UnitaryConverseTheorem.V
end
end
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.V
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer UnitaryLift
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n N : ℕ} {S : Finset (Pl k)} {b0 : ℝ}

def lfx (φ : AutomorphicTensorProduct.Datum S n b0) (ℓ : ∀ w : Pl k, LTw n w) (x : Pf k S) (i : Fin (φ.fam x).β.r) : LF :=
  ℓ x.1 (φ.fam x).β i ((φ.fam x).δ i)

section
variable (φ : AutomorphicTensorProduct.Datum S n b0) (ℓ : ∀ w : Pl k, LTw n w)

def epsilonMonomial (x : Pf k S) (i : Fin (φ.fam x).β.r) (s : ℂ) : ℂ := (lfx φ ℓ x i).c * (qv x.1 : ℂ) ^ (-((lfx φ ℓ x i).k * s))

theorem le_of {τ : AutomorphicRepresentationsGL.Cusp k (Fin N)} (h : ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℓ w β i δ)) :
    φ.HasRankinSelbergLocalFactors τ (fun x i => (lfx φ ℓ x i).P) (fun x i => (lfx φ ℓ x i).Pd) (epsilonMonomial φ ℓ) := fun x i => h _ _ _ _

theorem inv_iL_eq_regrouped_prod (v : RealSubfieldPlacesOutside S) (s : ℂ) :
    (∏ w : Ov v.1, (∏ i, AutomorphicRepresentationsGL.evq (v.pf w).1 (lfx φ ℓ (v.pf w) i).P (s + φ.z (v.pf w) i))⁻¹) =
      (iL ((ofIsobaricDatum φ).F v) (fun w => ℓ w.1) fun j => s + (ofIsobaricDatum φ).Z v j)⁻¹ := by
  rw [UnitaryLift.iL, Fintype.prod_sigma, Finset.prod_inv_distrib]
  rfl

theorem iLd_grp (v : RealSubfieldPlacesOutside S) (s : ℂ) :
    (∏ w : Ov v.1, (∏ i, AutomorphicRepresentationsGL.evq (v.pf w).1 (lfx φ ℓ (v.pf w) i).Pd (s - φ.z (v.pf w) i))⁻¹) =
      (iLd ((ofIsobaricDatum φ).F v) (fun w => ℓ w.1) fun j => s - (ofIsobaricDatum φ).Z v j)⁻¹ := by
  rw [UnitaryLift.iLd, Fintype.prod_sigma, Finset.prod_inv_distrib]
  rfl

theorem eps_grp (v : RealSubfieldPlacesOutside S) (s : ℂ) :
    (∏ w : Ov v.1, ∏ i, epsilonMonomial φ ℓ (v.pf w) i (s + φ.z (v.pf w) i)) =
      eps ((ofIsobaricDatum φ).F v) (fun w => ℓ w.1) fun j => s + (ofIsobaricDatum φ).Z v j := by
  rw [UnitaryLift.eps, Fintype.prod_sigma]
  rfl
end

theorem functionalEquation_ofIsobaricDatum (hc : ∀ w, w ∉ S → cP w ∉ S) (φ : AutomorphicTensorProduct.Datum S n b0) (ℒ : LT k n) (σ : Rep k n)
    {τ : AutomorphicRepresentationsGL.Cusp k (Fin N)} (h : ∀ w β i δ, IsRankinSelbergLocalFactor (τ.loc w) (AutomorphicTensorProduct.ψv w) δ (ℒ σ w β i δ))
    (hf : ∀ᶠ x : Pf k S in cofinite, ∀ i, (lfx φ (ℒ σ) x i).c = 1 ∧ (lfx φ (ℒ σ) x i).k = 0)
    {g L : ℂ → ℂ} (hE : φ.IsFunctionalEquationContinuation τ g L) : UnitaryLift.EntireFunctionalEquation ℒ (ofIsobaricDatum φ) σ g L := by
  obtain ⟨d1, d2, d3⟩ := hE
  refine ⟨d1, exp_of_poly d2, fun s hs => ?_⟩
  obtain ⟨d, e1, e2, e3⟩ := d3 _ _ _ (le_of φ (ℒ σ) h) s hs
  have a1 := hasProd_grp hc e1
  have a2 := hasProd_grp hc e2
  rw [show (fun v : RealSubfieldPlacesOutside S => _) = _ from funext fun v => inv_iL_eq_regrouped_prod φ (ℒ σ) v s] at a1
  rw [show (fun v : RealSubfieldPlacesOutside S => _) = _ from funext fun v => iLd_grp φ (ℒ σ) v s] at a2
  have fin : ∀ y : ℂ, (Function.mulSupport fun x : Pf k S => ∏ i, epsilonMonomial φ (ℒ σ) x i (y + φ.z x i)).Finite := fun y => by
    refine (eventually_cofinite.1 hf).subset fun x hx hq => hx ?_
    refine Finset.prod_eq_one fun i _ => ?_
    simp [epsilonMonomial, (hq i).1, (hq i).2]
  refine ⟨a1.tprod_eq.symm, ?_⟩
  rw [e3, finprod_grp hc (fin _), a2.tprod_eq]
  simp only [eps_grp]
end UnitaryConverseTheorem.V
end
end
