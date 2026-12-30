import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.VirtualSums
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.InducedDatumApproximation ArtinGalois.Pair
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
variable {F : Type} [Field F] [NumberField F]

theorem nrm_zero' {x : LF} (w : x.W) : nrm (0 : ℂ) w = 1 := WeilDeligneDictionary.WeilDeligneTempered.nrm_zero w

theorem virtualIdentityAtInfinity_of_sum {k : ℕ} {η : Fam F} {θ : Fin k → Fam F}
    (h : (∀ w hw, η.re w hw = ∑ i, (θ i).re w hw) ∧ ∀ w hw, η.co w hw = ∑ i, (θ i).co w hw) :
    VirtualIdentityAtInfinity η θ (Fin.elim0 : Fin 0 → Fam F) :=
  ⟨fun w hw => by simpa using h.1 w hw, fun w hw => by simpa using h.2 w hw⟩

theorem nice_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hE : IsEps a ε)
    (hdual : ∀ φ : Fam F, ∃ η, Dual φ η) {k : ℕ} {η : Fam F} {θ : Fin k → Fam F}
    (hs : ∀ v, WD.IsSum (fun i => (θ i).fin v) 0 (η.fin v))
    (hi : (∀ w hw, η.re w hw = ∑ i, (θ i).re w hw) ∧ ∀ w hw, η.co w hw = ∑ i, (θ i).co w hw)
    (hn : ∀ i, ArtinGalois.Par.Nice ε (θ i)) : ArtinGalois.Par.Nice ε η := by
  intro D Φ η' hD hΦ hη
  choose θd hθd using fun i => hdual (θ i)
  choose A A' dA dA' bA bA' lA lA' eA using fun i => hn i D Φ (θd i) hD hΦ (hθd i)
  have I := virtualIdentityAtInfinity_of_sum hi
  have I' := I.dual (η := θd) (η' := Fin.elim0) hη hθd (fun i => i.elim0)
  have loc : ∀ v s, (η.fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((θ i).fin v).WeilDeligneLFactorInv (Φ v) s ∧
      (η'.fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((θd i).fin v).WeilDeligneLFactorInv (Φ v) s ∧
      (η.fin v).eps ε (Φ v) (D v).ψ s = ∏ i, ((θ i).fin v).eps ε (Φ v) (D v).ψ s := fun v s => by
    obtain ⟨U, hU, hLU⟩ := dual_loc hη v
    choose Ua hUa hLa using fun i => dual_loc (hθd i) v
    rw [hLU, Finset.prod_congr rfl fun i _ => hLa i (Φ v) s]
    exact sum_loc hE (D v) (hΦ v) (hs v) hU hUa s
  have one : ∀ ψ : Fam F, ∀ s, (Function.mulSupport fun v => (ψ.fin v).eps ε (Φ v) (D v).ψ s).Finite := fun ψ s => by
    refine (Filter.eventually_cofinite.1 ((ψ.unr.and hD.1).and ((hP.2.2 F).2 D hD))).subset fun v hv h => hv ?_
    exact ((hP.2.1 a ε r hL) (lf v) (D v) ψ.n (ψ.fin v) (Φ v) (hΦ v)).2 h.1.1 h.1.2 h.2 s
  have bvs : ∀ {B : Fin k → ℂ → ℂ}, (∀ i, BoundedInVerticalStrips (B i)) → BoundedInVerticalStrips fun s => ∏ i, B i s := fun {B} hB x y => by
    choose C hC using fun i => hB i x y
    refine ⟨∏ i, C i, fun s h1 h2 => ?_⟩
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hC i s h1 h2)
  have ls : ∀ {ψ : Fam F} {ψs : Fin k → Fam F} {B : Fin k → ℂ → ℂ}, VirtualIdentityAtInfinity ψ ψs (Fin.elim0 : Fin 0 → Fam F) →
      (∀ v s, (ψ.fin v).WeilDeligneLFactorInv (Φ v) s = ∏ i, ((ψs i).fin v).WeilDeligneLFactorInv (Φ v) s) →
      (∀ i, IsPartialLFunction₃ Φ ∅ (ψs i) fun s => B i s * invLFactorInfinite (ψs i) s) →
      IsPartialLFunction₃ Φ ∅ ψ fun s => (∏ i, B i s) * invLFactorInfinite ψ s := fun {ψ ψs B} hI hl hB => by
    have := isLS_virtual_sum (θ' := (Fin.elim0 : Fin 0 → Fam F)) (B := Fin.elim0) hB (fun i => i.elim0)
      (fun v _ s => by simpa using hl v s)
    convert this using 2 with s
    have e := invLFactorInfinite_sum hI s
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at e
    simp [Finset.prod_mul_distrib, e]
  refine ⟨fun s => ∏ i, A i s, fun s => ∏ i, A' i s, ?_, ?_, bvs bA, bvs bA',
    ls I (fun v s => (loc v s).1) lA, ls I' (fun v s => (loc v s).2.1) lA', fun s => ?_⟩
  · exact Differentiable.fun_finsetProd fun i _ => dA i
  · exact Differentiable.fun_finsetProd fun i _ => dA' i
  · have e := epsilon_infinite_virtual_sum I
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at e
    rw [finprod_congr fun v => (loc v s).2.2, finprod_prod_comm _ _ fun i _ => one (θ i) s, e, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => eA i s

theorem sum_reindex {x : LF} {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {d : ι → ℕ} {V : ∀ i, WD x (d i)}
    {U : WD x n} (h : WD.IsSum V 0 U) : WD.IsSum (fun i => V (e i)) 0 U := by
  obtain ⟨hn, j, hj, hr⟩ := h
  refine ⟨by rw [hn, ← e.sum_comp], fun i => j (e i), ?_, fun i => hr (e i)⟩
  rw [← hj]
  exact e.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)

theorem sum_iso {x : LF} {n : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {U U' : WD x n}
    (h : WD.IsSum V 0 U) : WD.IsSum V 0 U' ↔ U.Iso U' := by
  constructor
  · intro h'
    obtain ⟨j, ⟨hn, hj, hr⟩, hN⟩ := dec_of_sum h
    obtain ⟨j', ⟨-, hj', hr'⟩, hN'⟩ := dec_of_sum h'
    obtain ⟨p, h1, h2, h3⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.proj_ex j hn hj
    obtain ⟨p', h1', h2', h3'⟩ := ArtinGaloisProofs.WeilDeligneDecomposition.proj_ex j' hn hj'
    have inv : ∀ (j j' : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ) (p p' : ∀ i, Matrix (Fin (d i)) (Fin n) ℂ),
        (∀ i, p i * j i = 1) → (∀ i k, i ≠ k → p i * j k = 0) → ∑ i, j' i * p' i = 1 →
        (∑ i, j' i * p i) * ∑ i, j i * p' i = 1 := fun j j' p p' g2 g3 g1 => by
      rw [Finset.sum_mul, ← g1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Finset.sum_eq_single i (fun k _ hk => by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (p i),
        g3 i k (Ne.symm hk), Matrix.zero_mul, Matrix.mul_zero]) (fun h => absurd (Finset.mem_univ i) h),
        Matrix.mul_assoc, ← Matrix.mul_assoc (p i), g2, Matrix.one_mul]
    let X : GL (Fin n) ℂ := ⟨∑ i, j' i * p i, ∑ i, j i * p' i, inv j j' p p' h2 h3 h1', inv j' j p' p h2' h3' h1⟩
    have key : ∀ (A A' : Mat n) (B : ∀ i, Mat (d i)), (∀ i, A * j i = j i * B i) → (∀ i, A' * j' i = j' i * B i) →
        A' * X.val = X.val * A := fun A A' B hA hA' => by
      show A' * (∑ i, j' i * p i) = (∑ i, j' i * p i) * A
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc, hA' i, Matrix.mul_assoc, Matrix.mul_assoc, ArtinGaloisProofs.WeilDeligneDecomposition.proj_comm h1 h2 h3 hA i]
    exact ⟨X, key _ _ _ hN hN', fun w => key _ _ _ (fun i => hr i w) (fun i => hr' i w)⟩
  · rintro ⟨X, hN, hX⟩
    obtain ⟨hn, j, hj, hr⟩ := h
    refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
    · simp only [Matrix.mulVecLin_mul, LinearMap.range_comp, ← Submodule.map_iSup, hj, Submodule.map_top,
        LinearMap.range_eq_top]
      exact Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit
    · rw [← Matrix.mul_assoc, hN, Matrix.mul_assoc, (hr i).1, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hX w, Matrix.mul_assoc, (hr i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem nice_iso {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hE : IsEps a ε)
    (hdual : ∀ φ : Fam F, ∃ η, Dual φ η) {φ ψ : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (hn : ArtinGalois.Par.Nice ε φ) : ArtinGalois.Par.Nice ε ψ := by
  obtain ⟨⟨hr, hc⟩, h⟩ := h
  refine nice_sum hP hL hE hdual (θ := fun _ : Fin 1 => φ) (fun v => ?_) ⟨?_, ?_⟩ fun _ => hn
  · obtain ⟨m, f1, f2, f3, f4, f5, f6⟩ := ψ
    obtain ⟨h, hi⟩ := h
    obtain rfl : φ.n = m := h
    obtain ⟨X, hN, hX⟩ := hi v
    refine ⟨by simp, fun _ => X.val, ?_, fun _ => ⟨hN, fun w => ?_⟩⟩
    · rw [iSup_const, LinearMap.range_eq_top]
      exact Matrix.mulVec_surjective_iff_isUnit.2 X.isUnit
    · rw [Pi.zero_apply, nrm_zero', one_smul]; exact hX w
  · intro w hw; simp [hr]
  · intro w hw; simp [hc]

theorem nice_add {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hE : IsEps a ε)
    (hdual : ∀ φ : Fam F, ∃ η, Dual φ η) {φ ψ η : Fam F} (h : Add φ ψ η) (h1 : ArtinGalois.Par.Nice ε φ)
    (h2 : ArtinGalois.Par.Nice ε ψ) : ArtinGalois.Par.Nice ε η := by
  obtain ⟨hs, hr, hc⟩ := h
  refine nice_sum hP hL hE hdual (θ := fun i : Fin 2 => cond (finTwoEquiv i) φ ψ)
    (fun v => sum_reindex finTwoEquiv (hs v)) ⟨?_, ?_⟩ fun i => ?_
  · intro w hw; rw [hr, Fin.sum_univ_two]; simp [finTwoEquiv, add_comm]
  · intro w hw; rw [hc, Fin.sum_univ_two]; simp [finTwoEquiv, add_comm]
  · cases finTwoEquiv i <;> assumption

theorem add_unique {φ ψ η η' : Fam F} (h : Add φ ψ η) : Add φ ψ η' ↔ IsLocallyIsomorphicFamily η η' := by
  obtain ⟨hs, hr, hc⟩ := h
  obtain ⟨m, f1, f2, f3, f4, f5, f6⟩ := η'
  constructor
  · rintro ⟨hs', hr', hc'⟩
    have hm : η.n = m := (hs (Classical.arbitrary _)).1.trans (hs' (Classical.arbitrary _)).1.symm
    subst hm
    refine ⟨⟨?_, ?_⟩, rfl, fun v => (sum_iso (hs v)).1 (hs' v)⟩
    · funext w hw; rw [hr w hw]; exact (hr' w hw).symm
    · funext w hw; rw [hc w hw]; exact (hc' w hw).symm
  · rintro ⟨⟨e1, e2⟩, hm, hi⟩
    obtain rfl : η.n = m := hm
    simp only at e1 e2
    subst e1; subst e2
    exact ⟨fun v => (sum_iso (hs v)).2 (hi v), hr, hc⟩

end ArtinGaloisProofs.FunctionalEquationOperations
end
