import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Koszul
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.GroupDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.C.Gal
open Matrix Lines

variable {p : ℕ} [Fact p.Prime] {A R ι σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] {K L : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p}
  {ρ : MatRep K.toSubgroup Unit R}

namespace Koszul₄
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k]

theorem det_aux (B : Matrix n (n ⊕ ι ⊕ σ) R) (U : Matrix ι _ R) (s f : Matrix σ _ R) (X Y : σ → R) :
    (∏ w, X w) * (fromBlocks (fromRows B (fromRows U f)) (fromRows 0 (fromRows 0 (diagonal Y))) (-s) (diagonal X)).det =
      (∏ w, X w) * (fromRows B (fromRows U (diagonal X * f + diagonal Y * s))).det := by
  have : fromBlocks (diagonal (Sum.elim (1 : n → R) (Sum.elim (1 : ι → R) X))) (fromRows 0 (fromRows 0 (diagonal (-Y)))) 0 1 *
      fromBlocks (fromRows B (fromRows U f)) (fromRows 0 (fromRows 0 (diagonal Y))) (-s) (diagonal X) =
      fromBlocks (fromRows B (fromRows U (diagonal X * f + diagonal Y * s))) 0 (-s) (diagonal X) := by
    rw [fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, by simp, by simp⟩ <;> ext (i | i | i) j <;> simp
    by_cases h : i = j <;> simp [h, mul_comm]
  simpa [mul_comm] using congrArg det this

theorem det_strict (B : Matrix n (n ⊕ ι ⊕ σ) R) (U : Matrix ι _ R) (s f : Matrix σ _ R) (X Y : σ → R) :
    (fromBlocks (fromRows B (fromRows U f)) (fromRows 0 (fromRows 0 (diagonal Y))) (-s) (diagonal X)).det =
      (fromRows B (fromRows U (diagonal X * f + diagonal Y * s))).det := by
  have h := congrArg (Polynomial.evalRingHom 0) ((Polynomial.monic_prod_of_monic Finset.univ _ fun w _ => Polynomial.monic_X_add_C (X w)).isRegular.left
    (det_aux (B.map Polynomial.C) (U.map Polynomial.C) (s.map Polynomial.C) (f.map Polynomial.C) _ fun w => .C (Y w)))
  rw [RingHom.map_det, RingHom.map_det] at h
  convert h using 2
  · ext ((i | i | i) | i) (j | j) <;> simp [diagonal_apply, apply_ite (Polynomial.eval (0 : R))]
  · ext (i | i | i) j <;> simp

theorem mvec_diagonal_mul_add {N : Type} [AddCommGroup N] [Module R N] (s f : Matrix σ k R) (X Y : σ → R) (x : k → N) (i) :
    mvec (diagonal X * f + diagonal Y * s) x i = X i • mvec f x i + Y i • mvec s x i := by
  simp [mvec, add_smul, mul_smul, Finset.smul_sum, Finset.sum_add_distrib]

variable (ρ Q) in
abbrev X (w : σ) : R := ρ (inK K (Q w).τ) () () - 1
variable (ρ Q) in
abbrev Y (w : σ) : R := 1 - ρ (inK K (Q w).φ) () ()

variable (A ρ T Z z Q) in
structure IsModel (B : Matrix n k R) (s f : Matrix σ k R) (u : Place p × Place p → Matrix Unit k R) : Prop where
  pres : Presents (ρ.H1 A T Z) (fromRows B (diagonal (X Q ρ) * f + diagonal (Y Q ρ) * s)) u
  co : ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] (x : k → N),
    mvec (fromRows B (diagonal (X Q ρ) * f + diagonal (Y Q ρ) * s)) x = 0 → ∀ i,
    mvec (u (z, inK K (Q i).τ • z)) x () = mvec s x i ∧ mvec (u (z, inK K (Q i).φ • z)) x () = mvec f x i

theorem exists_model (hZ : Defect K S Z z (Fintype.card ι)) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (B : Matrix n (n ⊕ ι ⊕ σ) R) (s f u : _), IsModel A (S ∪ primes K Q) Z z Q ρ B s f u := by
  classical
  obtain ⟨l, k, _, _, s, f, D, u, c, P, hD, hu⟩ := exists_koszulModel' hZ hρ hQ hZ.mem
  have e : l ⊕ ι ⊕ σ ≃ k × Unit := Fintype.equivOfCardEq (by simpa using c)
  let E (s : σ → k) : Matrix σ _ R := .of fun i j => if e.symm (s i, ()) = j then 1 else 0
  have h : fromRows (D.submatrix (fun i => (.inl i, ())) e) (diagonal (X Q ρ) * E f + diagonal (Y Q ρ) * E s) =
      D.submatrix (Equiv.prodPUnit _).symm e := by
    ext (i | i) j
    · rfl
    have := congrFun (hD i (Pi.single (e j) 1)) ()
    rw [mulVec_single_one] at this
    refine Eq.trans ?_ this.symm
    simp [E, mulVec, dotProduct, Pi.single_apply, e.symm_apply_eq, -mul_ite, X, Y]; ring
  refine ⟨l, _, inferInstance, D.submatrix (fun i => (.inl i, ())) e, E s, E f, _, h ▸ P.reindex _ e, fun N _ _ _ _ x hx i => ?_⟩
  have mv {m : Type} (E : Matrix m _ R) (i) : mvec E (x ∘ e.symm) i = ∑ j, E i (e j) • x j := by
    rw [mvec, ← e.sum_comp]; simp only [Function.comp_apply, e.symm_apply_apply]
  rw [h] at hx
  refine (hu N (x ∘ e.symm) (funext fun i => (mv D i).trans (congrFun hx i.1)) i).imp ?_ ?_ <;>
    exact fun a => ((mv _ ()).symm.trans (congrFun a ())).trans (by simp [mvec, E, -Fintype.sum_sum_type])

theorem IsModel.strict {B : Matrix n k R} {s f u} (M : IsModel A T Z z Q ρ B s f u) (hZ : IsStable K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A T)
    (hQ : IsNew K Z Q) {D} (hD : D = fromBlocks (fromRows B f) (fromRows 0 (diagonal (Y Q ρ))) (-s) (diagonal (X Q ρ))) :
    ∃ v, Presents (ρ.H1 A T (Z ∪ primes K Q)) D v ∧ ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N] (x : _ → N),
      mvec D x = 0 → mvec (fromRows B (diagonal (X Q ρ) * f + diagonal (Y Q ρ) * s)) (x ∘ .inl) = 0 ∧
        ∀ t ∈ Z ×ˢ Z, mvec (v t) x = mvec (u t) (x ∘ .inl) := by
  have ms (N : Type) [AddCommGroup N] [Module R N] (x : _ → N) : mvec D x = 0 ↔
      mvec (fromRows B (diagonal (X Q ρ) * f + diagonal (Y Q ρ) * s)) (x ∘ .inl) = 0 ∧
      ∀ i, mvec s (x ∘ .inl) i = X Q ρ i • x (.inr i) ∧ mvec f (x ∘ .inl) i = -(Y Q ρ i • x (.inr i)) := by
    have : mvec D x = Sum.elim (Sum.elim (mvec B (x ∘ .inl)) fun i => mvec f (x ∘ .inl) i + Y Q ρ i • x (.inr i))
        fun i => -mvec s (x ∘ .inl) i + X Q ρ i • x (.inr i) := by ext ((i | i) | i) <;> simp [hD, diagonal_apply, mvec]
    rw [this, rows_eq_zero]
    simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, neg_add_eq_zero, mvec_diagonal_mul_add]
    simp only [add_eq_zero_iff_eq_neg]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, fun i => by rw [b, c]; module⟩, fun i => ⟨c i, b i⟩⟩,
      fun ⟨⟨a, _⟩, c⟩ => ⟨⟨a, fun i => (c i).2⟩, fun i => (c i).1⟩⟩
  refine (presents_of_rel (fun N _ _ x b => (Z ×ˢ Z).indicator b = (fun t => mvec (u t) (x ∘ .inl)) ∧
    ∀ i, b ((Q i).w, z) () = x (.inr i)) ?_ ?_).imp fun _ h => ⟨h.1, fun N _ _ _ _ x hx => ⟨((ms N x).1 hx).1,
      fun t ht => (Set.indicator_of_mem ht _).symm.trans (congrFun (h.2 N x hx).1 t)⟩⟩
  · intro N N' _ _ _ _ _ _ _ _ f x b hb hr
    refine ⟨IsSymbol.map hb ((f.compLeft Unit).restrictScalars A) fun g x => funext (map_matVec f _ x), ?_, fun i => congrArg f (hr.2 i)⟩
    ext t i
    refine Eq.trans ?_ ((congrArg (fun c => f (c t i)) hr.1).trans (map_matVec f _ _ _))
    by_cases h : t ∈ Z ×ˢ Z <;> simp [h]
  intro N _ _ _ _
  have bij := bijOn_strict (hρ.cobd (M := N)) hZ hz hQ
  simp only [ms]
  refine ⟨fun x ⟨hx, e⟩ => ?_, fun b hb => ?_, fun x x' hx hx' b hb b' hb' r r' => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := bij.surjOn (a := (fun t => mvec (u t) (x ∘ .inl), fun i _ => x (.inr i))) ⟨(M.pres N).mapsTo hx, fun i => by
      simp only [ArtinFormalism.tensor_one]
      constructor <;> ext ⟨⟩ <;> simp [M.co N _ hx i, e i, sub_smul]⟩
    exact ⟨b, hb, congrArg (·.1) e, fun i => congrArg (·.2 i ()) e⟩
  · obtain ⟨a, e⟩ := bij.mapsTo hb
    obtain ⟨x, hx, e1⟩ := (M.pres N).surjOn a
    dsimp only at e e1
    refine ⟨Sum.elim x fun i => b ((Q i).w, z) (), ⟨hx, fun i => ?_⟩, e1.symm, fun _ => rfl⟩
    simp only [← e1, ArtinFormalism.tensor_one] at e
    simp [← (M.co N x hx i).1, ← (M.co N x hx i).2, e i, sub_smul]
  · rintro rfl
    exact bij.injOn hb hb' (Prod.ext (r.1.trans r'.1.symm) (funext₂ fun i _ => (r.2 i).trans (r'.2 i).symm))
  · rintro rfl
    ext (j | i)
    · exact congrFun ((M.pres N).injOn hx.1 hx'.1 (r.1.symm.trans r'.1)) j
    · rw [← r.2, ← r'.2]

theorem marks_injective (hp : p ≠ 2) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hQ : IsNew K S Q) :
    Function.Injective (Sum.elim (fun w => (Q w).τ) fun w => (Q w).φ) := by
  obtain ⟨P, -, -, on⟩ := Aux.exists_onto (𝒜 := .univ) hp hK (hS.union (isPrimeSet_primes K Q)) 
    (.of_mul fun g h => ⟨g, h, trivial, trivial⟩)
  obtain ⟨F, hF⟩ := on.free (S := .univ) Q hQ.deep (fun i => .inr (hQ.isReps.mem i)) hQ.inj (fun _ _ _ _ => trivial) (Set.subset_univ _) fun _ => trivial
  have e (a) : F (cl K .univ (Sum.elim (fun w => (Q w).τ) (fun w => (Q w).φ) a)) = .ofAdd (Pi.single a 1) :=
    a.casesOn (fun i => (hF i).1) fun i => (hF i).2
  intro a b h
  have := e a
  rw [h, e] at this
  simpa [Pi.single_apply] using congrArg (·.toAdd a) this
end Koszul₄

theorem exists_plucker (hp : p ≠ 2) (hZ : Defect K S Z z (Fintype.card ι)) (hρ : ρ.IsRep A (S ∪ primes K Q)) (hQ : IsNew K S Q) :
    ∃ Δ : (ι ⊕ σ → 𝔾 p) → R,
      IsGal A ρ (S ∪ primes K Q) (Z ∪ primes K Q) z (fun g : ι → 𝔾 p => app Δ (Sum.elim (fun i => .single (g i) 1)
        fun w => line (Q w) (ρ (inK K (Q w).τ) () () - 1) (1 - ρ (inK K (Q w).φ) () ()))) ∧
      ∀ (R' : Type) [CommRing R'] [Algebra A R'] (f : R →ₐ[A] R'),
        (∀ w, f (ρ (inK K (Q w).τ) () ()) = 1 ∧ f (ρ (inK K (Q w).φ) () ()) = 1) →
        IsGal A (ρ.map f.toRingHom) (S ∪ primes K Q) Z z (f ∘ Δ) := by
  obtain ⟨n, _, _, B, s, f, u, M⟩ := Koszul₄.exists_model hZ hρ hQ
  obtain ⟨U, Us, Uf, hU⟩ : ∃ U : 𝔾 p → _, (∀ w, U (Q w).τ = s w) ∧ (∀ w, U (Q w).φ = f w) ∧
      ∀ (N : Type) [AddCommGroup N] [Module R N] (x : _ → N), mvec (fromRows B (diagonal (Koszul₄.X Q ρ) * f + diagonal (Koszul₄.Y Q ρ) * s)) x = 0 →
        ∀ g, ∑ j, U g j • x j = mvec (u (z, inK K.toSubgroup g • z)) x () := by
    have i := Koszul₄.marks_injective hp hZ.complex hZ.level hQ
    refine ⟨Function.extend _ (Sum.elim s f) fun g => u (z, inK K.toSubgroup g • z) (), fun w => i.extend_apply _ _ (.inl w),
      fun w => i.extend_apply _ _ (.inr w), fun N _ _ x hx g => ?_⟩
    let _ := Module.compHom N (algebraMap A R)
    have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
    by_cases h : ∃ a, Sum.elim (fun w => (Q w).τ) (fun w => (Q w).φ) a = g
    · obtain ⟨w | w, rfl⟩ := h <;> rw [i.extend_apply]
      exacts [(M.co N x hx w).1.symm, (M.co N x hx w).2.symm]
    · rw [Function.extend_apply' _ _ _ h]; rfl
  refine ⟨fun g => (fromRows B (.of fun i => U (g i))).det, ?_, fun R' _ _ j hj => ?_⟩
  · obtain ⟨v, P, hv⟩ := M.strict hZ.stable hZ.mem hρ (hQ.anti hZ.subset) rfl
    let e : ((n ⊕ σ) ⊕ σ) ⊕ ι ≃ (n ⊕ ι ⊕ σ) ⊕ σ := .ofBijective (Sum.elim (Sum.map (Sum.map id .inr) id) fun i => .inl (.inr (.inl i)))
      (by simp [Function.Bijective, Function.Injective, Function.Surjective])
    refine ⟨_, inferInstance, inferInstance, _, _, P.reindex (.refl _) e, fun g => ?_⟩
    refine Eq.trans ?_ (ArtinFormalism.det_congr (U := (fromCols (.of fun i => U (g i)) 0).submatrix id e) fun N _ _ x hx i => ?_)
    · refine (app_det U (fun _ => rfl) _).trans (Eq.trans (congrArg det ?_) (((det_submatrix_equiv_self e _).trans
        (Koszul₄.det_strict B (.of fun i => U (g i)) s f (Koszul₄.X Q ρ) (Koszul₄.Y Q ρ))).symm.trans (congrArg det ?_)))
      · ext (i | i | i) j <;> simp [line, Us, Uf, -Finsupp.single_sub]
      · ext i j
        obtain ⟨j, rfl⟩ := e.symm.surjective j
        rcases i with ((i | i) | i) | i <;> simp only [submatrix_apply, fromRows_apply_inl, fromRows_apply_inr, e.apply_symm_apply] <;> cases j <;> rfl
    let _ := Module.compHom N (algebraMap A R)
    have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
    have mv {m : Type} (E : Matrix m _ R) (i) : mvec E (x ∘ e.symm) i = mvec (E.submatrix id e) x i := by
      rw [mvec, ← e.sum_comp]; simp only [Function.comp_apply, e.symm_apply_apply]; rfl
    obtain ⟨a, b⟩ := hv N (x ∘ e.symm) (funext fun i => (mv _ i).trans (congrFun hx i))
    refine Eq.trans ?_ (mv (v (z, inK K.toSubgroup (g i) • z)) ())
    rw [b (z, inK K.toSubgroup (g i) • z) ⟨hZ.mem, hZ.stable _ (inK K.toSubgroup (g i)).2 _ hZ.mem⟩, ← hU N _ a, ← mv]; simp [mvec]
  · let _ := j.toRingHom.toAlgebra
    have : IsScalarTower A R R' := .of_algHom j
    refine ⟨n, inferInstance, inferInstance, B.map j, fun t => (u t).map j, fun N _ _ _ _ => ?_, fun g => ?_⟩
    all_goals
      have ker (N : Type) [AddCommGroup N] [Module R' N] (x : _ → N) :
        mvec ((fromRows B (diagonal (Koszul₄.X Q ρ) * f + diagonal (Koszul₄.Y Q ρ) * s)).map j) x = 0 ↔ mvec (B.map j) x = 0 := by
        rw [fromRows_map, rows_eq_zero]; simp [mvec, hj]
    · simp only [← ker]; exact M.pres.base_symbol R' N
    · rw [Function.comp_apply, j.map_det, AlgHom.mapMatrix_apply, fromRows_map]
      exact ArtinFormalism.det_congr fun N _ _ x hx i => letI := Module.compHom N j.toRingHom; hU N x ((ker N x).2 hx) (g i)

end ArtinSoluble.C.Gal
