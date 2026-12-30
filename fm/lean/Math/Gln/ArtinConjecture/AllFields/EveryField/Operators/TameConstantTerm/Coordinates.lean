import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.ThetaIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.CosetSum
import Gln.ArtinConjecture.AllFields.EveryField.Operators.GaussianIntegral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.AbsoluteCoboundary
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Function MvPolynomial
namespace ArtinAllFields.EF.Op.Tm
open ArtinSoluble.L.Op ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k J J' : Type} [Field k] [NumberField k] (Q : Quad p k 𝔈) (s : Bool) [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
open ArtinSoluble.Z.K (gauss)
variable {L I D : Type} [Fintype L] [DecidableEq L] [Nontrivial L] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] (o : J ≃ L ⊕ I ⊕ I)

def up {A : Type} [Zero A] (l : L → A) (y : I → A) : J → A := Sum.elim l (Sum.elim y 0) ∘ o

def zs (T : Set L) : Set J := {j | Sum.elim (· ∉ T) (Sum.elim (fun _ => ¬ ∃ i, i ∈ T) fun _ => True) (o j)}

theorem mem_coordSubspace_iff_coords_eq_zero {T : Set L} {w : J → k} : w ∈ co k (zs o T) ↔
    (∀ i ∉ T, w (o.symm (.inl i)) = 0) ∧ (∀ i, (∀ i, i ∉ T) → w (o.symm (.inr (.inl i))) = 0) ∧ ∀ i, w (o.symm (.inr (.inr i))) = 0 := by
  simp [zs, o.forall_congr_left]

attribute [-simp] mem_co

structure ConstantTermCoordinateData {A : Type} (ρ : (I → k) → GL J k) (δ : D → I → k) (f : (J → k) → A) : Prop where
  inv : ∀ d l, f ((ρ (δ d)).val *ᵥ l) = f l
  per : ∀ d, Periodic f (up o 0 (δ d))

def cy (c : List (FramedVertex k J) → ℂ_[p]) (ρ : (I → k) → GL J k) (g : GL J k) (δ : D → I → k) : ℂ_[p] :=
  cube (susp (fun T : Set (D ⊕ L) => ∀ i, .inr i ∈ T) fun t => c (t.map fun T => ⟨ρ (∑ d with .inl d ∈ T, δ d) * g, co k (zs o (.inr ⁻¹' T))⟩)) id

theorem exists_cut {P : MvPolynomial J ℂ} {d} (h : P.IsHomogeneous d) (A : I → Matrix I L ℂ) : ∃ P' : MvPolynomial L ℂ, P'.IsHomogeneous (d + Fintype.card I) ∧
    ∀ u, P'.eval u = P.eval (up o u 0) * (of fun i => A i *ᵥ u).det := by
  refine ⟨aeval (up o X 0) P * (of fun i j => ∑ l, C (A i j l) * X l).det, .mul ?_ ?_, fun u => ?_⟩
  · refine one_mul d ▸ h.aeval _ fun j => ?_
    dsimp only [up, Function.comp_apply]; rcases o j with _ | _ | _ <;> simp [isHomogeneous_X, isHomogeneous_zero]
  · rw [det_apply, Fintype.card_eq_sum_ones]
    exact .sum _ _ _ fun σ _ => (homogeneousSubmodule L ℂ _).smul_of_tower_mem _ (IsHomogeneous.prod _ _ _ fun _ _ => .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X ..)
  · rw [map_mul, RingHom.map_det]
    refine congrArg₂ _ ((comp_aeval_apply _ (aeval u) P).trans (congrArg (MvPolynomial.eval · P) (_root_.funext fun j => ?_))) (congrArg _ (by ext; simp [mulVec, dotProduct]))
    dsimp only [up, Function.comp_apply]; rcases o j with _ | _ | _ <;> simp

theorem map_up {R : Type} [CommRing R] (σ : k →+* R) (u : L → k) : up o (σ ∘ u) 0 = σ ∘ up o u 0 := by
  ext j; dsimp only [up, Function.comp_apply]; rcases o j with _ | _ | _ <;> simp

theorem map_cut {R : Type} [CommRing R] (σ : k →+* R) (A : I → Matrix I L k) (u) : (of fun i => (A i).map σ *ᵥ σ ∘ u).det = σ (of fun i => A i *ᵥ u).det := by
  rw [σ.map_det]; congr 1; ext; simp [mulVec, dotProduct]

section
variable {o} {𝔯 : CurvedCycle.Rad k L I} {ρ : (I → k) → GL J k} (hρ : ∀ m, (ρ m).val = (1 + 𝔯.ν m).submatrix o o)

theorem ν_add (m m') : 𝔯.ν (m + m') = 𝔯.ν m + 𝔯.ν m' := by simp [CurvedCycle.Rad.ν, add_smul, Finset.sum_add_distrib]

theorem ν_sq (m m') : 𝔯.ν m * 𝔯.ν m' = 0 := by
  simp [CurvedCycle.Rad.ν, Finset.sum_mul_sum, fromBlocks_multiply, fromCols_mul_fromRows, fromRows_mul_fromCols, 𝔯.zero]

include hρ
theorem ρ_inv (m) : (ρ m)⁻¹.val = (1 - 𝔯.ν m).submatrix o o := Units.inv_eq_of_mul_eq_one_right <| by
  rw [hρ, submatrix_mul_equiv, mul_sub, mul_one, add_mul, ν_sq]; simp

theorem ρ_add (m m') : ρ (m + m') = ρ m * ρ m' := Units.ext (by simp [hρ, ν_add, mul_add, add_mul, ν_sq, add_assoc])

theorem ρ_neg (m) : (ρ m)⁻¹ = ρ (-m) := Units.ext (by rw [ρ_inv hρ, hρ]; simp [CurvedCycle.Rad.ν, sub_eq_add_neg])

theorem ρ_det (m) : (ρ m).val.det = 1 := by
  have := congrArg (Polynomial.eval 1) (isNilpotent_charpoly_sub_pow_of_isNilpotent (M := -𝔯.ν m) ⟨2, by simp [sq, ν_sq]⟩).eq_zero
  simpa [hρ, eval_charpoly, sub_eq_zero] using this

theorem ρ_stab (m T) : (co k (zs o T)).map (ρ m).val.mulVecLin = co k (zs o T) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((Ker.lequiv (ρ m)).finrank_map_eq _)
  rintro _ ⟨w, h, rfl⟩
  obtain ⟨a, b, c⟩ := (mem_coordSubspace_iff_coords_eq_zero o).1 h
  rw [mem_coordSubspace_iff_coords_eq_zero, mulVecLin_apply, hρ, submatrix_mulVec_equiv, add_mulVec, one_mulVec]
  simp +contextual [mulVec, dotProduct, CurvedCycle.Rad.ν, Matrix.sum_apply, a, b, c]
end

variable {Q s} [Nonempty J] {Ω : ℂ_[p]} {μ : (k → ℤ) → Pole p Unit → ℂ_[p]} {𝔠 : Cut p} {κ : List (FramedVertex k J) → ((J → k) → ℤ) → Pole p J → ℂ_[p]}
  {κ' : List (FramedVertex k L) → ((L → k) → ℤ) → Pole p L → ℂ_[p]} (hμ : Q.IsEis s Ω μ) (h : Q.IsKernel 𝔠 μ κ) (h' : Q.IsKernel 𝔠 μ κ') (δ : Module.Basis D ℚ (I → k))
include hμ h h'

set_option maxHeartbeats 600000 in
theorem constantTerm_coordinates_complex : ∃ ε : ℤˣ, ∀ (𝔯 : CurvedCycle.Rad k L I) (ρ : (I → k) → GL J k), (∀ m, (ρ m).val = (1 + 𝔯.ν m).submatrix o o) → ∀ g, ∀ n : ℕ, n ≠ 0 →
    ∀ φ φ', (∀ T, T ≠ ∅ → T ≠ .univ → Good 𝔠 {co k (zs o T)} φ) → Good 𝔠 (Ker.axes k L) φ' → ConstantTermCoordinateData o ρ (n • δ ·) φ →
    ∀ {d d'} (x : Ker.Data p J d d') (Ψ' : (L → Q2 p) → ℂ), IsCc Ψ' → ConstantTermCoordinateData o ρ (n • δ ·) (fun l => x.Ψ (Q.e ∘ l)) →
    (∀ m, linSubst ((ρ m).val.map (Q.emb s))ᵀ x.P = x.P) → (∀ m, linSubst ((ρ m).val.map (Q.emb !s)) x.R = x.R) →
    (∀ l, cosetSum (.range (n • δ ·)) (fun y => (φ (up o l y) : ℤ) * x.Ψ (Q.e ∘ up o l y)) = (φ' l : ℤ) * Ψ' (Q.e ∘ l)) →
    cy o (fun t => M.pair (κ t φ) (x.vec Q s)) ρ g (n • δ ·) = (ε : ℤ) * M.pair (κ' (axes k L 1) φ') (vecOf Q s fun l u z => Q.ι (Ψ' (Q.e ∘ l)) *
      (Q.ι (x.P.eval (Q.emb s ∘ up o u 0)) * sg Q s (of fun i => (𝔯.β i)ᵀ *ᵥ u).det * (Q.ι (x.R.eval (Q.emb (!s) ∘ up o z 0)) * sg Q (!s) (of fun i => 𝔯.α i *ᵥ z).det))) := by
  obtain ⟨ε, main⟩ := CurvedCycle.main L Q.rank (Ker.not_real Q s) δ
  let π : J ≃ L ⊕ I ⊕ I := (Fintype.equivFin J).trans ((finCongr (Fintype.card_congr o)).trans (Fintype.equivFin _).symm)
  refine ⟨Equiv.Perm.sign (π.trans o.symm) * ε * (-1) ^ Fintype.card I, fun 𝔯 ρ hρ g n n0 φ φ' gd gd' iφ d d' x Ψ' cc iΨ iP iR sum => ?_⟩
  obtain ⟨P', hP, eP⟩ := exists_cut o x.hP fun i => (𝔯.β i)ᵀ.map (Q.emb s)
  obtain ⟨R', hR, eR⟩ := exists_cut o x.hR fun i => (𝔯.α i).map (Q.emb !s)
  have v := vecOf_complex_eq_vec Q s cc P' R'
  simp only [eP, eR, map_up, map_cut, map_mul, ι_emb] at v
  have mp (σ : k →+* ℂ) (m) : (ρ m).val.map σ = (1 + (𝔯.ν m).map σ).submatrix o o := by rw [hρ, ← submatrix_map]; simp [Matrix.map_add]
  have st {A B : Type} [Fintype B] (C : Matrix A B k) (z) : star (C.map (Q.emb s) *ᵥ z) = C.map (Q.emb !s) *ᵥ star z := by
    ext; simp [mulVec, dotProduct, Ker.emb_not]
  let e : (L ⊕ I ⊕ I → Q2 p) ≃ₜ (J → Q2 p) := ⟨⟨(· ∘ o), (· ∘ o.symm), fun _ => by simp [comp_def], fun _ => by simp [comp_def]⟩, by fun_prop, by fun_prop⟩
  let G : CurvedCycle.Data L (Q.emb s) (n • δ ·) :=
    { toRad := 𝔯, ϕ := fun w => φ (w ∘ o) * x.Ψ (Q.e ∘ w ∘ o), P := rename o x.P, R := rename o x.R, P', R'
      fair := fun T a b => Ker.thetaAdmissible_mul_component Q (((gd T a b).comp (.funCongrLeft k k o)).mono le_rfl (Set.singleton_subset_iff.2 ⟨_, rfl, by
        ext w; refine .trans ?_ mem_co.symm; simp [mem_coordSubspace_iff_coords_eq_zero, mt Set.eq_empty_of_forall_notMem a]⟩)).thetaAdmissible_of_good (Ψ := x.Ψ ∘ e) ⟨x.cc.1.comp_continuous e.continuous, x.cc.2.comp_homeomorph e⟩
      inv := fun d l => by
        have : (l + 𝔯.ν (n • δ d) *ᵥ l) ∘ o = (ρ (n • δ d)).val *ᵥ l ∘ o := by rw [hρ, submatrix_mulVec_equiv, add_mulVec]; simp [comp_assoc]
        rw [this, iφ.inv, iΨ.inv]
      per := fun d l => congrArg₂ (fun (a : ℤ) (b : ℂ) => a * b) (iφ.per d (l ∘ o)) (iΨ.per d (l ∘ o))
      invP := fun m u => by
        rw [eval_rename, eval_rename]
        conv_rhs => rw [← iP m, Ker.eval_linSubst, mulVec_transpose, mp, submatrix_vecMul_equiv, vecMul_add]
        simp [comp_assoc]
      invR := fun m u => by
        rw [eval_rename, eval_rename, star_add, st]
        conv_rhs => rw [← iR m, Ker.eval_linSubst, mp, submatrix_mulVec_equiv, add_mulVec]
        simp [comp_assoc]
      evalP := fun u => by simp only [eP, eval_rename, transpose_map, mulVec_transpose, up, Sum.elim_zero_zero]
      evalR := fun z => by simp only [eR, eval_rename, ← st, up, Sum.elim_zero_zero]; exact congrArg _ ((starRingEnd ℂ).map_det _).symm }
  have fr : ThetaComparison.re o (frac (Q.emb s) G.ϕ G.P G.R) = x.fr Q s φ := by
    ext z u
    have : Function.extend (Q.emb s ∘ ·) G.ϕ 0 (z ∘ o.symm) = Function.extend (Q.emb s ∘ ·) (fun l => φ l * x.Ψ (Q.e ∘ l)) 0 z := by
      by_cases m : ∃ l, Q.emb s ∘ l = z
      · obtain ⟨l, rfl⟩ := m
        rw [comp_assoc, (Q.emb s).injective.comp_left.extend_apply, (Q.emb s).injective.comp_left.extend_apply]; simp [G, comp_assoc]
      · rw [extend_apply' _ _ _ m, extend_apply' _ _ _ fun ⟨l, e⟩ => m ⟨l ∘ o, by rw [← comp_assoc, e]; simp [comp_assoc]⟩]; rfl
    simp only [ThetaComparison.re, LinearMap.coe_mk, AddHom.coe_mk, frac, Ker.Data.fr, this]
    simp only [G, eval_rename, show star (z ∘ o.symm) = star z ∘ o.symm from rfl, comp_assoc, o.symm_comp_self, comp_id]
  have card : Fintype.card J = Fintype.card L + (Fintype.card I + Fintype.card I) := by simpa using Fintype.card_congr o
  have card' : Fintype.card (D ⊕ L) = Fintype.card J := by simp [← Module.finrank_eq_card_basis δ, Module.finrank_pi_fintype, Q.rank]; omega
  have key := cube_theta (φ := φ) h hμ g x card' (fun T => ρ (∑ d with d ∈ T, n • δ d)) (zs o) (fun _ => ρ_stab hρ _) (fun t l ne =>
      good_chain (gd {Classical.arbitrary L} (Set.singleton_ne_empty _) (Set.singleton_ne_univ _))
        (l.imp fun l w => by simp only [mem_coordSubspace_iff_coords_eq_zero]; exact fun ⟨a, b, c⟩ => ⟨fun i h => a i (mt (l ·) h), fun i h => b i fun j m => h j (l m), c⟩)
        fun T m z => gd T (by rintro rfl; exact z (by ext; simp [mem_coordSubspace_iff_coords_eq_zero, _root_.funext_iff, o.forall_congr_left])) (mt Set.eq_univ_iff_forall.1 (ne T m)))
    (fun i => ⟨o.symm (.inl i), by simp [zs]⟩) fun i => ⟨ρ (n • δ i), _root_.funext (iφ.inv i), Ker.Data.ext (by
      simp only [Ker.Data.act, ρ_det hρ, map_one, inv_one, one_smul]
      refine cc_ext Q (x.cc.1.comp_continuous (continuous_const.matrix_mulVec continuous_id)) x.cc.1 fun y => .trans (congrArg x.Ψ ?_) (iΨ.inv i y)
      exact _root_.funext fun j => (Q.e.map_mulVec _ y j).symm) (by simp only [Ker.Data.act, ρ_neg hρ, iP]) (iR _), fun T m => by
        rw [← ρ_add hρ, ← Finset.sum_insert (f := (n • δ ·)) (by simpa)]; congr 2; ext; simp⟩
  refine key.trans ?_
  rw [show cube _ _ = AddMonoidHom.mulLeft ((Equiv.Perm.sign (π.trans o.symm) : ℤ) : ℂ) (G.straight 1) from ?_]
  · rw [main n n0 G, v, CurvedCycle.Data.value, show G.term = _ from _root_.funext sum]
    refine .trans ?_ (congrArg _ (pair_axes h' hμ gd' ⟨Ψ', P', R', cc, hP, hR⟩).symm)
    simp only [Quad.per, card, AddMonoidHom.coe_mulLeft, Units.smul_def, zsmul_eq_mul, Ker.Data.fr, G]
    generalize (2 * Real.pi * Complex.I : ℂ) = c
    obtain ⟨c, rfl⟩ := neg_surjective c
    simp only [neg_neg, map_mul, map_intCast, map_pow, map_neg]; push_cast; ring
  rw [CurvedCycle.Data.straight, map_cube_susp]
  refine cube_susp (fun _ => .rfl) fun t l _ _ => ?_
  obtain ⟨u, rfl⟩ := (Ker.length_ne_card_or_eq_tup (J := J) t).resolve_left (by omega)
  rw [List.map_id, Ker.ofTup_apply_tup, AddMonoidHom.coe_mulLeft, ← ThetaComparison.gauss_re, fr]
  refine congrArg (gauss · _) (_root_.funext fun j => ?_)
  have get : (tup u).getD (Fintype.equivFin _ (π j)) ∅ = u j := by simp [π, tup]
  have sm (T : Finset D) : (𝔯.ν (∑ d ∈ T, n • δ d)).map (Q.emb s) = ∑ d ∈ T, (𝔯.ν (n • δ d)).map (Q.emb s) :=
    map_sum ((Q.emb s).mapMatrix.toAddMonoidHom.comp (.mk' 𝔯.ν ν_add)) _ _
  simp only [get, CurvedCycle.Data.form, fm, submatrix_mul _ _ o o o o.bijective]
  refine congrArg₂ (fun A B : Matrix J J ℂ => Aᵀ * B * A.map star) (x' := submatrix _ o o) ?_ ?_
  · rw [ρ_inv hρ, ← submatrix_map, Matrix.map_sub _ (map_sub _), sm]
    simp [G, Finset.sum_filter, apply_ite Complex.ofReal]
  · rw [submatrix_diagonal_equiv]; congr 1; ext i
    obtain ⟨i | i | i, rfl⟩ := o.symm.surjective i <;> simp [zs, apply_ite Complex.ofReal, -not_exists]

theorem coord : ∃ ε : ℤˣ, ∀ (𝔯 : CurvedCycle.Rad k L I) (ρ : (I → k) → GL J k), (∀ m, (ρ m).val = (1 + 𝔯.ν m).submatrix o o) → ∀ g, ∀ n : ℕ, n ≠ 0 →
    ∀ φ φ', (∀ T, T ≠ ∅ → T ≠ .univ → Good 𝔠 {co k (zs o T)} φ) → Good 𝔠 (Ker.axes k L) φ' → ConstantTermCoordinateData o ρ (n • δ ·) φ →
    ∀ (x : Dat p J) (Ψ' : (L → Q2 p) → ℂ_[p]), IsCc Ψ' → ConstantTermCoordinateData o ρ (n • δ ·) (fun l => x.Ψ (Q.e ∘ l)) →
    (∀ m u, x.P.eval (u ᵥ* (ρ m).val.map (sg Q s)) = x.P.eval u) → (∀ m z, x.R.eval ((ρ m).val.map (sg Q !s) *ᵥ z) = x.R.eval z) →
    (∀ l, HasCosetSum (.closure (.range (n • δ ·))) (fun y => (φ (up o l y) : ℤ) * x.Ψ (Q.e ∘ up o l y)) ((φ' l : ℤ) * Ψ' (Q.e ∘ l))) →
    cy o (fun t => M.pair (κ t φ) (x.vec 𝔈 s)) ρ g (n • δ ·) = (ε : ℤ) * M.pair (κ' (axes k L 1) φ') (vecOf Q s fun l u z => Ψ' (Q.e ∘ l) *
      (x.P.eval (sg Q s ∘ up o u 0) * sg Q s (of fun i => (𝔯.β i)ᵀ *ᵥ u).det * (x.R.eval (sg Q (!s) ∘ up o z 0) * sg Q (!s) (of fun i => 𝔯.α i *ᵥ z).det))) := by
  refine (constantTerm_coordinates_complex o hμ h h' δ).imp fun ε H 𝔯 ρ hρ g n n0 φ φ' gd gd' iφ x Ψ' cc iΨ iP iR sum => ?_
  have fin {X A : Type} [TopologicalSpace X] [Zero A] {f : X → A} (h : IsCc f) : (Set.range f).Finite :=
    letI : TopologicalSpace A := ⊥; haveI : DiscreteTopology A := ⟨rfl⟩; (h.2.isCompact_range h.1.continuous).finite_of_discrete
  obtain ⟨A, _, c, a, -, ea⟩ := exists_coords Q.ι ((fin x.cc).union (fin cc)).toFinset
  obtain ⟨B, _, d, P, b, hP, eP, jP⟩ := exists_homog Q.ι x.P
  obtain ⟨C, _, d', R, b', hR, eR, jR⟩ := exists_homog Q.ι x.R
  have se (s) : Q.ι ∘ Q.emb s = sg Q s := _root_.funext (ι_emb Q s)
  have H (i j l) := H 𝔯 ρ hρ g n n0 φ φ' gd gd' iφ ⟨c i ∘ x.Ψ, P j, R l, ⟨x.cc.1.comp _, x.cc.2.comp_left (map_zero _)⟩, hP j, hR l⟩ (c i ∘ Ψ')
    ⟨cc.1.comp _, cc.2.comp_left (map_zero _)⟩ ⟨fun d l => congrArg (c i) (iΨ.inv d l), fun d l => congrArg (c i) (iΨ.per d l)⟩
    (fun m => jP _ _ fun u => by rw [transpose_map, mulVec_transpose, Matrix.map_map, se, iP]) (fun m => jR _ _ fun u => by rw [Matrix.map_map, se, iR])
    fun l => by simpa only [← zsmul_eq_mul, map_zsmul, Function.comp_apply] using ((sum l).map (c i)).eq rfl
  choose K eK using fun t => Ker.exists_pair (h.witt t φ)
  obtain ⟨K', eK'⟩ := Ker.exists_pair (h'.witt (axes k L 1) φ')
  obtain ⟨Λ, eΛ⟩ : ∃ Λ : M p J →L[ℂ_[p]] ℂ_[p], ∀ v, cy o (fun t => K t v) ρ g (n • δ ·) = Λ v :=
    ⟨_, fun v => (map_cube_susp (ContinuousLinearMap.apply ℂ_[p] ℂ_[p] v) _ (fun t => K (t.map _)) _).symm⟩
  have tri {X : Type} (f : A → X → ℂ_[p]) (g : B → X → ℂ_[p]) (h : C → X → ℂ_[p]) :
      (fun y u z => (∑ i, a i * f i y) * ((∑ j, b j * g j u) * ∑ l, b' l * h l z)) = ∑ l, ∑ j, ∑ i, (a i * b j * b' l) • fun y u z => f i y * (g j u * h l z) := by
    ext; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => Fintype.sum_congr _ _ fun _ => by ring
  have sm {B : Type} [Fintype B] (b f : B → ℂ_[p]) (c) : (∑ j, b j * f j) * c = ∑ j, b j * (f j * c) := by simp only [Finset.sum_mul, mul_assoc]
  have vc {d d'} (y : Ker.Data p J d d') : y.vec Q s = _ := (vecOf_complex_eq_vec Q s y.cc y.P y.R).symm
  simp only [eK, eK', eΛ, vc, Function.comp_apply] at H ⊢
  rw [← vecOf_fn Q]
  unfold Dat.fn
  rw [show Ψ' = _ from _root_.funext fun y => ea (Ψ' y) (by simp), show x.Ψ = _ from _root_.funext fun y => ea (x.Ψ y) (by simp)]
  simp only [show ∀ s (u : J → k), sg Q s ∘ u = Q.ι ∘ Q.emb s ∘ u from fun s u => by rw [← se]; rfl, eP, eR, sm _ _ (sg Q _ _)]
  rw [tri, tri]
  simp only [map_sum, map_smul, H, Finset.mul_sum, mul_smul_comm]

end ArtinAllFields.EF.Op.Tm
