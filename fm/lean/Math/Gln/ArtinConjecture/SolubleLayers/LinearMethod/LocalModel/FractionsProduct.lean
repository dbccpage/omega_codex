import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ActionPolydisc
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Zeros
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.C.Rec.FProd
open Disc L.Loc L.Loc.LocalModelAction
variable {p : ℕ} [Fact p.Prime] {ι κ X Y V V' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [TopologicalSpace V] [TopologicalSpace V'] {D : Disc p ι X} {E : Disc p κ Y} {e : κ ≃ ι} {φ : X → Y}
  {g u w : Y → ℂ_[p]} {f P : κ → Y → ℂ_[p]} {α : M p κ} {v : V → Y} {v' : V' → X} {Ψ : V → ℂ_[p]} {s : V' → V}

theorem exists_fractionHypotheses_pow (h : E.IsRationalFractionData f v Ψ g) (m : κ → ℕ) : ∃ w, E.FractionHypotheses (fun i => f i ^ (m i + 1)) v Ψ (g * w) w :=
  h.rat.imp fun _ k => ⟨h.zeros.pow (by simp), h.smooth, h.compact, k.num, k.mem, fun a ha => k.ne _ ⟨a, ha, rfl⟩⟩

section
variable (h : ∀ x k, E.T (φ x) k = D.T x (e k))
include h

theorem isSys_comp_rename (hP : E.IsSys P) : D.IsSys fun i => P (e.symm i) ∘ φ := by
  obtain ⟨h1, ε, hε, a, A, k⟩ := hP
  exact ⟨fun i => (isMor_of_coordinates_eq h).comp_mem (h1 _), ε, hε, subPole e.symm a, (A.map (· ∘ φ)).submatrix e.symm e.symm,
    k.1, fun i j => (isMor_of_coordinates_eq h).comp_mem (k.2.1 _ _), fun i x => by
      simpa [Matrix.mulVec, dotProduct, pows, h, subPole, ← e.sum_comp] using k.2.2 (e.symm i) (φ x)⟩

theorem comp_mem_ideal_rename (hg : g ∈ E.ideal f) : g ∘ φ ∈ D.ideal fun i => f (e.symm i) ∘ φ :=
  ReciprocityFractions.back (isMor_of_coordinates_eq h) hg fun i => Submodule.subset_span ⟨e i, by simp⟩

theorem rename_mul_inv (hP : E.IsSys P) (hg : g ∈ E.hol) : renameVariables e (E.mul g (E.inv P)) = D.mul (g ∘ φ) (D.inv fun i => P (e.symm i) ∘ φ) := by
  obtain ⟨j, r, hr, k⟩ := hP.exists_rem hP.1 hg fun _ => Div.exists_pow_mul_mem_integers₂ _
  refine smul_right_injective _ (pow_ne_zero j (Div.p_ne (p := p))) ?_
  dsimp only
  rw [← map_smul, ← (Div.dec_inv hP).smul_mul _ hg, Div.inv_congr hP (mem_hol hr) k, renameVariables_mul h hr, renameVariables_inv h hP,
    ← (Div.dec_inv (isSys_comp_rename h hP)).smul_mul _ ((isMor_of_coordinates_eq h).comp_mem hg)]
  exact (Div.inv_congr (isSys_comp_rename h hP) ((isMor_of_coordinates_eq h).comp_mem (mem_hol hr)) (comp_mem_ideal_rename h k :)).symm

theorem isRes_rename (hα : E.IsRes f g α) : D.IsRes (fun i => f (e.symm i) ∘ φ) (g ∘ φ) (renameVariables e α) := by
  obtain ⟨hf, hg, P, u, A, hP, hA, hu, eA, eP, rfl⟩ := hα
  have m := isMor_of_coordinates_eq (R := ⊤) h
  refine ⟨fun i => m.comp_mem (hf _), m.comp_mem hg, _, u ∘ φ, (A.map (· ∘ φ)).submatrix e.symm e.symm, isSys_comp_rename h hP,
    fun i j => m.comp_mem (hA _ _), (comp_mem_ideal_rename h hu :), fun i => funext fun x => ?_, fun i => (comp_mem_ideal_rename h (eP (e.symm i)) :), ?_⟩
  · simpa [Matrix.mulVec, dotProduct, ← e.sum_comp] using congrFun (eA (e.symm i)) (φ x)
  · rw [rename_mul_inv h hP (mul_mem hg (ReciprocityFractions.det_hol hA)), Matrix.det_submatrix_equiv_self, Symb.det_comp, Pi.mul_comp]

theorem isFrac_rename (hs : φ ∘ v' = v ∘ s) (hα : E.IsFrac f v Ψ u w α) :
    D.IsFrac (fun i => f (e.symm i) ∘ φ) v' (Ψ ∘ s) (u ∘ φ) (w ∘ φ) (renameVariables e α) := by
  obtain ⟨b, g, hg, ⟨hb, ⟨S, hS⟩, P, hP, bP⟩, rfl, k, r⟩ := hα
  have m := isMor_of_coordinates_eq (R := ⊤) h
  exact ⟨b ∘ φ, _, m.comp_mem hg, ⟨m.comp_mem hb, ⟨S, (comp_mem_ideal_rename h hS :)⟩, _, isSys_comp_rename h hP, fun i => (comp_mem_ideal_rename h (bP (e.symm i)) :)⟩,
    congrArg (b ∘ ·) hs, (comp_mem_ideal_rename h k :), (isRes_rename h r :)⟩

theorem ratOk_comp_rename (s : V' ≃ₜ V) (hs : φ ∘ v' = v ∘ s) (k : E.IsRationalFractionData f v Ψ g) {f'} (hv : D.IsZeros f' v') : D.IsRationalFractionData f' v' (Ψ ∘ s) (g ∘ φ) :=
  ⟨hv, k.smooth.comp_continuous s.continuous, k.compact.comp_homeomorph s,
    ratOn_mono (by rintro _ ⟨a, ha, rfl⟩; exact ⟨s a, ha, congrFun hs.symm a⟩) ((isMor_of_coordinates_eq h).comp_mem_ratOn k.rat)⟩

theorem dfrac_rename (s : V' ≃ₜ V) (hs : φ ∘ v' = v ∘ s) (k : E.IsRationalFractionData f v Ψ g) {f'} (hv : D.IsZeros f' v') (hf : ∀ k, f' (e k) = f k ∘ φ)
    (P : MvPolynomial κ ℂ_[p]) : D.dfrac f' v' (Ψ ∘ s) (g ∘ φ) (P.rename e) = renameVariables e (E.dfrac f v Ψ g P) := by
  obtain rfl : f' = fun i => f (e.symm i) ∘ φ := by simp [← hf]
  induction P using MvPolynomial.induction_on' with
  | add P Q a b => simp only [map_add, a, b]
  | monomial m c =>
    obtain ⟨w, o⟩ := exists_fractionHypotheses_pow k m
    have k' := ratOk_comp_rename h s hs k hv
    have o' : D.FractionHypotheses (fun i => (f (e.symm i) ∘ φ) ^ (m (e.symm i) + 1)) v' (Ψ ∘ s) ((g * w) ∘ φ) (w ∘ φ) :=
      ⟨hv.pow (by simp), k'.smooth, k'.compact, (isMor_of_coordinates_eq h).comp_mem o.num, (isMor_of_coordinates_eq h).comp_mem o.den,
        fun a ha => (congrArg w (congrFun hs a)).trans_ne (o.ne _ ha)⟩
    simp only [MvPolynomial.rename_monomial, dfrac_monomial, Finsupp.mapDomain_equiv_apply, map_smul]
    rw [o.rationalFractionSymbol_eq (by simp), o'.rationalFractionSymbol_eq (by simp), o'.frac_eq (isFrac_rename h hs o.isFrac :), ← e.prod_comp]
    simp

end

variable {f' : ι → X → ℂ_[p]} {Ψ' : V' → ℂ_[p]} {g' : X → ℂ_[p]}

theorem isRationalFractionData_prod (h : E.IsRationalFractionData f v Ψ g) (h' : D.IsRationalFractionData f' v' Ψ' g') : (E.prod D).IsRationalFractionData (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd))
    (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2) (g ∘ Prod.fst * g' ∘ Prod.snd) :=
  ⟨h.zeros.prod h'.zeros, (h.smooth.comp_continuous continuous_fst).mul (h'.smooth.comp_continuous continuous_snd),
    .intro' (IsCompact.prod h.compact h'.compact) (isClosed_closure.prod isClosed_closure) fun a => not_imp_comm.1 fun k =>
      ⟨subset_tsupport _ (left_ne_zero_of_mul k), subset_tsupport _ (right_ne_zero_of_mul k)⟩,
    mul_mem (ratOn_mono (by rintro _ ⟨a, k, rfl⟩; exact ⟨a.1, left_ne_zero_of_mul k, rfl⟩) (isMor_fst.comp_mem_ratOn h.rat))
      (ratOn_mono (by rintro _ ⟨a, k, rfl⟩; exact ⟨a.2, right_ne_zero_of_mul k, rfl⟩) (isMor_snd.comp_mem_ratOn h'.rat))⟩

theorem prod_dfrac (h : E.IsRationalFractionData f v Ψ g) (h' : D.IsRationalFractionData f' v' Ψ' g') (P : MvPolynomial κ ℂ_[p]) (Q : MvPolynomial ι ℂ_[p]) :
    (E.prod D).dfrac (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2)
      (g ∘ Prod.fst * g' ∘ Prod.snd) (P.rename Sum.inl * Q.rename Sum.inr) = (E.dfrac f v Ψ g P).tmul (D.dfrac f' v' Ψ' g' Q) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q a b => ext; simp [add_mul, a, b, M.tmul_apply]
  | monomial m c =>
  induction Q using MvPolynomial.induction_on' with
  | add P Q a b => ext; simp [mul_add, a, b, M.tmul_apply]
  | monomial m' c' =>
    obtain ⟨w, o⟩ := exists_fractionHypotheses_pow h m
    obtain ⟨w', o'⟩ := exists_fractionHypotheses_pow h' m'
    have k := isRationalFractionData_prod h h'
    have mem {u u'} (a : u ∈ E.hol) (b : u' ∈ D.hol) : (fun x : Y × X => u x.1 * u' x.2) ∈ (E.prod D).hol :=
      (mul_mem (isMor_fst.comp_mem a) (isMor_snd.comp_mem b) :)
    have O := FractionHypotheses.mk (o.zeros.prod o'.zeros) k.smooth k.compact (mem o.num o'.num) (mem o.den o'.den) fun a ha =>
      mul_ne_zero (o.ne _ (left_ne_zero_of_mul ha)) (o'.ne _ (right_ne_zero_of_mul ha))
    have e1 : ⇑(m.mapDomain Sum.inl + m'.mapDomain Sum.inr : κ ⊕ ι →₀ ℕ) = Sum.elim m m' := by rw [← Finsupp.sumElim_eq_add]; rfl
    have e2 : (fun i => Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd) i ^ (Sum.elim m m' i + 1)) =
        Sum.elim (fun i => (f i ^ (m i + 1)) ∘ Prod.fst) fun i => (f' i ^ (m' i + 1)) ∘ Prod.snd := by ext (i | i) <;> rfl
    simp only [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, dfrac_monomial, e1]
    rw [e2, O.rationalFractionSymbol_eq fun x _ => by simp; ring, o.frac_prod o', o.rationalFractionSymbol_eq (by simp), o'.rationalFractionSymbol_eq (by simp)]
    ext; simp [M.tmul_apply]; ring

end ArtinSoluble.C.Rec.FProd
