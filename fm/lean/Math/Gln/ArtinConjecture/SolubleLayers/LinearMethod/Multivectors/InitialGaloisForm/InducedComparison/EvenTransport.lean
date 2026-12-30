import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.Determinant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.CommutatorForms
open Filter
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
open Chars Blk
variable {p : ℕ} [Fact p.Prime] {C G α : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]

theorem holOn_mul {X} {f g : Chars G C → C} (h : HolOn X f) (k : HolOn X g) : HolOn X fun χ => f χ * g χ := fun U hU χ m => by
  obtain ⟨_, _, a, b, c, e⟩ := h U hU χ m
  obtain ⟨_, _, a', b', c', e'⟩ := k U hU χ m
  exact ⟨_, _, a.mul hU a', b.mul hU b', mul_ne_zero c c', fun ψ m => (mul_mul_mul_comm ..).trans (congrArg₂ (· * ·) (e ψ m) (e' ψ m))⟩

theorem holOn_prod [Fintype α] {P : α → Chars G C → Prop} {f : α → Chars G C → C} (h : ∀ i, HolOn {χ | P i χ} (f i)) :
    HolOn {χ | ∀ i, P i χ} fun χ => ∏ i, f i χ := by
  rw [← Finset.prod_fn]
  refine Finset.prod_induction f _ (fun _ _ => holOn_mul) ((Hol.const 1).holOn _) fun i _ U hU χ m => ?_
  obtain ⟨_, _, a, b, c, e⟩ := h i U hU χ ⟨m.1 i, m.2⟩
  exact ⟨_, _, a, b, c, fun ψ m => e ψ ⟨m.1 i, m.2⟩⟩

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] {K K' : PField p} [FiniteDimensional ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K'] {s : Weil p} {δ : Kˣ →ₜ* Cˣ} {δ' : K'ˣ →ₜ* Cˣ}

variable (s K K') in
def Onto : Prop := ∀ t, (gal s)⁻¹ * t * gal s ∈ K.fixingSubgroup ↔ t ∈ K'.fixingSubgroup

namespace Onto
variable (h : Onto K K' s)
include h

def hom : K'.fixingSubgroup →ₜ* K.fixingSubgroup :=
  ⟨.mk' (fun t => ⟨_, (h t).2 t.2⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), .subtype_mk (by fun_prop) _⟩

theorem half_eq : half K' = half K := by
  rw [half, half, IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.finrank_eq_fixingSubgroup_index,
    ← K.fixingSubgroup.index_comap_of_surjective (f := (MulAut.conj (gal s)⁻¹).toMonoidHom) (MulEquiv.surjective _)]
  congr 2; ext t; exact (h t).symm

theorem off (k : Conj s (ofChar δ) (ofChar δ')) (o : Off δ') : Off δ := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[ℚ_[p]] K', ∀ x : K, gal s x = j x := ⟨((gal s).toAlgHom.comp K.val).codRestrict K'.toSubalgebra fun x =>
    (InfiniteGalois.fixedField_fixingSubgroup K').le fun t => (gal s).symm_apply_eq.1 ((h t).2 t.2 x), fun _ => rfl⟩
  have key {κ κ'} (a : Avoids δ' κ') (e : ∀ w, κ (recip ⟨_, conj_mem hj w⟩) = κ' (recip w)) : Avoids δ κ :=
    top_unique (a.ge.trans (Ideal.span_mono (Set.range_subset_iff.2 (recip_surjective.forall.2 fun w =>
      ⟨recip ⟨_, conj_mem hj w⟩, congrArg₂ (· - algebraMap (PadicAlgCl p) C ·) (congrFun₂ (k.eq w) () ()) (e w)⟩))))
  have mo (m : Emb p K → ℤ) (w) : Blk.mono m (recip ⟨_, conj_mem hj w⟩) = Blk.mono (fun τ => m (τ.comp j)) (recip w) := by
    rw [Blk.mono, Blk.mono, ← Finset.prod_fiberwise _ fun τ : Emb p K' => τ.comp j]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Pull.emb_recip hj, ← Finset.prod_zpow]
    exact Finset.prod_congr (by congr) fun τ m => by rw [(Finset.mem_filter.1 m).2]
  refine ⟨fun m a => key (o.1 _ fun _ => a _) (mo m), fun m a => key (o.2 _ fun _ => a _) fun w => congrArg₂ (· * ·) (mo m w) ?_⟩
  let _ := j.toAlgebra
  have : IsScalarTower ℚ_[p] K K' := .of_algHom j
  rw [recip_conj hj, absK, absK, ← Algebra.norm_norm (R := ℚ_[p]) (S := K) (a := (recip w).1)]; rfl

variable {r : K.fixingSubgroup →ₜ* Cˣ} (e : δ = onUnits r) (e' : δ' = onUnits (r.comp h.hom))
include e e'

theorem conj : Conj s (ofChar δ) (ofChar δ') :=
  ⟨fun w => (h _).2 w.2, fun w => by ext; simp only [ofChar_apply, e, e', onUnits_recip]; rfl⟩

open CharacterCase DL in
theorem cl_eq {z} (hz : Coc r z) (a b : C) :
    CharacterCase.cl δ' (fun t => a * z (h.hom t) + (r (h.hom t) * b - b)) = a • (h.conj e e').pull (CharacterCase.cl δ z) := by
  have c := (mem_cocycles_rep_iff (χ := r.comp h.hom) (z := fun t => z (h.hom t))).2 ⟨hz.1.comp h.hom.continuous, fun _ _ => by simp [hz.2]⟩
  have d := (mem_cocycles_rep_iff (χ := r.comp h.hom) (z := fun t => r (h.hom t) * b - b)).2 ⟨by fun_prop, fun _ _ => by simp; ring⟩
  refine (ofGal_add (rep_eq e') (Submodule.smul_mem _ a c) d).trans ?_
  rw [(ofGal_eq_zero (rep_eq e') d).2 ⟨fun _ => b, fun _ => by ext; simp⟩, add_zero, ofGal_smul (rep_eq e') c]
  refine congrArg _ (.trans (congrArg (cls _) (funext₂ fun w _ => ?_)) (Conj.pull_cls _ (gal_mem (rep_eq e) (mem_cocycles_rep_iff.2 hz))).symm)
  exact (smul_algebraMap s _).symm
end Onto

variable [HasQuad K] [HasQuad K'] {F : Frame K} {F' : Frame K'} (hp : p ≠ 2) (B : Bd F) (B' : Bd F') {φ : Kˣ →ₜ* G} {φ' : K'ˣ →ₜ* G}

theorem exists_list {n} (h : n = half K) : ∃ (e : Fin n × Bool ≃ Emb p K) (ε : ∀ t, Fin n ≃ cmType K t),
    ∀ i t, side (e (i, t)) = t ∧ (ε t i).1 = e (i, t) ∧ enum K t (i.cast h) = e (i, t) := by
  subst h
  obtain ⟨a, b⟩ := enum_bijective K
  refine ⟨(Equiv.prodComm _ _).trans (.ofBijective _ a), fun t => .ofBijective (fun i => ⟨enum K t i, by simp [cmType, b]⟩)
    ⟨fun i j e => congrArg Prod.snd (@a.1 (t, i) (t, j) (congrArg Subtype.val e)), fun ⟨σ, m⟩ => ?_⟩, fun i t => ⟨b t i, rfl, rfl⟩⟩
  obtain ⟨⟨u, i⟩, rfl⟩ := a.2 σ
  obtain rfl := (b u i).symm.trans (Finset.mem_filter.1 m).2
  exact ⟨i, rfl⟩

include hp

theorem exists_unit (ε : Emb p K' ≃ Emb p K) (f : ∀ χ : Chars G C, H (twist δ φ χ) →ₗ[C] H (twist δ' φ' χ)) (inj : ∀ χ, Function.Injective (f χ))
    (off : ∀ χ : Chars G C, Off (twist δ' φ' χ) → Off (twist δ φ χ))
    (sec : ∀ U (x : ∀ χ, H (twist δ φ χ)), Affinoid U → IsSec (monomials G C) U x → IsSec (monomials G C) U fun χ => f χ (x χ)) :
    ∃ d : Chars G C → C, HolOn {χ | Off (twist δ' φ' χ)} d ∧ ∀ χ, Off (twist δ' φ' χ) →
      d χ ≠ 0 ∧ ∀ x : Emb p K → _, B.vol _ x = d χ * B'.vol _ fun σ => f χ (x (ε σ)) := by
  classical
  have : Nonempty (Emb p K') := ⟨K'.val⟩
  have ne (χ) (o : Off (twist δ' φ' χ)) (b : Module.Basis (Emb p K) C _) : B'.vol _ (fun σ => f χ (b (ε σ))) ≠ 0 := by
    have := vol_basis B' o (basisOfLinearIndependentOfCardEqFinrank
      ((b.linearIndependent.comp ε ε.injective).map' (f χ) (LinearMap.ker_eq_bot.2 (inj χ))) (BlockBundleRank.finrank_off hp o).symm)
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this
  have (χ) (o : Off (twist δ' φ' χ)) : ∃ d : C, d ≠ 0 ∧ ∀ x : Emb p K → _, B.vol _ x = d * B'.vol _ fun σ => f χ (x (ε σ)) := by
    obtain ⟨b⟩ := (off χ o).nonempty_basis hp
    let w := ((B'.vol _).compLinearMap (f χ)).domDomCongr ε
    have n : w b ≠ 0 := ne χ o b
    have e (w : _ [⋀^Emb p K]→ₗ[C] C) (x) : w x = w b * b.det x := congr($(w.eq_smul_basis_det b) x)
    refine ⟨B.vol _ b / w b, div_ne_zero (vol_basis B (off χ o) b) n, fun x => show _ = _ * w x from ?_⟩
    rw [e w x, e _ x, ← mul_assoc, div_mul_cancel₀ _ n]
  choose! d hd using this
  refine ⟨d, fun U hU χ ⟨o, m⟩ => ?_, hd⟩
  obtain ⟨b⟩ := (off χ o).nonempty_basis hp
  choose x hx e using fun σ => (isFam_twist hU δ φ).exists_sec hp m (off χ o).2 (b σ)
  obtain ⟨h, h1, h2, h3⟩ := (reg_vol hp B hU m (off χ o)).2 x hx
  obtain ⟨g, g1, g2, g3⟩ := (reg_vol hp B' hU m o).2 _ fun σ => sec U _ hU (hx (ε σ))
  refine ⟨_, _, g1.mul hU h3, h1.mul hU g3, mul_ne_zero h2 (mul_ne_zero g2 ?_), fun ψ m => ?_⟩
  · simpa only [e] using ne χ o b
  · simp only [(hd ψ m.1).2]; ring

theorem Onto.exists_matrix (h : Onto K K' s) (even : Even (deg s)) (k : ∀ χ : Chars G C, Conj s (ofChar (twist δ φ χ)) (ofChar (twist δ' φ' χ)))
    {a : Chars G C → C} (ha : Hol a) (ne : ∀ χ, a χ ≠ 0) :
    ∃ (ε : ∀ t, Fin (half K') ≃ cmType K t) (d : Chars G C → C) (n : ℕ), HolOn {χ | Off (twist δ' φ' χ)} d ∧ ∀ χ, Off (twist δ' φ' χ) → d χ ≠ 0 ∧
      (Near n (twist δ φ χ) → ∃ Q : Emb p K' → Fin (half K') → C, d χ * ∏ t, (Matrix.of fun i => Q (enum K' t i)).det = 1 ∧
        ∀ c : Emb p K → C, a χ • (k χ).pull (∑ σ, c σ • B.h _ σ) = ∑ σ, (∑ i, Q σ i * c (ε (side σ) i)) • B'.h _ σ) := by
  classical
  obtain ⟨e, ε, he⟩ := exists_list h.half_eq
  obtain ⟨e', _, he'⟩ := exists_list (K := K') rfl
  simp only [Fin.cast_eq_self] at he'
  obtain ⟨d, hol, hd⟩ := exists_unit hp B B' (e'.symm.trans e) (fun χ => a χ • (k χ).pull) (fun χ => (smul_right_injective _ (ne χ)).comp (k χ).pull_injective)
    (fun χ => h.off (k χ)) fun U x hU hx => (hx.pull k).smul (ha U hU).unif
  obtain ⟨n, hn⟩ := B.toBd₀.pull_h hp B'.toBd₀ s
  refine ⟨ε, d, max n B.c, hol, fun χ o => ⟨(hd χ o).1, fun near => ?_⟩⟩
  obtain ⟨near', mem⟩ := hn C _ _ (k χ) (near.mono (le_max_left ..))
  obtain ⟨b, hb⟩ := B'.basis near'
  have ev : (deg s).bodd = false := by obtain ⟨m, e⟩ := even; simp [e]
  obtain ⟨P, hP⟩ : ∃ P : _ → _ → C, ∀ σ τ, b.repr (a χ • (k χ).pull (B.h _ τ)) σ = P σ τ := ⟨_, fun _ _ => rfl⟩
  have zero (σ i t) (ne : side σ ≠ t) : P σ (e (i, t)) = 0 := by
    have := Submodule.smul_mem _ (a χ) (mem (e (i, t)))
    rw [← hb, b.mem_span_image] at this
    exact (hP _ _).symm.trans (Finsupp.notMem_support_iff.1 fun m => ne (by simpa [cmType, ev, he] using this m))
  refine ⟨fun σ i => P σ (e (i, side σ)), ?_, fun c => ?_⟩
  · rw [← B.vol_h (near.mono (le_max_right ..)), (hd χ o).2, (B'.vol _).eq_smul_basis_det b, hb, B'.vol_h near', one_smul, b.det_apply,
      ← Matrix.det_submatrix_equiv_self e', ← Matrix.det_blockDiagonal]
    congr 2; ext ⟨i, t⟩ ⟨j, u⟩
    refine .trans ?_ (hP _ _).symm
    by_cases q : t = u
    · simp [q, he']
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ q, zero _ _ _ ((he' i t).1.trans_ne q)]
  · refine (b.sum_repr _).symm.trans (Finset.sum_congr rfl fun σ _ => congrArg₂ _ ?_ (congrFun hb σ))
    trans ∑ τ, P σ τ * c τ
    · simp [← hP, Finset.mul_sum, mul_assoc, mul_comm (c _)]
    rw [← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_eq_single (side σ) fun t n => by simp [zero _ _ _ n.symm]]
    simp only [he]

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
