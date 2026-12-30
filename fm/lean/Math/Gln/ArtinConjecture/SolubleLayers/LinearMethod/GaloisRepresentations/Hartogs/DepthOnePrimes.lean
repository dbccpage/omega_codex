import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.CommutativeAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Hartogs.LargeModuli
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.WideTori
noncomputable section
namespace ArtinSoluble.L.Rep.HartogsAlgebra
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ A R A' R' : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [CommRing A] [CA.IsCNL A] [Algebra A R] [CommRing A'] [CA.IsCNL A'] [Algebra A' R'] {S : Lev D.K}

def Transc (x : 𝔸 D.B Λ S →+* R) (g : D.GK) : Prop := ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S g P))

structure Ample (x : 𝔸 D.B Λ S →+* R) : Prop where
  dec : ∀ w ∈ S.S \ pPlaces p, ∃ g : D.GK, ↑g ∈ w.D ∧ Transc x g
  ram : ∃ v ∈ S.S \ D.pR, ∃ g : D.GK, ↑g ∈ v.I ∧ Transc x g

theorem map_at (x : 𝔸 D.B Λ S →+* R) (g P) : x (at' D.B S g P) = (P.map (x.comp (algebraMap Λ _))).eval (chi x g : R) :=
  (hom_eval₂ _ _ _ _).trans (eval_map _ _).symm

theorem exists_transc (x : 𝔸 D.B Λ S →+* R) {w} (hw : w ∈ pPlaces p) : ∃ g : D.GK, ↑g ∈ w.D ∧ Transc x g := by
  obtain ⟨g, i, m, ne⟩ := D.B.exists_ell_ne D.K hw
  refine ⟨⟨g, m⟩, w.I_le_D i, fun P o => .map _ (not_not.1 fun n => ne ?_)⟩
  obtain ⟨𝔫, mx, h⟩ := exists_max_ideal_of_mem_nonunits n
  have le : (S.edge D.B).𝕀 Λ ≤ 𝔫 := (IsAdicComplete.le_jacobson_bot _).trans (sInf_le ⟨bot_le, mx⟩)
  have := (Fix.AA.fix_D 𝔫 le (g := toTorus _ _ ⟨g, m⟩) (Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨⟨g, m⟩, i, rfl⟩))).1 (Fix.AA.fix_poly 𝔫 le o h)
  rwa [Base.edge_ℓ, Base.HasEll.ellOn_apply] at this

variable (A) in
structure At (ρ : Det D.GK (ZMod p) Λ) (γ : D.GK) (b : Bool) (x : 𝔸 D.B Λ S →+* R) (r W : MatRep D.GK (ZMod p) R) (l : ZMod p → R) : Prop where
  good : D.IsGoodModulus S.S
  tame : Tame D.K S.S
  base : ∃ j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A, IsLocalHom j ∧ ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a)
  map_eq : ρ.map (x.comp (algebraMap Λ _)) = .of r
  irr : (Det.of r).Irreducible
  rep : r.IsRep A D.pR
  tw_eq : W = tw x b r
  repW : W.IsRep A S.S
  through : chi x γ = 1
  branch : D.branch Λ b γ = 1
  simple : IsUnit (x (algebraMap Λ _ ((ρ.poly γ).derivative.eval 1)))
  line : IsLineMat 1 (r γ) l 0 0

theorem map_branch (f : R →+* R') (b) (g : D.GK) : f (D.branch R b g) = D.branch R' b g := by cases b <;> simp

variable {ρ : Det D.GK (ZMod p) Λ} {γ : D.GK} {b : Bool} {x : 𝔸 D.B Λ S →+* R} {r W : MatRep D.GK (ZMod p) R} {l : ZMod p → R}

namespace At
variable (h : At A ρ γ b x r W l)
include h

theorem apply (g) : W g = ((D.branch R b g : R) * chi x g) • r g := h.tw_eq ▸ rfl

theorem map (j : A →+* A') [IsLocalHom j] (f : R →+* R') (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) :
    At A' ρ γ b (f.comp x) (r.map f) (W.map f) (f ∘ l) := by
  have k {r : MatRep D.GK (ZMod p) R} {S} (h : r.IsRep A S) : (r.map f).IsRep A' S := by
    algebraize [j, f, (algebraMap A' R').comp j]
    have : IsScalarTower A R R' := .of_algebraMap_eq fun a => (hf a).symm
    have : IsLocalHom (algebraMap A A') := ‹IsLocalHom j›
    exact (h.base R').extend A'
  obtain ⟨i, _, hi⟩ := h.base
  refine ⟨h.good, h.tame, ⟨j.comp i, inferInstance, fun a => (congrArg f (hi a)).trans (hf _)⟩, ?_, ?_, k h.rep, ?_, k h.repW,
    (congrArg (Units.map f.toMonoidHom) h.through).trans (map_one _), h.branch, h.simple.map f, by simpa using h.line.map f⟩
  · rw [RingHom.comp_assoc, ← Det.map_map, h.map_eq]; exact Det.map_of ..
  · have := h.irr.map f
    rwa [Det.map_of] at this
  · ext g i j
    change f (W g i j) = D.branch R' b g * f (chi x g) * f (r g i j)
    rw [h.apply, ← map_branch f, ← map_mul, ← map_mul]; rfl

variable [IsLocalRing R]

theorem inv {w : Place p} (t : ∃ g : D.GK, ↑g ∈ w.D ∧ Transc x g) :
    localInv (W.base (ResidueField R)).lin w = ⊥ ∧ localInv ((W.base (ResidueField R)).tate A).lin w = ⊥ := by
  obtain ⟨g, gD, t⟩ := t
  obtain ⟨j, _, hj⟩ := h.base
  let _ := (j.comp (algebraMap Λ _)).toAlgebra
  let _ := (x.comp (algebraMap Λ _)).toAlgebra
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun a => (congrArg x (IsScalarTower.algebraMap_apply _ _ _ a)).trans (hj _)
  have : IsLocalHom (algebraMap Λ A) := RingHom.isLocalHom_comp j _
  have k (c : Λ) : (1 - algebraMap Λ (ResidueField R) c • W.base (ResidueField R) g).det ≠ 0 := by
    have := ((t ((ρ.poly g).comp (C (c * D.branch Λ b g) * X)) (by simpa [coeff_zero_eq_eval_zero] using ρ.coeff_zero g)).map (residue R)).ne_zero
    rw [map_at, map_comp, ← Det.map_poly, h.map_eq, Det.of_poly, eval_comp, Amitsur.eval_charpolyRev, Polynomial.map_mul, map_C, map_X, eval_C_mul, eval_X,
      map_mul, map_branch, mul_assoc, mul_smul, ← h.apply, RingHom.map_det, map_sub, map_one] at this
    exact this
  constructor <;> refine eq_bot_iff.2 fun y hy => ?_
  · refine Matrix.eq_zero_of_mulVec_eq_zero (k 1) ?_
    rw [map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact (hy g gD).symm
  · refine Matrix.eq_zero_of_vecMul_eq_zero (k (epsChar D.K.toSubgroup Λ Λ g⁻¹)) ?_
    have := hy g⁻¹ (inv_mem gD)
    rw [MatRep.lin_apply, MatRep.tate_apply, inv_inv, epsChar_extend (PComplete.mem_maximalIdeal p Λ), ← map_epsChar (Algebra.ofId Λ _), ← Matrix.transpose_smul,
      Matrix.mulVec_transpose] at this
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero]
    exact this.symm

theorem hasNoResidualInvariants_of_representedAt : HasNoResidualInvariantsAboveP (K := D.K) A W := fun _ m => h.inv (exists_transc x m)

theorem sound (a : Ample x) : Sound x γ b A r l := by
  obtain ⟨v, hv, g, gI, t⟩ := a.ram
  obtain rfl := h.tw_eq
  refine ⟨h.good, h.base, h.rep, ⟨h.tame.1, h.tame.2, h.tame.3, h.tame.4, h.repW.base _, ?_,
    fun w m => h.inv ((em _).elim (exists_transc x) fun n => a.dec w ⟨m, n⟩)⟩, ⟨v, hv, g, gI, fun n hn => ?_⟩, h.through, h.branch, h.line⟩
  · have := h.irr.map (residue R)
    rw [Det.map_of] at this
    rw [eq_top_iff, ← this.span_eq_top, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact (Submodule.smul_mem_iff _ ((D.branch R b g * chi x g).isUnit.map (residue R)).ne_zero).1 (Submodule.subset_span ⟨g, rfl⟩)
  · have := (t (1 - X ^ n) (by simp [hn.ne])).neg
    rw [map_at] at this
    simpa using this
end At

theorem transc_or {C : Type} [CommRing C] [Nontrivial C] [IsLocalRing R] {y : 𝔸 D.B Λ S →+* C} {f : C →+* R} (sh : Shallow ((maximalIdeal R).comap f))
    (reg : ∀ a b, Reg (.span {Iwasawa.of Λ (toTorus D.K.toSubgroup S.S γ) - 1}) a b →
      ∀ t, y (algebraMap _ _ a) ∣ y (algebraMap _ _ b) * t → y (algebraMap _ _ a) ∣ t)
    {c : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]} (c0 : c (toCl _ _ γ) ≠ 1)
    (g g' : D.GK) (a b : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]) (a1 : a (toCl _ _ γ) = 1) (a2 : a (toCl _ _ g) ≠ 1)
    (b1 : b (toCl _ _ γ) = 1) (b2 : b (toCl _ _ g) = 1) (b3 : b (toCl _ _ g') ≠ 1) : Transc (f.comp y) g ∨ Transc (f.comp y) g' := by
  unfold Transc
  by_contra! ⟨⟨P, o, m⟩, P', o', m'⟩
  rw [← Torus.lift_toTorus] at a1 a2 b1 b2 b3 c0
  obtain ⟨r0, r1⟩ := reg_of_chars _ _ a1 a2 b1 b2 b3 (fun h => not_isOfFinOrder_of_isMulTorsionFree c0 ((Torus.lift c).toMonoidHom.isOfFinOrder h)) o o'
  replace r0 := reg _ _ r0 1
  replace r1 := reg _ _ r1
  have e (g P) : algebraMap _ (𝔸 D.B Λ S) (aeval (Iwasawa.of Λ (toTorus D.K.toSubgroup S.S g)) P) = at' D.B S g P := (aeval_algebraMap_apply ..).symm
  rw [e, e] at r1
  rw [e, sh (y _) m (y _) m' r1, RingHom.map_zero, y.map_zero] at r0
  simp at r0

theorem ample_of_reg (hS : Roomy S γ) {C : Type} [CommRing C] [Nontrivial C] [IsLocalRing R] {y : 𝔸 D.B Λ S →+* C} {f : C →+* R}
    (sh : Shallow ((maximalIdeal R).comap f)) (reg : ∀ a b, Reg (.span {Iwasawa.of Λ (toTorus D.K.toSubgroup S.S γ) - 1}) a b →
      ∀ t, y (algebraMap _ _ a) ∣ y (algebraMap _ _ b) * t → y (algebraMap _ _ a) ∣ t) : Ample (f.comp y) := by
  obtain ⟨v, hv, v', hv', τ, hτ, τ', hτ', t⟩ := hS.two
  choose a ap a1 a0 using t
  have ne (i) : a i (cl _ _ (![γ.1, τ, τ'] i)) ≠ 1 := (a1 i).trans_ne (by simp)
  have key := transc_or sh reg (c := a 0) (by simpa using ne 0)
  refine ⟨fun w m => ?_, ?_⟩
  · obtain ⟨g, a, h⟩ := hS.dec w m
    exact (key (g 0) (g 1) (a 0) (a 1) (h 0).2.1 (by simp [h]) (h 1).2.1 (by simp [h]) (by simp [h])).elim (⟨_, (h 0).1, ·⟩) (⟨_, (h 1).1, ·⟩)
  have m (i) : ![γ.1, τ, τ'] i ∈ D.K.toSubgroup := not_not.1 fun n => ne i (by rw [cl, dif_neg n, map_one])
  simp only [← cl_coe] at key
  exact (key ⟨_, m 1⟩ ⟨_, m 2⟩ (a 1) (a 2) (a0 1 0 (by decide)) (ne 1) (a0 2 0 (by decide)) (a0 2 1 (by decide)) (ne 2)).elim
    (⟨v, hv, ⟨_, m 1⟩, hτ, ·⟩) (⟨v', hv', ⟨_, m 2⟩, hτ', ·⟩)

theorem exists_stalk [IsDomain Λ] [IsLocalRing R] (hS : Roomy S γ) (hx : chi x γ = 1) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (_ : IsDomain C) (y : 𝔸 D.B Λ S →+* C) (f : C →+* R), IsLocalHom f ∧
      x = f.comp y ∧ chi y γ = 1 ∧ ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] (f : C →+* R'), Shallow ((maximalIdeal R').comap f) → Ample (f.comp y) := by
  obtain ⟨v, -, v', -, τ, -, τ', -, t⟩ := hS.two
  obtain ⟨a, ap, a1, -⟩ := t 0
  have e : (Ideal.span {Iwasawa.of Λ (toTorus D.K.toSubgroup S.S γ) - 1}).map (algebraMap _ (𝔸 D.B Λ S)) = .span {(univ D.B Λ S γ).1 - 1} := by
    rw [Ideal.map_span, Set.image_singleton, map_sub, map_one]; rfl
  have pr := (AreTame.isPrime (Λ := Λ) (S := S) (g := fun _ : Unit => γ) fun _ => ⟨a, ap, a1, by simp⟩).1
  rw [thru, Set.range_const, Set.image_singleton, ← e] at pr
  have k {C : Type} [CommRing C] (y : 𝔸 D.B Λ S →+* C) : .span {(univ D.B Λ S γ).1 - 1} ≤ RingHom.ker y ↔ chi y γ = 1 := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.sub_mem_ker_iff, map_one, Units.ext_iff]; rfl
  obtain ⟨C, _, i1, i2, i3, y, f, lf, ef, ky, reg⟩ := exists_local _ pr x (e.trans_le ((k x).2 hx))
  exact ⟨C, _, i1, i2, i3, y, f, lf, ef, (k y).1 (e.ge.trans ky), fun R' _ _ f sh => ample_of_reg hS sh reg⟩

end ArtinSoluble.L.Rep.HartogsAlgebra
