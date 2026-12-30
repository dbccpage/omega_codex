import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.ContinuityAndLevel
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.PrincipalRing
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.L.Cut
open Polynomial IsLocalRing Iwasawa Function
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {Y : R.Family D} {T T' : Type} [CommRing T] [IsLocalRing T] [CommRing T'] [IsLocalRing T']

def Block (P : T[X]) (n : ℕ) (Q : ℤ[X]) : Prop := P.coeff 0 = 1 ∧ P.natDegree ≤ n ∧ P.map (residue T) = Q.map (Int.castRingHom _) ^ n

theorem Block.map {P : T[X]} {n Q} (h : Block P n Q) (f : T →+* T') [IsLocalHom f] : Block (P.map f) n Q := by
  refine ⟨by simp [h.1], natDegree_map_le.trans h.2.1, ?_⟩
  rw [Polynomial.map_map, ← ResidueField.map_comp_residue, ← Polynomial.map_map, h.2.2, Polynomial.map_pow, Polynomial.map_map,
    RingHom.eq_intCast' (RingHom.comp _ _)]

variable (Y) in
structure SliceHeckeHypotheses : Prop extends R.Hecke Y where
  poly : ∀ w ∉ D.pR, (Y.H w).coeff 0 = 1 ∧ (Y.H w).natDegree ≤ p ∧ (Y.H w).reflect p = C ((Y.H w).coeff p) * Y.H (D.c • w)
  blocks : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → Block (Y.Hplus q) (p / 2 + 1) (1 - X) ∧ Block (Y.Hminus q) (p / 2) (1 + X)
  pro_p : ∀ j, ∀ g ∈ D.kF, D.act g j = j → (Y.ψ j g).1 - 1 ∈ maximalIdeal Y.O

variable (Y) in
structure Maps (A : R.SliceRing p D.d) (n : ℕ) where
  f : Y.𝕋W →+* A.Λ
  f_local : IsLocalHom f
  δ : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → f (algebraMap _ _ (Y.δ q)) ^ p ^ n = 1
  a : Iwasawa Y.O D.W →+* A.Λbar
  a_local : IsLocalHom a
  a_axis : ∀ t, Ideal.Quotient.mk A.𝔓 (f (algebraMap Y.𝕋 Y.𝕋W t)) = a (Y.axis t)
  a_of : ∀ w, a (Iwasawa.of Y.O w) = A.axis₀ (D.θ₀ w)
  a_O : ∀ o ∈ maximalIdeal Y.O, a (algebraMap _ _ o) = 0

theorem exists_diag {A : R.SliceRing p D.d} (a : Iwasawa Y.O D.W →+* A.Λbar) (h : ∀ w, a (Iwasawa.of Y.O w) = A.axis₀ (D.θ₀ w))
    (k : ∀ j, ∀ g ∈ D.kF, D.act g j = j → a (algebraMap Y.O _ (Y.ψ j g)) = 1) :
    ∃ d : ZMod p → A.Λbar, (∀ j, IsUnit (d j)) ∧ ∀ g i j, a (Y.ind g i j) * d j = d i * A.axis₀ (D.V₀ g i j) := by
  choose t _ ht using fun j => R.HeckeFamilyGluing.exists_act D j 0
  refine ⟨fun j => a (algebraMap Y.O _ (Y.ψ 0 (t j))), fun j => ((Units.isUnit _).map _).map _, fun g i j => ?_⟩
  rw [R.HeckeFamilyGluing.ind_apply, D.V_apply]
  split_ifs with e
  swap; · simp
  have am (x y : D.GK) (j) : D.act ↑(x * y) j = D.act x (D.act y j) := D.act_mul (D.K_le_F x.2) (D.K_le_F y.2) j
  have pm (x y : D.GK) : Y.ψ 0 ↑(x * y) = _ := Y.ψ_mul 0 x (D.K_le_kF x.2) y (D.K_le_kF y.2)
  have s : D.act ↑((t i)⁻¹ * (g * t j)) 0 = 0 := by
    rw [am, am, ← ht, ← e]; nth_rw 2 [ht i]; rw [← am, inv_mul_cancel]; simp
  have q := pm (t i) ((t i)⁻¹ * (g * t j))
  rw [s, mul_inv_cancel_left, pm g, ← ht] at q
  replace q := congrArg (fun u : Y.Oˣ => a (algebraMap Y.O _ u)) q
  simp only [Units.val_mul, map_mul, k 0 _ (D.K_le_kF (Subtype.prop _)) s, mul_one] at q
  simp only [← q, map_mul, h]; ring

theorem charpolyRev_diag {R ν : Type} [CommRing R] [Fintype ν] [DecidableEq ν] {M N : Matrix ν ν R} {d : ν → R} (u : ∀ j, IsUnit (d j))
    (h : ∀ i j, M i j * d j = d i * N i j) : M.charpolyRev = N.charpolyRev := by
  have : IsUnit (Matrix.diagonal fun j => C (d j)).det := by
    rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.2 fun j => (u j).map _
  refine this.mul_right_cancel ?_
  rw [mul_comm N.charpolyRev, Matrix.charpolyRev, Matrix.charpolyRev, ← Matrix.det_mul, ← Matrix.det_mul, sub_mul, mul_sub, one_mul, mul_one,
    Matrix.smul_mul, Matrix.mul_smul]
  congr 3; exact Matrix.ext fun i j => by simpa using congrArg C (h i j)

namespace Maps
attribute [instance] f_local a_local
variable {A : R.SliceRing p D.d} {n : ℕ} (m : Maps Y A n) (h : SliceHeckeHypotheses Y)

abbrev slice : R.Slice D :=
  letI j := m.f.comp (algebraMap Y.𝕋 _)
  ⟨A, fun w => (Y.H w).map j, fun q => (Y.Hplus q).map j, fun q => (Y.Hminus q).map j, fun q => j (Y.δ q), n, 0, 0, 0⟩

include h

theorem a_ψ (j g) (hg : g ∈ D.kF) (e : D.act g j = j) : m.a (algebraMap Y.O _ (Y.ψ j g)) = 1 :=
  sub_eq_zero.1 (by simpa using m.a_O _ (h.pro_p j g hg e))

theorem of_axis {P : Y.𝕋[X]} {φ} (k : P.map Y.axis = (Y.ind φ).charpolyRev) :
    (P.map (m.f.comp (algebraMap Y.𝕋 _))).map (Ideal.Quotient.mk A.𝔓) = (m.slice.V φ).charpolyRev := by
  obtain ⟨d, u, e⟩ := exists_diag m.a m.a_of (m.a_ψ h)
  refine .trans ?_ (charpolyRev_diag (M := Y.ind.map m.a φ) u (e φ))
  refine .trans ?_ (show (Y.ind φ).charpolyRev.map m.a = _ from congrArg (·.poly φ) (Det.map_of Y.ind m.a))
  rw [← k]; ext; simp [m.a_axis]

theorem laws : Main.SliceFamilyLaws m.slice where
  H_smul w hw g hg := congrArg (Polynomial.map _) (h.H_smul w hw g (D.K_le_kF hg))
  H_coeff_zero w hw := by simp [(h.poly w hw).1]
  H_natDegree w hw := natDegree_map_le.trans (h.poly w hw).2.1
  H_c w hw := by simp [reflect_map, (h.poly w hw).2.2]
  Hplus_spec q a b := by simpa [Block] using (h.blocks q a b).1.map (m.f.comp (algebraMap Y.𝕋 _))
  Hminus_spec q a b := by simpa [Block] using (h.blocks q a b).2.map (m.f.comp (algebraMap Y.𝕋 _))
  H_axis w hw φ f := m.of_axis h (h.H_axis w hw φ f)
  δ_axis q a b := A.isPrime.isRadical (sub_one_mem_radical_of_pow (n := n) Fact.out A.p_mem (by simp [m.δ q a b]))
  δ_pow := m.δ

variable (mu : ∃ ζ : A.Λ, IsPrimitiveRoot ζ p)

def cut : Cut Y m.slice :=
  { m with mu, H := fun _ => rfl, Hplus := fun _ => rfl, Hminus := fun _ => rfl, δ := fun _ => rfl, laws := m.laws h, a_ψ := m.a_ψ h }

theorem exists_principal : ∃ (X : R.Slice D) (_ : X.Principal) (C : Cut Y X) (E : m.slice.Ext X),
    Injective E.f ∧ C.f = E.f.comp (m.cut h mu).f ∧ C.a = E.bar.comp (m.cut h mu).a := by
  obtain ⟨A', hP, -, f, hc, hi, hl, ha, -⟩ := A.exists_principal
  let bar := Ideal.quotientMap A'.𝔓 f.toRingHom hc.ge
  have : IsLocalHom (Ideal.Quotient.mk A'.𝔓) := .of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom bar := ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u =>
    (isUnit_of_map_unit ((Ideal.Quotient.mk A'.𝔓).comp f.toRingHom) x u).map _⟩
  have ⟨ζ, hζ⟩ := mu
  let m' : Maps Y A' n := ⟨f.toRingHom.comp m.f, inferInstance,
    fun q a b => by simpa using congrArg f (m.δ q a b), bar.comp m.a, inferInstance, fun t => congrArg bar (m.a_axis t),
    fun w => ha ▸ congrArg bar (m.a_of w), fun o k => by simp [m.a_O o k]⟩
  exact ⟨m'.slice, hP, m'.cut h ⟨_, hζ.map_of_injective hi⟩,
    { f := f.toRingHom, isLocalHom := hl, bar := bar, bar_injective := Ideal.quotientMap_injective' (H := hc.ge) hc.le, comm := rfl,
      V := congrArg D.V₀.map ha.symm, H := fun _ => by rw [Polynomial.map_map]; rfl, Hplus := fun _ => by rw [Polynomial.map_map]; rfl,
      Hminus := fun _ => by rw [Polynomial.map_map]; rfl, δ := fun _ => rfl,
      n := rfl, Θ := by simp, HL := by simp, ΘL := by simp }, hi, rfl, rfl⟩
end Maps

theorem exists_axis {O O' W R : Type} [CommRing O] [IsLocalRing O] [PComplete p O] [CommRing O'] [IsLocalRing O'] [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [PComplete p W] (p0 : (p : W) ≠ 0) (_ : IsAlgClosed (ResidueField W)) [CommRing R]
    (e : O ≃+* O') (i : O' →+* W) (hi : (maximalIdeal O').map i = maximalIdeal W) {d : ℕ} (hd : D.d = d)
    (τ : D.W →ₜ* Multiplicative (Fin d → ℤ_[p])) (hτ : ∀ x i, (τ x).toAdd (Fin.cast hd i) = x.toAdd i)
    (ι : _ ⧸ (Ideal.span {(p : Iwasawa W (Multiplicative (Fin d → ℤ_[p])))}).radical →+* R) (inj : Injective ι) (fin : ι.Finite) :
    ∃ (k : Type) (_ : Field k) (_ : CharP k p) (_ : IsAlgClosed k) (ax : MvPowerSeries (Fin D.d) k →+* R) (a : Iwasawa O D.W →+* R),
      Injective ax ∧ ax.Finite ∧ IsLocalHom a ∧ (∀ x, a x = ι (Ideal.Quotient.mk _ (mapCoeff _ i (push O' τ (mapCoeff _ e.toRingHom x))))) ∧
      (∀ w, a (Iwasawa.of O w) = ax (MvPowerSeries.map (ZMod.castHom (dvd_refl p) k) (D.θ₀ w))) ∧
      ∀ o ∈ maximalIdeal O, a (algebraMap _ _ o) = 0 := by
  subst hd
  obtain rfl : τ = .id _ := DFunLike.ext _ _ fun x => funext (hτ x)
  have pm := PComplete.mem_maximalIdeal p W
  have : CharP (ResidueField W) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa only [map_natCast] using (residue_eq_zero_iff _).2 pm)
  have ker : (Ideal.span {(p : Iwasawa W D.W)}).radical = RingHom.ker (mapCoeff D.W (residue W)) := by
    refine le_antisymm ((RingHom.ker_isPrime _).radical_le_iff.2 (by simp [Ideal.span_le])) ?_
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible p0 hϖ
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, Ideal.map_le_iff_le_comap, hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
    exact ⟨n, Ideal.mem_span_singleton.2 (by simpa using map_dvd (algebraMap W (Iwasawa W D.W)) hn.dvd)⟩
  let co := (coords (p := p) (ResidueField W) (ContinuousMulEquiv.refl D.W)).toRingEquiv
  obtain ⟨E, hE⟩ : ∃ E : _ ⧸ (Ideal.span {(p : Iwasawa W D.W)}).radical ≃+* _, ∀ x, E (Ideal.Quotient.mk _ x) = co (mapCoeff _ (residue W) x) :=
    ⟨((Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective (mapCoeff_surjective residue_surjective))).trans co, fun _ => rfl⟩
  have ai : Injective (ι.comp E.symm.toRingHom) := inj.comp E.symm.injective
  have af := fin.comp (.of_surjective E.symm.toRingHom E.symm.surjective)
  have := af.to_isIntegral.isLocalHom ai
  have : IsLocalHom i := ((local_hom_TFAE i).out 1 3).2 hi.le
  have : IsLocalHom e.toRingHom := .of_surjective _ e.surjective
  have : IsLocalHom co.toRingHom := .of_surjective _ co.surjective
  refine ⟨ResidueField W, _, ‹_›, ‹_›, _, (ι.comp E.symm.toRingHom).comp (co.toRingHom.comp (mapCoeff _ ((residue W).comp (i.comp e.toRingHom)))),
    ai, af, inferInstance, fun x => congrArg ι (E.symm_apply_eq.2 ?_), fun w => congrArg (ι.comp E.symm.toRingHom) ?_, fun o ho => ?_⟩
  · rw [hE]; simp [mapCoeff_mapCoeff]
  · rw [D.coe_θ₀, ← coords_mapCoeff]; simp [co]
  · have : residue W (i (e o)) = 0 := (residue_eq_zero_iff _).2 (map_nonunit (i.comp e.toRingHom) o ho)
    simp [this]

end ArtinSoluble.L.Cut
