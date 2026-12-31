import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.ComplexDeterminant
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.𝔸 FormsAsCovers.Graph NumberField Patch
open FormsAsCovers.Tube (view reframe)
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele Idele integral)
open RamanujanBound.Cusp (GA)
open Complex (I)
variable {n : ℕ} [HasField n] {i : 𝓞 (Fld n)} {ψ : Adele (Fld n) →+* ℂ}

local notation "𝔞" => algebraMap (Fld n) (Adele (Fld n))

local instance instNontrivialAdeleFld : Nontrivial (Adele (Fld n)) := GaussianFoundations.Ideles.arch.domain_nontrivial

structure IsPlace (i : 𝓞 (Fld n)) (ψ : Adele (Fld n) →+* ℂ) : Prop where
  real (r : 𝔸) : ψ (adeleInclusion n r) = r.1
  root : ψ (𝔞 i) = I

theorem exists_isPlace (hi : i * i = -1) : ∃ ψ, IsPlace i ψ := by
  have sq {R : Type} [Ring R] (f : Fld n →+* R) : f i * f i = -1 := by simpa using congrArg (f.comp (algebraMap _ _)) hi
  obtain ⟨w⟩ : Nonempty (InfinitePlace (Fld n)) := inferInstance
  have c : w.IsComplex := w.isReal_or_isComplex.resolve_left fun h => by
    linarith [sq (InfinitePlace.embedding_of_isReal h), mul_self_nonneg (InfinitePlace.embedding_of_isReal h i)]
  let ψ : Adele (Fld n) →+* ℂ := (Pi.evalRingHom _ ⟨w, c⟩).comp ((RingHom.snd _ _).comp GaussianFoundations.Ideles.arch)
  have real (r : 𝔸) : ψ (adeleInclusion n r) = r.1 := congrArg (·.2 ⟨w, c⟩) (arch_adeleInclusion n r)
  obtain e | e := mul_self_eq_mul_self_iff.1 ((sq (ψ.comp 𝔞)).trans Complex.I_mul_I.symm)
  · exact ⟨ψ, real, e⟩
  · exact ⟨(starRingEnd ℂ).comp ψ, fun r => by simp [real], (congrArg (starRingEnd ℂ) e).trans (by simp)⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] {K : Complexify n (frank n)}

variable (n) in
noncomputable def framed : GA (frank n) (Fld n) →* GL (Fin n) 𝔸 := reframe.symm.toMonoidHom.comp (resGL n)

@[simp] theorem reframe_framed (g) : reframe (framed n g) = resGL n g := reframe.apply_symm_apply _

theorem view_resGL (g) (c : Chain n) : view (resGL n g • c) 1 = framed n g • view c 1 := by rw [← reframe_framed]; simp [view, reframe, mul_smul]

variable (n) in
theorem exists_vectors : ∃ e : (Fin (frank n) → Adele (Fld n)) →+ Fin n → 𝔸, Function.Injective e ∧ (∀ g v, (framed n g).1 *ᵥ e v = e (g.1 *ᵥ v)) ∧
    (∀ r v, e (adeleInclusion n r • v) = r • e v) ∧ ∀ v : _ → 𝓞 (Fld n), e (𝔞 <| v ·) = Tube.diag ((Tube.coords n).vec v) := by
  refine ⟨.mk' ((ratGL (Tube.coords n).mat)⁻¹.1 *ᵥ adelicCoordinates n ·) fun _ _ => by rw [map_add, mulVec_add],
    (mulVec_injective_of_isUnit (Units.isUnit _)).comp (adelicCoordinates n).injective, fun g v => ?_, fun r v => ?_, fun v => ?_⟩ <;> simp only [AddMonoidHom.mk'_apply]
  · simp only [← restrictScalarsGL_adelicCoordinates, mulVec_mulVec, ← Units.val_mul]; congr 2; simp [framed, reframe]
  · rw [adelicCoordinates_smul, mulVec_smul]
  · rw [adelicCoordinates_rat, ← (Tube.coords n).mat_vec, ← rationalGL_mulVec, mulVec_mulVec, Units.inv_mul, one_mulVec, Tube.diag_eq]

theorem det_mem {B : Subring (Adele (Fld n))} (int : ∀ a : 𝓞 (Fld n), 𝔞 a ∈ B) {g} (h : ∀ a b, adeleInclusion n ((framed n g).1 a b) ∈ B) : g.det.1 ∈ B := by
  obtain ⟨e, inj, act, smul, rat⟩ := exists_vectors n
  have entry (a b) : g.1 a b ∈ B := by
    have : g.1 *ᵥ (𝔞 <| (Pi.single b 1 : _ → 𝓞 (Fld n)) ·) = ∑ l, adeleInclusion n (((framed n g).1 *ᵥ Tube.diag ((Tube.coords n).vec (Pi.single b 1))) l) •
        (𝔞 <| (Tube.coords n).vec.symm (Pi.single l 1) ·) := inj <| by
      simp only [← act, map_sum, smul, rat, AddEquiv.apply_symm_apply]
      funext l; simp [Pi.single_apply]
    rw [show g.1 a b = _ from .trans (by simp [mulVec, dotProduct, Pi.single_apply, apply_ite]) (congrFun this a), Finset.sum_apply]
    refine sum_mem fun l _ => mul_mem ?_ (int _)
    simp only [mulVec, dotProduct, map_sum, map_mul, Tube.diag_apply, map_intCast]
    exact sum_mem fun _ _ => mul_mem (h ..) (intCast_mem ..)
  rw [GeneralLinearGroup.val_det_apply, det_apply']
  exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => entry ..)

variable [IsGauss (Fld n)] (hi : i * i = -1) (two : fdeg n = 2) (place : IsPlace i ψ) (rot : K.rot = GraphBandOrders.acting n i)
include hi two

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem pow_four_eq {u : Idele (Fld n)} (m : u.1 ∈ (𝔞).range) (a : u.1 ∈ integral (Fld n)) (b : u⁻¹.1 ∈ integral (Fld n)) : u ^ 4 = 1 := by
  have int {x} (h : 𝔞 x ∈ integral (Fld n)) : ∃ a : 𝓞 (Fld n), a = x := GaussianFoundations.Ideles.exists_int_eq h
  obtain ⟨x, e⟩ := m
  have ne : x ≠ 0 := fun z => u.ne_zero (by simp [← e, z])
  rw [u.inv_eq_of_mul_eq_one_right (a := 𝔞 x⁻¹) (by rw [← e, ← map_mul, mul_inv_cancel₀ ne, map_one])] at b
  obtain ⟨⟨x, rfl⟩, y, inv⟩ := And.intro (int (e ▸ a)) (int b)
  obtain ⟨φ, -⟩ := Pole.exists_gaussian hi two
  have unit : IsUnit x := .of_mul_eq_one y (RingOfIntegers.ext (by simp [inv, ne]))
  ext1; simpa [← e] using congrArg (𝔞 <| φ ·) (Pole.pow_four (unit.map φ.symm))

include place rot

theorem complexDet_realGL_framed (g) : complexDet K (realGL (framed n g)) = ψ g.det := by
  obtain ⟨e, -, act, smul, rat⟩ := exists_vectors n
  let f := Horoball.re.comp e
  have real (g v) : (realGL (framed n g)).1 *ᵥ f v = f (g.1 *ᵥ v) := funext fun a =>
    by exact (Prod.fst_sum (s := .univ) (f := fun b => (framed n g).1 a b * e v b)).symm.trans (congrArg (· a |>.1) (act g v))
  obtain ⟨u, eu⟩ : IsUnit (i : Fld n) := .of_mul_eq_one (-i : Fld n) (by simpa [neg_eq_iff_eq_neg] using congrArg (algebraMap _ (Fld n)) hi)
  have J : (realGL (framed n (GeneralLinearGroup.scalar _ (GaussianFoundations.Ideles.diag u)))).1 = K.J := by
    change (reframe.symm (resGL n _)).1.map Prod.fst = _
    rw [← ideleGL_eq, ideleGL_diag, Tube.isInt_mult eu, Complexify.J, rot]; rfl
  let B : Subring (Adele (Fld n)) := {
    carrier := {a | ∀ v, K.e (f (a • v)) = ψ a • K.e (f v)}
    zero_mem' := fun _ => by simp only [zero_smul, map_zero]
    one_mem' := fun _ => by simp only [one_smul, map_one]
    neg_mem' := fun a _ => by simp only [neg_smul, map_neg, a _]
    add_mem' := fun a b _ => by simp only [add_smul, map_add, a _, b _]
    mul_mem' := fun a b _ => by simp only [mul_smul, map_mul, a _, b _] }
  have lift (r) : adeleInclusion n r ∈ B := fun v => by rw [place.real, Complex.coe_smul, ← map_smul]; exact congrArg (K.e <| Horoball.re ·) (smul r v)
  have root : 𝔞 i ∈ B := fun v => by rw [place.root, ← K.e_J, ← J, real, ← eu]; exact congrArg (K.e <| f ·) (funext fun j => (mulVec_diagonal (fun _ => 𝔞 u) v j).symm)
  have number (x) : 𝔞 x ∈ B := by
    obtain ⟨φ, eφ⟩ := Pole.exists_gaussian hi two
    obtain ⟨d, ne, h⟩ := exists_integral_multiples ℤ ℚ (L := Fld n) {x}
    obtain ⟨z, e⟩ := φ.surjective ⟨_, h x (by simp)⟩
    replace e : ((z.re • 1 + z.im • i : 𝓞 (Fld n)) : Fld n) = d • x := congrArg Subtype.val ((eφ z).symm.trans e)
    rw [show x = ((d⁻¹ : ℚ) : Fld n) * (z.re + z.im * i) by simpa [eq_inv_mul_iff_mul_eq₀, ne] using e.symm]
    simp only [map_mul, map_add, map_intCast, ← adeleInclusion_rat]
    exact mul_mem (lift _) (add_mem (intCast_mem ..) (mul_mem (intCast_mem ..) root))
  refine complexDet_eq_map_det_of_semilinear f (fun a => show a ∈ B from sum_adeleCoordEquiv n a ▸ sum_mem fun _ _ => mul_mem (lift _) (number _))
    (fun j => ⟨_, (congrArg Horoball.re (rat ((Tube.coords n).vec.symm (Pi.single j 1)))).trans ?_⟩) ?_ (real g)
  · rw [AddEquiv.apply_symm_apply]; exact Horoball.int_single j
  have comm : Commute (framed n (GeneralLinearGroup.scalar _ (GaussianFoundations.Ideles.diag u))) (framed n g) := reframe.injective <| by
    rw [map_mul, map_mul, reframe_framed, reframe_framed, ← ideleGL_eq, ideleGL_comm _ (restrictScalarsGL_mem n g)]
  rw [← J]
  exact (comm.symm.map realGL).units_val

theorem exists_factor {c : Chain n} {g} (hc : IsComplex K c) (hc' : IsComplex K (framed n g • c)) {b b' : BlurredBall n n} {x x'} (hb : c.IsSmoothedChain b)
    (hb' : (framed n g • c).IsSmoothedChain b') (r : Represents K b.toBallForms x) (r' : Represents K b'.toBallForms x') (ne : detAt x ≠ 0) (ne' : detAt x' ≠ 0) :
    ∃ u ∈ (integral (Fld n)).toSubmonoid.units, g.det / u ∈ (𝔞).range.toSubmonoid.units ∧ detAt x' = ψ u * detAt x := by
  have label {c : Chain n} {b : BlurredBall n n} {x} (hc : IsComplex K c) (hb : c.IsSmoothedChain b) (r : Represents K b.toBallForms x) (ne : detAt x ≠ 0) :
      ∃ A, (realGL (framed n A)).1 = b.g ∧ (finiteGL (framed n A)).1 = b.gf.map Zhat.subtype ∧ A.det ∈ (integral (Fld n)).toSubmonoid.units ∧ detAt x = ψ A.det := by
    obtain ⟨G, real, fin, comm⟩ := Boundary.Leaf.exists_addresses r hb hc ne
    obtain ⟨A, e⟩ := exists_restrictScalarsGL_eq (Boundary.Leaf.reframe_mem hi two (rot ▸ comm))
    obtain rfl := reframe.injective ((reframe_framed A).trans e)
    have int {A} {M : Matrix (Fin n) (Fin n) Zhat} (e : (finiteGL (framed n A)).1 = M.map Zhat.subtype) : A.det.1 ∈ integral (Fld n) :=
      det_mem GaussianFoundations.Ideles.algebraMap_mem_integral fun a b => adeleInclusion_mem_integral (Set.mem_of_eq_of_mem (congrFun₂ e a b) (M a b).2)
    obtain ⟨M, inv⟩ := b.primitive
    refine ⟨A, real, fin, ⟨int fin, int (A := A⁻¹) (M := M) ?_⟩, by rw [← complexDet_eq_detAt r, ← real, complexDet_realGL_framed hi two place rot]⟩
    rw [map_inv, map_inv]
    exact Units.inv_eq_of_mul_eq_one_left (by rw [fin, ← Matrix.map_mul, inv]; simp)
  obtain ⟨⟨A, real, fin, int, det⟩, A', real', fin', int', det'⟩ := And.intro (label hc hb r ne) (label hc' hb' r' ne')
  obtain ⟨_, same, m, -⟩ := Chain.Motion.exists_isBlurred hb (framed n g)
  replace m := m 0
  rw [Chain.SmoothedBallAction.flow_zero, same.measure_eq_of_G hb' rfl] at m
  obtain ⟨Γ, F, G : _ = _ * b.g, -⟩ := exists_matrix m.symm
  replace F : b'.gf.map Zhat.subtype * Γ.map (algebraMap ℚ 𝔸f) = (finiteGL (framed n g)).1 * b.gf.map Zhat.subtype := ext_of_mulVec_single fun j => by
    have one : ratToFinite (Pi.single j 1) = Pi.single j 1 := funext fun a => show algebraMap ℚ 𝔸f ((Pi.single j 1 : _ → ℚ) a) = _ by by_cases e : a = j <;> simp [e]
    rw [← one, ← mulVec_mulVec, ← mulVec_mulVec]
    exact .trans (congrArg _ (funext fun a => ((algebraMap ℚ 𝔸f).map_mulVec Γ _ a).symm)) (F _)
  rw [← real, ← real'] at G
  rw [← fin, ← fin'] at F
  have eq : (framed n (A'⁻¹ * (g * A))).1 = Γ.map (algebraMap ℚ 𝔸) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, Units.val_mul]
    refine Matrix.ext fun a b => Prod.ext ?_ ?_ <;> simp only [mul_apply, Prod.fst_sum, Prod.snd_sum]
    exacts [congrFun₂ G.symm a b, congrFun₂ F.symm a b]
  obtain ⟨ρ, e⟩ := det_mem (B := (𝔞).range) (fun _ => ⟨_, rfl⟩) fun a b => ⟨_, (adeleInclusion_rat n _).symm.trans (congrArg _ (congrFun₂ eq.symm a b))⟩
  refine ⟨_, div_mem int' int, ?_, by rw [det, det', ← map_mul, ← Units.val_mul, div_mul_cancel]⟩
  rw [show g.det / (A'.det / A.det) = (A'⁻¹ * (g * A)).det by rw [map_mul, map_mul, map_inv, div_div_eq_mul_div, div_eq_inv_mul]]
  exact ⟨⟨ρ, e⟩, ρ⁻¹, Units.eq_inv_of_mul_eq_one_left (by rw [← e, ← map_mul, mul_inv_cancel₀ fun z => Units.ne_zero _ (e.symm.trans (by simp [z])), map_one])⟩

end FormsAsCovers.Infinity.Phase
