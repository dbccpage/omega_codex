import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Euler
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false

section Defs
variable (A S Z)
structure Coch (f : F.G → R) : Prop where
  cont : IsCont A f
  unr : ∀ g ∈ inertiaOff F.G S.set, f g = 0
structure Fam (ℓ b : F.G → R) (a : Place p → R) : Prop extends Coch S A b where
  mul : ∀ g h, b (g * h) = b g + ℓ g * b h
  eq : ∀ w ∈ Z, ∀ g : F.G, ↑g ∈ w.D → b g = ℓ g * a w - a w
structure Lift (ℓ ξ b : F.G → R) (a : Place p → R) (b' : F.G → R) : Prop extends Coch S A b' where
  mul : ∀ g h, b' (g * h) = b' g + ℓ g * (b' h + ξ g * b h)
  eq : ∀ w ∈ S.set \ E.P, ∃ s, ∀ g : F.G, ↑g ∈ w.D → b' g = ℓ g * (s + ξ g * a w) - s

variable {S} in
def Over (x : S.Λ →+* R) : Prop := ∃ j : S.Λ →+* A, IsLocalHom j ∧ x = (algebraMap A R).comp j

variable {S} in
def val {ι : Type} {n : ℕ} (x : S.Λ →+* R) (B : ι → Fin n → S.Λ) (v : Fin n → R) (i : ι) : R := (x ∘ B i) ⬝ᵥ v

structure Model (χ : F.G → F.G) {n : ℕ} (D : Matrix (Fin n) (Fin n) S.Λ) where
  B : F.G → Fin n → S.Λ
  a : Place p → Fin n → S.Λ
  spec : ∀ {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [CharP R p] {x : S.Λ →+* R}, Over A x →
    (∀ v, D.map x *ᵥ v = 0 → Fam S A Z (fun g => chi x (χ g)) (val x B v) (val x a v) ∧
      ∀ s, (∀ g, val x B v g = chi x (χ g) * s - s) → (∀ w ∈ Z, ∃ g : F.G, val x a v (g • w) = s) → v = 0) ∧
    ∀ b c, Fam S A Z (fun g => chi x (χ g)) b c → ∃ v s, D.map x *ᵥ v = 0 ∧ ∀ g, b g = val x B v g + (chi x (χ g) * s - s)
end Defs

variable {x : S.Λ →+* R} {n : ℕ} {D : Matrix (Fin n) (Fin n) S.Λ} {χ : F.G → F.G}

theorem over_self (x : S.Λ →+* R) : letI := x.toAlgebra; Over S.Λ x := ⟨.id _, inferInstance, rfl⟩
theorem exists_over (x : S.Λ →+* R) : ∃ (A : Type) (_ : CommRing A) (_ : CA.IsCNL A) (_ : Algebra A R), Over A x :=
  ⟨_, _, inferInstance, _, over_self x⟩
theorem chi_unr (x : S.Λ →+* R) {g} (h : g ∈ inertiaOff F.G S.set) : chi x g = 1 := by
  obtain ⟨w, a, b⟩ := h
  rw [chi_apply, toCl_inertia a b]; simp
theorem chi_inv (x : S.Λ →+* R) (g) : chi x g * chi x g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

namespace Over
variable (o : Over A x)
include o
theorem p_mem : (p : A) ∈ nonunits A := let ⟨j, h, _⟩ := o; fun u => PComplete.mem_maximalIdeal p S.Λ (h.1 _ (by rwa [map_natCast]))
theorem cont : IsCont A (chi x) := by
  obtain ⟨j, h, rfl⟩ := o
  exact ((((C.isRep_universalChar ℤ_[p] S.isLevel).cont () ()).localHom j).algebraMap R).congr fun g => by rw [MatRep.ofChar_apply]; rfl
theorem map (f : R →ₐ[A] R') : Over A (f.toRingHom.comp x) := by
  obtain ⟨j, h, rfl⟩ := o; exact ⟨j, h, RingHom.ext fun a => f.commutes _⟩
theorem pull {S' : F'.Lev} (c : S'.LevelClassGroup →ₜ* S.LevelClassGroup) : Over (S := S') A (x.comp (push ℤ_[p] c).toRingHom) := by
  obtain ⟨j, h, rfl⟩ := o
  have := C.local_push (W := ℤ_[p]) c
  exact ⟨j.comp (push ℤ_[p] c).toRingHom, inferInstance, rfl⟩
theorem down (le : S ≤ T) : Over A (x.comp (down le)) := o.pull _

theorem presents {ρ : MatRep F.G Unit S.Λ} (r : ρ.IsRep S.Λ S.set) (hZ : IsStable F.G Z) {u} (P : Presents (ρ.H1 S.Λ S.set Z) D u) :
    Presents ((ρ.map x).H1 A S.set Z) (D.map x) fun t => (u t).map x := by
  obtain ⟨j, h, e⟩ := o
  let _ := j.toAlgebra; let _ := x.toAlgebra
  have : IsLocalHom (algebraMap S.Λ A) := h
  have : IsScalarTower S.Λ A R := .of_algebraMap_eq' e
  exact (r.base R).presents_H1_extend A S.isLevel.toIsPrimeSet hZ (P.base_symbol R)
end Over

theorem nonempty_model {ρ : MatRep F.G Unit S.Λ} (r : ρ.IsRep S.Λ S.set) (hZ : IsPrimeSet F.G Z) (ne : Z.Nonempty) {u} (P : Presents (ρ.H1 S.Λ S.set Z) D u)
    (e : ∀ (R : Type) [CommRing R] [CharP R p] (x : S.Λ →+* R) g, x (ρ g () ()) = chi x (χ g)) : Nonempty (Model S Z χ D) := by
  obtain ⟨m, z, hz⟩ := hZ.exists_reps
  obtain ⟨i, -⟩ := hz.surj _ ne.some_mem
  have st (g : F.G) : ∀ w ∈ Z, g • w ∈ Z := hZ.stable g g.2
  refine ⟨fun g => u (z i, g • z i) (), fun w => u (w, z i) (), fun {A R} _ _ _ _ _ x o => ?_⟩
  have Q := o.presents r hZ.stable P R
  have act g (y : Unit → R) j : (ρ.map x).tensor R g y j = chi x (χ g) * y () := by simp [mvec, ← e]
  refine ⟨fun v hv => ?_, fun b c f => ?_⟩
  · have β : IsSymbol _ _ _ _ _ := Q.mapsTo hv
    have co := β.cocycle st (hz.mem i)
    have eq w (hw : w ∈ Z) g : val x (fun g : F.G => u (z i, g • z i) ()) v g =
        chi x (χ g) * val x (fun w => u (w, z i) ()) v w - val x (fun w => u (w, z i) ()) v (g • w) :=
      (congrFun (β.cocycle_eq st (hz.mem i) hw g) ()).trans (by rw [Pi.sub_apply, act]; rfl)
    refine ⟨⟨⟨co.cont.apply (), fun g h => congrFun (co.unr g h) ()⟩, fun g h => (congrFun (co.mul g h) ()).trans (by rw [Pi.add_apply, act]; rfl),
      fun w hw g (hg : g • w = w) => by rw [eq w hw, hg]⟩, fun s h1 h2 => Q.injOn hv (Matrix.mulVec_zero _) (funext fun ⟨w, w'⟩ => ?_)⟩
    have all w (hw : w ∈ Z) : val x (fun w => u (w, z i) ()) v w = s := by
      obtain ⟨g, hg⟩ := h2 w hw
      have := eq _ (st g w hw) g⁻¹
      rw [h1, hg, inv_smul_smul] at this
      linear_combination this
    refine Eq.trans ?_ (Matrix.mulVec_zero _).symm
    by_cases h : w ∈ Z ∧ w' ∈ Z
    · exact (β.eq_sub (hz.mem i) h.1 h.2).trans (sub_eq_zero.2 (funext fun _ => (all w h.1).trans (all w' h.2).symm))
    · exact β.zero _ _ h
  have co : IsContCocycle A ((ρ.map x).tensor R) (inertiaOff F.G S.set) fun g _ => b g :=
    ⟨fun g h => funext fun _ => by rw [Pi.add_apply, act, f.mul], .pi fun _ => f.cont, fun g h => funext fun _ => f.unr g h⟩
  have r' : (ρ.map x).IsRep A S.set := by obtain ⟨j, _, rfl⟩ := o; exact (r.localHom j).base R
  obtain ⟨β, hβ, k⟩ := co.exists_symbol r'.cobd (Z := Z) (v := z)
    (fun w => ⟨fun h => let ⟨i, g, a, b⟩ := hz.surj w h; ⟨i, ⟨g, a⟩, b⟩, fun ⟨i, g, e⟩ => e ▸ st g _ (hz.mem i)⟩) (fun i j g => hz.inj i j g g.2)
    (fun i _ => c (z i)) fun i g h => funext fun _ => by rw [Pi.sub_apply, act, f.eq _ (hz.mem i) g h]
  obtain ⟨v, hv, rfl⟩ := Q.surjOn hβ
  refine ⟨v, c (z i), hv, fun g => ?_⟩
  have := congrFun (k i i g) ()
  rw [Pi.sub_apply, Pi.sub_apply, act] at this
  exact (eq_sub_iff_add_eq.1 this).symm

variable (S) in
abbrev universalCharRep : MatRep F.G Unit S.Λ := .ofChar (C.universalChar ℤ_[p] F.G S.set)

theorem map_tate_urep_eq_chi_inv [CharP R p] (x : S.Λ →+* R) (g) : x ((universalCharRep S).tate S.Λ g () ()) = chi x g⁻¹ := by
  let _ := x.toAlgebra
  have : x _ = _ := map_epsChar (Algebra.ofId S.Λ R) g
  rw [epsChar_eq_one_of_char (CharP.cast_eq_zero R p) (F.mu g g.2)] at this
  rw [MatRep.tate_apply, Matrix.smul_apply, smul_eq_mul, map_mul, this, Matrix.transpose_apply, MatRep.ofChar_apply]; exact one_mul _

variable (S) in
structure Square where
  n : ℕ
  D : Matrix (Fin n) (Fin n) S.Λ
  det : Associated S.zeta D.det
  pres : ∃ u, Presents ((universalCharRep S).H1 S.Λ S.set (S.set \ E.P)) D u
  pres' : ∃ u, Presents (((universalCharRep S).tate S.Λ).H1 S.Λ S.set E.P) Dᵀ u
  M : Model S (S.set \ E.P) id D
  M' : Model S E.P (·⁻¹) Dᵀ

theorem P_le (S : F.Lev) : E.P ⊆ S.set := E.P_subset.trans S.isLevel.pPlaces_subset

theorem nonempty_square (S : F.Lev) : Nonempty (Square S) := by
  have r := C.isRep_universalChar ℤ_[p] S.isLevel
  have b := IsBalanced.xi F.le S.isLevel
  obtain ⟨n, D, u, u', P, P'⟩ := r.exists_square b
  rw [Set.diff_diff_cancel_left (P_le S)] at P'
  exact ⟨n, D, Fitting.associated_of_span_eq ((r.span_selDet b).trans P.symbolIdeal_eq), ⟨u, P⟩, ⟨u', P'⟩,
    (nonempty_model r b.isPrimeSet (E.nonempty_Pbar.mono b.lower) P fun R _ _ x g => by rw [MatRep.ofChar_apply]; rfl).some,
    (nonempty_model (r.tate S.isLevel.pPlaces_subset) (E.isPrimeSet_P F.le) E.P_nonempty P' fun R _ _ => map_tate_urep_eq_chi_inv).some⟩

theorem cont_class [CharP R p] {η} (h : η ∈ S.homs (ZMod p)) : Coch S A fun g => fp R (η g) :=
  have ⟨_, b, c⟩ := S.mem_homs_zmod.1 h
  ⟨.of_isLocallyConstant (((IsLocallyConstant.iff_continuous _).2 b).comp _), fun g ⟨w, u, v⟩ => by rw [c w u g v, map_zero]⟩

variable [CharP R p] {ι : Type} [Fintype ι] {f : ι → F.G → ℤ_[p]}

def comb (f : ι → F.G → ℤ_[p]) (c : ι → R) (g : F.G) : R := ∑ i, c i * fp R (bar (f i) g)
def derivationCombination (x : S.Λ →+* R) (f : ι → F.G → ℤ_[p]) (c : ι → R) (μ : S.Λ) : R := ∑ i, c i * dv x (f i) μ

variable (hf : ∀ i, IsDir S (f i)) (c : ι → R)
include hf

theorem coch_comb : Coch S A (comb f c) := ⟨.sum _ fun i _ => (IsCont.const _).mul (cont_class (hf i).mem).cont,
  fun g h => Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((cont_class (A := A) (hf i).mem).unr g h)⟩

theorem exists_tangent : ∃ t : Iwasawa R S.LevelClassGroup →+* DualNumber R, (∀ μ, (t μ).fst = aug R _ μ) ∧ ∀ μ, (t μ).snd = ∑ i, c i * S.int μ (f i) := by
  have mul i (μ ν : Iwasawa R S.LevelClassGroup) : S.int (μ * ν) (f i) = aug R _ μ * S.int ν (f i) + S.int μ (f i) * aug R _ ν := by
    simpa [Lev.int_one] using eq_of_dvd ((hf i).fn.dvd_int_mul μ ν ![1, f i] ![f i, 1] p (by simp [(hf i).fn, Lev.isFn_one])
      fun a b => Lev.Sd.p_dvd (by simp [(hf i).eq, add_comm]))
  have one i : S.int (1 : Iwasawa R S.LevelClassGroup) (f i) = 0 := by simpa using mul i 1 1
  have add i (μ ν : Iwasawa R S.LevelClassGroup) : S.int (μ + ν) (f i) = S.int μ (f i) + S.int ν (f i) := moment_add_left _ _ (hf i).fn.continuous
  obtain ⟨t, t1, t2⟩ : ∃ t : Iwasawa R S.LevelClassGroup → DualNumber R, (∀ μ, (t μ).fst = aug R _ μ) ∧ ∀ μ, (t μ).snd = ∑ i, c i * S.int μ (f i) :=
    ⟨fun μ => (_, _), fun _ => rfl, fun _ => rfl⟩
  refine ⟨.mk' ⟨⟨t, by ext <;> simp [t1, t2, one]⟩, fun μ ν => TrivSqZeroExt.ext (by simp [t1]) ?_⟩ fun μ ν => by
    ext <;> simp [t1, t2, add, mul_add, Finset.sum_add_distrib], t1, t2⟩
  simp only [DualNumber.snd_mul, t1, t2, mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem exists_dual (x : S.Λ →+* R) : ∃ y : S.Λ →+* DualNumber R, (∀ μ, (y μ).fst = x μ) ∧ ∀ μ, (y μ).snd = derivationCombination x f c μ :=
  let ⟨t, a, b⟩ := exists_tangent hf c
  ⟨t.comp (Pt.taylor x), fun _ => (a _).trans (Pt.aug_taylor ..), fun _ => b _⟩

set_option maxHeartbeats 600000 in
theorem Model.lift (M : Model S (S.set \ E.P) id D) (o : Over A x) {v v'} (hv : D.map x *ᵥ v = 0) (hv' : D.map x *ᵥ v' + D.map (derivationCombination x f c) *ᵥ v = 0) (s : R) :
    ∃ b', Lift S A (chi x) (comb f c) (fun g => val x M.B v g + (chi x g * s - s)) (fun w => val x M.a v w + s) b' := by
  obtain ⟨y, y1, y2⟩ := exists_dual hf c x
  have l1 g : (chi y g).fst = chi x g := y1 _
  have l2 g : (chi y g).snd = chi x g * comb f c g := by simp only [chi_apply y, y2, derivationCombination, comb, pointDerivative_of x (hf _).fn, Finset.mul_sum, mul_left_comm]
  have ξ := coch_comb (A := A) hf c
  obtain ⟨u, u1, u2⟩ : ∃ u : Fin n → DualNumber R, (∀ i, (u i).fst = v i) ∧ ∀ i, (u i).snd = v' i := ⟨fun i => (_, _), fun _ => rfl, fun _ => rfl⟩
  have hu : D.map y *ᵥ u = 0 := by
    ext i
    · simpa [Matrix.mulVec, dotProduct, TrivSqZeroExt.fst_sum, y1, u1] using congrFun hv i
    · simpa [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, y1, u1, y2, u2, Finset.sum_add_distrib] using congrFun hv' i
  have H : Fam S A (S.set \ E.P) (chi y) (val y M.B u) (val y M.a u) := by
    obtain ⟨B, _, _, _, _, _, _, ov⟩ : ∃ (B : Type) (_ : CommRing B) (_ : CA.IsCNL B) (_ : Algebra A B) (_ : Algebra B (DualNumber R))
        (_ : IsLocalHom (algebraMap A B)) (_ : IsScalarTower A B (DualNumber R)), Over B y := by
      have : PComplete p A := ⟨CA.isAdicComplete_of_le (I := maximalIdeal A) ((Ideal.span_singleton_le_iff_mem _).2 o.p_mem) (Submodule.fg_span_singleton _)⟩
      obtain ⟨j, hj, e⟩ := o
      obtain ⟨t, t1, t2⟩ := exists_tangent hf c
      let al := (t.comp (mapCoeff S.LevelClassGroup (algebraMap A R))).toAlgebra
      refine ⟨Iwasawa A S.LevelClassGroup, _, inferInstance, inferInstance, al, ⟨fun a h => by simpa using h.map (aug A _)⟩, .of_algebraMap_eq fun a => ?_,
        Pt.taylor j, ⟨fun a h => hj.1 _ (Pt.aug_taylor j a ▸ h.map (aug A _))⟩, RingHom.ext fun μ => ?_⟩
      · have z i (r : R) : S.int (algebraMap R (Iwasawa R S.LevelClassGroup) r) (f i) = 0 := by simpa [UnitsAndCharacters.additiveCharacter_one (hf i).mem.1] using int_of (hf i).fn r 1
        change _ = t (mapCoeff _ _ _)
        ext <;> simp [t1, t2, z, TrivSqZeroExt.algebraMap_eq_inl']
      · change _ = t ((Pt.taylor j).map (mapCoeff _ _) μ)
        rw [← Pt.taylor_map, Pt.map, ← e]
        exact TrivSqZeroExt.ext (by rw [y1, t1, Pt.aug_taylor]) ((y2 _).trans (t2 _).symm)
    have : CharP (DualNumber R) p := charP_of_injective_algebraMap (R := R) TrivSqZeroExt.inl_injective p
    have H := ((M.spec ov).1 u hu).1
    have r : (MatRep.ofChar (chi y).toHomUnits).IsRep A S.set := .ofChar o.p_mem
      (((o.cont.algebraMap (DualNumber R)).mul ((IsCont.const 1).add ((ξ.cont.algebraMap _).mul (.const .eps)))).congr fun g => by
        ext <;> simp [l1, l2, TrivSqZeroExt.algebraMap_eq_inl]) fun g h => Units.ext (chi_unr y h)
    have := (r.cocycles_extend B S.isLevel.toIsPrimeSet).le (x := fun g _ => val y M.B u g)
      ⟨fun g h => funext fun _ => by simp [H.mul, Matrix.mulVec, dotProduct], .pi fun _ => H.cont, fun g h => funext fun _ => H.unr g h⟩
    exact ⟨⟨this.cont.apply (), H.unr⟩, H.mul, H.eq⟩
  have v1 {κ : Type} (B : κ → _) i : (val y B u i).fst = val x B v i := by simp [val, dotProduct, TrivSqZeroExt.fst_sum, y1, u1]
  refine ⟨fun g => (val y M.B u g).snd + chi x g * comb f c g * s,
    ⟨(H.cont.map ((TrivSqZeroExt.sndHom R R).restrictScalars A)).add ((o.cont.mul ξ.cont).mul (.const s)), fun g h => by simp [H.unr g h, ξ.unr g h]⟩,
    fun g h => ?_, fun w hw => ⟨(val y M.a u w).snd, fun g hg => ?_⟩⟩
  · simp only [H.mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul, l1, l2, v1, map_mul, comb, (hf _).mem.1, map_add, mul_add, Finset.sum_add_distrib]; ring
  · simp only [H.eq w hw g hg, TrivSqZeroExt.snd_sub, DualNumber.snd_mul, l1, l2, v1]; ring

theorem derivationCombination_det (x : S.Λ →+* R) : derivationCombination x f c D.det = ∑ i : Fin n × Fin n, x (D.adjugate i.2 i.1) * derivationCombination x f c (D i.1 i.2) := by
  obtain ⟨y, y1, y2⟩ := exists_dual hf c x
  have k {B : Type} [CommRing B] (d : B →+ B) (h : ∀ a b, d (a * b) = a * d b + b * d a) (M : Matrix (Fin n) (Fin n) B) :
      d M.det = ∑ i : Fin n × Fin n, M.adjugate i.2 i.1 * d (M i.1 i.2) := Near.der_det (.mk' d.toIntLinearMap h) M
  have := k (.mk' (fun a : DualNumber R => .inr a.snd) (by simp [add_smul])) (fun a b => by ext <;> simp [mul_comm]) (y.mapMatrix D)
  rw [← y.map_det, ← y.map_adjugate] at this
  simpa [TrivSqZeroExt.snd_sum, y1, y2, mul_comm] using congrArg TrivSqZeroExt.snd this

theorem lift_adj (x : S.Λ →+* R) (h : derivationCombination x f c D.det = 0) (j) (r : R) :
    ∃ v', D.map x *ᵥ v' + D.map (derivationCombination x f c) *ᵥ (r • fun i => x (D.adjugate i j)) = 0 := by
  obtain ⟨y, y1, y2⟩ := exists_dual hf c x
  refine ⟨r • fun i => derivationCombination x f c (D.adjugate i j), ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add]
  refine smul_eq_zero_of_right _ (funext fun i => ?_)
  have : (y ((D * D.adjugate) i j)).snd = 0 := by rw [D.mul_adjugate]; by_cases e : i = j <;> simp [e, (y2 _).trans h]
  simp only [Matrix.mul_apply, map_sum, map_mul] at this
  simpa [Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, y1, y2, Finset.sum_add_distrib] using this

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
