import Gln.GaussianModel.Cohomology.Lifting.Defs
import Gln.GaussianModel.Cohomology.Lifting.Sections.Syzygy
import Gln.GaussianModel.Cohomology.Lifting.Sections.UniformRegularity
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FiniteMaps

noncomputable section

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety Function TensorProduct Filter
open MvPolynomial (C)

variable {k : Type} [Field k] (X : Variety k)

abbrev line : Variety k := X.poly fun _ : Unit => 0

abbrev var : (line X).Form := X.polyVar _ ()

variable {X} (S : X.System (Fin 2)) (N : ℕ)

theorem exists_constant {g : X.G} {p : MvPolynomial Unit X.A} (h : p ∈ (line X).deg g) :
    ∃ a ∈ X.deg g, ∃ q : MvPolynomial Unit X.A, q ∈ (line X).deg g ∧ C a + .X () * q = p := by
  classical
  obtain ⟨a, q, rfl⟩ : ∃ a q, C a + .X () * q = p := p.induction_on (motive := fun p => ∃ a q, C a + .X () * q = p) (fun a => ⟨a, 0, by simp⟩)
    (fun _ _ ⟨a, q, u⟩ ⟨b, r, v⟩ => ⟨a + b, q + r, by rw [← u, ← v, map_add]; ring⟩) fun q _ _ => ⟨0, q, by simp [mul_comm]⟩
  have (d : Unit →₀ ℕ) : Finsupp.weight (fun _ => (0 : X.G)) d = 0 := by simp [Finsupp.weight_apply]
  rw [mem_poly] at h
  exact ⟨a, by simpa [MvPolynomial.coeff_X_mul'] using h 0, q, (X.mem_poly _).2 fun d => by simpa [this, eq_comm (a := (0 : Unit →₀ ℕ))] using h (.single () 1 + d), rfl⟩

def pencil : (line X).Form := ⟨S.deg, (C (S.val 1) - C (S.val 0) * .X () : MvPolynomial Unit X.A),
  sub_mem ((X.polyMap _).map_mem (S.mem 1)) ((line X).mul_mem ((X.polyMap _).map_mem (S.mem 0)) (var X).mem (add_zero S.deg))⟩

def ideal : Ideal (line X).A := .span {(var X).val ^ (N + 1)} ⊔ .span {(pencil S).val}

instance : (line X).Homog (ideal S N) :=
  ⟨.sup (Ideal.homogeneous_span _ _ (forall_eq.2 ⟨_, SetLike.pow_mem_graded (N + 1) (var X).mem⟩)) (Ideal.homogeneous_span _ _ (forall_eq.2 ⟨_, (pencil S).mem⟩))⟩

abbrev thick : Variety k := (line X).cut (ideal S N)

abbrev fromThickening : Map (thick S N) X := (X.polyMap _).comp ((line X).cutMap _)

instance instAffinePolyMapUnitOfNatG : (X.polyMap fun _ : Unit => 0).Affine := ⟨Ideal.le_radical⟩

theorem isNilpotent_var : IsNilpotent (((line X).cutMap (ideal S N)).ring (var X).val) :=
  ⟨N + 1, (map_pow ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))⟩

theorem isNilpotent_eqn : IsNilpotent ((fromThickening S N).ring (S.val 1)) := by
  convert (Commute.all ((fromThickening S N).ring (S.val 0)) _).isNilpotent_mul_left (isNilpotent_var S N)
  exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))

theorem ideal_le {A : Type} [CommRing A] (f : X.A →+* A) (h : f (S.val 1) = 0) :
    .span {.X () ^ (N + 1)} ⊔ .span {C (S.val 1) - C (S.val 0) * .X ()} ≤ RingHom.ker (MvPolynomial.eval₂Hom f (0 : Unit → A)) := by
  simp [Ideal.span_le, h]

abbrev toThickening : Map S.special (thick S N) := (S.fromSpecial.toPoly (fun _ : Unit => 0) 0 fun _ => zero_mem _).toCut (ideal S N)
  (ideal_le S N S.fromSpecial.ring (Ideal.Quotient.mk_singleton_self _))

instance : (toThickening S N).Linear := ⟨fun c => MvPolynomial.eval₂Hom_C S.fromSpecial.ring (0 : Unit → _) (algebraMap k X.A c)⟩

theorem from_toThickening : (fromThickening S N).comp (toThickening S N) = S.fromSpecial := Map.ext (RingHom.ext (MvPolynomial.eval₂Hom_C S.fromSpecial.ring (0 : Unit → _))) rfl

theorem affine_of_comp {Y Z : Variety k} (f : Map Y X) (g : Map Z Y) (e : Y.irr = X.irr.map f.ring) (h : (f.comp g).Affine) : g.Affine :=
  ⟨by rw [e, Ideal.map_map]; exact h.out⟩

instance : (toThickening S N).Affine := affine_of_comp (fromThickening S N) _ (X.irr.map_map (X.polyMap fun _ : Unit => 0).ring _) (by rw [from_toThickening]; infer_instance)

theorem exists_series (W : Type) [Ring W] [Algebra k W] : ∃ φ : (line X).A ⊗[k] W →ₐ[k] X.A ⊗[k] PowerSeries W,
    (∀ (g : X.G), ∀ z ∈ (thick S N).O.timesDeg W g, ∃ y, (Arrow.of ((line X).cutMap (ideal S N)) (.id k W)).ring y = z ∧ φ y ∈ X.O.timesDeg (PowerSeries W) g) ∧
    (∀ y, (Arrow.of S.fromSpecial (residue k W)).ring (φ y) = (Arrow.of (toThickening S N) (.id k W)).ring ((Arrow.of ((line X).cutMap _) (.id k W)).ring y)) ∧
    ∀ y, (Arrow.of ((line X).cutMap (ideal S N)) (.id k W)).ring y = 0 → ∃ u v, φ y = S.eqn PowerSeries.X * u + (1 ⊗ₜ (PowerSeries.X ^ N)) * v := by
  obtain ⟨ψ, const, x⟩ : ∃ ψ : MvPolynomial Unit X.A →ₐ[k] X.A ⊗[k] PowerSeries W, (∀ a, ψ (C a) = a ⊗ₜ 1) ∧ ∀ i, ψ (.X i) = 1 ⊗ₜ .X :=
    ⟨(Algebra.TensorProduct.map (.id k X.A) (Polynomial.aeval PowerSeries.X)).comp
      ((MvPolynomial.aeval (R := X.A) fun _ => (1 ⊗ₜ .X : X.A ⊗[k] Polynomial k)).restrictScalars k), by simp, by simp⟩
  obtain ⟨φ, e⟩ : ∃ φ : (line X).A ⊗[k] W →ₐ[k] X.A ⊗[k] PowerSeries W, ∀ p w, φ (p ⊗ₜ w) = ψ p * 1 ⊗ₜ PowerSeries.C w :=
    ⟨Algebra.TensorProduct.lift ψ (Algebra.TensorProduct.includeRight.comp ⟨PowerSeries.C, fun c => by rw [Algebra.algebraMap_eq_smul_one (A := PowerSeries W)]; ext; simp [PowerSeries.coeff_C, Algebra.algebraMap_eq_smul_one]⟩) fun p w =>
      MvPolynomial.induction_on (motive := fun p => Commute (ψ p) (1 ⊗ₜ PowerSeries.C w)) p
      (by simp [Commute, SemiconjBy, const]) (fun _ _ => by rw [map_add]; exact .add_left)
      fun _ _ h => by rw [map_mul]; exact h.mul_left (by simp [Commute, SemiconjBy, x, PowerSeries.X_mul]), fun _ _ => rfl⟩
  refine ⟨φ, fun g z m => ?_, fun y => ?_, fun y z => ?_⟩
  · refine Mod.times_induction m ?_ fun _ _ ⟨y, a, b⟩ ⟨z, c, d⟩ => ⟨y + z, by rw [map_add, a, c], map_add φ y z ▸ add_mem b d⟩
    rintro _ ⟨p : MvPolynomial Unit X.A, m, rfl⟩ w
    refine ⟨p ⊗ₜ w, Arrow.ring_tmul .., ?_⟩
    rw [e, p.as_sum, map_sum, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    simpa [MvPolynomial.monomial_eq, const, x, Finsupp.weight_apply] using Mod.tmul_mem_times (M := X.O) ((X.mem_poly _).1 m d) (PowerSeries.X ^ d () * PowerSeries.C w)
  · refine y.inductionOn (fun (p : MvPolynomial Unit X.A) w => ?_) fun _ _ a b => by simp only [map_add, a, b]
    have : (Arrow.of S.fromSpecial (residue k W)).ring (ψ p) = p.eval₂ S.fromSpecial.ring 0 ⊗ₜ 1 :=
      p.induction_on (motive := fun p => (Arrow.of S.fromSpecial (residue k W)).ring (ψ p) = p.eval₂ S.fromSpecial.ring 0 ⊗ₜ 1)
        (by simp [const]) (by simp +contextual [add_tmul]) (by simp [x, show residue k W .X = 0 from PowerSeries.constantCoeff_X])
    rw [e, map_mul, this, Arrow.ring_tmul, Arrow.ring_tmul, Arrow.ring_tmul, Algebra.TensorProduct.tmul_mul_tmul, map_one, mul_one, one_mul]
    exact congrArg _ (PowerSeries.constantCoeff_C w)
  have : ((ideal S N).restrictScalars k).mkQ.rTensor W y = (Arrow.of ((line X).cutMap (ideal S N)) (.id k W)).ring y :=
    y.inductionOn (fun p w => (Arrow.ring_tmul (.of ((line X).cutMap (ideal S N)) (.id k W)) p w).symm) fun _ _ a b => by rw [map_add, map_add, a, b]; rfl
  obtain ⟨y, rfl⟩ := (rTensor_mkQ W ((ideal S N).restrictScalars k)).le (this.trans z)
  refine y.inductionOn (fun p w => ?_) fun _ _ ⟨u, v, a⟩ ⟨u', v', b⟩ => ⟨u + u', v + v', by rw [map_add, map_add, a, b]; noncomm_ring⟩
  obtain ⟨a : MvPolynomial Unit X.A, b : MvPolynomial Unit X.A, h⟩ := Ideal.mem_span_pair.1 ((Ideal.span_insert ..).ge p.2)
  replace h : (C (S.val 1) - C (S.val 0) * .X ()) * b + .X () ^ N * (.X () * a) = p.1 :=
    .trans (by ring) (show a * .X () ^ (N + 1) + b * (C (S.val 1) - C (S.val 0) * .X ()) = _ from h)
  refine ⟨ψ b * 1 ⊗ₜ .C w, ψ (.X () * a) * 1 ⊗ₜ .C w, (e p.1 w).trans ?_⟩
  rw [← h, ← mul_assoc (S.eqn _), ← mul_assoc (1 ⊗ₜ _), ← add_mul]
  simp [const, x, System.eqn]

variable [X.Projective]

section

variable (I : Ideal (line X).A) [(line X).Homog I] (nil : IsNilpotent (((line X).cutMap I).ring (var X).val))

include nil

theorem finite_cut : ((X.polyMap _).comp ((line X).cutMap I)).ring.Finite := by
  let _ := ((X.polyMap _).comp ((line X).cutMap I)).ring.toAlgebra
  let f : MvPolynomial Unit X.A →+* ((line X).cut I).A := ((line X).cutMap I).ring
  have ⟨n, z⟩ := nil
  constructor
  convert IsIntegral.fg_adjoin_singleton (R := X.A) (x := f (.X ())) ⟨.X ^ n, Polynomial.monic_X_pow n, (Polynomial.eval₂_X_pow ..).trans z⟩
  exact (eq_top_iff.2 fun a _ => Quotient.inductionOn a fun p => MvPolynomial.induction_on (motive := (f · ∈ Algebra.adjoin X.A {f (.X ())})) p
    (Subalgebra.algebraMap_mem _) (fun _ _ => by rw [map_add]; exact add_mem) fun _ _ m => by rw [map_mul]; exact mul_mem m (Algebra.subset_adjoin rfl)).symm

theorem projective_cut : ((line X).cut I).Projective := .of_finite _ (finite_cut I nil) bijective_id Map.Affine.out

theorem polarises_cut {h : X.G} (pol : X.Polarises h) : ((line X).cut I).Polarises h :=
  pol.comap _ (finite_cut I nil).to_isIntegral injective_id Map.Affine.out (pol.ample.comap ((X.polyMap _).comp ((line X).cutMap I)) surjective_id)

end

instance : (thick S N).Projective := projective_cut _ (isNilpotent_var S N)

theorem finrank_ann_le {Y : Variety k} [Y.Projective] (f : Map Y X) [f.Linear] {t : Y.A} (mem : t ∈ Y.deg 0) {g : X.G}
    (h : ∀ p ∈ Y.deg (f.deg g), ∃ a ∈ X.deg g, ∃ q ∈ Y.deg (f.deg g), f.ring a + t * q = p) :
    Module.finrank k ((Mod.ker (Y.O.mul ⟨0, t, mem⟩)).deg (f.deg g)) ≤ Module.finrank k (X.deg g) := by
  let τ := (LinearMap.mulLeft k t).domRestrict (Y.deg (f.deg g))
  have : Module.Finite k (X.deg g) := .iff_fg.2 (X.fg_deg g)
  have : Module.Finite k (Y.deg (f.deg g)) := .iff_fg.2 (Y.fg_deg _)
  have a : Module.finrank k ((Mod.ker (Y.O.mul ⟨0, t, mem⟩)).deg (f.deg g)) ≤ Module.finrank k τ.ker := LinearMap.finrank_le_finrank_of_injective
    (f := ⟨⟨fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩) fun _ _ e => Subtype.ext (Subtype.ext congr(($e).1.1))
  have b : Y.deg (f.deg g) ≤ (X.deg g).map f.alg.toLinearMap ⊔ τ.range := fun p m =>
    let ⟨a, u, q, v, e⟩ := h p m; e ▸ Submodule.add_mem_sup ⟨a, u, rfl⟩ ⟨⟨q, v⟩, rfl⟩
  linarith [(Submodule.finrank_mono b).trans (Submodule.finrank_add_le_finrank_add_finrank ..), τ.finrank_range_add_finrank_ker, (X.deg g).finrank_map_le f.alg.toLinearMap]

theorem exists_thick {h : X.G} (pol : X.Polarises h) : ∃ c m, ∀ N {r} (V : (thick S N).System (Fin (r + 1))), V.deg = h → Nonempty (Thick c m V) := by
  have : IsNoetherianRing (line X).A := inferInstanceAs (IsNoetherianRing (MvPolynomial Unit X.A))
  obtain ⟨c, good⟩ := eventually_atTop.1 <| eventually_goodMod (B := line X) (h := h) (var X).mem (.span {(pencil S).val}) fun I _ m => by
    have nil : IsNilpotent (((line X).cutMap I).ring (var X).val) := ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)⟩
    have := projective_cut I nil
    exact ((polarises_cut I nil pol).eventually_good ((line X).cut I).O 0).mono fun n g => ⟨‹_›, (good_cut I).1 (by rwa [zero_add] at g)⟩
  refine ⟨c, fun n => Module.finrank k (X.deg (n • h)), ?_⟩
  rintro N r V rfl
  have one (n : ℕ) : GoodMod (ideal S N) (c • V.deg + n • V.deg : (thick S N).G) := by
    rw [← add_smul]; simpa only [pow_zero, colon_one] using! good (c + n) (by simp) (N + 1) 0
  refine ⟨(polarises_cut _ (isNilpotent_var S N) pol).ample, _, ((line X).cutMap _).map_mem (var X).mem, isNilpotent_var S N, fun n => (good_cut _).2 (one n).2,
    fun n => (one n).ker (var X).mem ?_, fun n => finrank_ann_le (fromThickening S N) _ ?_⟩
  · rw [← add_smul]; simpa only [← colon_sup, pow_zero, colon_one] using! good (c + n) (by simp) N (0 + 1)
  · rintro _ ⟨p, m, rfl⟩
    obtain ⟨a, u, q, v, rfl⟩ := exists_constant m
    exact ⟨a, u, _, ⟨q, v, rfl⟩, rfl⟩

end GaussianCohomology.Lift.Sections
