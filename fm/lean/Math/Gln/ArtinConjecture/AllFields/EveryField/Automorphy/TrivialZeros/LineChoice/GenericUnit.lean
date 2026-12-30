import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.FrobeniusImage
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Normalisations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioShapiro
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Primitivity
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.LineChoice.Eigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Vanishing
noncomputable section
set_option maxHeartbeats 500000
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Gal Iwasawa
open MC (𝕆 𝔸 evAt measureRingMap Xi)
open scoped Classical Matrix Polynomial MC
variable {p n : ℕ} [Fact p.Prime] {O Λ Λ' G H : Type} [CommRing O] [IsScal p O] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ']
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {ψ η : H →* Λˣ}
local notation "𝐙" => Multiplicative ℤ_[p]

def Triv (ψ : H →* Λˣ) : Prop := ∀ g, (ψ g).1 - 1 ∈ maximalIdeal Λ

theorem Triv.map (h : Triv ψ) (f : Λ →+* Λ') [IsLocalHom f] : Triv ((Units.map f.toMonoidHom).comp ψ) := fun g => by simpa using map_nonunit f _ (h g)
theorem Triv.mul (h : Triv ψ) (k : Triv η) : Triv (ψ * η) := fun g => by
  convert add_mem (Ideal.mul_mem_right (η g).1 _ (h g)) (k g) using 1; simp [sub_mul]

local instance : IsLocalHom (algebraMap Λ (𝕆 Λ)) := ⟨fun _ u => by_contra fun n => MC.𝕆.maximalIdeal_eq.ge (Ideal.mem_map_of_mem _ n) u⟩

theorem ev_of (h : Triv ψ) (g) : evAt ψ (of _ g) = algebraMap Λ _ (ψ g) := ArtinAllFields.Pt.ofChr_of _ (MC.Det.small p (h.map (algebraMap Λ (𝕆 Λ)))) g
theorem ev_const (a : 𝕆 Λ) : evAt ψ (algebraMap _ _ a) = a := ArtinAllFields.Pt.ofChr_algebraMap ..
theorem map_const (f : Λ →+* Λ') [IsLocalHom f] (a : Λ) : MC.𝕆.map f (algebraMap _ _ a) = algebraMap _ _ (f a) := by
  rw [← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]

theorem prim_tw {θ : 𝔸 Λ H} {φ : H →ₜ* G} (h : IsPrimitive (push _ φ θ)) (s : Triv ψ) : push _ φ (MC.tw ψ θ) ≠ 0 := fun z => h <| by
  have := charP_residueField (𝕆 Λ) (Fact.out : p.Prime)
  obtain ⟨a, b, -⟩ := MC.Det.tw_spec s
  have one (g) : residue (𝕆 Λ) (algebraMap Λ _ (ψ g)) = 1 := Ideal.Quotient.eq.2 (s.map (algebraMap Λ (𝕆 Λ)) g)
  have : mapCoeff H (residue (𝕆 Λ)) = (mapCoeff H (residue (𝕆 Λ))).comp (MC.tw ψ) := ringHom_ext' (pIdeal p _ H) natCast_mem_pIdeal
    (fun g => by rw [mapCoeff_of]; exact of_sub_one_mem_adicIdeal _ g) (fun r => by rw [RingHom.comp_apply, a])
    fun g => by rw [RingHom.comp_apply, b, map_mul, mapCoeff_algebraMap, one, map_one, one_mul]
  rw [← push_mapCoeff, this, RingHom.comp_apply, push_mapCoeff, z, map_zero]
  exact .zero

def IsNonzeroAtTwist (φ : H →ₜ* G) (lam : H →* 𝐙) (χ : G →* Oˣ) {E : Scal O} (θ : 𝔸 E.Λ H) (α : E.Λ) : Prop := ∃ (ψ : H →* E.Λˣ) (π : 𝐙 →* E.Λ), Triv ψ ∧ π (.ofAdd 1) = α ∧
  (∀ g, ψ g = algebraMap O _ (χ (φ g)) * π (lam g)) ∧ evAt ψ θ ≠ 0

section
variable [Algebra O Λ] {θ : 𝔸 Λ H} {φ : H →ₜ* G} (h : IsPrimitive (push _ φ θ)) (lam : H →* Multiplicative ℤ_[p])
include h

theorem generic_inj (α : Λ) : ∀ᶠ χ in GenericTwists.generic O G, ∀ (E : Scal O) (i : Λ →+* E.Λ) [IsLocalHom i], i.comp (algebraMap O _) = algebraMap _ _ → Function.Injective i →
    i α - 1 ∈ maximalIdeal _ → IsNonzeroAtTwist φ lam χ (measureRingMap i θ) (i α) := by_contra fun n => n <| by
  obtain ⟨_, _, _, m⟩ : IsDomain Λ ∧ CharZero Λ ∧ IsLocalHom (algebraMap O Λ) ∧ α - 1 ∈ maximalIdeal _ := by_contra fun k => n <| .of_forall fun _ E i _ c inj m =>
    (k ⟨inj.isDomain i, ((algebraMap E.Λ E.κ).comp i).charZero, ⟨fun a u => .of_map (algebraMap O E.Λ) a (c ▸ u.map i)⟩, fun u => m (by simpa using u.map i)⟩).elim
  obtain ⟨π, s, e⟩ := exists_char_padicInt (p := p) _ (PComplete.mem_maximalIdeal p Λ) m
  replace s : Triv (π.comp lam) := fun _ => s _
  filter_upwards [GenericTwists.generic_small, GenericTwists.evAt_generic (O := O) (push _ φ (MC.tw (π.comp lam) θ))] with χ sm ne E i _ c inj _
  replace sm := Triv.map sm (algebraMap O Λ)
  have t := (Triv.mul (ψ := ((Units.map (algebraMap O Λ).toMonoidHom).comp χ).comp φ.toMonoidHom) (fun _ => sm _) s).map i
  refine ⟨_, i.toMonoidHom.comp ((Units.coeHom _).comp π), t, congrArg i e, fun g => by simp [← c], fun z => prim_tw h s (ne (MC.𝕆.ext fun k => inj ?_))⟩
  generalize (Units.map (algebraMap O Λ).toMonoidHom).comp χ = ψ at *
  obtain ⟨a, b, -⟩ := MC.Det.tw_spec s
  have : (evAt ((Units.map i.toMonoidHom).comp (ψ.comp φ.toMonoidHom * π.comp lam))).comp (measureRingMap i) =
      (MC.𝕆.map i).comp ((evAt ψ).comp ((push _ φ).toRingHom.comp (MC.tw (π.comp lam)))) := by
    refine MC.Det.hom_ext (fun g => ?_) (by simp [measureRingMap, a, ev_const]) fun g => ?_ <;> rw [RingHom.comp_apply, measureRingMap, mapCoeff_of, ev_of t]
    exacts [t.map (algebraMap _ (𝕆 E.Λ)) g, by simp [b, ev_const, ev_of sm, map_const, mul_comm]]
  rw [← MC.𝕆.coeff_map, ← MC.𝕆.coeff_map, map_zero, ← z]
  exact congrArg _ (DFunLike.congr_fun this θ).symm

theorem generic_root (𝔷 : Ideal Λ) {Q : Λ[X]} (mon : Q.Monic) : ∀ᶠ χ in GenericTwists.generic O G, ∀ (E : Scal O) (i : Λ →+* E.Λ) [IsLocalHom i] (α),
    i.comp (algebraMap O _) = algebraMap _ _ → RingHom.ker i = 𝔷 → α - 1 ∈ maximalIdeal _ → Q.eval₂ i α = 0 → IsNonzeroAtTwist φ lam χ (measureRingMap i θ) α := by
  have key (B : Type) [CommRing B] [IsDomain B] [Algebra Λ B] [Module.Finite Λ B] (a : B) : ∀ᶠ χ in GenericTwists.generic O G, ∀ (E : Scal O) (i : Λ →+* E.Λ) [IsLocalHom i] (α),
      i.comp (algebraMap O _) = algebraMap _ _ → α - 1 ∈ maximalIdeal _ → ∀ f : B →+* E.Λ, Function.Injective f → f.comp (algebraMap _ _) = i → f a = α →
      IsNonzeroAtTwist φ lam χ (measureRingMap i θ) α := by
    have := isCNL_of_finite_of_isDomain (algebraMap Λ B) (RingHom.finite_algebraMap.2 ‹_›)
    have : IsLocalHom (algebraMap Λ B) := ((local_hom_TFAE (algebraMap Λ B)).out 1 5).2 (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _))
    have : PComplete p B := .of_mem (maximalIdeal _) (by simpa using map_nonunit (algebraMap Λ B) _ (PComplete.mem_maximalIdeal p Λ))
    let := ((algebraMap Λ B).comp (algebraMap O _)).toAlgebra
    filter_upwards [generic_inj (O := O) (φ := φ) (θ := measureRingMap (algebraMap Λ B) θ) (by rwa [measureRingMap, push_mapCoeff, isPrimitive_mapCoeff]) lam a]
    rintro χ H E i _ α c m f inj rfl rfl
    have : IsLocalHom f := ((local_hom_TFAE f).out 1 5).2 (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Λ) _ (by
      rw [Ideal.comap_comap, maximalIdeal_comap]; infer_instance)))
    convert H E f c inj m using 1
    exact ext_coeff fun _ _ => by simp only [measureRingMap, coeff_proj_mapCoeff, MC.𝕆.map_map]
  have := mon.finite_adjoinRoot
  filter_upwards [(Algebra.QuasiFinite.finite_primesOver (S := AdjoinRoot Q) 𝔷).eventually_all.2
    fun 𝔮 m => haveI := m.1; key (AdjoinRoot Q ⧸ 𝔮) (Ideal.Quotient.mk _ (.root Q))] with χ H E i _ α c k m r
  exact H (RingHom.ker (AdjoinRoot.lift i α r)) ⟨RingHom.ker_isPrime _, ⟨by ext; simp [← k]⟩⟩ E i α c m _ (RingHom.kerLift_injective _)
    (RingHom.ext fun _ => AdjoinRoot.lift_of r) (AdjoinRoot.lift_root r)
end

theorem int_dirac {f : H → Λ} (c : IsCont Λ f) (g : H) (a : Λ) : GenericTwists.int (of Λ g - algebraMap _ _ a) f = f g - f 1 * a := GenericTwists.Has.eq fun e => (GenericTwists.uniform c e).mono fun U h => by
  convert sub_mem (h g) (Ideal.mul_mem_right a _ (h 1)) using 1
  simp [GenericTwists.riemannSum_apply, mul_sub, Finsupp.single_apply]; ring

variable {D : Setting p} {S T : D.K.Lev} {k : Kind O D} {E : Scal O} (R : ArtinLocalAlgebra E.κ)

def incl : Tay E E.Λ R := ⟨Algebra.algHom O E.Λ R, .id _ _, fun _ => Lat.r_const _, _, Submodule.fg_range (Algebra.linearMap E.Λ R), fun a => ⟨a, rfl⟩⟩
instance : IsLocalHom (incl R).pt := ⟨fun _ => id⟩

theorem exists_quot {U : Type} [CommRing U] [Algebra O U] (I : Ideal U) (h : IsCNL (U ⧸ I)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra O B) (f : U →ₐ[O] B), Function.Surjective f ∧ RingHom.ker f = I :=
  ⟨U ⧸ I, _, h, inferInstance, Ideal.Quotient.mkₐ O I, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩

theorem integ_incl (θ : 𝔸 E.Λ H) {f : H → E.Λ} (c : IsCont E.Λ f) :
    integ ((incl R).f ∘ meas θ) (fun g => algebraMap E.Λ R (f g)) = GenericTwists.inW R (GenericTwists.int θ fun g => algebraMap E.Λ (𝕆 E.Λ) (f g)) := by
  rw [GenericTwists.integ_sum' (θ := (incl R).f ∘ meas θ) (ι := Unit) (s := fun _ => 1) (μ := fun _ => θ) c fun a => by
    rw [Fintype.sum_unique]; exact Algebra.algebraMap_eq_smul_one (A := R) (meas θ a), Fintype.sum_unique, one_smul]

theorem isUnit_inW_of_ne_zero {a : 𝕆 E.Λ} (h : a ≠ 0) : IsUnit (GenericTwists.inW R a) := by
  rw [GenericTwists.inW, ← RingHom.comp_assoc, RingHom.comp_apply]
  exact RingHom.isUnit_map _ (IsLocalization.map_units (M := nonZeroDivisors (𝕆 E.Λ)) (FractionRing (𝕆 E.Λ)) ⟨a, mem_nonZeroDivisors_of_ne_zero h⟩)

theorem padicIntHom_smul_algebraMap (a : ℤ_[p]) (b : E.Λ) : padicIntHom p O a • algebraMap E.Λ R b = algebraMap E.Λ R (padicIntHom p E.Λ a * b) := by
  rw [map_mul, ← map_padicIntHom₂ (algebraMap O E.Λ), Algebra.smul_def, IsScalarTower.algebraMap_apply O E.Λ R]

theorem Triv.cont (s : Triv ψ) (lam : H →ₜ* 𝐙) : IsCont Λ fun h => padicIntHom p Λ (lam h).toAdd * ψ h :=
  have c : IsCont Λ fun a : ℤ_[p] => padicIntHom p Λ a := (MC.Annihilation.isCont_coeff (p := p) (R := Λ) 1).congr (by simp [MC.Annihilation.coeff_onePow])
  (c.comp (f := fun h => (lam h).toAdd) lam.continuous).mul (GenericTwists.isCont_small s)

theorem int_ev (s : Triv ψ) (θ : 𝔸 Λ H) : GenericTwists.int θ (fun g => algebraMap Λ (𝕆 Λ) (ψ g)) = evAt ψ θ := by
  have := GenericTwists.int_char (p := p) (χ := (Units.map (algebraMap Λ (𝕆 Λ)).toMonoidHom).comp ψ) θ (s.map (algebraMap Λ (𝕆 Λ)))
  exact this

theorem leibniz {ψ : H →* E.Λˣ} (s : Triv ψ) (lam : H →ₜ* 𝐙) (a b : 𝔸 E.Λ H) (z : evAt ψ a = 0) :
    integ ((incl R).f ∘ meas (a * b)) (fun h => algebraMap E.Λ R (padicIntHom p E.Λ (lam h).toAdd * ψ h)) =
      integ ((incl R).f ∘ meas a) (fun h => algebraMap E.Λ R (padicIntHom p E.Λ (lam h).toAdd * ψ h)) * GenericTwists.inW R (evAt ψ b) := by
  have c := GenericTwists.isCont_small s
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : H →* R, ⇑Ψ = fun h => algebraMap E.Λ R (ψ h) := ⟨(algebraMap E.Λ R).toMonoidHom.comp ((Units.coeHom _).comp ψ), rfl⟩
  obtain ⟨φ, val, -, -, d⟩ := (incl R).exists_ev (ψ := Ψ) (by rw [hΨ]; exact c.algebraMap R)
  replace val (θ) : φ θ = GenericTwists.inW R (evAt ψ θ) := by rw [← val, hΨ, integ_incl R θ c, int_ev s]
  have := (d lam).1 a b
  simp only [hΨ, padicIntHom_smul_algebraMap] at this
  rw [val a, val b, z, RingHom.map_zero, zero_mul, add_zero] at this
  exact this

theorem isUnit_integ {ψ : H →* E.Λˣ} (s : Triv ψ) (lam : H →ₜ* 𝐙) (π : G →ₜ* H) {g} (u : IsUnit (lam g).toAdd) {θ : 𝔸 E.Λ G} {μ : 𝔸 E.Λ H}
    (e : push _ π θ = (of (𝕆 E.Λ) g - algebraMap E.Λ (𝔸 E.Λ H) (ψ g)) * μ) (ne : evAt ψ μ ≠ 0) :
    IsUnit (integ ((incl R).f ∘ meas θ) fun h => padicIntHom p O (lam (π h)).toAdd • algebraMap E.Λ R (ψ (π h))) := by
  have pu := (incl R).integ_push ((s.cont lam).algebraMap R) π θ 1
  simp only [MonoidHom.map_one, one_mul, padicIntHom_smul_algebraMap] at pu ⊢
  rw [IsScalarTower.algebraMap_apply E.Λ (𝕆 E.Λ) (𝔸 E.Λ H)] at e
  rw [← pu, e, leibniz R s lam _ μ (by rw [map_sub, ev_of s, ev_const, sub_self]), integ_incl R _ (s.cont lam)]
  refine (isUnit_inW_of_ne_zero R ?_).mul (isUnit_inW_of_ne_zero R ne)
  rw [int_dirac (GenericTwists.isCont_𝕆 (s.cont lam))]
  simp only [map_one, toAdd_one, map_zero, zero_mul, sub_zero]
  exact (((u.map (padicIntHom p E.Λ)).mul (ψ g).isUnit).map (algebraMap E.Λ (𝕆 E.Λ))).ne_zero

variable (k) in
theorem euler_eq {A : Type} [CommRing A] [Algebra Λ A] (ρ : MatRep D.K.G (Fin (n + 1)) Λ) (π : D.K.G →* A) (g) :
    ∃ u, IsUnit u ∧ (1 - π g • (k.rep ρ g).map (algebraMap Λ A)).det = (ρ g).charpoly.aeval (π (if k.dual then g else g⁻¹)) * u := by
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly, Kind.rep, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  obtain ⟨r, e⟩ : ∃ r : MatRep D.K.G _ A, ∀ g, (ρ g).map (algebraMap Λ A) = r g := ⟨ρ.map (algebraMap Λ A), fun _ => rfl⟩
  split_ifs
  · refine ⟨_, (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit g⁻¹).map r).neg, ?_⟩
    rw [← Matrix.det_mul, Matrix.transpose_map, e, e, ← Matrix.det_transpose]
    congr 1; simp [sub_mul, ← map_mul]
  · refine ⟨_, ((Group.isUnit g).map π).pow (Fintype.card (Fin (n + 1))), ?_⟩
    rw [mul_comm, ← Matrix.det_smul, smul_sub, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]

variable (τ : Line k S)

theorem euler_line (y : MatRep D.K.G (Fin (n + 1)) Λ) :
    MC.euler y τ.T τ.T' = (1 - of (𝕆 Λ) (τ.T.toCl (frob τ.q.1)) • (y (frob τ.q.1)).map (algebraMap Λ (𝔸 Λ τ.T.LevelClassGroup))).det := by
  obtain ⟨a, b⟩ := Finset.mem_sdiff.1 (τ.new.ge (Finset.mem_singleton_self _))
  rw [Fld.Lev.mem_primes] at a b
  have e : D.K.ε (frob τ.q.1) = 1 := ((MC.Annihilation.isFrob _).isDeep_iff τ.q.2).1 (τ.le'.2 _ a b)
  rw [MC.euler, MC.eul, τ.new, Finset.prod_singleton, RingHom.map_det, map_sub, map_one]
  refine congrArg (fun M => Matrix.det (1 - M)) (Matrix.ext fun i k => ?_)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (𝔸 Λ τ.T.LevelClassGroup)]
  simp [MC.Det.universalTwist_apply, MC.Det.taut, MC.inc, e]

theorem factor {ρ y : MatRep D.K.G (Fin (n + 1)) Λ} [IsDomain Λ] (hy : ⇑y = k.rep ρ) (h : MC.Small τ.T y) {ψ : τ.T.LevelClassGroup →* Λˣ} (s : Triv ψ) {j g}
    (hg : g = τ.T.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) (r : (ρ (frob τ.q.1)).charpoly.IsRoot (ψ g)) (d : dsc (ρ (frob τ.q.1)) ≠ 0)
    (ne : evAt ψ (Xi D.B k.t j y τ.T) ≠ 0) :
    ∃ μ, push _ (low τ.le'.le) (Xi D.B k.t j y τ.T') = (of _ g - algebraMap Λ (𝔸 Λ τ.T.LevelClassGroup) (ψ g)) * μ ∧ evAt ψ μ ≠ 0 := by
  obtain ⟨u, hu, (e : push _ (low τ.le'.le) (Xi D.B k.t j y τ.T') = _)⟩ := MC.Xi_down D.B k.t j h τ.le'.le
  obtain ⟨v, hv, eu⟩ : ∃ v, IsUnit v ∧ MC.euler y τ.T τ.T' = (ρ (frob τ.q.1)).charpoly.aeval (of (𝕆 Λ) g) * v := by
    rw [euler_line, hy, hg]; exact euler_eq k ρ ((of (𝕆 Λ)).comp τ.T.toCl.toMonoidHom) _
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 r
  rw [eu, hQ, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_assoc, mul_assoc] at e
  refine ⟨_, e, ?_⟩
  rw [map_mul, map_mul, map_mul]
  refine mul_ne_zero (fun z => charpoly_derivative_eval_ne_zero_of_dsc d r ?_) (mul_ne_zero (hv.map _).ne_zero (mul_ne_zero ((hu.map _).map _).ne_zero ne))
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ev_of s, show (evAt ψ).comp (algebraMap Λ _) = algebraMap Λ _ from RingHom.ext fun a => by
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply Λ (𝕆 Λ) (𝔸 Λ τ.T.LevelClassGroup), ev_const], Polynomial.eval₂_at_apply, ← MC.𝕆.of_C] at z
  simpa [hQ, MC.𝕆.coeff_of, -MC.𝕆.of_C, (MC.𝕆.isLinear_coeff _).map_zero] using congrArg (MC.𝕆.coeff 0) z

variable {τ} {φ : τ.T.LevelClassGroup →ₜ* G} {lam : τ.T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hφ : φ (τ.T.toCl (frob τ.q.1)) = 1) (hl : ∀ g, τ.lam (τ.T'.toCl g) = lam (τ.T.toCl g))
include hφ hl

theorem isUnit_der {ρ y : MatRep D.K.G (Fin (n + 1)) E.Λ} (hy : ⇑y = k.rep ρ) (h : MC.Small τ.T y) {χ α} (sm : Line.IsSmall χ)
    (r : (ρ (frob τ.q.1)).charpoly.IsRoot α) (d : dsc (ρ (frob τ.q.1)) ≠ 0) {x : D.K.G → Mat n R} (hx : ∀ g, (ρ g).map (algebraMap _ _) = x g)
    (ne : IsNonzeroAtTwist φ (if k.dual then lam.toMonoidHom else lam.toMonoidHom⁻¹) χ (Xi D.B k.t ((algebraMap O _).comp k.j) y τ.T) α) :
    IsUnit (τ.der (χ.comp φ.toMonoidHom) (k.KuriharaMeasure τ.T' x) (x (frob τ.q.1) - 1).charpoly α τ.lam) := by
  obtain ⟨ψ, π, s, hπ, hψ, ne⟩ := ne
  replace sm : Line.IsSmall (χ.comp φ.toMonoidHom) := fun _ => sm _
  have one : lam (τ.T.toCl (frob τ.q.1)) = .ofAdd 1 := (hl _).symm.trans τ.lam_frob
  have a : ψ (τ.T.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = α := by rw [hψ]; split_ifs <;> simp [hφ, one, hπ]
  have ev (Q : E.Λ[X]) : ((Q.map (algebraMap _ R)).comp (.X + 1)).eval (algebraMap _ R α - 1) = algebraMap _ R (Q.eval α) := by
    simp [-Polynomial.eval_map_algebraMap]
  have rt : (x (frob τ.q.1) - 1).charpoly.eval (algebraMap _ R α - 1) = 0 := by rw [charpoly_sub_one, ← hx, Matrix.charpoly_map, ev, r, map_zero]
  have si : Simple (x (frob τ.q.1) - 1).charpoly α := ⟨a ▸ s _, by rw [rt, map_zero], by
    rw [charpoly_sub_one, ← hx, Matrix.charpoly_map, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.derivative_map, ev]
    simpa [Lat.r_const] using charpoly_derivative_eval_ne_zero_of_dsc d r⟩
  obtain ⟨-, u, hu, e⟩ := τ.der_Xi sm (incl R) h (x := x) (fun g => by simp only [hy, Kind.rep, ← hx]; split_ifs <;> rfl) si
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : τ.T'.LevelClassGroup →* R, ∀ g, Ψ g = algebraMap E.Λ R (ψ (low τ.le'.le g)) :=
    ⟨(algebraMap E.Λ R).toMonoidHom.comp ((Units.coeHom _).comp (ψ.comp (low τ.le'.le).toMonoidHom)), fun _ => rfl⟩
  rw [e, Line.der, (τ.twist_eq_iff sm si Ψ).2 ⟨(((GenericTwists.isCont_small s).algebraMap R).comp (low τ.le'.le).continuous).congr fun _ => (hΨ _).symm, fun g z => by
    rw [hl] at z; rw [hΨ, low_toCl, hψ]; split_ifs <;> simp [z, ← IsScalarTower.algebraMap_apply], by rw [hΨ, low_toCl, a]; exact ⟨rt, Lat.r_const _⟩⟩]
  obtain ⟨μ, e, ne⟩ := factor τ hy h s rfl (a ▸ r) d ne
  simp only [hΨ, show ∀ g, τ.lam g = lam (low τ.le'.le g) from fun g => by rw [← τ.T'.toCl_out g, hl, low_toCl]]
  exact hu.mul (isUnit_integ R s lam _ (by split_ifs <;> simp [one]) e ne)

theorem generic_fits (pr : IsPrimitive (push _ φ (Xi D.B k.t k.j (1 : MatRep D.K.G Unit O) τ.T))) (Z : Ideal (PlainUniversalRingEmpty O D n)) :
    ∀ᶠ χ in GenericTwists.generic O G, ∀ (E : Scal O) (z : _ →ₐ[O] E.Λ) (α), IsLocalHom z → RingHom.ker z = Z → plainSolutionIdeal O 0 D.F S ≤ RingHom.ker z →
      (NearRatio.xQ τ.q z).IsRoot (α - 1) → dsc (mx z (frob τ.q.1)) ≠ 0 → τ.Fits (χ.comp φ.toMonoidHom) z α := by
  have cnl := (Lo.std (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  have ex := exists_quot (O := O) (U := PlainUniversalRingEmpty O D n) (plainSolutionIdeal O (0 : Exp Empty n) D.F S)
  obtain ⟨B, _, _, _, f, su, ker⟩ := ex cnl
  clear cnl ex
  have loc : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom su).1⟩
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => (AnalyticLocalRing.loc (B := PlainUniversalRingEmpty O D n)).1 a (loc.1 _ (by rwa [f.commutes]))⟩
  have : PComplete p B := .of_mem (maximalIdeal _) (by simpa using map_nonunit (algebraMap O B) _ (IsScal.p_mem (p := p)))
  obtain ⟨ρ, hρ, rep, one⟩ := IsPt.rep (z := f) ⟨loc, _, Lo.std, ker.ge⟩
  obtain ⟨y, hy, h⟩ := exists_kind rep one k (le_sup_right.trans τ.le.le) τ.ne
  filter_upwards [GenericTwists.generic_small, generic_root (O := O) (prim_rep pr (algebraMap O B) h) (if k.dual then lam.toMonoidHom else lam.toMonoidHom⁻¹) (Z.map f)
    (ρ (frob τ.q.1)).charpoly_monic] with χ sm H E z α lz hZ sol r d
  obtain ⟨i, hi⟩ : ∃ i : B →+* E.Λ, ∀ a, i (f a) = z a :=
    ⟨f.toRingHom.liftOfSurjective su ⟨z.toRingHom, ker.trans_le sol⟩, f.toRingHom.liftOfRightInverse_comp_apply _ _ _⟩
  have : IsLocalHom i := ⟨su.forall.2 fun a u => (lz.1 a (hi a ▸ u)).map f⟩
  have e (g) : mx z g = (ρ g).map i := by simp only [← hρ, map_pointMatrix, hi]
  have r' := (root_iff z τ.q).1 r
  obtain ⟨ψ, π, s, a, b, ne⟩ := H E i α (RingHom.ext fun a => by simpa using hi (algebraMap O _ a))
    ((Ideal.map_comap_of_surjective f su _).symm.trans (congrArg _ (by ext; simp [← hZ, hi]))) (NearRatio.small_root τ.q (NearRatio.loc_comp lz _) r)
    (by rwa [← Polynomial.eval_map, ← Matrix.charpoly_map, ← e])
  obtain ⟨_, -, x⟩ := MC.Xi_map D.B k.t ((algebraMap O B).comp k.j) h le_rfl i
  obtain ⟨_, -, x⟩ := x τ.T le_rfl
  rw [x, map_mul, ← RingHom.comp_assoc, show i.comp (algebraMap O B) = algebraMap _ _ from RingHom.ext fun a => by simpa using hi (algebraMap O _ a)] at ne
  refine ⟨r, ?_, ?_⟩
  · rw [← map_pointMatrix]
    exact (sep_iff ((mx z (frob τ.q.1)).map (algebraMap _ E.κ))).2 (by simpa [← map_dsc_eq_dsc_map] using d)
  rw [e] at r' d
  exact isUnit_der E.pt hφ hl (ρ := ρ.map i) (funext fun g => show (y g).map i = _ by simp only [hy, Kind.rep]; split_ifs <;> rfl) (h.map i) sm r' d
    (fun g => (congrArg (Matrix.map · _) (e g).symm).trans (map_pointMatrix z (algebraMap E.Λ E.κ) g)) ⟨ψ, π, s, a, b, right_ne_zero_of_mul ne⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity

namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter Topology IsLocalRing NearRatio
open Iwasawa (IsPrimitive push)
open scoped Classical MC
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {B : Bases O A} {𝔜 : Chain O A} {E : Scal O}

section
variable {z z' : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ} {H : Subgroup (𝔾 p)} {𝔠 : Cond D.K} (h : conditionSolutionIdeal O 0 H 𝔠 S ≤ RingHom.ker z) (m : n ∈ 𝔠.zero) {q : TamePrime D.K} {α : E.Λ}
include h m

theorem t_zero (j : Fin (n + n + 1)) (e : j.1 = n) : z ((uP O D Empty _).t j) = 0 :=
  h (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero (P := (uP O D Empty _).toLoc) j (e.symm ▸ m))))

theorem root_up (r : (xQ q (z.comp (subSolutionHom O D _ 0 n))).IsRoot α) : (xQ q z).IsRoot α := r.dvd ⟨_, xQ_eq_mul_halves q z (t_zero h m)⟩

theorem isPt_half (l : IsLocalHom z) (st : Std D (0 : Exp Empty (n + n + 1)) H) : IsPt S (z.comp (subSolutionHom O D _ 0 n)) :=
  ⟨loc_comp l _, H, ⟨isAssociativeExponents_zero, st.2⟩, plainSolutionIdeal_sub st (c := 0) (by omega) (le_sup_left.trans h) fun j e => t_zero h m j (by rcases e with e | e <;> omega)⟩

theorem not_both (d : dsc (mx z (frob q.1)) ≠ 0) (r : (xQ q (z.comp (subSolutionHom O D _ 0 n))).IsRoot (α - 1)) : ¬ (xQ q (z.comp (subSolutionHom O D _ (n + 1) n))).IsRoot (α - 1) :=
  fun r' => charpoly_derivative_eval_ne_zero_of_dsc d ((root_iff z q).1 (root_up h m r)) <| by
    simpa [Polynomial.derivative_comp, r.eq_zero, r'.eq_zero] using
      congrArg (fun Q => (Polynomial.derivative Q).eval (α - 1)) ((xQ_eq_charpoly_comp z q).symm.trans (xQ_eq_mul_halves q z (t_zero h m)))

variable (q) in
theorem exists_root (l : IsLocalHom z) (ap : Apart (frob q.1) z) : ∃ α, α - 1 ∈ maximalIdeal _ ∧ (mx (z.comp (subSolutionHom O D _ 0 n)) (frob q.1)).charpoly.IsRoot α := by
  obtain ⟨a, e, -⟩ := ap
  have s : (xQ q z).Splits := by
    rw [xQ_eq_charpoly_comp, e, ← Polynomial.C_1]; exact (Polynomial.Splits.prod fun _ _ => .X_sub_C _).comp_X_add_C 1
  obtain ⟨β, r⟩ := (s.of_dvd (Summands₂.mon_Q _ _).monic.ne_zero ⟨_, xQ_eq_mul_halves q z (t_zero h m)⟩).exists_eval_eq_zero
    ((Summands₂.mon_Q _ _).degree.trans_ne (Nat.cast_ne_zero.2 n.succ_ne_zero))
  rw [← add_sub_cancel_right β 1] at r
  exact ⟨_, small_root q (loc_comp (loc_comp l _) _) r, (root_iff _ q).1 r⟩
end

theorem isLocal [Module.Finite O E.Λ] (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : IsLocalHom z := by
  have i : z.toRingHom.IsIntegral := .tower_top (algebraMap O _) _ (by
    rw [show z.toRingHom.comp _ = _ from z.comp_algebraMap]; exact fun a => Algebra.IsIntegral.isIntegral a)
  have : IsLocalHom z.toRingHom := ((local_hom_TFAE z.toRingHom).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i _))
  exact ⟨this.1⟩

variable (B) in
theorem generic_all {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {τ : Line k S} {φ : τ.T.LevelClassGroup →ₜ* G} {lam : τ.T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}
    (hφ : φ (τ.T.toCl (frob τ.q.1)) = 1) (hl : ∀ g, τ.lam (τ.T'.toCl g) = lam (τ.T.toCl g)) (pr : IsPrimitive (push _ φ (MC.Xi D.B k.t k.j (1 : MatRep D.K.G Unit O) τ.T)))
    {v : D.K.Prime} (hv : v.place ∈ A.set) {e : ℕ} (pos : 0 < e) {g} (c : IsConjugateInProP S (frob τ.q.1) g) (m : (frob v ^ e)⁻¹ * g ∈ off S) (r) :
    ∀ᶠ χ in GenericTwists.generic O G, τ.FitsAll (χ.comp φ.toMonoidHom) B r := by
  filter_upwards [GenericTwists.generic_small, (Set.finite_Iio r).eventually_all.2 fun n _ => (Set.finite_Iic n).eventually_all.2 fun b _ => generic_fits hφ hl pr (B.Z 0 n b S)] with χ sm H
  refine ⟨fun _ => sm _, fun n lt b seg E z α loc fin ker rt => ?_, ?_⟩
  · obtain ⟨ge, le⟩ := of_parallelLocus (B.isBase 0 _).prime fin ker
    have sol : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker z := le_sup_left.trans ge
    exact H n lt b (Nat.le_of_add_right_le seg.le) E z α loc ker sol (root_up ge rfl rt) (IsPt.dsc_mx_ne_zero_of_cj ⟨loc, _, Lo.std, sol⟩ c m (dsc_frob_pow_ne_zero (B.isBase 0 _) sol le hv pos))
  refine (prim_rep (prim_up (φ := .id _) (small_one τ.ne) (by rw [Iwasawa.push_id]; exact pr.of_push φ) τ.le'.le fun w m f => ?_)
    (B := D.B) (t := k.t) (j := k.j) (.id O) ((small_one (ι := Fin 1) τ.ne).mono τ.le'.le)).of_push _
  rw [τ.new, Finset.mem_singleton] at m
  subst m
  exact one_ne_zero (τ.lam_frob.symm.trans ((hl _).trans (lam.toMonoidHom.isOfFinOrder f).eq_one'))

variable {σ : Site k u} {P : Pt S N B}

section
variable {a : CommonLineData N σ} {τ : Line k S} (via : a.Via P) (o : a.MatchesLineData τ)
include via o

theorem root : (xQ τ.q P.a).IsRoot (a.α - 1) := (root_iff P.a τ.q).2 <|
  (congrArg (Polynomial.eval a.α) ((isPt_half (E := N.E) P.flag rfl (isLocal (E := N.E) P.z) Lo.std).cj o.conj)).trans via.2

theorem dsc_frob_ne_zero_of_apart {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (h : IsPt S z) (ap : Apart (frob P.v) z) : dsc (mx z (frob τ.q.1)) ≠ 0 := by
  obtain ⟨e, pos, m⟩ := via.1
  obtain ⟨a, k, inj⟩ := ap
  exact h.dsc_mx_ne_zero_of_cj o.conj m (dsc_pow_ne_zero k (inj e pos))

theorem not_second (U : IsUnobstructed₃ (𝔜.pt 0 (2 * D.b + 2 * D.b + 1)) S) {j y z'} (ap : Apart (E := N.E) (frob P.v) z')
    (l : Linked (E := N.E) 𝔜 S u j y (P.z.comp (toK O D Empty _)) z') : ¬ IsRoot (E := N.E) τ.q ((z'.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) a.α := by
  have h := (TrivialZeroProductFormula.conditionSolutionIdeal_le U _).trans l.mem
  refine not_both (E := N.E) h rfl (dsc_frob_ne_zero_of_apart via o ⟨l.loc, _, ⟨isAssociativeExponents_zero, .inl rfl⟩, le_sup_left.trans h⟩ ap) ?_
  rw [l.first, AlgHom.comp_assoc, toK_comp_subSolutionHom (by omega), ← AlgHom.comp_assoc, xQ_comp_toK]
  exact root via o
end

variable (σ P)

theorem often_via : ∃ᶠ a in σ.aims S N, a.Via P := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  have nw := (A.moving _ P.mem).not_mem_pPlaces
  have ε : D.K.ε (frob P.v) = 1 := ((MC.Annihilation.isFrob _).isDeep_iff nw).1 (A.isDeep P.mem _)
  have ker : off S ≤ D.K.ε.ker := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun g ⟨w, n, m⟩ => S.has_ε g (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w n m))
    (isClosed_singleton.preimage ((eps p).continuous.comp continuous_subtype_val))
  obtain ⟨(α : N.Λ), sm, rt⟩ := exists_root (E := N.E) P.flag rfl ⟨P.v, nw⟩ (isLocal (E := N.E) P.z) P.apart
  have lim : Tendsto (fun e : ℕ => (α ^ p ^ e).1) atTop (𝓝 1) := by
    obtain ⟨M, ρ, a, b, h⟩ := P.point
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (a := fun e => M * ρ ^ e) (fun e => ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M))
    refine (congrArg norm (P.ι_eq (α ^ p ^ e - 1))).ge.trans (h e _ ?_)
    rw [MC.𝕆.maximalIdeal_eq, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Iwasawa.pow_pow_sub_one_mem (PComplete.mem_maximalIdeal p N.Λ) sm e)
  refine frequently_bind.2 ((eventually_exists_retraction_tame_eq_one (S := k.X ⊔ S) (I := off S) (Subgroup.isClosed_topologicalClosure _) σ.𝒯 D.fixed_K
    (fun g ⟨w, n, m⟩ => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨w, fun h => n (.inr h), m⟩)) (frob P.v)).frequently.mono
    fun T h => frequently_bind.2 (h.mono ?_))
  rintro r ⟨lam, tm, H⟩
  refine frequently_iSup.2 ⟨lam, ?_⟩
  have tame : MC.Tame k.X.set ∅ lam := ⟨fun w m => tm.1 w (.inl m), nofun⟩
  rw [iSup_pos tame, frequently_map, frequently_inf_principal, frequently_comap]
  refine lim.frequently (H.frequently.mono ?_)
  rintro e ⟨h, m, c⟩
  have m' : (frob P.v ^ p ^ e)⁻¹ * (frob P.v ^ p ^ e * h) ∈ off S := by rwa [inv_mul_cancel_left]
  refine ⟨(frob P.v ^ p ^ e * h, α ^ p ^ e), rfl, ⟨D.K.ε.ker.mul_mem (D.K.ε.ker.pow_mem ε _) (ker m), c⟩, ⟨_, NeZero.pos _, m'⟩, ?_⟩
  have := root_pow rt (p ^ e)
  rwa [← (isPt_half (E := N.E) P.flag rfl (isLocal (E := N.E) P.z) Lo.std).pow m'] at this

variable (S N) in
theorem eventually_prim : ∀ᶠ a : CommonLineData N σ in σ.aims S N, a.r.φ (a.T.toCl a.g) = 1 ∧ IsPrimitive (push _ a.r.φ (MC.Xi D.B k.t k.j (1 : MatRep D.K.G Unit O) a.T)) := by
  have two : 2 ≤ Module.finrank ℚ_[p] σ.v.K := Nat.le_of_dvd Module.finrank_pos ⟨_, (L.Multivectors.ArtinFormalismRatio.two_half (K := σ.v.K)).symm⟩
  refine eventually_bind.2 ((eventually_exists_tame_isPrimitive_xi D.B k.t k.j (X := wildLev D.K) (k.X ⊔ S).isLevel.2 fun w m => ⟨p, m⟩).mono ?_)
  rintro T ⟨-, γ, tm, h⟩
  exact eventually_bind.2 ((residual_prim two tm h).mono fun r pr => eventually_iSup.2 fun _ => eventually_iSup.2 fun _ =>
    eventually_map.2 (eventually_inf_principal.2 (.of_forall fun x h => ⟨h.2.1, pr⟩)))

theorem eventually_fits : ∀ᶠ a in σ.aims S N, ∀ r, a.Via P → ∀ τ, a.MatchesLineData τ → a.Fits P τ r := by
  filter_upwards [eventually_prim S N σ]
  rintro ⟨T, ρ, lam, g, α⟩ ⟨one, pr⟩ r via τ o
  obtain rfl : τ.T = T := o.T
  have hφ : ρ.φ (τ.T.toCl (frob τ.q.1)) = 1 := (congrArg ρ.φ o.cl).trans one
  obtain ⟨e, pos, m⟩ := via.1
  have sol : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker P.z := le_sup_left.trans P.flag
  have loc := isLocal (E := N.E) P.z
  have de : τ.T.desc (ρ.φ.comp τ.T.toCl).toMonoidHom = ρ.φ.toMonoidHom := MonoidHom.ext fun c => by
    rw [← τ.T.toCl_out c]
    exact τ.T.desc_toCl (χ := (ρ.φ.comp τ.T.toCl).toMonoidHom) (fun g m => (congrArg ρ.φ ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one ρ.φ)) _
  simp only [CommonLineData.Fits, CommonLineData.tw, de]
  exact (generic_all B hφ o.lam pr P.mem pos o.conj m r).and <| (generic_fits hφ o.lam pr (RingHom.ker P.z)).mono fun χ H =>
    H N.E P.z α loc rfl sol (root_up (E := N.E) P.flag rfl (root via o)) (dsc_frob_ne_zero_of_apart via o ⟨loc, _, Lo.std, sol⟩ P.apart)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
