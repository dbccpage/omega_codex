import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalModels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.DeepPrimesOneField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.ScalarAllPlaces
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Rescaling
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂ Approx twist
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {B : Base p} {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {V : Values B W} {ν : Ch L}
  {S : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {Λ R C A : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [Algebra R A] [IsScalarTower ℂ_[p] R A]

theorem Deep.HasMu.exists_root (hμ : Deep.HasMu L.toSubgroup) (g) : ∃ ζ : B.fld L g, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine ⟨⟨ζ, fun s => (BalancedPairs.fixes_iff h s.1).2 ?_⟩, .of_map_of_injective (f := (B.fld L g).val) h Subtype.val_injective⟩
  rw [← B.eps_dec (g := g)]; exact hμ _ s.2

set_option maxHeartbeats 800000 in
theorem Jet.multivector_of_exp [IsIso B] (𝔖 : Setup V) (hν : IsFix ν) {𝔏 : Locals p}
    (bal : ∀ v : B.PrimesAboveP L, Balanced W (𝔖.F v.K) (𝔏.Fr v.K) (𝔖.vec v.K).u (𝔏.Bd v.K)) (J : Jet X R A) (hT : J.Takes V ν)
    (hμ : Deep.HasMu L.toSubgroup)    (c : Bool → Aˣ) (y : Bool → L.toSubgroup)
    (h : ∀ S [Fact (IsLevel L.toSubgroup S)], Wide B X.S₀ ν S → ∃ z : Chars (Cl L.toSubgroup S) C → ∀ δ, Multi δ,
      IsAnalytic (base W ν J.chars) (localToClassGroup B L S) z ∧ HasFar (base W ν J.chars) (localToClassGroup B L S) z (fun v => 𝔏.Fr v.K) W.top ∧
      ∀ t, (edge B L S).Far fun n δ => ∀ (ζ : Roots p ℂ_[p]) χ, χ = (edge B L S).θ ζ n * δ → (∀ v, High W.top (χ.comp (localToClassGroup B L S v))) →
        (∏ v : B.PrimesAboveP L, weightFactorial₂ W t (B.comp v.emb (tw ν χ))) •
          z (up C χ) _ (ePos (fun v : B.PrimesAboveP L => 𝔏.Fr v.K) t (blk (base W ν J.chars) (localToClassGroup B L S) (up C χ))) =
        c t * (χ (toCl _ S (y t)) * V.scal t J.ϰ n (tw ν χ) : ℂ_[p]) • (edge B L S).val J.ι (V.Θ X ν S t) χ) :
    Nonempty (Multivector C V 𝔏 X ν J.ι J.chars) := by
  have : IsScalarTower (PadicAlgCl p) ℂ_[p] A := .to₁₂₄ _ _ C _
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℂ_[p] C).injective
  have pro {ν : Ch L} (hν : IsFix ν) (v : B.PrimesAboveP L) : BalancedPairs.Pro (B.comp v.emb ν) := fun u m => hν.inertia.elim fun e h =>
    Scal.root_near (show (B.comp v.emb ν u : ℂ_[p]) ^ p ^ e = 1 from congrArg Units.val (h _ _ (Scal.loc_artin_mem_inertia B v.emb m)))
  have ch (v i u) : (J.chars v i u : A) = algebraMap R A (J.η v i u) := rfl
  have smooth (v i) : IsLocallyConstant (J.chars v i) := ((J.isSph v).smooth i).comp (Units.map _)
  have kill (v i) : BalancedPairs.Kills (J.chars v i) := fun a k n e => Units.ext <| by
    suffices (J.η v i a : R) = 1 by rw [ch, this]; exact map_one _
    obtain ⟨j, h⟩ := J.unram v
    replace h (i) (ne : i ≠ j) : (J.η v i a : R) = 1 := congrArg Units.val (h i ne a (BalancedPairs.norm_root n e))
    refine (eq_or_ne i j).elim (fun q => ?_) (h i)
    rw [q, ← Fintype.prod_eq_single j h, J.ϰ_units v a (BalancedPairs.norm_root n e), (pro J.fix v).kills a k n e]; exact map_one _
  choose b s hol b0 same loc using fun v => bal v (hμ.exists_root _) C A (J.chars v)
    ((B.comp v.emb J.ϰ).toMonoidHom.comp (Units.map (Vec.ofUnramifiedQuadraticIntegers (𝔖.F v.K)).toMonoidHom)) (smooth v) fun a => by
      simp only [ch, ← map_prod, IsScalarTower.algebraMap_apply ℂ_[p] R A]
      exact congrArg _ (J.ϰ_units v _ (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers (𝔖.F v.K) a))
  obtain ⟨k, hk⟩ := BalancedPairs.exists_sq C (c true * c false)⁻¹
  replace hk : k ^ 2 * (c true * c false) = 1 := hk ▸ (c true * c false).inv_mul
  choose! z an far val using h
  refine ⟨{
    z S := BalancedPairs.rescale (localToClassGroup B L S) (z S) (fun v χ => b v (Multivectors.up C (B.comp v.emb ν) * χ)) (toCl _ S (y true))⁻¹ k
    s t n δ := k * c t * ∏ v, s v t n (B.comp v.emb ν * δ v)
    y := (y true)⁻¹ * y false
    point := J.point
    smooth := smooth
    distinct := fun v i j n => (J.generic v i j n 0).imp fun u h => by
      rw [zpow_zero, one_smul] at h; rw [ch, ch, ← map_sub]; exact h.map _
    s_congr := fun t n δ δ' e => congrArg _ (Finset.prod_congr rfl fun v _ => same v t n _ _ fun u m => congrArg (_ * ·) (e v u m))
    analytic := fun S _ w => BalancedPairs.analytic_rescale _ _ _ (an S w) fun v => (hol v).translate _
    far := fun S _ w => BalancedPairs.far_rescale _ _ _ (far S w) fun v _ => b0 v _
    hasΘ := fun S _ w => (hT S w.sub w.unr).imp_right fun h t => (h t).1
    val := fun S _ w => ?_ }⟩
  let site (v : B.PrimesAboveP L) := Scal.site B (toCl L.toSubgroup S) v.emb
  have sπ (v) : (site v).π = localToClassGroup B L S v := rfl
  let e (v : B.PrimesAboveP L) := Units.map (Int.castRingHom ℤ_[p]).toMonoidHom (B.sign v.emb)
  have ell (v : B.PrimesAboveP L) (u : v.Kˣ) (h : ‖u.1‖ = 1) : ((edge B L S).ℓ ((site v).π u)).toAdd = ((e v : ℤ_[p]) : ℚ_[p]) * Vec.logNorm u.1 :=
    (Scal.ell_comp B _ _ u h).trans (by simp [e])
  choose _ _ ne using fun (v : B.PrimesAboveP L) t => FarAux.exists_far (𝔖.vec v.K) (site v) t (FarAux.isCc_nebentypusIndicator (J.line v))
    (FarAux.support_nebentypusIndicator_subset _) (FarAux.nebentypusIndicator_central_mul (𝔖.F v.K) (J.isSph v) (B.comp v.emb J.ϰ).toMonoidHom (J.ϰ_units v)) _ (ell v) (pro hν v)
    fun z => by simpa [z] using FarAux.nebentypusIndicator_of_mem (J.line v) 1
  refine ((Edge.Far.all fun v => (site v).far_of (C := ℂ_[p]) _ (ell v) ((site v).of_far (Scal.far_mul (Scal.comp_fin B v.emb hν.fin) (pro hν v) (loc v)))).and
    ((Edge.Far.all (val S w)).and (Edge.Far.all fun v => Edge.Far.all (ne v)))).mono ?_
  have alt := (an S w).alt
  clear loc val ne an far
  rintro n δ - ⟨loc, val, ne⟩ ζ χ eχ high
  obtain ⟨η, hη⟩ := Vec.exists_unit_roots 𝔖.𝔈 ζ
  have wts (v : B.PrimesAboveP L) (σ : Emb p v.K) : wt ⇑(B.comp v.emb ν * χ.comp (localToClassGroup B L S v)) σ = wt (χ.comp (localToClassGroup B L S v)) σ := by
    rw [wt_mul, wt_of_finOrder _ (Scal.comp_fin B v.emb hν.fin), zero_add]
  replace loc (v : B.PrimesAboveP L) := loc v ζ η hη (χ.comp (localToClassGroup B L S v))
    (one_mul (χ.comp (localToClassGroup B L S v)) ▸ (FarAux.pos_of_high (t := true) 𝔖.basic (𝔖.F v.K) .one (high v)).1) (fun _ _ => by rw [← eχ, sπ, Algebra.algebraMap_self_apply, ContinuousMonoidHom.comp_toFun])
    (fun σ => (high v σ).imp fun _ => And.imp_right (wts v σ).trans)
    fun a k x y => ⟨((pro hν v).mul (BalancedPairs.pro_comp χ _)).kills a k x y, fun i => kill v i a k x y⟩
  dsimp only at loc
  have cp : ⇑(Blk.cp p A) = algebraMap ℂ_[p] A := UniformSpace.Completion.ext (Blk.isHom_scalarMap p A).cont (continuous_algebraMap ℂ_[p] A)
    fun a => (Blk.cp_coe_eq_algebraMap a).trans (IsScalarTower.algebraMap_apply _ ℂ_[p] A a)
  refine ⟨?_, fun t => ?_⟩
  · rw [Finset.prod_mul_distrib, Finset.prod_comm, Finset.prod_congr rfl fun v _ => (loc v).1, Fintype.prod_bool, mul_mul_mul_comm, ← sq, hk, one_mul, cp, map_prod]
    simp only [Basic.P, wts]
  have a (v : B.PrimesAboveP L) : B.comp v.emb ν * χ.comp (localToClassGroup B L S v) = B.comp v.emb (tw ν χ) := rfl
  have s0 : V.scal t J.ϰ n (tw ν χ) ≠ 0 := by
    simp only [Values.scal, 𝔖.u_eq, ← a]
    refine Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero ?_ (pow_ne_zero _ (Units.ne_zero _))
    have pos := FarAux.pos_of_high (t := t) 𝔖.basic (𝔖.F v.K) (Scal.comp_fin B v.emb hν.fin) (high v)
    exact (ne v t ζ χ eχ (B.comp v.emb ν * χ.comp (localToClassGroup B L S v)) (by rw [sπ]) pos).1
  have tow := IsScalarTower.algebraMap_apply ℂ_[p] C A
  replace val := val t ζ χ eχ high
  have blocks : blk (base W ν J.chars) (localToClassGroup B L S) (Multivectors.up C χ) = fun v i => blk₁ W (J.chars v i) (B.comp v.emb ν * χ.comp (localToClassGroup B L S v)) := by
    ext v i u
    rw [Blk.twist_apply, Blk.twist_apply, base]
    generalize (∏ σ : Emb p v.K, Blk.emb A σ) ^ W.top = τ
    show (J.chars v i u : A) * Blk.cp p A (B.comp v.emb ν u) * τ u * _ = J.chars v i u * τ u * algebraMap ℂ_[p] A (B.comp v.emb ν u * χ (localToClassGroup B L S v u))
    rw [cp, Chars.map_apply, ← tow, map_mul]; ring
  rw [blocks] at val ⊢
  simp only [← a] at val
  have key := BalancedPairs.all_places (alt (Multivectors.up C χ) fun v i => blk₁ W (J.chars v i) (B.comp v.emb ν * χ.comp (localToClassGroup B L S v)))
    (hPos (fun v : B.PrimesAboveP L => 𝔏.Bd v.K) t _) (ePos (fun v : B.PrimesAboveP L => 𝔏.Fr v.K) t _) fun v => (loc v).2 t
  rw [Finset.prod_mul_distrib, mul_assoc, ← Nat.cast_prod, ← nsmul_eq_mul, val, Finset.prod_smul] at key
  generalize hq : (∏ v : B.PrimesAboveP L, (𝔖.vec v.K).u t _ n _ • _ : A) = q at key
  obtain rfl : algebraMap ℂ_[p] A (V.scal t J.ϰ n (tw ν χ)) = q := by
    have := congrArg (algebraMap R A) J.ϰ_p
    simp only [map_prod, ← ch, ← IsScalarTower.algebraMap_apply] at this
    have u (K : PField p) : Blk.primeUnit₂ = Values.pUnit K := rfl
    simp only [← hq, a, u, Values.scal, 𝔖.u_eq, Algebra.smul_def, Chars.mul_apply, Chars.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, map_prod, map_mul, map_pow,
      Finset.prod_mul_distrib, Finset.prod_pow, Fin.prod_const, this]
    rw [mul_comm (_ ^ W.N)]
  rw [BalancedPairs.rescale_apply, show cond t 1 ((y true)⁻¹ * y false) = (y true)⁻¹ * y t by cases t <;> simp, map_mul (toCl _ S), map_inv (toCl _ S),
    Edge.val_chars_map _ _ _ fun _ => (tow _).symm]
  refine (s0.isUnit.map (algebraMap ℂ_[p] A)).mul_left_cancel ?_
  generalize z S _ _ (hPos _ _ _) = Z at key ⊢
  simp only [Algebra.smul_def, map_mul, Units.val_mul, Chars.map_apply, ← tow, Chars.map_comp] at key ⊢
  linear_combination algebraMap ℂ_[p] A (χ (toCl _ S (y true))⁻¹) * k * key

end ArtinSoluble.L.Multivectors
