import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.Towers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical Matrix.Norms.Operator

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.Hecke
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.TwistAdmissibility (th_cont th_mul det_rat dec unr scalar_det_GL1 scalar_GL1_val)
open GeneralLinearForms.Proofs₂.UnramifiedCharacterClassNumber (tv kk localComponent_det_GL1)

theorem idele {k : Type} [Field k] [NumberField k] {η : (Ad k)ˣ →* ℂ} (a : IsChar η) :
    ∃ χ : IdeleClassGroup (𝓞 k) k →ₜ* Circle, ∀ v e, IsUnramifiedWithValueAt η v e → charAt v χ = e := by
  let χ₀ : (Ad k)ˣ →* Circle :=
    { toFun := fun z => ⟨η z, by simpa [Submonoid.unitSphere] using a.abs z⟩
      map_one' := Circle.ext (map_one η)
      map_mul' := fun x y => Circle.ext (map_mul η x y) }
  have hc : Continuous χ₀ := a.cont.subtype_mk _
  let χ : IdeleClassGroup (𝓞 k) k →ₜ* Circle :=
    ⟨QuotientGroup.lift _ χ₀ (by rintro _ ⟨x, rfl⟩; exact Circle.ext (a.triv x)), (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hc⟩
  refine ⟨χ, fun v e b => ?_⟩
  have hv : ∀ ϖ : (v.adicCompletion k)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v ϖ) : ℂ) = e := fun ϖ hϖ => by
    rw [← zpow_one e, ← b ϖ 1 hϖ, det_jFin]; rfl
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k 1 v).1
  have ex : ∃ z : ℂ, ∀ ϖ : (v.adicCompletion k)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → (χ (IdeleClassGroup.ofAdicCompletion (𝓞 k) k v ϖ) : ℂ) = z := ⟨_, hv⟩
  rw [charAt, dif_pos ex, ← ex.choose_spec ϖ hϖ, hv ϖ hϖ]

theorem units {k : Type} [Field k] [NumberField k] {η : (Ad k)ˣ →* ℂ} (a : IsChar η) : ∃ D : ℕ, 0 < D ∧ Lev Set.univ 1 fun g : G k 1 => th1 η g ^ D := by
  have Bs := adelic_analysis_basis_statement k
  have C := adelicAnalysis_aux_three_holds k 1
  have fin := eventually_cofinite.1 (s_IwahoriForms_St_chU k η a).1
  choose d d0 hd using fun l => (s_KernelsHeckeCharacters_St_chS k η a l).2
  refine ⟨∏ l ∈ fin.toFinset, d l, Finset.prod_pos fun l _ => d0 l, C.lev _ _ _ ((th_cont a).pow _) fun v _ y g hy => ?_⟩
  obtain ⟨t, rfl, h1, -⟩ := dec C v 1 y hy
  have : th1 η (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) ^ (∏ l ∈ fin.toFinset, d l) = 1 := by
    by_cases hv : v ∈ fin.toFinset
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d hv
      have e : th1 η (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) ^ d v = 1 := hd v t h1
      rw [hc, pow_mul, e, one_pow]
    · obtain ⟨e, he, -⟩ := not_not.1 (mt fin.mem_toFinset.2 hv)
      have e : th1 η (finitePlaceEmbedding v (blockScalarDiagonal 1 t)) = 1 := unr Bs he t h1
      rw [e, one_pow]
  show th1 η _ ^ _ = th1 η _ ^ _
  rw [th_mul, mul_pow, this, mul_one]

theorem pinf_det_eq_det_ginf₃ {k : Type} [Field k] [NumberField k] (g : G k 1) : pinf (GeneralLinearGroup.det g).val = (GeneralLinearGroup.det (glInfiniteComponent g)).val := by
  show pinf (Matrix.det g.val) = Matrix.det ((pinf (k := k)).mapMatrix g.val)
  rw [RingHom.map_det]

theorem val_rat {k : Type} [Field k] [NumberField k] (Bs : AdeleComponentProperties k) (x : kˣ) (ξ : 𝓞 k) (hx : x.val = algebraMap (𝓞 k) k ξ) (w : Pl k) :
    Valued.v (GeneralLinearGroup.det (gv w (rat (blockScalarDiagonal 1 x) : G k 1))).val = w.intValuation ξ := by
  rw [tv Bs x w, ← HeightOneSpectrum.valuation_of_algebraMap (K := k), hx]
  exact HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (ξ : k)

theorem prime (u : Pl ℚ) : ∃ p : ℕ, 0 < p ∧ q u = p ∧ u.intValuation (p : 𝓞 ℚ) = WithZero.exp (-1 : ℤ) ∧ ∀ w : Pl ℚ, w ≠ u → w.intValuation (p : 𝓞 ℚ) = 1 := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨p, rfl⟩ := e.surjective u
  have pr : Prime ((p : ℕ) : 𝓞 ℚ) := (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).1 (by rw [map_natCast]; exact Nat.prime_iff_prime_int.1 p.2)
  have mx : (Ideal.span {((p : ℕ) : 𝓞 ℚ)}).IsMaximal :=
    ((Ideal.span_singleton_prime pr.ne_zero).2 pr).isMaximal (mt Ideal.span_singleton_eq_bot.1 pr.ne_zero)
  refine ⟨p, p.2.pos, by rw [q, (he p).1], HeightOneSpectrum.intValuation_singleton _ pr.ne_zero
    (mx.eq_of_le (e p).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (((he p).2 p).1.2 dvd_rfl))).symm, e.surjective.forall.2 fun l n => ?_⟩
  rw [HeightOneSpectrum.intValuation_eq_one_iff, ((he l).2 p).1, Nat.prime_dvd_prime_iff_eq l.2 p.2]
  exact fun h => n (congrArg e (Subtype.ext h))

theorem finite_order {η : (Ad ℚ)ˣ →* ℂ} (a : IsChar η) : ∃ (t : ℝ) (m : ℕ), 0 < m ∧ ∀ v e, IsUnramifiedWithValueAt η v e → (e * qs v (t * I)) ^ m = 1 := by
  have Bs := adelic_analysis_basis_statement ℚ
  have C := adelicAnalysis_aux_three_holds ℚ 1
  obtain ⟨D, D0, hL⟩ := units a
  obtain ⟨t, ht⟩ := (adelic_analysis_character_statement ℚ).2 η a
  refine ⟨t, D, D0, fun u e hch => ?_⟩
  obtain ⟨p, p0, qp, hu, hw⟩ := prime u
  obtain ⟨x, hx⟩ : ∃ x : ℚˣ, x.val = algebraMap (𝓞 ℚ) ℚ p := ⟨Units.mk0 _ (by rw [map_natCast]; exact_mod_cast p0.ne'), rfl⟩
  set X : G ℚ 1 := rat (blockScalarDiagonal 1 x) with hX
  have val : ∀ w : Pl ℚ, Valued.v (GeneralLinearGroup.det (gv w X)).val = w.intValuation (p : 𝓞 ℚ) := val_rat Bs x p hx
  set A : G ℚ 1 := finitePlaceEmbedding u (gv u X) with hA
  set B : G ℚ 1 := jE (glInfiniteComponent X) with hB
  have e1 : th1 η X = 1 := by unfold th1; rw [hX, det_rat]; exact a.triv _
  have eB : GeneralLinearGroup.det B = zr ℚ (Real.log p) := by
    obtain ⟨-, z1, z2⟩ := (adelic_analysis_logarithm_statement ℚ).zr (Real.log p)
    refine Units.ext (Bs.ext _ _ ?_ fun w => ?_)
    · have t1 : (GeneralLinearGroup.det X).val = (p : Ad ℚ) := by
        rw [hX, det_rat, Proofs₂.TwistAdmissibility.det_scalar_GL1]
        show algebraMap ℚ (Ad ℚ) x.val = _
        rw [hx, map_natCast, map_natCast]
      rw [pinf_det_eq_det_ginf₃, hB, (C.jE _).1, ← pinf_det_eq_det_ginf₃, t1, z1, Module.finrank_self, Nat.cast_one, div_one, Real.exp_log (by exact_mod_cast p0), map_natCast, map_natCast]
    · rw [localComponent_det_GL1, hB, (C.jE _).2 w, z2]; simp
  have e2 : th1 η B = qs u (t * I) := by
    unfold th1
    rw [eB, ht, qs, qp, ofReal_natCast, cpow_def_of_ne_zero (by exact_mod_cast p0.ne'), ← natCast_log]
    congr 1; ring
  have e3 : th1 η A = e := by
    have := hch (GeneralLinearGroup.det (gv u X)) 1 (by rw [val u, hu])
    rw [scalar_det_GL1, zpow_one] at this
    exact this
  have e4 : th1 η (X * A⁻¹ * B⁻¹) ^ D = 1 := by
    have := hL (X * A⁻¹ * B⁻¹) 1 ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    · simp only [one_mul] at this; rw [this]; unfold th1; simp
    · have g1 : glInfiniteComponent (X * A⁻¹ * B⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, map_inv, hA, hB, (C.jF u _).1, (C.jE _).1]; simp
      rw [g1, Units.val_one, sub_self, norm_zero]
    · rw [Units.val_one, map_one, norm_one]
      refine kk Bs C _ ?_
      have g2 : gv v (X * A⁻¹ * B⁻¹) = gv v X * (gv v A)⁻¹ * (gv v B)⁻¹ := by simp only [map_mul, map_inv]
      rw [g2]
      by_cases hv : v = u
      · subst hv
        rw [hA, hB, (C.jF v _).2.1, (C.jE _).2 v]; simp
      · rw [hA, hB, (C.jF u _).2.2 v hv, (C.jE _).2 v, inv_one, mul_one, mul_one]
        have := ((Bs.nrm v (GeneralLinearGroup.det (gv v X)).val).2.1 0).1 (by rw [val v, hw v hv]; simp)
        simpa using this
  have e5 : th1 η X = th1 η (X * A⁻¹ * B⁻¹) * (th1 η A * th1 η B) := by
    rw [mul_comm (th1 η A), ← th_mul, ← th_mul]; congr 1; group
  have e6 := congrArg (· ^ D) e5
  simp only [e1, one_pow, e2, e3] at e6
  rw [mul_pow, e4, one_mul] at e6
  exact e6.symm

end UnramifiedPlaces.PotentialAutomorphy.Hecke
