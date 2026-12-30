import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PointExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem translateGramDetNeZero_of_first (r1 : ProPGrothendieck.IR.R1) : ProPGrothendieck.IR.TranslateGramDetNeZero := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ ck eG cr cr' le u hM ir nt I _ ψ ev n inj hψ
  classical
  obtain ⟨⟨kk, tt, g1, g2, g3⟩, -⟩ := r1 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le u hM ir
  obtain ⟨f1, f2, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  have : NeZero (2 * h - 2) := ⟨by omega⟩
  have pt : ∀ φ : O →* ℂ_[p], Continuous φ → ∃ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ φ = e.toMonoidHom.comp χ := fun φ c => by
    obtain ⟨e, c', k⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp φ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp e, TrivSqZeroExt.continuous_fst.comp c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun k y).symm⟩
  have nm : ∀ φ : O →* ℂ_[p], Continuous φ → ∀ j, ‖φ (x j) - 1‖ < 1 := fun φ c j => by
    obtain ⟨e, c', rfl⟩ := pt φ c
    simpa [u.2.2.2] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := e) c' (isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_X j)))
  have pw : ∀ (φ : O →* ℂ_[p]) m, Continuous φ → Continuous (φ ^ m : O →* ℂ_[p]) := fun φ m c => (c.pow m).congr fun y => (MonoidHom.pow_apply ..).symm
  have iv : ∀ i, ψ i * ψ i ^ (p ^ n - 1) = 1 := fun i => by rw [mul_pow_sub_one (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), (hψ i).1]
  have key : ∀ φ : O →* ℂ_[p], Continuous φ → ∃ F : _ → ℂ_[p], ∀ i (e : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous e → ψ i * φ = e.toMonoidHom.comp χ → ∀ f, e f = F (ev i f) := fun φ c =>
    (eval_factors_through_expansion_at_point _ (nm φ c)).imp fun F k i e c' o => k _ _ e (nm _ (hψ i).2.1) (hψ i).2.2.1 c' (hψ i).2.2.2 fun j => u.2.2.2 j ▸ (DFunLike.congr_fun o (x j)).symm
  have ei : ∀ i f, ev i f = 0 → f = 0 := fun i f o => MvPowerSeries.ext fun d => by
    have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) (fun _ => 1) (fun e c _ => by
      obtain ⟨F, k⟩ := key (ψ i ^ (p ^ n - 1) * e.toMonoidHom.comp χ) ((pw _ _ (hψ i).2.1).mul (c.comp u.2.2.1))
      replace k := k i e c (by rw [← mul_assoc, iv, one_mul])
      rw [Fintype.sum_unique, one_mul, k, o, ← map_zero (ev i), ← k, map_zero]) d
    rw [Fintype.sum_unique, one_mul] at this
    exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
  let R := SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)
  have : IsDomain R := NoZeroDivisors.to_isDomain _
  let K := FractionRing R
  have ik := IsFractionRing.injective R K
  let N (H : Subgroup (MulAut Q)) : Submonoid (Function.End O) := ⟨⟨HomologyTrivialStabilizer₂ p (cs H) O, gi_comp⟩, gi_id⟩
  have hN : ∀ k ∈ N G, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y := by
    rintro k ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩
    refine ⟨continuous_induced_rng.2 (((hG c c1).1.comp continuous_subtype_val).congr fun v => (c2 v).symm), fun v w => Subtype.ext (by simp [c2]), fun v => ?_⟩
    rw [← inv_mul_cancel_right (k v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  have lN : N M ≤ N G := by
    rintro k ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩
    exact ⟨⟨_, ⟨c, ((hM c).1 c1).1, rfl⟩, c2⟩, c3⟩
  choose ρ _ hρ _ using fun i => tt_rep (R := R) (K := K) u (fun y => (f1 y).imp fun _ k => k.1) (N G) hN (g := 1) continuous_id (σ := .id _) continuous_id (τ := .id _) (fun _ => rfl) (n := 0) (y := 1) (fun _ => rfl)
    (by simp) (hψ i).2.2.1 rfl (f2 R _ (hψ i).2.2.1) ⟨.inl ⟨0, by omega⟩, mt (ei i _) (tt_x0 _)⟩ fun _ => rfl
  let ρ' i := (ρ i).comp (Submonoid.inclusion lN)
  have tr : ∀ i (k k' : N M) J t δ, IsSurfaceCohomologyMatrix x χ (k.1 ∘ k'.1) J t δ → (ρ' i k * ρ' i k').trace = algebraMap R K (ev i t) := fun i k k' J t δ e =>
    (congrArg trace (map_mul (ρ' i) _ _).symm).trans (hρ i _ _ _ _ e).1
  have sp : ∀ i, Submodule.span K (Set.range (ρ' i)) = ⊤ := fun i => span_eq_top_of_trace_gram_det_ne_zero _ (fun i => ⟨kk i, g1 i⟩) (by
    rw [show (of fun i j => _) = ((algebraMap R K).comp (ev i)).mapMatrix tt from Matrix.ext fun i i' => by
      obtain ⟨J, δ, e⟩ := g2 i i'
      exact tr _ _ _ _ _ _ e, ← RingHom.map_det]
    exact (map_ne_zero_iff _ ik).2 (mt (ei i _) g3))
  refine (gram_exists_trace_form_det_ne_zero_of_span_eq_top _ (span_eq_top_of_distinct_traces ρ' sp fun i j t => by_contra fun ne => ?_)).elim fun k hk => ?_
  swap
  · choose J t δ j using fun a b => (jm _ (lN (k a * k b).2)).1
    refine ⟨fun a => (k a).1, of t, fun a => (k a).2, fun a b => ⟨_, _, j a b⟩, fun o => hk ?_⟩
    rw [← map_zero (algebraMap R K), ← o, RingHom.map_det]
    congr 1
    ext a b
    simp only [of_apply, tr _ _ _ _ _ _ (j a b), RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, map_sum]
  obtain ⟨f, hf⟩ := equalTracesIntertwiner_holds K _ _ _ _ (sp i) t
  have f0 := (hf f).2 ⟨1, (one_smul _ _).symm⟩
  let ζ := ψ j * ψ i ^ (p ^ n - 1)
  have cζ : Continuous ζ := (hψ j).2.1.mul (pw _ _ (hψ i).2.1)
  have ex : ∃ m, ζ ^ p ^ m = 1 := ⟨n, by rw [mul_pow, ← pow_mul, mul_comm _ (p ^ n), pow_mul, (hψ i).1, (hψ j).1, one_pow, one_mul]⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun o => ne (inj (by
    have := Nat.find_spec ex
    rw [o, pow_zero, pow_one] at this
    rw [← mul_one (ψ i), ← this, mul_left_comm, iv, mul_one]))
  obtain ⟨φ, P, A, B, cφ, n1, n2, hP, k, mk, oA, oB, nt⟩ := nt (ζ ^ p ^ m) (pw _ _ cζ) (Nat.find_min ex (by omega)) (by rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hm, Nat.find_spec ex])
  rw [← Subgroup.map_subtype_commutator] at mk
  obtain ⟨k, mk, rfl⟩ := mk
  let ι : P →* N G := ⟨⟨fun k => ⟨⇑k.1, hP _ k.2⟩, rfl⟩, fun _ _ => rfl⟩
  obtain ⟨⟨J, t, δ, jt⟩, jm⟩ := jm _ (hP _ k.2)
  have et : ev i t = ev j t := by
    refine ik ((hρ i (ι k) _ _ _ jt).1.symm.trans ((trace_eq_on_commutator_of_projectively_eq ((ρ i).comp ι) ((ρ j).comp ι) f (fun q => (hf _).1 fun v => ?_) mk).trans (hρ j (ι k) _ _ _ jt).1))
    have : (ι q * Submonoid.inclusion lN v * ι q⁻¹).1 ∈ N M := by
      obtain ⟨v, ⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := v
      obtain ⟨⟨_, ⟨d, d1, rfl⟩, d2⟩, -⟩ := hP _ q.2
      obtain ⟨c1, c4⟩ := (hM c).1 c1
      refine ⟨⟨_, ⟨d * c * d⁻¹, (hM _).2 ⟨mul_mem (mul_mem d1 c1) (inv_mem d1), fun l o => funext fun y => ?_⟩, rfl⟩, fun y => (d2 _).trans (congrArg d ((c2 _).trans (congrArg c ?_)))⟩, (Subtype.prop _ : _ ∈ N G).2⟩
      · simpa using congrFun (c4 (l ∘ d) ⟨o.1.comp (hG d d1).1, fun y s => o.2.1 _ fun s' => s (by simpa using cr'.2 _ (hG _ (inv_mem d1)).1 _ s'), fun y s z s' => by
          simpa using o.2.2 _ (cr'.2 _ (hG d d1).1 _ s) _ (cr'.2 _ (hG d d1).1 _ s')⟩) (d⁻¹ y)
      · exact d.injective ((d2 _).symm.trans ((congrArg _ (q.1.apply_symm_apply y)).trans (d.apply_symm_apply _).symm))
    have := congrArg (ρ j (ι q⁻¹) * · * ρ i (ι q)) (show f.1 * ρ i _ = ρ j _ * f.1 from f0 ⟨_, this⟩)
    have w : ∀ i, ρ i (ι q⁻¹) * ρ i (ι q) = 1 := fun i => by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    change _ * (_ * ρ i (_ * _ * _)) * _ = _ * (ρ j (_ * _ * _) * _) * _ at this
    simp only [map_mul, mul_assoc, w, mul_one] at this
    rw [← mul_assoc (ρ j _) (ρ j _), w, one_mul] at this
    simp only [mul_assoc]
    exact this
  have it : ∀ s (e e' : SurfacePowerSeriesRing p h →+* ℂ_[p]), Continuous e → Continuous e' → φ = e.toMonoidHom.comp χ → φ * ζ ^ s = e'.toMonoidHom.comp χ → e t = e' t := fun s e => by
    induction s with
    | zero => exact fun e' c c' o o' => by rw [continuous_eval_mvPowerSeries_ext c c' fun y => by simpa [u.2.2.2] using DFunLike.congr_fun (o.symm.trans ((mul_one _).symm.trans o')) (x y)]
    | succ s ih =>
      intro e' c c' o o'
      obtain ⟨e₁, c₁, o₁⟩ := pt (φ * ζ ^ s) (cφ.mul (pw _ _ cζ))
      obtain ⟨F, k⟩ := key (ψ i ^ (p ^ n - 1) * (φ * ζ ^ s)) ((pw _ _ (hψ i).2.1).mul (cφ.mul (pw _ _ cζ)))
      rw [ih e₁ c c₁ o o₁, k i e₁ c₁ (by rw [← mul_assoc, iv, one_mul, o₁]), k j e' c' (by rw [← o', ← mul_assoc, pow_succ', mul_left_comm]), et]
  have on : ∀ (φ : O →* ℂ_[p]) (e : SurfacePowerSeriesRing p h →+* ℂ_[p]) A, Continuous e → φ = e.toMonoidHom.comp χ → φ ≠ 1 → IsActionOnCohomology φ k.1 A → LinearMap.trace _ _ A = e t := fun φ e A c o n1 oA => by
    obtain ⟨B, oB, s, -⟩ := (jm J t δ jt _ e φ c o (by
      by_contra! z
      simp only [isUnit_iff_ne_zero, not_not] at z
      refine n1 (o.trans (MonoidHom.ext fun y => ?_))
      obtain ⟨α, -, w⟩ := f1 y
      simp [sub_eq_iff_eq_add.1 w.symm, z])).2
    rwa [gi_uniq oA oB]
  obtain ⟨e, c, o⟩ := pt φ cφ
  obtain ⟨e', c', o'⟩ := pt (φ * ζ ^ p ^ m) (cφ.mul (pw _ _ cζ))
  exact nt ((on _ e A c o n1 oA).trans ((it _ e e' c c' o o').trans (on _ e' B c' o' n2 oB).symm))
end ProPGrothendieck.IR
