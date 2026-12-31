import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Jet
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Loc
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {Λ R A : Type} [CommRing Λ]
  [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] {X : Forms B W L Λ}
  [CommRing R] [Algebra ℂ_[p] R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R] [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Algebra R A]
  [IsScalarTower ℂ_[p] R A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [IsLocalRing A]
namespace Germ
open Polynomial Ultra

set_option maxHeartbeats 1000000 in
theorem exists_jet [IsDomain Λ] [FaithfulSMul R A] (P : Limit p X.pts A) {ι : Λ →+* A} (point : IsPoint ι) (has : ∀ a s, (∀ x : X.pts, HasLim (s x) (x.1 a)) → P.Has s (ι a))
    (unr : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → (X.π x m).Unr v) (sq : ∀ x ∈ X.pts, Scal.al B (cen B L (X.π x)) ^ 2 = 1)
    {e : B.PrimesAboveP L → ℕ → GQ} (emb : IsEmbSeq e) (α : B.PrimesAboveP L → Fin W.N → Rˣ) (generic : ∀ v : B.PrimesAboveP L, Generic fun i => Par.unr v.K (α v i))
    (euler : ∀ v i, ∃ (n : ℕ) (a : Λ), n ≠ 0 ∧ ι a = n * algebraMap R A ((∏ j, (1 - C (α v j).1 * .X)).coeff i) ∧
      ∀ x ∈ X.pts, HasLim (fun m => n * ((X.π x m).H B.ι ((e v m)⁻¹ • B.v₀)).coeff i) (x a)) :
    ∃ J : Jet X R A, J.ι = ι ∧ (∀ v i, J.η v i = Par.unr _ (α v i)) ∧ (∀ v, (J.line v).IsMax) ∧ ∀ x ∈ X.pts,
      Scal.al B (cen B L (X.π x)) = Scal.al B J.ϰ ∧ ∀ (v : B.PrimesAboveP L) (u : v.Kˣ), ‖u.1‖ = 1 → B.comp v.emb (cen B L (X.π x)) u = B.comp v.emb J.ϰ u := by
  classical
  have lim (x : X.pts) := (X.lim x x.2).choose_spec.2
  obtain ⟨x₀⟩ : Nonempty X.pts := by_contra fun n => one_ne_zero (X.dense 1 fun x h => (n ⟨x, h⟩).elim)
  choose β hβ using fun (x : X.pts) v => Eventually.choice <| ((lim x).basic.and (unr x x.2)).mono fun m h =>
    exists_units W.N ((X.π x m).H B.ι ((e v m)⁻¹ • B.v₀)) ((h.1.natDegree_le _).antisymm <| by
      rw [Z.Form.H, natDegree_map, ← h.1.rank]
      exact Z.Ind.le_natDegree (B := B.toZ) h.1.le_E (h.2 _ (by rw [Par.place_eq]; exact B.toZ.char_inducedPlace _))) (h.1.coeff_zero _)
  have par (x : X.pts) (v : B.PrimesAboveP L) : ∀ᶠ m in NatHyperfilter, IsPar B (X.π x m) (e v m) fun i => Par.unr v.K (β x v m i) := by
    filter_upwards [hβ x v, (lim x).basic, emb.eventually_decompositionEmbedding_mem_iff (lim x).field] with m a b c using Par.isPar_unr (c v) b a
  have det (x v) := ((Par.prod_eq_cen (lim x) emb v).and (par x v)).mono fun _ h => h.1 _ h.2
  have units (x : X.pts) (v : B.PrimesAboveP L) (u : v.Kˣ) (n : ‖u.1‖ = 1) : B.comp v.emb (cen B L (X.π x)) u = 1 :=
    (det x v).exists.elim fun m h => (h u).symm.trans (Finset.prod_eq_one fun i _ => Par.unram_unr _ u n)
  choose r hr using fun v : B.PrimesAboveP L => ord_p v.K
  have al (x : X.pts) : ∀ᶠ m in NatHyperfilter, ∏ v, (∏ i, (β x v m i).1) ^ (r v + 1) = Scal.al B (cen B L (X.π x)) := (eventually_all.2 (det x)).mono fun m h => by
    simp only [Scal.auxMap_apply_formula, ← h, Par.unr_apply, hr, zpow_natCast, Finset.prod_pow]; push_cast; rfl
  choose n a n0 ιa xa using euler
  have const (x : X.pts) : Scal.al B (cen B L (X.π x)) = Scal.al B (cen B L (X.π x₀)) := by
    obtain ⟨N, b, N0, h⟩ : ∃ (N : ℕ) (b : Λ), N ≠ 0 ∧ ∀ x : X.pts, x.1 b = algebraMap ℂ_[p] _ (N * Scal.al B (cen B L (X.π x))) := by
      refine ⟨∏ v, n v W.N ^ (r v + 1), ∏ v, ((-1) ^ W.N * a v W.N) ^ (r v + 1), by simp [Finset.prod_eq_zero_iff, n0], fun x => ?_⟩
      have := HasLim.prod .univ fun v _ => ((HasLim.one.neg.pow W.N).mul (xa v W.N x x.2)).pow (r v + 1)
      refine Eq.trans (by simp only [map_prod, map_pow, map_mul, map_neg, map_one]) ((this.congr ?_).unique (.const _))
      filter_upwards [al x, eventually_all.2 (hβ x)] with m a b
      rw [← a, Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [b, (Par.top _).2, Nat.cast_pow, ← mul_pow]
      obtain h | h := neg_one_pow_eq_or ℂ_[p] W.N <;> rw [h] <;> simp
    have : b ^ 2 = N ^ 2 := sub_eq_zero.1 (X.dense _ fun x m => by
      rw [map_sub, map_pow, h ⟨x, m⟩, ← map_pow, mul_pow, ← Units.val_pow_eq_pow_val, sq x m]; simp)
    refine Units.ext (mul_left_cancel₀ (Nat.cast_ne_zero.2 N0) ((algebraMap ℂ_[p] (Ultra ℂ_[p])).injective ?_))
    rw [← h, ← h]
    obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 this <;> simp
  have congr {s t b} (h : P.Has t b) (e : ∀ x, ∀ᶠ m in NatHyperfilter, s x m = t x m) : P.Has s b := P.of_near h fun ε ε0 x => (e x).mono fun m e => by simp [e, ε0.le]
  let S : Subalgebra ℂ_[p] ((X.pts → ℕ → ℂ_[p]) × A) :=
    { carrier := {z | P.Has z.1 z.2}, mul_mem' := P.mul, add_mem' := P.add, algebraMap_mem' := P.const }
  let ev (x m) : (X.pts → ℕ → ℂ_[p]) × A →+* ℂ_[p] := (Pi.evalRingHom (fun _ : ℕ => ℂ_[p]) m).comp ((Pi.evalRingHom (fun _ : X.pts => ℕ → ℂ_[p]) x).comp (.fst _ _))
  let γ (v i) : ((X.pts → ℕ → ℂ_[p]) × A)ˣ := .mkOfMulEqOne (fun x m => β x v m i, algebraMap R A (α v i)) (fun x m => (β x v m i)⁻¹.1, algebraMap R A (α v i)⁻¹.1)
    (by ext <;> simp [← map_mul])
  have cf (v k) : (∏ i, (1 - C (γ v i).1 * .X)).coeff k ∈ S.toSubring := by
    have mp {U T : Type} [CommRing U] [CommRing T] (f : U →+* T) (a : Fin W.N → U) :
      f ((∏ i, (1 - C (a i) * .X)).coeff k) = (∏ i, (1 - C (f (a i)) * .X)).coeff k := by rw [← coeff_map]; simp [Polynomial.map_prod]
    have h := P.smul (n v k : ℂ_[p])⁻¹ (has _ _ fun x => xa v k x x.2)
    rw [ιa, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ_[p], inv_smul_smul₀ (by simp [n0]), mp] at h
    show P.Has _ (RingHom.snd _ _ _)
    rw [mp]
    exact congr h fun x => (hβ x v).mono fun m e => by rw [inv_mul_cancel_left₀ (by simp [n0]), e]; exact mp (ev x m) _
  let d (v) : S := ⟨_, prod_mem' (cf v)⟩
  let c := Scal.al B (cen B L (X.π x₀))
  have fst (x) : ∀ᶠ m in NatHyperfilter, (∏ v, d v ^ (r v + 1)).1.1 x m = c := (al x).mono fun m h => by
    rw [const] at h; simpa [d, γ, Prod.fst_prod] using h
  have snd := P.unique (∏ v, d v ^ (r v + 1)).2 (P.const c) fst
  have trace (v : B.PrimesAboveP L) (u : v.Kˣ) : P.Has (fun x m => ∑ i, (Par.unr _ (β x v m i) u).1) (algebraMap R A (∑ i, (Par.unr _ (α v i) u).1)) := by
    have : P.Has _ _ := trace_mem (cf v) (by
      obtain ⟨b, e⟩ := (dvd_pow_self (d v) (r v).succ_ne_zero).trans (Finset.dvd_prod_of_mem (fun v => d v ^ (r v + 1)) (Finset.mem_univ v))
      generalize ∏ v, d v ^ (r v + 1) = D at e fst snd
      have e : ((∏ i, γ v i)⁻¹).1 * D = b := by rw [Units.inv_mul_eq_iff_eq_mul, e, Units.coe_prod]; rfl
      generalize ((∏ i, γ v i)⁻¹).1 = z at e
      have h := P.smul c.1⁻¹ b.2
      rw [← e, mul_comm z, Prod.snd_mul, snd, ← Algebra.smul_def, inv_smul_smul₀ c.ne_zero] at h
      exact congr h fun x => (fst x).mono fun m e => by simp [e]) (Par.ord u)
    have mp {U T : Type} [CommRing U] [CommRing T] (f : U →+* T) (a : Fin W.N → Uˣ) :
      f (∑ i, (a i ^ Par.ord u).1) = ∑ i, (Units.map f.toMonoidHom (a i) ^ Par.ord u).1 := by simp only [← map_zpow, map_sum]; rfl
    convert this using 1
    exacts [funext₂ fun x m => (mp (ev x m) (γ v)).symm, (mp _ (α v)).trans (mp (.snd _ _) (γ v)).symm]
  have (v : B.PrimesAboveP L) : ∃ l : Line v.K W.N, l.IsMax := let ⟨l, _, h, _⟩ := exists_line (K := v.K) 1 (.const 1) (⟨0, Nat.succ_pos _⟩ : Fin W.N); ⟨l, h fun _ _ => rfl⟩
  choose line max using this
  choose Ω sph using fun v => (max v).exists_poly
  refine ⟨{
    toLimit := P, ι, point, has, generic, line, e, emb, trace, η := _, ω := _, ω' := _, ϰ := _
    η' := fun x m v i => Par.unr _ (β x v m i)
    unram := fun v => ⟨⟨0, Nat.succ_pos _⟩, fun _ _ => Par.unram_unr _⟩
    isSph := fun v => sph v R _ fun _ => Par.unram_unr _
    isMax := fun v _ => max v
    par := fun x => (eventually_all.2 (par x)).mono fun m h v => ⟨h v, sph v ℂ_[p] _ fun _ => Par.unram_unr _⟩
    sph := fun v g => ?_, fix := (lim x₀).isFix_cen, ϰ_units := fun v u h => ?_, ϰ_p := FaithfulSMul.algebraMap_injective R A ?_ },
    rfl, fun _ _ => rfl, max, fun x m => ⟨const ⟨x, m⟩, fun v u h => (units ⟨x, m⟩ v u h).trans (units x₀ v u h).symm⟩⟩
  · rw [← MvPolynomial.aeval_algebraMap_apply]; exact P.aeval (trace v) _
  · simp [units x₀ v u h, Par.unram_unr _ u h]
  rw [← IsScalarTower.algebraMap_apply, ← Units.coe_prod]
  refine .trans ?_ snd
  simp only [Par.unr_apply, hr, zpow_natCast]
  simp [d, γ, Prod.snd_prod, Finset.prod_pow]

end Germ
end ArtinSoluble.L.Multivectors
