import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.DistinctEigenvalues
import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.ProPImage
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Polynomial (X aeval)
variable {f : 𝒴 n b S →+* R} {v : F.Prime} {g h : F.G} {δ δ' : T.Tor (n + 1) →* Rˣ} {l : Fin (n + 1) → R} {ψ ψ' : F.G → Fin (n + 1) → R}

def val (δ : T.Tor (n + 1) →* Rˣ) (v : F.Prime) (g : F.G) (i : Fin (n + 1)) : R := δ (T.emb i (T.loc v.place g))

variable (f v ψ) in
structure IsLocalCharacterFamily : Prop where
  one : ψ 1 = 1
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, ψ (g * h) = ψ g * ψ h
  wild : Wild v → ∀ g ∈ Dec v, ∀ i, ψ g i = (pt f).δ v i g
  roots : ∀ g ∈ Dec v, ((pt f).mat g).charpoly = ∏ i, (X - .C (ψ g i))

theorem _root_.ArtinAllFields.GaloisLifts.LiftingRing.CharsAt.ch (c : CharsAt (pt f) δ v) : IsLocalCharacterFamily f v (val δ v) :=
  have m g (a : g ∈ Dec v) h (c : h ∈ Dec v) : val δ v (g * h) = val δ v g * val δ v h := funext fun i => by
    simp [val, T.loc_mul (w := v.place) (a := g) (b := h) ⟨a, g.2⟩ ⟨c, h.2⟩]
  ⟨(Pi.isUnit_iff.2 fun _ => Units.isUnit _ : IsUnit (val δ v 1)).mul_eq_left.1 (by rw [← m _ (one_mem _) _ (one_mem _), mul_one]), m, c.1, c.2⟩

variable (f v) in
theorem exists_flag : ∃ u : (Ot (pt f).t)ˣ, u.1 = Ot.of _ ((pt f).k v) ∧ ∀ g, Ot.of (pt f).t ((pt f).loc v g).y = u⁻¹.1 * rep f g * u :=
  letI := f.toAlgebra
  have h := (((isLift_pt f).uni v).uinv (pt f).t).2
  ⟨⟨Ot.of _ ((pt f).k v), Ot.of _ (uinv (pt f).t ((pt f).k v)), congrArg El.y h.2, congrArg El.y h.1⟩, rfl, fun _ => rfl⟩

theorem ch_delta_of_wild (w : Wild v) : IsLocalCharacterFamily f v fun g i => (pt f).δ v i g := by
  let _ := f.toAlgebra
  obtain ⟨u, -, e⟩ := exists_flag f v
  have tri := (isLift_pt f).tri v w
  refine ⟨funext fun i => ?_, fun g a h c => funext fun i => ?_, fun _ _ _ _ => rfl, fun g a => ?_⟩
  · simp [GPt.δ, (Ot.of (pt f).t).injective (a₁ := ((pt f).loc v 1).y) (a₂ := 1) (by simp [e])]
  · exact (congrFun₂ ((Ot.of (pt f).t).injective (a₁ := ((pt f).loc v (g * h)).y) (by simp [e, mul_assoc])) i i).trans ((triangularAlgebraMul_mem_triangular (pt f).t (tri g a) (tri h c)).2 i)
  · refine .trans ?_ (charpoly_tri (pt f).t (tri g a))
    rw [← Ot.mat_of, e, map_mul, Matrix.charpoly_mul_comm, ← map_mul, u.mul_inv_cancel_left]; rfl

namespace IsLocalCharacterFamily
variable (c : IsLocalCharacterFamily f v ψ)
include c

def hom : v.D →* Fin (n + 1) → R := ⟨⟨fun g => ψ ⟨g, g.2.2⟩, c.one⟩, fun g h => c.mul ⟨g, g.2.2⟩ g.2.1 ⟨h, h.2.2⟩ h.2.1⟩

theorem map (j : R →+* R') : IsLocalCharacterFamily (j.comp f) v fun g i => j (ψ g i) :=
  ⟨by ext; simp [c.one], fun g a h b => by ext; simp [c.mul g a h b], fun w g a i => by simp [c.wild w g a, pt_comp],
    fun g a => by simp [mat_comp, Matrix.charpoly_map, c.roots g a, Polynomial.map_prod]⟩

theorem trace (a : g ∈ Dec v) (d : h ∈ Dec v) (m : ℕ) : (mat f g ^ m * mat f h).trace = ∑ j, ψ g j ^ m * ψ h j := by
  rw [← map_pow, ← map_mul, Matrix.trace_eq_neg_charpoly_nextCoeff, mat_apply, c.roots _ (mul_mem (pow_mem a m) d), Polynomial.prod_X_sub_C_nextCoeff, neg_neg,
    c.mul _ (pow_mem a m) _ d, show ψ (g ^ m) = ψ g ^ m from c.hom.map_pow ⟨g, a, g.2⟩ m]; rfl

theorem ext (c' : IsLocalCharacterFamily f v ψ') (a : g ∈ Dec v) (s : Sep (ψ g)) (e : ψ g = ψ' g) (d : h ∈ Dec v) : ψ h = ψ' h := funext fun i =>
  (s.lin (mat f g) i).elim fun _ H => (H _ _ (c.trace a d)).symm.trans (H _ _ (e ▸ c'.trace a d))

theorem linear (reg : ¬ Wild v → Regular (pt f) v) (i) : ∃ L : Mat n R →ₗ[R] R, ∀ g ∈ Dec v, L ((pt f).x g).y = ψ g i := by
  by_cases w : Wild v
  · exact ⟨Matrix.entryLinearMap R R i i ∘ₗ (Ot.of (pt f).t).symm.conj (LinearMap.mulLeftRight R (Ot.of _ (uinv (pt f).t ((pt f).k v)), Ot.of _ ((pt f).k v))),
      fun g a => (c.wild w g a i).symm⟩
  obtain ⟨g, a, s⟩ := reg w
  obtain ⟨m, H⟩ := (sep_of (c.roots g a ▸ s)).lin (mat f g) i
  exact ⟨Matrix.traceLinearMap _ R R ∘ₗ .mulLeft R m ∘ₗ toMatLin (pt f).t, fun h d => H _ _ (c.trace a d)⟩

theorem root (a : g ∈ Dec v) (i) : ((pt f).mat g).charpoly.eval (ψ g i) = 0 := by
  rw [c.roots g a, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem unique [IsLocalRing R] (c' : IsLocalCharacterFamily f v ψ') (reg : ¬ Wild v → Regular (pt f) v) (r : R →+* k) [IsLocalHom r]
    (e : ∀ g i, r (ψ g i) = r (ψ' g i)) (d : h ∈ Dec v) : ψ h = ψ' h := by
  by_cases w : Wild v
  · ext i; rw [c.wild w h d, c'.wild w h d]
  obtain ⟨g, a, s⟩ := reg w
  have s := sep_of (c.roots g a ▸ s)
  refine c.ext c' a s (funext fun i => ?_) d
  have z := c'.root a i
  simp only [c.roots g a, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at z
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), IsUnit.mul_left_eq_zero, sub_eq_zero] at z
  · exact z.symm
  exact IsUnit.prod_iff.2 fun j m => .of_map r _ (by rw [map_sub, ← e, ← map_sub]; exact (s (Finset.ne_of_mem_erase m).symm).map r)
end IsLocalCharacterFamily

theorem commute_nil (w : ¬ Wild v) (a : g ∈ Dec v) (d : h ∈ Dec v) (s : Sep l) (e : ((pt f).mat g).charpoly = ∏ i, (X - .C (l i)))
    (nil : IsNilpotent (p : R)) (u : IsNilpotent ((X - 1) ^ (n + 1) - ((pt f).mat (h * g * h⁻¹ * g⁻¹)).charpoly)) : Commute (rep f g) (rep f h) := by
  have i : (h * g * h⁻¹ * g⁻¹).1 ∈ v.place.I := Place.commutator_mem_I d a
  have k : SemiconjBy h g (h * g * h⁻¹ * g⁻¹ * g) := by simp [SemiconjBy]
  generalize h * g * h⁻¹ * g⁻¹ = c at *
  have u := u.map (aeval (rep f c))
  rw [map_sub, show aeval (rep f c) ((pt f).mat c).charpoly = 0 from Ot.aeval_charpoly _ _, sub_zero, map_pow] at u
  obtain ⟨m, o⟩ := exists_pow (x := rep f c) nil (by simpa using u.of_pow)
  have cm : Commute (rep f g) (rep f c) := s.commute e nil (commute_pow f w a i o)
  have k := (k.map (rep f)).pow_right (p ^ m)
  rw [map_mul, cm.symm.mul_pow, o, one_mul] at k
  exact s.commute e nil (Commute.symm k)

section
variable [IsLocalRing R] [IsNoetherianRing R] {r : R →+* k} {χ : F.G → Fin (n + 1) → k} (c : IsLocalCharacterFamily (r.comp f) v χ) (z : (p : k) = 0)
  (w : ¬ Wild v) (a : g ∈ Dec v) (s : Sep l) (e : ((pt f).mat g).charpoly = ∏ i, (X - .C (l i)))
include c z w a s e

theorem IsLocalCharacterFamily.commute (d : h ∈ Dec v) : Commute (rep f g) (rep f h) := by
  have o : χ (h * g * h⁻¹ * g⁻¹) = 1 := show c.hom (⟨h, d, h.2⟩ * ⟨g, a, g.2⟩ * ⟨h, d, h.2⟩⁻¹ * ⟨g, a, g.2⟩⁻¹) = 1 by
    rw [map_mul, map_mul, mul_comm (c.hom (_ * _)), ← map_mul, inv_mul_cancel_left, ← map_mul, mul_inv_cancel, map_one]
  have u : ((X - 1) ^ (n + 1) - ((pt f).mat (h * g * h⁻¹ * g⁻¹)).charpoly).map r = 0 := by
    simp [← Matrix.charpoly_map, ← mat_comp, c.roots _ (mul_mem (mul_mem (mul_mem d a) (inv_mem d)) (inv_mem a)), o]
  have K (B : Type) [CommRing B] (j : R →+* B) (N : ∀ x, r x = 0 → IsNilpotent (j x)) :
      (triangularAlgebraMul (pt f).t ((pt f).x g).y ((pt f).x h).y).map j = (triangularAlgebraMul (pt f).t ((pt f).x h).y ((pt f).x g).y).map j := by
    rw [map_orderMul, map_orderMul]
    refine commute_nil (f := j.comp f) (l := j ∘ l) w a d (fun _ _ ne => by simpa using (s ne).map j)
      (by simp [mat_comp, Matrix.charpoly_map, e, Polynomial.map_prod]) (by simpa using N p (by simpa using z)) ?_
    have (q : Polynomial R) (u : q.map r = 0) : IsNilpotent (q.map j) := Polynomial.isNilpotent_iff.2 fun i => by
      rw [Polynomial.coeff_map]; exact N _ (by rw [← Polynomial.coeff_map, u]; rfl)
    simpa only [mat_comp, Matrix.charpoly_map, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using this _ u
  exact funext fun i => IsHausdorff.funext' (maximalIdeal R) fun m => congrFun₂ (K _ (Ideal.Quotient.mk (maximalIdeal R ^ m)) fun x z =>
    ⟨m, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (le_maximalIdeal (RingHom.ker_ne_top r) z) m)⟩) i

theorem IsLocalCharacterFamily.exists_diag : ∃ (ψ : _) (Φ : (Fin (n + 1) → R) →ₐ[R] Ot (pt f).t), IsLocalCharacterFamily f v ψ ∧ ψ g = l ∧ ∀ h ∈ Dec v, Φ (ψ h) = rep f h := by
  obtain ⟨Φ, k : Φ l = rep f g⟩ := s.exists_hom e
  obtain ⟨inj, cp⟩ := s.diag ((Ot.mat _).comp Φ) (by rw [AlgHom.comp_apply, k]; exact e)
  have inj : Injective Φ := .of_comp (f := Ot.mat _) inj
  have this h (d : h ∈ Dec v) : ∃ x, Φ x = rep f h :=
    (centraliser (z := ((pt f).x h).y) (e ▸ s.separable : ((pt f).mat g).charpoly.Separable) (c.commute z w a s e d)).elim fun q e =>
      ⟨aeval l q, by rw [← Polynomial.aeval_algHom_apply, k]; exact e⟩
  choose! ψ H using this
  exact ⟨ψ, Φ, ⟨inj (by simp [H]), fun g a h d => inj (by simp [H, a, d, mul_mem]), (absurd · w), fun h d => by rw [← cp, AlgHom.comp_apply, H h d]; rfl⟩,
    inj ((H g a).trans k.symm), H⟩
end

theorem IsLocalCharacterFamily.exists_lift [IsCNL R] {r : R →+* k} (su : Surjective r) {χ} (c : IsLocalCharacterFamily (r.comp f) v χ) (z : (p : k) = 0) (reg : ¬ Wild v → Regular (pt (r.comp f)) v) :
    (¬ Wild v → Regular (pt f) v) ∧ ∃ ψ, IsLocalCharacterFamily f v ψ ∧ ∀ g ∈ Dec v, ∀ i, χ g i = r (ψ g i) := by
  by_cases w : Wild v
  · exact ⟨absurd w, _, ch_delta_of_wild w, fun g a i => (c.wild w g a i).trans (((ch_delta_of_wild w).map r).wild w g a i).symm⟩
  obtain ⟨g, a, s⟩ := reg w
  obtain ⟨l, S, k, e⟩ := exists_roots (M := (pt f).mat g) (d := χ g) su (by rwa [← mat_comp]) (by rw [← mat_comp, c.roots g a])
  obtain ⟨ψ, -, c', rfl, -⟩ := c.exists_diag z w a S e
  exact ⟨fun _ => ⟨g, a, e ▸ S.separable⟩, ψ, c', fun h d => congrFun (c.ext (c'.map r) a (sep_of (c.roots g a ▸ s)) k.symm d)⟩

theorem mem_of_loc (M : Submonoid (T.Tor (n + 1))) (H : ∀ v ∈ T.primes, ∀ g ∈ Dec v, ∀ i, T.emb i (T.loc v.place g) ∈ M) (x) : x ∈ M := by
  rw [← Finset.univ_prod_mulSingle x]
  refine prod_mem fun i _ => show T.emb i (x i) ∈ M from ?_
  rw [← T.prod_incl_proj (x i), map_prod]
  refine prod_mem fun v _ => ?_
  obtain ⟨g, e⟩ := toCl_surjective _ _ (T.proj v (x i))
  have := H v v.2 ⟨g, g.2.2⟩ g.2.1 i
  rwa [T.loc_place v.1, cl_coe, e] at this

theorem val_ext (H : ∀ v ∈ T.primes, ∀ g ∈ Dec v, ∀ i, val δ v g i = val δ' v g i) : δ = δ' :=
  MonoidHom.ext (mem_of_loc (δ.eqLocusM δ') fun v m g a i => Units.ext (H v m g a i))

theorem exists_val {ψ : F.Prime → F.G → Fin (n + 1) → R} (c : ∀ v ∈ T.primes, IsLocalCharacterFamily f v (ψ v)) (reg : ∀ v ∈ T.primes, ¬ Wild v → Regular (pt f) v) :
    ∃ δ : T.Tor (n + 1) →* Rˣ, ∀ v ∈ T.primes, ∀ g ∈ Dec v, ∀ i, δ (T.emb i (T.loc v.place g)) = ψ v g i := by
  have (v : T.primes) (i) : ∃ η : v.1.H →* Rˣ, ∀ g : v.1.D, η (cl _ _ g) = ψ v ⟨g, g.2.2⟩ i := by
    obtain ⟨L, e⟩ := (c v v.2).linear (reg v v.2) i
    let χ := (Pi.evalMonoidHom _ i).comp (c v v.2).hom
    exact ⟨QuotientGroup.lift (clKer _ _) χ.toHomUnits fun g m => Units.ext (kill f inf_le_right χ L (fun g => e ⟨g, g.2.2⟩ g.2.1) (by simp) m), fun g => by rw [cl_coe]; rfl⟩
  choose η e using this
  refine ⟨∏ i, ∏ v, (η v i).comp ((T.proj v).toMonoidHom.comp (Pi.evalMonoidHom _ i)), fun v m g a i => .trans (congrArg Units.val ?_) (e ⟨v, m⟩ i ⟨g, a, g.2⟩)⟩
  have em (x j) : T.emb i x j = if j = i then x else 1 := Pi.mulSingle_apply i x j
  rw [T.loc_place v, MonoidHom.finsetProd_apply, Fintype.prod_eq_single i fun j ne => by simp [em, ne], MonoidHom.finsetProd_apply,
    Fintype.prod_eq_single (⟨v, m⟩ : T.primes) fun u ne => by simp [em, T.proj_incl_of_ne (u := u) (v := v) (Subtype.val_injective.ne ne)]]
  simp [em, T.proj_incl ⟨v, m⟩]

theorem zero_diag (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ h => by rw [cst_zero, if_neg (by omega)]; simp) (by simp)]; simp

theorem patch {O : Type} [CommRing O] [IsCoef p O] : IsPatch p (Iwasawa.of O (G := T.Tor (n + 1))) := by
  have H (a : O) : (p : O) ∣ a ↔ residue O a = 0 := by rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((H p).1 dvd_rfl)
  have := FFinite.of_completeNoetherianLocal p O
  have h := RelPerf.Perf.of_hom (residue O) residue_surjective H
  exact .iwasawa _ (.of_perfect (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)) h.1 h.2)

variable [IsCNL R] [PComplete p R] {χ : Fin (n + 1) → F.G →* Rˣ} (has : ∀ i, T.Has (χ i)) (sm : ∀ i g, (χ i g).1 - 1 ∈ maximalIdeal R)
include has sm
theorem small_sum : Pt.Small p (T.sum χ) := ⟨maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, T.sum_sub_one_mem has sm⟩
theorem small_div (i j) : T.Has (χ i / χ j : F.G →* Rˣ) ∧ Pt.Small p (T.desc (χ i / χ j)) := by
  have h : T.Has (χ i / χ j : F.G →* Rˣ) := fun g m => by simp [has _ g m]
  refine ⟨h, maximalIdeal R, inferInstance, PComplete.mem_maximalIdeal p R, (show Surjective T.toCl from toCl_surjective _ _).forall.2 fun g => ?_⟩
  rw [T.desc_toCl h]
  convert Ideal.mul_mem_right (χ j g)⁻¹.1 _ (Ideal.sub_mem _ (sm i g) (sm j g)) using 1
  simp [div_eq_mul_inv, sub_mul]

end ArtinAllFields.GaloisLifts.LiftingRing.Tor
