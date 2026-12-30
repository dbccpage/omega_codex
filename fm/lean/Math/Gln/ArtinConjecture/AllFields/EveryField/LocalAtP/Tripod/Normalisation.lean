import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Normalisation
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Polynomial
variable {p : ℕ} [Fact p.Prime] {O U B R σ : Type} [CommRing O] [CommRing U] [CommRing B] [CommRing R] [Algebra O U] [Algebra O B] [Algebra O R]
  {I Y 𝔭 𝔮 : Ideal U} {ι : U →ₐ[O] B} {E : Scal O}

structure Comp (I Y 𝔭 : Ideal U) : Prop where
  reg' : RegAt I 𝔭
  eq : sat I 𝔭 = Y

theorem jet_unit {R : ArtinLocalAlgebra E.κ} (x : Tay E U R) {b} : IsUnit (x.f b) ↔ b ∉ x.prime := by simp [Lat.unit_iff_r, x.res]
theorem ker_le {R : ArtinLocalAlgebra E.κ} (x : Tay E U R) : x.ker ≤ x.prime := fun _ m => by_contra fun n => ((jet_unit x).2 n).ne_zero m

namespace Comp
variable (h : Comp I Y 𝔭)
include h
theorem prime : Y.IsPrime := h.eq ▸ h.reg'.isPrime_sat
theorem ge : I ≤ Y := h.eq ▸ le_sat h.reg'.1
theorem reg : RegAt Y 𝔭 := h.reg'.congr (h.ge.trans (le_sat h.reg'.1)) h.eq.ge
theorem mono (q : 𝔮.IsPrime) (l : I ≤ 𝔮) (l' : 𝔮 ≤ 𝔭) : Comp I Y 𝔮 := ⟨h.reg'.mono q l l', (h.reg'.sat_eq q l l').trans h.eq⟩
theorem minimal : Y ∈ I.minimalPrimes := ⟨⟨h.prime, h.ge⟩, fun _ q l => (h.mono q.1 q.2 (l.trans h.reg.le)).reg.le⟩
omit h in
theorem of_minimal (m : Y ∈ I.minimalPrimes) (r : RegAt I 𝔭) (l : Y ≤ 𝔭) : Comp I Y 𝔭 :=
  have := sat_le m.1.1 m.1.2 l; ⟨r, this.antisymm (m.2 ⟨r.isPrime_sat, le_sat r.1⟩ this)⟩
omit h in
theorem jet {R : ArtinLocalAlgebra E.κ} {x : Tay E U R} (h : Comp I Y x.prime) (l : I ≤ x.ker) : Y ≤ x.ker := fun r m =>
  let ⟨_, n, m⟩ := (mem_sat h.reg'.1).1 (h.eq.ge m); ((jet_unit x).2 n).mul_right_eq_zero.1 ((map_mul x.f _ _).symm.trans (l m))
end Comp

structure IsNorm (Y : Ideal U) (ι : U →ₐ[O] B) : Prop where
  ker : RingHom.ker ι = Y
  int : ι.toRingHom.IsIntegral
  frac : ∀ β, ∃ a, ∃ b ∉ Y, ι b * β = ι a

theorem scale_root (f : U →+* B) (P : U[X]) {a b β} (e : f b * β = f a) : f ((P.scaleRoots b).eval a) = f b ^ P.natDegree * P.eval₂ f β := by
  rw [← eval₂_at_apply, ← e, scaleRoots_eval₂_mul]

namespace IsNorm
variable (h : IsNorm Y ι)
include h
omit [Algebra O R] in
theorem dvd [IsDomain R] [IsIntegrallyClosed R] (x : U →+* R) (l : Y ≤ RingHom.ker x) {a b β} (e : ι b * β = ι a) (n : x b ≠ 0) : x b ∣ x a := by
  obtain ⟨P, m, r⟩ := h.int β
  have z : x ((P.scaleRoots b).eval a) = 0 := l (h.ker.le ((scale_root ι.toRingHom P e).trans (mul_eq_zero_of_right _ r)))
  have n : algebraMap R (FractionRing R) (x b) ≠ 0 := by simpa using n
  obtain ⟨c, k⟩ := n.isUnit.dvd (a := algebraMap _ _ (x a))
  have := scale_root ((algebraMap R (FractionRing R)).comp x) P k.symm
  rw [RingHom.comp_apply, z, map_zero, ← eval₂_map] at this
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 ⟨_, m.map x, (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ n)⟩
  exact ⟨c, IsFractionRing.injective R (FractionRing R) (by rw [k, map_mul])⟩

theorem ext (x : U →ₐ[O] R) (l : Y ≤ RingHom.ker x) (H : ∀ β, ∃ a b, ι b * β = ι a ∧ IsRegular (x b) ∧ x b ∣ x a) : ∃ y : B →ₐ[O] R, y.comp ι = x := by
  choose a b e r y k using H
  have K (β s t) (c : ι t * β = ι s) : x t * y β = x s := (r β).1 <| by
    have : x (t * a β - b β * s) = 0 := l (h.ker.le (by rw [RingHom.mem_ker, map_sub, map_mul, map_mul, ← e, ← c]; ring))
    simp only [map_sub, map_mul, k] at this ⊢; linear_combination this
  have c (u) : y (ι u) = x u := by simpa using K (ι u) u 1
  refine ⟨⟨.mk' ⟨⟨y, by simpa using c 1⟩, fun u v => ((r u).mul (r v)).1 ?_⟩ fun u v => ((r u).mul (r v)).1 ?_, fun o => ?_⟩, AlgHom.ext c⟩
  · have := K (u * v) (a u * a v) (b u * b v) (by simp only [map_mul, ← e]; ring)
    simp only [map_mul, k] at this ⊢; linear_combination this
  · have := K (u + v) (a u * b v + b u * a v) (b u * b v) (by simp only [map_mul, map_add, ← e]; ring)
    simp only [map_mul, map_add, k, MonoidHom.coe_mk, OneHom.coe_mk] at this ⊢; linear_combination this
  · show y _ = _; rw [← ι.commutes, c, x.commutes]

variable [IsDomain B]
theorem den (r : RegAt Y 𝔭) (β) : ∃ a, ∃ b ∉ 𝔭, ι b * β = ι a := by
  obtain ⟨A, _, _, _, φ, g⟩ := LocalRingUniversalProperty.exists_germ r
  have := RegularLocalRings.ufd A
  have ker (a) : φ a = 0 ↔ a ∈ Y := by rw [g.ker, (sat_le (h.ker ▸ RingHom.ker_isPrime ι) le_rfl r.le).antisymm (le_sat g.prime)]
  obtain ⟨s, t, n, e⟩ := h.frac β
  obtain ⟨c, k⟩ := h.dvd φ (fun _ => g.zero) e (mt (ker _).1 n)
  obtain ⟨a, b, nb, c⟩ := g.surj c
  have : ι (b * s - t * a) = 0 := h.ker.ge ((ker _).1 (by rw [map_sub, map_mul, map_mul, k, ← c]; ring))
  rw [map_sub, map_mul, map_mul, ← e] at this
  exact ⟨a, b, nb, mul_left_cancel₀ (a := ι t) (fun z => n (h.ker.le z)) (by linear_combination this)⟩

theorem lift [IsDomain R] [IsIntegrallyClosed R] (x : U →ₐ[O] R) (r : RegAt Y (RingHom.ker x)) : ∃ y : B →ₐ[O] R, y.comp ι = x :=
  h.ext x r.le fun β => let ⟨a, b, n, e⟩ := h.den r β; ⟨a, b, e, .of_ne_zero n, h.dvd x.toRingHom r.le e n⟩

theorem jet [IsIntegrallyClosed E.Λ] (fin : ι.Finite) {R : ArtinLocalAlgebra E.κ} (x : Tay E U R) (r : RegAt Y x.prime) (l : Y ≤ x.ker) : ∃ y : Tay E B R, y.comp ι = x := by
  obtain ⟨f, e⟩ := h.ext x.f l fun β => let ⟨a, b, n, e⟩ := h.den r β; have u := (jet_unit x).2 n; ⟨a, b, e, u.isRegular, u.dvd⟩
  have c (a) : f (ι a) = x.f a := congr($e a)
  suffices ∃! y : Tay E B R, y.f = f by
    obtain ⟨y, rfl, -⟩ := this
    exact ⟨y, Tay.ext e (AlgHom.ext fun a => FaithfulSMul.algebraMap_injective E.Λ E.κ (by rw [← x.res, ← c, y.res]; rfl))⟩
  let := ι.toRingHom.toAlgebra
  refine JetLifting.exists_tay f ?_ (fun β => ?_) fun β => ?_
  · obtain ⟨s, sp⟩ := fin
    exact (JetLifting.bounded (U := U) f.toRingHom s (x.fin.imp fun _ h => ⟨h.1, fun a => Set.mem_of_eq_of_mem (c a) (h.2 a)⟩)).imp fun _ h => ⟨h.1, fun θ => h.2 _ (sp.ge trivial)⟩
  · obtain ⟨a, b, n, e⟩ := h.den r β
    exact ⟨x.pt a, x.pt b, by rw [← x.res, ← x.res, ← c a, ← e, map_mul, map_mul, c, mul_div_cancel_left₀ _ (Lat.unit_iff_r.1 ((jet_unit x).2 n))]⟩
  · exact IsIntegral.map_of_comp_eq x.pt.toRingHom (R.r.toRingHom.comp f.toRingHom) (RingHom.ext fun a => ((congrArg R.r (c a)).trans (x.res a)).symm) (h.int β)
end IsNorm

theorem isNorm_closure (_ : Y.IsPrime) : IsNorm Y (Algebra.algHom O U (integralClosure U (FractionRing (U ⧸ Y)))) where
  ker := Ideal.ext fun a => Subtype.ext_iff.trans ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing (U ⧸ Y)) (x := Ideal.Quotient.mk Y a)).trans Ideal.Quotient.eq_zero_iff_mem)
  int := integralClosure.isIntegral
  frac β := let ⟨s, t, n, e⟩ := JetLifting.norm_frac β; ⟨s, t, n, (Algebra.smul_def t β).symm.trans e⟩

theorem exists_isNorm' [IsDomain R] [IsCNL R] (res : CharP (ResidueField R) p ∧ IsAlgClosed (ResidueField R)) (f : U →ₐ[O] R) (su : Surjective f) (k : RingHom.ker f = Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : Algebra O B) (ι : U →ₐ[O] B), IsNorm Y ι ∧ ι.Finite := by
  obtain ⟨_, _⟩ := res
  subst k
  have fin : ((Algebra.algHom O R (integralClosure R (FractionRing R))).comp f).Finite :=
    .comp (RingHom.finite_algebraMap.2 (finite_integralClosure p R (FractionRing R) (FractionRing R))) (.of_surjective _ su)
  refine ⟨_, _, inferInstance, integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R), _, _, ⟨?_, RingHom.Finite.to_isIntegral fin, fun β => ?_⟩, fin⟩
  · exact Ideal.ext fun a => Subtype.ext_iff.trans (IsFractionRing.to_map_eq_zero_iff (K := FractionRing R) (x := f a))
  obtain ⟨⟨s, t, n⟩, e⟩ := IsLocalization.surj (nonZeroDivisors R) β.1
  obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro (su s) (su t)
  exact ⟨s, t, nonZeroDivisors.ne_zero n, Subtype.ext ((mul_comm ..).trans e)⟩

theorem exists_isNorm [IsScal p O] {Y : Ideal (Ser O σ)} (_ : Y.IsPrime) (_ : IsCNL (_ ⧸ Y)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsIntegrallyClosed B) (_ : Algebra O B) (ι : Ser O σ →ₐ[O] B), IsNorm Y ι ∧ ι.Finite :=
  exists_isNorm' (JetLifting.residue_quot (p := p) Y) (Ideal.Quotient.mkₐ O Y) Ideal.Quotient.mk_surjective Ideal.mk_ker

end ArtinAllFields.EF.LocalAtP.TripodSolutions.IntegralHeckeFunctions
