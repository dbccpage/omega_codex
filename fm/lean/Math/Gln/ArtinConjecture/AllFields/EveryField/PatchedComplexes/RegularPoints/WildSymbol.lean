import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.CorankOne
import Gln.ArtinConjecture.AllFields.GaloisPoints.SingleCollision.FirstOrderExpansion
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {v : WildPrime D.K} {C R k : Type} [CommRing C] [CommRing R] [Field k]
open scoped Matrix

scoped instance instIsCNLPadicInt_artinConjecture : IsCNL ℤ_[p] := {}
scoped instance : IsCNL S.Λ := {}
attribute [local instance high] Ring.toIntAlgebra

theorem mvec_eq_map_mulVec [Algebra C R] {ι : Type} {m : ℕ} (B : Matrix ι (Fin m) C) (x : Fin m → R) : mvec B x = B.map (algebraMap C R) *ᵥ x :=
  funext fun _ => Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _

theorem lifts_of_minor [Algebra C R] {m : ℕ} {B : Matrix (Fin m) (Fin m) C} {i j} (u : IsUnit (algebraMap C R (B.adjugate i j))) (z : algebraMap C R B.det = 0)
    {d : Derivation ℤ C R} (dz : d B.det = 0) {x : Fin m → R} (hx : mvec B x = 0) : ∃ x', B.map d *ᵥ x = mvec B x' := by
  simp only [RegularPoints.mvec_eq_map_mulVec] at hx ⊢
  have adj (a) : ∑ c, B a c * B.adjugate c j = if a = j then B.det else 0 := by simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ B.mul_adjugate a j
  have nul : B.map (algebraMap C R) *ᵥ (fun c => algebraMap C R (B.adjugate c j)) = 0 := funext fun a => by
    simpa [Matrix.mulVec, dotProduct, apply_ite (algebraMap C R), z] using congrArg (algebraMap C R) (adj a)
  obtain ⟨t, ht⟩ := u.dvd (a := x i)
  have un : IsUnit ((B.map (algebraMap C R)).updateRow j (Pi.single i 1)) := by
    rwa [Matrix.isUnit_iff_isUnit_det, ← Matrix.adjugate_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate]
  obtain rfl : x = t • fun c => algebraMap C R (B.adjugate c j) := Matrix.mulVec_injective_of_isUnit un (by
    rw [Matrix.updateRow_mulVec, Matrix.updateRow_mulVec, Matrix.mulVec_smul, nul, hx]; simp [ht, mul_comm])
  refine ⟨t • -fun c => d (B.adjugate c j), ?_⟩
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_neg]
  refine congrArg _ (eq_neg_of_add_eq_zero_right (funext fun a => ?_))
  simpa [Matrix.mulVec, dotProduct, apply_ite d, dz, Algebra.smul_def, Finset.sum_add_distrib, mul_comm] using congrArg d (adj a)

variable (S) in
theorem exists_univ : ∃ (ρ : MatRep D.K.G Unit S.Λ) (m : ℕ) (B : Matrix (Fin m) (Fin m) S.Λ) (u : _), (∀ g, ρ g () () = Gap.dl S g) ∧ ρ.IsRep S.Λ S.set ∧
    Presents (ρ.H1 S.Λ S.set (S.set \ D.E.P)) B u ∧ B.det ∣ S.zeta ∧ S.zeta ∣ B.det := by
  have hρ := ArtinSoluble.C.isRep_universalChar ℤ_[p] S.isLevel
  obtain ⟨m, B, u, pr, e⟩ := exists_selmerMatrix hρ
  have : Ideal.span {S.zeta} = .span {B.det} := (hρ.span_selDet (.xi D.K.le S.isLevel)).trans e
  exact ⟨_, m, B, u, fun g => by rw [MatRep.ofChar_apply, ArtinSoluble.C.coe_universalChar], hρ, pr, Ideal.span_singleton_le_span_singleton.1 this.le,
    Ideal.span_singleton_le_span_singleton.1 this.ge⟩

theorem exists_deriv [Algebra S.Λ R] [CharP R p] {η} (h : η ∈ S.homs (ZMod p)) :
    ∃ d : Derivation ℤ S.Λ R, (∀ g, d (Gap.dl S g) = (η g).val * algebraMap _ R (Gap.dl S g)) ∧ d S.zeta = algebraMap _ R (S.zetaDifferential η) := by
  have hp := CharP.cast_eq_zero R p
  have : PComplete p R := .of_mem ⊥ hp
  have f := Fld.Lev.isFn_val h
  obtain ⟨d, e⟩ : ∃ d : S.Λ →+ R, ∀ μ, d μ = S.der (ArtinAllFields.Pt.taylor (algebraMap S.Λ R) μ) η :=
    ⟨.mk' (fun μ => S.der (ArtinAllFields.Pt.taylor (algebraMap S.Λ R) μ) η) fun a b => by rw [map_add]; exact moment_add_left _ _ f.continuous, fun _ => rfl⟩
  refine ⟨.mk' d.toIntLinearMap fun a b => ?_, fun g => (e _).trans ?_, (e _).trans (Fld.Lev.apply_zetaMul f _).symm⟩
  · have := Fld.Lev.der_mul (ArtinAllFields.Pt.taylor (algebraMap S.Λ R) a) (ArtinAllFields.Pt.taylor (algebraMap S.Λ R) b) h
    rw [hp, zero_dvd_iff, sub_eq_zero] at this
    change d _ = a • d b + b • d a
    simp only [e, map_mul, this, ArtinAllFields.Pt.aug_taylor, Algebra.smul_def]; ring
  · obtain ⟨c, e⟩ := f
    rw [ArtinAllFields.Pt.taylor_of, ← Algebra.smul_def, Fld.Lev.der, e, Fld.Lev.int_comp, moment_smul_left _ c.continuous, measureIntegral_of c.continuous,
      ← show ((η g).val : ℤ_[p]) = c (S.toCl g) from congrFun e g, map_natCast, mul_comm]; rfl

def HasSelmerCorankLeOne (x : S.Λ →+* k) : Prop := letI := x.toAlgebra
  ∀ ρ : MatRep D.K.G Unit k, ρ.IsRep S.Λ S.set → (∀ g, ρ g () () = x (Gap.dl S g)) → selmerCorank S.Λ S ρ ≤ 1

def Follows (x : S.Λ →+* R) (f : S.H → R) : Prop := x S.zeta = 0 ∧ ∀ a ∈ S.U, ∀ a' ∈ S.U, ∀ r r' : R,
  r * x (S.zetaDifferential (S.kummerClass a)) + r' * x (S.zetaDifferential (S.kummerClass a')) = 0 → r * f a + r' * f a' = 0

section
variable [Algebra S.Λ R] [CharP R p] (hU : S.Large) (π : R →+* k) [IsLocalHom π] (ck : HasSelmerCorankLeOne (π.comp (algebraMap S.Λ R))) {ρ : MatRep D.K.G Unit R}
  (eρ : ∀ g, ρ g () () = algebraMap _ R (Gap.dl S g))
include hU ck eρ

theorem follows_triple {b c s s' e} (hb : IsArrow S.Λ S ρ b s false) (hc : IsArrow S.Λ S ρ.dual c s' true) (he : IsCorner S.Λ S b c e)
    (free : ∀ t y : R, (∀ g, t * b g () = (ρ g () () - 1) * y) → (∀ w ∈ S.primes, up w = false → t * s w () = y) → t = 0) :
    Follows (algebraMap S.Λ R) (triple S b c s s' e) := by
  obtain ⟨ρ₀, m, B, _, e₀, rep, pr, ⟨q, hq⟩, q', hq'⟩ := exists_univ S
  obtain rfl : ρ = ρ₀.base R := by ext g ⟨⟩ ⟨⟩; rw [eρ, ← e₀]; rfl
  obtain ⟨u, σ, arr⟩ := exists_arrowsBy rep pr
  obtain ⟨⟨x, y⟩, ⟨hx, eb, es⟩, -⟩ := (arr R).2 b s hb
  dsimp only at hx eb es
  have z : algebraMap _ R B.det = 0 := by
    have : algebraMap _ R B.det • x = 0 := by
      simpa [RegularPoints.mvec_eq_map_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, -algebraMap_smul, RingHom.map_det] using congrArg ((B.map (algebraMap _ R)).adjugate *ᵥ ·) hx
    replace this (N : Matrix Unit (Fin m) S.Λ) : algebraMap _ R B.det * mvec N x () = 0 := by
      rw [← smul_eq_mul, ← Pi.smul_apply, RegularPoints.mvec_eq_map_mulVec, ← Matrix.mulVec_smul, this, Matrix.mulVec_zero]; rfl
    refine free _ (algebraMap _ R B.det * y ()) (fun g => ?_) fun w a c => by rw [es w a c, Pi.add_apply, mul_add, this, zero_add]
    rw [eb, Pi.add_apply, mul_add, this, Pi.sub_apply, Gap.base_mul, eρ, e₀]; ring
  have zz : algebraMap _ R S.zeta = 0 := by rw [hq, map_mul, z, zero_mul]
  obtain ⟨i, j, un⟩ : ∃ i j, π (algebraMap _ R (B.adjugate i j)) ≠ 0 := by
    by_contra! no
    let := (π.comp (algebraMap S.Λ R)).toAlgebra
    obtain ⟨b, li, nul⟩ := BaseChange₃.Near.exists_two_ker (B := (algebraMap S.Λ k).mapMatrix B) (by rw [← RingHom.map_det]; exact (congrArg π z).trans π.map_zero)
      (by rw [← RingHom.map_adjugate]; exact Matrix.ext no)
    have le := (Mx.presAll pr k).finrank.ge.trans (ck (ρ₀.base k) (rep.base k) fun g => congrArg (algebraMap S.Λ k) (e₀ g))
    have ind : LinearIndependent k fun a => (⟨b a, nul a⟩ : LinearMap.ker (B.map (algebraMap S.Λ k)).mulVecLin) := .of_comp (Submodule.subtype _) (by exact li)
    have := ind.fintype_card_le_finrank.trans le
    simp at this
  refine ⟨zz, fun a ha a' ha' r r' H => ?_⟩
  obtain ⟨d, dg, dz⟩ := exists_deriv (R := R) (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hU.1) ha).1
  obtain ⟨d', dg', dz'⟩ := exists_deriv (R := R) (BaseChange₃.isKummer_kummerClass_of_hypU (BaseChange₃.hypU_of_full hU.1) ha').1
  have eu : (fun g => mvec (u g) x) = fun g => b g + (ρ₀.base R g *ᵥ -y - -y) := funext fun g => by rw [eb, Matrix.mulVec_neg]; abel
  obtain ⟨e', he'⟩ := ((arr R).1 x hx).exists_corner (rep.base R) hc D.f1 hU.l1
  have tr {a} (ha : a ∈ S.U) : triple S (fun g => mvec (u g) x) c (fun v => mvec (σ v) x) s' e' a = triple S b c s s' e a := by
    have := triple_congr (e' := e') (a := a) (rep.base R) hb hc he (-y) 0 (s₁ := fun v => mvec (σ v) x) (s₁' := s') fun w m => by
      cases h : up w <;> simp [es w m, h]
    simp only [← eu, Matrix.mulVec_zero, sub_zero, add_zero] at this
    exact this he' ha
  have : IsLocalHom (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom := ⟨fun μ => (Iwasawa.isUnit_iff μ).2⟩
  have : Finite (ResidueField S.Λ) := .of_injective _ (PadicInt.residueField.injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom).injective)
  have := Mx.triple_of_lifts (d := r • d + r' • d') (BaseChange₃.hypU_of_full hU.1) ![r, r'] ![a, a'] (Fin.forall_fin_two.2 ⟨ha, ha'⟩) rep arr
    (have := FFinite.of_completeNoetherianLocal p S.Λ; (Univ.der_fg (p := p) (by simp) _).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun g => by ext ⟨⟩ ⟨⟩; simp only [Matrix.smul_apply, eρ, Matrix.map_apply, e₀, Derivation.add_apply, Derivation.smul_apply, dg, dg']; simp; ring) hx
    (lifts_of_minor (.of_map π _ un.isUnit) z (by
      rw [hq', Derivation.leibniz, show (r • d + r' • d') S.zeta = 0 by rwa [← dz, ← dz'] at H, Algebra.smul_def, zz]; simp) hx) c s' e' hc he'
  simpa [tr ha, tr ha'] using this

theorem follows_side {b} (hb : b ∈ (bif up v.1 then ρ else ρ.dual).cocycles S.Λ S.set)
    (split : ∀ w ∈ S.primes, w ≠ v → ∃ t, ∀ g ∈ Dec w, b g = (bif up v.1 then ρ else ρ.dual) g *ᵥ t - t) (col : ∀ g ∈ Dec v.1, ρ g = 1)
    (ub : ∃ g ∈ Dec v.1, IsUnit (b g ())) (uρ : ∃ g, IsUnit (ρ g () () - 1)) : Follows (algebraMap S.Λ R) fun a => b (locRep S a ⟨v, v.2.mem S⟩) () := by
  classical
  choose! t ht using split
  have arr : IsArrow S.Λ S (bif up v.1 then ρ else ρ.dual) b t (!up v.1) := ⟨hb, fun w m u => ht w m fun e => by simp [e] at u⟩
  have inv {ρ : MatRep D.K.G Unit R} (col : ∀ g ∈ Dec v.1, ρ g = 1) (s) : IsArrow S.Λ S ρ 0 (Pi.single v.1 1) s :=
    ⟨zero_mem _, fun w _ _ g m => by obtain rfl | h := eq_or_ne w v; exacts [by simp [col g m], by simp [h]]⟩
  have ne {w : S.primes} (h : w ≠ ⟨v, v.2.mem S⟩) : w.1 ≠ v := Subtype.val_injective.ne h
  cases u : up v.1 <;> rw [u] at arr
  · refine (follows_triple (e := 0) hU π ck eρ (inv col _) arr ⟨by simp, .const 0, by simp⟩ fun t y h e => ?_).imp_right fun H a ha a' ha' r r' e => ?_
    · obtain ⟨g, un⟩ := uρ
      simpa [un.mul_right_eq_zero.1 ((h g).symm.trans (mul_zero _))] using e v (v.2.mem S) u
    have tr (a) : triple S 0 b (Pi.single v.1 1) t 0 a = b (locRep S a ⟨v, v.2.mem S⟩) () := by
      rw [triple, Fintype.sum_eq_single ⟨v, v.2.mem S⟩ fun w h => by simp [Mx.thetaAt_eq, Mx.lc, ne h]]
      have m := Mx.locRep_mem a ⟨v, v.2.mem S⟩
      generalize locRep S a _ = g at m ⊢
      have := congrFun (Mx.col_mul arr g⁻¹ g) ()
      simp [col g m, show b 1 = 0 by simpa using Mx.col_mul arr 1 1, Mx.thetaAt_eq, Mx.lc, u] at this ⊢
      linear_combination this
    simpa only [tr] using H a ha a' ha' r r' e
  · refine (follows_triple (e := 0) hU π ck eρ arr (inv (fun g m => by simp [col _ (inv_mem m)]) _) ⟨by simp, .const 0, by simp⟩
      fun t y h _ => ?_).imp_right fun H a ha a' ha' r r' e => ?_
    · obtain ⟨g, m, un⟩ := ub
      exact un.mul_left_eq_zero.1 (by simp [h g, col g m])
    have tr (a) : triple S b 0 t (Pi.single v.1 1) 0 a = -b (locRep S a ⟨v, v.2.mem S⟩) () := by
      rw [triple, Fintype.sum_eq_single ⟨v, v.2.mem S⟩ fun w h => by simp [Mx.thetaAt_eq, Mx.lc, ne h]]
      simp [Mx.thetaAt_eq, Mx.lc, u]
    have := H a ha a' ha' r r' e
    rw [tr, tr] at this
    linear_combination -this

end

theorem follows_sol [IsCNL C] [CharP R p] (hU : S.Large) (ι : C →+* R) (π : R →+* k) [IsLocalHom π] (x : S.Λ →+* C) [IsLocalHom x] (ck : HasSelmerCorankLeOne (π.comp (ι.comp x)))
    {P : Sol D.K n C} (h : IsSol S P) (t : P.t = 0) (m : ∀ a, P.co a ∈ maximalIdeal C) {i l : Fin (n + 1)} (adj : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1)
    (ex : ∀ g, x (Gap.dl S (bif up v.1 then g else g⁻¹)) = (P.x g).y i i * (P.x g⁻¹).y l l) (dp : ∀ w ∈ S.primes, Wild w ∨ Deep w)
    (sep : ∀ w ∈ S.primes, Deep w → π (ι ((P.x (frob w)).y i i)) ≠ π (ι ((P.x (frob w)).y l l))) (some : ∃ g, π (ι ((P.x g).y i i)) ≠ π (ι ((P.x g).y l l)))
    (off : ∀ u ≠ v, ∀ g, (P.c u g).y i l = 0) (col : ∀ g, (P.c v g).y i i = (P.c v g).y l l) (ne : ∃ g, π (ι ((P.c v g).y i l)) ≠ 0) :
    ∃ f : D.K.G → R, (∀ g : Dec v.1, f g * ι ((P.c v g).y l l) = ι ((P.c v g).y i l)) ∧ Follows (ι.comp x) fun a => f (locRep S a ⟨v, v.2.mem S⟩) := by
  let := x.toAlgebra; let := ι.toAlgebra; let := (ι.comp x).toAlgebra
  have : IsLocalHom (algebraMap S.Λ C) := ‹_›
  have : IsScalarTower S.Λ C R := .of_algebraMap_eq' rfl
  obtain ⟨ρ, eρ, rep⟩ : ∃ ρ : MatRep D.K.G Unit R, (∀ g, ρ g () () = ι (x (Gap.dl S g))) ∧ ρ.IsRep S.Λ S.set := by
    obtain ⟨ρ, _, _, _, e, rep, -⟩ := exists_univ S
    exact ⟨ρ.base R, fun g => congrArg (algebraMap S.Λ R) (e g), rep.base R⟩
  have ju (u i) : IsUnit ((P.j u).y i i) := by simpa [Sol.co, ElementCoordinate.val] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (m (.j u (.y i i))))
  have χm (i g g') : (P.x (g * g')).y i i = (P.x g).y i i * (P.x g').y i i := by rw [h.rep.mul, t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag]
  have inv (g) : (P.x g).y l l * (P.x g⁻¹).y l l = 1 := by simp [← χm, h.rep.one]
  have dg (u g i) : (P.c u g).y i i = (P.x g).y i i := (ju u i).mul_left_cancel (by
    simpa only [t, groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag, mul_comm ((P.x g).y i i)] using congrArg (·.y i i) (h.frame u g).symm)
  have fr (u g) := congrArg (·.y i l) (h.frame u g)
  simp only [t, groupMul_y_eq_algebraMul, orderMul_zero_apply_of_adjacent adj, dg] at fr col ⊢
  obtain ⟨κ, hκ⟩ := (ju v i).dvd (a := (P.j v).y l l)
  obtain ⟨b, eb⟩ : ∃ b : D.K.G → C, ∀ g, b g = κ * ((P.x g).y i l * (P.x g⁻¹).y l l) := ⟨_, fun _ => rfl⟩
  obtain ⟨ℓ, eℓ⟩ : ∃ ℓ : D.K.G → C, ∀ g, ℓ g = (P.x g).y i i * (P.x g⁻¹).y l l := ⟨_, fun _ => rfl⟩
  simp only [← eℓ] at ex
  have act (g y a) : ((bif up v.1 then ρ else ρ.dual) g *ᵥ y) a = ι (ℓ g) * y () := by rw [← ex]; cases up v.1 <;> simp [Matrix.mulVec, eρ]
  have mul (g g') : b (g * g') = b g + ℓ g * b g' := by
    simp only [eb, eℓ, mul_inv_rev, χm]
    rw [h.rep.mul, t, groupMul_y_eq_algebraMul, orderMul_zero_apply_of_adjacent adj]
    linear_combination κ * (P.x g).y i l * (P.x g⁻¹).y l l * inv g'
  have atv (g : Dec v.1) : b g * (P.x g).y l l = (P.c v g).y i l := (ju v i).mul_left_cancel (by
    rw [eb]; linear_combination (P.j v).y i i * κ * (P.x g).y i l * inv g - (P.x g).y i l * hκ + fr v g - (P.j v).y i l * col g)
  have un {g} (ne : π (ι ((P.x g).y i i)) ≠ π (ι ((P.x g).y l l))) : IsUnit (ι (ℓ g) - 1) := by
    rw [← sub_ne_zero, ← map_sub, ← map_sub, show (P.x g).y i i - (P.x g).y l l = (ℓ g - 1) * (P.x g).y l l by rw [eℓ]; linear_combination -(P.x g).y i i * inv g,
      map_mul, map_sub, map_one] at ne
    exact isUnit_of_mul_isUnit_left (.of_map π _ ne.isUnit)
  refine ⟨fun g => ι (b g), fun g => by rw [← atv, map_mul], follows_side (b := fun g _ => ι (b g)) hU π ck eρ ?_ (fun w m no => ?_) (fun g m => ?_)
    (ne.elim fun g ne => ⟨g, g.2, by rw [← atv, map_mul] at ne; exact isUnit_of_mul_isUnit_left (.of_map π _ ne.isUnit)⟩)
    (some.elim fun g ne => ⟨bif up v.1 then g else g⁻¹, by rw [eρ, ex]; exact un ne⟩)⟩
  · rw [← MatRep.IsRep.cocycles_extend C (by cases up v.1; exacts [rep.dual, rep]) S.isLevel.1]
    exact { mul := fun g g' => funext fun a => by rw [mul, map_add, map_mul]; exact congrArg (ι (b g) + ·) (act g (fun _ => ι (b g')) a).symm
            cont := .pi fun _ => (((IsCont.const κ).mul ((y_cont h i l).mul ((y_cont h l l).comp continuous_inv))).congr fun g => (eb g).symm).map (Algebra.linearMap C R)
            unr := fun g m => funext fun _ => by simp [eb, h.unr g m, show i ≠ l by omega] }
  · suffices ∃ y, ∀ g ∈ Dec w, ι (b g) = ι (ℓ g) * y - y from this.elim fun y e => ⟨fun _ => y, fun g m => funext fun _ => by rw [Pi.sub_apply, act, e g m]⟩
    obtain W | d := dp w m
    · obtain ⟨y, hy⟩ := (ju ⟨w, W⟩ l).dvd (a := (P.j ⟨w, W⟩).y i l)
      refine ⟨ι (-κ * y), fun g hg => ?_⟩
      have := fr ⟨w, W⟩ ⟨g, hg⟩
      rw [off _ (ne_of_apply_ne Subtype.val no), hy] at this
      have e : (P.x g).y i l = ((P.x g).y l l - (P.x g).y i i) * y := (ju ⟨w, W⟩ l).mul_left_cancel (by linear_combination this)
      rw [← map_mul, ← map_sub, eb, eℓ, e]
      exact congrArg ι (by linear_combination κ * y * inv g)
    · obtain ⟨y, hy⟩ := (un (sep w m d)).dvd (a := ι (b (frob w)))
      refine ⟨y, fun g hg => (un (sep w m d)).mul_left_cancel ?_⟩
      have := congrArg (ι <| b ·) (show g * frob w = frob w * g from Subtype.ext (Place.IsDeep.commute d ⟨hg, g.2⟩ ⟨frob_mem w, (frob w).2⟩))
      simp only [mul, map_add, map_mul, hy] at this
      linear_combination -this
  · have one (g) (m : g ∈ Dec v.1) : ℓ g = 1 := by rw [eℓ, col ⟨g, m⟩, inv]
    have a := (ex g).trans (one g m)
    have c := (ex g⁻¹).trans (one _ (inv_mem m))
    ext ⟨⟩ ⟨⟩
    cases u : up v.1 <;> simp only [u, cond, inv_inv] at a c <;> simp only [eρ, a, c, map_one, Matrix.one_apply_eq]

end ArtinAllFields.EF.Sh.RegularPoints
