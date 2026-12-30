import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.DictionaryDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Main
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {O R B : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing B]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R}

namespace GenericTangent
open RankInduction₂ LocalAtP ThinLocus Function TrivSqZeroExt

theorem exists_dual {f : B →+* R} [IsLocalHom f] {d} (h : Flag.Der f d) : ∃ g : B →+* DualNumber R, IsLocalHom g ∧ (∀ a, (g a).fst = f a) ∧ ∀ a, (g a).snd = d a :=
  ⟨.mk' ⟨⟨fun a => inl (f a) + inr (d a), by simp [h.one]⟩, fun a b => by ext <;> simp [h a b, mul_comm]⟩ fun a b => by ext <;> simp,
    ⟨fun a u => .of_map f a (by rw [← add_zero (f a)]; exact isUnit_iff_isUnit_fst.1 u)⟩, fun _ => add_zero _, fun _ => zero_add _⟩

variable [IsCNL R] [IsCNL B]

local instance lr : IsLocalRing (DualNumber B) := .of_isUnit_or_isUnit_one_sub_self fun a => by simpa [isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self a.fst
attribute [-instance] FramedDeformation.SquareZeroExtension₂.instCommRing₂
attribute [instance 20000] TrivSqZeroExt.commRing
local instance cnl : IsCNL (DualNumber B) := isCNL_of_finite_of_isLocalRing (algebraMap B _) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite B (B × B))))
local instance loc : IsLocalHom (algebraMap B (DualNumber B)) := ⟨fun _ => isUnit_iff_isUnit_fst.1⟩
local instance pc [PComplete p B] : PComplete p (DualNumber B) := DensityLemmas.pComplete (algebraMap B _)

theorem ringHom_algebraMap_padicInt_eq [PComplete p B] {U : Type} [CommRing U] [Algebra ℤ_[p] U] (F G : U →+* B) (a) : F (algebraMap ℤ_[p] U a) = G (algebraMap _ _ a) :=
  DFunLike.congr_fun ((padicIntHom_unique (F.comp (algebraMap ℤ_[p] U))).trans (padicIntHom_unique (G.comp (algebraMap ℤ_[p] U))).symm) a

open Polynomial in
theorem generic [IsDomain R] [CharZero R] [PComplete p R] [Algebra ℤ_[p] R] (res : ∀ r : R, ∃ a : ℤ, r - a ∈ maximalIdeal R) : ∃ (e : ℕ) (y : Fin e → R), ↑(e + 1) ≤ ringKrullDim R ∧
    ∀ θ : R →+* DualNumber R, (∀ a, (θ a).fst = a) → (∀ i, (θ (y i)).snd = 0) → ∀ a, (θ a).snd = 0 := by
  have mp := PComplete.mem_maximalIdeal p R
  obtain ⟨e, y, dim, my, rad⟩ := exists_system_of_parameters ((Ideal.span_singleton_le_iff_mem _).2 mp)
  refine ⟨e, y, ?_, fun θ one kill a => by_contra fun ne => ?_⟩
  · rw [Nat.cast_succ, ← dim]; exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (by simpa using (Fact.out : p.Prime).ne_zero)
  obtain ⟨f, _, hf⟩ := DensityLemmas.exists_local_eval p y my
  have fin := finite_of_radical (maximalIdeal _) f.toRingHom (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _))
    (rad.trans (Ideal.radical_mono (sup_le ((Ideal.span_singleton_le_iff_mem _).2 (map_natCast f.toRingHom p ▸ Ideal.mem_map_of_mem _ fun u => mp (by simpa using u.map f)))
      (span_range_le.2 fun i => hf i ▸ Ideal.mem_map_of_mem f.toRingHom (DensityLemmas.X_mem i))))))
    (residue_surjective.forall.2 fun r => let ⟨a, h⟩ := res r; ⟨a, by rw [RingHom.comp_apply, map_intCast f.toRingHom]; exact (Ideal.Quotient.eq.2 h).symm⟩)
  have eq : ∀ r, inl (f r) = θ (f r) := series_ext ((algebraMap R (DualNumber R)).comp f.toRingHom) (θ.comp f.toRingHom)
    (fun i => map_nonunit _ _ (DensityLemmas.X_mem i)) (ringHom_algebraMap_padicInt_eq _ _) fun i => by ext <;> simp [algebraMap_eq_inl, hf, one, kill]
  have der (q : Polynomial _) : (θ (q.eval₂ f.toRingHom a)).snd = q.derivative.eval₂ f.toRingHom a * (θ a).snd := by
    induction q using Polynomial.induction_on' with
    | add q r a b => simp only [eval₂_add, map_add, snd_add, a, b, add_mul]
    | monomial k c => rw [derivative_monomial, eval₂_monomial, eval₂_monomial]; simp [← eq, one, mul_assoc]
  obtain ⟨q, mon, z⟩ := fin.to_isIntegral a
  have all (k) : (derivative^[k] q).eval₂ f.toRingHom a = 0 := by
    induction k with
    | zero => exact z
    | succ k ih => rw [iterate_succ_apply', ← mul_eq_zero_iff_right ne, ← der, ih, map_zero]; rfl
  exact lt_irrefl _ (lt_rootMultiplicity_of_isRoot_iterate_derivative (t := a) (mon.map f.toRingHom).ne_zero fun k _ => by rw [iterate_derivative_map, IsRoot, eval_map, all])

theorem exists_ev [PComplete p B] {Q : Pl D Empty n B} (G : Good S Q) : ∃ e : PlainUniversalRing ℤ_[p] D Empty n →+* B, IsLocalHom e ∧ ∀ c, e (Ser.X _ c) = Q.co c := by
  obtain ⟨U, _, _, _, f, h⟩ := exists_univ n ℤ_[p] S
  obtain ⟨φ, _, -, e⟩ := h.lift (padicIntHom p B) (isLocalHom_of_padicInt _) G
  exact ⟨φ.comp f, ⟨fun a u => (local_onto h.onto).1 a (.of_map φ _ u)⟩, e⟩

variable [Algebra ℤ_[p] R] (h : Hyp S A X 𝔭 P Z)
include h

theorem zp : IsLocalHom (algebraMap ℤ_[p] R) := have := local_onto h.onto; local_alg (P.hom ℤ_[p])
theorem hom_X (c) : P.hom ℤ_[p] (Ser.X _ c) = P.co c := have := zp h; Ser.ev_X h.small c

theorem good : Good S P := by
  have := local_onto h.onto; have := zp h
  convert (good_iff (P.hom ℤ_[p])).1 h.min.1.2 using 1
  exact Pl.co_inj.2 fun c => by rw [co_uP, hom_X h]

theorem const (f : R →+* B) [IsLocalHom f] (z : ∀ c, f (P.co c) = 0) (r) : ∃ a, f r = f (algebraMap ℤ_[p] R a) := by
  have := zp h
  have : IsLocalHom (P.hom ℤ_[p]).toRingHom := ⟨(local_onto h.onto).1⟩
  have := complete (p := p) (f.comp (algebraMap ℤ_[p] R))
  obtain ⟨r, rfl⟩ := h.onto r
  have e := Ser.ev_X (O := ℤ_[p]) (a := fun c => Function.const _ (0 : ℤ_[p]) (P.co c)) fun _ => zero_mem _
  generalize Ser.ev ℤ_[p] (fun c => Function.const _ (0 : ℤ_[p]) (P.co c)) = g at e
  exact ⟨g r, ser_ext (f.comp (P.hom ℤ_[p]).toRingHom) (f.comp ((algebraMap _ R).comp g.toRingHom)) (ringHom_algebraMap_padicInt_eq _ _) (fun c => by simp [e, hom_X h, z]) r⟩

theorem ring : IsDomain R ∧ CharZero R ∧ PComplete p R ∧ Finite (ResidueField R) ∧ (∀ r : R, ∃ a : ℤ, r - a ∈ maximalIdeal R) ∧ ∀ j, P.t j ≠ 0 := by
  have := zp h
  have := h.locus.min.1.1
  obtain ⟨φ, inj, e⟩ := h.emb
  have dom := inj.isDomain φ
  have p0 : (p : R) ≠ 0 := fun z => by simpa using h.locus.p_mem.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using congrArg φ z))
  have res (r : R) : ∃ a < p, residue R r = residue R a := by
    have := isCNL_of_surjective_of_nontrivial (residue R) residue_surjective
    obtain ⟨a, e⟩ := const h (residue R) (fun c => (residue_eq_zero_iff _).2 (h.small c)) r
    exact a.exists_mem_range.imp fun c m => ⟨m.1, e.trans (Ideal.Quotient.eq.2 (by simpa only [map_sub, map_natCast] using map_nonunit (algebraMap ℤ_[p] R) _ m.2))⟩
  refine ⟨dom, charZero_of_inj_zero fun m z => by_contra fun ne => ?_, complete (algebraMap ℤ_[p] R),
    .of_surjective (fun a : Fin p => residue R a.1) (residue_surjective.forall.2 fun r => let ⟨a, l, e⟩ := res r; ⟨⟨a, l⟩, e.symm⟩),
    fun r => let ⟨a, _, e⟩ := res r; ⟨a, by rw [Int.cast_natCast]; exact Ideal.Quotient.eq.1 e⟩, fun j z => ?_⟩
  · rw [← map_natCast (algebraMap ℤ_[p] R), PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne), map_mul, map_pow, map_natCast] at z
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ p0) z
  simpa using (h.locus.t_mem j).1 (Ideal.Quotient.eq_zero_iff_mem.1 ((congrArg (·.t j) e).symm.trans ((congrArg φ z).trans φ.map_zero)))

theorem tangent [PComplete p B] {Q : Pl D Empty n B} (G : Good S Q) (f : B →+* R) [IsLocalHom f] (eq : Q.map f = P) :
    ∃ (e : ℕ) (y : Fin e → B), ↑(e + 1) ≤ ringKrullDim R ∧ ∀ d, Flag.Der f d → (∀ a, d (y a) = 0) → ∀ c, d (Q.co c) = 0 := by
  obtain ⟨_, _, _, _, res, -⟩ := ring h
  obtain ⟨v, _, hv⟩ := exists_ev G
  replace eq (c) : f (Q.co c) = P.co c := by rw [← eq, Pl.co_map]
  have su : Surjective (f.comp v) := h.onto.forall.2 fun a => ⟨a, ser_ext (f.comp v) (P.hom ℤ_[p]).toRingHom (ringHom_algebraMap_padicInt_eq _ _) (fun c => by simp [hv, eq, hom_X h]) a⟩
  obtain ⟨e, y, dim, H⟩ := generic (p := p) res
  obtain ⟨y, rfl⟩ := su.comp_left y
  refine ⟨e, v ∘ y, dim, fun d der kill c => ?_⟩
  suffices k : ∀ a, f (v a) = 0 → d (v a) = 0 by
    obtain ⟨g, _, g₁, g₂⟩ := exists_dual der
    obtain ⟨θ, (e : ∀ a, θ (f (v a)) = g (v a))⟩ := exists_factor su (g.comp v) fun a z => TrivSqZeroExt.ext ((g₁ _).trans z) ((g₂ _).trans (k a z))
    rw [← hv, ← g₂, ← e]
    exact H θ (su.forall.2 fun a => by simp [e, g₁]) (fun i => by simpa [e, g₂] using kill i) _
  intro a z
  have pr := h.locus.min.1.1
  obtain ⟨T, _, _, π, φ, sπ, ker, inj, hφ⟩ : ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (π : _ →+* T) (φ : R →+* T), Surjective π ∧ RingHom.ker π = parallelLocus 0 𝔭 {} S ∧
      Injective φ ∧ ∀ c, φ (P.co c) = π (Ser.X O c) :=
    let ⟨φ, inj, e⟩ := h.emb
    ⟨_, _, Ideal.Quotient.isDomain _, _, φ, Ideal.Quotient.mk_surjective, Ideal.mk_ker, inj, fun c => by rw [← Pl.co_map, e, Pl.co_map, uP, Pl.co_of]⟩
  obtain ⟨W, _, _, _, u, U⟩ := exists_univ n O S
  have := local_onto U.onto
  have : IsLocalHom u.toRingHom := ⟨this.1⟩
  have := local_alg u
  obtain ⟨q, (hq : ∀ a, q (u a) = _)⟩ := exists_factor (π := u.toRingHom) U.onto π (U.ker.le.trans (h.locus.min.1.2.trans ker.ge))
  have sq : Surjective q := sπ.forall.2 fun a => ⟨_, hq a⟩
  have := isCNL_of_surjective_of_nontrivial q sq
  have := IsLocalHom.of_surjective q sq
  have := complete (p := p) (algebraMap O W)
  have := complete (p := p) q
  obtain ⟨w, _, hw⟩ := exists_ev U.good
  simp only [co_uP] at hw
  have sq : ∀ a, q (w a) = φ (f (v a)) := ser_ext (q.comp w) (φ.comp (f.comp v)) (ringHom_algebraMap_padicInt_eq _ _) fun c => by simp [hw, hq, hv, eq, hφ]
  have : IsLocalHom φ := ⟨su.forall.2 fun a k => ((IsUnit.of_map q _ (sq a ▸ k)).of_map w a).map _⟩
  obtain ⟨g, _, g₁, g₂⟩ := exists_dual (f := φ.comp f) (d := φ.toAddMonoidHom.comp d) fun a b => by simp [der a b]
  obtain ⟨Ψ, _, ΨC, ΨX⟩ := U.lift ((algebraMap T _).comp (q.comp (algebraMap O W))) inferInstance (G.map g)
  have e₁ : ∀ a, Ψ (w a) = g (v a) := ser_ext (Ψ.comp w) (g.comp v) (ringHom_algebraMap_padicInt_eq _ _) fun c => by simp [hw, ΨX, Pl.co_map, hv]
  have e₂ : ∀ a, q (u a) = (Ψ (u a)).fst := ser_ext (q.comp u.toRingHom) ((fstHom T T T).toRingHom.comp (Ψ.comp u.toRingHom)) (by simp [ΨC, algebraMap_eq_inl])
    fun c => by simp [hq, ΨX, Pl.co_map, g₁, eq, hφ]
  have le : parallelLocus 0 𝔭 {} S ≤ RingHom.ker (Ψ.comp u.toRingHom) := (h.locus.smooth _ pr le_rfl h.locus.le h.locus.avoids).2.ge.trans <| Ideal.span_le.2 fun b ⟨s, n, m⟩ => by
    have z : Ψ (u s) * Ψ (u b) = 0 := by rw [← map_mul, ← map_mul, U.ker.ge m, map_zero]
    rw [← ker, RingHom.mem_ker, ← hq, e₂] at n
    have a : (Ψ (u b)).fst = 0 := by simpa [n] using congrArg fst z
    exact TrivSqZeroExt.ext a (by simpa [a, n] using congrArg snd z)
  obtain ⟨b, e⟩ := U.onto (w a)
  have : Ψ (u b) = 0 := le (by rw [← ker, RingHom.mem_ker, ← hq, e, sq, z, map_zero])
  exact inj (by simpa [e, e₁, g₂] using congrArg snd this)

end GenericTangent

end ArtinAllFields.EF.MC.ParallelDensity
