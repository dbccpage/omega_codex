import Gln.GaussianModel.ArthurParameters.BottSamelson.Plucker
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.PBases

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open RamanujanBound Tube MvPolynomial Word
open scoped MatrixGroups
variable {k σ A R T : Type} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [Fintype σ] [DecidableEq σ] [CommRing R] [Algebra k R] [CommRing T] [Algebra k T] 
  (f : A →ₐ[k] T)

def Hull : Type := AdicCompletion (RingHom.ker f).radical A
deriving CommRing, Algebra k

namespace Hull

instance instIsNoetherianRing : IsNoetherianRing (Hull f) := inferInstanceAs (IsNoetherianRing (AdicCompletion ..))

def of : A →ₐ[k] Hull f := IsScalarTower.toAlgHom k _ (AdicCompletion (RingHom.ker f).radical A)

def J : Ideal (Hull f) := (RingHom.ker f).radical.map (of f)

instance : IsAdicComplete (J f) (Hull f) :=
  inferInstanceAs (IsAdicComplete ((RingHom.ker f).radical.map (algebraMap _ (AdicCompletion (RingHom.ker f).radical A)))
    (AdicCompletion (RingHom.ker f).radical A))

theorem mem_radical {P} : P ∈ (RingHom.ker f).radical ↔ IsNilpotent (f P) := exists_congr (by simp)

theorem exists_proj : ∃ a : Hull f →ₐ[k] T, ∀ P, a (of f P) = f P := CompletedPolynomialRing.exists_algHom f fun _ => (mem_radical f).1

def proj : Hull f →ₐ[k] T := (exists_proj f).choose

@[simp] theorem proj_of (P) : proj f (of f P) = f P := (exists_proj f).choose_spec P

theorem nilpotent : IsNilpotent ((J f).map (proj f)) := ((J f).fg_of_isNoetherianRing.map _).isNilpotent_iff_le_nilradical.2 <|
  Ideal.map_le_iff_le_comap.2 <| Ideal.map_le_iff_le_comap.2 fun _ h => by simpa [mem_nilradical] using (mem_radical f).1 h

variable {f} in
theorem mem_J {r} : r ∈ J f ↔ IsNilpotent (proj f r) := by
  have nil {r} (m : r ∈ J f) : IsNilpotent (proj f r) := (nilpotent f).imp fun n e => e.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ m) n)
  obtain ⟨P, m⟩ : ∃ P, of f P - r ∈ J f := by simpa only [pow_one] using! CompletedPolynomialRing.dense 1 r
  exact ⟨nil, fun h => (Submodule.sub_mem_iff_right _ (Ideal.mem_map_of_mem _ ((mem_radical f).2 (by
    simpa using (Commute.all _ _).isNilpotent_add (nil m) h)))).1 m⟩

theorem _root_.ArthurParameters.Carrier.isUnit_of_complete (J : Ideal R) [IsAdicComplete J R] {r} (u : IsUnit (Ideal.Quotient.mk J r)) : IsUnit r :=
  (isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)).1 r u

theorem isUnit {r} (e : proj f r = 1) : IsUnit r := isUnit_of_complete (J f) (by
  rw [Ideal.Quotient.eq.2 (mem_J.2 (by simp [e]) : r - 1 ∈ _)]; exact isUnit_one)

theorem isReduced [IsReduced A] (F : A →+* A) (fin : F.Finite) {q} (lt : 1 < q) (e : ∀ x, F x = x ^ q) : IsReduced (Hull f) := by
  let I := (RingHom.ker f).radical
  have rees {B : Type} [CommRing B] (F : A →+* B) (fin : F.Finite) (inj : Function.Injective F) : ∃ c, ∀ n x, F x ∈ (I ^ (n + c)).map F → x ∈ I ^ n := by
    algebraize [F]
    obtain ⟨c, h⟩ := I.exists_pow_inf_eq_pow_smul (Algebra.linearMap A B).range
    refine ⟨c, fun n x m => ?_⟩
    have := (h (n + c) (by omega)).le.trans (smul_mono_right _ inf_le_right) ⟨by rwa [Ideal.smul_top_eq_map], x, rfl⟩
    rw [Nat.add_sub_cancel, ← Submodule.map_top, ← Submodule.map_smul''] at this
    exact this.elim fun _ p => inj p.2 ▸ by simpa using p.1
  obtain ⟨c, h⟩ := rees F fin ((injective_iff_map_eq_zero _).2 fun x z => IsNilpotent.eq_zero ⟨q, e x ▸ z⟩)
  refine (isReduced_iff_pow_one_lt (R := AdicCompletion I A) q lt).2 fun r z => AdicCompletion.ext_evalₐ fun n => ?_
  obtain ⟨N, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := (I ^ (n + c)).map F)
    (fun x m => ⟨_, pow_mul x .. ▸ e _ ▸ Ideal.mem_map_of_mem F (Ideal.pow_mem_pow m (n + c))⟩) I.fg_of_isNoetherianRing
  obtain ⟨x, p⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (N + n) r)
  have : x ^ q ∈ I ^ (N + n) := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow, p, ← map_pow, z, map_zero])
  have zero (y) (m : y ∈ I ^ n) := (CompletedPolynomialRing.proj_algebraMap (k := k) n y).trans (Ideal.Quotient.eq_zero_iff_mem.2 m)
  exact (CompletedPolynomialRing.apply_eq (CompletedPolynomialRing.proj k I n).toRingHom (fun y m => zero y (Ideal.pow_le_pow_right (by omega) m)) p).symm.trans
    ((zero x (h n x (e x ▸ le (Ideal.pow_le_pow_right (by omega) this)))).trans (map_zero _).symm)

variable (f : MvPolynomial σ k →ₐ[k] T)

theorem hom_ext {a b : Hull f →ₐ[k] R} (nil : ∀ r ∈ J f, IsNilpotent (a r)) (e : ∀ i, a (of f (X i)) = b (of f (X i))) : a = b :=
  AlgHom.ext (CompletedPolynomialRing.hom_ext a.toRingHom b.toRingHom (fun _ m => nil _ (Ideal.mem_map_of_mem _ m))
    fun P => congr($(algHom_ext (f := a.comp (of f)) (g := b.comp (of f)) e) P))

theorem finiteType (I : Ideal (Hull f)) [I.IsMaximal] : J f ≤ I ∧ Algebra.FiniteType k (Hull f ⧸ I) :=
  have le := (IsAdicComplete.le_jacobson_bot (J f)).trans (sInf_le ⟨bot_le, ‹I.IsMaximal›⟩)
  ⟨le, .of_surjective ((Ideal.Quotient.mkₐ k I).comp (of f)) <| Ideal.Quotient.mk_surjective.forall.2 fun r =>
    (CompletedPolynomialRing.dense 1 r).imp fun _ m => Ideal.Quotient.eq.2 (le (by rwa [pow_one] at m))⟩

variable [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem isPBasis : Formal.IsPBasis p fun i => of f (X ((Fintype.equivFin σ).symm i)) := CompletedPolynomialRing.isPBasis_comp (CompletedPolynomialRing.isPBasis p _) _

include p

theorem exists_lift (I : Ideal R) [IsAdicComplete I R] (g : MvPolynomial σ k →ₐ[k] R) (h : ∀ P, IsNilpotent (f P) → g P ∈ I) :
    ∃ a : Hull f →ₐ[k] R, (∀ P, a (of f P) = g P) ∧ J f ≤ I.comap a := by
  obtain ⟨b, e⟩ : ∃ b : Hull f →ₐ[k] R ⧸ I, ∀ P, b (of f P) = g P := CompletedPolynomialRing.exists_algHom ((Ideal.Quotient.mkₐ k I).comp g) fun P m =>
    ⟨1, (pow_one _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (h P ((mem_radical f).1 m)))⟩
  obtain ⟨a, -, q⟩ := (isPBasis f p).exists_lift k b _ fun _ => e _
  obtain rfl : a.comp (of f) = g := algHom_ext ((Fintype.equivFin σ).symm.surjective.forall.2 q)
  exact ⟨a, fun _ => rfl, Ideal.map_le_iff_le_comap.2 fun P m => h P ((mem_radical f).1 m)⟩

end Hull

attribute [irreducible] Hull.of Hull.proj Hull.J

theorem exists_normalise {d} (X : Fin d × Fin 2 × Fin 2 → R) (a : R →+* T) (unit : ∀ r, a r = 1 → IsUnit r) (l : Gal T) (e : ∀ j x y, a (X (j, x, y)) = l j x y) :
    ∃ m : Gal R, ∀ {S : Type} [CommRing S] (b : R →+* S) (l : Gal S), (∀ j x y, b (X (j, x, y)) = l j x y) → ∀ j < d, m.map b j = l j := by
  choose u h using fun j => (unit (X (j, 0, 0) * X (j, 1, 1) - X (j, 0, 1) * X (j, 1, 0)) (by simp [e, SL2.det_eq])).exists_right_inv
  refine ⟨fun j => if k : j < d then ⟨.of fun x y => X (⟨j, k⟩, x, y) * ![1, u ⟨j, k⟩] y, by
    rw [Matrix.det_fin_two]; simp; linear_combination h ⟨j, k⟩⟩ else 1, fun b l e j k => ?_⟩
  have : b (u ⟨j, k⟩) = 1 := by simpa [e, SL2.det_eq] using congr(b $(h ⟨j, k⟩))
  apply SL2.ext <;> rw [Gal.map_apply, dite_eq_left k] <;> simp [e, this]

theorem lift_same {P : Type} [AddCommGroup P] {A : Tower k P} {a : R →ₐ[k] T} (onto : Function.Surjective a) {d} {m : Gal R} {l}
    (h : A.Same d (m.map (a : R →+* T)) l) : ∃ m', A.Same d m m' ∧ ∀ j < d, m'.map a j = l j := by
  induction d with
  | zero => exact ⟨m, nofun, nofun⟩
  | succ d ih =>
    obtain ⟨m', p, e⟩ := ih (h.mono d.le_succ)
    obtain ⟨c, q⟩ := onto.exists.1 (exists_upper (h d d.lt_succ_self))
    have early (j) (k : j < d) := (Function.update_of_ne k.ne (SL2.upper (-A.coef d m m') * m d * SL2.upper c) m').symm
    refine ⟨_, Nat.forall_lt_succ_right.2 ⟨p.trans (.of_eq early), ?_⟩, Nat.forall_lt_succ_right.2 ⟨fun j k => (congrArg _ (early j k).symm).trans (e j k), ?_⟩⟩
    · rw [A.cocycle p (Tower.Same.of_eq early), A.coef_eq_zero early, add_zero, Function.update_self]; exact shear ..
    · rw [q, A.cocycle (p.map a) (Tower.Same.of_eq e), A.coef_eq_zero e, ← A.map_coef]; simp [Gal.map]

end ArthurParameters.Carrier
