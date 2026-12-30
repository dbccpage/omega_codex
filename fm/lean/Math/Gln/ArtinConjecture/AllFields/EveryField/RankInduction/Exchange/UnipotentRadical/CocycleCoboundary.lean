import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochains
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.AcyclicCover
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
open Topology Filter Function _root_.ArtinAllFields.Ch
open Sh (IsSmoothRep)
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC)
open ArtinSoluble.Z.K (cob_map cob_cons cob_congr cob_add cob_sub)
variable {p k : ℕ} {R Q N V V' B : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace V] [MulAction Q V]
  [TopologicalSpace V'] [MulAction Q V'] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X X' Y Y' : Rep.{0} R Q}

variable (R B ν) in
def fns : Submodule R (Q → B) where
  carrier := {f | (∀ᶠ g in 𝓝 1, ∀ q, f (q * g) = f q) ∧ ∀ t q, f (ν t * q) = f q}
  zero_mem' := by simp
  add_mem' a b := ⟨(a.1.and b.1).mono (by simp +contextual), by simp [a.2, b.2]⟩
  smul_mem' _ _ a := ⟨a.1.mono (by simp +contextual), by simp [a.2]⟩

namespace IsRad
variable (h : IsRad p ν)
include h

theorem pushout (sm : IsSmoothRep X) (l : IsLevi ν Y) (ι : Y →ₗ[R] B) (i : Injective ι) (e : X →ₗ[R] B) (inv : ∀ t x, e (X.ρ (ν t) x) = e x) :
    ∃ Y' j f, (IsLevi ν Y' ∧ Eqv Y Y' j ∧ Injective j) ∧ Eqv X Y' f ∧ ∀ x y, (∀ q, e (X.ρ q x) = ι (Y.ρ q y)) → f x = j y := by
  have := h.group
  let ρ : Representation R Q (Q → B) := ⟨⟨fun g => .funLeft R B (· * g), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩
  have st (g) : fns R B ν ≤ (fns R B ν).comap (ρ g) := fun f m =>
    ⟨((Continuous.tendsto' (f := (g⁻¹ * · * g)) (by fun_prop) 1 1 (by simp)).eventually m.1).mono fun u a q => by simpa [ρ, mul_assoc] using a (q * g),
      by simp [ρ, mul_assoc, m.2]⟩
  have ex (X : Rep.{0} R Q) (sm : IsSmoothRep X) (e : X →ₗ[R] B) (inv : ∀ t x, e (X.ρ (ν t) x) = e x) :
      ∃ f, Eqv X (.of (ρ.subrepresentation _ st)) f ∧ ∀ x q, (f x).1 q = e (X.ρ q x) :=
    ⟨(LinearMap.pi fun q => e ∘ₗ X.ρ q).codRestrict _ fun x => ⟨(sm x).mono (by simp +contextual), by simp [inv]⟩,
      fun g x => Subtype.ext (funext fun q => show e (X.ρ q (X.ρ g x)) = e (X.ρ (q * g) x) by simp), fun _ _ => rfl⟩
  obtain ⟨f, a, hf⟩ := ex X sm e inv
  obtain ⟨j, b, hj⟩ := ex Y l.sm ι (by simp [l.triv])
  exact ⟨_, j, f, ⟨⟨fun f => f.2.1.mono fun _ a => Subtype.ext (funext a), fun t f => Subtype.ext (funext fun q =>
    show f.1 (q * ν t) = _ by simpa [h.ν_conj] using f.2.2 (h.conj q t) q)⟩, b, fun x y k => i (by simpa [hj] using congr(($k).1 1))⟩, a,
    fun x y k => Subtype.ext (funext fun q => by rw [hf, hj, k])⟩

variable (nil : IsNilpotent (p : R)) {φ : X → List Q → Y}
include nil

theorem core (pr : Module.Projective R X) (sm : IsSmoothRep X) (l : IsLevi ν Y) (c : IsCoch (k + 2) X Y φ) (cl : ∀ x s, cob (φ x) s = 0)
    (di : IsCoboundaryInExtension ν X fun x s => φ x (s.map ν)) : ∃ Y' j, (IsLevi ν Y' ∧ Eqv Y Y' j ∧ Injective j) ∧ IsBd (k + 1) X Y' fun x s => j (φ x s) := by
  have := h.group
  induction k using Nat.strong_induction_on generalizing X with | h k ih
  obtain ⟨A, π, smA, eπ, sπ, ψ, cψ, dψ⟩ := c.exists_cover h sm cl
  obtain ⟨C, _, _, ι, b, inj, cb, db⟩ := di
  let η (x : A) (s : List N) := ι (ψ x (s.map ν)) - if s.length = k + 1 then b (π x) s else 0
  have cη : Disc ν A η := by
    refine ⟨fun x y s => ?_, by simp [η, cψ.smul, cb.smul, smul_sub], by simp [η, cψ.nil], fun t x s => ?_⟩
    · simp only [η, map_add, cψ.add, cb.add]; split_ifs <;> abel
    · simpa [η, eπ _ _, cb.inv, comp_def, ν.map_add_eq_mul, l.triv] using congrArg ι (cψ.eqv (ν t) x (s.map ν))
  have ker {x} (z : π x = 0) (s) : η x s = ι (ψ x (s.map ν)) := by simp [η, z, show b 0 s = 0 by simpa using cb.smul 0 0 s]
  have clψ {x} (z : π x = 0) (s) : cob (ψ x) s = 0 := by simp [← dψ, z, c.zero]
  suffices ∃ F σ Y' j χ, (IsLevi ν Y' ∧ Eqv Y Y' j ∧ Injective j) ∧ Eqv F A σ ∧ Surjective σ ∧ IsCoch (k + 1) F Y' χ ∧ (∀ x s, cob (χ x) s = 0) ∧
      ∀ x, π (σ x) = 0 → ∀ s, χ x s = j (ψ (σ x) s) by
    obtain ⟨F, σ, Y', j, χ, hj, eσ, sσ, cχ, dχ, eq⟩ := this
    obtain ⟨r, hr⟩ := Module.projective_lifting_property (π ∘ₗ σ) .id (sπ.comp sσ)
    have hr (x) : π (σ (r x)) = x := congr($hr x)
    have a := ((cψ.pre eσ).post hj.2.1).sub cχ
    refine ⟨Y', j, hj, fun x => a.lin (r x), ⟨by simp [-IsCoch.lin_apply], by simp [-IsCoch.lin_apply], fun _ => a.nil _, fun _ => a.len _, fun _ => a.lc _,
      fun q x s => ?_⟩, fun x s => by simp only [a.lin_apply, cob_sub, dχ, ← lin_cob, ← dψ, hr, sub_zero]⟩
    have : a.lin (r (X.ρ q x) - F.ρ q (r x)) = 0 := funext fun s => sub_eq_zero.2 (eq _ (by simp [eσ _ _, eπ _ _, hr]) s).symm
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    exact a.eqv q _ s
  rcases k with _ | k
  · obtain ⟨Y', j, f, hj, ef, eq⟩ := h.pushout smA l ι inj ⟨⟨(η · [0]), (cη.add · · _)⟩, (cη.smul · · _)⟩ fun t x => by
      have a := db (π (A.ρ (ν t) x)) [0, t]
      simp only [dψ, List.map, cob_cons, ArtinSoluble.Z.K.cob_nil, sub_zero, map_sub] at a
      refine Eq.trans ?_ (cη.inv t x [0])
      simpa [η] using (sub_eq_sub_iff_sub_eq_sub.1 a).symm
    refine ⟨A, .id, Y', j, fun x s => if s.length = 1 then f x else 0, hj, fun _ _ => rfl, surjective_id,
      ⟨by intros; split_ifs <;> simp, by simp, by simp, fun _ _ n => if_neg n, fun _ _ _ _ => .of_constant _ (by simp),
        fun q x s => by simp [apply_ite (Y'.ρ q), ef _ _]⟩, fun x s => ?_, fun x (z : π x = 0) s => ?_⟩
    · rw [cob_trunc, ite_eq_right_iff, List.length_eq_two]
      rintro ⟨a, b, rfl⟩
      simp [cob_cons]
    obtain n | n := ne_or_eq s.length 1
    · simp [n, cψ.len x s n]
    obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 n
    refine eq x _ fun q => ?_
    have z : π (A.ρ q x) = 0 := by rw [eπ, z, map_zero]
    exact (ker z _).trans (congrArg ι (by simpa [← cψ.eqv, cob_cons, sub_eq_zero] using clψ z [q * g, 1]))
  obtain ⟨F, σ, _, smF, eσ, sσ, C', _, _, ι', b', inj', cb', db'⟩ := h.exists_free nil smA cη (fun x s => by
    rw [cob_sub, ← lin_cob, ← cob_map, ← dψ, cob_trunc, ← db]
    split_ifs with n
    · exact sub_self _
    · simp [c.len _ (s.map ν) (by simpa)]) fun x => by simp [η, cψ.len]
  obtain ⟨r, hr⟩ := Module.projective_lifting_property (π ∘ₗ σ) .id (sπ.comp sσ)
  have hr (x) : π (σ (r x)) = x := congr($hr x)
  let S := LinearMap.ker (π ∘ₗ σ)
  let X₁ : Rep R Q := .of (F.ρ.subrepresentation S fun q x (z : π (σ x) = 0) => show π (σ _) = 0 by rw [eσ, eπ, z, map_zero])
  have z (x : S) : π (σ x) = 0 := x.2
  let P : F →ₗ[R] S := (LinearMap.id - r ∘ₗ π ∘ₗ σ).codRestrict S (by simp [S, hr])
  have hP (x : S) : P x = x := Subtype.ext (show x - r (π (σ x)) = x by simp [z])
  have e₁ : Eqv X₁ F S.subtype := fun _ _ => rfl
  obtain ⟨Y', j, hj, β, cβ, dβ⟩ := ih k k.lt_succ_self (X := X₁) (.of_split S.subtype P (LinearMap.ext hP)) (fun x => (smF x.1).mono fun _ e => Subtype.ext e)
    ((cψ.pre eσ).pre e₁) (fun x => clψ (z x)) ⟨C', _, _, ι' ∘ₗ ι, fun x => b' x.1, inj'.comp inj,
      ⟨fun _ _ => cb'.add _ _, fun _ _ => cb'.smul _ _, fun _ => cb'.nil _, fun t x => cb'.inv t x.1⟩, fun x s => (congrArg ι' (ker (z x) s).symm).trans (db' x.1 s)⟩
  obtain ⟨γ, cγ, eq⟩ := cβ.extend smF hj.1.sm e₁ P hP
  exact ⟨F, σ, Y', j, _, hj, eσ, sσ, cγ.cob, by simp, fun x z s => (congrArg (cob · s) (eq ⟨x, z⟩)).trans (dβ _ s).symm⟩

end IsRad

theorem Eqv.op {f} (e : Eqv X Y f) (z x) : f (X.ρ.asAlgebraHom z x) = Y.ρ.asAlgebraHom z (f x) := by
  induction z using MonoidAlgebra.induction_on with
  | of g => simp [e g x]
  | add _ _ a b => simp [a, b]
  | smul _ _ a => simp [a]

theorem IsLevi.eqv (l : IsLevi ν Y) {z} (m : z ∈ centre R ν) : Eqv Y Y (Y.ρ.asAlgebraHom z) := fun q => by
  induction m using Algebra.adjoin_induction with
  | mem _ m =>
    obtain ⟨a, m, rfl⟩ := m
    obtain ⟨t, e⟩ := m q
    exact fun y => by simpa [l.triv] using congr(Y.ρ $e y)
  | algebraMap r => rw [AlgHom.commutes]; simp
  | add _ _ _ _ a b => simp [a, b]
  | mul _ _ _ _ a b => simp [a, b]

theorem IsCoch.isBd_zero {φ : X → List Q → Y} (c : IsCoch 1 X Y φ) (l : IsLevi ν Y) (z : ∀ w, d w = 0 → res ν φ w = 0) : IsBd 0 X Y φ := by
  refine ⟨fun _ _ => 0, ⟨by simp, by simp, by simp, by simp, fun _ _ _ _ => .const 0, by simp⟩, fun x s => Eq.trans ?_ ArtinSoluble.Z.K.cob_zero.symm⟩
  refine (ne_or_eq s.length 1).elim (c.len x s) fun n => ?_
  obtain ⟨g, rfl⟩ := List.length_eq_one_iff.1 n
  simpa [c.res_of l, ← c.eqv] using congrArg (Y.ρ g) (z (Sys.of _ [0] (X.ρ g⁻¹ x)) (by rw [valid.d_of trivial]; simp [cob_cons]))

theorem IsRad.shift [Module.Projective R X] (h : IsRad p ν) (nil : IsNilpotent (p : R)) (sm : IsSmoothRep X) (l : IsLevi ν Y) {φ : X → List Q → Y}
    (c : IsCoch (k + 2) X Y φ) (cl : ∀ x s, cob (φ x) s = 0) (z : ∀ w, d w = 0 → res ν φ w = 0) :
    ∃ (Z : Rep.{0} R Q) (ψ : X → List Q → Z), IsLevi ν Z ∧ IsCoch (k + 1) X Z ψ ∧ (∀ x s, cob (ψ x) s = 0) ∧
      ∀ z ∈ centre R ν, (IsBd k X Z fun x s => Z.ρ.asAlgebraHom z (ψ x s)) → IsBd (k + 1) X Y fun x s => Y.ρ.asAlgebraHom z (φ x s) := by
  have := h.group
  obtain ⟨Y', j, ⟨l', e, i⟩, ψ, cψ, dψ⟩ := h.core nil ‹_› sm l c cl (by simpa only [c.res_of l] using dies_of_vanishing_on_cycles _ z)
  obtain ⟨Z, g, eg, su, ker⟩ : ∃ Z g, Eqv Y' Z g ∧ Surjective g ∧ ∀ y, g y = 0 ↔ ∃ x, j x = y :=
    ⟨.of (Y'.ρ.quotient (LinearMap.range j) (by rintro q _ ⟨y, rfl⟩; exact ⟨_, e q y⟩)), Submodule.mkQ _, fun _ _ => rfl, Submodule.mkQ_surjective _,
      fun _ => Submodule.Quotient.mk_eq_zero _⟩
  refine ⟨Z, _, ⟨su.forall.2 fun y => (l'.sm y).mono fun q a => by rw [← eg, a], fun t => su.forall.2 fun y => by rw [← eg, l'.triv]⟩, cψ.post eg,
    fun x s => (lin_cob g _ s).symm.trans ((ker _).2 ⟨_, dψ x s⟩), fun z m ⟨χ, cχ, dχ⟩ => ?_⟩
  obtain ⟨γ, cγ, hγ⟩ := cχ.lift sm l'.sm eg su
  obtain ⟨β, cβ, hβ⟩ := ((cψ.post (l'.eqv m)).sub cγ.cob).of_injective e i fun x s => (ker _).1 (by simp [Eqv.op eg, lin_cob, hγ, ← dχ])
  refine ⟨β, cβ, fun x s => i ?_⟩
  rw [lin_cob, funext (hβ x), cob_sub, ← lin_cob, ← dψ, Eqv.op e]
  simp

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
