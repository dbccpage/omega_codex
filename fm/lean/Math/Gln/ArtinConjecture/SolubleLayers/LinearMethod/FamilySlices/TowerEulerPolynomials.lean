import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FamilySlices.BaseChangeEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
noncomputable section
namespace ArtinSoluble.L.Cut
open Filter Polynomial Ultra Fam
open Z (RootsPow Reached reached_K)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {D : R.Setting p} (A : R.Slice D) (F : ∀ L, Reached D L → Z.Family B.toZ L A.Λ)

def Clean : Prop := ∀ (L : D.Layer) (h : Reached D L.U), L.Clean A.n → (F _ h).EulerAt D.R ∧
  ∀ q : Marked p, q.IsOver D.K → q.w ∈ D.R → ∃ k : ℕ, ∃ P Q,
    RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (A.Hplus q) P ∧ RootsPow (q.w.resDeg L.U / q.w.resDeg D.K) (A.Hminus q) Q ∧
    (F _ h).H q.w = P * Q.comp (C (A.δ q ^ k) * .X)

structure Raw : Prop where
  laws : Main.SliceFamilyLaws A
  H_smul : ∀ w, ∀ g ∈ D.K, A.H (g • w) = A.H w
  H : ∀ w ∉ D.pR, (F _ (reached_K D)).H w = A.H w
  level : ∀ L h, (F L h).S₀ = D.pR
  bc : ∀ L h, ∃ d ∈ nonZeroDivisors A.Λ, ∀ x ∈ (F _ (reached_K D)).pts, x d ≠ 0 →
    x ∈ (F L h).pts ∧ ∀ᶠ m in NatHyperfilter, ((F _ (reached_K D)).π x m).IsBC ((F L h).π x m)
  up : ∀ L h, ∀ x ∈ (F _ (reached_K D)).pts, x ∈ (F L h).pts → ∀ᶠ m in NatHyperfilter, ((F _ (reached_K D)).π x m).IsBC ((F L h).π x m) →
    ∀ v (γ : Fin p → _), ((F _ (reached_K D)).π x m).IsSumAt B.ι v γ → ((F L h).π x m).IsSumAt B.ι v γ
  sum : ∃ s : Finset (Fin p), ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → ∀ x ∈ (F _ (reached_K D)).pts, ∃ v t f γ,
    IsSumLim B.ι D.K ((F _ (reached_K D)).π x) q v t f γ ∧ ∀ b, (∀ j ∈ cond b sᶜ s, HasLim (fun m => γ m j (t m)) (x (cond b (A.δ q) 1))) ∧
      ∀ i, HasLim (fun m => (∏ j ∈ cond b sᶜ s, (1 - C (γ m j (f m)) * X)).coeff i) (x ((cond b A.Hminus A.Hplus q).coeff i))

variable {A}
namespace Raw

def pts (L h) := {x ∈ (F L h).pts | L ≠ D.K → x ∈ (F _ (reached_K D)).pts ∧ ∀ᶠ m in NatHyperfilter, ((F _ (reached_K D)).π x m).IsBC ((F L h).π x m)}

def IsLimitHeckePolynomial (L) (h : Reached D L) (S : Set (Place p)) (Q : A.Λ[X]) : Prop :=
  ∀ x ∈ pts F L h, ∀ v, Place.ofSeq p v ∈ S → ∀ i, HasLim (fun m => (((F L h).π x m).H B.ι (v m)).coeff i) (x (Q.coeff i))

variable {F} (r : Raw A F)
include r

theorem bc' (L h) : ∃ d ∈ nonZeroDivisors A.Λ, ∀ x ∈ pts F _ (reached_K D), x d ≠ 0 →
    x ∈ pts F L h ∧ ∀ᶠ m in NatHyperfilter, ((F _ (reached_K D)).π x m).IsBC ((F L h).π x m) :=
  (r.bc L h).imp fun _ => And.imp_right fun k x a b => have k := k x a.1 b; ⟨⟨k.1, fun _ => ⟨a.1, k.2⟩⟩, k.2⟩

open Classical in
def fam (L) (h : Reached D L) : Z.Family B.toZ L A.Λ :=
  { F L h with
    pts := pts F L h
    countable := (F L h).countable.mono fun _ => And.left
    dense := fun a z => (r.bc' L h).elim fun d k => k.1.1 a <| (F _ (reached_K D)).dense _ fun x m => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]; exact fun n => z x (k.2 x ⟨m, absurd rfl⟩ n).1
    norm_lt := fun x k => (F L h).norm_lt x k.1
    consts := fun c => ((F L h).consts c).imp fun _ a x k => a x k.1
    residue := fun a => let ⟨c, b, a, u⟩ := (F L h).residue a; ⟨c, b, fun x k => a x k.1, u⟩
    field := fun x k => (F L h).field x k.1
    rank := fun x k => (F L h).rank x k.1
    unr := fun x k => (F L h).unr x k.1
    H := fun w => if w ∈ D.pR then if L = D.K then A.H w else epsilon (IsLimitHeckePolynomial F L h (w.prime D.K)) else (F L h).H w
    H_smul := fun w g hg => by
      simp only [D.isGoodModulus_basePlaces.stable.smul_mem_iff (h.le hg), r.H_smul w g (h.le hg), (F L h).H_smul w g hg,
        Place.prime_eq_of_mem (show g • w ∈ w.prime D.K from ⟨g, h.le hg, rfl⟩)]
    euler := fun x k v n => by rw [if_neg (r.level L h ▸ n)]; exact (F L h).euler x k.1 v n }

theorem H_eq : (r.fam _ (reached_K D)).H = A.H := funext fun w => by
  by_cases m : w ∈ D.pR
  exacts [(if_pos m).trans (if_pos rfl), (if_neg m).trans (r.H w m)]

theorem H_off (L h) {w} (n : w ∉ D.pR) : (r.fam L h).H w = (F L h).H w := if_neg n

theorem polarised {L h c} (k : (F L h).Polarised c) : (r.fam L h).Polarised c :=
  ⟨k.mu, k.conj_mem, k.sq, k.not_mem, k.eps_c, fun c a x m => k.forms c a x m.1, fun w a b =>
    let ⟨d, v, τ, δ, a, b, c, u, k⟩ := k.toral w a b; ⟨d, v, τ, δ, a, b, c, u, fun x m => k x m.1⟩⟩

variable [IsIso B]

theorem δ_pow {q : Marked p} (hw : q.w ∈ D.R) (hq : q.IsOver D.K) (b) : cond b (A.δ q) 1 ^ p ^ A.n = 1 := by
  cases b; exacts [one_pow _, r.laws.δ_pow q hw hq]

end Raw

theorem Clean.axis {F : ∀ L, Reached D L → Z.Family B.toZ L A.Λ} (cl : Clean A F) (l : Main.SliceFamilyLaws A) (ax : ∀ (q : Marked p) (hq : q.IsOver D.K), q.w ∈ D.R →
    (A.Hplus q * A.Hminus q).map (Ideal.Quotient.mk A.𝔓) = (A.V ⟨q.φ, hq.isFrob.1⟩).charpolyRev) (L : D.Layer) (h) (c : L.Clean A.n) (w) (hw : w ∈ D.R)
    (φ : D.GK) (f : w.IsFrob L.U φ) : ((F L.U h).H w).map (Ideal.Quotient.mk A.𝔓) = (A.V φ).charpolyRev := by
  obtain ⟨q, rfl, hq⟩ := (D.R_deep w hw).1.exists_marked D.K
  obtain ⟨k, P, Q, a, b, e⟩ := (cl L h c).2 q hq hw
  have d : Ideal.Quotient.mk A.𝔓 (A.δ q) = 1 := Ideal.Quotient.eq.2 (l.δ_axis q hw hq)
  let ψ : D.GK := ⟨q.φ, hq.isFrob.mem⟩
  have u : A.V ((ψ ^ (q.w.resDeg L.U / q.w.resDeg D.K))⁻¹ * φ) = 1 := by
    rw [show A.V = _ from D.V_map ..]; exact D.V_unram _ hq.moving.not_mem_pPlaces (hq.isFrob.of_le f L.le_K).1
  rw [← mul_inv_cancel_left (ψ ^ (q.w.resDeg L.U / q.w.resDeg D.K)) φ, map_mul A.V, u, mul_one, map_pow]
  refine RootsPow.eq_charpolyRev ?_
  rw [← ax q hq hw]
  simpa [e, Polynomial.map_comp, d] using (a.mul b ((Nat.div_ne_zero_iff_of_dvd (q.w.resDeg_dvd L.le_K)).2
    ⟨(q.w.resDeg_pos _).ne', (q.w.resDeg_pos _).ne'⟩) (l.Hplus_spec q hw hq).1 (l.Hminus_spec q hw hq).1).map (Ideal.Quotient.mk A.𝔓)

def Raw.katz {T : Z.Tower B.toZ D A.Λ} (r : Raw A T.fam) : Z.Tower B.toZ D A.Λ where
  fam := r.fam
  rank := T.rank
  level := T.level
  bc := r.bc'
  roots L h w n := by rw [r.H_off _ _ n, r.H_off _ _ n]; exact T.roots L h w n
  measures L h S a b t G S' T' f c d e := (T.measures L h S a b t G S' T' f c d e).imp fun _ k x m => k x m.1
  polarised L h a b := r.polarised (T.polarised L h a b)

def Raw.lin {D : Setting p} {A : R.Slice D.toR} {T : Tower D A.Λ} (r : Raw A T.fam) : Tower D A.Λ where
  fam := r.fam
  rank := T.rank
  level := T.level
  bc := r.bc'
  roots L h w n := by rw [r.H_off _ _ n, r.H_off _ _ n]; exact T.roots L h w n
  polarised L h a b := r.polarised (T.polarised L h a b)
  lims L h := (T.lims L h).imp fun _ => And.imp_right fun k x m => k x m.1
  interpolates L h S H S' f a b c d e := (T.interpolates L h S H S' f a b c d e).imp fun _ k x m => k x m.1
  generic L h f a := (T.generic L h f a).imp fun _ => And.imp_right fun k x m => k x m.1

end ArtinSoluble.L.Cut
