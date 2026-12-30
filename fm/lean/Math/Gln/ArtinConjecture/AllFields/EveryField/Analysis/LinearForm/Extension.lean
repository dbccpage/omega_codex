import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.FlatCompletion
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.TestVectorModule
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.RowSubmodules
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.HeckeAction
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.AdicCompleteness
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.FormExtension
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.Convolution
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.PadicIntegral
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.ContinuousForms
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.HeckeFunctionSmoothness
noncomputable section
open scoped Polynomial
namespace ArtinAllFields.EF.An
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N]

structure Piece (K : PField p) [FiniteDimensional ℚ_[p] K] (s : Bool) (𝒱 : Weight N) where
  (lo hi : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱))
  le : lo ≤ hi
  act_lo : ∀ x ∈ mon K N, ∀ f ∈ lo, Crit.act s 𝒱 x f ∈ lo
  act_hi : ∀ x ∈ mon K N, ∀ f ∈ hi, Crit.act s 𝒱 x f ∈ hi
  sat : ∀ f, p • f ∈ lo → f ∈ lo
  closed : ∀ M ∈ [lo, hi], ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ M) → f ∈ M
  bdd : ∃ c : ℕ, ∀ f (n : ℕ), p ^ n • f ∈ hi → p ^ c • f ∈ hi

namespace Piece
variable {s : Bool} {𝒱 : Weight N} (Q : Piece K s 𝒱)
def M : Type := Q.hi ⧸ Q.lo.comap Q.hi.subtype
instance : AddCommGroup Q.M := inferInstanceAs (AddCommGroup (_ ⧸ _))
instance : Module (NormalClosureIntegers K)[X] Q.M := inferInstanceAs (Module _ (Q.hi ⧸ Q.lo.comap Q.hi.subtype))
open Classical in
def ρ (x : GL (Fin N) K) : Module.End (NormalClosureIntegers K)[X] Q.M := if h : x ∈ mon K N then
  (Q.lo.comap Q.hi.subtype).mapQ (Q.lo.comap Q.hi.subtype) ((Crit.act s 𝒱 x).restrict (Q.act_hi x h)) fun f => Q.act_lo x h f.1 else 0

variable (K s 𝒱)
theorem exists_jet (m : ℕ) : ∃ Q : Piece K s 𝒱, Q.hi = ⊤ ∧ ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X ^ m : (NormalClosureIntegers K)[X]) • g := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  have inj : ∀ f : Crit K s 𝒱, (.X : (NormalClosureIntegers K)[X]) • f = 0 → f = 0 := fun f h => RatioSeries.eq_zero hp 1 0 0 fun n ω x _ hw _ => by
    have e : ((.X : (NormalClosureIntegers K)[X]) • f) ω = 0 := by rw [h]; rfl
    rw [Crit.smul_apply, Polynomial.aeval_X] at e
    refine (mul_eq_zero.1 e).resolve_left ?_
    rw [hw]
    exact Nat.cast_ne_zero.2 (by simp)
  have psmul : ∀ (a : ℕ) (f : Crit K s 𝒱) (ω : AffinoidPoint K N), (a • f) ω = (a : ℂ_[p]) * f ω := fun a f ω => by
    rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], Crit.smul_apply, map_natCast]
  have p0 : (p : ℂ_[p]) ≠ 0 := CritCl.p0
  have vanish : ∀ (f : Crit K s 𝒱) (ω : AffinoidPoint K N), ω.w = 0 → ((.X : (NormalClosureIntegers K)[X]) • f) ω = 0 := fun f ω hw => by
    rw [Crit.smul_apply, Polynomial.aeval_X, hw, zero_mul]
  have sat : ∀ (n : ℕ) (f g : Crit K s 𝒱), p • f = (.X ^ n : (NormalClosureIntegers K)[X]) • g → ∃ g', f = (.X ^ n : (NormalClosureIntegers K)[X]) • g' := by
    intro n
    induction n with
    | zero => exact fun f g _ => ⟨f, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro f g h
      rw [pow_succ', mul_smul] at h
      obtain ⟨f₁, rfl⟩ := (Crit.X_dvd_iff K s 𝒱 hp).2 fun ω hw => by
        have e : (p • f) ω = 0 := by rw [h]; exact vanish _ ω hw
        rw [psmul] at e
        exact (mul_eq_zero.1 e).resolve_left p0
      rw [smul_comm p] at h
      obtain ⟨g', rfl⟩ := ih f₁ g (sub_eq_zero.1 (inj _ (by rw [smul_sub, h, sub_self])))
      exact ⟨g', by rw [pow_succ', mul_smul]⟩
  have closed : ∀ (n : ℕ) (f : Crit K s 𝒱), (∀ e : ℕ, ∃ g a, f - p ^ e • g = (.X ^ n : (NormalClosureIntegers K)[X]) • a) →
      ∃ g', f = (.X ^ n : (NormalClosureIntegers K)[X]) • g' := by
    intro n
    induction n with
    | zero => exact fun f _ => ⟨f, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro f h
      have atZero : ∀ (e : ℕ) (g a : Crit K s 𝒱), f - p ^ e • g = (.X ^ (n + 1) : (NormalClosureIntegers K)[X]) • a →
          ∀ ω : AffinoidPoint K N, ω.w = 0 → f ω = (p : ℂ_[p]) ^ e * g ω := fun e g a he ω hw => by
        have z : (f - p ^ e • g) ω = 0 := by rw [he, pow_succ', mul_smul]; exact vanish _ ω hw
        rw [Crit.sub_apply, psmul, Nat.cast_pow, sub_eq_zero] at z
        exact z
      obtain ⟨f₁, rfl⟩ := (Crit.X_dvd_iff K s 𝒱 hp).2 fun ω hw => norm_le_zero_iff.1 <|
        ge_of_tendsto' CritCl.tend fun e => by
          obtain ⟨g, a, he⟩ := h e
          rw [atZero e g a he ω hw, norm_mul, norm_pow, CritCl.np]
          exact mul_le_of_le_one_right (by positivity) ((Crit.le_cl g ⊤).1 ω)
      obtain ⟨g', rfl⟩ := ih f₁ fun e => by
        obtain ⟨g, a, he⟩ := h e
        obtain ⟨g₁, rfl⟩ := (Crit.X_dvd_iff K s 𝒱 hp).2 fun ω hw => by
          have z := atZero e g a he ω hw
          rw [vanish f₁ ω hw] at z
          exact (mul_eq_zero.1 z.symm).resolve_left (pow_ne_zero e p0)
        refine ⟨g₁, a, sub_eq_zero.1 (inj _ ?_)⟩
        rw [smul_sub, smul_sub, smul_comm _ (p ^ e), he, pow_succ', mul_smul, sub_self]
      exact ⟨g', by rw [pow_succ', mul_smul]⟩
  let L : Submodule (NormalClosureIntegers K)[X] (Crit K s 𝒱) := LinearMap.range (LinearMap.lsmul (NormalClosureIntegers K)[X] (Crit K s 𝒱) (.X ^ m))
  have memL : ∀ f, f ∈ L ↔ ∃ g, f = (.X ^ m : (NormalClosureIntegers K)[X]) • g := fun f => exists_congr fun g => eq_comm
  refine ⟨{
    lo := L
    hi := ⊤
    le := le_top
    act_lo := fun x _ f hf => ?_
    act_hi := fun _ _ _ _ => Submodule.mem_top
    sat := fun f hf => ?_
    closed := fun M hM f hf => ?_
    bdd := ⟨0, fun _ _ _ => Submodule.mem_top⟩ }, rfl, memL⟩
  · obtain ⟨g, rfl⟩ := (memL f).1 hf
    exact (memL _).2 ⟨_, map_smul _ _ _⟩
  · obtain ⟨g, hg⟩ := (memL _).1 hf
    exact (memL f).2 (sat m f g hg)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    obtain rfl | rfl := hM
    · exact (memL f).2 (closed m f fun e => (hf e).imp fun g hg => (memL _).1 hg)
    · exact Submodule.mem_top
theorem exists_rows : ∃ Q : Piece K s 𝒱, (∀ f, f ∈ Q.hi ↔ ∃ r, f - Crit.ofRow s 𝒱 r ∈ Q.lo) ∧ ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  obtain ⟨lo, hi, le, act_lo, act_hi, sat, closed, bdd, h₁, h₂⟩ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubRows.rows_data K s 𝒱 hp
  exact ⟨⟨lo, hi, le, act_lo, act_hi, sat, closed, bdd⟩, h₁, h₂⟩
theorem exists_fil {S S'} (h : S ⊆ S') : ∃ Q : Piece K s 𝒱, Q.hi = Crit.fil s 𝒱 S' ∧ Q.lo = Crit.fil s 𝒱 S := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  refine ⟨{
    lo := Crit.fil s 𝒱 S
    hi := Crit.fil s 𝒱 S'
    le := Crit.fil_mono h
    act_lo := fun x hx f hf => Crit.act_mem_fil hp hx hf
    act_hi := fun x hx f hf => Crit.act_mem_fil hp hx hf
    sat := fun f hf => Crit.fil_sat hf
    closed := fun M hM f hf => ?_
    bdd := ⟨0, fun f n hn => ?_⟩ }, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    obtain rfl | rfl := hM <;> exact Crit.fil_closed hf
  · rw [pow_zero, one_smul]
    induction n generalizing f with
    | zero => rwa [pow_zero, one_smul] at hn
    | succ n ih => exact Crit.fil_sat (ih _ (by rwa [pow_succ, mul_smul] at hn))
end Piece

variable (P : Par N)

theorem Piece.isSub (Q : Piece K P.s P.𝒱) : P.IsSub Q.ρ := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  have pp : p.Prime := Fact.out
  have ctf : ∀ (n : ℕ) (f : Crit K P.s P.𝒱), n ≠ 0 → n • f = 0 → f = 0 := by
    intro n f hn h
    refine Crit.ext fun ω => ?_
    have h1 := congrArg (fun g : Crit K P.s P.𝒱 => g ω) h
    rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], Crit.smul_apply, Crit.zero_apply, map_natCast, mul_eq_zero] at h1
    rw [Crit.zero_apply]
    exact h1.resolve_left (Nat.cast_ne_zero.2 hn)
  have ptf : ∀ f : Crit K P.s P.𝒱, p • f = 0 → f = 0 := fun f => ctf p f pp.ne_zero
  have ptfR : ∀ f : Crit K P.s P.𝒱, (p : (NormalClosureIntegers K)[X]) • f = 0 → f = 0 := fun f h =>
    ptf f (by rwa [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X]])
  have clo : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ Q.lo) → f ∈ Q.lo := Q.closed Q.lo (by simp)
  have chi : ∀ f, (∀ e : ℕ, ∃ g, f - p ^ e • g ∈ Q.hi) → f ∈ Q.hi := Q.closed Q.hi (by simp)
  have satp : ∀ (k : ℕ) (v : Crit K P.s P.𝒱), p ^ k • v ∈ Q.lo → v ∈ Q.lo := by
    intro k
    induction k with
    | zero => intro v h; simpa using h
    | succ k ih => intro v h; rw [pow_succ, mul_smul] at h; exact Q.sat v (ih _ h)
  have mtf : IsAddTorsionFree Q.M := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.isAddTorsionFree_subquotient pp Q.lo Q.hi Q.sat clo
  have mc : IsAdicComplete (Ideal.span {(p : (NormalClosureIntegers K)[X])}) Q.M :=
    ArtinAllFieldsProofs.CompleteSubmoduleRetraction.CompleteQuotients.quot_complete p ptf Q.lo Q.hi clo chi
  have mtfR : ∀ v : Q.M, (p : (NormalClosureIntegers K)[X]) • v = 0 → v = 0 := fun v h =>
    nsmul_right_injective pp.ne_zero (show p • v = p • (0 : Q.M) by rw [← Nat.cast_smul_eq_nsmul (NormalClosureIntegers K)[X], h, smul_zero])
  have ρmk : ∀ x (hx : x ∈ mon K N) (f : Q.hi),
      Q.ρ x (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨Crit.act _ _ x f, Q.act_hi x hx f f.2⟩ := by
    intro x hx f
    rw [show Q.ρ x = _ from dif_pos hx]
    rfl
  have om1 : ∀ ω : AffinoidPoint K N, ω.mul 1 = ω := fun ω => by
    refine AffinoidPoint.ext (AffinoidPoint.mul_w _ _) ?_
    rw [AffinoidPoint.mul_y _ (one_mem _)]
    funext σ
    simp [mats]
  have act_one : Crit.act P.s P.𝒱 (1 : GL (Fin N) K) = 1 := LinearMap.ext fun f => Crit.ext fun ω => by
    rw [Crit.act_apply hp (one_mem _), om1, Module.End.one_apply]
  refine ⟨ArtinAllFieldsProofs.CompleteSubmoduleRetraction.CompleteQuotients.end_complete _ mtfR, ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.isAddTorsionFree_moduleEnd, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun m => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (Q.lo.comap Q.hi.subtype) m
    refine (ρmk _ (one_mem _) f).trans ?_
    show _ = (Submodule.Quotient.mk f : Q.hi ⧸ Q.lo.comap Q.hi.subtype)
    congr 1
    apply Subtype.ext
    simp only [act_one, Module.End.one_apply]
  · intro x hx y hy
    refine LinearMap.ext fun m => ?_
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (Q.lo.comap Q.hi.subtype) m
    refine (ρmk _ (mul_mem hx hy) f).trans (Eq.trans ?_ ((congrArg (Q.ρ y) (ρmk _ hx f)).trans (ρmk _ hy _)).symm)
    congr 1
    apply Subtype.ext
    refine Crit.ext fun ω => ?_
    simp only
    rw [Crit.act_apply hp (mul_mem hx hy), Crit.act_apply hp hy, Crit.act_apply hp hx, AffinoidPoint.mul_mul ω hx hy]
  · obtain ⟨c, hc⟩ := Q.bdd
    refine ⟨c, fun d e hd hn => ?_⟩
    let T : Module.End (NormalClosureIntegers K)[X] (Crit K P.s P.𝒱) := d.sum fun x q => q • Crit.act P.s P.𝒱 x
    have Tsum : ∀ f, T f = ∑ x ∈ d.support, d x • Crit.act P.s P.𝒱 x f := fun f => by
      simp only [T, Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    let ev : AffinoidPoint K N → Crit K P.s P.𝒱 →+ ℂ_[p] := fun ω =>
      { toFun := fun g => g ω, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have Tval : ∀ f ω, T f ω = d.sum fun x q => q.aeval ω.w * f (ω.mul x) := fun f ω => by
      have e1 : T f ω = ev ω (T f) := rfl
      rw [e1, Tsum, map_sum, Finsupp.sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      change (d x • Crit.act P.s P.𝒱 x f) ω = _
      rw [Crit.smul_apply, Crit.act_apply hp (hd x hx)]
    have hdiv : ∀ f, ∃ g, T f = (p : (NormalClosureIntegers K)[X]) ^ (e + c) • g := fun f => by
      obtain ⟨g, hg⟩ := Crit.pow_dvd_iff.2 fun ω => (Tval f ω).symm ▸ hn f ω
      exact ⟨g, by rw [ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.cast_pow_smul]; exact hg⟩
    obtain ⟨U, hU⟩ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.exists_div ptfR (e + c) T hdiv
    have hT : ∀ M ∈ [Q.lo, Q.hi], ∀ f ∈ M, T f ∈ M := by
      intro M hM f hf
      rw [Tsum]
      refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact Q.act_lo x (hd x hx) f hf
      · exact Q.act_hi x (hd x hx) f hf
    let W : Module.End (NormalClosureIntegers K)[X] (Crit K P.s P.𝒱) := (p : (NormalClosureIntegers K)[X]) ^ c • U
    have hW : ∀ f, W f = p ^ c • U f := fun f => by
      rw [LinearMap.smul_apply, ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.cast_pow_smul]
    have hUn : ∀ f, T f = p ^ (e + c) • U f := fun f => by
      rw [hU, ArtinAllFieldsProofs.CompleteSubmoduleRetraction.TorsionFreeQuotients.cast_pow_smul]
    have hW_hi : ∀ f ∈ Q.hi, W f ∈ Q.hi := fun f hf => by
      rw [hW]
      exact hc (U f) (e + c) (hUn f ▸ hT Q.hi (by simp) f hf)
    have hW_lo : ∀ f ∈ Q.lo, W f ∈ Q.lo := fun f hf => by
      rw [hW]
      exact Submodule.smul_of_tower_mem _ _ (satp (e + c) _ (hUn f ▸ hT Q.lo (by simp) f hf))
    let T' : Module.End (NormalClosureIntegers K)[X] Q.M := (Q.lo.comap Q.hi.subtype).mapQ (Q.lo.comap Q.hi.subtype) (W.restrict hW_hi)
      fun f hf => Submodule.mem_comap.2 (hW_lo _ (Submodule.mem_comap.1 hf))
    refine ⟨T', LinearMap.ext fun m => ?_⟩
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (Q.lo.comap Q.hi.subtype) m
    classical
    let L := Q.lo.comap Q.hi.subtype
    let A : GL (Fin N) K → Module.End (NormalClosureIntegers K)[X] Q.hi := fun x =>
      if h : x ∈ mon K N then (Crit.act P.s P.𝒱 x).restrict (Q.act_hi x h) else 0
    have Aval : ∀ x ∈ mon K N, ∀ g : Q.hi, (A x g : Crit K P.s P.𝒱) = Crit.act P.s P.𝒱 x g := by
      intro x hx g
      simp only [A, dif_pos hx]
      rfl
    have ρA : ∀ x ∈ mon K N, ∀ g : Q.hi,
        Q.ρ x (Submodule.Quotient.mk g) = (Submodule.Quotient.mk (A x g) : Q.hi ⧸ L) := fun x hx g =>
      (ρmk x hx g).trans (congrArg Submodule.Quotient.mk (Subtype.ext (Aval x hx g).symm))
    have hTf : T f ∈ Q.hi := hT Q.hi (by simp) f f.2
    have s1' : ∀ m : Q.M, (d.sum fun x q => q • Q.ρ x) m = ∑ x ∈ d.support, d x • Q.ρ x m := by
      intro m
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    have s1 := s1' (Submodule.Quotient.mk f)
    have s2 : ∑ x ∈ d.support, d x • Q.ρ x (Submodule.Quotient.mk f) =
        ∑ x ∈ d.support, d x • (Submodule.Quotient.mk (A x f) : Q.hi ⧸ L) :=
      Finset.sum_congr rfl fun x hx => congrArg (d x • ·) (ρA x (hd x hx) f)
    have s3 : ∑ x ∈ d.support, d x • (Submodule.Quotient.mk (A x f) : Q.hi ⧸ L) =
        Submodule.Quotient.mk ⟨T f, hTf⟩ := by
      have e1 : (⟨T f, hTf⟩ : Q.hi) = ∑ x ∈ d.support, d x • A x f := by
        apply Subtype.ext
        show T f = _
        rw [Submodule.coe_sum, Tsum]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Submodule.coe_smul, Aval x (hd x hx)]
      rw [e1]
      exact ((map_sum L.mkQ (fun x => d x • A x f) d.support).trans
        (Finset.sum_congr rfl fun x _ => map_smul L.mkQ (d x) (A x f))).symm
    have r1' : ∀ m : Q.M, ((p : Module.End (NormalClosureIntegers K)[X] Q.M) ^ e * T') m = p ^ e • T' m := by
      intro m
      rw [← Nat.cast_pow, Module.End.mul_apply, Module.End.natCast_apply]
    have r1 := r1' (Submodule.Quotient.mk f)
    have r2 : T' (Submodule.Quotient.mk f) = (Submodule.Quotient.mk (W.restrict hW_hi f) : Q.hi ⧸ L) := rfl
    have r3 : p ^ e • (Submodule.Quotient.mk (W.restrict hW_hi f) : Q.hi ⧸ L) = Submodule.Quotient.mk ⟨T f, hTf⟩ := by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_smul_of_tower, LinearMap.coe_restrict_apply]
      rw [hW, smul_smul, ← pow_add, hUn]
    exact (s1.trans (s2.trans s3)).trans (r1.trans ((congrArg (p ^ e • ·) r2).trans r3)).symm

variable {P} (F : Model 𝔈 K) {G B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Vec.Site K E)
  [Ring B] [Algebra (NormalClosureIntegers K)[X] B] {ρ : GL (Fin N) K → B}

namespace Par.IsSub
variable (h : P.IsSub ρ)
include h
theorem isHecke_heckeFunction₂ {y} (hy : y ∈ mon K N) : IsHecke (P.J K) (P.hk ρ 1) (P.hk ρ y) := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubHecke.isHecke_heckeFunction h hy
theorem isHecke_central₂ (z) : IsHecke (P.J K) (P.hk ρ 1) (P.ctr ρ z) := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubHecke.isHecke_central h z
theorem exists_saturated_submodule_isTest : ∃ M : Submodule (NormalClosureIntegers K)[X] (G → Pole p (F.Idx N) → B), (∀ t, t ∈ M ↔ IsTest F P ρ S t) ∧ ∀ t, p • t ∈ M → t ∈ M := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.exists_saturated_testVector_submodule h
theorem test_conv {H t} (hH : IsHecke (P.J K) (P.hk ρ 1) H) (ht : IsTest F P ρ S t) : IsTest F P ρ S (conv F (integersToAlgebraHom K B) S.π (P.J K) H t) := by
  have hσH := h.isHecke_heckeFunction₂ (Submonoid.one_mem (mon K N))
  have hσ1 : P.hk ρ 1 1 = 1 := by
    have hc : cycPow (K := K) P.k ((1 : GL (Fin N) K).val.det) = 1 := by
      rw [Units.val_one, Matrix.det_one]
      have h1 : ArtinAllFields.EF.Op.cyc ((1 : K) ^ P.k) = 1 := by
        rw [one_zpow]
        show Function.invFun (fun z : ℤ_[p] => (z : ℚ_[p]))
          (Algebra.norm ℚ_[p] (1 : K) / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] (1 : K)).valuation) = 1
        rw [map_one, Padic.valuation_one, zpow_zero, div_one]
        exact Function.leftInverse_invFun (f := fun z : ℤ_[p] => (z : ℚ_[p])) (fun a b hab => Subtype.ext hab) 1
      show Vec.toUnramifiedQuadraticIntegers (ArtinAllFields.EF.Op.cyc ((1 : K) ^ P.k)) = 1
      rw [h1, map_one]
    unfold Par.hk
    rw [if_pos ⟨1, (iwahoriSubgroup₈ K N).one_mem, 1, (iwahoriSubgroup₈ K N).one_mem, by simp⟩, map_one, h.one, mul_one, hc, map_one]
  have hσ : ∀ a ∈ P.J K, ∀ b ∈ P.J K, P.hk ρ 1 (a * b) = P.hk ρ 1 b * P.hk ρ 1 a := fun a ha b hb => by
    have := hσH.act a ha b hb 1
    rwa [mul_one, hσ1, mul_one] at this
  have hori : ∀ o : Bool, Continuous (idOrInverseTranspose (N := N) (R := K) o) := by
    intro o
    cases o
    · refine Units.continuous_iff.2 ⟨?_, ?_⟩
      · exact (Units.continuous_val.comp continuous_inv).matrix_transpose
      · exact Units.continuous_val.matrix_transpose
    · exact continuous_id
  have hJ : IsOpen ((P.J K : Subgroup (GL (Fin N) K)) : Set (GL (Fin N) K)) := isOpen_iwahori₇.preimage (hori P.o)
  have main := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv.conv_main F (integersToAlgebraHom K B) S.π h.complete (fun z x => Algebra.commutes _ x)
    (map_mul S.π) hJ hσ1 hσ hH ht.toIsVec
  refine { toIsVec := main.1, cts := fun e => ?_ }
  obtain ⟨U, hU⟩ := ht.cts e
  exact ⟨U, fun u hu c α => main.2 e u (fun c α => hU u hu c α) c α⟩
theorem test_meas {ℓ : E.𝔸 (Z2 p) →ₗ[Z2 p] Z2 p} (hℓ : IsCts ℓ) :
    IsTest F P ρ S fun c α => padicIntegral p (fun U => integersToAlgebraHom K B (ℓ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * EF.Op.meas F P.s S (Z2 p) α U))) (P.hk ρ 1) := by
  classical
  set σ := P.hk ρ 1 with hσ
  let μ := EF.Op.meas (N := N) F P.s S (Z2 p)
  have hM : EF.Op.IsMeas F P.s S (Z2 p) μ := EF.Op.isMeas F P.s N S (Z2 p)
  let m (c : G) (α : Pole p (F.Idx N)) (U : Set (GL (Fin N) K)) : B :=
    integersToAlgebraHom K B (ℓ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * μ α U))
  let t : G → Pole p (F.Idx N) → B := fun c α => padicIntegral p (m c α) σ
  change IsTest F P ρ S t
  have hm (c : G) (α : Pole p (F.Idx N)) : ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.IsAdd (m c α) := fun U U' hU hU' hV hV' hd => by
    simp only [m]
    rw [hM.dist α U U' ⟨hU, hU', Set.subset_univ _⟩ ⟨hV, hV', Set.subset_univ _⟩ hd, mul_add, map_add, map_add]
  have hpre : IsPrecomplete (Ideal.span {((p : ℕ) : (NormalClosureIntegers K)[X])}) B := h.complete.toIsPrecomplete
  have happ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.exists_isCc_approx_heckeFunction (P := P) (ρ := ρ) h
  have key (e : ℕ) (g : GL (Fin N) K → B) (hg : IsCc g) (hgf : ∀ x, (p : B) ^ e ∣ σ x - g x) (c : G)
      (α : Pole p (F.Idx N)) : (p : B) ^ e ∣ t c α - ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.S (m c α) g :=
    ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.pow_dvd_padicIntegral_sub p hpre (hm c α) happ e g hg hgf
  have jdvd {e : ℕ} {z : Z2 p} (hz : z ∈ IsLocalRing.maximalIdeal (Z2 p) ^ e) : (p : B) ^ e ∣ integersToAlgebraHom K B z := by
    have := map_dvd (integersToAlgebraHom K B) (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.Z2_dvd hz)
    rwa [map_pow, map_natCast] at this
  have hR (g : GL (Fin N) K → B) (hg : IsCc g) : ∀ r, r ≠ 0 → r ∈ Set.range g →
      r ∈ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0) := fun r hr hr' =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hr', hr⟩
  have fib (g : GL (Fin N) K → B) (hg : IsCc g) :
      ∀ r ∈ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0),
        IsCompact (g ⁻¹' {r}) ∧ IsOpen (g ⁻¹' {r}) := fun r hr =>
    ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_fiber hg (Finset.mem_filter.1 hr).2
  have tnull (c : G) (e : ℕ) : ∀ᶠ α in cofinite, (p : B) ^ e ∣ t c α := by
    obtain ⟨g, hg, hgf⟩ := happ e
    obtain ⟨k, j, hkj⟩ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.exists_nbd_map_mem_maximalIdeal_pow hℓ e
    have ev : ∀ r ∈ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0),
        ∀ᶠ α in cofinite, μ α (g ⁻¹' {r}) ∈ EF.Op.Weak.weakNeighbourhood (E.I (Z2 p)) (E.T (Z2 p)) k j := fun r _ => by
      obtain ⟨c0, hc0⟩ := hM.null (g ⁻¹' {r})
      exact ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.eventually_cofinite_mem_nbd_of_null hc0 k j
    refine ((Filter.eventually_all_finset _).2 ev).mono fun α hα => ?_
    have h1 := key e g hg hgf c α
    rw [ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.S_eq_finset (hm c α) _ (hR g hg)] at h1
    have h2 : (p : B) ^ e ∣ ∑ r ∈ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0),
        m c α (g ⁻¹' {r}) * r := Finset.dvd_sum fun r hr => Dvd.dvd.mul_right
      (jdvd (hkj _ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.alg_mul_mem (Iwasawa.of (Z2 p) c) (hα r hr)))) _
    have := h1.add h2
    rwa [sub_add_cancel] at this
  refine ⟨⟨tnull, ?_⟩, ?_⟩
  · intro x hx y hy c β
    have hH := (h.isHecke_heckeFunction₂ (mon K N).one_mem).act
    apply sub_eq_zero.1
    refine ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.eq_zero_of_dvd (A := (NormalClosureIntegers K)[X]) p h.complete.toIsHausdorff fun e => ?_
    obtain ⟨g, hg, hgf⟩ := happ e
    obtain ⟨k, j, hkj⟩ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.exists_nbd_map_mem_maximalIdeal_pow hℓ e
    set R := (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0) with hRdef
    set c' : G := c * S.π (x * y).det⁻¹ with hc'
    set M : Pole p (F.Idx N) → Z2 p := fun α => 𝔈.mat (F.mulMat x⁻¹.1 y⁻¹.1) α β with hMdef
    let A (r : B) : Set (GL (Fin N) K) := g ⁻¹' {r}
    let V (r : B) : Set (GL (Fin N) K) := (x⁻¹ * · * y⁻¹) ⁻¹' A r
    let Y (r : B) : E.𝔸 (Z2 p) := (E.univ (Z2 p) (S.π (x⁻¹ * y⁻¹).det)⁻¹ : E.𝔸 (Z2 p)) * μ β (V r)
    have hsum : ∀ r ∈ R, ∀ᶠ s in atTop, (p : B) ^ e ∣ integersToAlgebraHom K B (ℓ ((E.univ (Z2 p) c' : E.𝔸 (Z2 p)) *
        (Y r - ∑ α ∈ s, algebraMap (Z2 p) (Z2 p) (M α) • μ α (A r)))) := fun r _ => by
      obtain ⟨c0, hc0⟩ := hM.act x⁻¹ y⁻¹ (A r)
      exact (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.eventually_sub_sum_mem_nbd_of_sums (hc0 β) k j).mono fun s hs =>
        jdvd (hkj _ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.alg_mul_mem (Iwasawa.of (Z2 p) c') hs))
    have hps := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.psum_spec (A := (NormalClosureIntegers K)[X]) p hpre (fun α => integersToAlgebraHom K B (M α) * t c' α)
      (fun e' => (tnull c' e').mono fun α hα => ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.natCast_pow_dvd_mul_left _ hα) e
    obtain ⟨s, hs1, hs2⟩ := (((Filter.eventually_all_finset R).2 hsum).and hps).exists
    let a (r : B) : Z2 p := ℓ ((E.univ (Z2 p) c' : E.𝔸 (Z2 p)) * ∑ α ∈ s, algebraMap (Z2 p) (Z2 p) (M α) • μ α (A r))
    have E1 : (p : B) ^ e ∣ σ y * mv F (integersToAlgebraHom K B) S.π t x y c β * σ x - σ y * (∑ α ∈ s, integersToAlgebraHom K B (M α) * t c' α) * σ x := by
      rw [← sub_mul, ← mul_sub]
      exact Dvd.dvd.mul_right (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.natCast_pow_dvd_mul_left _ hs2) _
    have E2 : (p : B) ^ e ∣ σ y * (∑ α ∈ s, integersToAlgebraHom K B (M α) * t c' α) * σ x -
        σ y * (∑ α ∈ s, integersToAlgebraHom K B (M α) * ∑ r ∈ R, m c' α (A r) * r) * σ x := by
      rw [← sub_mul, ← mul_sub, ← Finset.sum_sub_distrib]
      refine Dvd.dvd.mul_right (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.natCast_pow_dvd_mul_left _ (Finset.dvd_sum fun α _ => ?_)) _
      rw [← mul_sub]
      refine ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.natCast_pow_dvd_mul_left _ ?_
      have := key e g hg hgf c' α
      rwa [ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.S_eq_finset (hm c' α) _ (hR g hg)] at this
    have central (z w : Z2 p) (r : B) : σ y * (integersToAlgebraHom K B z * (integersToAlgebraHom K B w * r)) * σ x = integersToAlgebraHom K B z * integersToAlgebraHom K B w * (σ y * r * σ x) := by
      rw [← mul_assoc (integersToAlgebraHom K B z), ← map_mul, ← mul_assoc (σ y), ← ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.jz_mul_comm, map_mul]
      simp only [mul_assoc]
    have ha (r : B) : integersToAlgebraHom K B (a r) = ∑ α ∈ s, integersToAlgebraHom K B (M α) * m c' α (A r) := by
      simp only [a, m, Finset.mul_sum, map_sum, Algebra.algebraMap_self, RingHom.id_apply, mul_smul_comm, map_smul,
        smul_eq_mul, map_mul]
    have E3 : σ y * (∑ α ∈ s, integersToAlgebraHom K B (M α) * ∑ r ∈ R, m c' α (A r) * r) * σ x =
        ∑ r ∈ R, integersToAlgebraHom K B (a r) * (σ y * r * σ x) := by
      simp only [ha, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun α _ =>
        central (M α) (ℓ ((E.univ (Z2 p) c' : E.𝔸 (Z2 p)) * μ α (A r))) r
    have hdet : (x⁻¹ * y⁻¹).det = ((x * y).det)⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_inv, mul_inv]
    have hcc : c' * (S.π (x⁻¹ * y⁻¹).det)⁻¹ = c := by rw [hdet, hc', mul_inv_cancel_right]
    have hY (r : B) : (E.univ (Z2 p) c : E.𝔸 (Z2 p)) * μ β (V r) = (E.univ (Z2 p) c' : E.𝔸 (Z2 p)) * Y r := by
      simp only [Y]
      rw [← mul_assoc, ← Units.val_mul, ← map_mul, hcc]
    have E4 : (p : B) ^ e ∣ ∑ r ∈ R, integersToAlgebraHom K B (a r) * (σ y * r * σ x) - ∑ r ∈ R, m c β (V r) * (σ y * r * σ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r hr => ?_
      rw [← sub_mul]
      refine Dvd.dvd.mul_right ?_ _
      have : a r - ℓ ((E.univ (Z2 p) c : E.𝔸 (Z2 p)) * μ β (V r)) =
          -ℓ ((E.univ (Z2 p) c' : E.𝔸 (Z2 p)) * (Y r - ∑ α ∈ s, algebraMap (Z2 p) (Z2 p) (M α) • μ α (A r))) := by
        rw [hY, mul_sub, map_sub, neg_sub]
      simp only [m]
      rw [← map_sub, this, map_neg]
      exact (dvd_neg).2 (hs1 r hr)
    let φ : GL (Fin N) K ≃ₜ GL (Fin N) K := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight y⁻¹)
    have hVφ (r : B) : V r = φ ⁻¹' A r := rfl
    have hV : ∀ r ∈ R, IsCompact (V r) ∧ IsOpen (V r) := fun r hr => by
      rw [hVφ]
      exact ⟨φ.isCompact_preimage.2 (fib g hg r hr).1, (fib g hg r hr).2.preimage φ.continuous⟩
    have hd : (R : Set B).PairwiseDisjoint V := fun r _ r' _ hrr' =>
      Set.disjoint_left.2 fun z h1 h2 => hrr' ((show g (x⁻¹ * z * y⁻¹) = r from h1).symm.trans h2)
    have hpart : ∀ z, (p : B) ^ e ∣ σ z - ∑ r ∈ R, (V r).indicator (fun _ => σ y * r * σ x) z := by
      intro z
      have hz : z = x * (x⁻¹ * z * y⁻¹) * y := by group
      have hsum' : ∑ r ∈ R, (V r).indicator (fun _ => σ y * r * σ x) z = σ y * g (x⁻¹ * z * y⁻¹) * σ x := by
        rw [Finset.sum_eq_single (g (x⁻¹ * z * y⁻¹))]
        · exact Set.indicator_of_mem (show z ∈ V (g (x⁻¹ * z * y⁻¹)) from rfl) _
        · intro r _ hr
          exact Set.indicator_of_notMem (fun hz' => hr (show g (x⁻¹ * z * y⁻¹) = r from hz').symm) (fun _ => σ y * r * σ x)
        · intro hnot
          have h0 : g (x⁻¹ * z * y⁻¹) = 0 := by
            by_contra k0
            exact hnot (hR g hg _ k0 ⟨_, rfl⟩)
          rw [Set.indicator_of_mem (show z ∈ V (g (x⁻¹ * z * y⁻¹)) from rfl), h0, mul_zero, zero_mul]
      rw [hsum']
      rw [show σ z = σ (x * (x⁻¹ * z * y⁻¹) * y) from congrArg σ hz,
        show σ (x * (x⁻¹ * z * y⁻¹) * y) = σ y * σ (x⁻¹ * z * y⁻¹) * σ x from hH x hx y hy _, ← sub_mul, ← mul_sub]
      exact Dvd.dvd.mul_right (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.natCast_pow_dvd_mul_left _ (hgf _)) _
    have E5 : (p : B) ^ e ∣ ∑ r ∈ R, m c β (V r) * (σ y * r * σ x) - t c β := by
      rw [← neg_sub]
      exact (dvd_neg).2 (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.pow_dvd_padicIntegral_sub_sum_of_partition p hpre (hm c β) happ R V (fun r => σ y * r * σ x) hV hd e hpart)
    refine ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.dvd_sub_trans E1 (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.dvd_sub_trans E2 ?_)
    rw [E3]
    exact ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.dvd_sub_trans E4 E5
  · intro e
    obtain ⟨g, hg, hgf⟩ := happ e
    obtain ⟨k, j, hkj⟩ := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.exists_nbd_map_mem_maximalIdeal_pow hℓ e
    set R := (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.cc_finite_range hg).toFinset.filter (· ≠ 0) with hRdef
    have ev : ∀ᶠ α in cofinite, ∀ r ∈ R, μ α (g ⁻¹' {r}) ∈ EF.Op.Weak.weakNeighbourhood (E.I (Z2 p)) (E.T (Z2 p)) k j :=
      (Filter.eventually_all_finset _).2 fun r _ => by
        obtain ⟨c0, hc0⟩ := hM.null (g ⁻¹' {r})
        exact ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.eventually_cofinite_mem_nbd_of_null hc0 k j
    set A := (Filter.eventually_cofinite.1 ev).toFinset with hAdef
    have hUx : ∀ (α : Pole p (F.Idx N)) (r : B), ∃ U : OpenSubgroup G, ∀ a ∈ Iwasawa.augIdeal (Z2 p) (U : Set G),
        ℓ (algebraMap _ (E.𝔸 (Z2 p)) a * μ α (g ⁻¹' {r})) ∈ IsLocalRing.maximalIdeal (Z2 p) ^ e :=
      fun α r => (hℓ e).2 _
    choose Uf hUf using hUx
    refine ⟨(A ×ˢ R).inf fun ar => Uf ar.1 ar.2, fun u hu c α => ?_⟩
    have h1 := key e g hg hgf (c * u) α
    have h2 := key e g hg hgf c α
    rw [ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.S_eq_finset (hm _ α) _ (hR g hg)] at h1 h2
    have h3 : (p : B) ^ e ∣ ∑ r ∈ R, m (c * u) α (g ⁻¹' {r}) * r - ∑ r ∈ R, m c α (g ⁻¹' {r}) * r := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r hr => ?_
      rw [← sub_mul]
      refine Dvd.dvd.mul_right ?_ _
      simp only [m]
      rw [← map_sub, ← map_sub, ← sub_mul]
      have hsub : ((E.univ (Z2 p) (c * u) : E.𝔸 (Z2 p)) - E.univ (Z2 p) c) =
          algebraMap (Iwasawa (Z2 p) G) (E.𝔸 (Z2 p)) (Iwasawa.of (Z2 p) c * (Iwasawa.of (Z2 p) u - 1)) := by
        rw [ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.univ_eq, ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.univ_eq, map_mul (Iwasawa.of (Z2 p)), mul_sub, mul_one,
          map_sub]
      rw [hsub]
      refine jdvd ?_
      by_cases hα : α ∈ A
      · exact hUf α r _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u,
          (show u ∈ Uf α r from (Finset.inf_le (s := A ×ˢ R) (f := fun ar => Uf ar.1 ar.2) (b := (α, r))
            (Finset.mem_product.2 ⟨hα, hr⟩)) hu), rfl⟩))
      · have hin : ∀ r ∈ R, μ α (g ⁻¹' {r}) ∈ EF.Op.Weak.weakNeighbourhood (E.I (Z2 p)) (E.T (Z2 p)) k j := by
          by_contra hn
          exact hα ((Set.Finite.mem_toFinset _).2 hn)
        exact hkj _ (ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubMeas.alg_mul_mem _ (hin r hr))
    have := (h1.sub h2).add h3
    convert this using 1
    abel

end Par.IsSub

theorem extend_form {V W : Type} [AddCommGroup V] [Module (NormalClosureIntegers K)[X] V] [AddCommGroup W] [Module (NormalClosureIntegers K)[X] W] [IsAddTorsionFree W]
    [IsAdicComplete (Ideal.span {(p : (NormalClosureIntegers K)[X])}) W] {m : ℕ} (hV : ∀ v : V, (.X ^ (m + 1) : (NormalClosureIntegers K)[X]) • v = 0)
    (flat : ∀ a : W, (.X ^ m : (NormalClosureIntegers K)[X]) • a = 0 ↔ ∃ b, a = (.X : (NormalClosureIntegers K)[X]) • b)
    {M : Submodule (NormalClosureIntegers K)[X] V} (sat : ∀ v, p • v ∈ M → v ∈ M) (Z : M →ₗ[(NormalClosureIntegers K)[X]] W) : ∃ Z' : V →ₗ[(NormalClosureIntegers K)[X]] W, ∀ t : M, Z' t = Z t := by
  let _ : Module (NormalClosureIntegers K) V := Module.compHom V (Polynomial.C : NormalClosureIntegers K →+* (NormalClosureIntegers K)[X])
  let _ : Module (NormalClosureIntegers K) W := Module.compHom W (Polynomial.C : NormalClosureIntegers K →+* (NormalClosureIntegers K)[X])
  have : IsScalarTower (NormalClosureIntegers K) (NormalClosureIntegers K)[X] V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower (NormalClosureIntegers K) (NormalClosureIntegers K)[X] W := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsAdicComplete (Ideal.span {Polynomial.C ((p : ℕ) : NormalClosureIntegers K)}) W := by
    rw [map_natCast]; infer_instance
  have := ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubExtForm.complete_restrict (W := W) ((p : ℕ) : NormalClosureIntegers K)
  refine ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubExtForm.exists_extend ((p : ℕ) : NormalClosureIntegers K) (fun w h => ?_) hV flat (fun v h => ?_) Z
  · rw [Nat.cast_smul_eq_nsmul] at h
    exact (nsmul_eq_zero_iff_right (Fact.out : p.Prime).ne_zero).1 h
  · rw [Nat.cast_smul_eq_nsmul] at h
    exact sat v h

theorem exists_retraction {Λ W : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [AddCommGroup W] [Module Λ W] [Module.Flat Λ W] {w : W} (h : w ∉ IsLocalRing.maximalIdeal Λ • (⊤ : Submodule Λ W)) : ∃ r : W →ₗ[Λ] Λ, r w = 1 :=
  flat_retraction h

end ArtinAllFields.EF.An
