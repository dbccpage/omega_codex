import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodesFromLengthsReveal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.ScalarAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.LargeField

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open RamanujanBound QuaternionForms GaussianFoundations GaussianFoundations.Laurent _root_.FormsAsCovers.Summit.Far.Line Subquotient₃ Diagonal Diagonal.Seeds
open Grand.Limit (Divisors)
open Grand.Variety hiding Term
open MulOpposite (op)
open Lattices (entry entry_apply)

theorem commute_fixed {F : Type} [OpField F] {y : F} (fix : ∀ g : 𝔖, g • y = y) (a) : Commute a y := Apart.commute (.of_fixed fix) |>.symm

variable {P P' K Ψ α : Type} [Divisors P] [Divisors P'] {d d' n : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex} {S : Pairing X'}
  {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Fintype α] [DecidableEq α]
  {list : Option α → Terms X X'} {g : Deg H} {U : P' → ℝ} {t : ℝ} {ι : Type} [Fintype ι] {π : Lined ι X X'} {Λ₀ Λ Λ' : Degrees K Ψ} {δ : π.link.Lowering S Λ₀} (s : Script list δ n (t • g) U)
  {fl : Subquotient₃.Flow X Λ t} (k : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d) (k' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d)
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N}

theorem isScalar_of (acts : ∀ x, φ (fl.back x) = s.b.base 𝓢 x) {z : X.self.Fn} {y : Ψ} (still : ∀ g : 𝔖, g • z = z) (fix : ∀ g : 𝔖, g • y = y)
    {f} (eq : π.link.fn (fl.φ z) = f) (val : S.ι (π.link.fn (fl.φ z)) = δ.j y) (same : ∀ u : S.U, S.x f • u = op (S.ι f) • u) : Wide.IsScalar s fl k k' φ z (fl.back y) := by
  rw [← eq, val] at same
  replace still := fixed_map fl.φ still
  have moved {F} [OpField F] {a : F} (h : ∀ g : 𝔖, g • a = a) : moveHom s.b.J a = a := h _
  have act v w x : s.b.act v w (x * fl.φ z) = s.b.act v w x * y := by
    have : entry Ψ v w (moveHom s.b.J (x * fl.φ z)) s.b.β = op y • entry Ψ v w (moveHom s.b.J x) s.b.β := funext fun p => by
      simp only [Pi.smul_apply, entry_apply, map_mul, moved still, ← ite_zero_mul, mul_smul]
      exact (congrArg _ (same _)).trans (smul_comm _ (op y) _)
    simp only [Lattices.Basis.act, AddMonoidHom.mk'_apply, this, map_smul, op_smul_eq_mul, smul_mul', fix, mul_assoc]
  refine ⟨Submonoid.mem_center_iff.2 (commute_fixed (fixed_map fl.back fix)), fun v w x => ?_, fun u o => ?_, fun p v => ?_⟩
  · change fl.back ((rayFrame (D := s.D) (localFrame s.b.frame k)).act v w (fl.φ (x * z))) = fl.back ((rayFrame (D := s.D) (localFrame s.b.frame k)).act v w (fl.φ x)) * _
    rw [← map_mul, map_mul fl.φ, sumFrame_act, sumFrame_act, Finset.sum_mul]; exact congrArg _ (Finset.sum_congr rfl fun _ _ => act ..)
  · have key (a : S.Φ) : Commute (Module.toModuleEnd 𝓢.R 𝓢.N a) (s.b.base 𝓢 y) :=
      (commute_fixed (F := S.Φ) (fixed_map δ.j (a := s.b.g⁻¹ • y) (by simp only [fix, implies_true])) a).map (Module.toModuleEnd 𝓢.R 𝓢.N)
    have poly v w L : Commute (s.b.poly 𝓢 v w L) (s.b.base 𝓢 y) := .list_sum_left _ _ (List.forall_mem_map.2 fun _ _ => (key _).mul_left (key _))
    rw [acts]; exact .sum_left _ _ _ fun _ _ => poly ..
  rw [acts, s.b.coord_base, s.b.vec_apply, fix, ev_fixed still, moved (fixed_map S.x (fixed_map π.link.fn still))]
  exact (congrArg (𝓢.T.mul · v) (same _).symm).trans (𝓢.T.smul_mul ..)

variable {L : Lin} [World L] [Grand.Arith L] {r o : ℕ} [Grand.HasField r] [NeZero r] {𝓖 : Grand.Setting L r} {β : Type} [Fintype β]
  {turn : (β → FormsAsCovers.Cover.Model.Special r) → P' → P'} {det : P' → Grand.Chain (Graph.base r)} {R : Seeded o ι 𝓖 X' X turn det}

theorem isScalar_true {t : ℚ} (p : 0 < t) {𝓢 : R.pairing.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] (s : Script list R.lowering n ((t : ℝ) • g) U) {Λ} (k)
    {φ : UltraPower X.F tripleUltrafilter →+* Module.End 𝓢.R 𝓢.N}
    (acts : ∀ x, φ ((R.largeFlow p).back x) = s.b.base 𝓢 x) {a : X.F} (fix : ∀ g : 𝔖, g • a = a) (small : a ∈ Set.range (emb R.B₀.Ω X.F)) :
    Wide.IsScalar (π := R.along.toLined) (Λ' := Λ) (𝓢 := 𝓢) s (R.largeFlow p) R.le_enlargedDegrees k φ (X.self.embed a) (UltraPower.diag tripleUltrafilter a) := by
  have flow : (R.largeFlow p).φ (X.self.embed a) = X.self.embed (R.Φ₀.hom t a) := twice_mk _ fun _ => a
  have back : (R.largeFlow p).back (raise (X.self.embed (R.Φ₀.hom t a))) = UltraPower.diag tripleUltrafilter a :=
    (congrArg _ (raise_mk fun _ => R.Φ₀.hom t a)).trans (by simp only [UltraPower.map_mk, R.Φ₀.inv p]; rfl)
  have still := fixed_map (R.Φ₀.hom t) fix
  obtain ⟨b, rfl⟩ := small
  exact back ▸ isScalar_of (π := R.along.toLined) s R.le_enlargedDegrees k acts (fixed_map X.self.embed fix) (fixed_map raise (fixed_map X.self.embed still))
    ((congrArg R.along.link.fn flow).trans (twice_mk _ fun _ => _)) ((R.lowering_raise _).trans (congrArg (R.lowering.j <| raise ·) flow))
    (x_smul R.seed _ (fixed_map R.along.link.old still) (R.ready.B.le ⟨_, (R.along.emb_low _).trans (congrArg _ (R.Φ₀.emb_onSmall p b))⟩))

end FormsAsCovers.Summit.Far.Double
