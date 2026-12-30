import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.NilpotentDerivation.SemisimpleProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.Semisimplicity.NilpotentPerturbations

namespace AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
open AbsoluteGrothendieck.SenOperatorOnFunctions (PP)
open AbsoluteGrothendieck.DepthThreeToAllJets.NilpotentDerivation AbsoluteGrothendieck.DepthThreeToAllJets.JetSemisimplicity
variable {K N M : Type} [Field K] [AddCommGroup N] [Module K N] [AddCommGroup M] [Module K M]

theorem semisimplePart_sub_smul_mem₂ [IsAlgClosed K] (hS : SemisimplePartExists) (T : Module.End K N) (S Z : Submodule K N) [FiniteDimensional K S]
    (hT : ∀ e ∈ S, T e ∈ S) (hZ : ∀ e ∈ S, e ∈ Z → T e ∈ Z) (w : K) (L : ℕ) {f : N} (hf : f ∈ S)
    (h : ((T - w • 1) ^ L) f ∈ Z) : SemisimplePart T f - w • f ∈ Z := by
  let T1 : Module.End K S := T.restrict hT
  let Z1 : Submodule K S := Z.comap S.subtype
  let T2 : Module.End K (S ⧸ Z1) := Z1.mapQ Z1 T1 fun e he => hZ e e.2 he
  have e1 := int_nil (S := ⊤) (hS K S T1) (hS K N T) S.subtype (fun _ _ => trivial) (fun _ _ => rfl) ⟨f, hf⟩ trivial
  have e2 := int_nil (S := ⊤) (hS K S T1) (hS K _ T2) Z1.mkQ (fun _ _ => trivial) (fun _ _ => rfl) ⟨f, hf⟩ trivial
  have c1 := Module.End.commute_pow_left_of_commute (f := Z1.mkQ) (g := T1 - w • 1) (g₂ := T2 - w • 1)
    (LinearMap.ext fun _ => rfl) L
  have c2 := Module.End.commute_pow_left_of_commute (f := S.subtype) (g := T1 - w • 1) (g₂ := T - w • 1)
    (LinearMap.ext fun _ => rfl) L
  have g2 : Z1.mkQ ⟨f, hf⟩ ∈ T2.maxGenEigenspace w := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨L, (LinearMap.congr_fun c1 _).trans ((Submodule.Quotient.mk_eq_zero Z1).2 ?_)⟩
    show S.subtype (((T1 - w • 1) ^ L) ⟨f, hf⟩) ∈ Z
    exact (LinearMap.congr_fun c2 ⟨f, hf⟩) ▸ h
  rw [LinearMap.sub_apply, hS K _ T2 w _ g2, ← map_smul] at e2
  have e3 : Z1.mkQ (T1 ⟨f, hf⟩ - w • ⟨f, hf⟩ - (T1 - SemisimplePart T1) ⟨f, hf⟩) = 0 := by
    rw [map_sub, map_sub, ← e2]
    exact sub_self _
  have e4 : S.subtype (T1 ⟨f, hf⟩ - w • ⟨f, hf⟩ - (T1 - SemisimplePart T1) ⟨f, hf⟩) ∈ Z := (Submodule.Quotient.mk_eq_zero Z1).1 e3
  rw [map_sub, ← e1] at e4
  have e5 : SemisimplePart T f - w • f = T f - w • f - (T f - SemisimplePart T f) := by abel
  rw [e5]
  exact e4

theorem sub_natCast_eq_sub_smul_one (T : Module.End K N) (n : ℕ) : T - (n : Module.End K N) = T - (n : K) • 1 := by
  rw [Nat.cast_smul_eq_nsmul, nsmul_one]

theorem commute_sub_natCast_PP (T : Module.End K N) (a n : ℕ) : Commute (T - (a : Module.End K N)) (PP T n) :=
  (commute_self_PP T n).sub_left (Nat.cast_commute a _)

theorem exists_descProd_pow_apply_eq_zero (T : Module.End K N) {w : ℕ} {e : N} (he : e ∈ T.maxGenEigenspace (w : K)) (n : ℕ) (hw : w < n) :
    ∃ L : ℕ, (PP T n ^ L) e = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hw with h | rfl
    · obtain ⟨L, hL⟩ := ih h
      exact ⟨L, by rw [PP, (commute_sub_natCast_PP T n n).mul_pow, Module.End.mul_apply, hL, map_zero]⟩
    · obtain ⟨L, hL⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 he
      refine ⟨L, ?_⟩
      rw [PP, (commute_sub_natCast_PP T w w).eq, (commute_sub_natCast_PP T w w).symm.mul_pow, Module.End.mul_apply, sub_natCast_eq_sub_smul_one, hL, map_zero]

theorem exists_uniform_pow_apply_eq_zero (A : Module.End K N) (S : Submodule K N) [FiniteDimensional K S] (G : Set N)
    (hG : ∀ e ∈ G, ∃ L : ℕ, (A ^ L) e = 0) (hS : ∀ f ∈ S, f ∈ Submodule.span K G) :
    ∃ L : ℕ, ∀ f ∈ S, (A ^ L) f = 0 := by
  have up : ∀ (e : N) (a b : ℕ), a ≤ b → (A ^ a) e = 0 → (A ^ b) e = 0 := fun e a b hab h => by
    rw [← Nat.sub_add_cancel hab, pow_add, Module.End.mul_apply, h, map_zero]
  have h1 : ∀ f ∈ Submodule.span K G, ∃ L : ℕ, (A ^ L) f = 0 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem e he => exact hG e he
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, up x a _ (by omega) ha, up y b _ (by omega) hb, add_zero]⟩
    | smul c x _ hx => exact hx.imp fun L hL => by rw [map_smul, hL, smul_zero]
  let b := Module.finBasis K S
  choose L hL using fun i => h1 _ (hS _ (b i).2)
  refine ⟨∑ i, L i, fun f hf => ?_⟩
  have e := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at e
  rw [show f = _ from e.symm, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Submodule.coe_smul, map_smul, up _ (L i) _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)) (hL i), smul_zero]

variable (R : (M →ₗ[K] K) → N → Prop)

theorem rel_comp_pow {A : Module.End K M} {B : Module.End K N} (h : ∀ φ f, R φ f → R (φ ∘ₗ A) (B f)) (L : ℕ) :
    ∀ φ f, R φ f → R (φ ∘ₗ (A ^ L)) ((B ^ L) f) := by
  induction L with
  | zero => exact fun φ f hf => hf
  | succ L ih =>
    intro φ f hf
    rw [pow_succ, pow_succ']
    exact h _ _ (ih φ f hf)

theorem rel_PP_of_rel_sub_smul_one {A : Module.End K M} {B : Module.End K N}
    (h : ∀ (a : K) φ f, R φ f → R (φ ∘ₗ (A - a • 1)) ((B - a • 1 : Module.End K N) f)) (n : ℕ) :
    ∀ φ f, R φ f → R (φ ∘ₗ PP A n) (PP B n f) := by
  induction n with
  | zero => exact fun φ f hf => hf
  | succ n ih =>
    intro φ f hf
    rw [PP, PP, (commute_sub_natCast_PP A n n).eq, sub_natCast_eq_sub_smul_one, sub_natCast_eq_sub_smul_one]
    exact h _ _ _ (ih φ f hf)

end AbsoluteGrothendieck.DepthThreeToAllJets.JetsAtTorsionPoint
