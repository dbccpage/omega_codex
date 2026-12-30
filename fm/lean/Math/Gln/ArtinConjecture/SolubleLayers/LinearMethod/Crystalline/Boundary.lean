import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Collision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ χ₀ : S.X} {i : ν}
  {ρ U : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A} {M : S.Comp ρ} {N : S.Comp U} {T : Stage C A ν}
  {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {ι : Λ →+* C} {B : S.Blocks} {f g : S.X → A}

variable (T) in
def Stage.next : Ideal A where
  carrier := {x | x ∈ T.I ∧ T.μ x = 0}
  zero_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩
  smul_mem' a _ h := ⟨T.I.mul_mem_left a h.1, by simp [T.small _ h.1, h.2]⟩

namespace Site
namespace Over
theorem const (a : A) : S.Over ι fun _ => a := fun μ => ⟨_, Subalgebra.algebraMap_mem _ (μ a), by simp⟩
theorem congr (h : S.Over ι f) (k : ∀ᶠ χ in S.E.near C, f χ = g χ) : S.Over ι g := fun μ =>
  let ⟨x, a, b⟩ := h μ; ⟨x, a, (b.and k).mono fun _ h => h.2 ▸ h.1⟩
theorem add (h : S.Over ι f) (k : S.Over ι g) : S.Over ι fun χ => f χ + g χ := fun μ =>
  let ⟨⟨_, a, b⟩, _, c, d⟩ := And.intro (h μ) (k μ); ⟨_, add_mem a c, (b.and d).mono fun _ h => by simp [h]⟩
theorem sum {J : Type} (s : Finset J) {f : J → S.X → A} (h : ∀ i ∈ s, S.Over ι (f i)) : S.Over ι fun χ => ∑ i ∈ s, f i χ := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction f _ (fun _ _ => add) (const 0) h
theorem mul (h : S.Over ι f) (k : S.Over ι g) : S.Over ι fun χ => f χ * g χ := fun μ => by
  have e := Module.finBasis C A
  choose x a b using fun l => h (e.coord l)
  choose y c d using fun l => k (μ ∘ₗ LinearMap.mul C A (e l))
  refine ⟨∑ l, x l * y l, sum_mem fun l _ => mul_mem (a l) (c l), ?_⟩
  filter_upwards [eventually_all.2 b, eventually_all.2 d] with χ b d
  rw [← e.sum_repr (f χ), Finset.sum_mul]; simp [← b, ← d]
end Over

variable [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] (hι : IsPoint ι)
include hι

theorem Over.holNear (h : S.Over ι f) (μ : A →ₗ[C] C) : S.E.HolNear fun χ => μ (f χ) := by
  obtain ⟨g, a, b⟩ := h μ
  refine .congr (f := g) ?_ (b.mono fun _ => .symm)
  clear b
  induction a using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨x, χ₀, h, rfl⟩ := h; exact (S.E.overFun_val hι h).1.translate χ₀
  | algebraMap r => exact .const r
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b

variable (L : B.Laws) (hM : B.IsTest ι M) (hN : B.IsNat ι N) (hU : S.IsRep U) (z : ∀ g i j, S.obs ρ U T i j g = 0)
include L hM hN hU z

theorem Err.half (E : Err M N T) (h : S.Special i χ₀) (V : ∀ ξ, IsOfFinOrder ξ → B.Vanish M N T i (χ₀ * ξ)) (b) :
    ∃ s, S.Mostly fun χ => ∀ k ∈ bar C (B.half s b χ), E.e χ b (S.v, i) k ∈ bar C (B.half s (S.v, i) χ) := by
  obtain ⟨s, ζ, far⟩ : ∃ (s : Bool) (ζ : Roots p C), ∀ ξ, IsOfFinOrder ξ → ∃ᶠ N in atTop, S.Up b ∧ b ≠ (S.v, i) →
      ∀ k : ℕ → S.H b.1 → C, (∀ g, Bd (k · g)) → (∀ᶠ n in atTop, k n ∈ bar C (B.half s b (S.seq (S.E.θ ζ N * (χ₀ * ξ)) n))) →
        S.Spanned (B.hi b) (S.E.θ ζ N * (χ₀ * ξ)) k := by
    by_cases up : S.Up b ∧ b ≠ (S.v, i)
    · obtain ⟨u, j⟩ := b
      obtain rfl : u = S.v := up.1.1
      obtain ⟨s, ζ, k⟩ := L.far i χ₀ h j up.1.2 (by simpa using up.2)
      exact ⟨s, ζ, fun ξ x => (k ξ x).mono fun _ k _ => k⟩
    · exact ⟨true, Classical.ofNonempty, fun _ _ => .of_forall fun _ k => (up k).elim⟩
  obtain ⟨d, y, w, oy, bd, hy, f₁, a₁, b₁, c₁⟩ := hM.bounded s b
  obtain ⟨d', α, α₀, form, hα, f₂, a₂, b₂, c₂⟩ := hN.bounded s i h.up
  have small (l χ) {D : S.V A} (hD : ∀ b g, D b g ∈ T.I) :
      T.μ (α l χ D) = IsJet.r (C := C) (α l χ fun b g => algebraMap C A (T.μ (D b g))) := by
    have := form l
    generalize α l = β at this
    induction this with
    | zero => simp
    | coord _ j => simp [T.small _ (hD ..)]
    | add _ _ a b => simp [a, b]
  have key : ∀ᶠ χ in S.E.near C, χ ∈ S.gen → ∀ l m u, M.Gauge N T.π T.I χ u → ∀ x : S.V A,
      (∀ c, x c ∈ S.Z c χ ∧ red C (x c) = red C (w m χ c)) →
      T.μ (α l χ (S.act T.π (y m χ))) = α₀ l χ fun g => T.μ (M.diff N T.π χ u x (S.v, i) g) := by
    filter_upwards [hy, hα] with χ hy hα g l m u hu x hx
    obtain ⟨e, hw⟩ := hy g m
    have hZ (c) := B.half_le _ _ _ (hw c).1
    have := small l χ (hu.mem _ hZ)
    rw [(hα g l _).1] at this
    convert this using 2
    · rw [diff_apply, map_sub, (hα g l _).2 fun c => Submodule.smul_mem _ _ (hw c).1, sub_zero, e]
    have β := basis g
    have ex {x : S.V A} (hx : ∀ c, x c ∈ S.Z c χ) (t) : T.μ (M.diff N T.π χ u x (S.v, i) t) =
        ∑ c, ∑ l, red C (x c) ((β c).g l) * T.μ (M.diff N T.π χ u (Pi.single c ((β c).κ l χ)) (S.v, i) t) := by
      have : x = ∑ c, ∑ l, x c ((β c).g l) • LinearMap.single A (fun b : S.β => S.H b.1 → A) c ((β c).κ l χ) := by
        simp only [← map_smul, ← map_sum, ← BallNeighbourhood.self ((β _).span Classical.ofNonempty) _ (hx _)]
        exact (Finset.univ_sum_single x).symm
      conv_lhs => rw [this]
      simp [T.small _ (hu.mem _ (single_mem ((β _).mem _)) (S.v, i) t)]
    ext t
    rw [red_apply, AlgHom.commutes, ex hZ, ex fun c => (hx c).1]; simp only [(hx _).2]; rfl
  have zero (l m) : ∀ᶠ χ in S.E.near C, T.μ (α l χ (S.act T.π (y m χ))) = 0 := by
    have ov : S.Over ι (fun χ => α l χ (S.act T.π (y m χ))) ∧ ∀ᶠ χ in S.E.near C, ∀ x : ℕ → S.V A,
        (∀ c g, Tendsto (fun n => IsJet.r (C := C) (x n c g)) atTop (𝓝 0)) →
          Tendsto (fun n => IsJet.r (C := C) (α l (S.seq χ n) (x n))) atTop (𝓝 0) := by
      have := form l
      generalize α l = β at this
      induction this with
      | zero => exact ⟨.const 0, by simp⟩
      | coord a j =>
        refine ⟨a.mul ?_, (tendsto_holNear (a.holNear hι (IsJet.r (C := C)).toLinearMap)).mono fun χ k x hx => by
          simpa using k.mul (hx j.1 j.2)⟩
        show S.Over ι fun χ => S.act T.π (y m χ) j.1 j.2
        simp only [act_apply]; exact .sum _ fun _ _ => (Over.const _).mul (oy _ _ _)
      | add _ _ a b => exact ⟨a.1.add b.1, (a.2.and b.2).mono fun χ k x hx => by simpa using (k.1 x hx).add (k.2 x hx)⟩
    obtain ⟨G, hG, eG⟩ := ov.1 T.μ
    refine (eG.and (S.E.eventually_eq_zero hι ζ hG χ₀ fun ξ hξ => ?_)).mono fun _ h => h.1.trans h.2
    refine ((far ξ hξ).and_eventually ((S.E.tendsto_θ_mul ζ (χ₀ * ξ)).eventually
      (eG.and (bd.and (ov.2.and ((tendsto_holNear (ov.1.holNear hι T.μ)).and (seq_near (hy.and (hα.and key))))))))).mono ?_
    rintro n ⟨far, eG, bd, lim, cont, near⟩
    have fin := (S.E.isOfFinOrder_θ ζ n).mul hξ
    have van := V _ fin
    have gen := seq_gen (S.clean_mul _ h.clean _ fin)
    rw [mul_left_comm] at van gen
    generalize S.E.θ ζ n * (χ₀ * ξ) = χ at *
    have hw := gen.mono fun n g => ((near n).1 g m).2
    have bw (g) : Bd fun n => red C (w m (S.seq χ n) b) g := (bd m g).congr' (gen.mono fun n k => by
      beta_reduce
      rw [← M.red_eq _ k _ fun c => B.half_le _ _ _ (((near n).1 k m).2 c).1, ((near n).1 k m).1]; rfl) .rfl
    obtain ⟨x, u, hx, null⟩ := van (fun n c => red C (w m (S.seq χ n) c)) ⟨hw.mono fun n k c => red_mem (B.half_le _ _ _ (k c).1),
      fun c g => by
        rcases eq_or_ne c b with rfl | e
        exacts [bw g, (Asymptotics.isBigO_zero _ _).congr' (hw.mono fun n k => (congrFun ((k c).2 e) g).symm) .rfl],
      fun j hj ne => by
        rcases eq_or_ne (S.v, j) b with rfl | e
        · exact far ⟨⟨rfl, hj⟩, by simpa⟩ _ bw (hw.mono fun n k => ⟨_, (k _).1, rfl⟩)
        · exact ⟨Classical.ofNonempty, 0, 0, 0, by simp, by simp, hw.mono fun n k => (k _).2 e⟩⟩
    refine eG.symm.trans (tendsto_nhds_unique cont ((lim (fun n => Pi.single (S.v, i) fun g =>
      algebraMap C A (T.μ (M.diff N T.π (S.seq χ n) (u n) (x n) (S.v, i) g))) fun c g => ?_).congr' ((gen.and hx).mono fun n k => ?_)))
    · rcases eq_or_ne c (S.v, i) with rfl | e
      · simpa using null g
      · simp [e]
    beta_reduce
    rw [(near n).2.2 k.1 l m _ k.2.1 _ k.2.2, ((near n).2.1 k.1 l _).1]
    congr 1; ext; simp
  refine ⟨s, _, a₁.mul a₂, fun e => ?_, ?_⟩
  · obtain ⟨χ, ne⟩ := Function.ne_iff.1 b₂
    exact b₁ (funext (a₁.eq_zero_of_mul (p := p) a₂ ne fun χ k => by simpa [k] using congrFun e χ))
  filter_upwards [c₁, c₂, key, hy, eventually_all.2 fun l => eventually_all.2 (zero l)] with χ c₁ c₂ key hy zero g ne
  show bar C (B.half s b χ) ≤ (bar C (B.half s (S.v, i) χ)).comap (E.e χ b (S.v, i))
  refine (c₁ g (left_ne_zero_of_mul ne)).trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun m => ?_))
  have hZ (c) := B.half_le _ _ _ ((hy g m).2 c).1
  refine c₂ g (right_ne_zero_of_mul ne) _ (E.mem hU z g (red_mem (hZ b)) i) fun l => ?_
  rw [← zero l m, key g l m _ (E.gauge χ g) _ fun c => ⟨hZ c, rfl⟩]
  congr 1; ext t
  rw [E.sum g hZ, Finset.sum_eq_single b (fun c _ e => by simp [((hy g m).2 c).2 e]) (by simp)]

theorem Comp.Std.next (H : M.Std N T.π T.I)
    (V : ∀ i ∈ S.up, ∃ χ₀, S.Special i χ₀ ∧ ∀ ξ, IsOfFinOrder ξ → B.Vanish M N T i (χ₀ * ξ)) : M.Std N T.π T.next := by
  obtain ⟨E⟩ := H.err
  refine ⟨H.row, fun g i j => ⟨H.comm g i j, z g i j⟩, fun χ₁ g => ?_⟩
  have sc (b c : S.β) : ∃ d : C, (¬ S.Up c → d = 0) ∧ ∀ w ∈ S.Z b χ₁,
      E.e χ₁ b c (red C w) = d • (Pi.single b (red C w) : S.V C) c := by
    by_cases up : S.Up c
    swap
    · refine ⟨0, fun _ => rfl, fun w hw => funext fun t => ?_⟩
      rw [E.eq _ g _ _ _ hw, diff_apply, Pi.sub_apply, hN.off _ g _ (fun c => Submodule.smul_mem _ _ (single_mem hw c)) c up]
      by_cases e : c.1 = S.v
      · simp [act_apply, (E.gauge _ g).zero c up, H.row c.2 fun k => up ⟨e, k⟩]
      · simp [act_apply, (E.gauge _ g).zero c up, e]
    obtain ⟨mem, s, f, a₁, a₂, a₃⟩ : (∀ χ ∈ S.gen, ∀ k ∈ S.Z₀ b χ, E.e χ b c k ∈ S.Z₀ c χ) ∧
        ∃ s, S.Mostly fun χ => ∀ k ∈ bar C (B.half s b χ), E.e χ b c k ∈ bar C (B.half s c χ) := by
      obtain ⟨u, i⟩ := c
      obtain rfl : u = S.v := up.1
      obtain ⟨χ₀, h, k⟩ := V i up.2
      exact ⟨fun χ g k hk => E.mem hU z g hk i, E.half hι L hM hN hU z h k b⟩
    have x := basis g
    let F (P : BallNeighbourhood χ₁) (b) := (x b).frame (ℱ := P.ballZariskiNhds ⊓ 𝓟 S.gen) L g.1 (g.2 _).flat inf_le_left (.const 1)
    have en (P : BallNeighbourhood χ₁) := E.entries ⟨hM, hN, .inl g, inf_le_left, mem_inf_of_right (mem_principal_self _), .const 1,
      .of_forall fun _ => one_ne_zero⟩ (F P c) (by simp) fun b _ => ⟨(F P b).comp (Fin.castLEEmb (by omega))⟩
    have on {P : BallNeighbourhood χ₁} {f f' : S.X → C} (h : Germ.ofFun f ∈ aw (P := P) (P.ballZariskiNhds ⊓ 𝓟 S.gen) C (.const 1))
        (e : ∀ᶠ χ in P.ballZariskiNhds, f' χ = f χ) : P.RegOn S.gen f' :=
      let ⟨_, k, a, b⟩ := mem_awayGerms.1 h; ⟨k, a, ((eventually_inf_principal.1 b).and e).mono fun χ h g => by simp [h.1 g, h.2]⟩
    rcases ne_or_eq b c with e | rfl
    · obtain ⟨d, hd⟩ := L.rigid χ₁ g s b c (x b) (x c) (E.e · b c) mem
        (fun P k l => on ((en P).1 b e _ ((F P b).sec k) l) (by simp [F, Basis.frame])) ⟨f, a₁, a₂, a₃⟩
      exact ⟨d, fun k => (k up).elim, fun w hw => hd _ (red_mem hw)⟩
    have o : Fin (2 * S.a b.1) := ⟨0, by have := S.two_le b.1; omega⟩
    let u (χ) := E.e χ b b (red C ((x b).κ o χ)) ((x b).g o)
    obtain ⟨d, hd⟩ := L.rigid χ₁ g s b b (x b) (x b) (fun χ => E.e χ b b - u χ • .id)
      (fun χ g k hk => Submodule.sub_mem _ (mem χ g k hk) (Submodule.smul_mem _ _ hk)) (fun P k l => by
        rcases ne_or_eq l k with e | rfl
        · exact on ((en P).2 l k e).1 (((x b).dual P).mono fun χ h => by simp [F, Basis.frame, h, e])
        rcases ne_or_eq l o with e | rfl
        · exact on ((en P).2 l o e).2 (((x b).dual P).mono fun χ h => by simp [F, Basis.frame, h, u])
        · exact on (f := 0) (zero_mem _) (((x b).dual P).mono fun χ h => by simp [h, u]))
      ⟨f, a₁, a₂, a₃.mono fun χ h g ne k hk => Submodule.sub_mem _ (h g ne k hk) (Submodule.smul_mem _ _ hk)⟩
    exact ⟨d + u χ₁, fun k => (k up).elim, fun w hw => by simpa [add_smul, sub_eq_iff_eq_add] using hd _ (red_mem hw)⟩
  choose d d0 hd using sc
  obtain ⟨a, e⟩ := (E.gauge _ g).shift g (fun b => d b b) fun b => d0 b b
  refine ⟨_, a.zero, fun w hw c t => ⟨a.mem w hw c t, ?_⟩⟩
  rw [e w hw, E.sum g hw, Finset.sum_eq_single c (fun b _ e => by simp [hd _ _ _ (hw b), e.symm]) (by simp)]
  simp [hd _ _ _ (hw c)]

end Site
end ArtinSoluble.L.Crys
