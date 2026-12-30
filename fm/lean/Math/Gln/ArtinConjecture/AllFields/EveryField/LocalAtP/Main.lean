import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.NearRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ProductRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
variable {𝔜 : Chain O A} {E : Scal O} {B : Bases O A} {V : ℕ → Ideal (𝔹 O D)} {m k r : ℕ}

structure OrdinaryEigenvalueData.Ready (ζ : OrdinaryEigenvalueData 𝔜) (B : Bases O A) (V : ℕ → Ideal (𝔹 O D)) (S : D.K.Lev) (m r : ℕ)
    (z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ) : Prop where
  crit : ∀ {R} (x : Tay E _ R), x.pt = (fst z).comp (toK O D Empty _) → onC V S m _ 0 ≤ x.ker → ∃ θ, ζ.Crit S x θ
  out : ∀ (τ : Line ζ.toKind S) (χ α), τ.FitsAll χ B r → τ.Fits χ z α → IsRoot τ.q ((fst z).comp (plainDataHom O D _)) α →
    ∃ G, ζ.AtSpecialPoint B V τ χ G m z α ∧ ∀ k ≤ m, 0 < k → HasArc V k →
      (τ.toRatio χ G).Agree V S k 0 (fst z) α ∧ ∀ b ∈ [0, D.N], (τ.toRatio χ G).Agree V S k b z α

theorem OrdinaryEigenvalueData.IsFun.ready {ζ : OrdinaryEigenvalueData 𝔜} (h : ζ.IsFun B V) (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (pos : 0 < m) :
    ∀ᶠ S in high A, ∃ r, ∃ f ∉ B.Z 0 (2 * D.b) 0 S, ∀ (E : Scal O) (z : _ →ₐ[O] E.Λ), IsLocalHom z → B.Z 0 (2 * D.b) 0 S ≤ RingHom.ker z →
      z f ≠ 0 → Near 𝔜 B V S m z → ζ.Ready B V S m r z := by
  have hN : D.N = 2 * D.b + 1 := rfl
  have ag (n b) (s : IsSeg D 0 n b) (le : n + 1 ≤ 2 * D.N) : ∀ᶠ S in high A, ∀ k ∈ Set.Iic m, 0 < k → HasArc V k → ∀ ρ : Ratio O D,
      (∀ n < 2 ^ m * (2 * D.N), ∀ b, IsSeg D 0 n b → ρ.Sound V S m b B n) → ρ.AgreeOn b (sat (parallelPartIdeal V S k n b) (B.P 0 n b S)) := by
    simp only [(Set.finite_Iic m).eventually_all, eventually_imp_distrib_left]
    intro k l pos a
    filter_upwards [high_le (agree B hV s a pos)] with S H ρ so
    exact H ρ fun n' b' s lt => (so n' (lt.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos l) le)) b' s).lower l (hV.anti l)
  have two : D.N ∣ 2 * D.b + 2 * D.b + 1 + 1 := ⟨2, by omega⟩
  filter_upwards [h m pos (2 ^ m * (2 * D.N)) (Nat.le_mul_of_pos_left _ (by positivity)),
    ag (2 * D.b) 0 (by constructor <;> simp) (by omega),
    ag (2 * D.b + 2 * D.b + 1) 0 (by constructor <;> first | exact two | omega | simp) (by omega),
    ag (2 * D.b + 2 * D.b + 1) D.N (by constructor <;> first | exact two | omega | simp) (by omega)] with S ⟨f, hf, cr, H⟩ a₀ a₁ a₂
  refine ⟨2 ^ m * (2 * D.N), f, hf, fun E z l le ne nr => ⟨fun x => cr z x ⟨l, le, ne⟩, fun τ χ α all fit rt => ?_⟩⟩
  obtain ⟨G, so, H⟩ := H τ χ all
  have P := H z α ⟨l, le, ne⟩ fit rt
  refine ⟨G, P, fun k l pos a => ⟨fun x e c => P.closed₁ k l (a₀ k l pos a _ so) x e (nr.unmixed₁ k l a x e c), ?_⟩⟩
  intro b hb R x e c
  refine P.closed b hb k l ?_ x e (nr.unmixed b hb k l a x e c)
  obtain rfl | rfl := List.mem_pair.1 hb
  exacts [a₁ k l pos a _ so, a₂ k l pos a _ so]

namespace OrdinaryEigenvalueData.Ready
variable {ζ : OrdinaryEigenvalueData 𝔜} {R : ArtinLocalAlgebra E.κ} {z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ}

theorem agrees (h : ζ.Ready B V S m r z) (pos : 0 < m) (a : HasArc V m) {x : Tay E _ R} (e : x.pt = fst z) (c : parallelPartIdeal V S m _ 0 ≤ x.ker)
    (δ : ∀ v ∉ DistinguishedWildPrimes D, x.sol.δ v = x.const.δ v) : ζ.Agrees S B V m r z x := by
  have e' : (x.comp (toK O D Empty _)).pt = (fst z).comp (toK O D Empty _) := by rw [← e]; rfl
  have c' : onC V S m _ 0 ≤ (x.comp (toK O D Empty _)).ker := fun _ h => c (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ h))
  obtain ⟨θ, hθ⟩ := h.crit _ e' c'
  refine ⟨c, δ, θ, hθ, fun τ χ α all fit rt => ?_⟩
  obtain ⟨G, P, H⟩ := h.out τ χ α all fit rt
  have eq : G _ 0 E R (x.comp (toK O D Empty _)) α = τ.Γ χ x.sol.mat α := (H m le_rfl pos a).1 x e c
  have := P.crit _ e' c' θ hθ
  rwa [eq, Line.Has, x.sol_dat_comp_toK] at this

theorem spanned [IsLocalHom z] (h : ζ.Ready B V S (k + 1) r z) (nr : Near 𝔜 B V S (k + 1) z) (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D)) (pr : ζ.IsProd S)
    (pos : 0 < k) (arc : HasArc V k) (one : HasArc V 1) {u : DistinguishedWildPrimes D} {j c z'} (l : Linked 𝔜 S u j c (z.comp (toK O D Empty _)) z')
    {y y₀ : Tay E (𝔹 O D) R} (a : IsArc (k + 1) y) (a₀ : IsArc (k + 1) y₀) (pt : y₀.pt = z.comp (blockP O D _ 0)) (mem : V (k + 1) ≤ y.ker)
    (par : parallelBlockIdeal O D ≤ y₀.ker) (w : y.f (uB O D).w = y₀.f (uB O D).w) (dvd : ∀ r, y.f (uB O D).w ^ k ∣ y.f r - y₀.f r)
    (off : ((uB O D).map y.f).c u = ((uB O D).map y₀.f).c u) :
    ∃ x : Tay E _ R, x.pt = fst z ∧ plainSolutionIdeal O 0 D.F S ≤ x.ker ∧ x.comp (blockP O D _ 0) = y₀ ∧ ζ.Spanned S B V (k + 1) r z z' x := by
  obtain ⟨x, e, s, bl, H⟩ := nr.toFine.good hV pos a a₀ pt mem par w dvd (X := DistinguishedWildPrimes D \ {u.1}) fun v hv => by
    obtain rfl : v = u := Subtype.ext (by_contra fun h => hv ⟨v.2, h⟩)
    exact off
  refine ⟨x, e, s, bl, fun τ α I χ 𝓡 fit rt nrt g' g => ?_⟩
  choose G P ag using fun i => h.out τ (χ i) α (fit i).1 (fit i).2 rt
  rw [e] at H g
  have good {R} (y : Tay E _ R) (e : y.pt = (fst z).comp (toK O D Empty _)) (c : onC V S (k + 1) _ 0 ≤ y.ker) (δ : y.sol.δ = y.const.δ) :
      CoordinatesMem 𝓡 fun i => G i _ 0 E R y α := by
    obtain ⟨θ, hθ⟩ := h.crit y e c
    obtain ⟨v, m, hv⟩ := g y e c δ θ hθ
    obtain rfl : v = fun i => G i _ 0 E R y α := funext fun i => (hv i).2.symm.trans ((P i).crit y e c θ hθ).2
    exact m
  refine (pack_mem 𝓡 _).2 fun ℓ hℓ => H (τ.piRatio χ G) α ℓ (Line.rootInFirstSummand_piRatio fun i => (P i).tie)
    (Line.pi_agree fun i => (ag i k k.le_succ pos arc).2 _ (by simp)) (Line.pi_agree fun i => (ag i k k.le_succ pos arc).2 _ (by simp))
    (Line.pi_agree fun i => (ag i 1 (by omega) one_pos one).1) (fun y e c δ => (pack_mem 𝓡 _).1 (good y e c δ) ℓ hℓ) fun x₁ x₂ t => ?_
  have := l.twin pr nr.toFine (fun i => (fit i).1.1) (fun i => (fit i).2) rt nrt (fun i => (P i).ord) g'
    (fun y h e ab δ => ⟨_, good y e (nr.onC y e ab.1 δ) (congrArg Par.δ δ), fun i => (P i).ord₁ y h e ab δ⟩) t
  have := (pack_mem 𝓡 fun i => G i _ 0 E _ x₁ α - G i _ 0 E _ x₂ α).1 this ℓ hℓ
  rwa [pack_sub] at this
end OrdinaryEigenvalueData.Ready

variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
  [Algebra O C] {N : Num O C}
  {ζ : Bool → OrdinaryEigenvalueData 𝔜} {Gen : Set (PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] C)} {χ : DetChar O D}

theorem Num.local {U : Type} [CommRing U] [IsLocalRing U] [Algebra O U] (z : U →ₐ[O] N.Λ) : IsLocalHom z := by
  have i : z.toRingHom.IsIntegral := .tower_top (algebraMap O U) _ (by
    rw [show z.toRingHom.comp _ = _ from z.comp_algebraMap]; exact fun a => Algebra.IsIntegral.isIntegral a)
  have := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i (maximalIdeal N.Λ))
  exact ⟨fun a u => by_contra fun h => this.ge h u⟩

theorem Num.exists_jet {U : Type} [CommRing U] [Algebra O U] {N' : Num O C} {R : ArtinLocalAlgebra C} (y : Tay N.E U R) (z : U →ₐ[O] N'.Λ)
    (e : ∀ a, (y.pt a).1 = z a) : ∃ y' : Tay N'.E U R, y'.pt = z ∧ ⇑y'.f = ⇑y.f := by
  have down (E : Scal O) [Module.Finite O E.Λ] {R} (y : Tay E U R) : ∃ s : Finset R, ∀ a, y.f a ∈ Submodule.span O (s : Set R) := by
    obtain ⟨M, fg, m⟩ := y.fin
    obtain ⟨s, e⟩ := fg.restrictScalars (R := O)
    exact ⟨s, fun a => e.ge (m a)⟩
  have up (E : Scal O) {R : ArtinLocalAlgebra E.κ} (f : U → R) : (∃ s : Finset R, ∀ a, f a ∈ Submodule.span O (s : Set R)) →
      ∃ M : Submodule E.Λ R, M.FG ∧ ∀ a, f a ∈ M := fun ⟨s, h⟩ => ⟨_, ⟨s, rfl⟩, fun a => Submodule.span_subset_span O E.Λ _ (h a)⟩
  exact ⟨⟨y.f, z, fun a => (y.res a).trans (e a), up N'.E y.f (down N.E y)⟩, rfl, rfl⟩

namespace Input
variable (H : Input B V ζ Gen) (hV : IsCond V χ)
include H

theorem exists_gen {ι : Type} [Countable ι] [Nonempty ι] (g : ι → PlainLocalUniversalRing O D Empty (2 * D.b)) (h : ∀ i, g i ∉ genericParallelLegIdeal O D) :
    ∃ v₀ ∈ Gen, ∀ i, v₀ (g i) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨v, m, ne⟩ := H.dense (g ∘ e) fun _ => h _
  exact ⟨v, m, he.forall.2 ne⟩

theorem ge {v₀} (m : v₀ ∈ Gen) {z : 𝔹 O D →ₐ[O] N.Λ} (e : N.Λ.val.comp z = v₀.comp (blockAlgHom O D)) : genericBlockIdeal O D ≤ RingHom.ker z :=
  fun a h => Subtype.ext ((DFunLike.congr_fun e a).trans ((H.gen _ m).2.1 (comap_genericLocalIdeal.ge h)))

include hV
theorem step (k : ℕ) : ∃ g : Option (Bool × ℕ) → PlainLocalUniversalRing O D Empty (2 * D.b), (∀ i, g i ∉ genericParallelLegIdeal O D) ∧ ∀ v₀ ∈ Gen, (∀ i, v₀ (g i) ≠ 0) →
    ∃ (N : Num O C) (z : 𝔹 O D →ₐ[O] N.Λ), N.Λ.val.comp z = v₀.comp (blockAlgHom O D) ∧
      ∀ (R : ArtinLocalAlgebra C) (y₀ : Tay N.E (𝔹 O D) R) (u) (π : LocalGroupEmbedding u), y₀.pt = z → parallelBlockIdeal O D ≤ y₀.ker →
        (HasArc V (k + 1) ∧ V (k + 1) ≤ y₀.ker ∨ 0 < k ∧ HasArc V k ∧ ∃ y : Tay N.E (𝔹 O D) R, IsArc (k + 1) y ∧ IsArc (k + 1) y₀ ∧
          V (k + 1) ≤ y.ker ∧ y.f (uB O D).w = y₀.f (uB O D).w ∧ (∀ r, y.f (uB O D).w ^ k ∣ y.f r - y₀.f r) ∧
          ((uB O D).map y.f).c u = ((uB O D).map y₀.f).c u) → π.Periods C ((uB O D).map y₀.f) := by
  obtain ⟨v, hv, -⟩ := far_frob (A := A) (wildLev D.K) isOpen_univ (by simp) (by simp) ⟨1, trivial, map_one _⟩
  obtain ⟨S, ⟨q, f₀, h₀, nr⟩, tri, hS⟩ := (((near 𝔜 B hV.toIsLocal k.succ_pos).filter_mono high_le).and ((H.under.tripod C hv).and
    (eventually_all.2 fun s => ((H.isFun s).ready hV.toIsLocal k.succ_pos).and ((H.isProd s).and (H.existsTestSequence s))))).exists
  choose r f hf rd using fun s => (hS s).1
  choose g hg te using fun s => (hS s).2.2
  obtain ⟨g₀, hg₀, tri⟩ := tri _ (q.mul_notMem h₀ (q.mul_notMem (hf false) (hf true)))
  refine ⟨(·.elim g₀ fun i => g i.1 i.2), by rintro (_ | i); exacts [hg₀, hg _ _], fun v₀ m ne => ?_⟩
  choose X cnt dis te using fun s => te s v₀ m fun i => ne (some (s, i))
  obtain ⟨N, z, c, le, ne, ap, gA, gC, e, lk⟩ := tri v₀ (H.gen _ m).1 (H.gen _ m).2.1 (ne none) (⋃ s, X s) (Set.countable_iUnion cnt)
    fun 𝔓 h => Set.disjoint_iUnion_left.2 fun s => dis s 𝔓 h
  have loc := Num.local z
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
  replace nr := nr N.E z loc le ne.1
  replace rd s := rd s N.E z loc le (by cases s; exacts [ne.2.1, ne.2.2]) nr
  have gen (s) {y : _ →ₐ[O] N.Λ} (h : B.General S v₀ (⋃ s, X s) y) : B.General S v₀ (X s) y :=
    ⟨h.comps, fun f m => h.ne f (Set.mem_iUnion_of_mem s m), h.mem⟩
  refine ⟨N, z.comp (blockP O D _ 0), (congrArg N.Λ.val.comp nr.block).trans (congrArg (·.comp (blockAlgHom O D)) gA.comps), fun R y₀ u π pt par h => ?_⟩
  obtain ⟨j, te⟩ := te (up u.1.1) N z c v hv le nr.spans nr.t ap (gen _ gA) (gen _ gC) u (H.dual _).symm e
  obtain ⟨z', ap', lk⟩ := lk u u.2 j
  obtain ⟨a, mem⟩ | ⟨pos, arc, y, a, a₀, mem, w, dvd, off⟩ := h
  · obtain ⟨x, e, c, rfl, δ⟩ := nr.lift y₀ pt (sup_le mem par)
    rw [← x.block_sol]
    exact te z' ap' lk _ _ R x e (le_sup_left.trans c) (.inr ((rd _).agrees k.succ_pos a e c δ)) π
  · obtain ⟨x, e, c, rfl, sp⟩ := (rd (up u.1.1)).spanned nr hV.toIsLocal (hS _).2.1 pos arc hV.arc_one lk a a₀ pt mem par w dvd off
    rw [← x.block_sol]
    exact te z' ap' lk _ _ R x e c (.inl ⟨a₀.δ_sol u, sp⟩) π

variable (bd : ∀ a : O, ‖algebraMap O C a‖ ≤ 1)
include bd

theorem hasArc : ∀ m, HasArc V m
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | 1 => hV.arc_one
  | k + 2 => by
    have ih := hasArc (k + 1)
    refine hV.arc_succ bd k.succ_pos ih fun g₀ h₀ => ?_
    obtain ⟨g, hg, st⟩ := H.step hV (k + 1)
    obtain ⟨v₀, m, ne⟩ := H.exists_gen (Option.elim · (blockAlgHom O D g₀) g) (by rintro (_ | i); exacts [fun h => h₀ (comap_genericLocalIdeal.le h), hg _])
    obtain ⟨N, z, e, st⟩ := st v₀ m fun i => ne (some i)
    exact ⟨N, z, H.ge m e, fun h => ne none ((DFunLike.congr_fun e g₀).symm.trans (congrArg Subtype.val h)), e ▸ (H.gen _ m).2.2,
      fun R y y₀ u a a₀ pt mem par w dvd off π => st R y₀ u π pt par (.inr ⟨k.succ_pos, ih, y, a, a₀, mem, w, dvd, off⟩)⟩

theorem contains (g : ℕ → PlainLocalUniversalRing O D Empty (2 * D.b)) (hg : ∀ i, g i ∉ genericParallelLegIdeal O D) : ∃ v₀ ∈ Gen, (∀ i, v₀ (g i) ≠ 0) ∧
    ∃ (N : Num O C) (z : 𝔹 O D →ₐ[O] N.Λ), N.Λ.val.comp z = v₀.comp (blockAlgHom O D) ∧ ∀ m, Contains V χ m z := by
  choose g₁ h₁ st using H.step hV
  choose g₂ h₂ co using fun m => hV.contains bd (H.hasArc hV bd m)
  obtain ⟨v₀, m, ne⟩ := H.exists_gen (Sum.elim g (Sum.elim g₁.uncurry (blockAlgHom O D ∘ g₂)))
    (by rintro (i | i | i); exacts [hg _, h₁ _ _, fun h => h₂ i (comap_genericLocalIdeal.le h)])
  choose N z e st using fun k => st k v₀ m fun i => ne (.inr (.inl (k, i)))
  refine ⟨v₀, m, fun i => ne (.inl i), N 0, z 0, e 0, ?_⟩
  rintro (_ | k)
  · exact fun R y _ _ h => absurd h (by simp)
  refine co _ _ _ (H.ge m (e 0)) (fun h => ne (.inr (.inr (k + 1))) ((DFunLike.congr_fun (e 0) _).symm.trans (congrArg Subtype.val h)))
    (e 0 ▸ (H.gen _ m).2.2) fun R y u π pt le => ?_
  obtain ⟨y', pt', f⟩ := Num.exists_jet y (z k) (by rw [pt]; exact DFunLike.congr_fun ((e 0).trans (e k).symm))
  have le' : V (k + 1) ⊔ parallelBlockIdeal O D ≤ y'.ker := fun a h => (congrFun f a).trans (le h)
  rw [← f]
  exact st k R y' u π pt' (le_sup_right.trans le') (.inl ⟨H.hasArc hV bd _, le_sup_left.trans le'⟩)
end Input

end ArtinAllFields.EF.LocalAtP
