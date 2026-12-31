import Gln.GaussianModel.Arakelov.Digits.Syzygy
import Gln.GaussianModel.Arakelov.Digits.ArrowsToSubbundles

noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
open Fintype (card)
variable {k : Type} [CommRing k] {d l t c : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b g : X.G}

section
variable {V W : Type} [Fintype V] {m : Matrix V W X.A} {f : V → (X.prod X).A} (pure : Pure X g m) (deg : ∀ v, f v ∈ (X.prod X).deg (a, b))
include pure deg

theorem right_zero (S : Setup d X) : f ᵥ* m.map right = 0 ↔ ∀ p, (fun v => S.F.coords a (f v) p) ᵥ* m = 0 := by
  have eq (p w) : ((fun v => S.F.coords a (f v) p) ᵥ* m) w = S.F.coords a ((f ᵥ* m.map right) w) p := by simp [vecMul, dotProduct, Frame.coords]
  simp only [funext_iff, eq]
  exact ⟨fun h _ _ => by simp [h, Frame.coords], fun h w => (S.F.gather_coords (f := (f ᵥ* m.map right) w)
    (sum_mem fun v _ => mul_deg (deg v) (right_deg (pure v w)) (add_zero a) rfl)).symm.trans (by simp [Frame.gather_eq, h])⟩

theorem left_zero (S : Setup d X) : f ᵥ* m.map left = 0 ↔ ∀ q, (second (S.F.cov b q) ∘ f) ᵥ* m = 0 :=
  .trans (by simp [funext_iff, ← map_eq_zero_iff turn (Function.Involutive.injective fun _ => turn_turn) (x := (f ᵥ* m.map left) _)]; simp [vecMul, dotProduct])
    (right_zero pure (fun v => turn_deg (deg v)) S)

omit pure in
theorem square_ker {m : Matrix V W (X.prod X).A} {g} (pure : Pure (X.prod X) g m) : (∀ ω, S.square.π ω ∘ f ∈ S.square.ker m ω) ↔ f ᵥ* m = 0 := by
  simp only [Submodule.mem_comap, vecMulLinear_apply, ← Chart.vecMul]
  exact ⟨fun z => funext fun w => S.square_eq_zero (a := a + g.1) (b := b + g.2) (pure.vecMul deg w) fun ω => congrFun (z ω) w, fun z ω => z ▸ funext fun _ => map_zero _⟩
end

omit e base in
theorem mem_irr [e : Standard X] {f} (m : f ∈ X.deg g) (pos : ∀ a, 0 < e.degree g a) : f ∈ X.irr := by
  obtain ⟨p, h, rfl⟩ := Standard.mem_deg.1 m
  refine e.irr_eq.ge (Ideal.mem_map_of_mem _ (homog_induction (C := (· ∈ ∏ a, Ideal.span (MvPolynomial.X '' (e.block ⁻¹' {a})))) h (zero_mem _) (fun m c q => ?_) fun _ _ => add_mem))
  beta_reduce; rw [MvPolynomial.monomial_eq, Finsupp.prod_pow, ← prod_fiberwise univ e.block]
  refine Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun a _ => ?_)
  have := (pos a).ne'
  rw [← q, Finsupp.weight_eq_sum, Finset.sum_apply] at this
  obtain ⟨j, -, ne⟩ := exists_ne_zero_of_sum_ne_zero this
  replace ne : a = e.block j ∧ m j ≠ 0 := by simpa [Pi.single_apply] using ne
  refine Ideal.mem_of_dvd _ ((dvd_pow_self (MvPolynomial.X j) ne.2).trans (dvd_prod_of_mem (fun j => MvPolynomial.X j ^ m j) (by simp [ne.1]))) ?_
  exact Ideal.subset_span ⟨j, ne.1.symm, rfl⟩

theorem _root_.Arakelov.Digit.Resolved.rename {R I : Type} [CommRing R] {u : I → ℕ} {V W : I → Type} [∀ i, Fintype (V i)] [CardHasFewDigits u V] {N} {K : ∀ i, Submodule R (V i → R)}
    {L : ∀ i, Submodule R (W i → R)} (h : Resolved u N L) (φ : ∀ i, W i ≃ V i) (iff : ∀ i v, v ∈ K i ↔ v ∘ φ i ∈ L i) : Resolved u N K :=
  h.retract ⟨fun i => .funLeft R R (φ i), fun i => .funLeft R R (φ i).symm, 0, .index _, .index _, .zero, by simp [iff, LinearMap.funLeft, Function.comp_def, ← Pi.zero_def]⟩

theorem _root_.Arakelov.Digit.each_eq_zero {R U V W : Type} [CommRing R] {f : (V → R) →ₗ[R] W → R} {v} : each U f v = 0 ↔ ∀ z, f (v ⟨z, ·⟩) = 0 :=
  ⟨fun h z => funext fun γ => congrFun h (z, γ), fun h => funext fun q => congrFun (h q.1) q.2⟩

theorem Big.bundle (h : S.Big t a) : IsBundle (fun n => n) fun n => S.row (t * n) ((n : ℕ) • a) := ⟨fun n => Big.sheaf (h.smul n), fun α =>
  have ⟨_, tidy, eq⟩ := S.exists_jet α (u := fun n : ℕ+ => n) (.times t) (.smul .refl a) h.smul
  (Framed.top.inf .bot (S.tidy_expand α (.times t) (.smul .refl a)) tidy (by simp [eq])).congr fun _ => top_inf_eq _⟩

namespace Ample
variable (h : S.Ample t c)
include h

theorem ker_snoc {T : Fin (l + 2) → ℕ} (le : ∀ j, T j ≤ t) (hg : S.High c g) (hb : S.High c b) {n : ℕ+} {f : (Fin (l + 1) → S.F.V ((n : ℕ) • S.leg c)) → _}
    (m : ∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) : S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f ↔
      (∀ u α, S.π α ∘ (fun z => S.F.coords ((n : ℕ) • g) (f (Fin.snoc z.1 z.2)) u) ∈ S.towers (S.leg c) c (Fin.init T) n α) ∧
      ∀ z q α, S.π α ∘ second (S.F.cov ((n : ℕ) • b) q) ∘ (f <| Fin.snoc z ·) ∈ S.row (T (.last _) * n) _ α := by
  have one (u) : (∀ α, S.π α ∘ (fun z => S.F.coords ((n : ℕ) • g) (f (Fin.snoc z.1 z.2)) u) ∈ S.towers (S.leg c) c (Fin.init T) n α) ↔
      S.F.Chain (Fin.init T · * n) fun p z q => S.F.double _ ((n : ℕ) • b) (f (Fin.snoc z p)) u q := by
    have deg (z : _ × _) := S.F.coords_deg (m (Fin.snoc z.1 z.2)) u
    refine .trans ⟨fun k => ⟨_, mem_sec.2 ⟨deg, k⟩, rfl⟩, fun ⟨v, k, e⟩ => ?_⟩
      (h.lin (T := Fin.init T) (fun _ => le _) high_leg (h.large hb le_rfl) (y := S.F.coord _ fun z => S.F.coords _ (f (Fin.snoc z.1 z.2)) u))
    rw [← S.F.form_coord _ deg, ← e, S.F.form_coord _ (mem_sec.1 k).1]; exact (mem_sec.1 k).2
  simp only [one]
  refine (and_iff_right m).trans (Frame.chain_snoc.trans (and_congr_right fun k => forall_comm.trans (forall₂_congr fun z q => ?_)))
  have deg := S.F.gather_deg fun p => second_deg (m (Fin.snoc z p)) (S.F.cov _ q)
  have eq : S.F.double _ _ (S.F.gather fun p => second (S.F.cov _ q) (f (Fin.snoc z p))) = fun p u => S.F.double ((n : ℕ) • g) _ (f (Fin.snoc z p)) u q := funext₂ fun p u => by
    obtain ⟨f', ker, e⟩ := (k u).exists
    have e' (p) : S.F.cov _ u (second (S.F.cov _ q) (f (Fin.snoc z p))) = S.F.cov _ p (second (S.F.cov _ q) (f' z)) := (eval_turn ..).trans ((e p z q).symm.trans (eval_turn ..).symm)
    exact (eval_turn ..).symm.trans (.trans (congrArg _ ((S.F.second_gather ..).trans (by simp only [e', S.F.sum (second_deg (ker.1 z) _)]))) ((e' p).symm.trans (eval_turn ..)))
  simp only [mem_row, expand_gather]
  refine .trans ?_ ((Frame.link_iff (F := S.F) deg).trans (Big.mem_iff ((h.large high_leg (le _)).smul n) ((h.large hg (le _)).smul n) deg))
  rw [eq]; exact ⟨.flip, .flip⟩

set_option maxHeartbeats 600000 in
theorem exists_sheaf {T : Fin (l + 2) → ℕ} (le : ∀ j, T j ≤ t) : ∃ K : ∀ n : ℕ+, S.square.Sub _, (∀ n, IsSheaf (K n)) ∧
    (∀ {n : ℕ+} {g b f}, S.High c g → S.High c b → (f ∈ Digit.sec (K n) ((n : ℕ) • g, (n : ℕ) • b) ↔ S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f)) ∧
    ∀ ω, S.Models c ω T (K · ω) ∧ ∀ L N, S.Models c ω (Fin.init T) L → Resolved (fun n : ℕ+ => n) N L → Resolved (fun n : ℕ+ => n) (N - 1) (K · ω) := by
  have big := h.large high_leg (le (.last _))
  obtain ⟨_, G, mG, sG, kG⟩ := ((h.positive (T := Fin.init T) (fun _ => le _) high_leg).1.eventually_ker (.const 0)).exists
  obtain ⟨_, τ, mτ, sτ, kτ⟩ := (big.bundle.eventually_ker (.const 0)).exists
  have pG (n) : Pure (X.prod X) _ ((G n).map right) := fun _ _ => right_deg (mG.2 n _ _)
  have pτ (n) : Pure (X.prod X) _ ((τ n).map left) := fun _ _ => left_deg (mτ.2 n _ _)
  let φ (n : ℕ+) := (Equiv.prodComm ..).trans (Fin.snocEquiv fun _ : Fin (l + 1) => S.F.V ((n : ℕ) • S.leg c))
  obtain ⟨K, mem⟩ : ∃ K : ∀ n : ℕ+, S.square.Sub (Fin (l + 1) → S.F.V ((n : ℕ) • S.leg c)), ∀ n ω v, v ∈ K n ω ↔
      v ∘ φ n ∈ S.square.ker ((G n).map right) ω ∧ ∀ z, (v <| Fin.snoc z ·) ∈ S.square.ker ((τ n).map left) ω :=
    ⟨fun n ω => (S.square.ker ((G n).map right) ω).comap (.funLeft _ _ (φ n)) ⊓ ⨅ z, (S.square.ker ((τ n).map left) ω).comap (.funLeft _ _ (Fin.snoc z ·)),
      fun _ _ _ => and_congr_right' (Submodule.mem_iInf _)⟩
  have ker {n : ℕ+} {g b} {f : _ → _} (hg : S.High c g) (hb : S.High c b) (m : ∀ z, f z ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b)) : S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f ↔
      (fun z => f (Fin.snoc z.1 z.2)) ᵥ* (G n).map right = 0 ∧ ∀ z, (f <| Fin.snoc z ·) ᵥ* (τ n).map left = 0 := by
    rw [h.ker_snoc le hg hb m, ← kG, ← kτ, right_zero (mG.2 n) (fun _ => m _) S]
    exact and_congr (forall_congr' fun _ => Digit.ker_iff (mG.2 n) fun _ => S.F.coords_deg (m _) _)
      (forall_congr' fun z => .trans (forall_congr' fun _ => Digit.ker_iff (mτ.2 n) fun _ => second_deg (m _) _) (left_zero (mτ.2 n) (fun _ => m _) S).symm)
  have sec {n : ℕ+} {g b f} (hg : S.High c g) (hb : S.High c b) : f ∈ Digit.sec (K n) ((n : ℕ) • g, (n : ℕ) • b) ↔ S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f :=
    mem_sec.trans <| and_congr_right fun m => .trans (by
      simp only [mem, forall_and]; exact and_congr (square_ker (fun _ => m _) (pG n)) (forall_comm.trans (forall_congr' fun _ => square_ker (fun _ => m _) (pτ n))))
      ((ker hg hb m).symm.trans (and_iff_right m))
  refine ⟨K, fun n α β g v m k => ?_, sec, fun ω => ⟨⟨fun hg hb k => (mem_sec.1 ((sec hg hb).2 k)).2 ω, ?_⟩, fun L N model res => ?_⟩⟩
  · simp only [mem] at k ⊢
    exact (IsSheaf.bot.comap (pG n) α β g _ (fun _ => m _) k.1).and (eventually_all.2 fun z => IsSheaf.bot.comap (pτ n) α β g _ (fun _ => m _) (k.2 z))
  · refine (S.square.chart ω).exists_pow.exists.imp fun N cancel n g b f hg hb m k => (ker (hg.chart _ _) (hb.chart _ _) fun z => square_mul ω (m z) N).2 ?_
    have key {V W : Type} [Fintype V] {M : Matrix V W _} {g} (pure : Pure (X.prod X) g M) (φ : V → _) (z : S.square.π ω ∘ f ∘ φ ∈ S.square.ker M ω) :
        ((S.square.s ω).val ^ (N * n) • f ∘ φ) ᵥ* M = 0 := (smul_vecMul ..).trans <| funext fun w => eq_zero_of_zero_dvd
      (cancel _ _ (pure.vecMul (fun v => m (φ v)) w) (congrFun ((Chart.vecMul ..).trans z) w) ▸ mul_dvd_mul_right (pow_dvd_pow _ (Nat.le_mul_of_pos_right N n.pos)) _)
    exact ((mem ..).1 k).imp (key (pG n) _) fun h z => key (pτ n) _ (h z)
  have eG (n) : ((G n).map right).map (S.square.π ω) = ((G n).map (S.π ω.2)).map (S.inr ω) := Matrix.ext fun _ _ => S.π_right ..
  have eτ (n) : ((τ n).map left).map (S.square.π ω) = ((τ n).map (S.π ω.1)).map (S.inl ω) := Matrix.ext fun _ _ => S.π_left ..
  obtain ⟨s, tidy, split⟩ := sG ω.2; obtain ⟨s', -, split'⟩ := sτ ω.1
  obtain ⟨framed, span⟩ := kernel_map (S.inr ω) (mG.1.map (S.π ω.2)) tidy split
  refine (h.step ω (fun _ => le _) model res (le (.last _)) framed fun n => kG n ▸ le_antisymm (span n) (Submodule.span_le.2 ?_)).rename φ fun n v =>
    (mem ..).trans (and_congr (by rw [← eG]; rfl) (.trans (forall_congr' fun z => ?_) each_eq_zero.symm))
  · rintro _ ⟨v, z, rfl⟩
    exact funext fun w => ((S.inr ω).map_vecMul _ v w).symm.trans ((congrArg _ (congrFun z w)).trans (map_zero _))
  · exact .trans (by rw [← eτ]; rfl) (S.row_iff ω (big.smul n) (SetLike.ext_iff.1 (congrFun (kτ n) ω.1)) (s' n) (split' n) (v <| Fin.snoc z ·))

theorem eventually_bundle : ∀ᶠ l : ℕ in atTop, ∀ T : Fin (l + 2) → ℕ, (∀ j, T j ≤ t) → ∃ K : ∀ n : ℕ+, S.square.Sub (Fin (l + 1) → S.F.V ((n : ℕ) • S.leg c)), IsBundle (fun n => n) K ∧
    ∀ {n : ℕ+} {g b f}, S.High c g → S.High c b → (f ∈ Digit.sec (K n) ((n : ℕ) • g, (n : ℕ) • b) ↔ S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f) := by
  choose N res using S.exists_resolved (u := fun n : ℕ+ => n)
  have key (ω l) (T : Fin (l + 1) → ℕ) (le : ∀ j, T j ≤ t) : ∃ K, S.Models c ω T K ∧ Resolved (fun n : ℕ+ => n) (N ω - l) K := by
    induction l with
    | zero => exact h.first ω (le 0) (res ω)
    | succ l ih => exact have ⟨_, _, _, p⟩ := h.exists_sheaf le; have ⟨_, a, b⟩ := ih (Fin.init T) fun _ => le _; ⟨_, (p ω).1, (p ω).2 _ _ a b⟩
  refine (eventually_all.2 fun ω => eventually_ge_atTop (N ω)).mono fun l long T le => ?_
  obtain ⟨K, sheaf, sec, p⟩ := h.exists_sheaf le
  exact ⟨K, ⟨sheaf, fun ω => have ⟨_, a, b⟩ := key ω l (Fin.init T) fun _ => le _; (p ω).2 _ 0 a (Nat.sub_eq_zero_of_le (long ω) ▸ b)⟩, sec⟩

end Ample

variable {U W : ℕ+ → Type} [∀ n, Fintype (U n)] [CardHasFewDigits (fun n : ℕ+ => n) U] {T : Fin (l + 1) → ℕ}

variable (S) in
structure Spans (c r : ℕ) (T : Fin (l + 1) → ℕ) (f : ∀ n : ℕ+, Matrix (U n) (Fin l → S.F.V ((n : ℕ) • S.leg c)) (X.prod X).A) : Prop where
  maps : Maps (X.prod X) (fun n => n) (fun n : ℕ+ => ((n : ℕ) • r • S.x.deg, (n : ℕ) • r • S.x.deg)) f
  mem {n : ℕ+} {g b : X.G} {y : _} (p : U n) : S.High c g → S.High c b → y ∈ (X.prod X).deg ((n : ℕ) • g, (n : ℕ) • b) →
    S.F.Ker (T · * n) ((n : ℕ) • (g + r • S.x.deg)) ((n : ℕ) • (b + r • S.x.deg)) (y • f n p)
  out : ∃ m : ℕ, ∀ {J : Type} (n : J → ℕ+) {g b v}, Above m 0 g → Above m 0 b → S.High c g → S.High c b → Digits₁ (n ·) v →
    (∀ j, S.F.Ker (T · * n j) ((n j : ℕ) • (g + r • S.x.deg)) ((n j : ℕ) • (b + r • S.x.deg)) (v j)) →
    ∃ y, Digits₁ (n ·) y ∧ ∀ j, (∀ p, y j p ∈ (X.prod X).deg ((n j : ℕ) • g, (n j : ℕ) • b)) ∧ y j ᵥ* f (n j) = v j

theorem box_irr (S : Setup d X) (j) : (box S.x S.x).val j ∈ (X.prod X).irr.radical := Ideal.le_radical (mem_irr ((box S.x S.x).mem j) (Sum.rec S.pos S.pos))

theorem exists_spans {K : ∀ n : ℕ+, S.square.Sub (Fin l → S.F.V ((n : ℕ) • S.leg c))} (h : IsBundle (fun n => n) K)
    (sec : ∀ {n : ℕ+} {g b f}, S.High c g → S.High c b → (f ∈ Digit.sec (K n) ((n : ℕ) • g, (n : ℕ) • b) ↔ S.F.Ker (T · * n) ((n : ℕ) • g) ((n : ℕ) • b) f)) :
    ∃ (r : ℕ) (f : ∀ n : ℕ+, Matrix (S.square.ι × (Fin l → S.F.V ((n : ℕ) • S.leg c))) _ _), S.Spans c r T f ∧ Splits (fun n => n) S.square f := by
  classical
  let := LinearOrder.lift' _ (Fintype.equivFin (S.σ × S.σ)).injective
  have := base.principal
  obtain ⟨r, f, maps, split, range⟩ := (h.eventually_range (.const 0)).exists
  simp only [zero_add] at maps
  obtain ⟨w, inv⟩ := (split.inverses maps S.box_irr).exists
  obtain ⟨m, regular⟩ := exists_regular (box S.x S.x) (Sum.rec (S.pos · |>.le) (S.pos · |>.le))
  let q := card (S.σ × S.σ) * w
  obtain ⟨M, big⟩ := (eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (m + e.degree (q • S.x.deg) j)).exists
  refine ⟨r, f, ⟨maps, fun {n _ _ y} p hg hb deg => (sec (hg.add (S.nonneg r)) (hb.add (S.nonneg r))).1 (mem_sec.2 ⟨fun z => ?_, fun ω => ?_⟩), M, fun {J} n g b v ag ab hg hb hv ker => ?_⟩, split⟩
  · exact mul_deg (a' := (n : ℕ) • r • S.x.deg) (b' := (n : ℕ) • r • S.x.deg) deg (maps.2 n p z)
  · exact range n ▸ ⟨Pi.single p (S.square.π ω y), (single_vecMul ..).trans (funext fun _ => (map_mul ..).symm)⟩
  have low {g} (h : Above M 0 g) (r : ℕ) (j) : m ≤ e.degree (g - q • S.x.deg + r • S.x.deg) j := by
    have := h j; have := S.nonneg r j; have := big j
    simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Nat.cast_zero] at *; linarith
  have mem (j) := mem_sec.1 ((sec (hg.add (S.nonneg r)) (hb.add (S.nonneg r))).2 (ker j))
  let A : (X.prod X).G := (g, b)
  have lift {v} := (regular n (fun _ => Unit) (a := A - q • (box S.x S.x).deg) (Sum.rec (by simpa only [zero_smul, add_zero] using! low ag 0) (by simpa only [zero_smul, add_zero] using! low ab 0))).lift
    (𝒜 := S.square) (v := v) (f := (f <| n ·)) (e := r • (box S.x S.x).deg) (regular n _ (Sum.rec (low ag r) (low ab r)))
    ⟨⟨inv.1.1.comp n, fun _ => inv.1.2 _⟩, fun j => have ⟨_, m, e⟩ := inv.2 j; ⟨_, ⟨m.1.comp n, fun _ => m.2 _⟩, fun _ => e _⟩⟩ S.box_irr (le_refl q)
  rw [sub_add_cancel] at lift
  obtain ⟨y, hy, eq⟩ := lift (v := fun j p => v j p.2) ⟨.of fun _ _ => hv.seq .., fun j p => (mem j).1 p.2⟩ fun j _ => range _ ▸ (mem j).2
  exact ⟨fun j p => y j ((), p), .of fun _ _ => hy.1.seq .., fun j => ⟨fun _ => hy.2 j _, funext fun z => congrFun₂ eq j ((), z)⟩⟩

variable {r : ℕ} {f : ∀ n : ℕ+, Matrix (U n) (Fin l → S.F.V ((n : ℕ) • S.leg c)) (X.prod X).A}

omit [CardHasFewDigits (fun n : ℕ+ => n) U] in
theorem Spans.flip (h : S.Spans c r T f) : S.Spans c r (T ∘ Fin.rev) fun n => ((f n).map turn).submatrix id (· ∘ Fin.rev) := by
  refine ⟨⟨(h.1.1.map turn).submatrix _ _, fun n _ _ => turn_deg (h.1.2 n _ _)⟩, fun p hg hb m => ?_, h.out.imp fun m H J n g b v ag ab hg hb hv ker => ?_⟩
  · convert (h.mem p hb hg (turn_deg m)).flip using 1 <;> ext <;> simp
  obtain ⟨y, hy, p⟩ := H n (v := fun j z => turn (v j (z ∘ Fin.rev))) ab ag hb hg (.of fun _ _ => (hv.seq ..).map _) fun j => by simpa only [Function.comp_def, Fin.rev_rev] using (ker j).flip
  exact ⟨fun j p => turn (y j p), .of fun _ _ => (hy.seq ..).map _, fun j => ⟨fun _ => turn_deg ((p j).1 _),
    funext fun z => by simpa [vecMul, dotProduct, Function.comp_def] using congrArg turn (congrFun (p j).2 (z ∘ Fin.rev))⟩⟩

theorem Spans.count [∀ n, Fintype (W n)] [CardHasFewDigits (fun n : ℕ+ => n) W] {f : ∀ n, Matrix (U n) (W n) _} (φ : ∀ n, _ ≃ W n) (h : S.Spans c r T fun n => (f n).submatrix id (φ n))
    (ample : S.Ample t c) (le : ∀ j, T j ≤ t) (hU : ∃ C, ∀ n : ℕ+, card (U n) ≤ C * n ^ (l * d)) {p q : X.G × X.G}
    (hp : p = (a - r • S.x.deg, b - r • S.x.deg)) (hq : q = (a, b)) (g) : ∀ᶠ m : ℕ in atTop, ∀ᶠ w in S.joint,
      letI A := Arrow.push (X := X) (Y := X) ⟨p, q, f⟩ S.F (g + m • S.x.deg)
      A.Fits S.x w.T w.c (l * d + d) ∧ w.ν (l * d + d) A = w.val (l * d + d) fun n => ⟨S.towers (g + a + m • S.x.deg) c T n, (n : ℕ) • b⟩ := by
  classical
  subst hp hq
  obtain ⟨M, out⟩ := h.out
  have large (g) : ∀ᶠ m : ℕ in atTop, Above M 0 (g + m • S.x.deg) ∧ S.High c (g + m • S.x.deg) :=
    (eventually_le S.pos g _).and ((eventually_le S.pos (g - S.leg c) 0).mono fun _ h => by rwa [sub_add_eq_add_sub] at h)
  refine (large (g + (a - r • S.x.deg))).mono fun m p => ?_
  rw [add_right_comm] at p
  suffices ∀ a a' a'', Above M 0 a ∧ S.High c a → a + r • S.x.deg = a' → a' = a'' → ∀ᶠ w in S.joint,
      letI A : Arrow X := ⟨b - r • S.x.deg, b, fun n : ℕ+ => Matrix.comp _ _ _ _ _ ((f n).map (S.F.push ((n : ℕ) • a) ((n : ℕ) • a')))⟩
      A.Fits S.x w.T w.c (l * d + d) ∧ w.ν (l * d + d) A = w.val (l * d + d) fun n => ⟨S.towers a'' c T n, (n : ℕ) • b⟩ from this _ _ _ p (by dsimp only; module) (add_right_comm ..)
  rintro a _ _ ⟨aa, ha⟩ rfl rfl
  have ha' := ha.add (S.nonneg r)
  let ψ (n : ℕ+) := (φ n).prodCongr (.refl (S.F.V ((n : ℕ) • (a + r • S.x.deg))))
  have bundle := ((ample.positive le ha').rename ψ).1
  obtain ⟨F, eF⟩ : ∃ F, F = fun n : ℕ+ => Matrix.comp _ _ _ _ _ ((f n).map (S.F.push ((n : ℕ) • a) ((n : ℕ) • (a + r • S.x.deg)))) := ⟨_, rfl⟩
  have entry (n p q) : F n p q = S.F.coords _ (left (S.F.vec _ p.2) * f n p.1 q.1) q.2 := eF ▸ rfl
  have maps := h.1.submatrix (fun _ => id) (φ · |>.symm)
  simp only [submatrix_submatrix, Equiv.self_comp_symm, Function.comp_id, submatrix_id_id] at maps
  obtain ⟨j, ⟨ab, hb⟩, E, mE, sE, range⟩ := ((large 0).and (bundle.eventually_range (.smul .refl (r • S.x.deg)))).exists
  have big := ample.large (hb.add (S.nonneg r)) le_rfl
  have into (n α v) : S.𝒜.lin α (F n) v ∈ S.rename (ψ n) (S.towers _ c T n) α := lin_mem (fun p => by
    obtain ⟨u, deg, unit⟩ := S.𝒜.unit α _ (ab.smul n).nonneg
    refine (Submodule.smul_mem_iff_of_isUnit _ unit).1 (Submodule.mem_comap.2 ?_)
    convert (mem_sec.1 ((ample.sec le ha' big).2 ⟨_, h.mem p.1 ha hb (mul_deg (left_deg (S.F.vec_mem _ p.2)) (right_deg deg)), rfl⟩)).2 α using 1
    ext; simp [entry, ψ, Frame.coords, mul_right_comm _ (right u), mul_comm (S.π α u)]) v
  choose v ker co using fun i : Σ n : ℕ+, S.𝒜.ι × W n × S.F.V ((n : ℕ) • (a + r • S.x.deg)) =>
   (ample.sec le ha' big).1 (sec_rename.1 (mem_sec.2 ⟨fun z => by convert mE.2 i.1 i.2 z using 2; module,
    fun α => (congrFun (range i.1) α).le ⟨Pi.single i.2 1, single_one_vecMul ..⟩⟩ : E i.1 i.2 ∈ sec (S.rename (ψ i.1) _) _))
  obtain ⟨y, hy, spec⟩ := out Sigma.fst aa ab ha hb (S.digits_of_coords (ker · |>.1) ((congrArg _ (funext co)).mpr (.of fun _ _ => mE.1.seq ..))) ker
  let Y (n) : Matrix _ (U n × _) X.A := .of fun i p => S.F.coords ((n : ℕ) • a) (y ⟨n, i⟩ p.1) p.2
  have mul (n) : Y n * F n = E n := funext fun i => funext <| (ψ n).surjective.forall.2 fun z => .trans (by
    rw [← (spec _).2, mul_apply, Fintype.sum_prod_type]
    refine .trans (sum_congr rfl fun p _ => ?_) (map_sum ..).symm
    conv_rhs => rw [← S.F.gather_coords ((spec ⟨n, i⟩).1 p)]
    simp only [Frame.gather_eq, sum_mul, map_sum, mul_right_comm _ (right _), eval_right, entry]
    exact sum_congr rfl fun _ _ => mul_comm ..) (congrFun (co ⟨n, i⟩) z)
  have eq (n) : S.𝒜.range (F n) = S.rename (ψ n) (S.towers _ c T n) :=
    le_antisymm (fun α _ ⟨v, e⟩ => e ▸ into n α v) (range n ▸ mul n ▸ fun α _ ⟨v, e⟩ => ⟨_, (Atlas.lin_mul ..).symm.trans e⟩)
  have split : S.Split (fun n => n) (b - r • S.x.deg) b F := ⟨⟨eF ▸ .of fun _ _ _ => S.F.push_digits _ _ (.smul .refl _) (.smul .refl _) (maps.1.seq ..),
    fun n p q => entry .. ▸ S.F.coords_deg (mul_deg (left_deg (S.F.vec_mem _ p.2)) (maps.2 n p.1 q.1) rfl) _⟩, fun α => have ⟨s, tidy, e⟩ := sE α
      ⟨fun n => S.𝒜.lin α (Y n) ∘ₗ s n, (Tidy.vecMul (.map (.of fun e i _ => S.F.coords_digits _ (.smul .refl _) (hy.seq (fun j => ⟨e j, i j⟩) _)) _)).comp tidy, fun n v => by
        obtain ⟨u, k⟩ := (congrFun (range n) α).ge (into n α v)
        rw [LinearMap.comp_apply, ← Atlas.lin_mul, mul, ← k, e]⟩⟩
  have size {V : ℕ+ → Type} [∀ n, Fintype (V n)] (g) : (∃ C, ∀ n : ℕ+, card (V n) ≤ C * n ^ (l * d)) → ∃ C, ∀ n : ℕ+, card (V n × S.F.V ((n : ℕ) • g)) ≤ C * n ^ (l * d + d) :=
    fun ⟨C, x⟩ => have ⟨B, y⟩ := S.size_leg g; ⟨C * B, fun n => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (x n) (y n)).trans_eq (by ring))⟩
  filter_upwards [split.count (size _ hU) (size _ (by simpa only [← Fintype.card_congr (φ _)] using S.size_legs _ l)),
    tendsto_joint.eventually (count_equiv (b := b) ψ bundle (ample.positive le ha').1 .refl fun _ _ _ => .rfl)] with w x y
  simp only [eq] at x
  exact eF ▸ x.imp_right (·.trans (@y _ id (.of_forall fun _ => rfl) ⟨(size (V := W) _ (by simpa only [← Fintype.card_congr (φ _)] using S.size_legs _ l)).imp fun _ => .of_forall⟩))

end Arakelov.Digit.Setup
