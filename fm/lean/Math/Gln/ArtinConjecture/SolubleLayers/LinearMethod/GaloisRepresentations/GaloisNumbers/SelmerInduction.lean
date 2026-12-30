import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
noncomputable section
namespace ArtinSoluble.L.Rep.Point
open Matrix Module LinearMap
open MvPolynomial (eval)
variable {k X α σ : Type} [Field k] [AddCommGroup X] [Module k X] [DecidableEq α] [Fintype σ] {r : ℕ}

variable (k X α σ r) in
structure Walk where
  C : Bool → Finset α → Submodule k X
  ok : Finset α → Prop
  loc : Bool → X →ₗ[k] σ → k
  (s f : Bool → α → X →ₗ[k] k)
  pos : 0 < r
  card : Fintype.card σ = 2 * r
  empty : ok ∅
  [fd : ∀ b J, FiniteDimensional k (C b J)]
  dim : ∀ b {J}, ok J → r + J.card ≤ finrank k (C b J)
  recip : ∀ {J}, ok J → ∀ h ∈ C true J, ∀ h' ∈ C false J,
    loc true h ⬝ᵥ loc false h' + ∑ q ∈ J, (s true q h * f false q h' - f true q h * s false q h') = 0
  lower : ∀ {b J q h}, q ∉ J → ok (insert q J) → (h ∈ C b J ↔ h ∈ C b (insert q J) ∧ s b q h = 0)
  dense : ∀ {J}, ok J → ∀ (I : Bool → Type) [∀ b, Fintype (I b)] (h : ∀ b, I b → X), (∀ b i, h b i ∈ C b J) →
    (∀ b, LinearIndependent k (h b)) → ∀ P : MvPolynomial (Σ b, I b) k, P ≠ 0 →
    ∃ q ∉ J, ok (insert q J) ∧ eval (fun i => f i.1 q (h i.1 i.2)) P ≠ 0

namespace Walk
attribute [instance] fd
variable (w : Walk k X α σ r) {b : Bool} {J T : Finset α} {q : α} {h h' : X}

def sel (b : Bool) (T J : Finset α) : Submodule k X := w.C b T ⊓ ker (LinearMap.pi fun q : J => w.f b q)

instance : FiniteDimensional k (w.sel b T J) := Submodule.finiteDimensional_inf_left _ _

abbrev strict (b : Bool) (J : Finset α) : Submodule k X := w.sel b J J ⊓ ker (w.loc b)

abbrev N (J : Finset α) : Submodule k (σ → k) := (w.sel true J J).map (w.loc true)

structure Good (J : Finset α) : Prop where
  ok : w.ok J
  bot : ∀ b, w.strict b J = ⊥

theorem mem_selmer_iff : h ∈ w.sel b T J ↔ h ∈ w.C b T ∧ ∀ q ∈ J, w.f b q h = 0 := by simp [sel, funext_iff]

theorem rank_nullity {Y : Type} [AddCommGroup Y] [Module k Y] (C : Submodule k X) [FiniteDimensional k C] (f : X →ₗ[k] Y) :
    finrank k (C.map f) + finrank k ↥(C ⊓ ker f) = finrank k C := by
  rw [← (f ∘ₗ C.subtype).finrank_range_add_finrank_ker, range_comp, C.range_subtype, ker_comp, ← C.map_comap_subtype,
    Submodule.finrank_map_subtype_eq]

theorem le_finrank_inf (C : Submodule k X) [FiniteDimensional k C] (f : X →ₗ[k] σ → k) :
    finrank k C ≤ finrank k ↥(C ⊓ ker f) + Fintype.card σ := by
  linarith [rank_nullity C f, (C.map f).finrank_le, finrank_fintype_fun_eq_card k (η := σ)]

theorem le_finrank_selmer_add_card (hT : w.ok T) (b J) : r + T.card ≤ finrank k (w.sel b T J) + J.card :=
  (w.dim b hT).trans (Fintype.card_coe J ▸ le_finrank_inf _ _)

theorem sum_zero {T'} (hh : h ∈ w.sel true T J) (hh' : h' ∈ w.sel false T' J) :
    ∑ q ∈ J, (w.s true q h * w.f false q h' - w.f true q h * w.s false q h') = 0 :=
  Finset.sum_eq_zero fun q hq => by simp [(w.mem_selmer_iff.1 hh).2 q hq, (w.mem_selmer_iff.1 hh').2 q hq]

theorem mem_insert : h ∈ w.sel b T (insert q J) ↔ h ∈ w.sel b T J ∧ w.f b q h = 0 := by
  simp only [mem_selmer_iff, Finset.forall_mem_insert]; tauto

section
variable (hq : q ∉ J) (o : w.ok (insert q J))
include hq o

theorem lower' : h ∈ w.sel b J J ↔ h ∈ w.sel b (insert q J) J ∧ w.s b q h = 0 := by
  simp only [mem_selmer_iff, w.lower hq o]; tauto

theorem recip_one (hh : h ∈ w.sel b (insert q J) J) (hh' : h' ∈ w.sel (!b) J J) :
    w.s b q h * w.f (!b) q h' = cond b (-1) 1 * w.loc b h ⬝ᵥ w.loc (!b) h' := by
  obtain ⟨a, c⟩ := (w.lower' hq o).1 hh'
  cases b <;> simp only [Bool.not_false, Bool.not_true, cond] at a c ⊢
  · have := w.recip o _ a.1 _ hh.1
    rw [Finset.sum_insert hq, w.sum_zero a hh, c, dotProduct_comm] at this
    linear_combination -this
  · have := w.recip o _ hh.1 _ a.1
    rw [Finset.sum_insert hq, w.sum_zero hh a, c] at this
    linear_combination this

theorem strict_le (H : ∀ b, ∃ h ∈ w.sel b J J, w.f b q h ≠ 0) (b) : w.strict b (insert q J) ≤ w.strict b J := fun h ⟨hh, h0⟩ => by
  obtain ⟨h', a, n⟩ := H !b
  have hh := (w.mem_insert.1 hh).1
  exact ⟨(w.lower' hq o).2 ⟨hh, by simpa [n, mem_ker.1 h0] using w.recip_one hq o hh a⟩, h0⟩
end

theorem exists_good : ∃ J, w.Good J := by
  obtain ⟨J, hJ, min⟩ := (measure fun J => ∑ b, finrank k (w.strict b J)).wf.has_min {J | w.ok J} ⟨∅, w.empty⟩
  have : ∀ b, ∃ h ∈ w.sel b J J, h ≠ 0 ∧ (w.strict b J ≠ ⊥ → h ∈ w.strict b J) := fun b => by
    by_cases H : w.strict b J = ⊥
    · obtain ⟨h, a, n⟩ := (w.sel b J J).ne_bot_iff.1 fun e => by linarith [Submodule.finrank_eq_zero.2 e, w.le_finrank_selmer_add_card hJ b J, w.pos]
      exact ⟨h, a, n, fun n => (n H).elim⟩
    · obtain ⟨h, a, n⟩ := (Submodule.ne_bot_iff _).1 H
      exact ⟨h, a.1, n, fun _ => a⟩
  choose h h1 h2 h3 using this
  obtain ⟨q, hq, o, n⟩ := w.dense hJ (fun _ => Unit) (fun b _ => h b) (fun b _ => (h1 b).1) (fun b => by simpa using h2 b)
    (∏ b, .X ⟨b, ()⟩) (by simp)
  simp only [map_prod, MvPolynomial.eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at n
  have le := w.strict_le hq o fun b => ⟨_, h1 b, n b⟩
  exact ⟨J, hJ, fun b => by_contra fun H => min _ o (Finset.sum_lt_sum (fun b _ => Submodule.finrank_mono (le b))
    ⟨b, Finset.mem_univ _, Submodule.finrank_lt_finrank_of_lt ((le b).lt_of_not_ge fun e => n b (w.mem_insert.1 (e (h3 b H)).1).2)⟩)⟩

variable {w}

theorem Good.eq_zero (g : w.Good J) (hh : h ∈ w.sel b J J) (h0 : w.loc b h = 0) : h = 0 := (g.bot b).le ⟨hh, h0⟩

theorem Good.perp (g : w.Good J) : finrank k (w.sel true J J) = r ∧ finrank k (w.N J) = r ∧
    ∀ y, (∀ h ∈ w.sel false J J, y ⬝ᵥ w.loc false h = 0) → y ∈ w.N J := by
  let B := (dotProductBilin k k).compl₂ (w.loc false ∘ₗ (w.sel false J J).subtype)
  have h1 := Tate.finrank_ker_flip B
  rw [(ker_eq_bot' (f := B.flip)).2 fun h H => Subtype.ext (g.eq_zero h.2 (dotProduct_eq_zero _ fun y =>
    (dotProduct_comm _ _).trans (LinearMap.congr_fun H y))), finrank_bot, finrank_fintype_fun_eq_card, w.card] at h1
  have le : w.N J ≤ ker B := by
    rintro _ ⟨h, hh, rfl⟩
    refine LinearMap.ext fun h' => ?_
    have := w.recip g.ok h hh.1 h' h'.2.1
    rwa [w.sum_zero hh h'.2, add_zero] at this
  have h2 : finrank k (w.N J) + finrank k (w.strict true J) = _ := rank_nullity _ _
  rw [g.bot, finrank_bot] at h2
  have h3 := Submodule.finrank_mono le
  have h4 := w.le_finrank_selmer_add_card g.ok true J
  have h5 := w.le_finrank_selmer_add_card g.ok false J
  exact ⟨by omega, by omega, fun y hy => (Submodule.eq_of_le_of_finrank_le le (by omega)).ge (LinearMap.ext fun h => hy h h.2)⟩

theorem Good.step (g : w.Good J) (hq : q ∉ J) (o : w.ok (insert q J)) {z : Bool → σ → k}
    (hz : ∀ b, ∀ h ∈ w.sel b J J, w.f b q h = z b ⬝ᵥ w.loc b h) (H : ∀ b, ∃ h ∈ w.sel b J J, w.f b q h ≠ 0) :
    w.Good (insert q J) ∧ (∀ y ∈ w.N J, z true ⬝ᵥ y = 0 → y ∈ w.N (insert q J)) ∧ z false ∈ w.N J ⊔ w.N (insert q J) := by
  refine ⟨⟨o, fun b => le_bot_iff.1 (g.bot b ▸ w.strict_le hq o H b)⟩, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩ h0
    exact ⟨h, w.mem_insert.2 ⟨((w.lower' hq o).1 hh).1, (hz _ h hh).trans h0⟩, rfl⟩
  obtain ⟨h, hh, hs, hf⟩ : ∃ h ∈ w.sel true (insert q J) J, w.s true q h = -1 ∧ w.f true q h = 0 := by
    obtain ⟨h, hh, n⟩ := SetLike.not_le_iff_exists.1 fun e : w.sel true (insert q J) J ≤ w.sel true J J => by
      linarith [Submodule.finrank_mono e, g.perp.1, w.le_finrank_selmer_add_card o true J, Finset.card_insert_of_notMem hq]
    have n : w.s true q h ≠ 0 := fun e => n ((w.lower' hq o).2 ⟨hh, e⟩)
    obtain ⟨h₀, a, n₀⟩ := H true
    rw [w.lower' hq o] at a
    exact ⟨(w.s true q h)⁻¹ • ((w.f true q h / w.f true q h₀) • h₀ - h),
      Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ a.1) hh), by simp [a.2, n], by simp [n₀]⟩
  refine Submodule.mem_sup.2 ⟨_, g.perp.2.2 _ fun h' hh' => ?_, _, ⟨h, w.mem_insert.2 ⟨hh, hf⟩, rfl⟩, sub_add_cancel _ _⟩
  simpa [hs, hz _ _ hh', sub_eq_zero] using w.recip_one hq o hh hh'

variable [DecidableEq σ]

theorem exists_dot (f : (σ → k) →ₗ[k] k) : ∃ d : σ → k, ∀ y, d ⬝ᵥ y = f y :=
  ((dotProductEquiv k σ).surjective f).imp fun _ h => LinearMap.congr_fun h

theorem Good.dense (g : w.Good J) (z₀ : Bool → σ → k) : ∃ (I : Type) (z : Bool → σ → MvPolynomial I k) (t₀ : I → k),
    (∀ b, eval t₀ ∘ z b = z₀ b) ∧ ∀ P, eval t₀ P ≠ 0 → ∃ q ∉ J, w.ok (insert q J) ∧ ∃ t, eval t P ≠ 0 ∧
      ∀ b, ∀ h ∈ w.sel b J J, w.f b q h = (eval t ∘ z b) ⬝ᵥ w.loc b h := by
  have B := fun b => finBasis k (w.sel b J J)
  have : ∀ b i, ∃ d : σ → k, ∀ j, d ⬝ᵥ w.loc b (B b j) = if j = i then 1 else 0 := fun b i => by
    obtain ⟨f, hf⟩ := (w.loc b ∘ₗ (w.sel b J J).subtype).exists_leftInverse_of_injective
      (ker_eq_bot'.2 fun h H => Subtype.ext (g.eq_zero h.2 H))
    have hf : ∀ h : w.sel b J J, f (w.loc b h) = h := LinearMap.congr_fun hf
    exact (exists_dot ((B b).coord i ∘ₗ f)).imp fun d hd j => by simp [hd, hf, Finsupp.single_apply]
  choose d hd using this
  obtain ⟨z, hz⟩ : ∃ z : Bool → σ → MvPolynomial (Σ b, Fin (finrank k (w.sel b J J))) k,
      ∀ t b, eval t ∘ z b = z₀ b + ∑ i, (t ⟨b, i⟩ - z₀ b ⬝ᵥ w.loc b (B b i)) • d b i :=
    ⟨fun b a => .C (z₀ b a) + ∑ i, (.X ⟨b, i⟩ - .C (z₀ b ⬝ᵥ w.loc b (B b i))) * .C (d b i a), fun t b => by ext; simp⟩
  refine ⟨_, z, fun i => z₀ i.1 ⬝ᵥ w.loc i.1 (B i.1 i.2), fun b => by simp [hz], fun P hP => ?_⟩
  obtain ⟨q, hq, o, n⟩ := w.dense g.ok _ (fun b i => B b i) (fun b i => (B b i).2.1)
    (fun b => (B b).linearIndependent.map' _ (Submodule.ker_subtype _)) P fun e => hP (by rw [e, map_zero])
  refine ⟨q, hq, o, _, n, fun b h hh => ?_⟩
  refine LinearMap.congr_fun (f := w.f b q ∘ₗ (w.sel b J J).subtype)
    (g := dotProductBilin k k _ ∘ₗ w.loc b ∘ₗ (w.sel b J J).subtype) ((B b).ext fun j => ?_) ⟨h, hh⟩
  simp [hz, hd]

theorem exists_poly {I : Type} (P : MultilinearMap k (fun _ : Fin r => σ → k) k) (y : Fin r → σ → MvPolynomial I k) :
    ∃ F, ∀ t, eval t F = P fun i => eval t ∘ y i := by
  refine ⟨∑ a : Fin r → σ, (∏ i, y i (a i)) * .C (P fun i => Pi.single (a i) 1), fun t => ?_⟩
  rw [funext fun i => pi_eq_sum_univ' (eval t ∘ y i), P.map_sum]
  simp [P.map_smul_univ]

variable (w) in
theorem vanish (P : MultilinearMap k (fun _ : Fin r => σ → k) k) (hP : ∀ J, w.Good J → ∀ y, (∀ i, y i ∈ w.N J) → P y = 0) (y) : P y = 0 := by
  suffices ∀ (s : Finset (Fin r)) J, w.Good J → ∀ y, (∀ i ∉ s, y i ∈ w.N J) → P y = 0 from
    let ⟨J, g⟩ := w.exists_good; this .univ J g y (by simp)
  refine Finset.induction (by simpa only [Finset.notMem_empty, not_false_iff, true_implies] using hP) fun j s _ ih J g y hy => ?_
  replace ih {J} (g : w.Good J) {y : Fin r → σ → k} (hy : ∀ i ∉ insert j s, y i ∈ w.N J) {a} (ha : a ∈ w.N J) :
      P (Function.update y j a) = 0 := ih J g _ fun i hi => by
    rw [Function.update_apply]; split
    exacts [ha, hy i (by simp [*])]
  by_contra n
  obtain ⟨h', hh', n'⟩ : ∃ h ∈ w.sel false J J, y j ⬝ᵥ w.loc false h ≠ 0 := by
    by_contra! H; exact n (by simpa using ih g hy (g.perp.2.2 _ H))
  obtain ⟨a, ha, d, d1, d0⟩ : ∃ a ∈ w.N J, ∃ d : σ → k, d ⬝ᵥ a = 1 ∧ ∀ i ≠ j, d ⬝ᵥ y i = 0 := by
    obtain ⟨a, ha, n⟩ := SetLike.not_le_iff_exists.1 fun e : w.N J ≤ .span k (.range fun i : {i // i ≠ j} => y i) => by
      have := (Submodule.finrank_mono e).trans (finrank_range_le_card _)
      have := w.pos
      simp [g.perp.2.1] at *; omega
    obtain ⟨f, f0, f1⟩ := LinearMap.exists_extend_of_notMem 0 n (1 : k)
    obtain ⟨d, hd⟩ := exists_dot f
    exact ⟨a, ha, d, (hd a).trans f1, fun i hi => (hd _).trans (LinearMap.congr_fun f0 ⟨_, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩)⟩
  obtain ⟨I, z, t₀, z0, H⟩ := g.dense (cond · d (y j))
  have dot : ∀ t b (x : σ → k), eval t (z b ⬝ᵥ (.C <| x ·)) = (eval t ∘ z b) ⬝ᵥ x := by simp [dotProduct]
  let Y (f : σ → k) (i) := (f ⬝ᵥ a) • y i - (f ⬝ᵥ y i) • a
  obtain ⟨F, hF⟩ : ∃ F, ∀ t, eval t F = P (Function.update (Y (eval t ∘ z true)) j (eval t ∘ z false)) := by
    refine (exists_poly P (Function.update (fun i c => z true ⬝ᵥ (.C <| a ·) * .C (y i c) - z true ⬝ᵥ (.C <| y i ·) * .C (a c))
      j (z false))).imp fun F hF t => (hF t).trans (congrArg P (funext₂ fun i c => ?_))
    by_cases e : i = j <;> simp [e, Y, dot]
  have F0 : eval t₀ F = P y := (hF _).trans (congrArg P (funext fun i => by by_cases e : i = j <;> simp [e, Y, z0, d1, d0]))
  obtain ⟨q, hq, o, t, ht, hz⟩ := H (F * z true ⬝ᵥ (.C <| a ·) * z false ⬝ᵥ (.C <| w.loc false h' ·)) (by simp [F0, dot, z0, n, n', d1])
  simp only [map_mul, dot, hF, mul_ne_zero_iff] at ht
  obtain ⟨g', h1, h2⟩ := g.step hq o hz <| Bool.rec ⟨h', hh', (hz _ _ hh').trans_ne ht.2⟩
    (ha.imp fun h hh => ⟨hh.1, by rw [hz _ _ hh.1, hh.2]; exact ht.1.2⟩)
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 h2
  have hY : ∀ f, ∀ i ∉ insert j s, Y f i ∈ w.N J := fun f i hi => sub_mem (Submodule.smul_mem _ _ (hy i hi)) (Submodule.smul_mem _ _ ha)
  refine ht.1.1 ?_
  rw [← e, P.map_update_add, ih g (hY _) hu, ih g' (fun i hi => h1 _ (hY _ i hi) (by simp [Y, mul_comm])) hv, add_zero]

end Walk
end ArtinSoluble.L.Rep.Point
