import Gln.GaussianModel.AllRanks.Variety.Cover.Main
import Gln.GaussianModel.AllRanks.Volume.VolumeGrowth
import Gln.GaussianModel.AllRanks.CountingFunctions.PolynomialGrowth

noncomputable section

namespace Grand.Variety.Cover

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass _root_.Grand.Count Filter Topology
open QuaternionForms
open Volume (Exact IsUnits Sep counter ofMap)
open scoped Pointwise Volume

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {H : Count.Sizes k} {X X' : Sys Ω} {S S' : Set (Op Ω)} {Λ δ δ' T : ℝ}

local notation "K" => Op k.lin

variable (k) in
def Row (X : Sys Ω) (S : Set (Op Ω)) : Prop := ∃ (Q : Sys Ω) (A : Finset (Op Ω)), Q.Over k k ∧ Volume.Rep k (X * Q) A ∧ 1 ∈ A ∧ ↑A = S

namespace Row

theorem of_rep {A} (h : Volume.Rep k X A) (o : 1 ≤ A) : Row k X A := ⟨1, A, .one, by simpa, by simpa using o, rfl⟩

theorem one : Row k 1 1 := by simpa using of_rep (k := k) .one le_rfl

theorem finite : Row k X S → S.Finite | ⟨_, A, _, _, _, e⟩ => e ▸ A.finite_toSet

theorem one_mem : Row k X S → 1 ∈ S | ⟨_, _, _, _, o, e⟩ => e ▸ o

theorem copy (g : 𝔖) : Row k X S → Row k X ((g • ·) '' S) := by
  rintro ⟨Q, A, q, r, o, rfl⟩; exact ⟨Q, _, q, r.copy g, Finset.mem_smul_finset.2 ⟨1, o, smul_one g⟩, by simp⟩

theorem move (J) (h : Row k X S) : Row k X (QuaternionForms.move J '' S) := let ⟨g, e⟩ := exists_move_on J h.finite.countable; Set.image_congr e ▸ h.copy g

theorem mul (a : ∀ s ∈ S, ∀ t ∈ S', s ⫫ t) : Row k X S → Row k X' S' → Row k (X * X') (S * S') := by
  rintro ⟨Q, A, q, r, o, rfl⟩ ⟨Q', A', q', r', o', rfl⟩
  exact ⟨_, _, q.mul q', mul_mul_mul_comm X Q X' Q' ▸ r.mul r' a, by simpa using Finset.mul_mem_mul o o', by simp⟩

theorem tens (h : Row k X S) (h' : Row k X' S') : Row k (X * X') (tens S S') :=
  mul (Set.forall_mem_image.2 fun _ _ => Set.forall_mem_image.2 fun _ _ => evenEmbedding_apart_oddEmbedding ..) (h.move _) (h'.move _)

theorem excess_eq (x : X.Over k ⊤) (p : 0 < Λ) : Row k X S → excess K Λ S ∅ = X.hull k Λ / Λ := by
  rintro ⟨Q, A, q, r, o, rfl⟩
  rw [← Volume.tail, r.tail_eq p, Volume.tail_one o, one_mul, Sys.hull_mul_const (Exact.rich k) x.source q p.le]

end Row

variable (H) in
def Tiny (δ : ℝ) (R : Set (Op Ω)) : Prop := ∃ X S, Row k X S ∧ R ⊆ S ∧ X.Over k ⊤ ∧ H.tilt X 1 ≤ δ

theorem exists_ray_of_sys {e L : ℕ} {μ : ℝ} (z : 0 < μ) {V : ℕ → Sys Ω} (o : ∀ l, (V l).Over k ⊤) (one : ∀ l ≥ L, V l = 1)
    (rich : ∀ l, (1 - δ / 2 ^ l) * (μ / 2 ^ (e * l)) ≤ (V l).hull k (μ / 2 ^ (e * l))) :
    ∃ (R : Ray K (Op Ω) e μ δ) (S : _), Row k (∏ l ∈ .range L, V l ^ 2 ^ l) S ∧ R.prod ⊆ S := by
  have this l : ∃ S, Row k (V l) S ∧ (L ≤ l → S = 1) := by
    by_cases h : L ≤ l
    exacts [⟨1, one l h ▸ .one, fun _ => rfl⟩, let ⟨Q, A, q, r, o⟩ := Volume.exists_rep (o l); ⟨A, ⟨Q, A, q, r, o, rfl⟩, (absurd · h)⟩]
  choose S row triv using this
  let W (q : ℕ × ℕ) := fresh default (q.1.pair q.2) '' if q.2 < 2 ^ q.1 then S q.1 else 1
  have r q : Row k (if q.2 < 2 ^ q.1 then V q.1 else 1) (W q) := .move _ (by split; exacts [row _, .one])
  have ap : Pairwise fun q q' => ∀ a ∈ W q, ∀ b ∈ W q', a ⫫ b := fun q q' h =>
    Set.forall_mem_image.2 fun _ _ => Set.forall_mem_image.2 fun _ _ => fresh_apart_fresh _ (by simpa [Prod.ext_iff] using h) ..
  have supp q (h : W q ≠ 1) : q ∈ Finset.range L ×ˢ Finset.range (2 ^ L) := by
    have a : q.1 < L := not_le.1 fun l => h (by simp [W, triv _ l, ← Set.singleton_one])
    have b : q.2 < 2 ^ q.1 := by_contra fun l => h (by simp [W, l, ← Set.singleton_one])
    simpa [a] using b.trans (Nat.pow_lt_pow_right one_lt_two a)
  let R : Ray K (Op Ω) e μ δ := ⟨W, fun q => (r q).one_mem, fun q => (r q).finite, (Finset.finite_toSet _).subset supp, ap, fun {l j} i => by
    rw [Row.excess_eq (o l) (by positivity) (by simpa [i] using r (l, j)), le_div_iff₀ (by positivity)]; exact rich l⟩
  have prod {M : List (ℕ × ℕ)} (n : M.Nodup) : Row k (M.map fun q => if q.2 < 2 ^ q.1 then V q.1 else 1).prod (M.map W).prod := by
    induction n with
    | nil => exact .one
    | @cons q M h _ i =>
      refine .mul (fun a m => List.prod_induction (fun B : Set (Op Ω) => ∀ b ∈ B, a ⫫ b) ?_ (by rintro _ rfl; exact .symm (.of_fixed smul_one)) (List.forall_mem_map.2 fun _ j => ap (h _ j) a m)) (r q) i
      exact fun _ _ u v => Set.forall_mem_image2.2 fun _ i _ j => (mul_apart (u _ i).symm (v _ j).symm).symm
  refine ⟨R, _, ?_, R.prod_subset fun q h => Finset.mem_toList.2 (supp q h)⟩
  convert prod (Finset.nodup_toList _) using 1
  rw [Finset.prod_map_toList, Finset.prod_product]
  refine Finset.prod_congr rfl fun l m => ?_
  have := Nat.pow_lt_pow_right one_lt_two (Finset.mem_range.1 m)
  rw [← Finset.prod_filter, show Finset.filter _ (.range (2 ^ L)) = .range (2 ^ l) by ext; simp; omega]; simp

variable {I E E' : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {φ : Scaling k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d)

theorem tiny_of_within {Y : I → Sys Ω} {Z : I → Finset (Op Ω)} (r : ∀ n, Volume.Rep k (Y n) (Z n)) (o : 1 ≤ Z) (w : H.Within 𝒰 Y 1 δ) :
    ∀ᶠ n in 𝒰, Tiny H δ (Z n) := Eventually.mono w fun n h => ⟨_, _, .of_rep (r n) (o n), subset_rfl, h⟩

theorem exists_tiny (W : I → Finset (Op Ω)) {ε} (p : 0 < Λ) (q : 0 < ε) : ∃ δ > 0, ∀ Z : I → Finset (Op Ω), (∀ᶠ n in 𝒰, Tiny H δ (Z n)) →
    (counter 𝓢).tail (familyProduct 1 W ⊔ familyProduct Z W) Λ ≤ (counter 𝓢).tail W Λ + ε := by
  refine (Volume.stableTail_small 𝓢 W p q).imp fun δ h => ⟨h.1, fun Z t => ?_⟩
  have this n : ∃ Y A, Volume.Rep k Y A ∧ 1 ≤ A ∧ (Tiny H δ (Z n) → Z n ⊆ A ∧ Y.Over k ⊤ ∧ H.tilt Y 1 ≤ δ) := by
    by_cases t : Tiny H δ (Z n)
    · obtain ⟨X, _, ⟨Q, A, c, r, o, rfl⟩, s, x, l⟩ := t
      have : H.tilt Q 1 = 0 := Finset.sum_eq_zero fun h _ => Q.sys_source ▸ h.tilt_const c.source c.kernel zero_le_one
      exact ⟨_, A, r, by simpa, fun _ => ⟨s, x.mul c.top, by linarith [H.tilt_mul_le_two x c.top zero_le_one]⟩⟩
    · exact ⟨1, 1, .one, le_rfl, (absurd · t)⟩
  choose Y A r o l using this
  obtain ⟨g, g', a, e⟩ := exists_familyProduct A W
  refine ((counter 𝓢).tail_mono p (N := familyProduct A W) (t.mono fun n t => Submodule.span_mono ?_)).trans <| le_of_eq_of_le ?_ <|
    h.2 Y A r o (t.mono fun n t => (l n t).2) (g'⁻¹ * g) (by simpa [mul_smul] using a.symm.copy g'⁻¹)
  · simp only [Pi.sup_apply, Finset.sup_eq_union, Finset.coe_union, coe_familyProduct]
    exact Set.union_subset (tens_mono (o n) subset_rfl) (tens_mono (l n t).1 subset_rfl)
  · rw [← (counter 𝓢).tail_copy p g'⁻¹, e, a.commute.eq]; simp [mul_smul]; rfl

omit [Unbounded (𝒰 : Filter I)] in
theorem tiny_row {β : Type} [Fintype β] {a : β → I → Auto Ω} (zero : ∀ i, U.Agrees 0 (a i)) (p : 0 < δ) : ∀ᶠ n in 𝒰, Tiny H δ (.range fun i => ofMap (a i n).1) := by
  obtain ⟨z, all, one, rfl⟩ : ∃ z : Option β → I → Auto Ω, (∀ i, U.Agrees 0 (z i)) ∧ z none = 1 ∧ z ∘ some = a :=
    ⟨(·.elim 1 a), Option.forall.2 ⟨U.agrees_one, zero⟩, rfl, rfl⟩
  obtain ⟨η, e, lt⟩ := exists_pos_mul_lt p (Fintype.card (Option β))
  filter_upwards [eventually_all.2 fun i : Option β => Volume.eventually_tiltHt_le (t := η)
    (fun h m => ((all i h m).trans (U.agrees_one h m).symm).within (.const h.matrixSizes.one)) zero_le_one (by simpa)] with n l
  obtain ⟨X, s⟩ := Lower.exists_spans (Exact.rich k) fun i => (z i n).1
  refine ⟨X, _, .of_rep (.of_spans s) (Finset.one_subset.2 (Finset.mem_image.2 ⟨none, by simp [one]⟩)), by simp [Set.range_subset_iff],
    (s.cost_over_top_and_sys_eq_rels (Exact.rich k) (z none n).isUnit).1, (Volume.tilt_le_of_spans s (z none n).isUnit zero_le_one).trans ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ η fun i _ => ?_).trans (by simpa using lt.le)
  simpa only [← Volume.tiltedCostHeight_eq zero_le_one, Lower.Cost.apply_graph_matrixClass] using l i

theorem eventually_tiny (cauchy : ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (u ψ ·.1) (u ψ ·.2)) {β : Type} [Fintype β] {ψ : β → E}
    {a b : β → I → Op Ω} (ha : ∀ i, (U.monos 𝓢).Mono (ψ i) (a i)) (hb : ∀ i, (U.monos 𝓢).Mono (-ψ i) (b i)) (p : 0 < δ) :
    ∀ᶠ m in 𝒰, ∀ᶠ n in 𝒰, Tiny H δ (.range fun i => a i n * b i m) := by
  obtain ⟨W, le, iff⟩ : ∃ W : Ultrafilter (I × I), W.toFilter ≤ 𝒰.toFilter ×ˢ 𝒰.toFilter ∧ ∀ {P : I × I → Prop}, (∀ᶠ q in W, P q) → ∀ᶠ m in 𝒰, ∀ᶠ n in 𝒰, P (m, n) :=
    ⟨𝒰.bind fun m => 𝒰.map (m, ·), curry_le_prod, id⟩
  have fst := tendsto_fst.mono_left le
  have snd := tendsto_snd.mono_left le
  have V : IsUnits φ H W fun ψ q => u ψ q.2 := ⟨fun m ψ => (U.bounded m ψ).imp fun _ h ε e => snd.eventually (h ε e),
    fun m ψ χ ε e => snd.eventually (U.add m ψ χ ε e), fun m ψ t z ε e => snd.eventually (U.flow m ψ t z ε e)⟩
  choose x ax ex using ha
  choose y ay ey using hb
  have u₁ i : V.Agrees (ψ i) (x i ·.2) := fun h m ε e => snd.eventually (ax i h m ε e)
  have u₂ i : V.Agrees (-ψ i) (y i ·.1) := fun h m =>
    (show h.matrixSizes.Agree W (fun q : I × I => matrixClass (y i q.1)) (u (-ψ i) ·.1) from fun ε e => fst.eventually (ay i h m ε e)).trans fun ε e => le (cauchy h m _ ε e)
  simpa [← ex, ← ey] using! iff (tiny_row V (fun i => add_neg_cancel (ψ i) ▸ (u₁ i).mul (u₂ i)) p)

theorem exists_terms (zero : ∀ Λ > 0, (counter 𝓢).tail 1 Λ = 0) : ∃ 𝔏 : Ultrafilter (Term (Op Ω) I), Tendsto Term.κ 𝔏.toFilter atTop ∧
    (∀ (M : I → Finset (Op Ω)) {Λ : ℝ}, 0 < Λ → Tendsto (fun j => excess K (j.κ * Λ) (tens (M j.n : Set (Op Ω)) j.P) ∅) 𝔏.toFilter (𝓝 ((counter 𝓢).tail M Λ))) ∧
    ∀ Φ : I → Finset (Op Ω) → Prop, (∀ (Y : I → Sys Ω) (Z : I → Finset (Op Ω)), (∀ n, Volume.Rep k (Y n) (Z n)) → 1 ≤ Z → H.Negligible 𝒰 Y → ∀ᶠ n in 𝒰, Φ n (Z n)) →
      ∀ᶠ j in 𝔏.toFilter, Φ j.n j.P := by
  classical
  choose Y κ Z r o neg reads using fun s : Finset (I → Finset (Op Ω)) => Volume.exists_base 𝓢 fun M : Option s => M.elim 1 (↑)
  have pos s := (reads s none).pos
  have top s : Tendsto (κ s) 𝒰 atTop := (atTop_basis_Ioi' 0).tendsto_right_iff.2 fun a p => by
    filter_upwards [((reads s none).tendsto (inv_pos.2 p)).eventually_lt_const ((zero _ (inv_pos.2 p)).trans_lt one_pos)] with n l
    exact not_le.1 fun h => l.not_ge (one_le_excess (by simpa using o s n) ((inv_mul_le_one₀ p).2 h))
  let ℱ : Filter (Term (Op Ω) I) := atTop.bind fun s => 𝒰.toFilter.map fun n => ⟨n, Z s n, ⌈κ s n⌉₊, Nat.ceil_pos.2 (pos s n)⟩
  have : ℱ.NeBot := ⟨fun e => by simpa only [ℱ, eventually_bind, eventually_map, eventually_const] using show ∀ᶠ _ in ℱ, False by simp [e]⟩
  have key {P : Term (Op Ω) I → Prop} (h : ∀ᶠ s in atTop, ∀ᶠ n in 𝒰, P ⟨n, Z s n, ⌈κ s n⌉₊, Nat.ceil_pos.2 (pos s n)⟩) : ∀ᶠ j in (Ultrafilter.of ℱ).toFilter, P j :=
    Ultrafilter.of_le ℱ h
  refine ⟨.of ℱ, fun _ m => key (.of_forall fun s => tendsto_nat_ceil_atTop.comp (top s) m), fun M Λ p _ m => key ((eventually_ge_atTop {M}).mono fun s l => ?_),
    fun Φ h => key (.of_forall fun s => h _ _ (r s) (o s) (neg s))⟩
  have h := reads s (some ⟨M, by simpa using l⟩)
  have t := (h.tendsto p).congr fun n => (h.apart.1 n).excess_tens.symm
  have u : Tendsto (fun n => κ s n / ⌈κ s n⌉₊) 𝒰 (𝓝 1) := by simpa using (tendsto_nat_ceil_div_atTop.comp (top s)).inv₀ one_ne_zero
  replace u := u.mul t
  rw [one_mul] at u
  refine u.squeeze (f := fun n => excess K (⌈κ s n⌉₊ * Λ) (tens (M n : Set (Op Ω)) (Z s n)) ∅) t (fun n => ?_) (fun n => ?_) m <;> simp only [mul_comm _ Λ]
  · rw [div_mul_eq_mul_div, div_le_iff₀' (by simpa using pos s n)]; exact mul_excess_le (pos s n) (Nat.le_ceil _) Λ
  · grw [← Nat.le_ceil]; rfl

variable [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] (dim : 0 < d) (rays : H.HasRays)
  (cauchy : ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (u ψ ·.1) (u ψ ·.2))
include dim rays cauchy

theorem exists_sizes [Module.Finite ℚ E] {Y : Numbers E d}
    (mult : ∀ {Q W}, IsPolytope Q → (U.monos 𝓢).Fills W (Toric.points Q) → (counter 𝓢).HasMult W (Volume.vol Y Q)) :
    ∃ c : Cover (U.monos 𝓢) Y, Nonempty c.Sizes := by
  classical
  obtain ⟨𝔏, top, reads, base⟩ := exists_terms 𝓢 fun Λ p => by
    simpa [Volume.vol, dim.ne', p.le, p.ne'] using mult .zero (by simpa using Volume.Monos.Fills.one) Λ p
  obtain ⟨G, _, _, _, x, _, tower, scalar, free⟩ := exists_variables K (Op Ω) E
  choose a mono using (U.monos 𝓢).exists_mono
  let c : Cover (U.monos 𝓢) Y := ⟨mult, fun p => ((U.filled 𝓢).fill p).imp fun _ => And.left, 𝔏, fun S m => base (fun n _ => n ∈ S) fun _ _ _ _ _ => m, reads,
    Function.update a 0 1, fun ψ => by by_cases e : ψ = 0 <;> simp [e, mono, Volume.Monos.one], by simp, G, x, tower, scalar, free⟩
  refine ⟨c, ⟨Tiny H, fun ⟨_, _, r, s, _⟩ => r.finite.subset s, fun g ⟨X, _, r, s, h⟩ l => ⟨X, _, r.copy g, l.trans (Set.image_mono s), h⟩,
    fun ⟨_, _, r, s, x, l⟩ ⟨_, _, r', s', x', l'⟩ => ⟨_, _, r.tens r', tens_mono s s', x.mul x', by linarith [H.tilt_mul_le_two x x' zero_le_one]⟩,
    fun W _ _ => exists_tiny 𝓢 W, fun {s δ} f m p => ?_, top, fun h => base _ fun Y Z r o neg => h Z ?_ fun δ p => tiny_of_within r o (neg δ p), fun p z => ?_,
    fun {Q δ s} p z d e => ?_⟩⟩
  · have := f.fintype
    simpa only [Set.image_eq_range] using! eventually_tiny U 𝓢 cauchy (fun i : s => mono_move (c.mono i.1.1) TestsBoundedBy.even) (fun i => mono_move (m i i.2) TestsBoundedBy.odd) p
  · exact Volume.Monos.Fills.one.1.of_sub <| .of_small <|
      (Volume.tendsto_small 𝓢 (l := pure ()) (fun _ => r) (fun _ => o) neg).frequently (.of_forall fun _ => ⟨1, .one, .of_le (by simp)⟩)
  · obtain ⟨X, f, w⟩ := U.exists_fills 𝓢 p z
    choose W r o f using fun m : ℕ => f (m + 1)⁻¹ (by positivity)
    refine ⟨W, fun m => by rw [← Rat.cast_smul_eq_qsmul ℝ, Volume.points_smul (by positivity)]; exact f m, fun δ z => ?_⟩
    exact ((tendsto_inv_nat.comp (tendsto_add_atTop_nat 1)).eventually (w.eventually_flow 𝓢.scales one_pos z)).mono fun m h =>
      tiny_of_within (r m) (o m) (by simpa using h)
  obtain ⟨X, f, b, w⟩ := U.exists_fills 𝓢 p z
  obtain ⟨W, r, o, f⟩ := f.holds
  obtain ⟨T, t, e, C, pos, ray⟩ := rays δ d s e (b + 2)
  refine ⟨W, f, e, C, pos, base (fun n P => ∃ μ ≥ 1, ∃ R : Ray K (Op Ω) e μ δ, Tiny H s R.prod ∧ excess K (C * μ) (tens (tens (W n) P) R.prod) ∅ ≤ δ)
    fun Y Z r' o' neg => ?_⟩
  filter_upwards [w T t, neg (1 / max T 1) (by positivity)] with n x y
  obtain ⟨μ, l, L, V, v, one, rich, size, few⟩ := ray _ (x.1.mul y.1) <| by
    linarith [H.tilt_mul_le_two x.1 y.1 t.le, x.2, H.tilt_le_max (Y n) t.le, (le_div_iff₀' (by positivity)).1 y.2]
  obtain ⟨R, S, row, sub⟩ := exists_ray_of_sys (by positivity) v one rich
  refine ⟨μ, l, R, ⟨_, S, row, sub, size.1, size.le zero_le_one⟩, ?_⟩
  grw [sub, (((Row.of_rep (r n) (o n)).tens (.of_rep (r' n) (o' n))).tens row).excess_eq ((x.1.mul y.1).mul size.1) (by positivity), div_le_iff₀ (by positivity), few]

theorem exists_variety {Q} (p : IsPolytope Q) (big : 0 < Volume.vol (U.numbers 𝓢) Q) (s : Finset E) :
    ∃ (E₀ : Type) (_ : AddCommGroup E₀) (_ : Module ℚ E₀) (f : E₀ →+ E) (X : Variety K E₀ d), ↑s ⊆ Set.range f ∧ X.numbers = (U.numbers 𝓢).comap f := by
  classical
  obtain ⟨t, -, vertex⟩ := isPolytope_iff.1 p
  let f := Fintype.linearCombination ℚ (Subtype.val : ↥(s ∪ t) → E)
  have single i : f (Pi.single i 1) = i := by simp [f]
  have V : IsUnits φ H 𝒰 (u <| f ·) := ⟨fun m _ => U.bounded m _, fun m _ _ => by simpa only [map_add] using U.add m _ _,
    fun m _ t z => by simpa only [map_smul] using U.flow m _ t z⟩
  have vol {P} (p : IsPolytope P) : Volume.vol ((U.numbers 𝓢).comap f.toAddMonoidHom) P = Volume.vol (U.numbers 𝓢) fun G => P (G.comp f.toAddMonoidHom) := by
    simp [Volume.vol, Chow.map_of _ p.toric]
  obtain ⟨c, ⟨σ⟩⟩ := exists_sizes V 𝓢 dim rays (fun h m _ => cauchy h m _) (Y := (U.numbers 𝓢).comap f.toAddMonoidHom) fun {P W} p w => by
    obtain ⟨A, a, b⟩ := isPolytope_iff.1 p
    refine vol p ▸ U.hasMult 𝓢 (p.comp _) ?_
    rw [Toric.points_eq (s := A.image f) (Finset.forall_mem_image.2 fun ψ m G => a ψ m (G.comp f.toAddMonoidHom)) fun G => by simpa using b (G.comp f.toAddMonoidHom),
      Finset.coe_image, ← f.image_convexHull, ← Toric.points_eq a b]
    exact ⟨fun N M a h => w.1 N M a fun ψ m => h _ ⟨ψ, m, rfl⟩, Set.forall_mem_image.2 w.2⟩
  have poly : IsPolytope fun G : Val (↥(s ∪ t) → ℚ) => ∑ i, |G (Pi.single i 1)| := by fun_prop
  refine (σ.exists_variety poly (fun ψ => ⟨‖ψ‖ + 1, by positivity, fun G => ?_⟩) (vol poly ▸ big.trans_le (Volume.vol_mono _ p (poly.comp _) fun G => ?_))).elim
    fun X e => ⟨_, _, _, _, X, fun ψ m => ⟨_, single ⟨ψ, Finset.mem_union_left _ m⟩⟩, e⟩
  · nth_rw 1 [← (Pi.basisFun ℚ _).sum_repr ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    grw [Val.map_rat, le_abs_self (_ * G _), abs_mul, ← norm_le_pi_norm ψ i, ← Rat.norm_cast_real, Real.norm_eq_abs]; simp [add_mul]
  · obtain ⟨ψ, m, e⟩ := vertex G
    exact le_trans (by simp [← e, single, le_abs_self]) (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨ψ, Finset.mem_union_right _ m⟩))

end Grand.Variety.Cover
