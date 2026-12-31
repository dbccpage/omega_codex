import Gln.GaussianModel.Cohomology.Formula.Slices.ExternalProduct
import Gln.GaussianModel.Cohomology.Formula.Slices.TameCone

namespace GaussianCohomology.Formula.Slices
open GaussianFoundations GaussianFoundations.Laurent Finset Function
open RamanujanBound (IsHard)
open FormsAsCovers.Hall (wild IsUnits)
variable {R N H J ι κ : Type} [OpField R] [Ring N] [Ring H] {p q p' q' : N} {B B' : Subring N} {A C A' C' : Submodule N N}

theorem presents_mul (h : Presents A C p q) (k : Presents A' (A' ⊓ C') p' q') (d : IsFormula B A C) (a : Definable B' A') (c : Definable B' C') (hp : p ∈ B) (hq : q ∈ B)
    (hp' : p' ∈ B') (hq' : q' ∈ B') (comm : ∀ b ∈ B, ∀ b' ∈ B', Commute b b') : Presents (A ⊓ A') (A ⊓ A' ⊓ (C ⊔ C')) (p * p') (q * q') := by
  have keep {U f} (u : Definable B' U) (m : f ∈ B) := u.keeps fun _ n => (comm _ m _ n).symm
  have mem : p * p' ∈ A ⊓ A' := ⟨d.top.keeps (fun _ m => comm _ m _ hp') _ h.mem, (comm _ hp _ hp').eq ▸ keep a hp _ k.mem⟩
  refine ⟨le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).2 mem)) fun v m => ?_,
    bot_unique (img_le_iff_le_pre.2 fun v m => ?_), ?_⟩
  · refine Submodule.mem_sup.2 ⟨v - v * (q * q') * (p * p'), ⟨sub_mem m ((A ⊓ A').smul_mem _ mem), ?_⟩, _, Submodule.mem_span_singleton.2 ⟨_, rfl⟩, sub_add_cancel ..⟩
    refine Submodule.mem_sup.2 ⟨_, h.sub_mem m.1, _, (k.sub_mem (keep a (mul_mem hq hp) v m.2)).2, ?_⟩
    simp [mul_assoc, (comm _ hp _ hq').left_comm]
  · obtain ⟨u, hu, w, hw, e⟩ := Submodule.mem_sup.1 m.2
    rw [mem_pre, ← mul_assoc]
    exact k.mul_eq_zero ⟨keep a hq v m.1.2, by rw [← e, add_mul, h.mul_eq_zero hu, zero_add]; exact keep c hq w hw⟩
  rw [(comm _ hq _ hp').symm.mul_mul_mul_comm, (comm _ hp _ (mul_mem hp' hq')).symm.mul_mul_mul_comm, h.regular, k.regular]

theorem presents_prod {n : ℕ} {B : Fin n → Subring N} {U V : Fin n → Submodule N N} {p q : Fin n → N} (h : ∀ i, Presents (U i) (V i) (p i) (q i))
    (d : ∀ i, IsFormula (B i) (U i) (V i)) (hp : ∀ i, p i ∈ B i) (hq : ∀ i, q i ∈ B i) (comm : Pairwise fun i j => ∀ b ∈ B i, ∀ b' ∈ B j, Commute b b') :
    Presents (⨅ i, U i) ((⨅ i, U i) ⊓ ⨆ i, V i) (List.ofFn p).prod (List.ofFn q).prod := by
  induction n with
  | zero => constructor <;> simp
  | succ n k =>
    have le (i : Fin n) : B i.succ ≤ .centralizer (B 0) := fun _ m _ n => comm i.succ_ne_zero.symm _ n _ m
    have mem {p : Fin (n + 1) → N} (m : ∀ i, p i ∈ B i) := Subring.list_prod_mem _ (List.forall_mem_ofFn_iff.2 fun i => le i (m _))
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, show ⨅ i, U i = U 0 ⊓ ⨅ i : Fin n, U i.succ from eq_of_forall_le_iff (by simp [Fin.forall_fin_succ]),
      show ⨆ i, V i = V 0 ⊔ ⨆ i : Fin n, V i.succ from eq_of_forall_ge_iff (by simp [Fin.forall_fin_succ])]
    exact presents_mul (h 0) (k (fun i => h i.succ) (fun _ => d _) (fun _ => hp _) (fun _ => hq _) (comm.comp_of_injective (Fin.succ_injective n))) (d 0)
      (.iInf fun i => (d _).top.mono (le i)) (.iSup fun i => (d _).bot.mono (le i)) (hp 0) (hq 0) (mem hp) (mem hq) fun _ m _ n => n _ m

def corner (h : Presents A C p q) (ρ : H →+* N) (a : ∀ f, ρ f ∈ keeping A) (c : ∀ f, ρ f ∈ keeping C) : H →ₙ+* N :=
  ⟨⟨(p * ρ · * q), fun f g => by rw [map_mul, h.mul (a f) (c g)]⟩, by simp, by simp [mul_add, add_mul]⟩

theorem _root_.GaussianCohomology.Formula.IsRep.smul {S} {z : J → R} {x y} (h : IsRep S z x y) (g : Laurent.Sym) : IsRep (g '' S) (g • z) (g • x) (g • y) :=
  let j := MulSemiringAction.toRingHom _ R g
  ⟨h.countable.image _, h.lies.image g, IsIdempotentElem.map h.idem_x j, IsIdempotentElem.map h.idem_y j, (h.commute_x · |>.map j), (h.commute_y · |>.map j)⟩

theorem _root_.GaussianCohomology.Formula.IsRep.map {R' : Type} [OpField R'] {S} {z : J → R} {x y} (h : IsRep S z x y) (φ : R →ₒ R') : IsRep S (φ ∘ z) (φ x) (φ y) :=
  ⟨h.countable, h.lies.of (by simp +contextual [funext_iff, φ.smul_eq_iff]), IsIdempotentElem.map h.idem_x φ, IsIdempotentElem.map h.idem_y φ,
    (h.commute_x · |>.map φ), (h.commute_y · |>.map φ)⟩

theorem _root_.GaussianCohomology.Formula.Definable.eventually_lying {S} {z : J → R} {U} (h : Definable (ratWords S z) U) :
    ∀ᶠ T in Site.large, Definable (words z (lying R (T \ S))) U := h.eventually fun b m => by
  induction m using Subring.closure_induction with
  | mem b m =>
    obtain ⟨j, rfl⟩ | m := m
    · exact .of_forall fun _ => arrow_mem_words z _ j
    obtain ⟨T, s, c, l⟩ := Lies.exists_countable m
    exact (Site.eventually_subset c).mono fun _ k => mem_words (l.mono (Set.subset_inter k s))
  | zero => simp
  | one => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun _ h => add_mem h.1 h.2
  | neg _ _ a => simpa using a
  | mul _ _ _ _ a b => exact (a.and b).mono fun _ h => mul_mem h.1 h.2

variable [Norm N] [Neumann N]

theorem Summands.exists_slices {x y : N} {L δ : ℝ} (h : Summands B x y) (p : 0 < L) (d : IsFormula B A C) (m : Moderate B x y L 0 A C) (n : ℕ) (pos : 0 < δ) :
    letI t (k : ℕ) := 1 / (1 + L) + k * ((L / (1 + L) - 1 / (1 + L)) / ↑(n + 1))
    ∃ W : ℕ → Submodule N N, W 0 = C ∧ W (n + 1) = A ∧ (∀ k, IsFormula B (W (k + 1)) (W k)) ∧ ∀ k < n + 1, Between B x y (t k) (t (k + 1)) δ (W (k + 1)) (W k) := by
  simp only [Nat.lt_succ_iff]
  refine h.exists_chain pos (fun k => 1 / (1 + L) + k * ((L / (1 + L) - 1 / (1 + L)) / ↑(n + 1))) n d ?_
  rw [mul_div_cancel₀ _ (by positivity)]; simpa using (h.between p d m).mono pos.le

theorem mrank_of_units {μ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [Fintype ν] (π : H →ₙ+* N) {E : ι → ι → H} (u : IsUnits E) (s : μ ↪ ι) (t : ν ↪ ι)
    (A : Matrix μ ν H) (c : ∀ a b i j, Commute (A a b) (E i j)) : mrank (A.map π) = Fintype.card ι * ‖π (∑ a, ∑ b, E (s a) (t b) * A a b)‖ := by
  classical
  have le {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (P : Matrix α β H) (Q : Matrix γ δ H) {X : Matrix β γ H} {Y} (e : P * X * Q = Y) :
      mrank (Y.map π) ≤ mrank (X.map π) :=
    le_of_eq_of_le (congrArg _ (by ext; simp [← e, Matrix.mul_apply])) ((mrank_mul_le_left _ (Q.map π)).trans (mrank_mul_le_right (P.map π) _))
  refine Eq.trans (b := mrank ((Matrix.diagonal fun _ : ι => ∑ a, ∑ b, E (s a) (t b) * A a b).map π))
    (le_antisymm (le (.of fun a k => E k (s a)) (.of fun k b => E (t b) k) ?_) (le (.of fun k a => E (s a) k) (.of fun b k => E k (t b)) ?_)) (by simp)
  · ext a b; rw [Matrix.mul_apply]
    simp [mul_sum, sum_mul, mul_assoc, (c _ _ _ _).eq, u.mul']; rw [← sum_mul, u.sum, one_mul]
  ext k l
  simp [Matrix.mul_apply, Matrix.diagonal_apply, sum_mul, mul_assoc, (c _ _ _ _).eq, u.mul']; rw [sum_comm]

variable [IsHard (lin R)] [Finite J] {ρ : R →+* N} {F T D : Set Site} {L ε : ℝ}

theorem Between.along {z : J → R} {x y : R} {s t δ : ℝ} {U V} (b : Between (ratWords F z) x y s t δ U V) (rep : IsRep F z x y) (h : IsFormula (ratWords F z) U V)
    (ρ : R →+* N) (le : B ≤ allWords ρ F z) : Between B (ρ x) (ρ y) s t δ (along ρ U) (along ρ V) := by
  have o := (coeffs_lying (R := R) rep.countable).off
  have d : IsFormula (allWords ρ F z) _ _ := (h.mono (words_mono o)).along (allWords_le_comap (ρ := .id R) ρ)
  refine ⟨fun W w => ((summands rep le_rfl).subBounded_iff d.top d.bot).2 ?_ W (w.mono le), fun W w => b.2.along rep h W (w.mono le)⟩
  simp only [theta, ← along_img, ((h.top.mono le_top).img (Subring.mem_top _)).relDim_along h.bot]
  exact Bounded.along rep (((summands rep o).subBounded_iff h.top h.bot).1 b.1) h

theorem degenerate [Saturated R] [Finite ι] [Finite κ] {S : ι → Set Site} {z : ι → J → R} {x y : ι → R} (h : IsReps F S z x y) (L1 : 1 ≤ L) (sub : T ⊆ F)
    (dT : ∀ i, Disjoint (S i) T) (cD : D.Countable) (dD : Disjoint F D) {U V : ι → Submodule N N} (form : ∀ i, IsFormula (words (ρ ∘ z i) (wild ρ D)) (U i) (V i))
    (pres : Presents (⨅ i, U i) ((⨅ i, U i) ⊓ ⨆ i, V i) p q)
    (cut : ∀ F' ⊇ F, F'.Countable → Disjoint F' D → ∀ m : ℕ, ∀ δ > 0, ∃ W,
      Chains ρ F' S z x y (1 / (1 + L)) ((L / (1 + L) - 1 / (1 + L)) / ↑(m + 1)) δ (m + 1) W ∧ (W · 0) = V ∧ (W · (m + 1)) = U)
    {μ ν : κ → Type} [∀ k, Fintype (μ k)] [∀ k, Fintype (ν k)] (f : ∀ k, Matrix (μ k) (ν k) R) (hom : ∀ k a b, IsHom F (uncurry z) (f k a b)) (pos : 0 < ε) :
    ∃ (r : ℝ) (U' V' : Submodule R R) (p' q' : R), 0 < r ∧ Presents U' V' p' q' ∧ Lies Tᶜ (p', q') ∧ IsFormula (ratWords F (uncurry z)) U' V' ∧
      (∀ i, IsFormula (ratWords (S i) (z i)) U' V' ∧ Moderate (ratWords (S i) (z i)) (x i) (y i) L (ε / r) U' V') ∧ |r * ‖p' * q'‖ - ‖p * q‖| ≤ ε ∧
        ∀ k, r * mrank ((f k).map (p' * · * q')) ≤ mrank ((f k).map (p * ρ · * q)) + ε := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨n, _, _, ⟨s⟩⟩ : ∃ (n : Type) (_ : Fintype n) (_ : Nonempty n), Nonempty (∀ k, μ k ⊕ ν k ↪ n) :=
    ⟨Option (Σ k, μ k ⊕ ν k), .ofFinite _, inferInstance, ⟨fun k => (Embedding.sigmaMk (β := fun k => μ k ⊕ ν k) k).trans .some⟩⟩
  obtain ⟨E, X, units, cX, dX, l⟩ := FormsAsCovers.Hall.exists_units n R (h.countable.union cD)
  rw [Set.disjoint_union_left] at dX
  have h' := h.enlarge Set.subset_union_left (h.countable.union cX)
  let E' (i j) : homRing (F ∪ X) (uncurry z) := ⟨E i j, (l i j).mono Set.subset_union_right, fun a => ((h.lies.apply a).apart (l i j) dX.1).commute⟩
  let f' (k) : Matrix _ _ (homRing (F ∪ X) (uncurry z)) := .of fun a b => ⟨f k a b, (hom k a b).enlarge Set.subset_union_left⟩
  obtain ⟨g, ranks⟩ : ∃ g : κ → homRing (F ∪ X) (uncurry z), ∀ {N : Type} [Ring N] [Norm N] [Neumann N] {ρ : R →+* N} {A C p q}, Presents A C p q →
      Definable (allWords ρ (F ∪ X) (uncurry z)) A → Definable (allWords ρ (F ∪ X) (uncurry z)) C →
        ∀ k, mrank ((f k).map (p * ρ · * q)) = Fintype.card n * exc (img A (ρ (g k))) C :=
    ⟨fun k => ∑ a, ∑ b, E' (s k (.inl a)) (s k (.inr b)) * f' k a b, fun {N _ _ _ ρ A C p q} pres a c k =>
      have keep {A} (a : Definable _ A) (f : homRing (F ∪ X) (uncurry z)) := IsHom.keeps (ρ := ρ) f.2 le_rfl a
      (mrank_of_units (corner pres (ρ.comp (homRing ..).subtype) (keep a) (keep c)) (E := E')
        ⟨fun _ _ _ _ => Subtype.ext ((units.mul ..).trans (by split_ifs <;> rfl)), Subtype.ext (by simpa using units.sum)⟩ (.trans .inl (s k)) (.trans .inr (s k)) (f' k)
        fun a b i j => Subtype.ext ((hom k a b).lies.apart (l i j) dX.1).commute).trans (congrArg _ (pres.norm_eq (keep a _) (keep c _)))⟩
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card n + (1 + L))
  have n0 : 0 ≤ Fintype.card n * η := by positivity
  obtain ⟨r, r0, δ, U', V', tame, near, test⟩ := exists_tame (κ := Bool ⊕ κ) h' (le_of_chains h' (by positivity) (by gcongr)
    (div_le_one_of_le₀ (by simp) (by positivity)) (cut _ Set.subset_union_left h'.countable (dD.union_left dX.2.symm))) (Sum.elim (cond · 1 (-1)) 1) (Sum.elim 1 (g ·))
    (Sum.rec (fun _ => (homRing ..).one_mem) (g · |>.2)) (by norm_num) η0
  have := regular_lying (R := R) (h.countable.mono sub)
  have d := tame.1.mono (C := ratWords F (uncurry z)) (words_mono fun _ m => Lies.mono m (by simp))
  obtain ⟨p', hp, q', hq, pres'⟩ := (d.mono (C := lying R Tᶜ) (words_le (fun a => ((h.rep a.1).lies_arrows.apply a.2).mono (dT _).subset_compl_right)
    fun _ m => Lies.mono m (Set.compl_subset_compl.2 sub))).exists_presents
  replace form (i) := (form i).mono (C := allWords ρ (F ∪ X) (uncurry z))
    (words_le (fun j => arrow_mem_words (ρ ∘ uncurry z) _ (i, j)) fun _ m => mem_words (wild_le_off cD (dD.union_left dX.2.symm) m))
  have a := Definable.iInf fun i => (form i).top
  refine ⟨r, U', V', p', q', r0, pres', lies_prod.2 ⟨hp, hq⟩, d, fun i => ⟨d.mono (h.le_ratWords i), ?_⟩, ?_, fun k => ?_⟩
  · convert ((tame.between i).mono (δ' := ε / r / (1 + L)) (by field_simp; nlinarith)).moderate (by positivity); field_simp
  · have p := test (.inl true); have q := test (.inl false)
    simp only [Sum.elim_inl, Pi.one_apply, cond, map_one, img_one] at p q
    rw [pres.dim_eq, pres'.dim_eq, relDim_inf_self, abs_le]; constructor <;> nlinarith
  have o := words_mono (z := uncurry z) (coeffs_lying (R := R) h'.countable).off
  have e := ranks (ρ := .id R) pres' (tame.top.mono o) (tame.bot.mono o) k
  have p := mul_le_mul_of_nonneg_left (test (.inr k)).le (Fintype.card n).cast_nonneg
  simp only [Sum.elim_inr, Pi.one_apply, RingHom.id_apply] at p e
  have keep := mem_keeping.1 (IsHom.keeps (g k).2 le_rfl a)
  rw [e, ranks pres a (a.inf (.iSup fun i => (form i).bot)), relDim_inf, relDim_of_le keep, inf_eq_left.2 keep]
  linarith [mul_pos (by positivity : 0 < 1 + L) η0]

theorem exists_extend_copies [Countable ι] {γ : ι → Laurent.Sym} (apart : Pairwise fun i j => Disjoint (γ i '' T) (γ j '' T)) (sub : T ⊆ D) (cD : D.Countable)
    (cF : F.Countable) : ∃ g : ι → Laurent.Sym, (∀ i, ∀ s ∈ T, g i s = γ i s) ∧ (Pairwise fun i j => Disjoint (g i '' D) (g j '' D)) ∧ ∀ i, ∀ s ∈ D \ T, g i s ∉ F := by
  classical
  obtain ⟨u, inj, new⟩ := Site.exists_new (ι × ℕ) (cF.union (Set.countable_iUnion fun i => (cD.mono sub).image (γ i)))
  obtain ⟨n, hn⟩ := Set.countable_iff_exists_injOn.1 cD
  let f (i s) := if s ∈ T then γ i s else u (i, n s)
  have key {i j s t} (a : s ∈ D) (b : t ∈ D) (e : f i s = f j t) : i = j ∧ s = t := by
    simp only [f] at e; split_ifs at e with p q q
    · obtain rfl : i = j := by_contra fun n => (apart n).ne_of_mem ⟨s, p, rfl⟩ ⟨t, q, rfl⟩ e
      simpa using e
    · exact (new _ (.inr (Set.mem_iUnion.2 ⟨i, s, p, e⟩))).elim
    · exact (new _ (.inr (Set.mem_iUnion.2 ⟨j, t, q, e.symm⟩))).elim
    exact (Prod.mk_inj.1 (inj e)).imp_right (hn a b)
  choose g e using fun i => Site.exists_extend cD (f := f i) fun _ a _ b e => (key a b e).2
  exact ⟨g, fun i s m => by simp [e i s (sub m), f, m], fun i j n => Set.disjoint_image_image fun s a t b k => n (key a b (by rwa [← e i s a, ← e j t b])).1,
    fun i s m k => new (i, n s) (.inl (by simpa [e i s m.1, f, m.2] using k))⟩

end GaussianCohomology.Formula.Slices
