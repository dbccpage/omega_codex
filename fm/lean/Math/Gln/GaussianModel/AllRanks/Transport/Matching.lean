import Gln.GaussianModel.AllRanks.Transport.AmbientSpace
import Gln.GaussianModel.AllRanks.Code.Main

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter
open Variety (Consts excess IsAmbient)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

attribute [local irreducible] spread

variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] [Finite ι] {L : Lin} [Tensor L] [Complete L] [Products L] {s m n z d d' R : ℕ}
  {N N' U W : Set F} {A : Set Site} {δ η : ℝ}

theorem Pigeon.mono {c J Φ Φ' : Type} [Fintype c] {ι : J → Type} [∀ j, Finite (ι j)] {p : Φ → c → Op L} {p' : Φ' → c → Op L} {V V'} (h : Pigeon p V ι R η)
    (l : ∀ f ∈ V, ∃ g ∈ V', p' g = p f) : Pigeon p' V' ι R η := fun G P S T δ cS cT o g a b e =>
  h G P S T δ cS cT (fun f m => let ⟨g, m, e⟩ := l f m; e ▸ o g m) g a b fun a j =>
    (excess_mono₃ (spread_le_iff.2 fun f m _ k => let ⟨_, m, e⟩ := l f m; e ▸ mem_spread (ρ := fun f (v : ι j × c) => p' f v.2) m k) le_rfl).trans (e a j)

theorem odd_large : ¬(Set.range odd).Countable := fun c =>
  Cardinal.not_countable_real (Set.preimage_range odd ▸ c.preimage odd.injective : (Set.univ : Set Site).Countable)

theorem exists_small_step (Ψ : ℕ → ℝ) (pos : 0 < m) (h : Ψ 0 - Ψ m ≤ m * δ) : ∃ j : Fin m, Ψ j - Ψ (j + 1) ≤ δ :=
  let ⟨j, l, e⟩ := Finset.exists_le_of_sum_le (f := fun j => Ψ j - Ψ (j + 1)) (g := fun _ => δ) (Finset.nonempty_range_iff.2 pos.ne')
    (by rw [Finset.sum_range_sub']; simpa using h)
  ⟨⟨j, Finset.mem_range.1 l⟩, e⟩

theorem subset_list_prod {l : List (Set F)} (h : ∀ V ∈ l, 1 ∈ V) : 1 ∈ l.prod ∧ ∀ V ∈ l, V ⊆ l.prod := by
  induction l with
  | nil => simp
  | cons V l ih =>
    rw [List.forall_mem_cons] at h ⊢
    have := Set.subset_mul_right l.prod h.1
    exact ⟨this (ih h.2).1, Set.subset_mul_left V (ih h.2).1, fun W m => ((ih h.2).2 W m).trans this⟩

theorem excess_smul (g : Laurent.Sym) (Λ) : excess K Λ (g • N) ∅ = excess K Λ N ∅ := by simpa using Variety.excess_copy (K := K) (Λ := Λ) g N ∅

variable (K) in
theorem exists_tens_off (f : N.Finite) (f' : U.Finite) (c : A.Countable) : ∃ a b : Laurent.Sym, Sep (a • N) (b • U) ∧ (∀ f ∈ a • N ∪ b • U, Lies Aᶜ f) ∧
    ∀ Λ, excess K Λ (a • N * b • U) ∅ = excess K Λ (Variety.tens N U) ∅ := by
  obtain ⟨a, p⟩ : ∃ a : Laurent.Sym, Variety.ev '' N = a • N := (exists_move_on even f).imp fun _ => Set.image_congr
  obtain ⟨b, q⟩ : ∃ b : Laurent.Sym, Variety.od '' U = b • U := (exists_move_on odd f').imp fun _ => Set.image_congr
  obtain ⟨g, -, o⟩ := exists_off ((f.image Variety.ev).union (f'.image Variety.od)) Set.finite_empty c (by simp)
  refine ⟨g * a, g * b, ?_⟩
  rw [mul_smul, mul_smul, ← p, ← q, ← Set.smul_set_union]
  refine ⟨by rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩ _ ⟨_, ⟨y, -, rfl⟩, rfl⟩; exact (Variety.evenEmbedding_apart_oddEmbedding x y).smul g, Set.forall_mem_image.2 o, fun Λ => ?_⟩
  exact congr(excess K Λ $(Set.image_mul (MulSemiringAction.toRingHom _ F g)) ∅).symm.trans (excess_smul g Λ)

namespace Space
variable (𝒢 : Space K F L s) {M : L.Sub ι} {i : Fin s} {Θ : ι → Fin s → Op L}

def enlargement₂ (V : Set F) (d : ℕ) (Θ : ι → Fin s → Op L) (M : L.Sub ι) : ℝ := exc (spread (fun t k => 𝒢.op (Θ k) t) (pol V s d) M) M

def Generated (l : Filter (Set F)) : Prop := ∀ ε > 0, ∃ δ > 0, ∀ᶠ N in l, ∀ (μ : ℝ) (d : ℕ) (A : Set Site), A.Countable → 1 ∈ N → 1 ≤ μ → 1 - δ ≤ excess K μ N ∅ →
  ∃ G : L.Sub Unit, On (𝒢.S ∪ Set.range odd \ A) G ∧ δ * (μ * (d + 1) ^ s) * rk G ≤ 1 ∧ 1 - ε ≤ rk (spread (fun t _ => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (pol N s d) G)

def Matched (i : Fin s) (N : Set F) (d : ℕ) (Θ : ι → Fin s → Op L) (M : L.Sub ι) (R : ℕ) (ε : ℝ) (A : Set Site) : Prop :=
  ∃ (w : Twist L R) (Y : (Fin s → Op L) → L.Sub Bool), w.I ≤ (lying (Op L) (Set.range odd \ A)).toSubmonoid ∧ Carries (Y ∘ Θ) M ε ∧
    ∀ k, ∀ᶠ g in away N, rk (spread (fun t b => 𝒢.op (Θ k) (g • t) * w.Λ b ^ t.l i) (pol N s d) (Y (Θ k))) ≤ 1 + ε

theorem matched_of (mean : ∀ k, 𝒢.Mean (Θ k)) (V : Fin m → Set F) (g : Fin m → Laurent.Sym) {G : L.Sub Unit} {B : ℝ} (pos : 0 < m) (n0 : 0 < n) (fin : U.Finite) (fN : N.Finite)
    (cA : A.Countable) (one : ∀ j, 1 ∈ V j) (sep : ∀ j, ∃ T : Set Site, T.Countable ∧ On (even '' T)ᶜ M ∧ (∀ f ∈ V j ∪ g j • N, Lies T f) ∧
      (∀ f ∈ W, Lies Tᶜ f) ∧ ∀ k ≠ j, ∀ f ∈ V k ∪ g k • N, Lies Tᶜ f)
    (tot : insert 1 (⋃ j, g j • N) * ((List.ofFn V).prod * W) ⊆ U) (few : excess K n U ∅ ≤ δ) (deg : d' + m * d < z)
    (pig : ∀ j, Pigeon (fun t v => 𝒢.cell n z v t) (pol (V j) s d) (fun _ : Bool => ι) R η) (fol : ∀ j, 𝒢.enlargement₂ (V j) d Θ M ≤ δ) (oG : On (Set.range odd) G)
    (gen : ∀ k, 1 - δ ≤ rk (spread (fun t _ => 𝒢.op (Θ k) t) (pol W s d') G)) (size : n * z ^ s * rk G ≤ B) (η0 : 0 ≤ η) (small : η * B ≤ δ)
    (many : 2 * B ≤ m * δ) : 𝒢.Matched i N d Θ M R ((9 * Nat.card ι + 10) * δ) A := by
  let P (j : ℕ) : Set F := ((List.ofFn V).drop j).prod * W
  let S (j : ℕ) : Set F := insert 1 {f | ∃ k : Fin m, j ≤ k ∧ f ∈ g k • N}
  let e (j : ℕ) := d' + (m - j) * d
  have bdd U : rk (code (𝒢.cell n z) U G) ≤ B := (rk_mono (𝒢.code_le oG U)).trans (by simpa using size)
  obtain ⟨j, h⟩ := exists_small_step (δ := δ) (fun j => rk (code (𝒢.cell n z) (pol (P j) s (e j)) G) + rk (code (𝒢.cell n z) (pol (S j * P j) s (e j)) G)) pos
    ((sub_le_self _ (add_nonneg (rk_nonneg _) (rk_nonneg _))).trans ((add_le_add (bdd _) (bdd _)).trans (by linarith)))
  have eP : P j = V j * P (j + 1) := by simp only [P]; rw [List.drop_eq_getElem_cons (by simp), List.prod_cons, mul_assoc, List.getElem_ofFn]
  have ee : e j = d + e (j + 1) := by simp only [e]; rw [show m - j = m - (j + 1) + 1 by omega]; ring
  have vw : pol (V j) s d * pol (P (j + 1)) s (e (j + 1)) ⊆ pol (P j) s (e j) := eP ▸ ee ▸ pol_mul
  obtain ⟨T, cT, oM, new, oW, oV⟩ := sep j
  have ne {k : Fin m} (l : j.1 + 1 ≤ k) : k ≠ j := by rintro rfl; omega
  have mul {N N' : Set F} (a : N ⊆ lying F Tᶜ) (b : N' ⊆ lying F Tᶜ) : N * N' ⊆ lying F Tᶜ := Set.mul_subset_iff.2 fun _ x _ y => mul_mem (a x) (b y)
  have oS : S (j + 1) ⊆ lying F Tᶜ := Set.insert_subset (one_mem _) fun f ⟨k, l, m⟩ => oV k (ne l) f (.inr m)
  have oP : P (j + 1) ⊆ lying F Tᶜ := mul (List.prod_induction (· ⊆ (lying F Tᶜ : Set F)) (fun _ _ => mul) (Set.one_subset.2 (one_mem _)) fun N m => by
    obtain ⟨k, l, rfl⟩ := List.mem_drop_iff_getElem.1 m
    rw [List.getElem_ofFn]; exact fun f m => oV _ (ne (by simp)) f (.inl m)) oW
  have vu : pol (V j) s d * pol (S (j + 1) * P (j + 1)) s (e (j + 1)) ⊆ pol (S j * P j) s (e j) := pol_mul.trans (pol_mono (by
    rintro _ ⟨v, a, _, ⟨x, b, y, c, rfl⟩, rfl⟩
    exact ⟨x, b.imp_right fun ⟨k, l, m⟩ => ⟨k, by omega, m⟩, _, eP ▸ Set.mul_mem_mul a c,
      (Lies.apart (oS b) (new v (.inl a)) disjoint_compl_left).commute.left_comm y⟩) ee.ge)
  have o : 1 ∈ pol (V j) s d := ⟨one j, by simp⟩
  have a := rk_mono (code_mono (𝒢.cell n z) (G := G) vw)
  have b := rk_mono (code_mono (𝒢.cell n z) (G := G) ((Set.subset_mul_right _ o).trans vw))
  have c := rk_mono (code_mono (𝒢.cell n z) (G := G) ((Set.subset_mul_right _ o).trans vu))
  have oc k (a : ℕ) w := (lying (Op L) _).mul_mem ((mean k).lies_odd w) (natCast_mem _ (a ^ w i))
  obtain ⟨Q, Y, dis, on, ind, fac, oY, car, rank⟩ := exists_match (K := M) (G := G) (δ := δ) (π := fun k a => (mean k).translate i (a + 1)) (W := pol (P (j + 1)) s (e (j + 1)))
    (N := pol (g j • N) s d) (pig j) odd_large cA (cT.image even) (finite_pol fN.smul_set).countable o (pol_mono (Set.subset_mul_right _ (Set.mem_insert ..)) le_rfl) vu
    (pol_mul.trans (pol_mono (Set.mul_subset_mul (fun f m => .inr ⟨j, le_rfl, m⟩) (eP ▸ Set.subset_mul_right _ (one j))) ee.ge))
    (fun t m => 𝒢.lies_cell (new _ (m.imp And.left And.left))) (fun t m => ⟨fun v => (𝒢.lies_cell (mul oS oP m.1) v).mono (Set.image_compl_subset even.injective),
      fun _ _ => (lying (Op L) _).mul_mem (𝒢.lies_off (mul oS oP m.1)) (Lies.mono (oc ..) odd_subset)⟩) (On.mono oG odd_subset) oM (𝒢.code_le oG _)
    (le_trans (by gcongr; simpa using size) small) (by linarith) (by linarith)
    (fun k a => le_trans (rk_mono (le_trans (relImage_mono (graph_mono (pol_mono (by
      refine subset_trans (Set.mul_subset_mul (Set.insert_subset_insert fun f ⟨k, _, m⟩ => Set.mem_iUnion.2 ⟨k, m⟩) (Set.mul_subset_mul_right ?_)) tot
      rw [← List.prod_take_mul_prod_drop (List.ofFn V) j]
      exact Set.subset_mul_right _ (subset_list_prod fun N m => (List.forall_mem_ofFn_iff (P := fun N : Set _ => 1 ∈ N)).2 one N (List.mem_of_mem_take m)).1) le_rfl)) le_rfl)
      (𝒢.kernel_grid (lt_of_le_of_lt (by simp only [e]; gcongr; omega) deg) (oc k (a + 1)) (fun _ => rfl) G))) ((𝒢.kernel n0 fin).trans few))
    (fun k a => (gen k).trans (rk_mono ((spread_mono (pol_mono (Set.subset_mul_right _
      (subset_list_prod fun N m => (List.forall_mem_ofFn_iff (P := fun N : Set _ => 1 ∈ N)).2 one N (List.mem_of_mem_drop m)).1) le_self_add) le_rfl).trans (𝒢.spread_translate (fun _ => mean k) ..).ge)))
    fun a => by rw [𝒢.spread_translate]; exact fol j
  obtain ⟨w, lies, val⟩ := exists_twist (𝒢.c.comp MvPolynomial.C) Q dis ind on
  obtain ⟨Y, rfl⟩ := (Function.factorsThrough_iff (f := Θ) Y).1 fun _ _ e => fac (by simp only [e])
  refine ⟨w, Y, lies, car, fun k => ?_⟩
  filter_upwards [𝒢.eventually_rk_eq (τ := fun l b => 𝒢.c (mono l) * power (Θ k) l * w.Λ b ^ l i) (U := pol N s d) (k := g j) cT (fun _ m => m.1)
    (fun f m => new _ (.inr ⟨f, m, rfl⟩)) (oY k) fun l b => 
      Lies.mono ((lying (Op L) _).mul_mem ((mean k).lies_odd l) (Lies.mono (pow_mem (w.mem_of_le lies b) _) Set.sdiff_subset)) odd_subset] with _ e
  simp only [op, mul_assoc (𝒢.ρ _)]
  refine e.trans_le (le_trans (rk_mono (spread_le_iff.2 fun t m _ n => ?_))
    (rank k (fun t b => 𝒢.op (Θ k) t * w.Λ b ^ t.l i) fun t _ b a x m => by simp [Mean.translate_apply, val b a x _ m]))
  exact mem_spread (ρ := fun t b => 𝒢.op (Θ k) t * w.Λ b ^ t.l i) (f := g j • t) ⟨⟨_, m.1, rfl⟩, m.2⟩ n

theorem rankAt_smul (b : Laurent.Sym) (V : Set F) (B) :
    rankAt (fun f (k : Fin n) => (𝒢.p k).comp (MulSemiringAction.toRingHom _ F b) f) V B = rankAt (fun f (k : Fin n) => 𝒢.p k f) (b • V) B := by
  rw [rankAt, rankAt, ← Set.image_smul, spread_image]; rfl

theorem even_smul (n) (b : Laurent.Sym) : Even K fun k : Fin n => (𝒢.p k).comp (MulSemiringAction.toRingHom _ F b) where
  apart v w h := (𝒢.generic n).apart v w (h.smul b)
  even f e := by simp only [rankAt_smul]; exact (𝒢.generic n).even f.smul_set e
  rich f e l := by rw [rankAt_smul, ← excess_smul b]; exact (𝒢.generic n).rich f.smul_set e l

end Space

theorem Sep.smul (h : Sep N N') (g : Laurent.Sym) : Sep (g • N) (g • N') :=
  Set.forall_mem_image.2 fun a m => Set.forall_mem_image.2 fun b n => (h a m b n).smul g

theorem exists_sites_ray {V P : Fin m → Set F} {M : L.Sub ι} (f : (N ∪ U).Finite) (sep : Sep N U) (off : ∀ f ∈ N ∪ U, Lies (even ⁻¹' A)ᶜ f) (o : On A M) (p : ∀ j, P j ⊆ N)
    (v : ∀ j, V j ⊆ U) (w : W ⊆ U) (pp : Pairwise fun i j => Sep (P i) (P j)) (vv : Pairwise fun i j => Sep (V i) (V j)) (vw : ∀ j, Sep (V j) W) (j) :
    ∃ T : Set Site, T.Countable ∧ On (even '' T)ᶜ M ∧ (∀ f ∈ V j ∪ P j, Lies T f) ∧ (∀ f ∈ W, Lies Tᶜ f) ∧ ∀ k ≠ j, ∀ f ∈ V k ∪ P k, Lies Tᶜ f := by
  have sub k : V k ∪ P k ⊆ N ∪ U := fun _ m => m.symm.imp (p k ·) (v k ·)
  obtain ⟨T, c, a, b⟩ := Sep.exists_sites (N := V j ∪ P j) (M := W ∪ {f | ∃ k ≠ j, f ∈ V k ∪ P k}) (by
    rintro x (a | a) y (b | ⟨k, n, b | b⟩)
    exacts [vw j x a y b, vv n.symm x a y b, sep.symm x (v j a) y (p k b), sep x (p j a) y (w b), sep x (p j a) y (v k b), pp n.symm x a y b])
    (f.subset (sub j)) (f.subset (Set.union_subset (fun _ m => .inr (w m)) fun _ ⟨k, _, m⟩ => sub k m))
  exact ⟨T ∩ (even ⁻¹' A)ᶜ, c.mono Set.inter_subset_left, On.mono o (by rintro _ m ⟨t, n, rfl⟩; exact n.2 m), fun f m => (a f m).inter (off f (sub j m)),
    fun f m => (b f (.inl m)).mono (by simp), fun k n f m => (b f (.inr ⟨k, n, m⟩)).mono (by simp)⟩

theorem Space.matched_of_ray (𝒢 : Space K F L s) {Θ : ι → Fin s → Op L} {M : L.Sub ι} {V : Fin m → Set F} {g : Fin m → Laurent.Sym} {a b : Laurent.Sym} {G : L.Sub Unit}
    {B : ℝ} {i A'} (mean : ∀ k, 𝒢.Mean (Θ k)) (hm : 0 < m) (hn : 0 < n) (fU : U.Finite) (fN : N.Finite) (cA : A.Countable) (one : ∀ j, 1 ∈ V j)
    (sep : Sep (a • insert 1 (⋃ j, g j • N)) (b • U)) (off : ∀ f ∈ a • insert 1 (⋃ j, g j • N) ∪ b • U, Lies (even ⁻¹' A')ᶜ f) (oM : On A' M)
    (pp : Pairwise fun i j => Sep (g i • N) (g j • N)) (vv : Pairwise fun i j => Sep (V i) (V j)) (vw : ∀ j, Sep (V j) W) (v : ∀ j, V j ⊆ U) (w : W ⊆ U)
    (tot : (List.ofFn V).prod * W ⊆ U) (few : excess K n (a • insert 1 (⋃ j, g j • N) * b • U) ∅ ≤ δ) (deg : d' + m * d < z)
    (pig : ∀ j, Pigeon (onGrid (s := s) (fun k : Fin n => (𝒢.p k).comp (MulSemiringAction.toRingHom _ F b)) z) (V j ×ˢ {w | ∀ i, w i ≤ d}) (fun _ : Bool => ι) R η)
    (fol : 𝒢.enlargement₂ (b • U) d Θ M ≤ δ) (oG : On (Set.range odd) G) (gen : ∀ k, 1 - δ ≤ rk (spread (fun t _ => 𝒢.op (Θ k) t) (pol (b • W) s d') G))
    (size : n * z ^ s * rk G ≤ B) (η0 : 0 ≤ η) (small : η * B ≤ δ) (many : 2 * B ≤ m * δ) : 𝒢.Matched i N d Θ M R ((9 * Nat.card ι + 10) * δ) A := by
  have f : (a • insert 1 (⋃ j, g j • N)).Finite := ((Set.finite_iUnion fun _ => fN.smul_set).insert 1).smul_set
  have e : b • ((List.ofFn V).prod * W) = (List.ofFn (b • V ·)).prod * b • W := by
    refine (Set.image_mul (MulSemiringAction.toRingHom _ F b)).trans ?_
    rw [Set.image_list_prod, List.map_ofFn]; rfl
  have sites := exists_sites_ray (V := (b • V ·)) (P := fun j => (a * g j) • N) (f.union fU.smul_set) sep off oM
    (fun j => by rw [mul_smul]; exact Set.smul_set_mono fun f m => .inr (Set.mem_iUnion.2 ⟨j, m⟩)) (fun j => Set.smul_set_mono (v j)) (Set.smul_set_mono w)
    (fun i j n => by simpa only [mul_smul] using (pp n).smul a) (fun i j n => (vv n).smul b) fun j => (vw j).smul b
  exact 𝒢.matched_of mean (b • V ·) (a * g ·) hm hn (f.mul fU.smul_set) fN cA (fun j => ⟨1, one j, smul_one b⟩) sites
    (Set.mul_subset_mul (by simp [mul_smul, Set.smul_set_insert, Set.smul_set_iUnion]) (e ▸ Set.smul_set_mono tot)) few deg
    (fun j => (pig j).mono fun f m => ⟨⟨b • f.1, f.2⟩, ⟨⟨_, m.1, rfl⟩, m.2⟩, funext fun _ => 𝒢.cell_apply ..⟩)
    (fun j => le_trans (excess_mono₃ (spread_mono (pol_mono (Set.smul_set_mono (v j)) le_rfl) le_rfl) le_rfl) fol) oG gen size η0 small many

variable {E : Type} [AddCommGroup E] [Module ℚ E] {dim : ℕ} (X : Variety K E dim) {D : Val E → ℝ} {𝒩 : Set (Set X.F)}

theorem eventually_finite : ∀ᶠ N in X.sections D, N.Finite := mem_inf_of_left (mem_principal_self _)

theorem eventually_part (h : 𝒩 ∈ X.sections D) : ∀ᶠ N in X.sections D, ∀ g : Laurent.Sym, ∀ N' ⊆ g • N, N' ∈ 𝒩 := by
  filter_upwards [X.eventually_span h, eventually_finite X] with N h f g N' l
  exact h g⁻¹ N' (f.smul_set.subset l) ((Set.subset_smul_set_iff.1 l).trans Submodule.subset_span)

theorem exists_unions (α : Type) [Finite α] (h : 𝒩 ∈ X.sections D) : ∃ 𝒰 ∈ X.sections D, ∀ N : α → Set X.F, (∀ a, N a ∈ 𝒰) → ⋃ a, N a ∈ 𝒩 := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ t : Finset α, ∃ 𝒰 ∈ X.sections D, ∀ N : α → Set X.F, (∀ a, N a ∈ 𝒰) → ⋃ a ∈ t, N a ∈ 𝒩 by simpa using this .univ
  intro t
  induction t using Finset.induction generalizing 𝒩 with
  | empty =>
    obtain ⟨_, h⟩ := ((X.tendsto_pad D).eventually (eventually_part X h)).exists
    exact ⟨_, univ_mem, fun _ _ => h 1 _ (by simp)⟩
  | insert a t _ ih =>
    obtain ⟨𝒰, u, h⟩ := mem_prod_self_iff.1 (X.tendsto_union h)
    obtain ⟨𝒱, v, k⟩ := ih u
    exact ⟨_, inter_mem u v, fun N m => Finset.set_biUnion_insert a t N ▸ @h (_, _) ⟨(m a).1, k N fun a => (m a).2⟩⟩

theorem exists_step {k : ℝ} (hard : RamanujanBound.HardWith L k) {𝒢 : Space K X.F L s} (gen : 𝒢.Generated (X.sections 0)) (i : Fin s) (ι : Type) [Finite ι]
    (pos : 0 ≤ D) (hδ : 0 < δ) (narrow : 𝒩 ∈ X.sections 0) : ∃ R, ∀ᶠ N in X.sections D, ∃ V ∈ 𝒩, 1 ∈ V ∧ V.Finite ∧ ∀ d Θ (M : L.Sub ι) (A : Set Site),
      A.Countable → (∀ k, 𝒢.Mean (Θ k)) → (∀ᶠ g in away V, 𝒢.enlargement₂ (g • V) d Θ M ≤ δ) → 𝒢.Matched i N d Θ M R ((9 * Nat.card ι + 10) * δ) A := by
  have := charZero_of_injective_ringHom (𝒢.c.comp MvPolynomial.C).injective
  obtain ⟨γ, hγ, gen⟩ := gen δ hδ
  obtain ⟨θ, hθ, l₁, l₂, l₃⟩ : ∃ θ > (0 : ℝ), θ ≤ δ ∧ θ ≤ γ ∧ θ ≤ 1 / 4 := ⟨min δ (min γ (1 / 4)), by positivity, by simp, by simp, by simp⟩
  obtain ⟨e, C, rays⟩ := X.exists_ray D (inter_mem narrow (inter_mem (eventually_finite X) (eventually_part X gen))) hθ
  obtain ⟨B, eB⟩ : ∃ B, (|C| + 2) * 4 ^ s / γ = B := ⟨_, rfl⟩
  have hB : 0 < B := by rw [← eB]; positivity
  obtain ⟨m, many⟩ := exists_nat_gt (2 * B / δ)
  have hm : 0 < m := Nat.cast_pos.1 (lt_trans (by positivity) many)
  obtain ⟨R, grids⟩ := Grids.out k (|C| + 2) e s (4 * m) m (fun _ : Bool => ι) (η := δ / B) (by omega) (by positivity)
  obtain ⟨𝒰, u, rays⟩ := exists_unions X (Option (Fin m)) rays
  use R
  filter_upwards [eventually_part X u, eventually_finite X] with N part fN
  obtain ⟨g, pp⟩ : ∃ g : Fin m → Laurent.Sym, Pairwise fun i j => Sep (g i • N) (g j • N) := by
    choose g h using fun j : Fin m => exists_move_on (QuaternionForms.copySites default j) fN
    exact ⟨g, fun i j n => Set.forall_mem_image.2 fun a x => Set.forall_mem_image.2 fun b y =>
      h i a x ▸ h j b y ▸ QuaternionForms.fresh_apart_fresh _ (Fin.val_injective.ne n) a b⟩
  obtain ⟨μ, hμ, r, ⟨narrow, fr, gen⟩, few⟩ := rays (·.elim {1} (g · • N)) (Option.forall.2 ⟨X.one_mem_sections (X.sections_mono pos u), fun j => part _ _ le_rfl⟩)
  rw [show ⋃ a : Option (Fin m), a.elim {1} (g · • N) = insert 1 (⋃ j, g j • N) from Set.iUnion_option _] at few
  have fN' : (insert 1 (⋃ j, g j • N)).Finite := (Set.finite_iUnion fun _ => fN.smul_set).insert 1
  refine ⟨_, narrow, ⟨[], by simp⟩, fr, fun d Θ M A cA mean ⟨A₁, c₁, fol⟩ => ?_⟩
  obtain ⟨A₂, c₂, oM⟩ := exists_on M
  obtain ⟨a, b, sep, off, eq⟩ := exists_tens_off K fN' fr (c₁.union (c₂.preimage even.injective))
  obtain ⟨n, hn, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ C * μ ≤ n ∧ n ≤ (|C| + 2) * μ := ⟨⌊|C| * μ⌋₊ + 1, by simp,
    by push_cast; nlinarith [Nat.lt_floor_add_one (|C| * μ), le_abs_self C], by push_cast; linarith [Nat.floor_le (a := |C| * μ) (by positivity)]⟩
  replace few := (eq n).trans_le ((Variety.excess_mono lo le_rfl le_rfl).trans few)
  obtain ⟨V, one, vv, vw, tot, pig⟩ := grids _ r d hard (𝒢.even_smul n b) hn (by positivity) hi (by linarith) (by
    rw [𝒢.rankAt_smul, div_eq_mul_one_div]
    refine (𝒢.few n (Set.Finite.smul_set fr)).trans (mul_le_mul_of_nonneg_left (le_trans ?_ (few.trans l₃)) n.cast_nonneg)
    exact Variety.excess_mono le_rfl (Set.subset_mul_right _ ⟨1, .inl rfl, smul_one a⟩) le_rfl)
  have ⟨o, sub⟩ := subset_list_prod (l := List.ofFn V) (List.forall_mem_ofFn_iff.2 one)
  have v j : V j ⊆ r.prod := ((sub _ (by simp)).trans (Set.subset_mul_left _ (r.one_mem _))).trans tot
  have w : r.V (0, 0) ⊆ r.prod := (Set.subset_mul_right _ o).trans tot
  obtain ⟨A₃, a₃, c₃, oΘ⟩ := (lies_pi.2 fun k => lies_pi.2 (mean k).lies).exists_countable
  obtain ⟨G, oG, size, gen⟩ := gen b _ (Set.smul_set_mono w) μ (m * (d + 1)) A₃ c₃ ⟨1, r.one_mem _, smul_one b⟩ hμ
    (by have := r.rich (l := 0) (k := 0) one_pos; rw [excess_smul]; simp only [mul_zero, pow_zero, div_one] at this; linarith)
  refine 𝒢.matched_of_ray (B := B) (d' := m * (d + 1)) mean hm hn fr fN cA one sep (fun f m => (off f m).mono (by simp)) oM pp vv vw v w tot (few.trans l₁)
    (by clear * - hm; nlinarith) pig (fol b fun f m => (off _ (.inr ⟨f, m, rfl⟩)).mono (by simp)) (On.mono oG (Set.union_subset 𝒢.ambient.subset Set.sdiff_subset))
    (fun k => ?_) ?_ (by positivity) (div_mul_cancel₀ _ hB.ne').le ((div_le_iff₀ hδ).1 many.le)
  · rwa [Space.spread_units (A := A₃) (ρ := fun t _ => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (v := fun t : Term X.F _ => power (Θ k) t.l)
      (On.mono oG fun _ m n => m.elim (a₃ n).2 (·.2 n)) (fun _ => power_mem (IsUnit.submonoid _) (mean k).isUnit)
      (fun _ => power_mem (lying (Op L) _).toSubmonoid (oΘ.apply k).apply) fun _ _ => by rw [Space.op, mul_assoc]]
  have := rk_nonneg G
  push_cast at size ⊢
  calc _ ≤ (|C| + 2) * μ * (4 * (m * (d + 1) + 1)) ^ s * rk G := by clear * - hi hμ this; gcongr ?_ * ?_ ^ s * _; linarith
    _ = B * (γ * (μ * (m * (d + 1) + 1) ^ s) * rk G) := by rw [← eB, mul_pow]; field_simp
    _ ≤ _ := mul_le_of_le_one_right hB.le size

end Grand.Transport
