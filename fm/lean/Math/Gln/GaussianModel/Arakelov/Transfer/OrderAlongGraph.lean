import Gln.GaussianModel.Arakelov.Transfer.SubspaceLattices
import Gln.GaussianModel.Varieties.Transfer.GeneratedSubspaces

noncomputable section
namespace Arakelov.Transfer
open MvPolynomial Filter
open Function hiding eval graph
open GaussianVarieties.Transfer (box mem_box box_mono box_le monomial_mem_box remOn pow_mem_sup)
open Fintype (card)
open scoped Polynomial
variable {k L : Type} [Field k] [Fintype L] [DecidableEq L] {z : L}

section
variable {R : Type} [CommRing R] {F F' G H : MvPolynomial L R} {N N' : L → ℕ} {n n' m w : ℕ} {g : L → R} {p : R[X]}

def graph (z : L) (F : MvPolynomial L R) (n : ℕ) : Ideal (MvPolynomial L R) := .span {(X z - F) ^ n}
def around (z : L) (g : L → R) (n : ℕ) : Ideal (MvPolynomial L R) := ⨆ l : {l // l ≠ z}, graph l.1 (C (g l)) n

theorem mem_graph : G ∈ graph z F n ↔ (X z - F) ^ n ∣ G := Ideal.mem_span_singleton
theorem graph_C (c : R) : graph z (C c) n = .span {Polynomial.aeval (X z) ((.X - .C c) ^ n : R[X])} := by simp [graph]

theorem sub_pow_mem (h : z ∉ F.vars) (g n) : (F - C (eval g F)) ^ (card L * n + 1) ∈ around z g n := by
  obtain ⟨f, rfl⟩ := F.exists_rename_eq_of_vars_subset_range (Subtype.val (p := (· ≠ z))) Subtype.val_injective fun l m => ⟨⟨l, by rintro rfl; exact h m⟩, rfl⟩
  have : rename Subtype.val f - C (eval g (rename Subtype.val f)) ∈ Ideal.span (.range fun l : {l // l ≠ z} => X l.1 - C (g l)) := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C => simp
    | add _ _ x y => convert add_mem x y using 1; simp; ring
    | mul_X f l x =>
      convert add_mem (Ideal.mul_mem_right (X l.1) _ x) (Ideal.mul_mem_left _ (C (eval g (rename Subtype.val f))) (Ideal.subset_span ⟨l, rfl⟩)) using 1; simp; ring
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 this
  rw [← e]
  refine Ideal.pow_mem_of_pow_mem _ (Ideal.span_le.2 ?_ (Ideal.sum_pow_mem_span_pow _ _ n)) (by gcongr; exact Fintype.card_subtype_le _)
  rintro _ ⟨l, -, rfl⟩
  exact Ideal.mem_iSup_of_mem l (mem_graph.2 (pow_dvd_pow_of_dvd_of_le (dvd_mul_left ..) n.le_succ))

theorem graph_le (h : z ∉ F.vars) (g) (l : card L * m + 1 + n < n') : graph z F n' ≤ around z g m ⊔ graph z (C (eval g F)) n :=
  (Ideal.span_singleton_le_iff_mem _).2 (pow_mem_sup (a := -1 * (F - C (eval g F))) (by rw [mul_pow]; exact Ideal.mul_mem_left _ _ (sub_pow_mem h g m))
    (Ideal.mem_span_singleton_self _) l (by ring))
theorem le_graph (h : z ∉ F.vars) (g) (l : card L * m + 1 + n < n') : graph z (C (eval g F)) n' ≤ around z g m ⊔ graph z F n :=
  (Ideal.span_singleton_le_iff_mem _).2 (pow_mem_sup (sub_pow_mem h g m) (Ideal.mem_span_singleton_self _) l (by ring))

theorem eq_zero_of_dvd (h : p.Monic) (b : G ∈ box R N) (d : Polynomial.aeval (X z) p ∣ G) (l : Nontrivial R → N z ≤ p.natDegree) : G = 0 := by
  nontriviality R
  rw [← (GaussianVarieties.Transfer.remOn_eq_zero h).2 d, GaussianVarieties.Transfer.remOn_apply, (Polynomial.modByMonic_eq_self_iff (h.map _)).2, GaussianVarieties.Transfer.eval_along]
  rw [h.degree_map, Polynomial.degree_eq_natDegree h.ne_zero]
  exact (GaussianVarieties.Transfer.degree_along_lt b).trans_le (mod_cast l ‹_›)

theorem monic_pow (c : R) (n : ℕ) : ((.X - .C c) ^ n : R[X]).Monic := (Polynomial.monic_X_sub_C _).pow _
@[simp] theorem natDegree_pow [Nontrivial R] (c : R) (n : ℕ) : ((.X - .C c) ^ n : R[X]).natDegree = n := by simp [(Polynomial.monic_X_sub_C c).natDegree_pow]

theorem mem_of_leaves {q : L → R[X]} (hq : ∀ l, (q l).Monic) (hp : p.Monic) (b : G ∈ box R N)
    (m : G ∈ (⨆ l : {l // l ≠ z}, Ideal.span {Polynomial.aeval (X l.1 : MvPolynomial L R) (q l)}) ⊔ .span {Polynomial.aeval (X z) p}) (Y : AddSubmonoid _)
    (h : ∀ l ≠ z, ∀ H ∈ box R N, Polynomial.aeval (X l) (q l) ∣ H → H ∈ Y) (h' : ∀ H ∈ box R N, Polynomial.aeval (X z) p ∣ H → H ∈ Y) : G ∈ Y := by
  have mon (l) : (update q z p l).Monic := by obtain rfl | e := eq_or_ne l z <;> simp [*]
  refine Submodule.iSup_induction _ (motive := (· ∈ Y)) (GaussianVarieties.Transfer.mem_iSup_leaf mon b (SetLike.le_def.1 ?_ m)) (fun l H ⟨b, e⟩ => ?_) Y.zero_mem fun _ _ => Y.add_mem
  · exact sup_le (iSup_le fun l => le_iSup_of_le l.1 (by simp [l.2])) (le_iSup_of_le z (by simp))
  · have := (GaussianVarieties.Transfer.remOn_eq_zero (mon l)).1 e
    obtain rfl | ne := eq_or_ne l z
    exacts [h' H b (by simpa using this), h l ne H b (by simpa [ne] using this)]

theorem mem_of_around {c : R} (b : G ∈ box R N) (e : G ∈ around z g m ⊔ graph z (C c) n) (Y : AddSubmonoid _)
    (h : ∀ l ≠ z, ∀ H ∈ box R N, H ∈ graph l (C (g l)) m → H ∈ Y) (h' : ∀ H ∈ box R N, H ∈ graph z (C c) n → H ∈ Y) : G ∈ Y := by
  simp only [around, graph_C, Ideal.mem_span_singleton] at *
  exact mem_of_leaves (fun l => monic_pow (g l) m) (monic_pow ..) b e Y h h'

theorem eq_zero_of_graph {c : R} (b : G ∈ box R N) (e : G ∈ graph z (C c) n) (l : N z ≤ n) : G = 0 :=
  eq_zero_of_dvd (monic_pow c n) b (Ideal.mem_span_singleton.1 (graph_C (z := z) c ▸ e)) fun _ => by simpa

theorem graph_of_grid (k : Type) [Field k] [CharZero k] [Algebra k R] {M : ℕ} (h : z ∉ F.vars) (b : G ∈ box R fun _ => w)
    (e : ∀ a : L → Fin M, G ∈ around z (fun l => ((a l).1 : R)) m ⊔ graph z F n) (l : (F.totalDegree + 1) * (card L * w) < M * m) : G ∈ graph z F n := by
  nontriviality R
  have : NeZero M := ⟨by rintro rfl; simp at l⟩
  let q : R[X] := ∏ a : Fin M, (.X - .C (a : R)) ^ m
  have mem := GaussianVarieties.Transfer.mem_of_grid (x := fun (l : {l // l ≠ z}) (a : Fin M) => (X l.1 - C (a : R)) ^ m) (G := G) (Z := graph z F n)
    (fun a => by simpa only [around, graph, Subtype.val_injective.extend_apply] using e (extend Subtype.val a 0))
    fun l a b ne => by
      simpa using ((Polynomial.pairwise_coprime_X_sub_C ((Nat.cast_injective (R := k)).comp Fin.val_injective) ne).pow (m := m) (n := m)).map
        (Polynomial.aeval (X l.1 : MvPolynomial L R)).toRingHom
  let s (f : MvPolynomial L R) := aeval (R := R) (update X z (X z + f))
  have fix (f) : s f F = F := hom_congr_vars (f₁ := (s f).toRingHom) (f₂ := .id _) (by ext1; simp) (fun l m _ => by simp [s, ne_of_mem_of_not_mem m h]) rfl
  have inv : (s (-F)).comp (s F) = .id .. := algHom_ext fun l => by
    obtain rfl | e := eq_or_ne l z
    · rw [AlgHom.comp_apply, aeval_X, update_self, map_add, fix]; simp [s]
    · simp [s, e]
  suffices X z ^ n ∣ s F G by simpa [↓show s (-F) (s F G) = G from congr($inv G), s, sub_eq_add_neg, mem_graph] using map_dvd (s (-F)) this
  have bx : s F G ∈ box R fun _ => M * m := GaussianVarieties.Transfer.mem_box_of_totalDegree fun _ => by
    grw [GaussianVarieties.Transfer.totalDegree_aeval_le (d := F.totalDegree + 1), GaussianVarieties.Transfer.totalDegree_le_of_mem_box b]
    · simpa using l
    · intro l; obtain rfl | e := eq_or_ne l z
      · grw [update_self, totalDegree_add]; simp
      · simp [e]
  refine Ideal.mem_span_singleton.1 (mem_of_leaves (z := z) (q := fun _ => q) (fun _ => Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_pow ..)
    (Polynomial.monic_X_pow n) bx ?_ (Ideal.span _).toAddSubmonoid (fun l _ H b d => ?_) fun H _ d => Ideal.mem_span_singleton.2 (by simpa using d))
  · refine Ideal.mem_comap.1 (SetLike.le_def.1 (sup_le (iSup_le fun l => ?_) ?_) mem) <;> refine (Ideal.span_singleton_le_iff_mem _).2 ?_
    · exact Ideal.mem_sup_left (Ideal.mem_iSup_of_mem l (Ideal.subset_span (by simp [s, q, l.2])))
    · exact Ideal.mem_sup_right (Ideal.subset_span (by simp only [map_pow, map_sub, fix]; simp [s]))
  · rw [eq_zero_of_dvd (Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_pow ..) b d fun _ => by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_pow ..]; simp [-map_natCast]]
    exact zero_mem _

theorem mul_mem_box (b : H ∈ box R N) (l : ∀ l, 0 < N l → G.degreeOf l + N l ≤ N' l) : G * H ∈ box R N' := mem_box.2 fun m h j => by
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h)
  have := mem_box.1 b y hy j; have := monomial_le_degreeOf j hx; have := l j
  simp; omega

theorem degreeOf_graph_le (l : L) : ((X z - F) ^ n).degreeOf l ≤ n * max (if l = z then 1 else 0) (F.degreeOf l) := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · simp [Subsingleton.elim ((X z - F) ^ n) 0]
  · grw [degreeOf_pow_le, degreeOf_sub_le, degreeOf_X]

theorem prod_mem_box {q : L → R[X]} (h : ∀ l, (q l).degree < N l) : ∏ l, Polynomial.aeval (X l) (q l) ∈ box R N := by
  have k (l) : q l = ∑ j : Fin (N l), .monomial j ((q l).coeff j) := by rw [Polynomial.sum_fin (fun j (c : R) => Polynomial.monomial j c) (by simp) (h l), Polynomial.sum_monomial_eq]
  rw [Finset.prod_congr rfl fun l _ => by rw [k l, map_sum], Finset.prod_univ_sum]
  refine sum_mem fun m _ => ?_
  convert monomial_mem_box (m := Finsupp.equivFunOnFinite.symm (m ·)) (∏ l, (q l).coeff (m l)) fun l => (m l).2
  simp [Finset.prod_mul_distrib, monomial_eq]

theorem monomial_eq_prod (m : L →₀ ℕ) : monomial m (1 : R) = ∏ l, Polynomial.aeval (X l) (.X ^ m l : R[X]) := by simp [monomial_eq]

theorem exists_quotient {c : R} (b : G ∈ box R N) (e : G ∈ graph z (C c) n) : ∃ H ∈ box R (update N z (N z - n)), (X z - C c) ^ n * H = G := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨0, zero_mem _, by subsingleton⟩
  let p : R[X] := (.X - .C c) ^ n
  suffices box R N ≤ ((box R (update N z (N z - n))).map (.mulLeft R ((X z - C c) ^ n))).comap (.id - remOn z p) by
    simpa [(GaussianVarieties.Transfer.remOn_eq_zero (monic_pow c n)).2 (Ideal.mem_span_singleton.1 (graph_C (z := z) c ▸ e)), p] using this b
  refine box_le fun m h => ⟨_, prod_mem_box (q := update (.X ^ m ·) z (.X ^ m z /ₘ p)) fun l => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne l z
    · rw [update_self, update_self]
      by_cases x : m l < n
      · rw [(Polynomial.divByMonic_eq_zero_iff (monic_pow ..)).2 (Polynomial.degree_lt_degree (by simpa))]; exact WithBot.bot_lt_coe _
      · refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
        rw [Polynomial.natDegree_divByMonic _ (monic_pow ..)]; have := h l; simp; omega
    · simpa [ne] using h l
  · have k (q : R[X]) : ∏ l, Polynomial.aeval (X l) (update (fun l => (.X ^ m l : R[X])) z q l) = monomial (m.erase z) (1 : R) * Polynomial.aeval (X z) q := by
      rw [monomial_eq_prod, Fintype.prod_eq_prod_compl_mul z, Fintype.prod_eq_prod_compl_mul z]
      simpa using congrArg (· * Polynomial.aeval (X z : MvPolynomial L R) q) (Finset.prod_congr rfl (by simp +contextual))
    have r : remOn z p (X z ^ m z) = Polynomial.aeval (X z) (.X ^ m z %ₘ p) := by
      simp [GaussianVarieties.Transfer.remOn_apply, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_modByMonic _ (monic_pow c n), p]
    have d := congrArg (Polynomial.aeval (X z : MvPolynomial L R)) (Polynomial.modByMonic_add_div (.X ^ m z) p)
    rw [k, GaussianVarieties.Transfer.monomial_split z m, LinearMap.sub_apply, GaussianVarieties.Transfer.remOn_mul (GaussianVarieties.Transfer.erase_mem_free ..), r]
    simp [p] at d ⊢; linear_combination monomial (m.erase z) (1 : R) * d

theorem exists_thin (b : H ∈ box R N) (z g m) : ∃ H' ∈ box R (update (fun _ => m) z (N z)), H - H' ∈ around z g m := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨0, zero_mem _, Subsingleton.elim 0 (H - 0) ▸ zero_mem _⟩
  let π := Ideal.Quotient.mkₐ R (around z g m)
  suffices box R N ≤ ((box R (update (fun _ => m) z (N z))).map π.toLinearMap).comap π.toLinearMap from (this b).imp fun _ h => ⟨h.1, Ideal.Quotient.eq.1 h.2.symm⟩
  refine box_le fun e h => ⟨_, prod_mem_box (q := update (fun l => .X ^ e l %ₘ (.X - .C (g l)) ^ m) z (.X ^ e z)) fun l => ?_, ?_⟩
  · obtain rfl | ne := eq_or_ne l z
    · simpa using h l
    · simpa [ne, Polynomial.degree_eq_natDegree (monic_pow (g l) m).ne_zero] using Polynomial.degree_modByMonic_lt (.X ^ e l) (monic_pow (g l) m)
  · change π _ = π _
    rw [monomial_eq_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    obtain rfl | ne := eq_or_ne l z
    · simp
    · rw [update_of_ne ne, ← Polynomial.aeval_algHom_apply, Polynomial.aeval_modByMonic_eq_self_of_root, Polynomial.aeval_algHom_apply]
      rw [Polynomial.aeval_algHom_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_iSup_of_mem ⟨l, ne⟩ (Ideal.subset_span (by simp)))

theorem exists_cofactor (h : z ∉ F.vars) (b : G ∈ box R N) (e : G ∈ graph z (C (eval g F)) n') (l : card L * m + 1 + n < n') :
    ∃ H ∈ box R (update (fun _ => m) z (N z - n)), G - (X z - F) ^ n * H ∈ around z g m := by
  obtain ⟨H, b', rfl⟩ := exists_quotient b e
  have dz : F.degreeOf z = 0 := by simpa [mem_vars_iff_degreeOf_ne_zero] using h
  suffices (X z - C (eval g F)) ^ n' * H ∈ (box R (update (fun _ => m) z (N z - n))).map (.mulLeft R ((X z - F) ^ n)) ⊔ (around z g m).restrictScalars R by
    obtain ⟨_, ⟨H, b, rfl⟩, y, m, e⟩ := Submodule.mem_sup.1 this
    exact ⟨H, b, by simpa [← e]⟩
  rw [← sub_add_sub_cancel (X z) F (C _), add_pow, Finset.sum_mul]
  refine sum_mem fun j mem => ?_
  by_cases x : j < n
  · exact Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_pow_mem _ (sub_pow_mem h g m) (by omega)))))
  obtain ⟨j, rfl⟩ := exists_add_of_le (not_lt.1 x)
  let Q := (X z - F) ^ j * (F - C (eval g F)) ^ (n' - (n + j)) * C (n'.choose (n + j) : R)
  have dq : Q.degreeOf z ≤ j := by
    unfold Q; grw [degreeOf_mul_le, degreeOf_mul_le, degreeOf_graph_le, degreeOf_pow_le, degreeOf_sub_le, degreeOf_C, degreeOf_C]; simp [dz]
  obtain ⟨H', b, k⟩ := exists_thin (mul_mem_box (G := Q) (N' := update (fun l => Q.degreeOf l + N l) z (N z - n)) b' fun l => by
    obtain rfl | ne := eq_or_ne l z
    · simp at mem ⊢; omega
    · simp [ne]) z g m
  exact Submodule.mem_sup.2 ⟨_, ⟨H', by simpa using b, rfl⟩, _, Ideal.mul_mem_left _ ((X z - F) ^ n) k, by simp [Q]; ring⟩

variable (k) [Algebra k R]

variable (R) in
abbrev brick (N : L → ℕ) : Submodule k (MvPolynomial L R) := (box R N).restrictScalars k
def sheet (w : ℕ) (z : L) (F : MvPolynomial L R) (n : ℕ) : Submodule k (MvPolynomial L R) := (brick k R fun _ => w) ⊓ (graph z F n).restrictScalars k
end

theorem sheets_le {R : Type} [CommRing R] [Algebra k R] {w m : ℕ} {g : L → R} {I : Ideal (MvPolynomial L R)} {T : Submodule k _} {G}
    (e : G ∈ (⨆ l : {l // l ≠ z}, sheet k w l.1 (C (g l)) m) ⊔ T) (h : ∀ G ∈ T, G ∈ around z g m ⊔ I) : G ∈ around z g m ⊔ I := by
  refine sup_le (c := (around z g m ⊔ I).restrictScalars k) (iSup_le fun l => ?_) h e
  exact fun _ m => Ideal.mem_sup_left (Ideal.mem_iSup_of_mem l m.2)

variable [CharZero k] {U : Ruler} {R : U → Type} [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)] (𝒟 : Closed U.l fun i => brick k (R i) fun _ : L => U.w i)
  {F : ∀ i, MvPolynomial L (R i)} {c : ℝ}

def Closed.Tight (z : L) (F : ∀ i, MvPolynomial L (R i)) (c : ℝ) : Prop := ∀ n n', 0 < n → n < n' → n' ≤ c →
  ∃ T, 𝒟.Mem T ∧ ∀ᶠ i in U.l, sheet k (U.w i) z (F i) (U.part n' i) ≤ T i ∧ ∀ G ∈ T i, G ∈ graph z (F i) (U.part n i)

variable {𝒟}

theorem tight_of_grid (free : ∀ i, z ∉ (F i).vars) {d : ℕ} (deg : ∀ i, (F i).totalDegree ≤ d)
    (h : ∀ n n', 0 < n → n < n' → n' ≤ c → ∃ δ > 0, ∀ a : L → ℕ, ∃ T, 𝒟.Mem T ∧ ∀ᶠ i in U.l, sheet k (U.w i) z (F i) (U.part n' i) ≤ T i ∧
      ∀ G ∈ T i, G ∈ around z (a · : L → R i) (U.part δ i) ⊔ graph z (F i) (U.part n i)) : 𝒟.Tight z F c := fun n n' p l l' => by
  obtain ⟨δ, pos, h⟩ := h n n' p l l'
  obtain ⟨M, hM⟩ := exists_lt_nsmul pos ((d + 1 : ℕ) * (card L * 1) : ℝ)
  have : NeZero M := ⟨by rintro rfl; exact hM.not_ge (by rw [zero_smul]; positivity)⟩
  choose T m h using fun a : L → Fin M => h (a ·)
  refine ⟨_, 𝒟.iInf m, ?_⟩
  filter_upwards [eventually_all.2 h, show ∀ᶠ i in U.l, (d + 1) * (card L * U.w i) < M * U.part δ i by by_rates; simpa using hM] with i h l
  refine ⟨le_iInf fun a => (h a).1, fun G e => ?_⟩
  rw [Submodule.mem_iInf] at e
  exact graph_of_grid k (free i) (𝒟.le (m 0) i (e 0)) (fun a => (h a).2 G (e a)) (by grw [deg i]; exact l)

theorem tight_graph (free : ∀ i, z ∉ (F i).vars) {d : ℕ} (deg : ∀ i, (F i).totalDegree ≤ d)
    (nat : ∀ (l) (a : ℕ) (t), 𝒟.Mem fun i => sheet k (U.w i) l (C (a : R i)) (U.part t i))
    (val : ∀ (a : L → ℕ) (t), 𝒟.Mem fun i => sheet k (U.w i) z (C (eval (R := R i) (a ·) (F i))) (U.part t i)) : 𝒟.Tight z F c :=
  tight_of_grid free deg fun n n' p l _ => by
    obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (half_pos (sub_pos.2 l)) (card L)
    refine ⟨δ, pos, fun a => ⟨_, 𝒟.sup (𝒟.iSup fun l : {l // l ≠ z} => nat l (a l) δ) (val a ((n + n') / 2)), ?_⟩⟩
    filter_upwards [show ∀ᶠ i in U.l, card L * U.part δ i + 1 + U.part ((n + n') / 2) i < U.part n' i by by_rates; linarith,
      show ∀ᶠ i in U.l, card L * U.part δ i + 1 + U.part n i < U.part ((n + n') / 2) i by by_rates; linarith] with i l₁ l₂
    refine ⟨fun G m => mem_of_around m.1 (graph_le (free i) (a ·) l₁ m.2) (Submodule.toAddSubmonoid _)
      (fun l ne _ b e => Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨l, ne⟩ ⟨b, e⟩)) fun _ b e => Submodule.mem_sup_right ⟨b, e⟩, ?_⟩
    exact fun G e => sheets_le e fun _ m => le_graph (free i) (a ·) l₂ m.2

theorem tight_eval (free : ∀ i, z ∉ (F i).vars) (g : ∀ i, L → R i) (nat : ∀ (l) (a : ℕ) (t), 𝒟.Mem fun i => sheet k (U.w i) l (C (a : R i)) (U.part t i))
    (thin : ∀ t, 𝒟.Mem fun i => (brick k (R i) fun _ => U.w i) ⊓ brick k (R i) (update (fun _ => U.part t i) z (U.w i)))
    (val : ∀ l ≠ z, 𝒟.Tight l (fun i => C (g i l)) c)
    (along : ∀ n n', 0 < n → n < n' → n' ≤ c → ∃ Z, 𝒟.Mem Z ∧ ∀ᶠ i in U.l, (∀ G ∈ Z i, G ∈ graph z (F i) (U.part n i)) ∧
      ∀ H ∈ box (R i) (update (fun _ => U.part c i) z (U.w i - U.part n' i)), (X z - F i) ^ U.part n' i * H ∈ Z i) (le : c ≤ 1) :
    𝒟.Tight z (fun i => C (eval (g i) (F i))) c := tight_of_grid (by simp) (d := 0) (by simp) fun n n' p l l' => by
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (div_pos (sub_pos.2 l) three_pos) (2 * card L + 2)
  have : 0 ≤ card L * δ := by positivity
  obtain ⟨Z, mZ, hZ⟩ := along ((2 * n + n') / 3) ((n + 2 * n') / 3) (by linarith) (by linarith) (by linarith)
  choose T mT hT using fun l : {l // l ≠ z} => val l l.2 δ (2 * δ) pos (by linarith) (by linarith)
  refine ⟨δ, pos, fun a => ⟨_, 𝒟.sup (𝒟.iSup fun l : {l // l ≠ z} => nat l (a l) δ) (𝒟.inf (thin δ) (𝒟.sup (𝒟.iSup mT) mZ)), ?_⟩⟩
  filter_upwards [hZ, eventually_all.2 hT, show ∀ᶠ i in U.l, card L * U.part (2 * δ) i + 1 + U.part ((n + 2 * n') / 3) i < U.part n' i by by_rates; linarith,
    show ∀ᶠ i in U.l, card L * U.part δ i + 1 + U.part n i < U.part ((2 * n + n') / 3) i by by_rates; linarith,
    show ∀ᶠ i in U.l, U.part (2 * δ) i < U.part c i by by_rates; linarith, show ∀ᶠ i in U.l, U.part δ i < U.w i by by_rates; linarith] with i hZ hT l₁ l₂ l₃ l₄
  have sum {g : L → R i} {m G} (b : G ∈ box (R i) fun _ => U.w i) (e : G ∈ around z g m) : G ∈ ⨆ l : {l // l ≠ z}, sheet k (U.w i) l.1 (C (g l)) m :=
    mem_of_around (c := 0) (n := U.w i) b (Ideal.mem_sup_left e) (Submodule.toAddSubmonoid _) (fun l ne _ b e => Submodule.mem_iSup_of_mem ⟨l, ne⟩ ⟨b, e⟩)
      fun _ b e => eq_zero_of_graph b e le_rfl ▸ zero_mem _
  constructor
  · rintro G ⟨b, e⟩
    obtain ⟨H, b', rfl⟩ := exists_quotient b e
    obtain ⟨H', b', near⟩ := exists_thin b' z (a ·) (U.part δ i)
    set P := (X z - C (eval (g i) (F i))) ^ U.part n' i
    have t : P * H' ∈ box (R i) (update (fun _ => U.part δ i) z (U.w i)) := mul_mem_box b' fun l => by
      have : P.degreeOf l ≤ _ := degreeOf_graph_le l
      obtain rfl | ne := eq_or_ne l z
      · simp at this ⊢; omega
      · simp [ne] at this ⊢; omega
    have t' : P * H' ∈ box (R i) fun _ => U.w i := box_mono (fun l => by obtain rfl | ne := eq_or_ne l z; simp; simp [ne, l₄.le]) t
    obtain ⟨Q, q, r⟩ := exists_cofactor (free i) t (mem_graph.2 (dvd_mul_right ..)) l₁
    replace q := hZ.2 Q (box_mono (fun l => by obtain rfl | ne := eq_or_ne l z; simp; simp [ne, l₃.le]) q)
    have x := sum (sub_mem b t') (mul_sub P H H' ▸ Ideal.mul_mem_left _ P near)
    have y := iSup_mono (fun l => (hT l).1) (sum (sub_mem t' (𝒟.le mZ i q)) r)
    rw [← sub_add_cancel (P * H) (P * H')]
    exact Submodule.add_mem_sup x ⟨⟨t', t⟩, sub_add_cancel (P * H') _ ▸ Submodule.add_mem_sup y q⟩
  · refine fun _ e => sheets_le e fun G m => Ideal.mem_sup_right ?_
    refine mem_of_around (g := g i) (m := U.part δ i) m.1.2 ?_ (Submodule.toAddSubmonoid _) (fun l ne _ b e => eq_zero_of_graph b e (update_of_ne ne ..).le ▸ zero_mem _) fun _ _ e => e
    exact sheets_le (k := k) (w := U.w i) (SetLike.le_def.1 (sup_le_sup_right (iSup_mono fun l => le_inf (𝒟.le (mT l) i) (hT l).2) _) m.2)
      fun _ m => graph_le (free i) _ l₂ (hZ.1 _ m)

end Arakelov.Transfer
