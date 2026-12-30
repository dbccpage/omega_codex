import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.GeneratedModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Retraction

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Finset Filter Topology
open Words (Pair length)

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {A J C : Type*} [Ring A] [Fintype J] [DecidableEq J]

structure Codes (ε y : J → J → A) : Prop where
  mul (i j k l : J) : ε i j * ε k l = if j = k then ε i l else 0
  sum : ∑ i, ε i i = 1
  comm (i j k l : J) : Commute (y i j) (ε k l)

def code (ε y : J → J → A) : A := ∑ i, ∑ j, y i j * ε i j

variable {ε y y' : J → J → A}

omit [DecidableEq J] in
theorem map_code {A' : Type*} [Ring A'] (f : A →+* A') : f (code ε y) = code (f <| ε · ·) (f <| y · ·) := by simp only [code, map_sum, map_mul]

theorem Codes.left (h : Codes ε y) (k l) : ε k l * code ε y = ∑ j, y l j * ε k j := by simp [code, mul_sum, ← (h.comm ..).left_comm, h.mul]

theorem Codes.right (h : Codes ε y) (k l) : code ε y * ε k l = ∑ i, ε i l * y i k := by
  simp only [← (h.comm ..).eq]; simp [code, sum_mul, mul_assoc, h.mul]

theorem Codes.corner (h : Codes ε y) (l k) : ∑ i, ∑ j, ε i k * y i j * ε l j = if l = k then code ε y else 0 := by simp [← (h.comm ..).eq, mul_assoc, h.mul, code, eq_comm]

theorem Codes.exact [Nonempty J] (h : Codes ε y) (k : Codes ε y') {e z} (comm : ∀ i j, Commute e (ε i j))
    (ex : ∀ c : J → A, (∀ i, ∑ j, y i j * c j = 0) → ∃ b : J → A, ∀ i, ∑ j, y' i j * b j = e * c i) (zero : code ε y * z = 0) : code ε y' ∣ e * z := by
  obtain ⟨o⟩ := ‹Nonempty J›
  obtain ⟨b, eq⟩ := ex (ε o · * z) fun i => by simp only [← mul_assoc, ← sum_mul, ← h.left]; rw [mul_assoc, zero, mul_zero]
  refine ⟨∑ j, ε j o * b j, ?_⟩
  simp only [mul_sum, ← mul_assoc, k.right, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, eq, ← (comm ..).left_comm]
  simp [← mul_assoc, h.mul, ← sum_mul, h.sum]

theorem rank_diagonal (J : Type) [Fintype J] [Category C] [Abelian C] [SemiLength C] {U V : C} (x : U ⟶ V) : RamanujanBound.rank (biproduct.map fun _ : J => x) = Fintype.card J * RamanujanBound.rank x := by
  rw [rank_eq_len (f := biproduct.map fun _ : J => x) (biproduct.map fun _ => factorThruImage x) (biproduct.map fun _ => image.ι x) (biproduct.hom_ext _ _ fun _ => by simp), len_biproduct]
  simp

theorem Codes.rank_le {J : Type} [Fintype J] [DecidableEq J] [Category C] [Abelian C] [SemiLength C] {U : C} {ε y : J → J → End U} (h : Codes ε y) :
    Fintype.card J * RamanujanBound.rank (code (A := End U) ε y) ≤ RamanujanBound.rank (biproduct.matrix (f := fun _ => U) (g := fun _ => U) fun j i => y i j) := by
  have key l k : ∑ i, ∑ j, ε i k * y i j * ε l j = if l = k then code ε y else 0 := h.corner l k
  generalize code ε y = x at key
  change U ⟶ U at x
  have : biproduct.map (fun _ : J => x) = biproduct.matrix (g := fun _ => U) ε ≫ biproduct.matrix (g := fun _ => U) (fun j i => y i j) ≫ biproduct.matrix ε := by
    refine biproduct.hom_ext _ _ fun k => biproduct.hom_ext' _ _ fun l => .trans ?_ ((key l k).symm.trans ?_)
    · by_cases e : l = k <;> simp [e]
    simp only [Category.assoc, biproduct.matrix_π, biproduct.ι_matrix_assoc, biproduct.lift_matrix_assoc, biproduct.lift_desc, Preadditive.sum_comp]; rfl
  rw [← rank_diagonal, this]; exact rank_comp_comp_le ..

end

theorem exists_quasi {F : Type} [OpField F] (a : F) : ∃ r, a * (1 - r * a) = 0 :=
  let ⟨r, h, _⟩ := Mx.regular (Matrix.scalar Unit a); ⟨r () (), by simpa [mul_sub, sub_eq_zero, mul_assoc] using congrFun₂ h.symm () ()⟩

theorem exists_left_of_rank {F : Type} [OpField F] {a e : F} (k : a * e = a) (l : ‖e‖ ≤ ‖a‖) : ∃ r, r * a = e := by
  obtain ⟨r, h⟩ := exists_quasi a
  have := Summit.Model.rk_frobenius (Matrix.scalar Unit a) (Matrix.scalar _ e) (Matrix.scalar _ (1 - r * a))
  simp only [k, h, Mx.rk_unit, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_mul_diagonal] at this
  have z : e * (1 - r * a) = 0 := norm_le_zero_iff.1 (by simp at this; linarith)
  exact ⟨e * r, by rwa [mul_sub, mul_one, sub_eq_zero, ← mul_assoc, eq_comm] at z⟩

variable {V V' I K Φ 𝔽 N : Type} [Fintype V] [Fintype V'] [Fintype I] [OpField K] [OpField Φ] [OpField 𝔽] [Consts K Φ] {Λ : Degrees K Φ} {d : ℕ}
  {sec : V → V → AddSubgroup 𝔽} (F : Λ.Frame sec) {u v w : V}

def IsExactAt (x : Fin (d + 1) → Subring.center 𝔽) (u v w : V) : Prop := ∀ c : Finset (Fin (d + 1)) → Φ, (∀ U, ∑ T, F.act v w (Koszul.coef x U T).1 * c T = 0) →
  ∃ b : _ → Φ, ∀ U, ∑ T, F.act u v (Koszul.coef x U T).1 * b T = F.act v v 1 * c U

section
variable {sec' : I × V → I × V → AddSubgroup 𝔽} (G : Λ.Frame sec') (le : ∀ i v w, sec v w ≤ sec' (i, v) (i, w))

theorem sum_act (f : I → Φ) (t s) : (∑ i, f i * G.act (i, v) (i, w) t) * ∑ i, G.act (i, u) (i, v) s = ∑ i, f i * (G.act (i, v) (i, w) t * G.act (i, u) (i, v) s) := by
  rw [sum_mul_sum]; exact sum_congr rfl fun i _ => (Fintype.sum_eq_single i fun j n => by rw [mul_assoc, G.orth _ _ _ _ (by simp [n.symm]), mul_zero]).trans (mul_assoc ..)

def sumFrame : Λ.Frame sec where
  __ := G
  act v w := ∑ i, G.act (i, v) (i, w)
  mem m := by simpa using sum_mem fun i _ => G.mem (le i _ _ m)
  mul {u v s} w t m := by simpa [G.mul _ _ (le _ _ _ m)] using sum_act (u := u) (v := v) (w := w) G 1 t s
  orth _ _ _ _ n := by simp [sum_mul_sum, G.orth, n]
  sum_one := by simpa [Fintype.sum_prod_type_right] using G.sum_one
  copy g _ _ _ m := by simp [G.copy g (le _ _ _ m), smul_sum]

@[simp] theorem sumFrame_act (s) : (sumFrame G le).act v w s = ∑ i, G.act (i, v) (i, w) s := AddMonoidHom.finsetSum_apply ..

theorem left_sum {s} (m : s ∈ sec v w) (h : ∀ i, ∃ r, r * G.act (i, v) (i, w) s = G.act (i, v) (i, v) 1) : ∃ r, r * (sumFrame G le).act v w s = (sumFrame G le).act v v 1 := by
  choose r e using h
  exact ⟨∑ i, r i * G.act (i, w) (i, w) 1, by simp [sum_act, G.mul _ _ (le _ _ _ m), e]⟩

theorem exact_sum {x : Fin (d + 1) → _} (one : ∀ v, 1 ∈ sec v v) (m : ∀ U T, (Koszul.coef x U T).1 ∈ sec v w) (h : ∀ i, IsExactAt G x (i, u) (i, v) (i, w)) :
    IsExactAt (sumFrame G le) x u v w := fun c z => by
  have left i U T : G.act (i, w) (i, w) 1 * (sumFrame G le).act v w (Koszul.coef x U T).1 = G.act (i, v) (i, w) (Koszul.coef x U T).1 := by
    rw [sumFrame_act, mul_sum, Fintype.sum_eq_single i fun j n => G.orth _ _ _ _ (by simp [n.symm]), G.mul _ _ (le _ _ _ (m ..)), one_mul]
  have right i s : (sumFrame G le).act u v s * G.act (i, u) (i, u) 1 = G.act (i, u) (i, v) s := by
    rw [sumFrame_act, sum_mul, Fintype.sum_eq_single i fun j n => G.orth _ _ _ _ (by simp [n]), G.mul _ _ (le _ _ _ (one u)), mul_one]
  choose b e using fun i => h i c fun U => by simp only [← left, mul_assoc, ← mul_sum, z, mul_zero]
  refine ⟨fun T => ∑ i, G.act (i, u) (i, u) 1 * b i T, fun U => ?_⟩
  simp only [mul_sum, ← mul_assoc, right]
  rw [sum_comm]; simp [e, sum_mul]

end

variable {𝒱 : FormsAsCovers.Bound.Flat.Values} [AddCommGroup N] [Module 𝒱.R N] {φ : Φ →+* Module.End 𝒱.R N} {W : Words.Pair N 𝒱} {F}

def IsWord.hom (h : IsWord F φ W) : F.ring →+* End (spaceOf W) := .mk' ⟨⟨fun x => onPairs W W (φ x), onPairs_id (h.keeps (one_mem _)) (by simp)⟩,
  fun x y => (congrArg _ (φ.map_mul x y)).trans ((h.keeps y.2).comp_eq (h.keeps x.2)).symm⟩ fun x y => (congrArg _ (φ.map_add x y)).trans ((h.keeps x.2).add_eq (h.keeps y.2))

variable (φ W) in
def IsGeneric (m η : ℝ) (x : Φ) : Prop := |RamanujanBound.rank (onPairs W W (φ x)) - ‖x‖ * m| ≤ η

theorem Codes.map {A A' J : Type*} [Ring A] [Ring A'] [Fintype J] [DecidableEq J] {ε y : J → J → A} (h : Codes ε y) (f : A →+* A') : Codes (f <| ε · ·) (f <| y · ·) :=
  ⟨fun _ _ _ _ => by rw [← map_mul, h.mul, apply_ite f, map_zero], by rw [← map_sum, h.sum, map_one], fun _ _ _ _ => (h.comm ..).map f⟩

variable (K) in
def codeOf (act : 𝔽 → Φ) (x : Fin (d + 1) → Subring.center 𝔽) : Φ :=
  code (fun U T => ev (emb K Φ ((exists_matrix_units (R := K) (Finset (Fin (d + 1)))).choose U T))) fun U T => act (Koszul.coef x U T).1

variable (K) in
def frameList (act : ℤ → ℤ → 𝔽 → Φ) (x : Fin (d + 1) → Subring.center 𝔽) (n : ℕ) : Set Φ :=
  ⋃ j ∈ Set.Ico (-n : ℤ) n, {act j j 1, act j (j + 1) 1, codeOf K (act j (j + 1)) x}

theorem finite_frameList (act : ℤ → ℤ → 𝔽 → Φ) (x : Fin (d + 1) → _) (n) : (frameList K act x n).Finite := (Set.finite_Ico ..).biUnion fun _ _ => Set.toFinite _

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set in
open GaussianFoundations.TestsBoundedBy (even odd) in
theorem IsExactAt.exists_codes {x : Fin (d + 1) → _} (h : IsExactAt F x u v w) (m : ∀ U T, (Koszul.coef x U T).1 ∈ sec v w ⊓ sec u v)
    (lies : ∀ ⦃v w⦄ (s : Subring.center 𝔽), s.1 ∈ sec v w → Lies F.S (F.act v w s)) (one : 1 ∈ sec v v) :
    ∃ a b : F.ring, a = codeOf K (F.act v w) x ∧ b = codeOf K (F.act u v) x ∧
      ‖F.act v v 1‖ ≤ ‖a.1‖ + ‖b.1‖ ∧ ∀ {𝒱 N} [AddCommGroup N] [Module (FormsAsCovers.Bound.Flat.Values.R 𝒱) N] {φ} {W : Words.Pair N 𝒱}, IsWord F φ W →
      letI r v w := RamanujanBound.rank (biproduct.matrix fun T U => onPairs W W (φ (F.act v w (Koszul.coef x U T).1)))
      2 ^ (d + 1) * (RamanujanBound.rank (onPairs W W (φ a)) + RamanujanBound.rank (onPairs W W (φ b))) ≤ r v w + r u v := by
  obtain ⟨mul, sum, -⟩ := (exists_matrix_units (R := K) (Finset (Fin (d + 1)))).choose_spec
  unfold codeOf
  generalize (exists_matrix_units (R := K) (Finset (Fin (d + 1)))).choose = E at mul sum ⊢
  let j : K →+* F.ring := ((moveHom even).comp (emb K Φ).toRingHom).codRestrict _ F.const
  have comm {v w} (s : Subring.center 𝔽) (k : s.1 ∈ sec v w) c : Commute ⟨_, F.mem k⟩ (j c) := Subtype.ext <| Apart.commute
    ⟨_, (lies s k).mono F.isRing.subset, (lies_move even (Nominal.lies (emb K Φ c))).mono (by rintro _ ⟨_, -, rfl⟩ ⟨_, e⟩; exact TestsBoundedBy.even_ne_odd _ _ e.symm)⟩
  have codes {v w} (k : ∀ U T, (Koszul.coef x U T).1 ∈ sec v w) : Codes (j <| E · ·) fun U T => ⟨_, F.mem (k U T)⟩ :=
    ⟨fun _ _ _ _ => by rw [← map_mul, mul, apply_ite j, map_zero], by rw [← map_sum, sum, map_one], fun _ _ _ _ => comm _ (k ..) _⟩
  have p := codes (m · · |>.1); have q := codes (m · · |>.2)
  refine ⟨code (j <| E · ·) fun U T => ⟨_, F.mem (m U T).1⟩, code (j <| E · ·) fun U T => ⟨_, F.mem (m U T).2⟩, map_code F.ring.subtype, map_code F.ring.subtype, ?_, fun k => ?_⟩
  · change _ ≤ ‖F.ring.subtype _‖ + ‖F.ring.subtype _‖
    rw [map_code, map_code]
    have key {a b e : Φ} (h : ∀ z, a * z = 0 → b ∣ e * z) : ‖e‖ ≤ ‖a‖ + ‖b‖ := by
      obtain ⟨r, z⟩ := exists_quasi a
      obtain ⟨c, k⟩ := h _ z
      rw [mul_sub, mul_one, sub_eq_iff_eq_add'] at k
      grw [k, norm_add_le, rank_mul_le_right e, rank_mul_le_right r, rank_mul_le_left b]
    exact key fun _ => (p.map _).exact (q.map _) (fun _ _ => (comm 1 one _).map F.ring.subtype) h
  have := add_le_add (p.map k.hom).rank_le (q.map k.hom).rank_le
  rwa [← map_code, ← map_code, ← mul_add, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow] at this

variable {A : Subring Φ} (t : Λ.IsTame A)

theorem sends_pair (P : Words.Lat Λ) {x} (m : x ∈ A) : Sends (P.pair t) (P.pair t) (P.φ x) := ⟨fun _ => mem_word m, fun _ => mem_word m⟩

theorem isWord_pair (P : Words.Lat Λ) (ψ : Φ →+* Φ) (le : F.ring ≤ A.comap ψ) : IsWord F (P.φ.comp ψ) (P.pair t) := ⟨(sends_pair t P <| le ·), P.span A (P.row 0),
  ne_top_of_le_ne_top (P.span_ne t le_rfl) (Gauge.mono_left _ (times_le.2 fun _ m _ => mem_word (φ := P.φ) (A := A) (le m))),
  (congrArg (fun Z => length _ Z _) (P.span_hi _)).trans (P.span_sup ..)⟩

theorem eventually_generic [Serves K Φ] {ι : Type*} {l : Filter ι} {P : ι → Words.Lat Λ} {𝓐} (h : Words.Lat.IsDeep l P 𝓐) (mem : A ∈ 𝓐) {x} (m : x ∈ A) {η} (p : 0 < η) :
    ∀ᶠ i in l, IsGeneric (P i).φ ((P i).pair t) ((length _).real (P i).hi (P i).lo) η x := by
  have full i : IsFull K (P i).φ ∅ ((P i).row 0) := fun a _ _ => (P i).keeps (Λ.const 0 a)
  have deep : Λ.IsDeep l (length <| P · |>.V) (P · |>.φ) (P · |>.row 0) := ⟨full, h.bounded, fun c => Words.Lat.IsDeep.squeeze (h.narrow (0 + c)) fun i =>
    Gauge.mono_left _ (times_le.2 fun _ m _ => (P i).keeps m)⟩
  have pos := ENNReal.ofReal_pos.2 (div_pos p three_pos)
  filter_upwards [(deep.tendsto t).eventually_le_const pos, (h.pure _ mem).eventually_le_const pos] with i a b
  specialize full i
  generalize P i = P at a b full
  let Y := P.span A (P.row 0); let L := P.span A P.lo
  have := full.abs_rank_le (Y := Y) (Y' := Y ⊓ L) (x := x) (P.finite 0) (P.between_lo.isFull 0) inf_le_left le_word (inf_le_inf le_word le_word) inf_le_left
    (P.span_ne t le_rfl) (fun _ => mem_word m) fun _ k => ⟨mem_word m k.1, mem_word m k.2⟩
  refine le_of_eq_of_le ?_ (this.trans ((add_le_add (ENNReal.toReal_le_of_le_ofReal (by positivity) a)
    (ENNReal.toReal_le_of_le_ofReal (b := η / 3 + η / 3) (by positivity) ?_)).trans_eq (by ring)))
  · have same : length _ ((P.span A P.hi).map (P.φ x)) L = length _ (Y.map (P.φ x)) (Y ⊓ L) := by
      have y : Y.map (P.φ x) ≤ Y := Submodule.map_le_iff_le_comap.2 fun _ => mem_word m
      rw [Gauge.inf_right, Gauge.eq_zero _ y, inf_eq_left.2 y, zero_add, Gauge.map_left, Gauge.map_left]
      refine le_antisymm ?_ (Gauge.mono_left _ (word_mono le_rfl (P.row_le 0)))
      grw [Gauge.triangle _ _ (Y ⊔ L), P.span_hi, P.span_sup, zero_add, Gauge.sup_le_add, Gauge.eq_zero (X := L) _ fun _ => mem_word m, add_zero]
    rw [(sends_pair t P m).rank_eq]
    have len : length _ P.hi P.lo = length _ (P.row 0) (P.row 0 ⊓ P.lo) := by rw [P.length_hi le_rfl, Gauge.self_inf]
    simp only [Gauge.real, ← same, len]; rfl
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (Gauge.triangle _ _ (P.row 0 ⊓ L) _).trans (add_le_add ((Gauge.inf_inf ..).trans (by simpa using a)) ((Gauge.inf_le_add ..).trans ?_))
  rw [Gauge.eq_zero _ inf_le_left, zero_add]; exact (Gauge.mono_left _ (inf_le_inf_right _ (P.row_le 0))).trans b

end FormsAsCovers.Summit.Far.Line
