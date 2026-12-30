import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.SmallCell

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Support Set Filter Topology
open Grand.Chain (box)
variable {n D M : ℕ} {P ι : Type} [Divisors P] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) (c : P → Chain n) (w : ℝ) {r : ℝ}
  {e u : P → ℝ} {l m Q : Multiset (P → ℝ)} {s : Finset ι} {x : ι → Euc (Fin n)} {χ g : ι → Test (Fin n) ℝ}

def tensor [Fintype ι] (g : ι → Test (Fin n) ℝ) (v : ι → Fin n → 𝔸) : ℝ := ∏ i, g i (v i)

def factors (s : Finset ι) (g : ι → Test (Fin n) ℝ) : Multiset (P → ℝ) := s.val.map fun i => halves c w (g i)

def tensors [Fintype ι] (l : Multiset (P → ℝ)) (K : Set (ι → Fin n → 𝔸)) : Submodule ℝ (((ι → Fin n → 𝔸) → ℝ) × E) :=
  .span ℝ {z | ∃ g, (∀ v, tensor g v ≠ 0 → v ∈ K) ∧ (tensor g, I.deg (factors c w .univ g + l)) = z}

structure IsProduct (r : ℝ) (D : ℕ) (x : ι → Euc (Fin n)) (χ : ι → Test (Fin n) ℝ) (s : Finset ι) (e : P → ℝ) (Q : Multiset (P → ℝ)) : Prop where
  plateau (i) : IsPlateau r D (x i) (χ i)
  div : S.IsDiv e
  nonneg : 0 ≤ e
  le : ∀ i ∈ s, e ≤ halves c w (χ i)
  rest : ∀ q ∈ Q, S.IsDiv q
  eq {g : ι → Test (Fin n) ℝ} {l : Multiset (P → ℝ)} : (∀ i ∈ s, ∀ v, g i v ≠ 0 → χ i v = 1) → S.Proper (e ::ₘ l) → ∀ᶠ M in divisible, ∀ C : AtomFamily c w r D M,
    I.deg (factors c w s g + l) = I.deg (((fun p => ∏ i ∈ s, g i (C.label (x i) p)) * e) ::ₘ (Q + l))

variable {I c w}

theorem proper_of_forall_le (h : S.Proper (m + l)) (d : S.IsDiv e) (o : 0 ≤ e) (le : ∀ u ∈ m, e ≤ u) : S.Proper (e ::ₘ l) :=
  ⟨Multiset.forall_mem_cons.2 ⟨d, fun u x => h.div u (by simp [x])⟩, isLower_vertical h.vertical <|
    Under.add (l' := {e}) (fun u x => ⟨e, by simp, 1, fun p => by simpa using abs_le_abs_of_nonneg (o p) (le u x p)⟩) .rfl⟩

theorem proper_insert (h : S.Proper (e ::ₘ l)) (d : ∀ q ∈ Q, S.IsDiv q) : S.Proper (e ::ₘ (Q + l)) := by
  induction Q using Multiset.induction_on with
  | empty => simpa
  | cons q Q ih => rw [Multiset.forall_mem_cons] at d; simpa using proper_swap (proper_cons (ih d.2) d.1)

theorem proper_of_inf (h : S.Proper ((e ⊓ u) ::ₘ l)) (a : S.IsDiv e) (b : S.IsDiv u) : S.Proper (e ::ₘ u ::ₘ l) := by
  refine ⟨by simpa [a, b] using (Multiset.forall_mem_cons.1 h.div).2, vertical_of_le h.vertical .zero (Multiset.forall_mem_cons.2
    ⟨fun p => ?_, fun v m p => ⟨v, by simp [m], by simp⟩⟩)⟩
  rcases le_total (e p) (u p) with h | h <;> simp [h]

theorem AtomFamily.prod_mem (C : AtomFamily c w r D M) {t} (d : ∀ i ∈ s, (g i).level ∣ M) (m : ∀ i ∈ s, x i ∈ t) :
    (fun p => ∏ i ∈ s, g i (C.label (x i) p)) ∈ C.weights t := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ (· ∈ C.weights t) (fun _ _ => (C.isWeights t).mul) ((C.isWeights t).const 1) fun i e => C.label_mem (d i e) (m i e)

theorem eventually_level (s : Finset ι) (g : ι → Test (Fin n) ℝ) : ∀ᶠ M in divisible, ∀ i ∈ s, (g i).level ∣ M :=
  (eventually_all_finset _).2 fun i _ => (g i).hasLevel.eventually.mono fun _ => (·.dvd)

theorem abs_le_mul_of_subset {φ ψ : Test (Fin n) ℝ} {a : ℝ} (o : ∀ v, 0 ≤ ψ v) (pos : 0 < a) (h : ∀ v, φ v ≠ 0 → a ≤ ψ v) (v) :
    |φ v| ≤ φ.seminorm 0 / a * ψ v := by
  have := φ.seminorm_nonneg 0
  by_cases z : φ v = 0
  · simpa [z] using mul_nonneg (by positivity) (o v)
  · grw [← h v z, div_mul_cancel₀ _ pos.ne']; exact φ.norm_le_seminorm 0 v

variable [HasField n] (h : Leg S c w) [NeZero D]
include h

theorem AtomFamily.weighs (C : AtomFamily c w r D M) (d : D ∣ M) {t : Finset (Euc (Fin n))}
    (H : ∀ x ∈ t, ∃ χ, IsPlateau r D x χ ∧ χ.level ∣ M ∧ u ≤ halves c w χ) : Weighs S (C.weights t) u := fun _ div o le =>
  (h.exists_weighs (D := D) C.radius_pos t div o).imp fun _ W => W.2 C d fun x m => (H x m).imp fun _ => .imp_right (.imp_right le.trans)

theorem IsProduct.step (H : IsProduct I c w r D x χ s e Q) {y ψ} {φ : Test (Fin n) ℝ} (pl : IsPlateau r D y ψ) (hφ : ∀ v, φ v ≠ 0 → ψ v = 1)
    (hg : ∀ i ∈ s, ∀ v, g i v ≠ 0 → χ i v = 1) (V : S.Proper ((e ⊓ halves c w ψ) ::ₘ l)) : ∀ᶠ M in divisible, ∀ C : AtomFamily c w r D M,
    I.deg (halves c w φ ::ₘ (factors c w s g + l)) =
      I.deg (((fun p => (∏ i ∈ s, g i (C.label (x i) p)) * φ (C.label y p)) * (e ⊓ halves c w ψ)) ::ₘ (e ⊔ halves c w ψ) ::ₘ (Q + l)) := by
  classical
  have V₁ := proper_of_inf V H.div (h.isDiv ψ)
  have V₂ := proper_of_inf (proper_insert V H.rest) H.div (h.isDiv ψ)
  filter_upwards [H.eq hg (proper_swap (proper_of_le (proper_swap V₁) (h.isDiv φ) _ fun p =>
    (abs_half_le _ pl.zero (abs_le_mul_of_subset (pl.mem · |>.1) one_pos fun v z => (hφ v z).ge)).trans_eq
    (congrArg _ (abs_of_nonneg (pl.nonneg p)).symm))), eventually_level s g, eventually_level s χ,
    φ.hasLevel.eventually, ψ.hasLevel.eventually, divisible_dvd (NeZero.ne D)] with M eq dg dχ dφ dψ dD C
  have old : ∀ y ∈ s.image x, ∃ χ, IsPlateau r D y χ ∧ χ.level ∣ M ∧ e ≤ halves c w χ :=
    Finset.forall_mem_image.2 fun i m => ⟨_, H.plateau i, dχ i m, H.le i m⟩
  have we := C.weighs h dD old
  have wψ := C.weighs (u := halves c w ψ) (t := {y}) h dD (by simpa using ⟨ψ, pl, dψ.dvd, le_rfl⟩)
  have a := C.prod_mem dg fun i => Finset.mem_image_of_mem x
  have b := C.label_mem dφ.dvd (Finset.mem_singleton_self y)
  rw [← Multiset.add_cons, eq C, Multiset.add_cons, Multiset.cons_swap,
    deg_congr I (wψ.proper (C.isWeights _) pl.nonneg b (proper_swap (we.proper (C.isWeights _) H.nonneg a V₂))) (h.isDiv φ)
      (null_of_small (h.small (C.tiny_mul pl dψ.dvd dφ.dvd hφ)) (Multiset.mem_cons_self ..)), Multiset.cons_swap]
  exact deg_two I (C.isWeights (insert y (s.image x))) (C.isWeights _) (C.isWeights _) (C.weights_mono (by simp)) (C.weights_mono (by simp)) we wψ
    (C.weighs h dD ((Finset.forall_mem_insert ..).2 ⟨⟨ψ, pl, dψ.dvd, inf_le_right⟩, fun y m =>
      (old y m).imp fun _ => .imp_right (.imp_right inf_le_left.trans)⟩)) H.nonneg pl.nonneg V₂ a b

theorem IsProduct.cons (H : IsProduct I c w r D x χ s e Q) {i} (m : i ∉ s) :
    IsProduct I c w r D x χ (s.cons i m) (e ⊓ halves c w (χ i)) ((e ⊔ halves c w (χ i)) ::ₘ Q) := by
  refine ⟨H.plateau, H.div.inf (h.isDiv _), le_inf H.nonneg (H.plateau i).nonneg, (Finset.forall_mem_cons ..).2 ⟨inf_le_right, fun j m => inf_le_left.trans (H.le j m)⟩,
    Multiset.forall_mem_cons.2 ⟨H.div.sup (h.isDiv _), H.rest⟩, fun {g l} hg V => ?_⟩
  rw [Finset.forall_mem_cons] at hg
  simpa only [factors, Finset.cons_val, Multiset.map_cons, Multiset.cons_add, Finset.prod_cons, mul_comm (g i _)] using H.step h (H.plateau i) hg.1 hg.2 V

variable (I) in
theorem isProduct_singleton (pl : ∀ i, IsPlateau r D (x i) (χ i)) (i) : IsProduct I c w r D x χ {i} (halves c w (χ i)) 0 := by
  refine ⟨pl, h.isDiv (χ i), (pl i).nonneg, by simp, by simp, fun {g l} hg V => ?_⟩
  filter_upwards [(g i).hasLevel.eventually, (χ i).hasLevel.eventually, divisible_dvd (NeZero.ne D)] with M dg dχ dD C
  simpa [factors] using deg_congr I ((C.weighs (t := {x i}) h dD (by simpa using ⟨_, pl i, dχ.dvd, le_rfl⟩)).proper (C.isWeights _) (pl i).nonneg
    (C.label_mem dg.dvd (Finset.mem_singleton_self _)) V) (h.isDiv (g i))
    (null_of_small (h.small (C.tiny_mul (pl i) dχ.dvd dg.dvd (hg i (by simp)))) (Multiset.mem_cons_self ..))

variable (I) in
theorem exists_isProduct (pl : ∀ i, IsPlateau r D (x i) (χ i)) (ne : s.Nonempty) : ∃ e Q, IsProduct I c w r D x χ s e Q := by
  induction ne using Finset.Nonempty.cons_induction with
  | cons i s m _ ih => exact have ⟨_, _, H⟩ := ih; ⟨_, _, H.cons h m⟩
  | singleton i => exact ⟨_, _, isProduct_singleton I h pl i⟩

variable [Fintype ι]

omit h [HasField n] in
theorem tensor_cases (g : ι → Test (Fin n) ℝ) : (∃ i, g i = 0) ∨ ∀ i y, g i y ≠ 0 → ∃ v, tensor g v ≠ 0 ∧ v i = y := by
  classical
  refine or_iff_not_imp_left.2 fun z i y ne => ?_
  choose v hv using fun i => DFunLike.ne_iff.1 (not_exists.1 z i)
  exact ⟨Function.update v i y, Finset.prod_ne_zero_iff.2 fun j _ => (Function.forall_update_iff v fun j y => g j y ≠ 0).2 ⟨ne, fun j _ => hv j⟩ j, by simp⟩

omit [NeZero D] in
theorem deg_of_zero (d : ∀ u ∈ l, S.IsDiv u) {i} (z : g i = 0) : S.Proper (factors c w .univ g + l) ∧ (tensor g, I.deg (factors c w .univ g + l)) = 0 := by
  have N : S.Null (factors c w .univ g + l) := null_of_small .zero (Multiset.mem_add.2 (.inl (Multiset.mem_map.2 ⟨i, by simp [z]⟩)))
  have D : ∀ u ∈ factors c w .univ g + l, S.IsDiv u := by simpa [factors, or_imp, forall_and, h.isDiv]
  exact ⟨⟨D, N.vertical⟩, Prod.ext (funext fun v => Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z])) (I.null D N)⟩

theorem IsProduct.exists_bound (H : IsProduct I c w r D x χ .univ e Q) (cl : ∀ M ≠ 0, Nonempty (AtomFamily c w r D M)) (V : S.Proper (e ::ₘ l)) {K}
    (cK : S.Convex K) (k : ℕ) [DecidableEq (Euc (Fin n))] : ∃ B, ∀ m : Multiset (P → ℝ), m.card ≤ k → (∀ u ∈ m, S.Dom K u) →
    ∀ z ∈ tensors I c w (m + l) {v | ∀ i, χ i (v i) = 1}, ∀ (F : (ι → Fin n → 𝔸) → ℝ) (y : E), F = 0 ∧ y = 0 ∨ (∀ᶠ M in divisible, ∀ C : AtomFamily c w r D M,
      (fun p => F fun i => C.label (x i) p) ∈ C.weights (.image x .univ) ∧ y = I.deg (((fun p => F fun i => C.label (x i) p) * e) ::ₘ (Q + (m + l)))) →
    ∀ ε : ℝ, 0 < ε → (∀ v, |F v - z.1 v| ≤ ε) → |y - z.2| ≤ ε • B := by
  obtain ⟨G, cG, W⟩ := h.exists_weighs (D := D) (cl 1 one_ne_zero).some.radius_pos (.image x .univ) H.div H.nonneg
  obtain ⟨B, hB⟩ := exists_deg_le I (e₀ := {e}) (l := Q + l) (proper_insert V H.rest) (cG.add cK) (k + 1)
  refine ⟨(2 : ℝ) • B + B, fun m card dom z mem F y rep ε hε near => ?_⟩
  have V := proper_insert V fun u x => (dom u x).isDiv
  have good : ∀ᶠ M in divisible, D ∣ M ∧ ∀ y ∈ Finset.univ.image x, ∃ χ, IsPlateau r D y χ ∧ χ.level ∣ M ∧ e ≤ halves c w χ :=
    (divisible_dvd (NeZero.ne D)).and ((eventually_level .univ χ).mono fun M d => Finset.forall_mem_image.2 fun i m => ⟨_, H.plateau i, d i m, H.le i m⟩)
  have prop : ∀ᶠ M in divisible, ∀ (C : AtomFamily c w r D M) {ω}, ω ∈ C.weights (.image x .univ) → S.Proper ((ω * e) ::ₘ (Q + (m + l))) :=
    good.mono fun M d C _ m => (C.weighs h d.1 d.2).proper (C.isWeights _) H.nonneg m (proper_insert V H.rest)
  let R : Submodule ℝ (((ι → Fin n → 𝔸) → ℝ) × E) :=
    { carrier := {z | ∀ᶠ M in divisible, ∀ C : AtomFamily c w r D M, (fun p => z.1 fun i => C.label (x i) p) ∈ C.weights (.image x .univ) ∧
        z.2 = I.deg (((fun p => z.1 fun i => C.label (x i) p) * e) ::ₘ (Q + (m + l)))}
      zero_mem' := prop.mono fun M p C => ⟨(C.isWeights _).const 0, by
        simpa [← Pi.zero_def] using (I.smul 0 (p C ((C.isWeights _).const 0))).symm⟩
      add_mem' a b := (prop.and (Eventually.and a b)).mono fun M ⟨p, a, b⟩ C => ⟨(C.isWeights _).add (a C).1 (b C).1, by
        rw [Prod.snd_add, (a C).2, (b C).2, ← I.add (p C (a C).1) (p C (b C).1), ← add_mul]; rfl⟩
      smul_mem' t _ a := (prop.and a).mono fun M ⟨p, a⟩ C => ⟨(C.isWeights _).smul t (a C).1, by
        rw [Prod.smul_snd, (a C).2, ← I.smul t (p C (a C).1), ← smul_mul_assoc]; rfl⟩ }
  have : (F, y) - z ∈ R := by
    refine sub_mem (rep.elim (fun e => e.1 ▸ e.2 ▸ R.zero_mem) id) (Submodule.span_le.2 ?_ mem)
    rintro _ ⟨g, sub, rfl⟩
    obtain ⟨i, z⟩ | all := tensor_cases g
    · exact (deg_of_zero (I := I) h (Multiset.forall_mem_cons.1 V.div).2 z).2 ▸ R.zero_mem
    exact ((eventually_level .univ g).and (H.eq (fun i _ y z => (all i y z).elim fun v e => e.2 ▸ sub v e.1 i) V)).mono fun M ⟨d, e⟩ C =>
      ⟨C.prod_mem d (by simp), e C⟩
  obtain ⟨M, ne, d, p, rep⟩ := (divisible_ne_zero.and (good.and (prop.and this))).exists
  obtain ⟨C⟩ := cl M ne
  have b {ω} (mem : ω ∈ C.weights (.image x .univ)) (i : ∀ p, ω p ∈ Icc 0 1) : |I.deg ((ω * e) ::ₘ (Q + (m + l)))| ≤ B := by
    simpa [add_left_comm m] using hB {ω * e} m (by simpa) (by simpa using mul_nonneg (i · |>.1) H.nonneg)
      (by simpa using mul_le_of_le_one_left H.nonneg (i · |>.2)) (Multiset.forall_mem_cons.2
      ⟨(W C d.1 d.2 ω mem fun p => (abs_of_nonneg (i p).1).trans_le (i p).2).add_convex cK, fun u x => add_comm K G ▸ (dom u x).add_convex cG⟩)
  have A := C.isWeights (.image x .univ)
  have a := A.smul (2 * ε)⁻¹ (A.add (rep C).1 (A.const ε))
  have e₁ := I.smul (2 * ε) (p C a)
  have e₂ := I.smul ε (p C (A.const 1))
  rw [← smul_mul_assoc, smul_inv_smul₀ (by positivity), add_mul, I.add (p C (rep C).1) (p C (A.const ε)), ← (rep C).2] at e₁
  rw [← smul_mul_assoc, show (ε • fun _ : P => (1 : ℝ)) = fun _ => ε by ext; simp] at e₂
  grw [show y - z.2 = _ from eq_sub_of_add_eq e₁, e₂, sub_eq_add_neg, abs_add_le, abs_neg, Values.abs_smul_le, Values.abs_smul_le, b (A.const 1) (by simp),
    b a fun p => ?_, abs_of_pos hε, abs_of_pos (by positivity)]
  · exact le_of_eq (by module)
  have := abs_le.1 (near fun i => C.label (x i) p)
  exact ⟨mul_nonneg (by positivity) (by dsimp; linarith), inv_mul_le_one_of_le₀ (by dsimp; linarith) (by positivity)⟩

end FormsAsCovers.Boundary.Half
