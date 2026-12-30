import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints.Basic
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {O R k B : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing B] [Field k] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {Y 𝔭 : Ideal (𝒰 O D.K n)}

section
variable {G : Type} (ρ : G → Mat n R) (δ : G → Fin (n + 1) → R)
def word : FreeMonoid (G × Fin (n + 1)) →* Mat n R := FreeMonoid.lift fun x => ρ x.1 - δ x.1 x.2 • 1
theorem word_of (x) : word ρ δ (.of x) = ρ x.1 - δ x.1 x.2 • 1 := rfl

theorem word_flag (π : R →+* B) (f : B →+* k) (φ : R →+* DualNumber k) (e : ∀ r, (φ r).fst = f (π r)) (s : Bool)
    (tr : ∀ g i j, Out s i j → π (ρ g i j) = 0) (dg : ∀ g i, π (ρ g i i) = π (δ g i))
    (rig : ∀ i j, i < j → (∀ g, f (π (δ g i)) = f (π (δ g j))) → i.1 + 1 = j ∧ ∃ g, f (π (ρ g i j)) ≠ 0 ∨ f (π (ρ g j i)) ≠ 0)
    (z : ∀ w, π.mapMatrix (word ρ δ w) = 0 → φ.mapMatrix (word ρ δ w) = 0) :
    ∃ X : Mat n k, ∀ g i j, ¬ Out s j i → (φ (ρ g i j)).snd + (fs (φ.mapMatrix (ρ g)) * X - X * fs (φ.mapMatrix (ρ g))) i j = if i = j then (φ (δ g j)).snd else 0 := by
  obtain ⟨o, inj, out, adj⟩ : ∃ o : Fin (n + 1) → ℤ, Function.Injective o ∧ (∀ i j, o j < o i → Out s i j) ∧ ∀ i j, i.1 + 1 = j.1 → o i + 1 = o j ∨ o j + 1 = o i := by
    refine ⟨fun i => if s then i.1 else -i.1, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> cases s <;> simp [Out] <;> omega
  let α := π.mapMatrix.toMonoidHom.comp (word ρ δ)
  have ap g l i j : α (.of (g, l)) i j = π (ρ g i j) - if i = j then π (δ g l) else 0 := by
    show π (word ρ δ _ i j) = _; simp [word_of, Matrix.one_apply, apply_ite π]
  have tri w : (α w).BlockTriangular o := by
    induction w using FreeMonoid.inductionOn with
    | one => rw [map_one]; exact Matrix.blockTriangular_one
    | of x => intro i j l; rw [ap, tr _ _ _ (out i j l), if_neg (ne_of_apply_ne o l.ne'), sub_self]
    | mul a b x y => rw [map_mul]; exact x.mul y
  have h : Rig f o (.range α) := ⟨inj, (MonoidHom.mrange α).one_mem, fun _ a _ => (MonoidHom.mrange α).mul_mem a, Set.forall_mem_range.2 tri, fun i j ne H => by
    have eq g : f (π (δ g j)) = f (π (δ g i)) := by simpa [ap, dg, sub_eq_zero] using H _ ⟨.of (g, i), rfl⟩
    obtain l | l := ne.lt_or_gt
    · obtain ⟨a, g, b⟩ := rig i j l fun g => (eq g).symm
      exact ⟨adj _ _ a, _, ⟨.of (g, i), rfl⟩, by simpa [ap, dg, ne, ne.symm] using b⟩
    · obtain ⟨a, g, b⟩ := rig j i l eq
      exact ⟨(adj _ _ a).symm, _, ⟨.of (g, i), rfl⟩, by simpa [ap, dg, ne, ne.symm] using b.symm⟩⟩
  have red w : (α w).map f = fs (φ.mapMatrix (word ρ δ w)) := Matrix.ext fun _ _ => (e _).symm
  refine (h.flag (fun w => sn (φ.mapMatrix (word ρ δ w))) (fun a b => by simp only [red, map_mul, dualNumberSndMatrix_mul]) fun a m => by rw [z a m, map_zero]).imp fun X H g i j l => ?_
  have := H (.of (g, j)) j i (by simp [ap, dg]) (not_lt.1 (mt (out _ _) l))
  rw [show (α (.of (g, j))).map f = fs (φ.mapMatrix (ρ g)) - f (π (δ g j)) • 1 by ext; simp [ap, fs_apply, e, Matrix.one_apply, apply_ite f]] at this
  by_cases c : i = j <;> simp [sub_mul, mul_sub, word_of, sn_apply_eq_snd, c] at this ⊢ <;> linear_combination this
end

variable (O n S) in
theorem word_trace (v : WildPrime D.K) (w γ) : ∃ r, data O _ n r -
    ((uS O _ n).mat γ * word (fun g : Dec v.1 => (uS O _ n).mat g.1) ((uS O _ n).δ v) w).trace ∈ sols O n S := by
  induction w using FreeMonoid.inductionOn' generalizing γ
  · rw [map_one, mul_one]; exact ⟨_, data_T S γ⟩
  rename_i x w ih
  have l := (Ideal.mk_ker (I := sols O n S)).ge
  have tr (m : Mat n (𝒰 O D.K n)) : Ideal.Quotient.mk (sols O n S) m.trace = ((Ideal.Quotient.mk _).mapMatrix m).trace := AddMonoidHom.map_trace _ _
  simp only [← Ideal.Quotient.eq] at ih ⊢
  choose r e using ih
  refine ⟨r (γ * x.1) - (uT O _ n).δ v x.1 x.2 * r γ, ?_⟩
  simp only [map_sub, map_mul, e, data_δ, word_of, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, tr,
    ← rep_apply l, mul_assoc]

theorem word_iff {φ : 𝒰 O D.K n →+* R} (l : sols O n S ≤ RingHom.ker φ) (v : WildPrime D.K) (w) :
    φ.mapMatrix (word (fun g => toMat (uS O _ n).t ((uS O _ n).c v g).y) ((uS O _ n).δ v) w) = 0 ↔
      φ.mapMatrix (word (fun g : Dec v.1 => (uS O _ n).mat g.1) ((uS O _ n).δ v) w) = 0 := by
  have {J a b : Mat n R} (u : IsUnit J) (e : SemiconjBy J a b) : a = 0 ↔ b = 0 := by rw [← u.mul_right_eq_zero, e.eq, u.mul_left_eq_zero]
  refine this ((frame_unit v).map φ.mapMatrix) ?_
  induction w using FreeMonoid.inductionOn with
  | one => simp only [map_one, SemiconjBy.one_right]
  | of x => simp only [word_of, map_sub, map_smul', map_one]; exact (rep_frame l v x.1).sub_right ((SemiconjBy.one_right _).smul_right _)
  | mul a b x y => simp only [map_mul]; exact x.mul_right y

theorem clear_denom [IsDomain B] [Algebra B k] [IsFractionRing B k] {V : Type} [Finite V] {t : Fin n → B} (ht : ∀ i j, wt t i j ≠ 0) (X : V → Mat n k) :
    ∃ u ≠ 0, ∃ x : V → Mat n B, ∀ v y i j, algebraMap B k (wt t i j * algebraCommutator t y (x v) i j) =
      algebraMap B k u * ((toMat t y).map (algebraMap B k) * X v - X v * (toMat t y).map (algebraMap B k)) i j := by
  obtain ⟨u, H⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors B) fun a : V × _ × _ => X a.1 a.2.1 a.2.2 / algebraMap B k (wt t a.2.1 a.2.2)
  choose x e using H
  refine ⟨u, nonZeroDivisors.coe_ne_zero u, fun v => .of fun i j => x (v, i, j), fun v y i j => ?_⟩
  have : (toMat t (.of fun i j => x (v, i, j))).map (algebraMap B k) = algebraMap B k u • X v := by
    ext i j
    have : algebraMap B k (wt t i j) ≠ 0 := by simpa using ht i j
    rw [Matrix.map_apply, toMat_apply, map_mul, Matrix.of_apply, e, Algebra.smul_def, Matrix.smul_apply, smul_eq_mul]; field_simp
  rw [algebraCommutator, Matrix.sub_apply, mul_sub, ← toMat_apply, ← toMat_apply, toMat_orderMul, toMat_orderMul, map_sub, RingHom.map_matrix_mul, RingHom.map_matrix_mul, this,
    Matrix.mul_smul, Matrix.smul_mul]
  exact (mul_sub ..).symm

theorem trace_mem {I : Ideal R} (a : Mat n R) {m : Mat n R} (e : ∀ i j, m i j ∈ I) : (a * m).trace ∈ I :=
  I.sum_mem fun i _ => show ∑ j, a i j * m j i ∈ I from I.sum_mem fun j _ => I.mul_mem_left _ (e j i)

theorem exists_flagged_tangent_vector {wt : WildPrime D.K → ℕ → Option ℤ} (l : Cond.all O n { wt } S ≤ Y) [IsDomain B] [IsCNL B] [Algebra O B] (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f]
    (le : Y ≤ RingHom.ker f) (ht : ∀ j, f ((uS O _ n).t j) ≠ 0) {u} (hu : f u ≠ 0)
    (sp : ∀ m : Mat n (𝒰 O D.K n), u • m ∈ Submodule.span (𝒰 O D.K n) (.range fun g : D.K.ε.ker => ((uS O _ n).x g.1).y))
    (rig : ∀ v i k, i < k → (∀ g, f ((uS O _ n).δ v g i - (uS O _ n).δ v g k) = 0) → i.1 + 1 = k ∧ ∃ g, f (((uS O _ n).c v g).y i k + ((uS O _ n).c v g).y k i) ≠ 0)
    {d} (hd : d ∈ Tan f (sols O n S)) (z : ∀ r, data O _ n r ∈ Y → d (data O _ n r) = 0) :
    ∃ u ≠ 0, ∃ d' ∈ Tan f (Cond.all O n { wt } S), ∀ r, d' (data O _ n r) = u * d (data O _ n r) := by
  have ls : sols O n S ≤ Y := le_sup_left.trans l
  have eq {r} (h : Cond.Eqn O { wt } (uS O D.K n).toLoc r) : r ∈ Y := l (Ideal.mem_sup_right h.mem)
  have := RingHom.ker_isPrime f
  have hw i j : f (Gal.wt (uS O _ n).t i j) ≠ 0 := wt_notMem (𝔭 := RingHom.ker f) ht i j
  obtain ⟨u, hu, d', hd', dat, H⟩ : ∃ u ≠ 0, ∃ d' ∈ Tan f (sols O n S), (∀ r, d' (data O _ n r) = u * d (data O _ n r)) ∧
      ∀ (v : WildPrime D.K) g i j, ¬ Out (up v.1) j i → d' (((uS O _ n).c v g).y i j) = if i = j then d' ((uS O _ n).δ v g j) else 0 := by
    obtain ⟨k, _, _, _⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra B k), IsFractionRing B k := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
    obtain ⟨φ, lφ, h₁, h₂⟩ := exists_ringHom_dualNumber hd (algebraMap B k)
    rw [inf_of_le_left (ls.trans le)] at lφ
    let f' := (algebraMap B k).comp f.toRingHom
    have red (m : Mat n _) : fs (φ.mapMatrix m) = f'.mapMatrix m := Matrix.ext fun _ _ => h₁ _
    have top := span_top f' (t := (uS O _ n).t) (by simpa [f'] using hw) (by simpa [f'] using hu) sp
    simp only [← red] at top
    choose X hX using fun v : WildPrime D.K => word_flag (fun g => toMat (uS O _ n).t ((uS O _ n).c v g).y) ((uS O _ n).δ v) (Ideal.Quotient.mk Y)
      (Ideal.Quotient.lift Y f' fun r m => by simpa [f'] using le m) φ h₁ (up v.1) (fun g i j o => eq_zero_iff_mem.2 (Y.mul_mem_left _ (eq (.tri v g i j o))))
      (fun g i => by rw [toMat_apply, wt_self, one_mul]; exact Ideal.Quotient.eq.2 (eq (.chr v g i)))
      (fun i j lt e => (rig v i j lt fun g => by simpa [f', sub_eq_zero] using e g).imp_right (.imp fun g ne => by
        contrapose! ne; simp [f', toMat_apply, hw] at ne; simp [ne])) fun w e => by
        rw [word_iff (ls.trans Ideal.mk_ker.ge)] at e
        rw [word_iff lφ]
        have tr := word_trace O n S v w
        generalize word (fun g : Dec v.1 => (uS O _ n).mat g.1) ((uS O _ n).δ v) w = m at e tr
        have e i j : m i j ∈ Y := eq_zero_iff_mem.1 (congrFun₂ e i j)
        refine eq_zero_of_tl_mul_eq_zero top (by ext i j; simpa [fs_apply, h₁] using le (e i j)) fun g => ?_
        obtain ⟨r, hr⟩ := tr g
        have := hd.2 _ hr
        rw [map_sub, z r ((Y.sub_mem_iff_left (trace_mem _ e)).1 (ls hr)), zero_sub, neg_eq_zero] at this
        rw [← map_mul, tl_eq_trace_snd, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, h₂]; simpa [Sol.mat] using this
    have mw i j : Gal.wt (f ∘ (uS O _ n).t) i j = f (Gal.wt (uS O _ n).t i j) := (map_wt _ f.toRingHom i j).symm
    obtain ⟨u, hu, x, hx⟩ := clear_denom (fun i j => (mw i j).trans_ne (hw i j)) X
    simp only [mw] at hx
    obtain ⟨d', hd', dat, H⟩ := move_frames (Submodule.smul_mem _ u hd) (ls.trans le) x
    refine ⟨u, hu, d', hd', dat, fun v g i j o => mul_left_cancel₀ (hw i j) (IsFractionRing.injective B k ?_)⟩
    have e (y : Mat n _) : (toMat (f ∘ (uS O _ n).t) (y.map f)).map (algebraMap B k) = fs (φ.mapMatrix (toMat (uS O _ n).t y)) := by
      ext; simp [fs_apply, h₁, toMat_apply, mw]
    rw [H, ← data_δ, dat, data_δ, mul_add, map_add, hx, e, eq_sub_of_add_eq' (hX v g i j o)]
    by_cases c : i = j
    · simp [c, toMat_apply, h₂]; ring
    · have : f (((uS O _ n).c v g).y i j) = 0 := le (eq (.tri v g i j (by unfold Out at o ⊢; split_ifs at o ⊢ <;> omega)))
      simp [c, toMat_apply, h₂, h₁, this]; ring
  have z r (m : data O _ n r ∈ Y) : d' (data O _ n r) = 0 := by rw [dat, z r m, mul_zero]
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, h₁, h₂⟩ := FlaggedLoci.exists_dual hd'
  have ker {r} (m : r ∈ Y) (e : d' r = 0) : φ r = 0 := TrivSqZeroExt.ext ((h₁ r).trans (le m)) ((h₂ r).trans e)
  have s : sols O n S ≤ RingHom.ker φ := fun r m => ker (ls m) (hd'.2 r m)
  have tr v g : ((uS O _ n).c v g).y.map φ ∈ tri n _ (up v.1) := fun i j o => ker (eq (.tri v g i j o))
    ((H v g i j (by unfold Out at o ⊢; split_ifs at o ⊢ <;> omega)).trans (if_neg (by rintro rfl; simp [Out] at o)))
  have dg v g i := ker (eq (.chr v g i)) (by rw [map_sub, H v g i i (by simp [Out])]; simp)
  refine ⟨u, hu, d', ⟨hd'.1, fun r m => (h₂ r).symm.trans (congrArg snd (sup_le s (Ideal.span_le.2 fun r e => ?_) m))⟩, dat⟩
  have old (x) (h : data O _ n x = r) : φ r = 0 := ker (eq e) (by subst h; exact z x (eq e))
  cases e with
  | w => exact old (uT O _ n).w (congrArg (·.w) (map_data (O := O) (F := D.K) (n := n)))
  | tri v g i j o => exact tr v g i j o
  | chr v g i => exact dg v g i
  | wt v g i h => exact old ((uT O _ n).δ v g i - epow O g.1 h) (by rw [map_sub, data_δ, FlaggedLoci.map_epow])
  | tors v g j m =>
    have s := (sols_le_ker φ).1 s
    have : minor _ j (((uS O _ n).c v g).y.map φ) - φ ((uS O _ n).t j) * φ (((uS O _ n).c v g).e j) = 1 := (s.tors v g m).2 j
    rw [minor_tri _ (tr v g), Finset.prod_eq_one fun i _ => by exact ((RingHom.sub_mem_ker_iff φ).1 (dg v g i)).trans ((s.chr v i).tors g m)] at this
    exact ker (eq (.tors v g j m)) (by simpa [h₁, h₂, ht, RingHom.mem_ker.1 (le (eq (.tors v g j m)))] using congrArg snd this)
  | cut _ _ _ _ h => exact h.choose_spec.1.elim
  | zero _ h | half _ _ _ _ h | tie _ _ _ _ h | modp _ h => exact False.elim h

end ArtinAllFields.EF.RankInduction₂.InnerPoints
