import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Ideal.Quotient
open ArtinAllFieldsProofs.DualNumberSmoothLocus (subLoc map_comp_subLoc co_map co_mem hom_eq eqn_zero at_shift avoids_sub subMap_comp_toLoc kills_all)
variable {p : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] [CommRing R] [Algebra O R] [CommRing B] [Algebra O B] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S : D.K.Lev}
  {𝔶 𝔰 : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K}

theorem modp_le (q : 𝔰.IsPrime) (h : 𝔠.all O n S ≤ 𝔰) (hp : (p : 𝒰 O D.K n) ∈ 𝔰) : Cond.all O n { 𝔠 with modp := True } S ≤ 𝔰 := by
  refine sup_le (le_sup_left.trans h) (Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => ?_)
  have k {r} (e : 𝔠.Eqn O (uS O D.K n).toLoc r) : r ∈ 𝔰 := h (Ideal.mem_sup_right e.mem)
  induction e with
  | w => exact k .w
  | tri v g i j h => exact k (.tri v g i j h)
  | chr v g i => exact k (.chr v g i)
  | tors v g j h => exact k (.tors v g j h)
  | wt v g i h a b => exact k (.wt v g i h a b)
  | zero j h => exact k (.zero j h)
  | cut v g i j h => exact k (.cut v g i j h)
  | half v g i j a b => exact k (.half v g i j a b)
  | tie v g i j a => exact k (.tie v g i j a)
  | modp a _ n => exact (eq_maximalIdeal ((q.comap (algebraMap O _)).isMaximal ((Submodule.ne_bot_iff _).2 ⟨p, by simpa using hp, NeZero.ne _⟩))).ge n

theorem exists_reduction (U : IsUnobstructed₃ 𝔶 S) (h : 𝔠.At 𝔶) : ∃ z, Btw (𝔠.diag.all O n S) z 𝔶 ∧ (p : 𝒰 O D.K n) ∈ z ∧ ∀ d ∈ Tan (mkₐ O z) (𝔠.diag.all O n S), ∀ r ∈ z, d r = 0 := by
  have q := U.smooth.prime
  have s := U.smooth_loc q (U.diag_le h) le_rfl
  have s := s.comp ((h.smooth_diag D.f1).mono inferInstance (s.le.trans (Ideal.comap_mono s.mem)) (le_maximalIdeal Ideal.IsPrime.ne_top'))
  rw [Algebra.comp_ofId] at s
  have r := (s.sup (𝔠' := maximalIdeal O) fun a m => U.ge (FlaggedLoci.mem_core (.modp a trivial m))).regAt' (by
    rw [sup_of_le_right (a := 𝔠.coef O) (b := maximalIdeal O) (Ideal.span_le.2 fun _ m => m.2), ← FlaggedLoci.coef_pos (𝔠 := { 𝔠 with modp := True }) trivial]; exact FlaggedLoci.reg_coef)
  obtain ⟨z, e, pr⟩ : ∃ z, z = sat (𝔠.diag.all O n S ⊔ (maximalIdeal O).map (Algebra.ofId O _)) 𝔶 ∧ z.IsPrime := ⟨_, rfl, r.isPrime_sat⟩
  obtain ⟨l, m⟩ := sup_le_iff.1 ((le_sat q).trans e.ge)
  refine ⟨z, ⟨pr, l, e.le.trans (sat_le q r.le le_rfl)⟩, by simpa using m (Ideal.mem_map_of_mem _ IsScal.p_mem), fun d hd x hx => ?_⟩
  let K : Ideal (𝒰 O D.K n) := ⟨⟨⟨{x | x ∈ z ∧ d x = 0}, fun a b => ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩⟩, zero_mem _, map_zero _⟩,
    fun a x m => ⟨z.mul_mem_left a m.1, by simp [hd.1, m.2, eq_zero_iff_mem.2 m.1]⟩⟩
  obtain ⟨u, nu, k⟩ := (mem_sat q).1 (e.le hx)
  replace nu : u ∉ z := fun m => nu (sat_le q r.le le_rfl (e.le m))
  have : 𝔠.diag.all O n S ⊔ (maximalIdeal O).map (Algebra.ofId O _) ≤ K :=
    sup_le (fun x h => ⟨l h, hd.2 x h⟩) (Ideal.map_le_iff_le_comap.2 fun a h => ⟨m (Ideal.mem_map_of_mem _ h), FlaggedLoci.tan_const hd a⟩)
  simpa [hd.1, eq_zero_iff_mem.2 hx, mt eq_zero_iff_mem.1 nu] using (this k).2

theorem exists_twist (U : IsUnobstructed₃ 𝔶 S) (h : Btw (𝔠.diag.all O n S) 𝔰 𝔶) {v : WildPrime D.K} (ν : Dec v.1 →ₜ* Multiplicative ℤ_[p]) (s : Set (Fin (n + 1)))
    (unr : ∀ i ∈ s, 𝔠.wt v i ≠ none → ∀ g : Dec v.1, g.1.1 ∈ v.1.place.I → ν g = 1) (tie : v ∈ 𝔠.tie → ∀ i, sh (n / 2 + 1) i ∈ s ↔ i ∈ s) {i} {I J : Finset (Fin (n + 1))}
    (m : i ∈ s) (only : ∀ j ∈ I ∪ J, j ∈ s → j = i) (ne : ¬ (i ∈ I ↔ i ∈ J)) : ∃ d ∈ Tan (mkₐ O 𝔰) (𝔠.diag.all O n S), ∀ g,
      letI x := d (∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i); (ν g = 1 → x = 0) ∧ (ν g = .ofAdd 1 → x ≠ 0) := by
  suffices key : ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K n →ₐ[O] B), IsLocalHom f → (∀ r, f r = 0 ↔ r ∈ 𝔰) → ∃ d ∈ Tan f (𝔠.diag.all O n S), ∀ g,
      letI x := d (∏ i ∈ I, (uS O D.K n).δ v g i - ∏ i ∈ J, (uS O D.K n).δ v g i); (ν g = 1 → x = 0) ∧ (ν g = .ofAdd 1 → x ≠ 0) by
    have := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O n S) (le_sup_left.trans h.2) le_rfl h.1
    exact key _ (Summands₂.mk_local h.1.1) fun _ => eq_zero_iff_mem
  intro B _ _ _ f _ ker
  obtain ⟨ν, rfl⟩ : ∃ μ : ∀ w : WildPrime D.K, Dec w.1 →ₜ* Multiplicative ℤ_[p], μ v = ν := ⟨Pi.mulSingle v ν, by simp⟩
  have sm := U.smooth_loc h.1 h.2 h.3
  have := Rep.local_comp f (toLoc O D.K n)
  obtain ⟨d₀, h₀, -, x⟩ := ArtinAllFieldsProofs.DiagonalTangentVectors.exists_tan_diag (𝔠 := 𝔠) (f.comp (toLoc O D.K n)) (fun r m => (ker _).2 (h.2 (sm.le m))) 0
    (fun w g m => if w = v ∧ m ∈ s then algebraMap O B (padicIntHom p O (ν w g).toAdd) else 0) (fun _ _ => rfl) (fun w g g' => by ext m; simp [ite_add_ite]) (fun w m => by
      have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
      split_ifs; exacts [(IsCont.padic IsScal.p_mem (padicIntHom p O) (continuous_toAdd.comp (ν w).continuous)).localHom (algebraMap O B), .const 0])
    (fun w g m => by ext; simp [Pres.hom_tors _ m]) (fun w g m a b => ite_eq_right_iff.2 (by rintro ⟨rfl, e⟩; simp [unr _ e a _ b]))
    fun w t g j => if_congr (and_congr_right fun e => tie (e ▸ t) j) rfl rfl
  obtain ⟨u, hu, H⟩ := sm.exists_tan
  obtain ⟨d, hd, e⟩ := H f (fun r m => (ker r).2 (h.2 m)) d₀ h₀
  refine ⟨d, hd, fun g => ?_⟩
  have k (K : Finset _) (l : K ⊆ I ∪ J) : d (∏ i ∈ K, (uS O D.K n).δ v g i) = (∑ j ∈ K, if j = i then f u * algebraMap O B (padicIntHom p O (ν v g).toAdd) else 0) * f (∏ i ∈ K, (uS O D.K n).δ v g i) := by
    induction K using Finset.cons_induction with
    | empty => simp [FlaggedLoci.tan_one hd]
    | cons j K _ ih =>
      obtain ⟨a, l⟩ := Finset.cons_subset.1 l
      rw [Finset.prod_cons, hd.1, ih l, ← FlaggedLoci.toLoc_δ v g j, e, x, map_mul, Finset.sum_cons]
      by_cases e : j = i
      · simp [e, m, -Finset.sum_ite_eq']; ring
      · simp [e, mt (only j a) e, -Finset.sum_ite_eq']; ring
  have un (J : Finset _) : IsUnit (f (∏ i ∈ J, (uS O D.K n).δ v g i)) := .map f (IsUnit.prod_iff.2 fun j _ => by
    simpa [Sol.co, Loc.co, Par.co] using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Summands₂.universalSolution_coord_mem (O := O) (.loc (.par (.δ v g j))))))
  rw [map_sub, k I Finset.subset_union_left, k J Finset.subset_union_right]
  refine ⟨fun e => by simp [e], fun e => ?_⟩
  by_cases a : i ∈ I <;> simp [e, ← not_iff.1 ne, a, -map_prod, (un _).mul_left_eq_zero, ker, hu]

def fold (c : ℕ) (i : Fin (k + k + 1 + 1)) : Fin (k + k + 1 + 1) := Fin.ofNat _ (if i.1 ≤ k then c + i else c + i - (k + 1))
def copy (c : ℕ) (y : Mat (k + k + 1) R) : Mat (k + k + 1) R := .of fun i j => if i.1 ≤ k ↔ j.1 ≤ k then y (fold c i) (fold c j) else 0

variable (hc : c = 0 ∨ c = k + 1)
include hc in
theorem fold_val (i : Fin (k + k + 1 + 1)) : i.1 ≤ k ∧ (fold c i).1 = c + i ∨ k < i.1 ∧ (fold c i).1 + (k + 1) = c + i := by
  rw [fold, Fin.val_ofNat, Nat.mod_eq_of_lt] <;> split_ifs <;> omega

include hc in
theorem copy_mul {u} {x y : Mat (k + k + 1) R} (hx : x ∈ tri _ R u) (hy : y ∈ tri _ R u) : copy c (x * y) = copy c x * copy c y := by
  ext i j
  have := fold_val hc i; have := fold_val hc j
  simp only [copy, Matrix.mul_apply, Matrix.of_apply, ite_zero_mul_ite_zero]
  split_ifs with e; swap
  · exact (Finset.sum_eq_zero fun l _ => if_neg fun h => e (h.1.trans h.2)).symm
  rw [← Finset.sum_filter]
  refine (Finset.sum_of_injOn (fold c) (fun a ha b hb h => ?_) (fun _ _ => by simp) (fun l _ n => by_contra fun z => n ?_) fun _ _ => rfl).symm
  · have := (Finset.mem_filter.1 ha).2.1; have := (Finset.mem_filter.1 hb).2.1; have := fold_val hc a; have := fold_val hc b; omega
  have : c ≤ l.1 ∧ l.1 ≤ c + k := by
    have a := mt (hx _ l) (left_ne_zero_of_mul z); have b := mt (hy l _) (right_ne_zero_of_mul z)
    cases u <;> simp [Out] at a b <;> omega
  obtain ⟨a, h⟩ : ∃ a : Fin (k + k + 1 + 1), i.1 ≤ k ∧ a.1 = l - c ∨ k < i.1 ∧ a.1 = l - c + (k + 1) :=
    (le_or_gt i.1 k).elim (fun h => ⟨⟨l - c, by omega⟩, .inl ⟨h, rfl⟩⟩) fun h => ⟨⟨l - c + (k + 1), by omega⟩, .inr ⟨h, rfl⟩⟩
  have := fold_val hc a
  exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩

section
variable (P : Loc D.K n R) (σ : WildPrime D.K → Fin (n + 1) → Fin (n + 1)) (Y : ∀ v : WildPrime D.K, Dec v.1 → Mat n R)
def scale (v : WildPrime D.K) (g : Dec v.1) (j : ℕ) : R := ∏ i : Fin (n + 1) with j < i.1, P.δ v g (σ v i) * P.δ v g⁻¹ i
def redo : Loc D.K n R := ⟨⟨P.w, fun v g i => P.δ v g (σ v i)⟩, P.t, fun v g => ⟨Y v g, fun j => (P.c v g).e j * scale P σ v g j⟩⟩
variable {P}

theorem redo_spec [IsCNL R] (H : IsLoc P) (E : ∀ {r}, 𝔠.Eqn O P r → r = 0) (tr : ∀ v g, Y v g ∈ tri n R (up v.1)) (dg : ∀ v g i, Y v g i i = P.δ v g (σ v i))
    (one : ∀ v, Y v 1 = 1) (mul : ∀ v g h, Y v (g * h) = Y v g * Y v h) (cont : ∀ v i j, IsCont R (Y v · i j)) (l : c + k ≤ n)
    (fix : ∀ v i, c ≤ i.1 → i.1 ≤ c + k → σ v i = i) (sub : ∀ v g (i j : Fin (k + 1)), Y v g (sh c i) (sh c j) = (P.c v g).y (sh c i) (sh c j))
    (π : R →+* B) (red : ∀ v g i j, π (Y v g i j) = π ((P.c v g).y i j)) :
    IsLoc (redo P σ Y) ∧ (redo P σ Y).sub c k = P.sub c k ∧ (redo P σ Y).map π = P.map π := by
  have tP (v g) : (P.c v g).y ∈ tri n R (up v.1) := fun i j o => E (.tri v g i j o)
  have dP (v g i) := sub_eq_zero.1 (E (.chr v g i))
  have mu (v i g h) : P.δ v (g * h) i = P.δ v g i * P.δ v h i := (H.chr v i).mul g h
  have inv (v g i) : P.δ v g i * P.δ v g⁻¹ i = 1 := by rw [← mu, mul_inv_cancel, ← dP, (H.comp v).one]; simp
  have sm (v g h j) : scale P σ v (g * h) j = scale P σ v g j * scale P σ v h j := by simp only [scale, mul_inv_rev, mu, Finset.prod_mul_distrib]; ring
  have mi (v g j) : minor P.t j (Y v g) = minor P.t j (P.c v g).y * scale P σ v g j := by
    rw [minor_tri _ (tr v g), minor_tri _ (tP v g), scale, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [dg, dP, mul_left_comm, inv, mul_one]
  have ext {R : Type} {n} {P Q : Loc D.K n R} (w : P.w = Q.w) (t : P.t = Q.t) (δ : ∀ v g i, P.δ v g i = Q.δ v g i) (y : ∀ v g i j, (P.c v g).y i j = (Q.c v g).y i j)
    (e : ∀ v g j, (P.c v g).e j = (Q.c v g).e j) : P = Q := Loc.ext w (funext₃ δ) t (funext₂ fun v g => El.ext (Matrix.ext (y v g)) (funext (e v g)))
  refine ⟨⟨fun v i => H.chr v _, fun v => ⟨El.ext (one v) (funext fun j => by simp [redo, (H.comp v).one]),
    fun g h => El.ext ((mul ..).trans (triangularAlgebraMul_eq_mul_of_triangular _ (tr v g) (tr v h)).symm) (funext fun j => ?_), ?_⟩, fun v g h => ?_⟩,
    ext rfl rfl (fun v g i => congrArg (P.δ v g) (fix v _ (by rw [FlaggedLoci.sh_val i l]; omega) (by rw [FlaggedLoci.sh_val i l]; omega))) sub fun v g j => ?_, ?_⟩
  · simp only [redo, (H.comp v).mul, groupLaw₂, defect_tri _ (tP v g) (tP v h), defect_tri _ (tr v g) (tr v h), mi, sm]; ring
  · rintro (⟨i, k⟩ | j)
    · exact (cont v i k).sub (.const _)
    · exact ((H.comp v).cont (.e j)).mul (IsCont.prod _ fun i _ => (H.chr v _).cont.mul ((H.chr v i).cont.comp continuous_inv))
  · have this (i) : P.δ v g i = 1 := (H.chr v i).tors g h
    simp [redo, El.a, minor_tri _ (tr v g), FlaggedLoci.det_tri _ (tr v g), dg, this, fun j => E (.tors v g j h)]
  · have : scale P σ v g (c + j) = scale P σ v g (c + k) := (Finset.prod_subset (fun i => by simp; omega) fun i a b => by
      simp at a b; rw [fix v i (by omega) b, inv]).symm
    simp only [Loc.sub, submatrixElement, blockParameter₂, redo, dif_pos (show c + j.1 < n by omega), this, mi]
    split_ifs with h
    · have u : IsUnit (scale P σ v g (c + k)) := IsUnit.prod_iff.2 fun i _ => (IsUnit.of_mul_eq_one _ (inv ..)).mul (.of_mul_eq_one _ (inv ..))
      rw [Ring.mul_inverse_rev, mul_assoc, Ring.mul_inverse_cancel_left _ _ u]
    · rw [scale, Finset.prod_eq_one fun i m => by simp at m; omega, mul_one]
  have this (v g i) : π (P.δ v g (σ v i)) = π (P.δ v g i) := by rw [← dg, red, dP]
  refine ext rfl rfl this red fun v g j => show π (_ * scale P σ v g j) = π _ from ?_
  rw [map_mul, scale, map_prod, Finset.prod_eq_one fun i _ => by rw [map_mul, this, ← map_mul, inv, map_one], mul_one]
end

include hc in
theorem eqn_with_tie_of_cut_empty [IsCNL R] {P : Loc D.K (k + k + 1) R} (H : IsLoc P) (cut : ∀ v, 𝔠.cut v = ∅) (wt : ∀ v i, 𝔠.wt v i ≠ none → c ≤ i ∧ i ≤ c + k)
    (E : ∀ {r}, Cond.Eqn O { 𝔠 with tie := ∅ } P r → r = 0) (π : R →+* B) (E' : ∀ {r}, 𝔠.Eqn O (P.map π) r → r = 0) :
    ∃ Q : Loc D.K (k + k + 1) R, (IsLoc Q ∧ Q.sub c k = P.sub c k ∧ Q.map π = P.map π) ∧ ∀ r, 𝔠.Eqn O Q r → r = 0 := by
  have l : c + k ≤ k + k + 1 := by omega
  have fv := fold_val hc
  have fx (i : Fin (k + k + 1 + 1)) (a : c ≤ i.1) (b : i.1 ≤ c + k) : fold c i = i := by have := fv i; omega
  obtain ⟨σ, Y, cs⟩ : ∃ (σ : WildPrime D.K → Fin (k + k + 1 + 1) → Fin (k + k + 1 + 1)) (Y : ∀ v : WildPrime D.K, Dec v.1 → Mat (k + k + 1) R), ∀ v,
      (v ∉ 𝔠.tie ∧ (∀ i, σ v i = i) ∧ ∀ g, Y v g = (P.c v g).y) ∨ v ∈ 𝔠.tie ∧ (∀ i, σ v i = fold c i) ∧ ∀ g, Y v g = copy c (P.c v g).y :=
    ⟨fun v i => if v ∈ 𝔠.tie then fold c i else i, fun v g => if v ∈ 𝔠.tie then copy c (P.c v g).y else (P.c v g).y, fun v => by by_cases h : v ∈ 𝔠.tie <;> simp [h]⟩
  have tP (v g) : (P.c v g).y ∈ tri _ R (up v.1) := fun i j o => E (.tri v g i j o)
  have tr (v g) : Y v g ∈ tri _ R (up v.1) := by
    obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := cs v <;> rw [e]
    · exact tP v g
    refine fun i j o => ite_eq_right_iff.2 fun h => tP v g _ _ ?_
    have := fv i; have := fv j; unfold Out at o ⊢; split_ifs at o ⊢ <;> omega
  have dg (v g i) : Y v g i i = P.δ v g (σ v i) := by obtain ⟨-, s, e⟩ | ⟨-, s, e⟩ := cs v <;> simp [s, e, copy, fun i => sub_eq_zero.1 (E (.chr v g i))]
  have fix (v) (i : Fin (k + k + 1 + 1)) (a : c ≤ i.1) (b : i.1 ≤ c + k) : σ v i = i := (cs v).elim (·.2.1 i) fun h => (h.2.1 i).trans (fx i a b)
  have sv (i : Fin ((k + k + 1) / 2 + 1)) := And.intro (FlaggedLoci.sh_val (n := k + k + 1) (c := 0) i (by omega)) (FlaggedLoci.sh_val (n := k + k + 1) (c := (k + k + 1) / 2 + 1) i (by omega))
  refine ⟨_, redo_spec σ Y H E tr dg (fun v => ?_) (fun v g h => ?_) (fun v i j => ?_) l fix (fun v g i j => ?_) π fun v g i j => ?_, fun r e => ?_⟩
  · obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := cs v <;> rw [e, show (P.c v 1).y = 1 from congrArg El.y (H.comp v).one]
    ext i j; have := fv i; have := fv j
    simp only [copy, Matrix.of_apply, Matrix.one_apply]; split_ifs <;> first | rfl | omega
  · have : (P.c v (g * h)).y = (P.c v g).y * (P.c v h).y := (congrArg El.y ((H.comp v).mul g h)).trans (triangularAlgebraMul_eq_mul_of_triangular _ (tP v g) (tP v h))
    obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := cs v <;> simp only [e, this, copy_mul hc (tP v g) (tP v h)]
  · have this (i j) : IsCont R fun g => (P.c v g).y i j := (((H.comp v).cont (.y i j)).add (.const ((1 : Mat _ R) i j))).congr fun _ => sub_add_cancel ..
    obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := cs v <;> simp only [e, copy, Matrix.of_apply, this]
    split_ifs; exacts [this _ _, .const 0]
  · obtain ⟨-, -, e⟩ | ⟨-, -, e⟩ := cs v <;> rw [e]
    have := FlaggedLoci.sh_val i l; have := FlaggedLoci.sh_val j l
    rw [copy, Matrix.of_apply, if_pos, fx, fx] <;> omega
  · obtain ⟨-, -, e⟩ | ⟨t, -, e⟩ := cs v <;> rw [e]
    have tie (i j i' j' : Fin (k + k + 1 + 1)) (a : i.1 + (k + 1) = i'.1 ∧ j.1 + (k + 1) = j'.1) : π ((P.c v g).y i j) = π ((P.c v g).y i' j') := by
      obtain ⟨x, y, _, _⟩ : ∃ x y : Fin ((k + k + 1) / 2 + 1), x.1 = i.1 ∧ y.1 = j.1 := ⟨⟨i, by omega⟩, ⟨j, by omega⟩, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : i = sh 0 x ∧ j = sh 0 y ∧ i' = sh ((k + k + 1) / 2 + 1) x ∧ j' = sh ((k + k + 1) / 2 + 1) y := by have := sv x; have := sv y; omega
      exact sub_eq_zero.1 (E' (.tie v g x y t))
    rw [copy, Matrix.of_apply]; split_ifs with h
    · have := fv i; have := fv j
      obtain a | a | a := lt_trichotomy (fold c i) i
      exacts [tie _ _ _ _ (by omega), by rw [a, show fold c j = j by omega], (tie _ _ _ _ (by omega)).symm]
    · exact π.map_zero.trans (E' (.half v g i j t ⟨_, rfl, by omega⟩)).symm
  have on {v} (t : v ∈ 𝔠.tie) (g) : ((redo P σ Y).c v g).y = copy c (P.c v g).y := ((cs v).resolve_left (·.1 t)).2.2 g
  induction e with
  | w => exact E .w
  | tri v g i j h => exact tr v g i j h
  | chr v g i => exact sub_eq_zero.2 (dg v g i)
  | tors v g j h => exact mul_eq_zero_of_left (E (.tors v g j h)) _
  | wt v g i h a b => exact E (.wt v g (σ v i) h (by have := wt v i (by simp [a]); rwa [fix v i this.1 this.2]) b)
  | zero j h => exact E (.zero j h)
  | cut v g i j h => simp [cut, Across] at h
  | half v g i j a b => obtain ⟨_, rfl, b⟩ := b; rw [on a]; exact if_neg (by omega)
  | tie v g i j a =>
    have e (i : Fin ((k + k + 1) / 2 + 1)) : fold (k := k) c (sh ((k + k + 1) / 2 + 1) i) = fold c (sh 0 i) := by
      have := sv i; have := fv (sh 0 i); have := fv (sh ((k + k + 1) / 2 + 1) i); omega
    have := sv i; have := sv j
    rw [on a, copy, Matrix.of_apply, Matrix.of_apply, if_pos (by omega), if_pos (by omega), e, e, sub_self]
  | modp a m n => exact E (.modp a m n)

include hc in
theorem retie_tan [IsCNL B] (cut : ∀ v, 𝔠.cut v = ∅) (wt : ∀ v i, 𝔠.wt v i ≠ none → c ≤ i ∧ i ≤ c + k) (f : 𝕃 O D.K (k + k + 1) →ₐ[O] B) (_ : IsLocalHom f)
    (le : 𝔠.loc O _ ≤ RingHom.ker f) {d} (hd : d ∈ Tan f (Cond.loc O (k + k + 1) { 𝔠 with tie := ∅ })) :
    ∃ d' ∈ Tan f (𝔠.loc O (k + k + 1)), ∀ a, d' (subLoc O D.K _ c k a) = d (subLoc O D.K _ c k a) := by
  have l : c + k ≤ k + k + 1 := by omega
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, φ1, φ2⟩ := FlaggedLoci.exists_dual hd
  have un : Cond.loc O (k + k + 1) { 𝔠 with tie := ∅ } ≤ 𝔠.loc O _ := sup_le_sup_left (ideal_mono (𝔠 := { 𝔠 with tie := ∅ }) (𝔠' := 𝔠) (fun _ _ _ => id) (fun _ => id) le_rfl (Set.empty_subset _) id) _
  have lφ : Cond.loc O _ { 𝔠 with tie := ∅ } ≤ RingHom.ker φ := fun r m => TrivSqZeroExt.ext ((φ1 r).trans (le (un m))) ((φ2 r).trans (hd.2 r m))
  have key {R : Type} [CommRing R] [Algebra O R] [IsCNL R] (φ : 𝕃 O D.K (k + k + 1) →ₐ[O] R) [IsLocalHom φ] (lφ : Cond.loc O _ { 𝔠 with tie := ∅ } ≤ RingHom.ker φ)
      (π : R →+* B) (e : ⇑f = π ∘ φ) : ∃ ψ : 𝕃 O D.K (k + k + 1) →ₐ[O] R, 𝔠.loc O _ ≤ RingHom.ker ψ ∧ (∀ r, π (ψ r) = f r) ∧ ψ.comp (subLoc O D.K _ c k) = φ.comp (subLoc O D.K _ c k) := by
    have := FlaggedLoci.analyticLocalRing_of_isLocalHom φ
    obtain ⟨Q, ⟨lo, su, re⟩, eq⟩ := eqn_with_tie_of_cut_empty (O := O) hc (FlaggedLoci.isLoc lφ) cut wt (eqn_zero φ lφ) π fun h => eqn_zero f le (by rw [e]; exact h)
    have co (a) : Q.co a - ((uL O D.K _).map φ).co a ∈ RingHom.ker π := by rw [RingHom.sub_mem_ker_iff, ← co_map, re, co_map]
    have m (a) : Q.co a ∈ maximalIdeal R := (Submodule.sub_mem_iff_left _ (co_mem φ a)).1 (le_maximalIdeal (RingHom.ker_ne_top π) (co a))
    have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X m a
    have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => X a ▸ m a
    have := Rep.local_comp φ (subLoc O D.K _ c k)
    have := Rep.local_comp (Q.hom O) (subLoc O D.K _ c k)
    refine ⟨Q.hom O, sup_le ((locs_le_ker_iff_isLoc _).2 (by rwa [Loc.map_hom m])) ((Ideal.map_eq_bot_iff_le_ker _).1 ?_), fun r => ?_, hom_eq _ _ ?_⟩
    · rw [Cond.map_ideal, Loc.map_hom m]; exact Ideal.span_eq_bot.2 eq
    · rw [e]
      refine (RingHom.sub_mem_ker_iff π).1 (Ser.sub_mem (Q.hom O) φ (fun a => ?_) r)
      rw [X, ← ArtinAllFieldsProofs.DualNumberSmoothLocus.univLocal_coord_eq_X, ← show _ = φ _ from co_map φ.toRingHom _ a]; exact co a
    · rw [map_comp_subLoc l, map_comp_subLoc l, Loc.map_hom m, su]
  obtain ⟨ψ, a, (b : ∀ r, (ψ r).fst = f r), e⟩ := key φ lφ (TrivSqZeroExt.fstHom B B B).toRingHom (funext φ1).symm
  exact ⟨(TrivSqZeroExt.sndHom B B).restrictScalars O ∘ₗ ψ.toLinearMap, ⟨fun x y => by simp [b, mul_comm], fun r m => congrArg TrivSqZeroExt.snd (a m)⟩,
    fun r => (congrArg TrivSqZeroExt.snd (DFunLike.congr_fun e r)).trans (φ2 _)⟩

theorem tied_summand {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (y : IsBase A 𝔶) (hc : c = 0 ∨ c = k + 1) : ∀ᶠ S in far A, ∀ 𝔠 : Cond D.K, 𝔠.At 𝔶 → k ∈ 𝔠.zero → (∀ v, 𝔠.cut v = ∅) →
    (∀ v i, 𝔠.wt v i ≠ none → c ≤ i ∧ i ≤ c + k) → summand (𝔠.locus 𝔶 S) c k = (𝔠.shift c).locus (summand 𝔶 c k) S := by
  have l : c + k ≤ k + k + 1 := by omega
  obtain ⟨s, ed, ec⟩ : ∃ s, (Cut.half k s).edge = k ∧ c = (Cut.half k s).c := hc.elim (⟨true, rfl, ·⟩) (⟨false, rfl, ·⟩)
  filter_upwards [y.eventually_isUnobstructed, (y.summand l).eventually_isUnobstructed, y.link (.half k s) ∅, y.eventually_smoothAt_summand₂ (.half k s)] with S U U' L sm 𝔠 a z cut wt
  have en : ∀ j < k + k + 1, j ∈ ends c k → j ∈ 𝔠.zero := fun j _ (m : _ ∨ _) => by rwa [show j = k by omega]
  obtain ⟨𝔭, N, lo, dg⟩ : ∃ 𝔭, Nice (𝔠.all O _ S) 𝔭 𝔶 ∧ 𝔠.locus 𝔶 S ≤ 𝔭 ∧ 𝔠.diag.all O _ S ≤ 𝔭 := ⟨_, U.nice_diag a, U.locus_le_diag a, le_sat y.prime⟩
  have q := N.1
  have a' := at_shift a l en (N.2.trans N.3)
  have N' : Nice ((𝔠.shift c).locus (summand 𝔶 c k) S) (summand 𝔭 c k) (summand 𝔶 c k) := ⟨inferInstance, (U'.locus_le_diag a').trans
    (sat_le inferInstance ((Cond.all_le_summand (𝔠 := 𝔠.diag) l en).trans (Ideal.comap_mono dg)) (Ideal.comap_mono N.3)), Ideal.comap_mono N.3, avoids_sub l N.4⟩
  rw [← U.sat_eq a ⟨q, lo, N.3, N.4⟩, ← U'.sat_eq a' N']
  have hl := Cond.all_le_summand (O := O) (S := S) l en
  refine (SmoothAt.of_tan (by rw [Algebra.comp_ofId]; exact U.smoothAt a N) (U'.smoothAt a' (U'.nice_all a' N')) hl fun d hd => ?_).comap_sat
  have un : Cond.all O _ { 𝔠 with tie := ∅ } S ≤ 𝔭 := (all_mono (𝔠 := { 𝔠 with tie := ∅ }) (𝔠' := 𝔠) (fun _ _ _ => id) (fun _ => id) le_rfl (Set.empty_subset _) id).trans N.2
  replace sm : SmoothAt (subMap O D.K _ c k) ((𝔠.shift c).all O k S) (Cond.all O _ { 𝔠 with tie := ∅ } S) 𝔭 := by
    subst ec; exact sm { 𝔠 with tie := ∅ } 𝔭 ⟨⟨a.gap, fun _ h => h.elim⟩, le_sup_right.trans (un.trans N.3)⟩ rfl (by rwa [ed]) ⟨q, un, N.3, N.4⟩
  suffices key : ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K (k + k + 1) →ₐ[O] B), IsLocalHom f → (∀ r, f r = 0 ↔ r ∈ 𝔭) →
      (∀ d₁ ∈ Tan (f.comp (subMap O D.K _ c k)) (sols O k S ∪ Set.range (toLoc O D.K k)), ∃ u ∉ 𝔭, ∃ d ∈ Tan f (sols O (k + k + 1) S ∪ Set.range (toLoc O D.K _)), ∀ r, d (subMap O D.K _ c k r) = f u * d₁ r) →
      ∀ d ∈ Tan (f.comp (subMap O D.K _ c k)) ((𝔠.shift c).all O k S), ∃ d' ∈ Tan f (𝔠.all O (k + k + 1) S), ∃ u ≠ 0, ∀ a, d' (subMap O D.K _ c k a) = u * d a by
    have := Smo.isCompleteNoetherianLocal_quotient_of_le (𝔠 := sols O _ S) (le_sup_left.trans N.2) le_rfl q
    refine key _ (Summands₂.mk_local q.1) (fun _ => eq_zero_iff_mem) (fun d₁ h₁ => ?_) d ⟨hd.1, fun r m => hd.2 r (.inl m)⟩
    subst ec
    obtain ⟨u, n, d, hd, _, _, _, _, e, _⟩ := L 𝔭 q (sup_le (le_sup_left.trans N.2) (Ideal.span_le.2 (Set.image_subset_iff.2 fun j m =>
      N.2 (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j (by rwa [Eq.trans m ed]))))))) N.3 d₁ h₁ 0 (Submodule.zero_mem _)
    exact ⟨u, mt (N.3 ·) n, d, hd, e⟩
  clear L hd d
  intro B _ _ _ f _ ker L d hd
  have kf : 𝔭 ≤ RingHom.ker f := fun r => (ker r).2
  obtain ⟨u₁, n₁, H⟩ := sm.exists_tan
  obtain ⟨d₁, h₁, e₁⟩ := H f (un.trans kf) d hd
  have s₂ := U.smooth_loc q N.2 N.3
  obtain ⟨dL, hL, eL⟩ := retie_tan hc cut wt _ (Rep.local_comp f (toLoc O D.K _)) (fun r m => kf (N.2 (s₂.le m))) (d := d₁ ∘ₗ (toLoc O D.K _).toLinearMap)
    ⟨(SerAux.tan_comp h₁ _).1, fun r m => h₁.2 _ ((U.smooth_loc q un N.3).le m)⟩
  obtain ⟨u₂, n₂, H⟩ := s₂.exists_tan
  obtain ⟨d₂, h₂, e₂⟩ := H f (N.2.trans kf) dL hL
  obtain ⟨u₃, n₃, d₃, h₃, e₃⟩ := L ((f u₂ * f u₁) • d - d₂ ∘ₗ (subMap O D.K _ c k).toLinearMap) ⟨fun x y => by simp [hd.1, h₂.1]; ring, by
    rintro r (m | ⟨r, rfl⟩)
    · simp [hd.2 r (Ideal.mem_sup_left m), h₂.2 _ (hl (Ideal.mem_sup_left m))]
    have : subMap O D.K _ c k (toLoc O D.K k r) = toLoc O D.K _ (subLoc O D.K (k + k + 1) c k r) := DFunLike.congr_fun (subMap_comp_toLoc l) r
    simp [mul_assoc, ← e₁, this, e₂, eL]⟩
  refine ⟨f u₃ • d₂ + d₃, add_mem (Submodule.smul_mem _ _ h₂) ⟨h₃.1, fun r m => ?_⟩, _, mt (ker _).1 (q.mul_notMem n₃ (q.mul_notMem n₂ n₁)), fun r => by simp [e₃]; ring⟩
  simpa only [ArtinAllFieldsProofs.DualNumberSmoothLocus.snd_dualHom, TrivSqZeroExt.snd_zero] using
    congrArg TrivSqZeroExt.snd (RingHom.mem_ker.1 (kills_all h₃ (N.2.trans kf) (fun r m => h₃.2 r (.inl m)) (fun r _ => h₃.2 _ (.inr ⟨r, rfl⟩)) m))

end ArtinAllFields.EF.RankInduction₂.Purity₃.ClearPoints
