import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.LangTheorem
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TypeAStatement
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.SesquilinearForm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.BreuilKisinRatios
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k] {i j a b : Fin m} {F : PGL(Fin m, k) ≃* PGL(Fin m, k)}

def PD (F : PGL(Fin m, k) ≃* PGL(Fin m, k)) : Prop :=
  (∀ g : GL (Fin m) k, Mono g 1 → ∃ h, Mono h 1 ∧ F (mk g) = mk h) ∧
    ∀ h : GL (Fin m) k, Mono h 1 → ∃ g, Mono g 1 ∧ F (mk g) = mk h

theorem ex_s [Infinite k] : ∃ s : k, s ≠ 0 ∧ s ≠ 1 ∧ s ≠ -1 := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  exact ⟨s, by simpa using hs⟩

theorem K_le [Infinite k] (h' : a ≠ b)
    (H : ∀ d : GL (Fin m) k, Mono d 1 → d.val i i = d.val j j → d.val a a = d.val b b) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  obtain ⟨s, h0, h1, -⟩ := ex_s (k := k)
  have e := fun c : Fin m =>
    H (dg (fun x => if x = c then s else 1) fun x => by split_ifs <;> simp [h0]) (monomial_diagGL _ _)
  simp only [diagGL_val, Matrix.diagonal_apply_eq] at e
  have e1 := e a
  have e2 := e b
  grind

theorem pow_col {N : Matrix (Fin m) (Fin m) k} {c : Fin m} (h : ∀ x, x ≠ c → N x c = 0) (n : ℕ) :
    (N ^ n) c c = N c c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single c (fun x _ hx => by simp [h x hx])
      (by simp), ih, pow_succ]

theorem col_one [CharP k l] (hl : l.Prime) {N : GL (Fin m) k} (hN : N ^ l = 1) {c : Fin m}
    (h : ∀ x, x ≠ c → N.val x c = 0) : N.val c c = 1 :=
  char_root hl (by rw [← pow_col h, ← Units.val_pow_eq_pow_val, hN]; simp)

theorem row_one [CharP k l] (hl : l.Prime) {N : GL (Fin m) k} (hN : N ^ l = 1) {c : Fin m}
    (h : ∀ x, x ≠ c → N.val c x = 0) : N.val c c = 1 :=
  col_one hl (N := inverseTranspose₅ N⁻¹) (by rw [← map_pow, inv_pow, hN]; simp) h

theorem img [IsAlgClosed k] [CharP k l] (hl : l.Prime) (F : PGL(Fin m, k) ≃* PGL(Fin m, k))
    (h : i ≠ j) : ∃ (N : GL (Fin m) k) (a b : Fin m), N ^ l = 1 ∧ F (mk (tv i j 1)) = mk N ∧
      a ≠ b ∧ N.val a b ≠ 0 := by
  obtain ⟨N, hN, e⟩ := uni_lift hl (F (mk (tv i j 1)))
    (by rw [← map_pow, ← map_pow, tv_pow_char_eq_one h]; simp)
  by_contra hn
  push Not at hn
  have : N = 1 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [col_one hl hN fun x hx => hn N x a hN e.symm hx]; simp
    · rw [hn N a b hN e.symm hab]; simp [hab]
  rw [this, map_one, eq_comm, map_eq_one_iff _ F.injective] at e
  exact one_ne_zero (eq_zero_of_mk_tv_eq_one h e)

theorem transportA [CharP k l] (hl : l.Prime) (i : Fin m) {d d' u N : GL (Fin m) k}
    (hd : F (mk d) = mk d') (h : F (mk u) = mk N) (hu : u ^ l = 1) (hN : N ^ l = 1) :
    d * u = u * d ↔ d' * N = N * d' := by
  rw [← comm_lift hl i hu, ← comm_lift hl i hN, ← hd, ← h, ← map_mul F, ← map_mul F,
    F.injective.eq_iff]

theorem supp [IsAlgClosed k] [CharP k l] (hl : l.Prime) (hF : PD F) (h : i ≠ j)
    {N : GL (Fin m) k} (hN : N ^ l = 1) (e : F (mk (tv i j 1)) = mk N) (hab : a ≠ b)
    (h0 : N.val a b ≠ 0) {x y : Fin m} (hxy : x ≠ y) (h1 : N.val x y ≠ 0) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨N', u, v, hN', e', huv, h2⟩ := img hl F.symm hab
  rw [MulEquiv.symm_apply_eq, eq_comm] at e'
  have k1 : ∀ d d' : GL (Fin m) k, Mono d 1 → Mono d' 1 → F (mk d) = mk d' →
      d'.val a a = d'.val b b → d.val u u = d.val v v := fun d d' hd hd' ed H =>
    (diag_comm hd N').1 ((transportA hl i ed e' hN' (tv_pow_char_eq_one hab 1)).2
      ((diag_comm_transvection_iff hd' hab one_ne_zero).2 H)) u v h2
  have k2 : ∀ d d' : GL (Fin m) k, Mono d 1 → Mono d' 1 → F (mk d) = mk d' →
      d.val i i = d.val j j → ∀ x y, N.val x y ≠ 0 → d'.val x x = d'.val y y :=
    fun d d' hd hd' ed H => (diag_comm hd' N).1 ((transportA hl i ed e (tv_pow_char_eq_one h 1) hN).1
      ((diag_comm_transvection_iff hd h one_ne_zero).2 H))
  have k3 := K_le (i := i) (j := j) huv fun d hd H => by
    obtain ⟨d', hd', ed⟩ := hF.1 d hd
    exact k1 d d' hd hd' ed (k2 d d' hd hd' ed H a b h0)
  refine K_le (k := k) hxy fun d' hd' H => ?_
  obtain ⟨d, hd, ed⟩ := hF.2 d' hd'
  have := k1 d d' hd hd' ed H
  exact k2 d d' hd hd' ed (by grind) x y h1

theorem exists_map_transvection_one_eq [IsAlgClosed k] [CharP k l] (hl : l.Prime) (hF : PD F) (h : i ≠ j) :
    ∃ a b x, a ≠ b ∧ x ≠ 0 ∧ F (mk (tv i j 1)) = mk (tv a b x) := by
  obtain ⟨N, a, b, hN, e, hab, h0⟩ := img hl F h
  have hs := fun x y => supp hl hF h hN e hab h0 (x := x) (y := y)
  have hba : N.val b a = 0 := by
    obtain ⟨s, s0, s1, s2⟩ := ex_s (k := k)
    have hy : ∀ x : Fin m, (if x = a then s else 1) ≠ 0 := fun x => by split_ifs <;> simp [s0]
    obtain ⟨d, hd, ed⟩ := hF.2 _ (monomial_diagGL _ hy)
    have e1 : F (mk (d * tv i j 1 * d⁻¹)) = mk (dg _ hy * N * (dg _ hy)⁻¹) := by
      simp only [map_mul, map_inv, ed, e]
    have e2 := (transportA hl i e1 e (tv_pow_char_eq_one h 1) hN).1
      (by rw [diag_conj_transvection hd h, ← transvection_add₂ h, ← transvection_add₂ h, add_comm])
    have e3 : ∀ x y, (dg _ hy * N * (dg _ hy)⁻¹).val x y =
        (if x = a then s else 1) * N.val x y * (if y = a then s else 1)⁻¹ := fun x y => by
      show (Matrix.diagonal _ * N.val * Matrix.diagonal _ : Matrix (Fin m) (Fin m) k) x y = _
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have e4 := congrArg (fun g : GL (Fin m) k => g.val a a) e2
    generalize dg _ hy * N * (dg _ hy)⁻¹ = M at e3 e4
    simp only [Units.val_mul, Matrix.mul_apply] at e4
    rw [← sub_eq_zero,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single b, e3, e3, if_pos rfl, if_neg hab.symm] at e4
    · field_simp at e4
      grind
    · intro c _ hc
      rcases eq_or_ne c a with rfl | hca
      · ring
      · have : N.val a c = 0 := by_contra fun hn => by have := hs a c hca.symm hn; grind
        simp [e3, this]
    · simp
  have hz : ∀ x y, x ≠ y → ¬(a = x ∧ b = y) → N.val x y = 0 := fun x y hxy hn =>
    by_contra fun hh => by have := hs x y hxy hh; grind
  refine ⟨a, b, N.val a b, hab, h0, e.trans (congrArg mk ?_)⟩
  ext x y
  rw [transvection_apply₂ hab]
  rcases eq_or_ne x y with rfl | hxy
  · rw [if_pos rfl, if_neg (by grind), add_zero]
    rcases eq_or_ne x b with rfl | hx
    · exact row_one hl hN fun y hy => hz _ _ hy.symm (by grind)
    · exact col_one hl hN fun y hy => hz _ _ hy (by grind)
  · have := hz x y hxy
    grind

theorem root [IsAlgClosed k] [CharP k l] (hl : l.Prime) (hF : PD F) (h : i ≠ j) :
    ∃ a b, a ≠ b ∧ (∀ c, ∃ c', F (mk (tv i j c)) = mk (tv a b c')) ∧
      ∀ c', ∃ c, F (mk (tv i j c)) = mk (tv a b c') := by
  obtain ⟨a, b, x, hab, hx, e⟩ := exists_map_transvection_one_eq hl hF h
  have k1 : ∀ d d' : GL (Fin m) k, Mono d 1 → Mono d' 1 → F (mk d) = mk d' →
      F (mk (tv i j (d.val i i * 1 / d.val j j))) = mk (tv a b (d'.val a a * x / d'.val b b)) :=
    fun d d' hd hd' ed => by
      simp only [← diag_conj_transvection hd h, ← diag_conj_transvection hd' hab, map_mul, map_inv, ed, e]
  have k0 : F (mk (tv i j 0)) = mk (tv a b 0) := by simp [transvection_zero₂, h, hab]
  have hy : ∀ (u : Fin m) (s : k), s ≠ 0 → ∀ x : Fin m, (if x = u then s else 1) ≠ 0 :=
    fun u s s0 x => by split_ifs <;> simp [s0]
  refine ⟨a, b, hab, fun c => ?_, fun c => ?_⟩ <;> rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, k0⟩
  · obtain ⟨d', hd', ed⟩ := hF.1 _ (monomial_diagGL _ (hy i c hc))
    exact ⟨_, by simpa [diagGL_val, h.symm] using k1 _ _ (monomial_diagGL _ _) hd' ed⟩
  · exact ⟨0, k0⟩
  · obtain ⟨d, hd, ed⟩ := hF.2 _ (monomial_diagGL _ (hy a (c / x) (div_ne_zero hc hx)))
    exact ⟨_, by simpa [diagGL_val, hab.symm, hx] using k1 _ _ hd (monomial_diagGL _ _) ed⟩

end LarsenPink
end
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k] {i j a b : Fin m} {F : PGL(Fin m, k) ≃* PGL(Fin m, k)}

theorem third (hm : 3 ≤ m) (i j : Fin m) : ∃ u, u ≠ i ∧ u ≠ j := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

theorem comb (hm : 3 ≤ m) (α : Fin m → Fin m → Fin m) (hne : ∀ i j, i ≠ j → α i j ≠ α j i)
    (hc : ∀ i j u v, i ≠ j → u ≠ v → ((j ≠ u ∧ i ≠ v) ↔ (α j i ≠ α u v ∧ α i j ≠ α v u))) :
    ∃ w : Fin m → Fin m, Function.Injective w ∧
      ((∀ i j, i ≠ j → α i j = w i) ∨ ∀ i j, i ≠ j → α i j = w j) := by
  choose o ho _ using fun i => third hm i i
  have h1 : ∀ j i u, i ≠ j → u ≠ j → α j i = α j u ∨ α i j = α u j := fun j i u hi hu => by
    have := hc i j j u hi hu.symm
    tauto
  have h2 : ∀ j, (∀ i u, i ≠ j → u ≠ j → α j i = α j u) ∨ ∀ i u, i ≠ j → u ≠ j → α i j = α u j := by
    intro j
    rw [or_iff_not_imp_left]
    intro h
    push Not at h
    obtain ⟨x, y, hx, hy, h⟩ := h
    have : ∀ i, i ≠ j → α i j = α x j := fun i hi => by
      have := h1 j x y hx hy
      have := h1 j i x hi hx
      have := h1 j i y hi hy
      grind
    exact fun i u hi hu => (this i hi).trans (this u hu).symm
  by_cases hp : ∀ j i u, i ≠ j → u ≠ j → α j i = α j u
  · have e : ∀ i j, i ≠ j → α i j = α i (o i) := fun i j h => hp i j _ h.symm (ho i)
    exact ⟨fun i => α i (o i), fun i j h => by_contra fun hn =>
      hne i j hn (by rw [e i j hn, e j i (Ne.symm hn)]; exact h), Or.inl e⟩
  · rw [not_forall] at hp
    obtain ⟨j, hj⟩ := hp
    have hj' := (h2 j).resolve_left hj
    have hn : ∀ x i u, i ≠ x → u ≠ x → α i x = α u x := fun x => by
      rcases eq_or_ne x j with rfl | hx
      · exact hj'
      refine (h2 x).resolve_left fun h => ?_
      obtain ⟨y, hy, hy'⟩ := third hm x j
      exact ((hc y x y j hy hy').1 ⟨hy.symm, hy'⟩).1
        ((h y j hy hx.symm).trans (hj' x y hx hy'))
    have e : ∀ i j, i ≠ j → α i j = α (o j) j := fun i j h => hn j i _ h (ho j)
    exact ⟨fun i => α (o i) i, fun i j h => by_contra fun hn =>
      hne i j hn (by rw [e i j hn, e j i (Ne.symm hn)]; exact h.symm), Or.inr e⟩

theorem single_mul_apply (i j a b u v : Fin m) (x y : k) :
    (Matrix.single i j x * Matrix.single a b y) u v =
      if j = a ∧ i = u ∧ b = v then x * y else 0 := by
  rcases eq_or_ne j a with rfl | h
  · simp [Matrix.single_apply]
  · simp [h]

theorem tv_commute_iff (h : i ≠ j) (h' : a ≠ b) {x y : k} (hx : x ≠ 0) (hy : y ≠ 0) :
    tv i j x * tv a b y = tv a b y * tv i j x ↔ j ≠ a ∧ i ≠ b := by
  have e : ∀ A B : Matrix (Fin m) (Fin m) k,
      (1 + A) * (1 + B) = (1 + B) * (1 + A) ↔ A * B = B * A := fun A B => by
    rw [← sub_eq_zero, ← sub_eq_zero (a := A * B)]
    congr! 1
    noncomm_ring
  rw [Units.ext_iff, Units.val_mul, Units.val_mul, transvection_val h, transvection_val h', e, ← Matrix.ext_iff]
  simp only [single_mul_apply]
  refine ⟨fun H => ?_, fun H u v => by grind⟩
  have h1 := H i b
  have h2 := H a j
  have := mul_ne_zero hx hy
  grind

theorem root_perm [IsAlgClosed k] [CharP k l] (hl : l.Prime) (hm : 3 ≤ m) (hF : PD F) :
    ∃ w : Fin m → Fin m, Function.Injective w ∧
      ((∀ i j, i ≠ j → ∀ c, ∃ c', F (mk (tv i j c)) = mk (tv (w i) (w j) c')) ∨
        ∀ i j, i ≠ j → ∀ c, ∃ c', F (mk (tv i j c)) = mk (tv (w j) (w i) c')) := by
  have H : ∀ i j : Fin m, ∃ a b, i ≠ j → a ≠ b ∧ (∀ c, ∃ c', F (mk (tv i j c)) = mk (tv a b c')) ∧
      ∀ c', ∃ c, F (mk (tv i j c)) = mk (tv a b c') := fun i j => by
    by_cases h : i = j
    · exact ⟨i, i, fun h' => absurd h h'⟩
    · obtain ⟨a, b, e⟩ := root hl hF h
      exact ⟨a, b, fun _ => e⟩
  choose α β H using H
  have H1 : ∀ i j, i ≠ j → ∃ x, x ≠ 0 ∧ F (mk (tv i j 1)) = mk (tv (α i j) (β i j) x) := by
    intro i j h
    obtain ⟨x, e⟩ := (H i j h).2.1 1
    refine ⟨x, ?_, e⟩
    rintro rfl
    rw [transvection_zero₂ (H i j h).1, map_one, map_eq_one_iff _ F.injective] at e
    exact one_ne_zero (eq_zero_of_mk_tv_eq_one h e)
  have rev : ∀ i j, i ≠ j → β i j = α j i := fun i j h => by
    obtain ⟨x, hx, e⟩ := H1 i j h
    obtain ⟨y, hy, e'⟩ := H1 j i h.symm
    have h1 := (H i j h).1
    have h2 := (H j i h.symm).1
    have := K_le (k := k) (i := α i j) (j := β i j) h2 fun d' hd' E => by
      obtain ⟨d, hd, ed⟩ := hF.2 d' hd'
      have := (diag_comm_transvection_iff hd h one_ne_zero).1 ((transportA hl i ed e (tv_pow_char_eq_one h 1)
        (tv_pow_char_eq_one h1 x)).2 ((diag_comm_transvection_iff hd' h1 hx).2 E))
      exact (diag_comm_transvection_iff hd' h2 hy).1 ((transportA hl i ed e' (tv_pow_char_eq_one h.symm 1)
        (tv_pow_char_eq_one h2 y)).1 ((diag_comm_transvection_iff hd h.symm one_ne_zero).2 this.symm))
    refine (this.resolve_left fun hh => ?_).1.symm
    obtain ⟨c, ec⟩ := (H i j h).2.2 y
    rw [hh.1, hh.2, ← ec, F.injective.eq_iff] at e'
    exact h (eq_of_mk_transvection_eq h.symm h one_ne_zero e').2.1
  obtain ⟨w, hw, e⟩ := comb hm α (fun i j h => rev i j h ▸ (H i j h).1) fun i j u v h h' => by
    obtain ⟨x, hx, e⟩ := H1 i j h
    obtain ⟨y, hy, e'⟩ := H1 u v h'
    rw [← rev i j h, ← rev u v h', ← tv_commute_iff h h' (one_ne_zero (α := k)) one_ne_zero,
      ← tv_commute_iff (H i j h).1 (H u v h').1 hx hy]
    exact transportA hl i e e' (tv_pow_char_eq_one h' 1) (tv_pow_char_eq_one (H u v h').1 y)
  refine ⟨w, hw, e.imp (fun e i j h => ?_) fun e i j h => ?_⟩
  · rw [← e i j h, ← e j i h.symm, ← rev i j h]
    exact (H i j h).2.1
  · rw [← e i j h, ← e j i h.symm, ← rev i j h]
    exact (H i j h).2.1

end LarsenPink
end
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k] {i j a b : Fin m}

theorem mk_tv_injective (h : i ≠ j) {x y : k} (e : mk (tv i j x) = mk (tv i j y)) : x = y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (eq_zero_of_mk_tv_eq_one h (by rw [← e, transvection_zero₂ h, map_one])).symm
  · exact (eq_of_mk_transvection_eq h h hx e).2.2

theorem cocycle (hm : 3 ≤ m) (s : Fin m → Fin m → k → k)
    (h1 : ∀ i j, i ≠ j → ∀ x y, s i j (x + y) = s i j x + s i j y)
    (h2 : ∀ i j u, i ≠ j → j ≠ u → i ≠ u → ∀ x y, s i u (x * y) = s i j x * s j u y)
    (h3 : ∀ i j, i ≠ j → s i j 1 ≠ 0) :
    ∃ (σ : k →+* k) (δ : Fin m → k), (∀ i, δ i ≠ 0) ∧
      ∀ i j, i ≠ j → ∀ c, s i j c * δ j = δ i * σ c := by
  have a1 : ∀ i j u, i ≠ j → i ≠ u → ∀ c, s i j c / s i j 1 = s i u c / s i u 1 := by
    intro i j u h h' c
    rcases eq_or_ne j u with rfl | h''
    · rfl
    rw [← mul_div_mul_right _ _ (h3 j u h''), ← h2 i j u h h'' h', ← h2 i j u h h'' h',
      mul_one, mul_one]
  have a2 : ∀ i j u, i ≠ u → j ≠ u → ∀ c, s i u c / s i u 1 = s j u c / s j u 1 := by
    intro i j u h h' c
    rcases eq_or_ne i j with rfl | h''
    · rfl
    rw [← mul_div_mul_left (s j u c) _ (h3 i j h''), ← h2 i j u h'' h' h, ← h2 i j u h'' h' h,
      one_mul, one_mul]
  have a3 : ∀ i j u v, i ≠ j → u ≠ v → ∀ c, s i j c / s i j 1 = s u v c / s u v 1 := by
    intro i j u v h h' c
    obtain ⟨z, hz, hz'⟩ := third hm i u
    rw [a1 i j z h hz.symm, a2 i u z hz.symm hz'.symm, a1 u z v hz'.symm h']
  let o : Fin m := ⟨0, by omega⟩
  obtain ⟨p, hp, -⟩ := third hm o o
  obtain ⟨q, hq, hq'⟩ := third hm o p
  have a4 : ∀ i j u, i ≠ j → j ≠ u → i ≠ u → s i u 1 = s i j 1 * s j u 1 := fun i j u h h' h'' => by
    rw [← h2 i j u h h' h'', mul_one]
  let σ : k →+* k := RingHom.mk' ⟨⟨fun c => s o q c / s o q 1, div_self (h3 _ _ hq.symm)⟩,
    fun x y => by
      show s o q (x * y) / s o q 1 = s o q x / s o q 1 * (s o q y / s o q 1)
      rw [a3 o q o p hq.symm hp.symm x, a3 o q p q hq.symm hq'.symm y,
        h2 o p q hp.symm hq'.symm hq.symm, a4 o p q hp.symm hq'.symm hq.symm, div_mul_div_comm]⟩
    fun x y => by
      show s o q (x + y) / s o q 1 = s o q x / s o q 1 + s o q y / s o q 1
      rw [h1 _ _ hq.symm, add_div]
  refine ⟨σ, fun i => if i = o then 1 else s i o 1, fun i => ?_, fun i j h c => ?_⟩
  · beta_reduce
    split_ifs with h
    exacts [one_ne_zero, h3 _ _ h]
  have e : s i j c = s i j 1 * σ c := by
    show _ = _ * (s o q c / s o q 1)
    rw [a3 o q i j hq.symm h, mul_div_cancel₀ _ (h3 _ _ h)]
  rw [e, mul_right_comm]
  congr 1
  beta_reduce
  split_ifs with hj hi hi
  · exact absurd (hi.trans hj.symm) h
  · rw [hj, mul_one]
  · rw [hi] at h ⊢
    obtain ⟨z, hz, hz'⟩ := third hm o j
    have e1 := a4 o j z h hz'.symm hz.symm
    rw [a4 j o z hj hz.symm hz'.symm, ← mul_assoc] at e1
    exact ((right_eq_mul₀ (h3 _ _ hz.symm)).1 e1)
  · exact (a4 i j o h hj hi).symm

theorem gen_eq [CharP k l] (hl : l.Prime) (i₀ : Fin m) (φ ψ : GL (Fin m) k →* PGL(Fin m, k))
    (h : ∀ i j, i ≠ j → ∀ c, φ (tv i j c) = ψ (tv i j c))
    (h' : ∀ i j, i ≠ j → ψ (tv i j 1) = mk (tv i j 1)) (g : GL (Fin m) k) : φ g = ψ g := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∀ g : GL (Fin m) k, g.val = M → φ g = ψ g) g.val g.det_ne_zero
    (fun D _ d hd => ?_) (fun t g hg => ?_) (fun A B hA hB pA pB g hg => ?_) g rfl
  · have hd' : Mono d 1 := fun i j hij => by rw [hd]; exact Matrix.diagonal_apply_ne _ hij
    obtain ⟨z, hz⟩ := mk_surjective ((ψ d)⁻¹ * φ d)
    rw [eq_comm, ← inv_mul_eq_one, ← hz, 
      mk_eq_iff.2 (?_ : ∃ c : k, c ≠ 0 ∧ (1 : GL (Fin m) k).val = _), map_one]
    have : z.val ∈ Set.range (Matrix.scalar (Fin m)) := by
      refine Matrix.mem_range_scalar_of_commute_single fun i j hij => ?_
      have e := h i j hij (d.val i i * 1 / d.val j j)
      rw [← diag_conj_transvection hd' hij] at e
      simp only [map_mul, map_inv, h i j hij, h' i j hij] at e
      have e2 := (comm_lift hl i (tv_pow_char_eq_one hij 1) z).1 (by
        rw [hz, mul_assoc, mul_inv_eq_iff_eq_mul.1 e]; group)
      rw [Units.ext_iff, Units.val_mul, Units.val_mul, transvection_val hij, mul_add, add_mul] at e2
      simpa [Commute, SemiconjBy, eq_comm] using e2
    obtain ⟨c, hc⟩ := this
    have h0 : c ≠ 0 := by
      rintro rfl
      have : Nonempty (Fin m) := ⟨i₀⟩
      exact z.ne_zero (by simp [← hc])
    refine ⟨c⁻¹, inv_ne_zero h0, ?_⟩
    ext a b
    simp [← hc, Matrix.one_apply, Matrix.diagonal_apply, h0]
  · rw [show g = tv t.i t.j t.c from Units.ext (hg.trans (tv_val_eq_transvection t.hij _).symm)]
    exact h _ _ t.hij _
  · rw [show g = .mkOfDetNeZero A hA * .mkOfDetNeZero B hB from Units.ext hg, map_mul, map_mul,
      pA _ rfl, pB _ rfl]

theorem perm_mat (w : Fin m → Fin m) (hw : Function.Injective w) (δ : Fin m → k)
    (h0 : ∀ i, δ i ≠ 0) : ∃ X : GL (Fin m) k, ∀ i j, i ≠ j → ∀ x y : k, x * δ j = δ i * y →
      tv (w i) (w j) x * X = X * tv i j y := by
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective w hw.bijective_of_finite
  refine ⟨.mkOfDetNeZero ((Matrix.diagonal δ).submatrix e.symm id) ?_, fun i j h x y E => ?_⟩
  · rw [Matrix.det_permute, Matrix.det_diagonal]
    exact mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with h | h <;> simp [h])
      (Finset.prod_ne_zero_iff.2 fun i _ => h0 i)
  · ext a b
    obtain ⟨a, rfl⟩ := e.surjective a
    rw [Units.val_mul, Units.val_mul, transvection_val h, transvection_val (hw.ne h), mul_add, add_mul, one_mul,
      mul_one]
    rw [Matrix.add_apply, Matrix.add_apply]
    congr 1
    change (Matrix.single (e i) (e j) x * (Matrix.diagonal δ).submatrix e.symm id :
      Matrix (Fin m) (Fin m) k) _ _ =
      ((Matrix.diagonal δ).submatrix e.symm id * Matrix.single i j y : Matrix (Fin m) (Fin m) k) _ _
    rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b j with rfl | hb
    · simp [E]
    · simp [hb, hb.symm]
    · simp [ha]
    · simp [ha, hb]

end LarsenPink
end
section

open scoped MatrixGroups Matrix

namespace LarsenPink
open Matrix.ProjGenLinGroup
variable {m l : ℕ} {k : Type} [Field k]

theorem aut_main [CharP k l] (hl : l.Prime) (hm : 3 ≤ m) (φ : GL (Fin m) k →* PGL(Fin m, k))
    (hs : Function.Surjective φ) (hne : ∀ i j, i ≠ j → φ (tv i j 1) ≠ 1) (w : Fin m → Fin m)
    (hw : Function.Injective w)
    (H : ∀ i j, i ≠ j → ∀ c, ∃ c', φ (tv i j c) = mk (tv (w i) (w j) c')) :
    ∃ (X : GL (Fin m) k) (σ : k ≃+* k),
      ∀ g h : GL (Fin m) k, h.val = g.val.map σ → φ g = mk (X * h * X⁻¹) := by
  have H' : ∀ i j c, ∃ c', i ≠ j → φ (tv i j c) = mk (tv (w i) (w j) c') := fun i j c => by
    by_cases h : i = j
    · exact ⟨0, fun h' => absurd h h'⟩
    · exact (H i j h c).imp fun _ e _ => e
  choose s hs' using H'
  obtain ⟨σ, δ, h0, e⟩ := cocycle hm s
    (fun i j h x y => mk_tv_injective (hw.ne h) (by
      rw [← hs' _ _ _ h, transvection_add₂ h, transvection_add₂ (hw.ne h), map_mul, map_mul, hs' _ _ _ h, hs' _ _ _ h]))
    (fun i j u h h' h'' x y => mk_tv_injective (hw.ne h'') (by
      have e1 := congrArg φ (transvection_mul_comm_formula h h' h'' x y)
      have e2 := congrArg mk (transvection_mul_comm_formula (hw.ne h) (hw.ne h') (hw.ne h'') (s i j x) (s j u y))
      simp only [map_mul, hs' _ _ _ h, hs' _ _ _ h', hs' _ _ _ h''] at e1 e2
      exact mul_right_cancel (e1.symm.trans e2)))
    (fun i j h e => hne i j h (by rw [hs' _ _ _ h, e, transvection_zero₂ (hw.ne h), map_one]))
  obtain ⟨X, hX⟩ := perm_mat w hw δ h0
  let i : Fin m := ⟨0, by omega⟩
  obtain ⟨j, hj, -⟩ := third hm i i
  have e1 : ∀ i j : Fin m, i ≠ j → ∀ c,
      Matrix.GeneralLinearGroup.map σ (tv i j c) = tv i j (σ c) :=
    fun i j h c => Units.ext (transvection_val_map h σ c).symm
  have key : ∀ g, φ g = mk (X * Matrix.GeneralLinearGroup.map σ g * X⁻¹) := fun g => by
    have := gen_eq hl i ((MulAut.conj (mk X)⁻¹).toMonoidHom.comp φ)
      (mk.comp (Matrix.GeneralLinearGroup.map σ)) (fun i j h c => by
        change (mk X)⁻¹ * φ _ * (mk X)⁻¹⁻¹ = mk (Matrix.GeneralLinearGroup.map σ _)
        rw [inv_inv, hs' _ _ _ h, e1 _ _ h, mul_assoc, ← map_mul, hX i j h _ _ (e i j h c),
          map_mul, inv_mul_cancel_left])
      (fun i j h => by rw [MonoidHom.comp_apply, e1 _ _ h, map_one]) g
    change (mk X)⁻¹ * φ _ * (mk X)⁻¹⁻¹ = mk (Matrix.GeneralLinearGroup.map σ _) at this
    rw [map_mul, map_mul, ← this, map_inv]
    group
  have hσ : Function.Surjective σ := fun y => by
    obtain ⟨g, hg⟩ := hs (mk (X * tv i j y * X⁻¹))
    rw [key] at hg
    simp only [map_mul, mul_left_inj, mul_right_inj] at hg
    obtain ⟨c, hc, hg⟩ := mk_eq_iff.1 hg
    have h1 : (tv i j y).val i i = c * σ (g.val i i) := by rw [hg]; rfl
    have h2 : (tv i j y).val i j = c * σ (g.val i j) := by rw [hg]; rfl
    simp only [transvection_apply₂ hj.symm, hj, hj.symm, and_false, and_self, if_true, if_false, add_zero,
      zero_add] at h1 h2
    exact ⟨(g.val i i)⁻¹ * g.val i j, by
      rw [map_mul, map_inv₀, h2, eq_inv_of_mul_eq_one_left h1.symm]⟩
  refine ⟨X, RingEquiv.ofBijective σ ⟨σ.injective, hσ⟩, fun g h e => ?_⟩
  rw [key, show h = Matrix.GeneralLinearGroup.map σ g from Units.ext e]

theorem torusPreservingAutomorphisms_holds : TorusPreservingAutomorphisms := by
  intro m l k _ _ _ F hm hl h1 h2
  have hne : ∀ i j : Fin m, i ≠ j → ∀ c : k, c ≠ 0 → F (mk (tv i j c)) ≠ 1 := fun i j h c hc e =>
    hc (eq_zero_of_mk_tv_eq_one h ((map_eq_one_iff _ F.injective).1 e))
  have hs : Function.Surjective fun g => F (mk g) := F.surjective.comp mk_surjective
  obtain ⟨w, hw, H | H⟩ := root_perm hl hm (F := F) ⟨h1, h2⟩
  · obtain ⟨X, σ, e⟩ := aut_main hl hm (F.toMonoidHom.comp mk) hs
      (fun i j h => hne i j h 1 one_ne_zero) w hw H
    exact ⟨X, σ, Or.inl e⟩
  · obtain ⟨X, σ, e⟩ := aut_main hl hm ((F.toMonoidHom.comp mk).comp inverseTranspose₅)
      (hs.comp fun g => ⟨inverseTranspose₅ g, inverseTranspose_inverseTranspose g⟩)
      (fun i j h => by
        rw [MonoidHom.comp_apply, inverseTranspose_transvection h]
        exact hne j i h.symm _ (by simp)) w hw
      (fun i j h c => by
        rw [MonoidHom.comp_apply, inverseTranspose_transvection h]
        exact H j i h.symm _)
    refine ⟨X, σ, Or.inr fun g h hh => ?_⟩
    have := e (inverseTranspose₅ g) h hh
    rwa [MonoidHom.comp_apply, inverseTranspose_inverseTranspose] at this

end LarsenPink
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink

noncomputable def J (h : LarsenPinkRecognition) (m : ℕ) : ℕ :=
  open Classical in if hm : m.Prime ∧ m ≠ 2 then
    (groupMain h (frobCl torusPreservingAutomorphisms_holds lang) (fin7 der) hm.1 hm.2).choose else 0

theorem prop92_loc (h : LarsenPinkRecognition) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2) (W : World m) (C : W.GaloisRepCompatibility)
    (he : World.Stable W.eta) (h1 : TameRatio m W.cris W.eta) (hp : PotCrystallineBecomesCrystalline W) :
    TensorProductLifting.ResidualImageStructure W (J h m) := by
  rw [J, dif_pos ⟨hm, h2⟩]
  exact prop92_of (groupMain h (frobCl torusPreservingAutomorphisms_holds lang) (fin7 der) hm h2).choose_spec
    (galPart tameStruct) hm h2 W C he h1 hp

end LarsenPink
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace LarsenPink

theorem tameRatio (hE : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.EmertonGeeBreuilKisinModules p) (m : ℕ) :
    TameRatio m (PadicHodge.cris m) (PadicHodge.eta m) :=
  transport m fun p _ => TameInertiaTriangularForm.locRatio (hE p) PadicHodge.fl1

theorem prop92 (h : LarsenPinkRecognition) (hE : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.EmertonGeeBreuilKisinModules p) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2)
    (W : World m) (C : W.GaloisRepCompatibility) (he : World.Stable W.eta) (e1 : W.cris = PadicHodge.cris m)
    (e2 : W.eta = PadicHodge.eta m) (e3 : W.pct = PadicHodge.pct m) : TensorProductLifting.ResidualImageStructure W (J h m) :=
  prop92_loc h hm h2 W C he (by rw [e1, e2]; exact tameRatio hE m) (potCrystallineOfPeriodRings_holds m W e1 e3)

theorem prop92' (h : LarsenPinkRecognition) (hE : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.EmertonGeeBreuilKisinModules p) {m : ℕ} (hm : m.Prime) (h2 : m ≠ 2)
    (W : World m) (P : MaassForm.ExplicitHypotheses.CitedGaloisHypotheses W) (e1 : W.cris = PadicHodge.cris m) (e2 : W.eta = PadicHodge.eta m)
    (e3 : W.pct = PadicHodge.pct m) : TensorProductLifting.ResidualImageStructure W (J h m) :=
  prop92 h hE hm h2 W P.compat P.loc.stable_eta e1 e2 e3

end LarsenPink
end
