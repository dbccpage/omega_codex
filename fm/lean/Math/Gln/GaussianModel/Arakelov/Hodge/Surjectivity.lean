import Gln.GaussianModel.Arakelov.Hodge.Naturality

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] {C : Currents γ} (s : Classes C)
  {U V W : Obj} [U.HasMovingFactors] [V.HasMovingFactors] [W.HasMovingFactors]

variable (C) in
def Currents.Splits (x : (super γ).H V) (y : (super γ).H W) (j : ℤ) : Prop :=
  ∃ B : Form (V ⊗ W).S →ₗ[ℂ] ℂ, Simple (S := V.S) (T := W.S) j B ∧ ∀ δ ∈ cycles _ 0, B δ = (H.pull (snd ..) y * H.pull (fst ..) x * C.cls _ δ).chi

theorem splits_even {x : (super γ).H V} {y : (super γ).H W} (p : x.par = x) (q : y.par = y) : C.Splits x y 0 := by
  let u : Fin 2 → ℂ := ![1, .I]
  have parts {V : Obj} {x : (super γ).H V} (p : x.par = x) : ∃ a : Fin 2 → _, x = ∑ i, u i • toH γ (a i) := let ⟨a, b, e⟩ := exists_parts p; ⟨![a, b], by simpa [u]⟩
  obtain ⟨x, rfl⟩ := parts p
  obtain ⟨y, rfl⟩ := parts q
  obtain ⟨B, has, swap⟩ := C.swap V W
  clear_value u
  have val (a) : (∑ i, ∑ j, (u i * u j) • B (x i) (y j)) a = ∑ i, ∑ j, (u i * u j) • B (x i) (y j) a := by simp
  refine ⟨∑ i, ∑ j, (u i * u j) • B (x i) (y j), ⟨⟨fun a h => ?_, show ∑ i, ∑ j, (u i * u j) • B (x i) (y j) ∈ bounded (V ⊗ W).S from sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (C.current (has (x i) (y j))).2⟩,
    fun m n a h k => ?_, fun m a h a' h' b k b' k' => ?_⟩, fun δ h => ?_⟩
  · exact (val a).trans (by simp [show ∀ x y, B x y a = 0 from fun x y => (C.current (has x y)).1 a h])
  · exact (val a).trans (by simp [show ∀ x y, B x y a = 0 from fun x y => C.neutral (has x y) m n a h k])
  · erw [val, val, val, val]
    simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, swap m a h a' h' b k b' k', add_zero]; module
  · rw [val]; simp only [Fin.sum_univ_two, C.value (V := V ⊗ W) (has _ _) h, toH_box (V := V) (W := W), map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module

def shuffle (V W U U' : Obj) : Arrow ((V ⊗ U) ⊗ W ⊗ U') ((V ⊗ W) ⊗ U ⊗ U') :=
  .lift (.lift (.comp (.fst ..) (.fst ..)) (.comp (.snd ..) (.fst ..))) (.lift (.comp (.fst ..) (.snd ..)) (.comp (.snd ..) (.snd ..)))

theorem shuffle_inv (V W U U' : Obj) : (shuffle V W U U').hom ≫ (shuffle ..).hom = 𝟙 _ := by apply hom_ext <;> apply hom_ext <;> simp [shuffle]

theorem cls_shuffle (V W U U' : Obj) [V.HasMovingFactors] [W.HasMovingFactors] [U.HasMovingFactors] [U'.HasMovingFactors] {b} : b ∈ cycles _ 0 → C.cls _ ((shuffle V W U U').pull b) = H.pull (shuffle V W U U').hom (C.cls _ b) :=
  have : IsIso (shuffle V W U U').hom := ⟨_, shuffle_inv .., shuffle_inv ..⟩
  C.cls_block (shuffle V W U U') (by simp only [Obj.dim_tensor]; omega)
    ((((isBlock_fst ..).comp (isBlock_fst ..)).lift ((isBlock_snd ..).comp (isBlock_fst ..))).lift (((isBlock_fst ..).comp (isBlock_snd ..)).lift ((isBlock_snd ..).comp (isBlock_snd ..))))
    (by convert! (Equiv.sumSumSumComm V.S.ι W.S.ι U.S.ι U'.S.ι).bijective; ext ((_ | _) | _ | _) <;> rfl)

theorem shuffle_times {b c m n} (h : b ∈ cycles U.S m) (k : c ∈ charge W.S n) (a d) :
    (shuffle V W U U).pull (times (times a c) (times b d)) = (-1 : ℂ) ^ (n * m) • times (times a b) (times c d) := by
  simp only [Arrow.times_eq, map_mul, shuffle, Arrow.pull_fst, Arrow.pull_snd]
  simp only [← Arrow.pull_comp, mul_assoc]
  rw [← mul_assoc (Arrow.pull _ c), charge_comm (a := Arrow.pull _ c) (IsMap.pull_charge _ k) (Arrow.pull_cycles _ h).2, smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem shuffle_chi {x : (super γ).H V} {y : (super γ).H W} {e e' : (super γ).H U} (q : y.par = -y) (r : e.par = -e) (a b) :
    (H.pull (snd ..) (-(H.pull (snd ..) e' * H.pull (fst ..) y)) * H.pull (fst ..) (H.pull (snd ..) e * H.pull (fst ..) x) * H.pull (shuffle V W U U).hom (cross a b)).chi =
      (H.pull (snd ..) y * H.pull (fst ..) x * a).chi * (H.pull (snd ..) e' * H.pull (fst ..) e * b).chi := by
  rw [← chi_nest, ← chi_iso ⟨_, _, shuffle_inv V W U U, shuffle_inv ..⟩ (by simp only [Obj.dim_tensor]; omega), map_mul (H.pull (Iso.hom _))]
  congr 2
  simp [shuffle, mul_assoc]
  rw [← mul_assoc (H.pull _ y), par_comm (m := 1) (n := 1) (x := H.pull _ e) (y := H.pull _ y) (by simp [r]) (by simp [q])]; simp [mul_assoc]

theorem IsCurrent.cap {S T : Blocks} {B} {f : AmbientAffineSpace T → AmbientAffineSpace S} {g} (h : IsCurrent B) (m : IsMap id f) (c : g ∈ Hodge.closed T) : IsCurrent (B ∘ₗ .mulRight ℂ g ∘ₗ m.pull.toLinearMap) :=
  ⟨fun _ e => h.1 _ (exact_mul (m.pull_exact e) c), fun a b => (h.2 _ (mul_mem (m.pull_basic b) (closed_basic c))).imp fun _ H f t l => by
    simpa [m.pull_res, mul_assoc] using H _ (m.smooth_comp t) fun x k => l _ (m.maps x k).1⟩

set_option maxHeartbeats 800000 in
theorem splits_odd {g g'} (h : g ∈ cycles U.S 1) (k : g' ∈ cycles U.S (-1)) (n : s.cls 1 U g ≠ 0) (n' : s.cls (-1) U g' ≠ 0)
    {x : (super γ).H V} {y : (super γ).H W} (p : x.par = -x) (q : y.par = -y) : C.Splits x y 1 := by
  have dual {z : (super γ).H U} (p : z.par = -z) (n : z ≠ 0) : ∃ e, H.par e = -e ∧ (e * z).chi = 1 := by
    contrapose! n
    exact H.eq_zero fun b => par_induction b (by simp +contextual [add_mul]) (fun b e => chi_odd (by simp [e, p])) fun b e =>
      by_contra fun c => n ((b * z).chi⁻¹ • b) (by simp [e]) (by simp [c])
  obtain ⟨e, r, one⟩ := dual (by simpa using s.par (m := 1)) n
  obtain ⟨e', r', one'⟩ := dual (by simpa using s.par (m := -1)) n'
  obtain ⟨B, simple, val⟩ := splits_even (C := C) (x := H.pull (snd ..) e * H.pull (fst ..) x) (y := -(H.pull (snd ..) e' * H.pull (fst ..) y)) (by simp [r, p]) (by simp [r', q])
  have c : times g g' ∈ cycles _ 0 := recast (times_cycles h k)
  obtain ⟨B', cur, eq⟩ : ∃ B' : Form (V ⊗ W).S →ₗ[ℂ] ℂ, IsCurrent B' ∧ ∀ δ, B' δ = B ((shuffle V W U U).pull (times δ (times g g'))) :=
    ⟨_, simple.1.cap ((shuffle V W U U).comp (.fst ..)).isMap (((shuffle V W U U).comp (.snd ..)).pull_cycles c).1, fun δ => by
      rw [Arrow.times_eq δ, map_mul, ← Arrow.pull_comp, ← Arrow.pull_comp]; rfl⟩
  refine ⟨B', ⟨cur, fun m n a b p => (eq a).trans (simple.2 (m + 0) (by simpa) _ ((shuffle V W U U).isMap.pull_basic (box_basic b (closed_basic c.1)))
    ((shuffle V W U U).isMap.pull_charge (box_charge p c.2))), fun m a ha a' ha' b hb b' hb' => ?_⟩, fun δ d => ?_⟩
  · have e (a) {b} (k : b ∈ charge W.S (-m)) : B' (box a b) = (-1) ^ (-m * 1) * B (times (times a g) (times b g')) :=
      (eq (times a b)).trans (by rw [shuffle_times h k, map_smul]; rfl)
    have l {S a m n g} (h : a ∈ (basic S).toSubmodule ⊓ charge S m) (k : g ∈ cycles U.S n) : box a g ∈ (basic _).toSubmodule ⊓ charge _ (m + n) :=
      ⟨box_basic h.1 (closed_basic k.1), box_charge h.2 k.2⟩
    have : B (times (times a g) (times b g')) * B (times (times a' g) (times b' g')) = _ * (B (times (times a g) (times b' g')) * B (times (times a' g) (times b g'))) :=
      simple.3 _ _ (l ha h) _ (l ha' h) _ (neg_add m 1 ▸ l hb k) _ (neg_add m 1 ▸ l hb' k)
    refine (congrArg₂ (· * ·) (e a hb.2) (e a' hb'.2)).trans (.trans ?_ (congrArg₂ (fun x y => _ * (x * y)) (e a hb'.2) (e a' hb.2)).symm)
    rw [mul_mul_mul_comm, this, add_zero]; ring
  have m : times δ (times g g') ∈ cycles _ 0 := recast (times_cycles d c)
  rw [eq, val _ (Arrow.pull_cycles _ m), cls_shuffle V W U U m, C.cls_times d c, shuffle_chi q r, ← s.zero c, ← add_neg_cancel 1, s.times h k, chi_nest, one, one']
  simp

variable (C V) in
def Currents.Diagonal : Prop := ∃ δ ∈ cycles _ 0, ∀ y, (y * C.cls (V ⊗ V) δ).chi = (H.pull (lift (𝟙 _) (𝟙 _)) y).chi

theorem Classes.onto (h : C.Diagonal V) : Submodule.span ℂ {s.cls (p - q) V a | (a) (p : ℕ) (q : ℕ) (_ : a ∈ closed _ ∧ a ∈ type _ p q)} = ⊤ := by
  obtain ⟨U, g, c, t, n, n'⟩ := s.exists_odd
  obtain ⟨δ, d, diag⟩ := h
  suffices ∀ x : (super γ).H V, (∀ m, ∀ a ∈ cycles _ m, (x * s.cls m V a).chi = 0) → x = 0 from top_unique fun y _ =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ z => (exists_dual γ V).elim fun D e => by
      have e (y) : ((D φ).par * y).chi = φ y := by rw [← chi_par, map_mul H.par, H.par_par, ← H.chi_swap, e]
      rw [← e, this (D φ).par fun m a c => (e _).trans (cycles_induction c (by simp) (by simp +contextual) fun p q e a c t =>
        (Submodule.mem_dualAnnihilator _).1 z _ (Submodule.subset_span ⟨a, p, q, ⟨c, t⟩, e ▸ rfl⟩)), zero_mul, map_zero]
  have key {x y j} (z : ∀ m, ∀ a ∈ cycles _ m, (x * s.cls m V a).chi = 0) (h : C.Splits x y j) : (y * x).chi = 0 := by
    obtain ⟨B, simple, val⟩ := h
    simpa [diag] using (val δ d).symm.trans <| simple.kills (fun m a c b c' p q => (val (Hodge.times a b) (add_neg_cancel m ▸ times_cycles ⟨c, p⟩ ⟨c', q⟩)).trans (by
      rw [← s.zero (add_neg_cancel m ▸ times_cycles ⟨c, p⟩ ⟨c', q⟩), ← add_neg_cancel m, s.times ⟨c, p⟩ ⟨c', q⟩, chi_nest, z m a ⟨c, p⟩, zero_mul])) d.1 d.2
  intro x z
  have all (u : ℂ) (m a) (h : a ∈ cycles _ m) : ((x + u • x.par) * s.cls m V a).chi = 0 := by
    simp [add_mul, z m a h, ← chi_par (x := x.par * _), s.par]
  have even {x : (super γ).H V} (z : ∀ m, ∀ a ∈ cycles _ m, (x * s.cls m V a).chi = 0) (p : x.par = x) : x = 0 := H.eq_zero fun y =>
    par_induction y (fun _ _ a b => by rw [add_mul, map_add, a, b, add_zero]) (fun y q => key z (splits_even p q)) fun y q => chi_odd (by rw [map_mul, p, q, neg_mul])
  have odd {x : (super γ).H V} (z : ∀ m, ∀ a ∈ cycles _ m, (x * s.cls m V a).chi = 0) (p : x.par = -x) : x = 0 := H.eq_zero fun y =>
    par_induction y (fun _ _ a b => by rw [add_mul, map_add, a, b, add_zero]) (fun y q => chi_odd (by rw [map_mul, p, q, mul_neg]))
      fun y q => key z (splits_odd s (U := obj U) (recast (mem_cycles c t)) (recast (bar_cycles (mem_cycles c t))) n n' p q)
  specialize even (all 1) (by rw [one_smul, map_add, H.par_par, add_comm])
  specialize odd (all (-1)) (by rw [map_add, map_smul, H.par_par]; module)
  linear_combination (norm := module) (2⁻¹ : ℂ) • (even + odd)

end Arakelov.Hodge
