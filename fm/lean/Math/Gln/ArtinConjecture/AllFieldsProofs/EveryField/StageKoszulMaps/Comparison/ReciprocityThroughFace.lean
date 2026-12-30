import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FaceComparison
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StageKoszulMapReduction
open Topology Filter _root_.ArtinAllFields.Cx ArtinAllFields.EF.Sh
variable {p n n' : ℕ} [Fact p.Prime] {K R W W' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] {X : Side p K} {S : Set (Pl K)}

namespace BridgeStep

variable (S n') in
def lv (x : GA K n) : GA K (n + n') := part S (Face.levi ((x, 1) : Face.LeviGroup n n' (Af K)))

variable (X S n' R) in
def sl (z : GA K (n + n')) (f : GA K (n + n') → W) (x : GA K n) : W :=
  if part Sᶜ x ∈ cong p K n then Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) • f (z * lv n' S x) else 0

theorem faceAuxHom_mul (x y : GA K n) : lv n' S (x * y) = lv n' S x * lv n' S y := by
  have e : ((x * y, 1) : Face.LeviGroup n n' (Af K)) = (x, 1) * (y, 1) := by simp
  simp only [lv, e, _root_.map_mul]

theorem lv_part_eq (x : GA K n) : lv n' S (part S x) = lv n' S x := by
  simp only [lv, Face.part_levi, part_part, Set.inter_self, _root_.map_one]

theorem faceAuxHom_one : lv n' S (1 : GA K n) = 1 := by simp [lv, Prod.mk_one_one]

theorem cellWt_mul (x y : GA K n) : Face.cellWt R X S false ((x * y, 1) : Face.LeviGroup n n' (Af K)) =
    Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) * Face.cellWt R X S false ((y, 1) : Face.LeviGroup n n' (Af K)) := by
  rw [← _root_.map_mul]; simp

theorem cellWt_part (h : IsLev p S) (x : GA K n) :
    Face.cellWt R X S false ((part S x, 1) : Face.LeviGroup n n' (Af K)) = Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) := by
  have ep (y : (Af K)ˣ) : eps p X.P R (part S y) = eps p X.P R y := by
    simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans h.wild)]
  simp only [Face.cellWt_apply, Bool.false_eq_true, if_false, Lc.cls_part, _root_.map_one, one_pow]
  have e : (1 : (Af K)ˣ) / part S (X.cls x) ^ n' = part S (1 / X.cls x ^ n') := by
    rw [_root_.map_div, _root_.map_pow, _root_.map_one]
  rw [e, ep]


theorem levi_split (x : GA K n) (y : GA K n') :
    Face.levi ((x, y) : Face.LeviGroup n n' (Af K)) = Face.levi ((1, y) : Face.LeviGroup n n' (Af K)) * Face.levi ((x, 1) : Face.LeviGroup n n' (Af K)) := by
  rw [← _root_.map_mul]; simp

theorem cellWt_eq_mul (x : GA K n) (y : GA K n') :
    Face.cellWt R X S false ((x, y) : Face.LeviGroup n n' (Af K)) =
      Face.cellWt R X S false ((1, y) : Face.LeviGroup n n' (Af K)) * Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) := by
  rw [← _root_.map_mul]; simp

theorem keeps_faceAuxHom (h : IsLev p S) (x : GA K n) : Face.Keeps X S (lv n' S x) := by
  unfold lv
  exact Face.keeps h fun v hv => by simp [hv]

variable {π : Submodule R (GA K (n + n') → W)} {π' : Submodule R (GA K (n + n') → W')}
  {π₁ : Submodule R (GA K n → W)} {π₁' : Submodule R (GA K n → W')} {δ₂ : Fin n' → (Af K)ˣ →* Rˣ}

theorem sl_mem (h : Face.IsStep X S π (Face.pair π₁ (X.principalSeriesAt W S δ₂))) {f : GA K (n + n') → W}
    (hf : f ∈ coef S (cong p K _) π) (z : GA K (n + n')) : sl n' R X S z f ∈ coef S (cong p K n) π₁ := by
  rw [h.eq] at hf
  obtain ⟨i, u, sm, C, c, zc⟩ := hf
  have e0 (x a : GA K n) : part Sᶜ (x * part S a) = part Sᶜ x := by
    rw [_root_.map_mul, part_part, Set.compl_inter_self, Lc.part_empty, mul_one]
  refine ⟨fun x => ?_, fun v hv a => ?_, ?_, (cong p K n : Set (GA K n)), Lc.isCompact_cong, fun a ha => if_neg ha⟩
  · by_cases hx : part Sᶜ x ∈ cong p K n
    · have m := ((i (z * lv n' S x) 1).2).1 1
      have key : (fun a => sl n' R X S z f (x * part S a)) = Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) •
          (fun a => Face.cellWt R X S false ((a, 1) : Face.LeviGroup n n' (Af K)) • f (z * lv n' S x * lv n' S a)) := by
        funext a
        simp only [sl, e0, if_pos hx, Pi.smul_apply, cellWt_mul, cellWt_part h.lev, faceAuxHom_mul, lv_part_eq, mul_smul, mul_assoc]
      rw [key]
      refine π₁.smul_mem _ ?_
      simpa [lv, part_part, mul_assoc] using m
    · convert π₁.zero_mem using 1
      funext a
      simp [sl, e0, hx]
  · have pv : part Sᶜ v ∈ cong p K n := Lc.part_mem_cong Sᶜ hv
    have e1 : part S (part Sᶜ v) = 1 := by rw [part_part, Set.inter_compl_self, Lc.part_empty]
    have c1 : Face.cellWt R X S false ((part Sᶜ v, 1) : Face.LeviGroup n n' (Af K)) = 1 := by
      rw [← cellWt_part h.lev, e1]; simp [Prod.mk_one_one]
    have l1 : lv n' S (part Sᶜ v) = 1 := by rw [← lv_part_eq, e1, faceAuxHom_one]
    simp only [sl, _root_.map_mul, part_part, Set.inter_self, cellWt_mul, c1, mul_one, faceAuxHom_mul, l1]
    by_cases ha : part Sᶜ a ∈ cong p K n
    · rw [if_pos (mul_mem ha pv), if_pos ha]
    · rw [if_neg (fun m => ha (by simpa using mul_mem m (inv_mem pv))), if_neg ha]
  · have t : Tendsto (fun x : GA K n => z * lv n' S x * z⁻¹) (𝓝 1) (𝓝 1) := by
      have : Continuous (fun x : GA K n => z * lv n' S x * z⁻¹) := by
        unfold lv
        exact (continuous_const.mul ((Lc.continuous_part S).comp
          ((Face.continuous_levi (n := n) (n' := n') (B := Af K)).comp (Continuous.prodMk_left (1 : GA K n'))))).mul continuous_const
      exact this.tendsto' 1 1 (by
        show z * lv n' S (1 : GA K n) * z⁻¹ = 1
        rw [faceAuxHom_one, mul_one, mul_inv_cancel])
    have l : IsLocallyConstant (fun x : GA K n => Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K))) := by
      have l0 := ((eps_smooth X.P h.nil).comp_continuous
        (f := fun x : GA K n => X.cls (1 : GA K n') ^ n / X.cls x ^ n') (by fun_prop)).comp (Units.val : Rˣ → R)
      convert l0 using 1
      funext x
      simp [Face.cellWt_apply]
    have o : ∀ᶠ x in 𝓝 (1 : GA K n), part Sᶜ x ∈ cong p K n :=
      ((Lc.continuous_part Sᶜ).tendsto' 1 1 (_root_.map_one _)).eventually
        (Lc.isOpen_cong.mem_nhds (one_mem (cong p K n)))
    filter_upwards [t.eventually sm, l.eventually_eq 1, o] with x e e' ox a
    have c1 : Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) = 1 := by simpa [Prod.mk_one_one] using e'
    have hz : f (z * lv n' S x * lv n' S a) = f (z * lv n' S a) := by
      simpa [mul_assoc] using e (z * lv n' S a)
    simp only [sl, _root_.map_mul, cellWt_mul, c1, one_mul, faceAuxHom_mul, ← mul_assoc, hz]
    by_cases ha : part Sᶜ a ∈ cong p K n
    · rw [if_pos (mul_mem ox ha), if_pos ha]
    · rw [if_neg (fun m => ha (by simpa using mul_mem (inv_mem ox) m)), if_neg ha]

omit [Algebra ℤ_[p] R] in
theorem uniq {w : W →ₗ[R] W'} (s₁ : ExactFreeChains.Same X S S ∅ π₁ π₁' w) {f₁ : GA K n → W} (hf : f₁ ∈ coef S (cong p K n) π₁)
    (h0 : w ∘ f₁ = 0) : f₁ = 0 := by
  have hI (a : GA K n) : a ∈ X.alive (N := n) ∅ [.plain 1] := by
    rw [Face.survivingSet_empty]
    intro F hF
    simpa using hF _ (List.mem_singleton_self _)
  funext a
  exact s₁.inj [.plain 1] f₁ hf (fun a _ => congrFun h0 a) a (hI a)

theorem sl_one (z : GA K (n + n')) (f : GA K (n + n') → W) : sl n' R X S z f 1 = f z := by
  simp [sl, faceAuxHom_one, Prod.mk_one_one]

theorem sl_shift (h : IsLev p S) (z : GA K (n + n')) (f : GA K (n + n') → W) (x y : GA K n) :
    sl n' R X S z f (part S x * y) = Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) • sl n' R X S (z * lv n' S x) f y := by
  have e1 : part Sᶜ (part S x * y) = part Sᶜ y := by
    rw [_root_.map_mul, part_part, Set.compl_inter_self, Lc.part_empty, one_mul]
  simp only [sl, e1]
  split_ifs
  · rw [cellWt_mul, cellWt_part h, faceAuxHom_mul, lv_part_eq, mul_smul, mul_assoc]
  · simp


theorem surj_step (h : Face.IsStep X S π (Face.pair π₁ (X.principalSeriesAt W S δ₂))) (h' : Face.IsStep X S π' (Face.pair π₁' (X.principalSeriesAt W' S δ₂)))
    {w : W →ₗ[R] W'} (s₁ : ExactFreeChains.Same X S S ∅ π₁ π₁' w) {g : GA K (n + n') → W'} (hg : g ∈ coef S (cong p K _) π') :
    ∃ f ∈ coef S (cong p K _) π, w ∘ f = g := by
  have hg0 := hg
  rw [h'.eq] at hg
  obtain ⟨ig, ug, smg, Cg, cg, zg⟩ := hg
  have gi := Face.ind_iff.1 ig
  let Φ : (GA K n → W') → (GA K n → W) := fun G => if hG : G ∈ coef S (cong p K n) π₁' then (s₁.surj G hG).choose else 0
  have Φm (G) (hG : G ∈ coef S (cong p K n) π₁') : Φ G ∈ coef S (cong p K n) π₁ ∧ w ∘ Φ G = G := by
    simp only [Φ, dif_pos hG]; exact (s₁.surj G hG).choose_spec
  have Φu {G} (hG : G ∈ coef S (cong p K n) π₁') {F} (hF : F ∈ coef S (cong p K n) π₁) (e : w ∘ F = G) : Φ G = F := by
    have U := uniq s₁ ((coef S (cong p K n) π₁).sub_mem (Φm G hG).1 hF) (by
      funext b; have := congrFun (Φm G hG).2 b; have e' := congrFun e b
      simp only [Function.comp_apply, Pi.sub_apply, LinearMap.map_sub, Pi.zero_apply] at this e' ⊢; rw [this, e', sub_self])
    exact sub_eq_zero.1 U
  have sm' (z : GA K (n + n')) : sl n' R X S z g ∈ coef S (cong p K n) π₁' := sl_mem h' hg0 z
  have key (z : GA K (n + n')) (x : GA K n) : Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K)) • Φ (sl n' R X S (z * lv n' S x) g) 1 =
      Φ (sl n' R X S z g) (part S x) := by
    have A := BorelIwasawa.coef_left (Φm _ (sm' z)).1 (part S x)
    have B := (coef S (cong p K n) π₁).smul_mem (Face.cellWt R X S false ((x, 1) : Face.LeviGroup n n' (Af K))) (Φm _ (sm' (z * lv n' S x))).1
    have U := uniq s₁ ((coef S (cong p K n) π₁).sub_mem B A) (by
      funext b
      have e1 := congrFun (Φm _ (sm' (z * lv n' S x))).2 b
      have e2 := congrFun (Φm _ (sm' z)).2 (part S x * b)
      simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, LinearMap.map_sub, LinearMap.map_smul, Pi.zero_apply] at e1 e2 ⊢
      rw [e1, e2, sl_shift h.lev, sub_self])
    have := congrFun U 1
    simpa [sub_eq_zero] using this
  have zero : Φ 0 = 0 := Φu (coef S (cong p K n) π₁').zero_mem (coef S (cong p K n) π₁).zero_mem (by funext; simp)
  have smul (c : R) (G) (hG : G ∈ coef S (cong p K n) π₁') : Φ (c • G) = c • Φ G :=
    Φu ((coef S (cong p K n) π₁').smul_mem c hG) ((coef S (cong p K n) π₁).smul_mem c (Φm G hG).1) (by
      funext b; have := congrFun (Φm G hG).2 b
      simp only [Function.comp_apply, Pi.smul_apply, LinearMap.map_smul] at this ⊢; rw [this])
  refine ⟨fun z => Φ (sl n' R X S z g) 1, ?_, funext fun z => ?_⟩
  swap
  · have := congrFun (Φm _ (sm' z)).2 1
    simp only [Function.comp_apply] at this ⊢
    rw [this, sl_one]
  rw [h.eq]
  have pc (x : GA K n) : part Sᶜ (lv n' S x) = 1 := by
    rw [lv, part_part, Set.compl_inter_self, Lc.part_empty]
  refine ⟨(Face.ind_iff (f := fun z => Φ (sl n' R X S z g) 1)).2 ?_, fun v hv a => ?_, ?_, Cg, cg, fun a ha => ?_⟩
  · intro a
    refine ⟨fun w' => ?_, fun y => ?_, fun x => ?_⟩
    ·
      have hs : sl n' R X S (a * part S (Face.rad true w')) g = sl n' R X S a g := funext fun x => by
        have L := Face.levi_rad (b := true) ((x, 1) : Face.LeviGroup n n' (Af K))⁻¹ w'
        rw [_root_.map_inv] at L
        obtain ⟨w'', e⟩ : ∃ w'', Face.rad true w' * Face.levi ((x, 1) : Face.LeviGroup n n' (Af K)) =
            Face.levi ((x, 1) : Face.LeviGroup n n' (Af K)) * Face.rad true w'' :=
          ⟨_, inv_mul_eq_iff_eq_mul.1 (by rw [← mul_assoc, L, mul_assoc, inv_mul_cancel, mul_one])⟩
        simp only [sl]
        rw [mul_assoc, lv, ← _root_.map_mul (part S), e, _root_.map_mul (part S), ← mul_assoc, (gi _).1 w'']
      show Φ (sl n' R X S (a * part S (Face.rad true w')) g) 1 = Φ (sl n' R X S a g) 1
      rw [hs]
    ·
      have m := (Φm _ (sm' (a * part S (Face.levi ((1, y) : Face.LeviGroup n n' (Af K)))))).1.1 1
      convert π₁.smul_mem (Face.cellWt R X S false ((1, y) : Face.LeviGroup n n' (Af K))) m using 1
      funext x
      simp only [Pi.smul_apply, one_mul]
      rw [← key (a * part S (Face.levi ((1, y) : Face.LeviGroup n n' (Af K)))) x, cellWt_eq_mul x y, levi_split x y, _root_.map_mul (part S),
        ← mul_assoc, mul_smul, lv]
    ·
      intro b t ht y
      have P : Face.cellWt R X S false ((1, part S b) : Face.LeviGroup n n' (Af K)) •
          sl n' R X S (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K))) * part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K)))) g =
          (X.wt S δ₂ t : R) • sl n' R X S (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K)))) g := by
        funext x'
        simp only [sl, Pi.smul_apply]
        split_ifs
        · have c : part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K))) * lv n' S x' =
              lv n' S x' * part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K))) := by
            simp only [lv, ← _root_.map_mul, Prod.mk_mul_mk, one_mul, mul_one]
          have F := (gi (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K))) * lv n' S x')).2.2 1 b t ht 1
          simp only [one_mul, Prod.mk_one_one, _root_.map_one, mul_one, one_smul] at F
          have c' : a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K))) * part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K))) * lv n' S x' =
              a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K))) * lv n' S x' * part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K))) := by
            simp only [mul_assoc, c]
          rw [c', smul_comm (Face.cellWt R X S false ((1, part S b) : Face.LeviGroup n n' (Af K))), F]
          exact smul_comm _ _ _
        · simp
      have Q : Face.cellWt R X S false ((1, part S b) : Face.LeviGroup n n' (Af K)) •
          Φ (sl n' R X S (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K))) * part S (Face.levi ((1, part S b) : Face.LeviGroup n n' (Af K)))) g) 1 =
          (X.wt S δ₂ t : R) • Φ (sl n' R X S (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K)))) g) 1 := by
        have := congrFun ((smul _ _ (sm' _)).symm.trans ((congrArg Φ P).trans (smul _ _ (sm' _)))) 1
        simpa using this
      have e1 : ((x, y * part S b) : Face.LeviGroup n n' (Af K)) = (x, y) * (1, part S b) := by simp
      show Face.cellWt R X S false ((x, y * part S b) : Face.LeviGroup n n' (Af K)) •
          Φ (sl n' R X S (a * part S (Face.levi ((x, y * part S b) : Face.LeviGroup n n' (Af K)))) g) 1 =
        (X.wt S δ₂ t : R) • (Face.cellWt R X S false ((x, y) : Face.LeviGroup n n' (Af K)) •
          Φ (sl n' R X S (a * part S (Face.levi ((x, y) : Face.LeviGroup n n' (Af K)))) g) 1)
      rw [e1, _root_.map_mul (Face.cellWt R X S false), _root_.map_mul (Face.levi), _root_.map_mul (part S), ← mul_assoc, mul_smul, Q]
      exact smul_comm _ _ _
  · have hs : sl n' R X S (a * part Sᶜ v) g = sl n' R X S a g := funext fun x => by
      simp only [sl]
      rw [mul_assoc, show part Sᶜ v * lv n' S x = lv n' S x * part Sᶜ v from
        (ArtinAllFields.Cx.part_commute Sᶜ S disjoint_compl_left v (Face.levi ((x, 1) : Face.LeviGroup n n' (Af K)))).eq, ← mul_assoc, ug v hv]
    show Φ (sl n' R X S (a * part Sᶜ v) g) 1 = Φ (sl n' R X S a g) 1
    rw [hs]
  · filter_upwards [smg] with x' e a
    have hs : sl n' R X S (x' * a) g = sl n' R X S a g := funext fun x => by simp only [sl, mul_assoc, e]
    show Φ (sl n' R X S (x' * a) g) 1 = Φ (sl n' R X S a g) 1
    rw [hs]
  · have hs : sl n' R X S a g = 0 := funext fun x => by
      simp only [sl, Pi.zero_apply]
      split_ifs
      · rw [zg _ (by rwa [_root_.map_mul, pc, mul_one]), smul_zero]
      · rfl
    show Φ (sl n' R X S a g) 1 = 0
    rw [hs, zero]; rfl

end BridgeStep

open BridgeStep in
theorem same_step {π : Submodule R (GA K (n + n') → W)} {π' : Submodule R (GA K (n + n') → W')}
    {π₁ : Submodule R (GA K n → W)} {π₁' : Submodule R (GA K n → W')} {δ₂ : Fin n' → (Af K)ˣ →* Rˣ}
    (h : Face.IsStep X S π (Face.pair π₁ (X.principalSeriesAt W S δ₂))) (h' : Face.IsStep X S π' (Face.pair π₁' (X.principalSeriesAt W' S δ₂)))
    {w : W →ₗ[R] W'} (s₁ : ExactFreeChains.Same X S S ∅ π₁ π₁' w) (E : Set Bool) :
    ExactFreeChains.Same X S S (X.allow S (Face.types n n' E)) π π' w := by
  refine ⟨fun f hf => ?_, fun s f hf z a ha => ?_, fun g hg => ?_⟩
  · have hf0 := hf
    rw [h.eq] at hf
    obtain ⟨i, u, sm, C, c, zc⟩ := hf
    have fi := Face.ind_iff.1 i
    rw [h'.eq]
    obtain ⟨u', sm', C', c', zc'⟩ := ExactFreeChains.Rest.comp (p := p) (S := S) ⟨u, sm, C, c, zc⟩ w
    refine ⟨Face.ind_iff.2 fun a => ⟨fun w' => congrArg w ((fi a).1 w'), fun y => ?_, fun x => ?_⟩, u', sm', C', c', zc'⟩
    · have m := (s₁.sub _ (sl_mem h hf0 (a * part S (Face.levi ((1, y) : Face.LeviGroup n n' (Af K)))))).1 1
      convert π₁'.smul_mem (Face.cellWt R X S false ((1, y) : Face.LeviGroup n n' (Af K))) m using 1
      funext x
      have e0 : part Sᶜ (part S x) = 1 := by rw [part_part, Set.compl_inter_self, Lc.part_empty]
      simp only [Function.comp_apply, Pi.smul_apply, sl, one_mul, cellWt_part h.lev, lv_part_eq]
      rw [cellWt_eq_mul, levi_split, _root_.map_mul, mul_assoc, lv, if_pos (by rw [e0]; exact one_mem _), LinearMap.map_smul, smul_smul]
    · intro b t ht a'
      have := congrArg w ((fi a).2.2 x b t ht a')
      simpa [LinearMap.map_smul] using this
  · have z' : w ∘ sl n' R X S a f = 0 := funext fun x => by
      simp only [sl, Function.comp_apply, Pi.zero_apply]
      split_ifs
      · rw [LinearMap.map_smul, z _ (fun F sh => ((keeps_faceAuxHom h.lev x) E F a).2 (ha F sh)), smul_zero]
      · exact w.map_zero
    have := congrFun (uniq s₁ (sl_mem h hf a) z') 1
    rwa [sl_one] at this
  · exact surj_step h h' s₁ hg

end ArtinAllFieldsProofs.StageKoszulMapReduction
