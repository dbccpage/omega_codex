import Gln.GaussianModel.Varieties.Jets.SplitComplex

noncomputable section
namespace Arakelov.Theta.Core
open Finset RamanujanBound Function GaussianVarieties.Jets
open Fintype (card)
open scoped ENNReal

section
open scoped Classical
variable {Λ : Type} [Ring Λ]

theorem le_strict {p : Prop} {x : ℝ≥0∞} (h : x ≠ ⊤ → p) : (if p then 0 else ⊤) ≤ x := by by_cases p <;> simp_all

variable (Λ) in
abbrev strict : BigLength Λ where
  elen M := if Subsingleton M then 0 else ⊤
  elength_zero h := by simpa using ModuleCat.subsingleton_of_isZero h
  elength_add S h := by
    have : Subsingleton S.X₂ ↔ Subsingleton S.X₁ ∧ Subsingleton S.X₃ := ⟨fun _ => ⟨h.moduleCat_injective_f.subsingleton, h.moduleCat_surjective_g.subsingleton⟩,
      fun ⟨_, _⟩ => subsingleton_of_forall_eq 0 fun m => by
        obtain ⟨v, rfl⟩ := S.moduleCat_exact_iff.1 h.exact m (Subsingleton.elim ..); rw [Subsingleton.elim v 0, map_zero]⟩
    split_ifs <;> simp_all
  elength_le_iSup_fg M := le_strict fun h => subsingleton_of_forall_eq 0 fun m => by
    have := ne_top_of_le_ne_top h (le_iSup₂ (f := fun (N : Submodule Λ M) (_ : N.FG) => if Subsingleton N then (0 : ℝ≥0∞) else ⊤) _ (Submodule.fg_span_singleton m))
    simpa [Submodule.subsingleton_iff_eq_bot] using this
  elength_pi_le M := le_strict fun h =>
    have this (n) : Subsingleton (M n) := by simpa using ENNReal.ne_top_of_tsum_ne_top h n
    inferInstanceAs (Subsingleton (∀ n, M n))
  elength_le_iSup_quot M N _ e := le_strict fun h => by
    have this (n) : N n = ⊤ := by simpa using ne_top_of_le_ne_top h (le_iSup _ n)
    exact (Submodule.subsingleton_iff Λ).1 (subsingleton_of_bot_eq_top (by simpa [this] using e.symm))
  elength_limOne_le M f := le_strict fun h => by
    have this (n) : Surjective (f n) := by simpa [LinearMap.range_eq_top] using ENNReal.ne_top_of_tsum_ne_top h n
    choose s e using this
    exact Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 fun v => ⟨Nat.rec 0 fun n m => s n (m - v n), funext fun n => by simp [e]⟩)

attribute [local instance 2000] strict

variable {σ M N : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]

theorem gap_strict {A B : Submodule Λ M} : gap A B = 0 ↔ A ≤ B := by
  change (if Subsingleton (A.map B.mkQ) then 0 else ⊤ : ℝ≥0∞) = 0 ↔ _
  simp only [Submodule.subsingleton_iff_eq_bot]; simp [← LinearMap.le_ker_iff_map]
end

attribute [local instance 2000] strict

variable {Λ σ ι M N : Type} [Ring Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] [Fintype σ] [LinearOrder σ]
  {P P' : Axial σ Λ M} {Q : Axial σ Λ N} {f : M →ₗ[Λ] N} {a b g e : ℤ} {c : ℕ} {x : σ → Module.End Λ M} {v : M}

theorem kos_cut (p : ℕ → Prop) [DecidablePred p] (y : Finset σ → M) (U) :
    kos x (fun U => if p (#U + 1) then y U else 0) U = if p #U then kos x y U else 0 := by
  simp +contextual only [kos_apply, card_erase_add_one]
  split_ifs <;> simp

theorem kos_map (h : P.Hom Q e f) (z U) : f (kos (P.axis · ^ c) z U) = kos (Q.axis · ^ c) (f <| z ·) U := by simp [kos_apply, h.pow]

@[simp] theorem kos_singleton (z j) : kos x z {j} = x j (z ∅) := by simp [kos_apply, Koszul.sign, filter_singleton]

theorem kos_sq (z) : kos (P.axis · ^ c) (kos (P.axis · ^ c) z) = 0 := P.kosOf_kosOf (fun _ => c) z

theorem kos_mem {z : Finset σ → M} (h : ∀ U, z U ∈ P.deg (g + #U * c)) (U) : kos (P.axis · ^ c) z U ∈ P.deg (g + #U * c) := by
  simpa using P.kosOf_mem (e := fun _ => c) (g := g) (c := z) (fun U _ => by simpa using h U) U trivial

def Sound (P : Axial σ Λ M) (c : ℕ) (g : ℤ) : Prop := ∀ z : Finset σ → M, (∀ U, z U ∈ P.deg (g + #U * c)) → kos (P.axis · ^ c) z = 0 →
  ∃ y : Finset σ → M, (∀ U, y U ∈ P.deg (g + #U * c)) ∧ kos (P.axis · ^ c) y = z

variable (P b) in
def Reg : Prop := ∀ g ≥ b, Sound P 1 g

theorem sound_iff : Sound P c g ↔ P.homOf (fun _ => c) g = 0 := by
  simp [Axial.homOf, hom, gap_strict, Sound, SetLike.le_def, Axial.chainsOf]

theorem Reg.mono (h : Reg P a) (l : a ≤ b := by omega) : Reg P b := fun g k => h g (l.trans k)

theorem Reg.sound (h : Reg P b) (pos : 0 < c) (l : b ≤ g := by omega) : Sound P c g := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact sound_iff.2 (nonpos_iff_eq_zero.1 ((P.homOf_le (fun _ => c) fun q _ => (sound_iff.1 (h _ (by omega))).le).trans_eq (mul_zero _)))

theorem Reg.congr (h : Reg P a) (axis : P'.axis = P.axis) (deg : ∀ g ≥ b, P'.deg g = P.deg (g + e)) (l : a ≤ b + e := by omega) : Reg P' b := fun g k => by
  have this (U : Finset σ) := deg (g + #U * (1 : ℕ)) (by omega)
  simpa only [Sound, axis, this, add_right_comm g _ e] using h (g + e) (by omega)

theorem pi_pow (j) (v : ι → M) (i) : ((P.pi ι e).axis j ^ c) v i = (P.axis j ^ c) (v i) :=
  Axial.Hom.pow (P := P.pi ι e) (Q := P) (e := e) (f := .proj i) ⟨(· i trivial), fun _ _ => rfl⟩ j c v

theorem Reg.pi (h : Reg P a) (l : a ≤ b + e := by omega) : Reg (P.pi ι e) b := fun g _ z m k => by
  have this (i) := kos_map (P := P.pi ι e) (Q := P) (e := e) (f := .proj i) (c := 1) ⟨(· i trivial), fun _ _ => rfl⟩
  choose y p q using fun i => h (g + e) (by omega) (z · i) (fun U => add_right_comm g _ e ▸ m U i trivial) (funext fun U => (this i z U).symm.trans congr($k U i))
  exact ⟨fun U i => y i U, fun U i _ => add_right_comm g e _ ▸ p i U, funext₂ fun U i => (this i _ U).trans congr($(q i) U)⟩

theorem sound_three (h : P.Hom Q e f) : (Sound h.image 1 g → Sound h.ker 1 g → Sound P 1 g) ∧ (Sound P 1 g → Sound h.image 1 g → Sound h.ker 1 g) ∧
    (Sound h.ker 1 g → Sound P 1 g → Sound h.image 1 g) := by
  have := hom_le (A := P.chainsOf (fun _ => 1) g) (P.kosOf_kosOf _) (kos_comp (y := (Q.axis · ^ 1)) (h.pow · 1)) fun _ => P.kosOf_mem
  have p : P.chainsOf (fun _ => 1) g ⊓ (f.compLeft _).ker = h.ker.chainsOf (fun _ => 1) g := by ext; simp [Axial.chainsOf, funext_iff, forall_and]
  have q : (P.chainsOf (fun _ => 1) g).map (f.compLeft _) = h.image.chainsOf (fun _ => 1) g := by
    ext; simp [Axial.chainsOf, funext_iff, Classical.skolem, forall_and]
  rw [p, q] at this
  simp only [sound_iff]
  exact ⟨fun a b => nonpos_iff_eq_zero.1 (this.1.trans (add_nonpos a.le b.le)), fun a b => nonpos_iff_eq_zero.1 (this.2.1.trans (add_nonpos a.le b.le)),
    fun a b => nonpos_iff_eq_zero.1 (this.2.2.trans (add_nonpos a.le b.le))⟩

theorem reg_image (h : P.Hom Q 0 f) (onto : ∀ g ≥ b, Q.deg g ≤ (P.deg g).map f) : Reg h.image b ↔ Reg Q b := by
  have this (g l) : Q.deg g = (P.deg g).map f := (onto g l).antisymm (by rintro _ ⟨_, m, rfl⟩; simpa using h.mem m)
  exact ⟨(·.congr (e := 0) rfl (by simpa using this)), (·.congr (e := 0) rfl fun g l => by simpa using (this g l).symm)⟩

theorem Reg.eq_zero (h : Reg P b) (m : v ∈ P.deg g) (z : ∀ j, (P.axis j ^ c) v = 0) (l : b ≤ g := by omega) : v = 0 := by
  obtain ⟨y, -, e⟩ := h.sound c.succ_pos l (Pi.single ∅ v) (fun U => by obtain rfl | n := eq_or_ne U ∅ <;> simp [*])
    (funext fun U => (kos_apply ..).trans (sum_eq_zero fun j _ => by rw [Pi.single_apply]; split_ifs <;> simp [pow_succ', z]))
  simpa [kos_apply] using congr($e ∅).symm

theorem Reg.generate (h : Reg P b) (m : v ∈ P.deg g) (pos : 0 < c) (l : b + card σ * c ≤ g) :
    ∃ y : σ → M, (∀ j, y j ∈ P.deg (g - c)) ∧ ∑ j, (P.axis j ^ c) (y j) = v := by
  obtain ⟨y, p, e⟩ := h.sound (g := g - card σ * c) pos (by omega) (Pi.single univ v) (fun U => by obtain rfl | n := eq_or_ne U univ <;> simp [*])
    (funext fun U => (kos_apply ..).trans (sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ j) (notMem_erase j U)).symm]; simp))
  refine ⟨fun j => Koszul.sign j univ • y (univ.erase j), fun j => zsmul_mem ?_ _, by simpa [kos_apply] using congr($e univ)⟩
  convert p (univ.erase j) using 2
  rw [← card_univ, ← card_erase_add_one (mem_univ j)]; push_cast; ring

theorem Reg.glue (h : P.Hom Q 0 f) (k : Reg h.ker b) (big : Reg P' b) (axis : P'.axis = P.axis) (le : ∀ g, P.deg g ≤ P'.deg g) (pos : 0 < c) {w}
    (loc : ∀ j, (Q.axis j ^ c) w ∈ (P.deg (g + c)).map f) (l : b ≤ g) : ∃ v ∈ P'.deg g, ∀ j, (P.axis j ^ c) v ∈ P.deg (g + c) ∧ (Q.axis j ^ c) (f v - w) = 0 := by
  have this (U) : kos (Q.axis · ^ c) (Pi.single ∅ w) U ∈ (P.deg (g + #U * c)).map f := by
    rw [kos_apply]
    refine sum_mem fun j m => zsmul_mem ?_ _
    rw [Pi.single_apply, ← card_erase_add_one m]
    split_ifs with e
    exacts [by simpa [e] using loc j, by rw [map_zero]; exact zero_mem _]
  choose z m e using this
  obtain ⟨y, p, q⟩ := k.sound pos l (kos (P.axis · ^ c) z) (fun U => ⟨kos_mem m U, (kos_map h z U).trans (by simp [e, kos_sq])⟩) (kos_sq z)
  obtain ⟨u, s, t⟩ := big.sound pos l (z - y) (fun U => le _ (sub_mem (m U) (p U).1)) (by rw [axis, map_sub]; exact sub_eq_zero.2 q.symm)
  refine ⟨u ∅, by simpa using s ∅, fun j => ?_⟩
  have : (P.axis j ^ c) (u ∅) = z {j} - y {j} := by simpa [axis] using congr($t {j})
  rw [map_sub, ← h.pow, this]
  exact ⟨by simpa using sub_mem (m {j}) (p {j}).1, by simpa [e] using (p {j}).2⟩

theorem reg_cycles {M : ℕ → Type} [∀ q, AddCommGroup (M q)] [∀ q, Module Λ (M q)] {P : ∀ q, Axial σ Λ (M q)} {d : ∀ q, M q →ₗ[Λ] M (q + 1)}
    (h : ∀ q, (P q).Hom (P (q + 1)) 0 (d q)) (dd : ∀ q m, d (q + 1) (d q m) = 0) {k} (reg : ∀ q ≥ k, Reg (P q) b)
    (exact : ∀ q ≥ k, ∀ g ≥ b, (h (q + 1)).ker.deg g ≤ ((P q).deg g).map (d q)) : Reg (h k).ker b := by
  intro g l z
  suffices ∀ p, ∀ q ≥ k, ∀ z : Finset σ → M q, (∀ U, p ≤ #U → z U = 0) → (∀ U, z U ∈ (h q).ker.deg (g + #U * (1 : ℕ))) → kos ((P q).axis · ^ 1) z = 0 →
    ∃ y : Finset σ → M q, (∀ U, y U ∈ (h q).ker.deg (g + #U * (1 : ℕ))) ∧ kos ((P q).axis · ^ 1) y = z from
    this (card σ + 1) k le_rfl z fun U _ => by have := U.card_le_univ; omega
  intro p
  induction p with
  | zero => exact fun _ _ z e _ _ => ⟨0, fun _ => zero_mem _, by ext; simp [e]⟩
  | succ p ih =>
    intro q o z low m e
    obtain ⟨y', u, v⟩ := reg q o g l z (m · |>.1) e
    let y (U : Finset σ) := if #U + 1 ≤ p then y' U else 0
    have hy : kos ((P q).axis · ^ 1) y = z := funext fun U => (kos_cut (· ≤ p) y' U).trans (by rw [v]; split_ifs; exacts [rfl, (low U (by omega)).symm])
    have my (U) : y U ∈ (P q).deg (g + #U * (1 : ℕ)) := ite_mem.2 ⟨fun _ => u U, fun _ => zero_mem _⟩
    obtain ⟨w, s, t⟩ := ih (q + 1) (by omega) (d q <| y ·) (fun U _ => by simp [y, show ¬ #U < p by omega]) (fun U => ⟨by simpa using (h q).mem (my U), dd ..⟩)
      (funext fun U => by rw [← kos_map (h q), hy]; exact (m U).2)
    choose n mn en using fun U => exact q o _ (by omega) (s U)
    refine ⟨y - kos ((P q).axis · ^ 1) n, fun U => ⟨sub_mem (my U) (kos_mem mn U), ?_⟩, by rw [map_sub, hy, kos_sq, sub_zero]⟩
    change d q (_ - _) = 0
    rw [map_sub, kos_map (h q), funext en, t, sub_self]

theorem exact_of_split {M : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module Λ (M p)] (P : ∀ p, Axial σ Λ (M p)) (d : ∀ p, M (p + 1) →ₗ[Λ] M p)
    (hd : ∀ p, (P (p + 1)).Hom (P p) 0 (d p)) (dd : ∀ p m, d p (d (p + 1) m) = 0) (h : σ → ∀ p, M p →ₗ[Λ] M (p + 1))
    (hh : ∀ j p, (P p).Hom (P (p + 1)) c (h j p)) (split : ∀ j, ∀ p ≤ card σ, ∀ m, h j p (d p m) + d (p + 1) (h j (p + 1) m) = ((P (p + 1)).axis j ^ c) m)
    (pos : 0 < c) (reg : ∀ p ≤ card σ, Reg (P (p + 1)) g) : (P 1).deg g ⊓ (d 0).ker ≤ ((P 2).deg g).map (d 1) :=
  gap_strict.1 (nonpos_iff_eq_zero.1 ((Axial.stairs P d hd dd h hh split).trans_eq (sum_eq_zero fun p m => sound_iff.1 ((reg p (by grind)).sound pos))))

end Arakelov.Theta.Core
