import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.KoszulRegularity
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.SplitResolutions

noncomputable section
namespace Arakelov.Theta.Core
open Finset GaussianVarieties.Jets MulOpposite Filter
open Fintype (card)

variable {A σ ι κ μ L M N : Type} [Ring A] [Fintype σ] [LinearOrder σ] [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
  {s : Scale A σ} {c k : ℕ} {a b e g : ℤ}

structure Right (s : Scale A σ) (M : Type) [AddCommGroup M] where
  act : Aᵐᵒᵖ →+* Module.End ℤ M
  deg : ℤ → Submodule ℤ M
  mem : ∀ {a b f v}, f ∈ s.deg (b - a) → v ∈ deg a → act (op f) v ∈ deg b

variable (ι M) in
@[simps] def each : Module.End ℤ M →+* Module.End ℤ (ι → M) := ⟨⟨⟨(·.compLeft ι), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

namespace Right
variable (S : Right s M) {S₁ : Right s L} {S₃ : Right s N}

@[simps] def axial : Axial σ ℤ M := ⟨S.deg, (S.act <| op <| s.axis ·), fun j _ _ => S.mem (by simpa using s.axis_mem j), fun i _ => (s.central i _).op.map _⟩

theorem axis_pow (j) : S.axial.axis j ^ c = S.act (op (s.axis j ^ c)) := by simp

variable (ι e) in
@[simps] def pi : Right s (ι → M) := ⟨(each ι M).comp S.act, fun g => .pi .univ fun _ => S.deg (g + e), fun h k i t => S.mem (by simpa) (k i t)⟩

structure Hom (S : Right s M) (S' : Right s N) (f : M →ₗ[ℤ] N) : Prop where
  mem : ∀ {g v}, v ∈ S.deg g → f v ∈ S'.deg g
  comm (t v) : f (S.act t v) = S'.act t (f v)

section
variable {S} {f : M →ₗ[ℤ] N} (h : S.Hom S₃ f)
include h in
theorem Hom.axial : S.axial.Hom S₃.axial 0 f := ⟨fun m => by simpa using h.mem m, fun _ => h.comm _⟩

@[simps] def Hom.ker : Right s M := ⟨S.act, (S.deg · ⊓ f.ker), fun p ⟨q, (z : _ = _)⟩ => ⟨S.mem p q, by simp [h.comm, z]⟩⟩
end

variable [Fintype ι] [Fintype κ] {m : Matrix ι κ A} {n : Matrix κ μ A}

def mat (m : Matrix ι μ A) : (ι → M) →ₗ[ℤ] μ → M := .pi fun j => ∑ i, S.act (op (m i j)) ∘ₗ .proj i

theorem mat_apply (m : Matrix ι μ A) (v j) : S.mat m v j = ∑ i, S.act (op (m i j)) (v i) := by simp [mat]

theorem mat_mat (v) : S.mat n (S.mat m v) = S.mat (m * n) v := by ext; simpa [mat_apply, Matrix.mul_apply] using sum_comm

@[simp] theorem mat_zero (v) : S.mat (0 : Matrix ι μ A) v = 0 := by ext; simp [mat_apply]

theorem mat_add (m n : Matrix ι μ A) (v) : S.mat (m + n) v = S.mat m v + S.mat n v := by ext; simp [mat_apply, sum_add_distrib]

theorem mat_pow [DecidableEq ι] (j v i) : S.mat (s.pow ι j c) v i = (S.axial.axis j ^ c) (v i) := by
  rw [mat_apply, Fintype.sum_eq_single i] <;> simp +contextual [Scale.pow]

theorem mat_mem (h : s.Maps a b m) {v : ι → M} (k : ∀ i, v i ∈ S.deg a) (j) : S.mat m v j ∈ S.deg b :=
  S.mat_apply m v j ▸ sum_mem fun i _ => S.mem (h i j) (k i)

theorem hom_mat (h : s.Maps a (b + e) m) : (S.axial.pi ι a).Hom (S.axial.pi κ b) e (S.mat m) :=
  ⟨fun k j _ => S.mat_mem h.cast (k · trivial) j, fun j v => funext fun l => by
    simp only [Axial.pi_axis, LinearMap.compLeft_apply, Function.comp, mat_apply, map_sum]
    exact sum_congr rfl fun i _ => congr($(((s.central j (m i l)).op.map S.act).eq) (v i)).symm⟩

variable {S} in
theorem Hom.mat {f} (h : S.Hom S₃ f) (m : Matrix ι μ A) (v j) : f (S.mat m v j) = S₃.mat m (f <| v ·) j := by simp [mat_apply, h.comm]

variable (m n) in
def Exact (a : ι → ℤ) (b : κ → ℤ) : Prop := ∀ z : κ → M, (∀ i, z i ∈ S.deg (b i)) → S.mat n z = 0 → ∃ y : ι → M, (∀ i, y i ∈ S.deg (a i)) ∧ S.mat m y = z

variable (s) in
def _root_.Arakelov.Theta.Core.koszul : Matrix (Finset σ) (Finset σ) A := .of fun U V => ∑ j ∈ V, if V.erase j = U then RamanujanBound.Koszul.sign j V • s.axis j else 0

theorem mat_koszul : S.mat (koszul s) = kos (S.axial.axis · ^ 1) := LinearMap.ext fun v => funext fun V => by
  simp only [mat_apply, koszul, Matrix.of_apply, op_sum, map_sum, LinearMap.sum_apply, kos_apply]
  exact sum_comm.trans (sum_congr rfl fun j _ => by rw [Fintype.sum_eq_single (V.erase j)] <;> simp +contextual [eq_comm (a := V.erase j), -zsmul_eq_mul])

theorem sound_iff : Sound S.axial 1 g ↔ S.Exact (koszul s) (koszul s) (g + #· * (1 : ℕ)) (g + #· * (1 : ℕ)) := by rw [Exact, mat_koszul]; rfl

variable {S} {tw : ℕ → ℤ}

theorem exact_of_local_of_reg {K : Cx s tw} (h : Local c K) (reg : Reg S.axial b) (l : ∀ p ≤ card σ, b ≤ g + tw (p + 1)) :
    S.Exact (K.d 1) (K.d 0) (fun _ => g + tw 2) fun _ => g + tw 1 := fun z m e => by
  choose u p q using (h.split (card σ + 1)).mono (Nat.le_succ _)
  obtain ⟨y, a, b⟩ := exact_of_split (fun p => S.axial.pi (K.V p) (tw p)) (fun p => S.mat (K.d p)) (fun p => S.hom_mat (K.maps p).cast)
    (fun p _ => by simp [mat_mat, K.d_d]) (fun j p => S.mat (u j p)) (fun j i => S.hom_mat (p j i))
    (fun j p l v => by rw [mat_mat, mat_mat, ← mat_add, q j p (by omega)]; ext; rw [mat_pow, pi_pow]) (Nat.succ_pos _) (fun p k => reg.pi (l p k))
    (x := z) ⟨fun i _ => m i, e⟩
  exact ⟨y, (a · trivial), b⟩

theorem exact_splits {U V W : Idx} {m : Matrix U V A} {n : Matrix V W A} {a'} (h : s.Splits c a a' e m n) (reg : Reg S.axial b) (l : b + card σ * c ≤ a) (l' : b ≤ a') :
    S.Exact m n (fun _ => a) fun _ => a' := by
  let x : Step s c := ⟨quasi_left h⟩
  have : S.Exact m n (fun _ => 0 + a) fun _ => 0 + a' := exact_of_local_of_reg (x.local_complex.cons h) reg fun
    | 0, _ => by change b ≤ 0 + a'; omega
    | p + 1, k => by change b ≤ 0 + (x.left (p + 1)).tgt; rw [x.tgt_left]; change b ≤ 0 + (a - _); zify at k; nlinarith
  simpa using this

theorem Exact.sum {I : Type} {a b} (h : S.Exact m n a b) {i : I → M →ₗ[ℤ] N} {p : I → N →ₗ[ℤ] M} (hi : ∀ k, S.Hom S₃ (i k)) (hp : ∀ k, S₃.Hom S (p k))
    (total : ∀ v, ∀ᶠ t in atTop, ∑ k ∈ t, i k (p k v) = v) : S₃.Exact m n a b := fun z u e => by
  choose y v w using fun k => h (p k <| z ·) (fun j => (hp k).mem (u j)) (funext fun j => by simp [← (hp k).mat, e])
  obtain ⟨t, k⟩ := (eventually_all.2 fun j => total (z j)).exists
  exact ⟨∑ k ∈ t, (i k <| y k ·), fun j => by simpa using sum_mem fun k _ => (hi k).mem (v k j), funext fun j => by simpa [← (hi _).mat, w] using k j⟩

variable (T : Ray s c)

variable (S k b) in
structure Fine : Prop where
  reg : Reg S.axial b
  exact : ∀ q ≥ k, ∀ g ≥ b + q * c, S.Exact (T.d q) (T.d (q + 1)) (fun _ => g) fun _ => g + c

theorem fine_of_reg (h : Reg S.axial b) (l : card σ ≤ k) : S.Fine k b T :=
  ⟨h, fun q p g u => exact_splits (e := g + c + c) (splits_cast (T.splits q)) h (by zify at l p; nlinarith) (by nlinarith)⟩

variable (S) in
theorem hom_d (q : ℕ) : (S.axial.pi _ (q * c)).Hom (S.axial.pi _ ((q + 1 : ℕ) * c)) 0 (S.mat (T.d q)) := S.hom_mat ((T.splits q).left.cast (by grind))

variable {T}

theorem Fine.mono (h : S.Fine k a T) {k'} (l : a ≤ b ∧ k ≤ k' := by grind) : S.Fine k' b T := ⟨h.reg.mono, fun q _ g _ => h.exact q (by omega) g (by omega)⟩

theorem Fine.congr (h : S.Fine k a T) {S' : Right s M} (act : S'.act = S.act) (deg : ∀ g ≥ b, S'.deg g = S.deg (g + e)) (l : a ≤ b + e := by grind) : S'.Fine k b T :=
  ⟨h.reg.congr (funext fun _ => by simp [act]) deg, fun q p g _ => by
    have : 0 ≤ (q * c : ℤ) := by positivity
    simpa only [Exact, mat, act, deg g (by omega), deg (g + c) (by omega), add_right_comm g _ e] using h.exact q p (g + e) (by omega)⟩

theorem Fine.pi (h : S.Fine k a T) (l : a ≤ b + e := by grind) : (S.pi μ e).Fine k b T := ⟨h.reg.pi, fun q p g _ z m w => by
  have this (q v j i) : (S.pi μ e).mat (T.d q) v j i = S.mat (T.d q) (v · i) j := by simp [mat_apply]
  choose y u v using fun i => h.exact q p (g + e) (by omega) (z · i) (fun j => add_right_comm g c e ▸ m j i trivial) (funext fun j => by simp [← this, w])
  exact ⟨fun j i => y i j, fun j i _ => u i j, funext₂ fun j i => by simp [this, v]⟩⟩

theorem Fine.onto (h : S.Fine k b T) {q} (p : k ≤ q) (l : b ≤ g) : (S.hom_d T (q + 1)).ker.deg g ≤ ((S.axial.pi _ (q * c)).deg g).map (S.mat (T.d q)) :=
  fun z ⟨m, e⟩ => (h.exact q p (g + q * c) (by omega) z (fun i => by simpa [add_mul, add_assoc] using m i trivial) e).imp fun _ h => ⟨fun i _ => h.1 i, h.2⟩

theorem Fine.cycles (h : S.Fine k b T) : Reg (S.hom_d T k).ker b :=
  reg_cycles (P := fun q => S.axial.pi (T.V q) (q * c)) (S.hom_d T) (fun q _ => by simp [mat_mat, (T.splits q).zero]) (fun q _ => h.reg.pi (by simp; positivity))
    fun _ p _ => h.onto p

variable (S₁ S S₃ b) in
structure Short (i : L →ₗ[ℤ] M) (p : M →ₗ[ℤ] N) : Prop where
  left : S₁.Hom S i
  right : S.Hom S₃ p
  inj : ∀ g ≥ b, ∀ v ∈ S₁.deg g, i v = 0 → v = 0
  zero : ∀ g, ∀ v ∈ S₁.deg g, p (i v) = 0
  exact : ∀ g ≥ b, S.deg g ⊓ p.ker ≤ (S₁.deg g).map i
  onto : ∀ g ≥ b, S₃.deg g ≤ (S.deg g).map p

theorem reg_iso {P : Axial σ ℤ L} {Q : Axial σ ℤ M} {i} (h : P.Hom Q 0 i) (inj : ∀ g ≥ b, ∀ v ∈ P.deg g, i v = 0 → v = 0)
    (onto : ∀ g ≥ b, Q.deg g ≤ (P.deg g).map i) : Reg P b ↔ Reg Q b := by
  have : Reg h.ker b := fun g _ z m _ => ⟨0, fun _ => zero_mem _, funext fun U => by simp [inj _ (by omega) _ (m U).1 (m U).2]⟩
  rw [← reg_image h onto]
  exact forall₂_congr fun g l => ⟨(sound_three h).2.2 (this g l), ((sound_three h).1 · (this g l))⟩

namespace Short
variable {i : L →ₗ[ℤ] M} {p : M →ₗ[ℤ] N} (h : Short b S S₁ S₃ i p)
include h

theorem reg : (Reg S₃.axial b → Reg S₁.axial b → Reg S.axial b) ∧ (Reg S.axial b → Reg S₃.axial b → Reg S₁.axial b) ∧
    (Reg S₁.axial b → Reg S.axial b → Reg S₃.axial b) := by
  rw [← reg_image h.right.axial h.onto, reg_iso (P := S₁.axial) (Q := h.right.axial.ker) (i := i)
    ⟨fun m => ⟨h.left.axial.mem m, h.zero _ _ m⟩, h.left.axial.comm⟩ h.inj h.exact]
  exact ⟨fun u v g l => (sound_three _).1 (u g l) (v g l), fun u v g l => (sound_three _).2.1 (u g l) (v g l), fun u v g l => (sound_three _).2.2 (u g l) (v g l)⟩

theorem descend {q} (l : b ≤ g) {z : T.V q → M} (m : ∀ j, z j ∈ S.deg g ∧ p (z j) = 0) (e : S.mat (T.d q) z = 0) :
    ∃ w : T.V q → L, (∀ j, w j ∈ S₁.deg g) ∧ S₁.mat (T.d q) w = 0 ∧ (i <| w ·) = z := by
  choose w u v using fun j => h.exact g l (m j)
  exact ⟨w, u, funext fun j => h.inj (g + c) (by omega) _ (S₁.mat_mem (T.splits q).left.cast u j) (by rw [h.left.mat, funext v, e]; rfl), funext v⟩

theorem middle (u : S₁.Fine k b T) (v : S₃.Fine k b T) : S.Fine k b T := ⟨h.reg.1 v.reg u.reg, fun q l g o z m e => by
  have : 0 ≤ (q * c : ℤ) := by positivity
  obtain ⟨y', my, ey⟩ := v.exact q l g o (p <| z ·) (h.right.mem <| m ·) (funext fun j => by simp [← h.right.mat, e])
  choose y my py using fun j => h.onto g (by omega) (my j)
  obtain ⟨w, mw, zw, ew⟩ := h.descend (g := g + c) (z := z - S.mat (T.d q) y) (by omega)
    (fun j => ⟨sub_mem (m j) (S.mat_mem (T.splits q).left.cast my j), by simp [h.right.mat, py, ey]⟩) (by simp [e, mat_mat, (T.splits q).zero])
  obtain ⟨x, mx, rfl⟩ := u.exact q l g o w mw zw
  exact ⟨y + (i <| x ·), fun j => add_mem (my j) (h.left.mem (mx j)), funext fun j => by simp [← h.left.mat, congrFun ew j]⟩⟩

theorem quot (u : S₁.Fine (k + 1) b T) (v : S.Fine k b T) : S₃.Fine k b T := ⟨h.reg.2.2 u.reg v.reg, fun q l g o z m e => by
  have : 0 ≤ (q * c : ℤ) := by positivity
  choose y my py using fun j => h.onto (g + c) (by omega) (m j)
  obtain ⟨w, mw, zw, ew⟩ := h.descend (g := g + c + c) (z := S.mat (T.d (q + 1)) y) (by omega)
    (fun j => ⟨S.mat_mem (T.splits _).left.cast my j, by simp [h.right.mat, py, e]⟩) (by simp [mat_mat, (T.splits _).zero])
  obtain ⟨x, mx, rfl⟩ := u.exact (q + 1) (by omega) (g + c) (by grind) w mw zw
  obtain ⟨t, mt, et⟩ := v.exact q l g o (y - (i <| x ·)) (fun j => sub_mem (my j) (h.left.mem (mx j))) (funext fun j => by simp [← h.left.mat, congrFun ew j])
  exact ⟨(p <| t ·), (h.right.mem <| mt ·), funext fun j => by simp [← h.right.mat, et, py, h.zero _ _ (mx j)]⟩⟩

end Short

theorem fine_zero : (⟨S.act, ⊥, by simp⟩ : Right s M).Fine k b T :=
  ⟨fun _ _ z m _ => ⟨0, by simp, funext fun U => by simpa [eq_comm] using m U⟩, fun _ _ _ _ z m _ => ⟨0, by simp, funext fun U => by simpa [eq_comm] using m U⟩⟩

theorem Fine.iso (u : S.Fine k b T) {p} (h : S.Hom S₃ p) (inj : ∀ g ≥ b, ∀ v ∈ S.deg g, p v = 0 → v = 0) (onto : ∀ g ≥ b, S₃.deg g ≤ (S.deg g).map p) :
    S₃.Fine k b T := Short.quot (S := S) (S₁ := ⟨S.act, ⊥, by simp⟩) (i := .id) ⟨⟨by simp, fun _ _ => rfl⟩, h, by simp, by simp, fun g l v m => ⟨v, inj g l v m.1 m.2, rfl⟩, onto⟩ (S.fine_zero) u

end Right
end Arakelov.Theta.Core
