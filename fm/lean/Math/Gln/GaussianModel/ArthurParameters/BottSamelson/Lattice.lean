import Gln.GaussianModel.ArthurParameters.BottSamelson.Gallery

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Filter
open scoped LaurentSeries PowerSeries

namespace Loop
variable {v : n → R⸨X⸩} {φ ψ : n → ℤ}

variable (R) in
def above (φ : n → ℤ) : Submodule R (n → R⸨X⸩) where
  carrier := {v | ∀ a, ∀ j < φ a, (v a).coeff j = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_above : v ∈ above R φ ↔ ∀ a, v a ∈ (loop R).pow (φ a) := forall_congr' fun _ => mem_pow.symm
theorem above_anti (h : ∀ a, ψ a ≤ φ a) : above R φ ≤ above R ψ := fun _ p a j l => p a j (l.trans_le (h a))

def act : GL n R⸨X⸩ →* Module.End R (n → R⸨X⸩) where
  toFun g := ⟨⟨g.1.mulVec, mulVec_add _⟩, fun c v => by
    have (v : n → R⸨X⸩) : c • v = (HahnSeries.C c : R⸨X⸩) • v := funext fun _ => HahnSeries.C_mul_eq_smul.symm
    simp only [RingHom.id_apply, this, mulVec_smul]⟩
  map_one' := LinearMap.ext one_mulVec
  map_mul' _ _ := LinearMap.ext fun _ => (mulVec_mulVec ..).symm

@[simp] theorem act_act (g h : GL n R⸨X⸩) (v) : act g (act h v) = act (g * h) v := mulVec_mulVec ..

theorem act_mem {g : GL n R⸨X⸩} {e : n → n → ℤ} (h : ∀ a b, g a b ∈ (loop R).pow (e a b)) (m : v ∈ above R φ) (le : ∀ a b, ψ a ≤ e a b + φ b) :
    act g v ∈ above R ψ := mem_above.2 fun a => sum_mem fun b _ => (loop R).mul_mem (h a b) (mem_above.1 m b) (le a b)

def proj (φ : n → ℤ) : Module.End R (n → R⸨X⸩) where
  toFun v a := ⟨fun j => if j < φ a then 0 else (v a).coeff j, (v a).isPWO_support.mono (by simp +contextual [Function.support_subset_iff])⟩
  map_add' _ _ := by ext; simp [ite_add_ite]
  map_smul' _ _ := by ext; simp

theorem proj_apply (a j) : (proj φ v a).coeff j = if j < φ a then 0 else (v a).coeff j := rfl
theorem proj_mem (v) : proj φ v ∈ above R φ := fun a j l => by simp [proj_apply, l]
theorem proj_eq (h : v ∈ above R φ) : proj φ v = v := by ext a j; simp +contextual [proj_apply, h a j]

variable (n) in
def window (N : ℕ) : Finset (n × ℤ) := .univ ×ˢ .Icc (-N) N

@[simp] theorem mem_window {N p} : p ∈ window n N ↔ -N ≤ p.2 ∧ p.2 ≤ N := by simp [window]

def trunc (W : Finset (n × ℤ)) : (n → R⸨X⸩) →ₗ[R] W → R := ⟨⟨fun v p => (v p.1.1).coeff p.1.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def embed (W : Finset (n × ℤ)) : (W → R) →ₗ[R] n → R⸨X⸩ := Fintype.linearCombination R fun p => Pi.single p.1.1 (.single p.1.2 1)

theorem trunc_apply (W p) : trunc W v p = (v p.1.1).coeff p.1.2 := rfl

theorem embed_apply {W : Finset (n × ℤ)} (x : W → R) (a j) : (embed W x a).coeff j = if h : (a, j) ∈ W then x ⟨_, h⟩ else 0 := by
  have (p : W) : ((Pi.single p.1.1 (.single p.1.2 1) : n → R⸨X⸩) a).coeff j = if (a, j) = p then 1 else 0 := by
    by_cases e : a = p.1.1 <;> by_cases f : j = p.1.2 <;> simp [e, f, Prod.ext_iff]
  simp only [embed, Fintype.linearCombination_apply, Finset.sum_apply, HahnSeries.coeff_sum, Pi.smul_apply, HahnSeries.coeff_smul, this]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨_, h⟩] <;> grind [smul_eq_mul]
  · exact Finset.sum_eq_zero fun p _ => by simp [show (a, j) ≠ p from fun e => h (e ▸ p.2)]

@[simp] theorem trunc_embed {W : Finset (n × ℤ)} (x : W → R) : trunc W (embed W x) = x := by ext; simp [trunc_apply, embed_apply]

theorem embed_trunc {W : Finset (n × ℤ)} (h : v ∈ above R φ) (sub : ∀ a j, φ a ≤ j → j < ψ a → (a, j) ∈ W) :
    ∃ u ∈ above R ψ, embed W (trunc W v) = v + u :=
  ⟨_, fun a j l => by by_cases m : (a, j) ∈ W; exacts [by simp [embed_apply, m, trunc_apply], by simp [embed_apply, m, h a j (not_le.1 fun k => m (sub a j k l))]],
    (add_sub_cancel _ _).symm⟩

theorem trunc_deep {W : Finset (n × ℤ)} {N} (sub : W ⊆ window n N) (h : v ∈ above R fun _ => N + 1) : trunc W v = 0 :=
  funext fun p => h _ _ (Int.lt_add_one_iff.2 (mem_window.1 (sub p.2)).2)

theorem eventually_bounded (g : GL n R⸨X⸩) : ∀ᶠ N in atTop, (loop R).Bounded N g :=
  eventually_all.2 fun a => eventually_all.2 fun b => (eventually_ge_atTop (g a b).order.natAbs).mono fun N l =>
    mem_pow.2 fun j p => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
end Loop

open Loop
variable (b : n) (g : GL n R⸨X⸩) (N : ℕ) {v : n → R⸨X⸩}

def depth (b a : n) : ℤ := if 0 ≤ (G.wt a - G.wt b) ⬝ᵥ C.reg then 0 else 1

theorem mem_I_iff {g} : g ∈ G.I (loop R) ↔ g ∈ G.scheme _ ∧ ∀ a b, g a b ∈ (loop R).pow (G.depth b a) := G.mem_group (by simpa [Disc.gauge] using Disc.one_mem _)

def lattice : Submodule R (n → R⸨X⸩) := (above R (G.depth b)).comap (act g⁻¹)

theorem mem_lattice {b g} : v ∈ G.lattice b g ↔ act g⁻¹ v ∈ above R (G.depth b) := .rfl

theorem lattice_mul {i} (m : i ∈ G.I (loop R)) : G.lattice b (g * i) = G.lattice b g := by
  have key {i} (m : i ∈ G.I (loop R)) {v} (p : v ∈ above R (G.depth b)) : act i v ∈ above R (G.depth b) :=
    act_mem (G.mem_I_iff.1 m).2 p fun _ _ => by simp only [depth, sub_dotProduct]; omega
  ext v
  exact ⟨fun p => by simpa [mem_lattice, -map_mul] using key m p, fun p => by simpa [mem_lattice, -map_mul] using key (inv_mem m) p⟩

variable {g} in
theorem mem_I_of_lattice {h} (m : g⁻¹ * h ∈ G.scheme _) (le : ∀ b, G.lattice b h ≤ G.lattice b g) : g⁻¹ * h ∈ G.I (loop R) := G.mem_I_iff.2 ⟨m, fun a b => by
  have : Pi.single b 1 ∈ above R (G.depth b) := mem_above.2 fun a => by by_cases e : a = b <;> simp [e, depth, Disc.one_mem]
  simpa [act, mulVec, dotProduct, mul_apply, Pi.single_apply] using mem_above.1 (G.mem_lattice.1 (le b (x := act h (Pi.single b 1)) (by simpa [mem_lattice]))) a⟩

def Balanced : Prop := ∃ κ : (n → R⸨X⸩) ≃ₗ[R] n → R⸨X⸩, (∀ v, κ v ∈ above R (G.depth b) ↔ v ∈ above R (G.depth b)) ∧
  ∃ φ, ∀ v ∈ above R φ, κ v = act g v

theorem balanced_step (s : C.Node) (m : SL(2, R)) : G.Balanced b (G.loopSL s.aff m) := by
  obtain ⟨M, le⟩ := Finite.exists_le fun a => G.depth b a - ⌈s.point (G.wt a)⌉
  let φ (a) := M + ⌈s.point (G.wt a)⌉
  have st (m : SL(2, R)) (v) : act (G.loopSL s.aff m) (proj φ v) ∈ above R φ :=
    act_mem ((G.mem_group (by simpa [Disc.ge, Disc.gauge] using Disc.one_mem _)).1 (G.affineRootSL2_mem_parahoric _ s _)).2 (proj_mem v) fun a c => by
      have := Int.ceil_add_le (s.point (G.wt a - G.wt c)) (s.point (G.wt c))
      rw [← map_add, sub_add_cancel] at this; simp only [φ]; omega
  let κ (m : SL(2, R)) := 1 - proj φ + act (G.loopSL s.aff m) * proj φ
  have inv (m) : κ m⁻¹ ∘ₗ κ m = .id := LinearMap.ext fun v => by simp [κ, proj_eq (st _ _), proj_eq (proj_mem _)]
  have sub : above R φ ≤ above R (G.depth b) := above_anti fun a => sub_le_iff_le_add.1 (le a)
  exact ⟨.ofLinear (κ m) (κ m⁻¹) (by simpa using inv m⁻¹) (inv m),
    fun v => (add_mem_cancel_right (sub (st m v))).trans (Submodule.sub_mem_iff_left _ (sub (proj_mem v))), φ, fun v p => by simp [κ, proj_eq p]⟩

theorem balanced_chamber (w) (m : Gal R) (j) : G.Balanced b (G.chamber w m j) := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    by_cases l : j < w.length
    swap; simpa [chamber, step, l]
    obtain ⟨⟨κ, p, φ, e⟩, κ', q, ψ, f⟩ := And.intro ih (G.balanced_step b w[j] (m j))
    obtain ⟨⟨N, bound⟩, M, le⟩ := And.intro (eventually_bounded (G.loopSL w[j].aff (m j))).exists (Finite.exists_le fun a => max (φ a) (ψ a))
    refine ⟨κ * κ', by simp [p, q], fun _ => M + N, fun v h => ?_⟩
    rw [LinearEquiv.mul_apply, f v (above_anti (fun a => by have := le a; omega) h), e _ (act_mem bound h fun a _ => by have := le a; omega), act_act, G.chamber_succ w m l]

def inside : Finset (n × ℤ) := {p ∈ window n N | G.depth b p.1 ≤ p.2}

def projector : Matrix (window n N) (window n N) R := LinearMap.toMatrix' (trunc _ ∘ₗ act g ∘ₗ proj (G.depth b) ∘ₗ act g⁻¹ ∘ₗ embed _)

theorem map_projector (f : R →+* S) : (G.projector b g N).map f = G.projector b (.map (Loop.map f) g) N := by
  let F (v : n → R⸨X⸩) (a) := Loop.map f (v a)
  have e₁ (g v) : act (.map (Loop.map f) g) (F v) = F (act g v) := by ext1; simp [F, act, mulVec, dotProduct]
  have e₂ (φ v) : proj φ (F v) = F (proj φ v) := by ext; simp [F, proj_apply, apply_ite f]
  have e₃ (q) : embed (window n N) (Pi.single q 1) = F (embed _ (Pi.single q 1)) := by ext; simp [F, embed_apply, apply_dite f, Pi.single_apply]
  ext p q
  simp only [projector, map_apply, LinearMap.toMatrix'_apply, LinearMap.comp_apply, ← map_inv, e₁, e₂, e₃]; rfl

variable {g N}
theorem lattice_le (h : (loop R).Bounded N g) : G.lattice b g ≤ above R fun _ => -N := fun v m => by
  simpa using act_mem (ψ := fun _ => -N) h m fun _ _ => by unfold depth; omega

theorem le_lattice (h : (loop R).Bounded N g⁻¹) : above R (fun _ => N + 1) ≤ G.lattice b g := fun _ m => act_mem h m fun _ _ => by unfold depth; omega

theorem projector_iff (h : (loop R).Bounded N g) (h' : (loop R).Bounded N g⁻¹) (x) :
    embed _ (G.projector b g N *ᵥ x) ∈ G.lattice b g ∧ (embed _ x ∈ G.lattice b g → G.projector b g N *ᵥ x = x) := by
  simp only [projector, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  refine ⟨?_, fun m => by simp [proj_eq (G.mem_lattice.1 m)]⟩
  have m : act g (proj (G.depth b) (act g⁻¹ (embed _ x))) ∈ G.lattice b g := by simp [mem_lattice, proj_mem]
  obtain ⟨u, p, e⟩ := embed_trunc (W := window n N) (ψ := fun _ => N + 1) (G.lattice_le b h m) (by simp; omega)
  exact e ▸ add_mem m (G.le_lattice b h' p)

variable (g N) in
structure IsBasis (V : Matrix (window n N) (G.inside b N) R) : Prop where
  bounded : (loop R).Bounded N g
  bounded_inv : (loop R).Bounded N g⁻¹
  split : ∃ U : Matrix (G.inside b N) (window n N) R, U * V = 1
  mem (x) : embed _ x ∈ G.lattice b g ↔ ∃ c, V *ᵥ c = x

variable {G b}
theorem Balanced.eventually (h : G.Balanced b g) : ∀ᶠ N in atTop, ∃ V, G.IsBasis b g N V := by
  obtain ⟨κ, mem, φ, deep⟩ := h
  obtain ⟨⟨M, bound⟩, K, le⟩ := And.intro (eventually_bounded g⁻¹).exists (Finite.exists_le φ)
  filter_upwards [eventually_bounded g, eventually_bounded g⁻¹, eventually_ge_atTop (M + K.toNat)] with N p q big
  let θ := act g ∘ₗ κ.symm.toLinearMap
  let θ' := κ.toLinearMap ∘ₗ act g⁻¹
  have fix {u} (m : u ∈ above R fun _ => N + 1) : θ' u = u := by simp [θ', deep _ (act_mem bound m fun a _ => by have := le a; omega)]
  have lat (c) : θ (embed (G.inside b N) c) ∈ G.lattice b g := by
    simpa [θ, mem_lattice, ← mem (κ.symm _)] using show embed (G.inside b N) c ∈ above R (G.depth b) from fun a j l => by simp [embed_apply, inside, l.not_ge]
  have err (c) := embed_trunc (W := window n N) (ψ := fun _ => N + 1) (G.lattice_le b p (lat c)) (by simp; omega)
  refine ⟨LinearMap.toMatrix' (trunc _ ∘ₗ θ ∘ₗ embed _), p, q, ⟨LinearMap.toMatrix' (trunc _ ∘ₗ θ' ∘ₗ embed _), ?_⟩, fun x => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    refine congrArg _ (LinearMap.ext fun c => ?_)
    obtain ⟨u, m, e⟩ := err c
    simp only [LinearMap.comp_apply, e, map_add, fix m, trunc_deep (W := G.inside b N) (Finset.filter_subset ..) m]; simp [θ, θ']
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  refine ⟨fun m => ⟨trunc _ (θ' (embed _ x)), ?_⟩, fun ⟨c, f⟩ => ?_⟩
  · obtain ⟨u, m, e⟩ := embed_trunc (v := θ' (embed _ x)) (W := G.inside b N) (ψ := fun _ => N + 1) ((mem _).2 m) fun a j l _ => by
      simp [inside, l]; unfold depth at l; omega
    rw [e, ← fix m]; simp [θ, θ', trunc_deep subset_rfl m]
  · obtain ⟨u, m, e⟩ := err c
    exact f ▸ e ▸ add_mem (lat c) (G.le_lattice b q m)

theorem IsBasis.exists_mul {V} (h : G.IsBasis b g N V) {J : Type} [Fintype J] [DecidableEq J] {Y : Matrix (window n N) J R}
    (m : ∀ c, embed _ (Y *ᵥ c) ∈ G.lattice b g) : ∃ A : Matrix _ J R, V * A = Y := by
  choose c e using fun j => (h.mem _).1 (m (Pi.single j 1))
  exact ⟨(of c)ᵀ, by ext p j; exact (congr_fun (e j) p).trans (by simp)⟩

theorem IsBasis.map {V} (h : G.IsBasis b g N V) (f : R →+* S) : G.IsBasis b (.map (Loop.map f) g) N (V.map f) := by
  have p : (loop S).Bounded N (.map (Loop.map f) g) := fun a b => (maps f).mem_pow (h.1 a b)
  have q : (loop S).Bounded N (GeneralLinearGroup.map (Loop.map f) g)⁻¹ := fun a b => (maps f).mem_pow (h.2 a b)
  have old := G.projector_iff b h.1 h.2
  have new := G.projector_iff b p q
  rw [← map_projector] at new
  obtain ⟨⟨U, e⟩, A, e₁⟩ := And.intro h.split (h.exists_mul fun x => (old x).1)
  have e₂ : G.projector b g N * V = V := mulVec_injective (funext fun c => by rw [← mulVec_mulVec, (old _).2 ((h.mem _).2 ⟨c, rfl⟩)])
  refine ⟨p, q, ⟨U.map f, by simp [← Matrix.map_mul, e]⟩, fun x => ⟨fun m => ⟨A.map f *ᵥ x, ?_⟩, fun ⟨c, e⟩ => ?_⟩⟩
  · rw [mulVec_mulVec, ← Matrix.map_mul, e₁, (new x).2 m]
  · rw [← e, ← e₂, Matrix.map_mul, ← mulVec_mulVec]; exact (new _).1

end ArthurParameters.Chevalley
