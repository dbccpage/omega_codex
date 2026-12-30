import Gln.GaussianModel.Arakelov.Currents.CycleModels.ProductMeasure

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
namespace Arakelov.Current.Infinite.Space
open Filter Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open GaussianVarieties.Heart (Bundle)
variable {σ ι A F R E M M' : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {τ : Maass.Scale} [Divisible τ] {𝔓 : Infinite τ γ E}
  [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [Module E M] [SMulCommClass E (𝒪 E)ᵐᵒᵖ M] [AddCommGroup M'] [Module (𝒪 E)ᵐᵒᵖ M'] [Module E M'] [SMulCommClass E (𝒪 E)ᵐᵒᵖ M']
  {r : ℕ} (S : 𝔓.Space M Y) (e : Site ↪ Site) (z : Fin (r + 1) → Y.tame τ) (K : Bundle R r)

theorem exists_toric : ∃ φ : GaussianVarieties.Heart.Toric R r →+* (Module.End (𝒪 E)ᵐᵒᵖ M)ᵐᵒᵖ,
    (∀ t, φ (t ⊗ₜ 1) = op (Module.toModuleEnd _ M (𝔓.consts e (op t)))) ∧ ∀ j, φ (1 ⊗ₜ .X j) = op (S.form (z j)) :=
  Theta.exists_eval ((RingHom.op ((Module.toModuleEnd _ M).comp (𝔓.consts e))).comp (RingEquiv.opOp R).toRingHom) _ (fun _ _ => (S.commute ..).op)
    fun _ _ => Commute.op (LinearMap.ext fun _ => (S.comm ..).symm)

def toric (f : GaussianVarieties.Heart.Toric R r) := ((S.exists_toric e z).choose f).unop

theorem toric_induction {P : GaussianVarieties.Heart.Toric R r → Prop} (const : ∀ t, P (t ⊗ₜ 1)) (add : ∀ f g, P f → P g → P (f + g)) (mul : ∀ f j, P f → P (f * 1 ⊗ₜ .X j)) (f) : P f := by
  refine f.inductionOn (fun t p => ?_) add
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.C_eq_smul_one, ← TensorProduct.smul_tmul]; exact const _
  | add _ _ a b => rw [TensorProduct.tmul_add]; exact add _ _ a b
  | mul_X _ j a => simpa using mul _ j a

@[simp] theorem toric_const (t m) : S.toric e z (t ⊗ₜ 1) m = 𝔓.consts e (op t) • m := by rw [toric, (S.exists_toric e z).choose_spec.1]; rfl

@[simp] theorem toric_zero : S.toric e z 0 = 0 := by simp [toric]

@[simp] theorem toric_add (f g) : S.toric e z (f + g) = S.toric e z f + S.toric e z g := by simp [toric]

@[simp] theorem toric_mul (f j m) : S.toric e z (f * 1 ⊗ₜ .X j) m = S.form (z j) (S.toric e z f m) := by rw [toric, map_mul, (S.exists_toric e z).choose_spec.2]; rfl

def diff (p : ℕ) : (K.cx.V (p + 1) → M) →ₗ[(𝒪 E)ᵐᵒᵖ] K.cx.V p → M := .pi fun j => ∑ i, S.toric e z (K.cx.d p i j) ∘ₗ .proj i

theorem diff_apply (p m j) : S.diff e z K p m j = ∑ i, S.toric e z (K.cx.d p i j) (m i) := by simp [diff]

variable {G B : Type} [AddCommGroup G] [Ring B]

def rows (u : G) (L : G → Submodule (𝒪 E)ᵐᵒᵖ M) (p : ℕ) (a : G) : Submodule (𝒪 E)ᵐᵒᵖ (K.cx.V p → M) := .pi .univ fun _ => L (a + K.tw p • u)

def theta (u : G) (L : G → Submodule (𝒪 E)ᵐᵒᵖ M) (a : G) := rows K u L 1 a ⊓ (S.diff e z K 0).ker

variable {S e z K} {ℬ : Graded G B} {T : ℬ.Mod (𝒪 E)ᵐᵒᵖ} {x : ℬ.Axes r} {c : Theta.Const R ℬ}

theorem mat_eq (i : ∀ a, T a →ₗ[(𝒪 E)ᵐᵒᵖ] M) (const : ∀ a t m, i a (T.act a a (c.ring t) m) = 𝔓.consts e (op t) • i a m)
    (axis : ∀ a b j m, a + x.unit = b → i b (T.act a b (x.form j) m) = S.form (z j) (i a m)) (p a m j) :
    i _ (Theta.mat T (Theta.term x K a (p + 1)) (Theta.term x K a p) (c.diff K x p) m j) = S.diff e z K p (i _ <| m ·) j := by
  have key {n f} (h : f ∈ (GaussianVarieties.Heart.toric R r).deg n) : Theta.eval x c.ring f ∈ ℬ.deg (n • x.unit) ∧
      ∀ a b m, a + n • x.unit = b → i b (T.act a b (Theta.eval x c.ring f) m) = S.toric e z f (i a m) := by
    refine Theta.toric_induction (C := fun n f => Theta.eval x c.ring f ∈ ℬ.deg (n • x.unit) ∧ ∀ a b m, a + n • x.unit = b → i b (T.act a b (Theta.eval x c.ring f) m) = S.toric e z f (i a m))
      (by simp) (fun t => ⟨by simpa using c.mem t, fun a b m k => ?_⟩) (fun n f g h k => ?_) (fun n j f h => ?_) h
    · obtain rfl : a = b := by simpa using k
      simp [const]
    · refine ⟨by simpa using add_mem h.1 k.1, ?_⟩
      rintro a _ m rfl; simp [T.act_add (a := a) (b := a + n • x.unit) (Graded.cast h.1) (Graded.cast k.1), h.2, k.2]
    rw [map_mul, Theta.eval_axis]
    refine ⟨Graded.mul_mem h.1 (x.mem j), ?_⟩
    rintro a _ m rfl
    rw [← T.act_act (b := a + n • x.unit) (Graded.cast h.1) (x.maps j), axis _ _ _ _ (by module), h.2 _ _ _ rfl, toric_mul]
  rw [Theta.mat_apply, diff_apply, map_sum]
  exact sum_congr rfl fun k _ => (key (K.cx.maps p k j)).2 _ _ _ (by simp only [Theta.term]; module)

theorem piMap_top {κ : Type} (L : Submodule (𝒪 E)ᵐᵒᵖ M) : (L.subtype.compLeft κ).range = .pi .univ fun _ => L := by simp [LinearMap.range_compLeft]

variable (𝔓 K) in
theorem eventually_exact (p) : ∀ᶠ n : ℕ in atTop, ∀ {M : Type} [AddCommGroup M] [Module (𝒪 E)ᵐᵒᵖ M] [Module E M] [SMulCommClass E (𝒪 E)ᵐᵒᵖ M] {S : 𝔓.Space M Y} {e z} {u : G} {L},
    𝔓.Fixed e L → (∀ j, z j ∈ (keeps L S.form).deg u) → ∀ a, letI Z := rows K u L (p + 1) a ⊓ (S.diff e z K p).ker; letI B := (rows K u L (p + 2) a).map (S.diff e z K (p + 1))
      B ≤ Z ∧ ((∀ k : ℤ, |k| ≤ n → koszulHomologySize Rk (S.form <| z ·) L u (a + k • u) = 0) → Rk Z B = 0) := by
  obtain ⟨C, N, H⟩ := Theta.small_homology K p
  filter_upwards [eventually_ge_atTop N] with n big M _ _ _ _ S e z u L fixed stable a
  let φ := (S.exists_toric e z).choose
  let ℬ : Graded G (GaussianVarieties.Heart.Toric R r) := ⟨fun d => ⟨⟨⟨{f | ∀ a, ∀ m ∈ L a, S.toric e z f m ∈ L (a + d)}, by simp +contextual [add_mem]⟩, by simp⟩, by simp [toric]⟩, by simp [toric],
    fun h k _ _ i => by simpa [toric, add_assoc] using k _ _ (h _ _ i)⟩
  have axis j m : S.toric e z (1 ⊗ₜ .X j) m = S.form (z j) m := by rw [toric, (S.exists_toric e z).choose_spec.2]; rfl
  let x : ℬ.Axes r := ⟨⊤, u, trivial, (1 ⊗ₜ .X ·), fun j a m i => axis j m ▸ stable j a m i, fun j f =>
    f.inductionOn (motive := Commute _) (fun t _ => (Commute.one_left t).tmul (.all ..)) fun _ _ => .add_right⟩
  let c : Theta.Const R ℬ := ⟨Algebra.TensorProduct.includeLeftRingHom, fun t a m i => by simpa using fixed _ a m i⟩
  let T : ℬ.Mod (𝒪 E)ᵐᵒᵖ := .ofFamily ((RingEquiv.opOp _).symm.toRingHom.comp φ.op) L fun a b _ h m i => add_sub_cancel a b ▸ h a m i
  have act {a b f} (h : f ∈ ℬ.deg (b - a)) m : (T.act a b f m).1 = S.toric e z f m.1 := by simp [T, h]; rfl
  have eq p : (L (a + K.tw p • u)).subtype.compLeft _ ∘ₗ Theta.mat T (Theta.term x K a (p + 1)) (Theta.term x K a p) (c.diff K x p) = S.diff e z K p ∘ₗ (L (a + K.tw (p + 1) • u)).subtype.compLeft _ :=
    LinearMap.ext fun m => funext (mat_eq (T := T) (L · |>.subtype) (fun _ t _ => (act (Graded.cast (c.mem t)) _).trans (toric_const ..)) (fun _ _ j _ k => (act (x.maps j k) _).trans (axis ..)) p a m)
  have inj p : Injective ((L (a + K.tw p • u)).subtype.compLeft (K.cx.V p)) := Subtype.val_injective.comp_left
  rw [rows, rows, ← piMap_top, ← piMap_top, ← Submodule.map_comap_eq, ← LinearMap.ker_comp, ← LinearMap.range_comp, ← eq, ← eq, LinearMap.range_comp,
    LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (inj p)), Rk.map_eq (inj _)]
  refine ⟨Submodule.map_mono (LinearMap.range_le_ker_iff.2 (LinearMap.ext (Theta.Near.dd K x c T p a))), fun h => bot_unique ((H x c Rk T a).trans (mul_eq_zero_of_right _ (bot_unique (iSup₂_le ?_))).le)⟩
  rintro _ ⟨_, rfl, k, l, rfl⟩
  exact ((homology_eq Rk (T := T) (L := L) (L · |>.subtype) (fun _ => Subtype.val_injective) (fun _ => Submodule.range_subtype _) fun _ _ j _ k => (act (x.maps j k) _).trans (axis ..)).trans (h k (by omega))).le

end Arakelov.Current.Infinite.Space
