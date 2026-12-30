import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Lattices
import Gln.GaussianModel.Foundations.Laurent.Series.Basic
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.LinearFunctional

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology
open Ser (C)
open scoped ENNReal

variable {K F R N : Type} [OpField K] [OpField F] [Consts K F] [Ring R] [AddCommGroup N] [Module R N] {m n : ℕ}

scoped instance instConstsSer : Consts K (Ser F) := ⟨C.comp (emb K F)⟩

scoped instance instServesSer [Serves K F] : Serves K (Ser F) := ⟨fun g T x c fix => by
  choose y mem lim using fun n => mem_closure_iff_seq_limit.1 (Ser.dense_series (x n))
  obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × ℕ × ℤ)
  obtain ⟨θ, u, l, h⟩ := Serves.out (K := K) g T (fun k => Ser.coeff (e k).2.2 (y (e k).1 (e k).2.1)) c fix
  refine ⟨θ, u, l, fun n => tendsto_nhds_unique ((lim n).const_mul _) ((((lim n).const_smul g).mul_const _).congr fun m => ?_)⟩
  have a := mem n m
  change g • y n m * C (emb K F θ) = C (emb K F θ) * _
  refine Ser.ext (by is_series) (by is_series) fun i => ?_
  obtain ⟨k, eq⟩ := onto (n, m, i)
  rw [Ser.coeff_C_mul a, Ser.coeff_mul_C (by is_series), Ser.coeff_smul a]; simpa only [eq] using! (h k).symm⟩

variable (F) in
def var : (Ser F)ˣ := Units.map (algebraMap (Scalar (Ser F)) _).toMonoidHom (.mk0 _ Ser.t_ne_zero)

theorem var_comm (x) : Commute (var F : Ser F) x := Algebra.commutes ..

@[simp] theorem smul_var (g : 𝔖) : g • (var F : Ser F) = var F := by simp [var]

variable (F) in
theorem exists_residue : ∃ ρ : Ser F →+ F, (∀ z x, ρ (z * C x) = ρ z * x) ∧ ∀ n : ℤ, ρ (var F ^ n).1 = if n = 0 then 1 else 0 := by
  let _ : Module Fᵐᵒᵖ (Ser F) := .compHom _ (RingHom.op (C (F := F)).toRingHom)
  let S : Submodule Fᵐᵒᵖ (Ser F) := ⟨(Ser.series F).toAddSubmonoid, fun c _ m => (Ser.series F).mul_mem m (show C c.unop ∈ _ from Ser.C_def c.unop ▸ Ser.of_mem_series _)⟩
  obtain ⟨ρ, e⟩ := (Global.Charts.baer (k := F)).extension_property S.subtype S.injective_subtype ⟨⟨(Ser.coeff 0 ·.1), fun _ _ => map_add ..⟩, fun _ z => Ser.coeff_mul_C z.2⟩
  refine ⟨ρ.toAddMonoidHom, fun z x => ρ.map_smul (.op x) z, fun n => ?_⟩
  rw [show (var F ^ n).1 = Ser.of (.single n 1) by rw [Ser.of_single, var, ← map_zpow]; simp [Algebra.smul_def, -map_zpow]]
  exact (LinearMap.congr_fun e ⟨_, Ser.of_mem_series _⟩).trans ((Ser.coeff_of ..).trans (by simp [HahnSeries.coeff_single, eq_comm]))

variable (φ : F →+* Module.End R N)

class Variable : Type 1 where
  Amb : Type
  [group : AddCommGroup Amb]
  [module : Module R Amb]
  induced : Ser F →+* Module.End R Amb
  into (n : ℕ) : N →ₗ[R] Amb
  out (n : ℕ) : Amb →ₗ[R] N
  out_into {m n : ℕ} (v : N) : out m (into n v) = if m = n then v else 0
  C_into {n : ℕ} (x : F) (v : N) : induced (C x) (into n v) = into n (φ x v)
  var_into {m n : ℕ} (v : N) : induced (var F ^ m) (into n v) = into (n + m) v

export Variable (Amb)

instance [Variable φ] : AddCommGroup (Amb φ) := Variable.group

instance [Variable φ] : Module R (Amb φ) := Variable.module

def Variable.Extends (h : Variable φ) : Prop := ∃ L : Module.End R N →+* Module.End R (Amb φ), ∀ x, (∀ a, Commute x (φ a)) →
  (∀ z, Commute (L x) (h.induced z)) ∧ ∀ n, L x ∘ₗ h.into n = h.into n ∘ₗ x

theorem exists_variable : ∃ h : Variable φ, h.Extends := by
  obtain ⟨ρ, linear, residue⟩ := exists_residue F
  refine ⟨{
    Amb := Ser F →+ N
    induced := ⟨⟨⟨fun x => ⟨⟨(·.comp (.mulRight x)), fun _ _ => rfl⟩, fun _ _ => rfl⟩, by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩, by ext; simp, fun _ _ => by ext; simp [mul_add]⟩
    into n := ⟨⟨fun v => .mk' (fun z => φ (ρ (z * var F ^ n)) v) (by simp [add_mul]), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
    out n := ⟨⟨(· (var F ^ (-n : ℤ)).1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    out_into {m n} v := ?_
    C_into {n} x v := by ext z; simp [← ((var_comm (C x)).pow_left n).right_comm, linear]
    var_into {m n} v := by ext z; simp [add_comm n, pow_add, mul_assoc] }, Module.toModuleEnd R (Ser F →+ N),
    fun x c => ⟨fun _ => rfl, fun _ => LinearMap.ext fun v => AddMonoidHom.ext fun _ => LinearMap.congr_fun (c _) v⟩⟩
  change φ (ρ _) v = _
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add, residue]
  by_cases e : m = n <;> simp [neg_add_eq_zero, e]

instance : Nonempty (Variable φ) := (exists_variable φ).nonempty

variable [h : Variable φ]

def induced : Ser F →+* Module.End R (Amb φ) := h.induced

def into (n : ℕ) : N →ₗ[R] Amb φ := h.into n

def out (n : ℕ) : Amb φ →ₗ[R] N := h.out n

variable {φ}

@[simp] theorem out_into (v) : out φ m (into φ n v) = if m = n then v else 0 := h.out_into v

@[simp] theorem C_into (x v) : induced φ (C x) (into φ n v) = into φ n (φ x v) := h.C_into x v

theorem var_into (v) : induced φ (var F ^ m) (into φ n v) = into φ (n + m) v := h.var_into v

variable (φ) in
def graded (X : ℕ → Submodule R N) : Submodule R (Amb φ) := ⨆ n, (X n).map (into φ n)

variable {X Y : ℕ → Submodule R N} {G : Gauge R}

theorem graded_le {Z} : graded φ X ≤ Z ↔ ∀ n, ∀ v ∈ X n, into φ n v ∈ Z := iSup_le_iff.trans (forall_congr' fun _ => Submodule.map_le_iff_le_comap)

theorem into_mem {v} : v ∈ X n → into φ n v ∈ graded φ X := graded_le.1 le_rfl n v

theorem out_mem (n) : graded φ X ≤ (X n).comap (out φ n) := graded_le.2 fun m v k => by by_cases e : n = m <;> simp [e, k]

@[gcongr] theorem graded_mono (l : X ≤ Y) : graded φ X ≤ graded φ Y := iSup_mono fun n => Submodule.map_mono (l n)

theorem graded_sup : graded φ (X ⊔ Y) = graded φ X ⊔ graded φ Y := by simp [graded, iSup_sup_eq]

theorem exists_sum_into {v} (m : v ∈ graded φ X) : ∃ s, ∑ n ∈ s, into φ n (out φ n v) = v := Eventually.exists (f := atTop) <|
  Submodule.iSup_induction (motive := fun v => ∀ᶠ s in atTop, ∑ n ∈ s, into φ n (out φ n v) = v) _ m
    (by rintro n _ ⟨v, -, rfl⟩; exact (eventually_ge_atTop {n}).mono (by simp +contextual [apply_ite (into φ _)])) (by simp)
    fun _ _ p q => (p.and q).mono (by simp +contextual [Finset.sum_add_distrib])

theorem graded_inf : graded φ (X ⊓ Y) = graded φ X ⊓ graded φ Y := (le_inf (graded_mono inf_le_left) (graded_mono inf_le_right)).antisymm fun _ m =>
  (exists_sum_into m.1).elim fun _ e => e ▸ sum_mem fun n _ => into_mem ⟨out_mem n m.1, out_mem n m.2⟩

theorem times_graded (L : Set F) : times (induced φ) (C '' L) (graded φ X) = graded φ (times φ L <| X ·) := by
  simp only [times, graded, iSup_image, Submodule.map_iSup, ← Submodule.map_comp, show ∀ x n, induced φ (C x) ∘ₗ into φ n = into φ n ∘ₗ φ x from fun _ _ => LinearMap.ext (C_into _)]
  simp only [iSup_comm (ι := ℕ)]

theorem gauge_graded_le : G (graded φ X) (graded φ Y) ≤ ∑' n, G (X n) (Y n) :=
  (G.iSup_le_tsum ..).trans (ENNReal.tsum_le_tsum fun n => (G.anti_right (le_iSup (fun n => (Y n).map (into φ n)) n)).trans (G.map_le ..))

theorem gauge_graded (h : ∀ m ≥ n, G (X m) (Y m) = 0) : G (graded φ X) (graded φ Y) = ∑ m ∈ .range n, G (X m) (Y m) := by
  refine (gauge_graded_le.trans (tsum_eq_sum (by simpa using h)).le).antisymm ?_
  rw [Finset.sum_range, ← G.pi]
  refine le_trans (G.mono ?_ (Submodule.map_le_iff_le_comap.2 fun v m => Submodule.mem_pi.2 fun i _ => out_mem (φ := φ) i.1 m))
    (G.map_le (f := .pi fun i : Fin n => out φ i) (graded φ X) (graded φ Y))
  refine Submodule.iSup_map_single.ge.trans (iSup_le ?_)
  rintro i _ ⟨v, m, rfl⟩; exact ⟨_, into_mem m, by ext j; simp [Pi.single_apply, Fin.val_inj]⟩

theorem word_graded (A : Subring F) : word G (induced φ) (A.map C.toRingHom) (graded φ X) = G.closure (graded φ (word G φ A <| X ·)) :=
  (congrArg _ (times_graded (A : Set F))).trans <| (G.closure_mono (graded_mono fun _ => G.le_closure _)).antisymm <|
    closure_le_comap (f := .id) (by rw [Submodule.map_id]; exact bot_unique (gauge_graded_le.trans (by simp [word])))

end FormsAsCovers.Summit.Far.Cone
