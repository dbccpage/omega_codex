import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.AffineWeylGroup
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LocalRings
import Mathlib.Algebra.Order.Archimedean.Real.Basic

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} (y : (ι → ℤ) →+ ℝ) (w : C.AffWeyl) (a : C.AffRoot) (s : C.Node)

def point (ν : ι → ℤ) : (ι → ℤ) →+ ℝ := .mk' (fun μ => (μ ⬝ᵥ ν : ℤ)) (by simp)
def AffWeyl.act : (ι → ℤ) →+ ℝ := point w.shift + y.comp w.lin⁻¹.wt.toAddMonoidHom
def AffRoot.eval : ℝ := a.level - y a.root.wt

@[simp] theorem point_apply (ν μ : ι → ℤ) : point ν μ = (μ ⬝ᵥ ν : ℤ) := rfl
@[simp] theorem AffRoot.eval_neg : (-a).eval y = -a.eval y := by simp [eval]; ring
theorem AffRoot.eval_act : (w • a).eval (w.act y) = a.eval y := by simp [eval, AffWeyl.act]; ring

variable (C) in
theorem exists_alcove : ∃ y : (ι → ℤ) →+ ℝ, ∀ a : C.AffRoot, a.Pos → 0 < a.eval y := by
  obtain ⟨M, h⟩ := AffRoot.exists_height C
  refine ⟨-(M : ℝ)⁻¹ • point C.reg, fun a p => ?_⟩
  have M0 : (0 : ℝ) < M := by
    have p := (h ⟨a.root, 1⟩).1 (.inl one_pos)
    have q := (h ⟨-a.root, 1⟩).1 (.inl one_pos)
    simp at p q ⊢; omega
  convert div_pos (Int.cast_pos.2 ((h a).1 p)) M0
  simp [AffRoot.eval]; field_simp

theorem Node.exists_point : ∃ y : (ι → ℤ) →+ ℝ, s.aff.eval y = 0 ∧ ∀ a : C.AffRoot, 0 < a.eval y ↔ a.Pos ∧ a ≠ s.aff := by
  obtain ⟨y, h⟩ := exists_alcove C
  obtain ⟨x, e⟩ : ∃ x, ∀ a : C.AffRoot, a.eval x = (a.eval y + (s.refl • a).eval y) / 2 :=
    ⟨(2⁻¹ : ℝ) • (y + s.refl.act y), fun a => by rw [← AffRoot.eval_act y s.refl (s.refl • a), AffRoot.refl_refl]; simp [AffRoot.eval]; ring⟩
  have z : s.aff.eval x = 0 := by simp [e]
  have key (a : C.AffRoot) (p : a.Pos) (ne : a ≠ s.aff) : 0 < a.eval x := e a ▸ half_pos (add_pos (h a p) (h _ (s.smul_pos a p ne)))
  refine ⟨x, z, fun a => ⟨fun l => ⟨by_contra fun p => ?_, fun f => l.ne' (f ▸ z)⟩, fun p => key a p.1 p.2⟩⟩
  have : 0 ≤ (-a).eval x := by by_cases f : -a = s.aff; exacts [(f ▸ z).ge, (key _ (AffRoot.neg_pos.2 p) f).le]
  simp at this; linarith

def Node.point : (ι → ℤ) →+ ℝ := s.exists_point.choose

theorem Node.eval_point : s.aff.eval s.point = 0 := s.exists_point.choose_spec.1
theorem Node.eval_pos {a : C.AffRoot} : 0 < a.eval s.point ↔ a.Pos ∧ a ≠ s.aff := s.exists_point.choose_spec.2 a
end ArthurParameters.Cartan

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)

theorem exists_mul_of_conj {Γ : Type} [Group Γ] {N H : Subgroup Γ} (h : ∀ g ∈ H, ∀ u ∈ N, g * u * g⁻¹ ∈ N) {g} (m : g ∈ N ⊔ H) :
    ∃ u ∈ N, ∃ k ∈ H, u * k = g := by
  rwa [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N H fun g m u =>
    ⟨h g m u, fun p => by simpa [mul_assoc] using h _ (inv_mem m) _ p⟩] at m

structure Disc (Δ L : Type) [CommRing Δ] [CommRing L] [Algebra Δ L] where
  t : Δ
  τ : Lˣ
  map_t : algebraMap Δ L t = τ
  injective : Function.Injective (algebraMap Δ L)
  isUnit (c : Δ) : IsUnit (1 + t * c)

variable {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L)

namespace Disc
variable {j k : ℤ} {c d : L}

def pow (k : ℤ) : AddSubgroup L := (Submodule.span Δ {(D.τ ^ k).1}).toAddSubgroup

theorem mem_pow : c ∈ D.pow k ↔ ∃ d, (D.τ ^ k).1 * algebraMap Δ L d = c := by simp [pow, Submodule.mem_span_singleton, Algebra.smul_def, mul_comm]
theorem map_mem (c) : algebraMap Δ L c ∈ D.pow 0 := by simp [mem_pow]
theorem one_mem : 1 ∈ D.pow 0 := by simpa using D.map_mem 1
theorem zpow_mem (k) : (D.τ ^ k).1 ∈ D.pow k := Submodule.mem_span_singleton_self _

theorem mul_map_mem (m : ℕ) {c} : (D.τ ^ k).1 * algebraMap Δ L c ∈ D.pow (k + m) ↔ D.t ^ m ∣ c :=
  D.mem_pow.trans (exists_congr fun d => by rw [← D.injective.eq_iff]; simp [_root_.zpow_add, mul_assoc, D.map_t, eq_comm])

theorem map_mem_iff (m : ℕ) {c} : algebraMap Δ L c ∈ D.pow m ↔ D.t ^ m ∣ c := by simpa using D.mul_map_mem (k := 0) m (c := c)

theorem pow_anti (h : j ≤ k) : D.pow k ≤ D.pow j := fun c m => by
  obtain ⟨⟨i, rfl⟩, d, rfl⟩ := And.intro (Int.le.dest h) (D.mem_pow.1 m)
  exact D.mem_pow.2 ⟨D.t ^ i * d, by simp [_root_.zpow_add, mul_assoc, D.map_t]⟩

theorem mul_mem {m} (p : c ∈ D.pow j) (q : d ∈ D.pow k) (h : m ≤ j + k := by omega) : c * d ∈ D.pow m := by
  obtain ⟨⟨c, rfl⟩, d, rfl⟩ := And.intro (D.mem_pow.1 p) (D.mem_pow.1 q)
  exact D.pow_anti h (D.mem_pow.2 ⟨c * d, by simp [_root_.zpow_add]; ring⟩)

def gauge (φ : (ι → ℤ) → ℤ) (h : ∀ μ μ', φ (μ + μ') ≤ φ μ + φ μ') : Gauge ι L := ⟨fun μ => D.pow (φ μ), fun p q => D.mul_mem p q (h _ _)⟩

def ge (y : (ι → ℤ) →+ ℝ) : Gauge ι L := D.gauge (⌈y ·⌉) (by simp [Int.ceil_add_le])
def gt (y : (ι → ℤ) →+ ℝ) : Gauge ι L := D.gauge (⌊y ·⌋ + 1) fun μ μ' => by have := Int.le_floor_add_floor (y μ) (y μ'); simp only [map_add]; omega

theorem ge_acts (y : (ι → ℤ) →+ ℝ) : (D.ge y).Acts (D.gt y) := fun {μ μ'} _ _ p q => D.mul_mem p q <| by
  refine Int.add_one_le_iff.2 (Int.floor_lt.2 ?_)
  simpa using add_lt_add_of_le_of_lt (Int.le_ceil (y μ)) (Int.lt_floor_add_one (y μ'))

theorem small {φ : (ι → ℤ) → ℤ} {h} (p : 0 < φ 0) : ∀ c ∈ D.gauge φ h 0, ∃ d ∈ (D.gauge φ h).order 0, (1 + c) * d = 1 := fun c m => by
  obtain ⟨c, rfl⟩ := D.mem_pow.1 (D.pow_anti (j := 1) p m)
  obtain ⟨d, e⟩ := (D.isUnit c).exists_right_inv
  exact ⟨algebraMap Δ L d, fun _ _ q => D.mul_mem (D.map_mem d) q (by simp), by simpa [D.map_t] using congr(algebraMap Δ L $e)⟩

abbrev res : Δ →+* Δ ⧸ Ideal.span {D.t} := Ideal.Quotient.mk _

theorem res_eq_zero {c} : D.res c = 0 ↔ D.t ∣ c := Ideal.Quotient.eq_zero_iff_dvd _ _

theorem exists_unit_lift (z : (Δ ⧸ Ideal.span {D.t})ˣ) : ∃ u : Δˣ, Units.map D.res u = z := by
  obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (Ideal.Quotient.mk_surjective z.1) (Ideal.Quotient.mk_surjective z⁻¹.1)
  obtain ⟨k, h⟩ := (D.res_eq_zero (c := c * d - 1)).1 (by simp [e, f])
  exact ⟨(isUnit_of_mul_isUnit_left (sub_eq_iff_eq_add'.1 h ▸ D.isUnit k)).unit, Units.ext e⟩
end Disc

def hyper : Subgroup (GL n L) := G.group (D.gauge (fun _ => 0) (by simp))
def I : Subgroup (GL n L) := G.group (D.gauge (if 0 ≤ · ⬝ᵥ C.reg then 0 else 1) fun _ _ => by simp only [add_dotProduct]; omega)
def ProUnipotentIwahori : Subgroup (GL n L) := G.group (D.gauge (if 0 < · ⬝ᵥ C.reg then 0 else 1) fun _ _ => by simp only [add_dotProduct]; omega)
def parahoric (s : C.Node) : Subgroup (GL n L) := G.group (D.ge s.point)
def radical (s : C.Node) : Subgroup (GL n L) := G.group (D.gt s.point)

def affTorus (_ : Disc Δ L) : (ι → Δˣ) →* GL n L := (GeneralLinearGroup.map (algebraMap Δ L)).comp G.torus
def affineRootSL2 (a : C.AffRoot) : SL(2, Δ) →* GL n L :=
  (G.sl a.root).comp ((SL2.twist (D.τ ^ a.level)).comp (Matrix.SpecialLinearGroup.map (algebraMap Δ L)))

variable (s : C.Node) (a : C.AffRoot) {φ : (ι → ℤ) → ℤ} {hφ : ∀ μ μ', φ (μ + μ') ≤ φ μ + φ μ'}

theorem affTorus_eq (z) : G.affTorus D z = G.torus fun i => Units.map (algebraMap Δ L) (z i) := G.map_torus _ z
theorem affineRootSL2_upper (c) : G.affineRootSL2 D a (SL2.upper c) = G.x a.root ((D.τ ^ a.level).1 * algebraMap Δ L c) := by simp [affineRootSL2, x]
theorem affineRootSL2_lower (c) : G.affineRootSL2 D a (SL2.lower c) = G.affineRootSL2 D (-a) (SL2.upper c) := by simp [affineRootSL2, sl_lower, x]
theorem affineRootSL2_diag (z) : G.affineRootSL2 D a (SL2.diag z) = G.affTorus D fun i => z ^ a.root.co i := by simp [affineRootSL2, sl_diag, affTorus_eq, cochar_eq]
theorem affineRootSL2_mem_scheme (m) : G.affineRootSL2 D a m ∈ G.scheme L := G.sl_mem _ _

theorem affTorus_mul_affineRootSL2 (a : C.AffRoot) (z m) :
    G.affTorus D z * G.affineRootSL2 D a m = G.affineRootSL2 D a (SL2.twist (char a.root.wt z) m) * G.affTorus D z := by
  simp [affTorus_eq, affineRootSL2, torus_mul_sl, SL2.map_twist, SL2.twist_twist, map_char, mul_comm (D.τ ^ a.level)]

theorem upper_mem (h : φ a.root.wt ≤ a.level) (c) : G.affineRootSL2 D a (SL2.upper c) ∈ G.group (D.gauge φ hφ) := by
  rw [affineRootSL2_upper, x_mem_group]; exact D.pow_anti h (D.mem_pow.2 ⟨c, rfl⟩)

theorem hyper_eq : G.hyper D = (G.scheme Δ).map (GeneralLinearGroup.map (algebraMap Δ L)) := by
  refine le_antisymm (fun g m => ?_) (Subgroup.map_le_iff_le_comap.2 fun g m => (G.mem_group D.one_mem).2 ⟨G.map_mem_scheme _ m, fun _ _ => D.map_mem _⟩)
  obtain ⟨X, e⟩ : ∃ X : Matrix n n Δ, (algebraMap Δ L).mapMatrix X = g := by
    choose X e using fun a b => D.mem_pow.1 (((G.mem_group D.one_mem).1 m).2 a b)
    exact ⟨of X, by ext a b; simpa using e a b⟩
  have d : X.det = 1 := D.injective (by rw [RingHom.map_det, e, G.det_eq_one m.1, map_one])
  have f : GeneralLinearGroup.map (algebraMap Δ L) (.mk'' X (d ▸ isUnit_one)) = g := Units.ext e
  exact ⟨_, G.mem_scheme_of_map _ D.injective (f ▸ m.1), f⟩

theorem map_mem_ite {p : (ι → ℤ) → Prop} [DecidablePred p] {h h' g} :
    GeneralLinearGroup.map (algebraMap Δ L) g ∈ G.group (D.gauge (if p · then 0 else 1) h) ↔
      g ∈ G.scheme Δ ∧ GeneralLinearGroup.map D.res g ∈ G.group (.only p h') := by
  have e {S : Type} [CommRing S] (f : Δ →+* S) (a b) : ((GeneralLinearGroup.map f g).1 - 1) a b = f ((g.1 - 1) a b) := by simp [one_apply]
  have : G.Fits (D.gauge _ h) ((GeneralLinearGroup.map (algebraMap Δ L) g).1 - 1) ↔ G.Fits (.only p h') ((GeneralLinearGroup.map D.res g).1 - 1) :=
    forall₂_congr fun a b => by
      rw [e, e, Gauge.mem_only, D.res_eq_zero, ← pow_one D.t, ← D.map_mem_iff]
      generalize (g.1 - 1) a b = c
      by_cases k : p (G.wt a - G.wt b) <;> simp [Disc.gauge, k, D.map_mem]
  exact ⟨fun m => have k := G.mem_scheme_of_map _ D.injective m.1; ⟨k, G.map_mem_scheme _ k, this.1 m.2⟩, fun m => ⟨G.map_mem_scheme _ m.1, this.2 m.2.2⟩⟩

theorem map_mem_I {g} : GeneralLinearGroup.map (algebraMap Δ L) g ∈ G.I D ↔ g ∈ G.scheme Δ ∧ GeneralLinearGroup.map D.res g ∈ G.P _ C.reg := G.map_mem_ite D
theorem map_mem_proUnipotentIwahori {g} : GeneralLinearGroup.map (algebraMap Δ L) g ∈ G.ProUnipotentIwahori D ↔ g ∈ G.scheme Δ ∧ GeneralLinearGroup.map D.res g ∈ G.U _ C.reg :=
  G.map_mem_ite D

theorem I_le_hyper : G.I D ≤ G.hyper D := G.group_mono fun _ => D.pow_anti (by dsimp only; omega)
theorem proUnipotentIwahori_le : G.ProUnipotentIwahori D ≤ G.I D := G.group_mono fun _ => D.pow_anti (by dsimp only; omega)
theorem affTorus_mem (z) : G.affTorus D z ∈ G.I D := (G.map_mem_I D).2 ⟨G.points_le_scheme (G.torus_mem z), by rw [map_torus]; exact G.torus_mem_P _ _⟩

theorem upper_mem_proUnipotentIwahori {a : C.AffRoot} (p : a.Pos) (c) : G.affineRootSL2 D a (SL2.upper c) ∈ G.ProUnipotentIwahori D :=
  G.upper_mem D a (by unfold AffRoot.Pos Root.Pos at p; omega) c

theorem mem_I {g} : g ∈ G.I D ↔ ∃ u ∈ G.ProUnipotentIwahori D, ∃ z, g = u * G.affTorus D z := by
  refine ⟨fun m => ?_, fun ⟨u, p, z, e⟩ => e ▸ mul_mem (G.proUnipotentIwahori_le D p) (G.affTorus_mem D z)⟩
  obtain ⟨g, k, rfl⟩ := G.hyper_eq D ▸ G.I_le_hyper D m
  obtain ⟨u, p, y, e⟩ := (G.mem_P _ C.isRegular_reg).1 ((G.map_mem_I D).1 m).2
  choose z f using fun i => D.exists_unit_lift (y i)
  exact ⟨_, (G.map_mem_proUnipotentIwahori D).2 ⟨(G.scheme Δ).mul_mem k (inv_mem (G.points_le_scheme (G.torus_mem z))), by simpa [e, map_torus, f]⟩, z, by simp [affTorus]⟩

theorem conj_mem_proUnipotentIwahori {g u} (hg : g ∈ G.I D) (hu : u ∈ G.ProUnipotentIwahori D) : g * u * g⁻¹ ∈ G.ProUnipotentIwahori D :=
  G.conj_mem_group (fun p q => D.mul_mem p q (by simp only [add_dotProduct]; omega)) hg hu

theorem torus_mem_gauge (k : ℕ) (e : φ 0 = k) {y} : G.torus y ∈ G.group (D.gauge φ hφ) ↔ ∃ z : ι → Δˣ, (∀ i, D.t ^ k ∣ z i - 1) ∧ G.affTorus D z = G.torus y := by
  let K := (Units.map (Ideal.Quotient.mk (.span {D.t ^ k})).toMonoidHom).ker
  have mem (z : Δˣ) : z ∈ K ↔ D.t ^ k ∣ z - 1 := by simp [K, Units.ext_iff, ← Ideal.Quotient.eq_zero_iff_dvd, sub_eq_zero]
  refine ⟨fun m => ?_, fun ⟨z, h, f⟩ => ?_⟩
  · have key {y} (m : G.torus y ∈ G.group (D.gauge φ hφ)) (a) : ∃ c, D.t ^ k ∣ c - 1 ∧ algebraMap Δ L c = char (G.wt a) y := by
      obtain ⟨c, f⟩ := D.mem_pow.1 (m.2 a a)
      exact ⟨D.t ^ k * c + 1, by simp, by simpa [e, coe_torus, D.map_t, eq_sub_iff_add_eq] using f⟩
    choose z p q using fun i => G.char_mem (z := y) (K.map (Units.map (algebraMap Δ L))) (fun a => by
      obtain ⟨⟨c, p, e⟩, d, -, f⟩ := And.intro (key m a) (key (y := y⁻¹) (by simpa) a)
      exact ⟨.mkOfMulEqOne c d (D.injective (by simp [e, f])), (mem _).2 p, Units.ext e⟩) (Pi.single i 1)
    exact ⟨z, fun i => (mem _).1 (p i), by simp [affTorus_eq, q]⟩
  · rw [← f, affTorus_eq]
    exact G.torus_mem_group fun a => by
      simpa [← map_char, Disc.gauge, e] using (D.map_mem_iff k).2 ((mem (char (G.wt a) z)).1 (K.prod_mem fun i _ => zpow_mem ((mem _).2 (h i)) _))

theorem affTorus_injective : Function.Injective (G.affTorus D) := (map_injective' D.injective).comp G.torus_injective

theorem affTorus_mem_gauge (k : ℕ) (e : φ 0 = k) {z} : G.affTorus D z ∈ G.group (D.gauge φ hφ) ↔ ∀ i, D.t ^ k ∣ z i - 1 := by
  rw [affTorus_eq, G.torus_mem_gauge D k e, ← G.affTorus_eq D]; simp [(G.affTorus_injective D).eq_iff]

theorem affTorus_mem_proUnipotentIwahori {z} : G.affTorus D z ∈ G.ProUnipotentIwahori D ↔ ∀ i, D.t ∣ z i - 1 := (G.affTorus_mem_gauge D 1 (by simp)).trans (by simp)

theorem exists_toTorus : ∃ χ : G.I D →* ι → (Δ ⧸ Ideal.span {D.t})ˣ,
    ∀ (g : G.I D), ∀ u ∈ G.ProUnipotentIwahori D, ∀ z, g = u * G.affTorus D z → ∀ i, (χ g i).1 = D.res (z i) := by
  choose v p y e using fun g : G.I D => (G.mem_I D).1 g.2
  have key (g : G.I D) (u) (q : u ∈ G.ProUnipotentIwahori D) (z) (f : g = u * G.affTorus D z) (i) : D.res (y g i) = D.res (z i) := by
    have : G.affTorus D (y g * z⁻¹) ∈ G.ProUnipotentIwahori D := by rw [← mul_mem_cancel_left (p g), map_mul, ← mul_assoc, ← e, f]; simpa
    simpa [sub_mul, sub_eq_zero] using D.res_eq_zero.2 (((G.affTorus_mem_proUnipotentIwahori D).1 this i).mul_right (z i))
  refine ⟨.mk' (fun g i => Units.map D.res.toMonoidHom (y g i)) fun g h => funext fun i => Units.ext ?_, key⟩
  refine (key _ _ (mul_mem (p g) (G.conj_mem_proUnipotentIwahori D (G.affTorus_mem D (y g)) (p h))) (y g * y h) ?_ i).trans (map_mul _ _ _)
  exact congr($(e g) * $(e h)).trans (by simp [mul_assoc])

def toTorus : G.I D →* ι → (Δ ⧸ Ideal.span {D.t})ˣ := (G.exists_toTorus D).choose

theorem toTorus_eq {g : G.I D} {u z} (hu : u ∈ G.ProUnipotentIwahori D) (e : g = u * G.affTorus D z) (i) :
    (G.toTorus D g i).1 = Ideal.Quotient.mk _ (z i).1 := (G.exists_toTorus D).choose_spec g u hu z e i

theorem factor_I (G : Chevalley C n) (ν) (D : Disc Δ L) (r : C.IsRegular ν) {g} (h : g ∈ G.I D) :
    ∃ u ∈ G.U L (-ν) ⊓ G.ProUnipotentIwahori D, ∃ z, ∃ u' ∈ G.U L ν ⊓ G.ProUnipotentIwahori D, g = u * G.affTorus D z * u' := by
  obtain ⟨g, m, y, rfl⟩ := (G.mem_I D).1 h
  obtain ⟨u, p, z, t, u', q, rfl⟩ := G.factor r (D.small (by simp)) m
  obtain ⟨z', -, e⟩ := (G.torus_mem_gauge D 1 (by simp)).1 t
  exact ⟨u, p, z' * y, _, ⟨G.conj_mem_U ν (G.map_mem_P ν (algebraMap Δ L) (G.torus_mem_P ν y⁻¹)) q.1, G.conj_mem_proUnipotentIwahori D (G.affTorus_mem D y⁻¹) q.2⟩,
    by simp [← e, affTorus, mul_assoc]⟩

theorem gauge_le (e : φ 0 = 1) {H : Subgroup (GL n L)} (t : ∀ z : ι → Δˣ, (∀ i, D.t ^ 1 ∣ z i - 1) → G.affTorus D z ∈ H)
    (x : ∀ α c, G.affineRootSL2 D ⟨α, φ α.wt⟩ (SL2.upper c) ∈ H) : G.group (D.gauge φ hφ) ≤ H :=
  G.group_le (D.small (by omega)) (fun _ m => have ⟨z, p, f⟩ := (G.torus_mem_gauge D 1 e).1 m; f ▸ t z p)
    fun α c m => by obtain ⟨c, rfl⟩ := D.mem_pow.1 m; simpa only [affineRootSL2_upper] using x α c

theorem radical_le : G.radical D s ≤ G.ProUnipotentIwahori D := G.gauge_le D (by simp) (by simp [affTorus_mem_proUnipotentIwahori]) fun α =>
  G.upper_mem_proUnipotentIwahori D (s.eval_pos.1 (by simp [AffRoot.eval])).1

theorem affineRootSL2_mem_parahoric (m) : G.affineRootSL2 D s.aff m ∈ G.parahoric D s := by
  have e := (sub_eq_zero.1 s.eval_point).symm
  refine G.sl_mem_group _ (by simpa [Disc.ge, Disc.gauge] using D.one_mem) ?_ ?_ ?_ <;> simp [Disc.ge, Disc.gauge, D.mem_pow, e, Int.ceil_neg]

theorem exists_radical {g} (h : g ∈ G.ProUnipotentIwahori D) : ∃ u ∈ G.radical D s, ∃ c, g = u * G.affineRootSL2 D s.aff (SL2.upper c) := by
  let X : Multiplicative Δ →* GL n L := .mk' (fun c => G.affineRootSL2 D s.aff (SL2.upper c.toAdd)) (by simp [SL2.upper_add])
  suffices g ∈ G.radical D s ⊔ X.range by
    obtain ⟨u, p, _, ⟨c, rfl⟩, e⟩ := exists_mul_of_conj (by rintro _ ⟨c, rfl⟩ u; exact G.conj_mem_group (D.ge_acts _) (G.affineRootSL2_mem_parahoric D s _)) this
    exact ⟨u, p, c, e.symm⟩
  refine G.gauge_le D (by simp) (fun z p => Subgroup.mem_sup_left ((G.affTorus_mem_gauge D 1 (by simp)).2 p)) (fun α c => ?_) h
  have p : AffRoot.Pos ⟨α, if 0 < α.wt ⬝ᵥ C.reg then 0 else 1⟩ := by simp only [AffRoot.Pos, Root.Pos]; omega
  generalize AffRoot.mk α _ = a at *
  obtain rfl | ne := eq_or_ne a s.aff
  · exact Subgroup.mem_sup_right ⟨c, rfl⟩
  · exact Subgroup.mem_sup_left (G.upper_mem D a (Int.floor_lt.2 (sub_pos.1 (s.eval_pos.2 ⟨p, ne⟩))) c)

theorem I_le_parahoric : G.I D ≤ G.parahoric D s := fun g m => by
  obtain ⟨g, p, z, rfl⟩ := (G.mem_I D).1 m
  obtain ⟨u, q, c, rfl⟩ := G.exists_radical D s p
  exact mul_mem (mul_mem (G.group_mono (F' := D.ge _) (fun _ => D.pow_anti (Int.ceil_le_floor_add_one _)) q) (G.affineRootSL2_mem_parahoric D s _))
    ((G.affTorus_mem_gauge D 0 (by simp)).2 (by simp))

theorem conj_mem_radical {g u} (hg : g ∈ G.I D ⊔ (G.affineRootSL2 D s.aff).range) (hu : u ∈ G.radical D s) : g * u * g⁻¹ ∈ G.radical D s :=
  G.conj_mem_group (D.ge_acts _) (sup_le (G.I_le_parahoric D s) (by rintro _ ⟨m, rfl⟩; exact G.affineRootSL2_mem_parahoric D s m) hg) hu

theorem affineRootSL2_mem_iwahori_iff {m} : G.affineRootSL2 D s.aff m ∈ G.I D ↔ D.t ∣ m 1 0 := by
  have up (c) := G.proUnipotentIwahori_le D (G.upper_mem_proUnipotentIwahori D s.pos c)
  have level : (if 0 ≤ (-s.aff).root.wt ⬝ᵥ C.reg then 0 else 1) = (-s.aff).level + (1 : ℕ) := by
    obtain i | ⟨θ, h⟩ := s
    exacts [by simp [Node.aff, C.A_reg_pos], by simpa [Node.aff] using le_of_lt h.pos]
  have key {m : SL(2, Δ)} (u : IsUnit (m 0 0)) : G.affineRootSL2 D s.aff m ∈ G.I D ↔ D.t ∣ m 1 0 := by
    conv_lhs => rw [SL2.gauss u.unit (m := m) rfl]
    rw [map_mul, map_mul, mul_mem_cancel_right (up _), affineRootSL2_diag, mul_mem_cancel_right (G.affTorus_mem D _), affineRootSL2_lower, affineRootSL2_upper, I, x_mem_group]
    simp only [Disc.gauge, level, D.mul_map_mem, pow_one, Units.dvd_mul_right]
  refine ⟨fun h => (key ?_).1 h, fun h => (key ?_).2 h⟩
  swap
  · obtain ⟨c, e⟩ := h
    exact isUnit_of_mul_isUnit_left (y := m 1 1) (by convert D.isUnit (m 0 1 * c); linear_combination SL2.det_eq m + m 0 1 * e)
  obtain ⟨a, pos⟩ : ∃ a, 0 < G.wt a ⬝ᵥ s.aff.root.co := by
    by_contra! no; exact s.aff.root.co_ne_zero (neg_eq_zero.1 (G.eq_zero_of_nonneg (by simpa)))
  obtain ⟨c, e⟩ : ∃ c, G.affineRootSL2 D s.aff m a a = algebraMap Δ L (m 0 0 * c) := by
    have := congr($((G.triple s.aff.root).diag_mul_sl (z := fun a => (D.τ ^ s.aff.level) ^ ((G.triple s.aff.root).h a / 2)) (u := D.τ ^ s.aff.level)
      (fun a b ne => by rw [← _root_.zpow_one_add]; have := Triple.wt_e _ a b ne; congr 1; omega)
      (fun a b ne => by rw [eq_inv_mul_iff_mul_eq, ← _root_.zpow_one_add]; have := Triple.wt_f _ a b ne; congr 1; omega) (m.map (algebraMap Δ L))).1 a a)
    simp only [Units.val_mul, coe_diagGL, diagonal_mul, Matrix.mul_diagonal] at this
    rw [mul_comm, Units.mul_left_inj, Triple.coe_sl, ← Triple.map_mat] at this
    obtain ⟨c, e⟩ : m 0 0 ∣ (G.triple s.aff.root).mat m a a := by
      simp only [Triple.mat, Triple.mean, of_apply, add_sub_cancel, (G.isTriple _).h, pos.le, ↓reduceIte]
      exact (dvd_pow_self _ (by omega)).mul_right _
    exact ⟨c, e ▸ this.symm⟩
  obtain ⟨u, p, z, f⟩ := (G.mem_I D).1 h
  obtain ⟨d, k⟩ := D.mem_pow.1 (p.2 a a)
  refine isUnit_of_mul_isUnit_left (y := c) ?_
  convert (D.isUnit d).mul (char (G.wt a) z).isUnit using 1
  simp at k
  exact D.injective (by rw [← e, f]; simp [affTorus_eq, coe_torus, D.map_t, k, ← map_char])

theorem iwahori_mul_affineRootSL2 {u} (hu : u ∈ G.ProUnipotentIwahori D) : ∃ c, ∀ z m, ∃ u' ∈ G.radical D s,
    u * G.affTorus D z * G.affineRootSL2 D s.aff m = G.affineRootSL2 D s.aff (SL2.upper c * SL2.twist (char s.aff.root.wt z) m) * (u' * G.affTorus D z) := by
  obtain ⟨v, p, c, rfl⟩ := G.exists_radical D s hu
  exact ⟨c, fun z m => ⟨_, G.conj_mem_group (D.ge_acts _) (G.affineRootSL2_mem_parahoric D s (SL2.upper c * SL2.twist (char s.aff.root.wt z) m)⁻¹) p,
    by simp [mul_assoc, affTorus_mul_affineRootSL2]⟩⟩

end ArthurParameters.Chevalley
