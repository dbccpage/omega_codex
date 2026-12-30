import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Wreath.CorestrictionRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
noncomputable section
namespace ArtinSoluble.L.Purity₂.WreathDefect
open PadicInt
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {Γ A A' ι : Type} [Group Γ] [CommRing A] [CommRing A'] [Fintype ι] {D E : Subgroup Γ} {g l γ : Γ}

def Hom (D : Subgroup Γ) (f : Γ → A) : Prop := ∀ a ∈ D, ∀ b ∈ D, f (a * b) = f a + f b

namespace Hom
variable {f : Γ → A} (h : Hom D f)
include h
def toHom : D →* Multiplicative A := .mk' (fun g => .ofAdd (f g)) fun a b => h a a.2 b b.2
theorem one : f 1 = 0 := h.toHom.map_one
theorem inv (m : g ∈ D) : f g⁻¹ = -f g := h.toHom.map_inv ⟨g, m⟩
theorem pow (m : g ∈ D) (n : ℕ) : f (g ^ n) = n * f g := (h.toHom.map_pow ⟨g, m⟩ n).trans (nsmul_eq_mul n (f g))
theorem mul_pow (k : l ∈ D) (m : g ∈ D) (n : ℕ) : f (l * g ^ n) = f l + n * f g := by rw [h _ k _ (pow_mem m n), h.pow m]
theorem conj (k : l ∈ D) (m : g ∈ D) : f (l * g * l⁻¹) = f g := by rw [h _ (mul_mem k m) _ (inv_mem k), h _ k _ m, h.inv k]; ring
theorem mono (le : E ≤ D) : Hom E f := fun a x b y => h a (le x) b (le y)
theorem map (φ : A →+* A') : Hom D fun g => φ (f g) := fun a x b y => by simp [h a x b y]
def ker : Subgroup Γ := .ofDiv {g | g ∈ D ∧ f g = 0} ⟨1, D.one_mem, h.one⟩ fun x a y b =>
  ⟨mul_mem a.1 (inv_mem b.1), by simp [h _ a.1 _ (inv_mem b.1), h.inv b.1, a.2, b.2]⟩
theorem mem_ker : g ∈ h.ker ↔ g ∈ D ∧ f g = 0 := .rfl
theorem galois : Galois h.ker D := ⟨fun _ m => m.1, fun _ k _ m => ⟨mul_mem (mul_mem k m.1) (inv_mem k), (h.conj k m.1).trans m.2⟩⟩
theorem sub_mul {f' : Γ → A} (k : Hom D f') (t : A) : Hom D fun g => f g - t * f' g := fun a x b y => by simp only [h a x b y, k a x b y]; ring
end Hom

theorem hom_zero : Hom D fun _ => (0 : A) := fun _ _ _ _ => (add_zero _).symm

theorem Hom.step {f k : Γ → ZMod p} (hf : Hom D f) (hk : Hom D k) (H : ∀ g ∈ hk.ker, f g = 0) : ∃ t, ∀ g ∈ D, f g - t * k g = 0 := by
  by_cases! z : ∀ g ∈ D, k g = 0
  · exact ⟨0, fun g m => by simp [H g ⟨m, z g m⟩]⟩
  obtain ⟨l, hl, n⟩ := z
  refine ⟨f l / k l, fun g m => ?_⟩
  rw [← H (g * l ^ (-k g / k l).val) ⟨mul_mem m (pow_mem hl _), by simp [hk.mul_pow m hl, n]⟩, hf.mul_pow m hl, ZMod.natCast_zmod_val]; ring

theorem isUnit_of_red {x : ℤ_[p]} (h : toZMod x ≠ 0) : IsUnit x := by rwa [Ne, ← RingHom.mem_ker, ker_toZMod, IsLocalRing.notMem_maximalIdeal] at h

theorem exists_nat (x : ℤ_[p]) (n : ℕ) : ∃ m : ℕ, (p : ℤ_[p]) ^ n ∣ x + m :=
  ⟨(-x).appr n, by rw [← dvd_neg, neg_add']; exact Ideal.mem_span_singleton.1 (appr_spec n (-x))⟩

theorem Hom.exchange {f : Γ → ℤ_[p]} {ρ : Γ → ZMod p} (hf : Hom D f) (hρ : Hom D ρ) (le : E ≤ D) (hl : l ∈ E) (z : ρ l = 0) (ne : toZMod (f l) ≠ 0)
    (m : g ∈ E) (n : ℕ) : ∃ x ∈ E, (p : ℤ_[p]) ^ n ∣ f x ∧ ρ x = ρ g := by
  obtain ⟨c, e⟩ := (isUnit_of_red ne).dvd (a := f g)
  obtain ⟨k, d⟩ := exists_nat c n
  exact ⟨g * l ^ k, mul_mem m (pow_mem hl k), d.trans ⟨f l, by rw [hf.mul_pow (le m) (le hl), e]; ring⟩, by simp [hρ.mul_pow (le m) (le hl), z]⟩

def Many (D : Subgroup Γ) (P : (Γ → ℤ_[p]) → Prop) : Prop := ∃ g : Fin 6 → D, ∀ t : Fin 6 → ZMod p, ∃ B, Hom D B ∧ P B ∧ ∀ i, toZMod (B (g i)) = t i

theorem Many.avoid {P : (Γ → ℤ_[p]) → Prop} (h : Many D P) {ρ : Fin p × Fin p → Γ → ZMod p} {a c : Γ → ZMod p} (hρ : ∀ i, Hom D (ρ i)) (ha : Hom D a) (hc : Hom D c) :
    ∃ B, Hom D B ∧ P B ∧ ∀ i, ∃ g ∈ ha.ker ⊓ hc.ker, ρ i g = 0 ∧ toZMod (B g) ≠ 0 := by
  obtain ⟨g, h⟩ := h
  by_contra! n
  have := Fintype.card_le_of_surjective (fun (z : (Fin p × Fin p) × (Fin 3 → ZMod p)) j => z.2 0 * ρ z.1 (g j) + z.2 1 * c (g j) + z.2 2 * a (g j)) fun t => by
    obtain ⟨B, hB, P, e⟩ := h t
    obtain ⟨i, k⟩ := n B hB P
    have hB := hB.map toZMod
    have le : ha.ker ⊓ hc.ker ≤ D := fun _ m => m.1.1
    obtain ⟨x, k⟩ := (hB.mono le).step ((hρ i).mono le) fun g m => k g m.1 m.2
    obtain ⟨y, k⟩ := ((hB.sub_mul (hρ i) x).mono ha.galois.1).step (hc.mono ha.galois.1) fun g m => k g ⟨m.1, m.1.1, m.2⟩
    obtain ⟨z, k⟩ := ((hB.sub_mul (hρ i) x).sub_mul hc y).step ha k
    exact ⟨(i, ![x, y, z]), funext fun j => by simp; linear_combination e j - k _ (g j).2⟩
  have l := Nat.pow_lt_pow_succ (n := 5) hp.out.one_lt
  simp at this; exact l.not_ge (this.trans_eq (by ring))

variable (p) in
theorem exists_test {C : Type} [Field C] {r : Γ → Cˣ} (hr : IsChar D r) (ne : ∃ g ∈ D, r g ≠ 1) : ∃ ρ : Γ → ZMod p, Hom D ρ ∧
    ∀ m : ℕ, (∀ g ∈ D, r (g ^ p ^ m) = 1) → (∃ g ∈ D, ρ g ≠ 0) ∧ ∀ g ∈ D, r g = 1 → ρ g = 0 := by
  by_cases ex : ∃ m : ℕ, ∀ g ∈ D, r (g ^ p ^ m) = 1
  swap
  · exact ⟨_, hom_zero, fun m h => (ex ⟨m, h⟩).elim⟩
  have pw (g) (m : g ∈ D) (n : ℕ) : r (g ^ n) = r g ^ n := (MonoidHom.mk' (fun g : D => r g) fun a b => hr _ a.2 _ b.2).map_pow ⟨g, m⟩ n
  obtain ⟨m, n, h⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (by simpa) ex
  obtain ⟨x, hx, n⟩ := not_forall₂.1 n
  replace h (g) (k : g ∈ D) : (r g ^ p ^ m) ^ p = 1 := by rw [← pow_mul, ← pw g k]; exact h g k
  rw [pw x hx] at n
  have o := orderOf_eq_prime (h x hx) n
  choose! ρ _ e using fun g k => (IsPrimitiveRoot.iff_orderOf.2 o).eq_pow_of_mem_rootsOfUnity (ξ := r g ^ p ^ m) (h g k)
  have eq (a b : ℕ) : (a : ZMod p) = b ↔ (r x ^ p ^ m) ^ a = (r x ^ p ^ m) ^ b := by rw [pow_eq_pow_iff_modEq, o, ZMod.natCast_eq_natCast_iff]
  have z (g) (k : g ∈ D) : (ρ g : ZMod p) = 0 ↔ r g ^ p ^ m = 1 := by simpa [e g k] using eq (ρ g) 0
  exact ⟨fun g => ρ g, fun a u b v => by beta_reduce; rw [← Nat.cast_add, eq, pow_add, e _ u, e _ v, e _ (mul_mem u v), hr a u b v, mul_pow],
    fun _ _ => ⟨⟨x, hx, mt (z x hx).1 n⟩, fun g k e => by rw [z g k, e, one_pow]⟩⟩

def cj (γ : Γ) (y : Γ → ℤ_[p]) (g : Γ) (i : ZMod p) : ℤ_[p] := y (γ ^ i.val * g * (γ ^ i.val)⁻¹)

theorem circulant {y v : ZMod p → ZMod p} (ne : ∑ i, y i ≠ 0) (h : ∀ j, ∑ i, y (i + j) * v i = 0) : v = 0 := by
  let S : Module.End (ZMod p) (ZMod p → ZMod p) := .funLeft _ _ (· + 1)
  have pw (n : ℕ) (v i) : (S ^ n) v i = v (i + n) := by
    induction n generalizing v with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, ih]; simp [S, add_assoc]
  obtain ⟨n, z⟩ : ∃ n : ℕ, ((S - 1) ^ n) v = 0 := ⟨p, by
    have := congrArg (Polynomial.aeval S) (sub_pow_char (p := p) (.X : Polynomial (ZMod p)) 1)
    simp only [map_pow, map_sub, map_one, Polynomial.aeval_X] at this
    ext i; simp [this, pw]⟩
  induction n generalizing v with
  | zero => exact z
  | succ n ih =>
    have : S v = v := sub_eq_zero.1 (ih (fun j => by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h, sub_zero]
      exact (Fintype.sum_equiv (.addRight 1) _ _ (by simp [S])).trans (h (j - 1))) z)
    obtain ⟨c, rfl⟩ : ∃ c, v = fun _ => c := ⟨v 0, funext fun i => by simpa [Module.End.pow_apply, Function.iterate_fixed this] using (pw i.val v 0).symm⟩
    ext; simpa [← Finset.sum_mul, ne] using h 0

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]

theorem Hom.onto {φ : Γ → ι → ℤ_[p]} (h : Hom D φ) (c : ContinuousOn φ D) (cp : IsCompact (D : Set Γ)) {g : ι → Γ} (m : ∀ j, g j ∈ D)
    (H : ∀ v : ι → ZMod p, (∀ j, ∑ i, toZMod (φ (g j) i) * v i = 0) → v = 0) (z) : ∃ x ∈ D, φ x = z := by
  classical
  obtain ⟨t, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.of fun j => φ (g j)).isUnit_iff_isUnit_det.2 (isUnit_of_red fun e => by
    rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff] at e
    exact e.elim fun v e => e.1 (H v (congrFun e.2)))) z
  simp only [Matrix.vecMul_eq_sum]
  refine Finset.sum_induction _ (· ∈ φ '' D) (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, D.mul_mem x y, h a x b y⟩) ⟨1, D.one_mem, h.one⟩ fun j _ => ?_
  exact denseRange_natCast.induction_on (p := fun t : ℤ_[p] => t • φ (g j) ∈ φ '' D) (t j)
    ((cp.image_of_continuousOn c).isClosed.preimage (continuous_id.smul continuous_const)) fun n => ⟨_, D.pow_mem (m j) n, h.pow (m j) n⟩

theorem Hom.exists_sub {φ : Γ → ι → ℤ_[p]} (h : Hom D φ) (c : ContinuousOn φ D) (o : IsOpen (D : Set Γ)) (n : ℕ) :
    ∃ N : Subgroup Γ, IsOpen (N : Set Γ) ∧ (∃ m, N.relIndex D = p ^ m) ∧ ∀ g, g ∈ N ↔ g ∈ D ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ φ g i := by
  have k := h.map ((toZModPow n).compLeft ι)
  have mem (g) : g ∈ k.ker ↔ g ∈ D ∧ ∀ i, (p : ℤ_[p]) ^ n ∣ φ g i := and_congr_right' (funext_iff.trans (forall_congr' fun i => by
    rw [← Ideal.mem_span_singleton, ← ker_toZModPow]; rfl))
  refine ⟨k.ker, ?_, ?_, mem⟩
  · have pos : 0 < (p : ℝ) ^ (-n : ℤ) := zpow_pos (Nat.cast_pos.2 hp.out.pos) _
    convert c.isOpen_inter_preimage o (IsUltrametricDist.isOpen_closedBall 0 pos.ne')
    exact Set.ext fun g => (mem g).trans (and_congr_right' (by
      simp only [Set.mem_preimage, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg pos.le, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]))
  rw [Subgroup.relIndex, show k.ker.subgroupOf D = k.toHom.ker from Subgroup.ext fun x => and_iff_right x.2, Subgroup.index_ker]
  classical exact ((Nat.dvd_prime_pow (m := n * Fintype.card ι) hp.out).1 (k.toHom.range.card_subgroup_dvd_card.trans (by simp [pow_mul]))).imp fun _ => And.right

theorem Hom.exists_sub' {φ : Γ → ℤ_[p]} (h : Hom D φ) (c : ContinuousOn φ D) (o : IsOpen (D : Set Γ)) (n : ℕ) :
    ∃ N : Subgroup Γ, IsOpen (N : Set Γ) ∧ (∃ m, N.relIndex D = p ^ m) ∧ ∀ g, g ∈ N ↔ g ∈ D ∧ (p : ℤ_[p]) ^ n ∣ φ g := by
  simpa using Hom.exists_sub (φ := fun g (_ : Unit) => φ g) (fun a x b y => funext fun _ => h a x b y) (continuousOn_pi.2 fun _ => c) o n

theorem Hom.open_ker {φ : Γ → ℤ_[p]} (h : Hom D φ) (c : ContinuousOn φ D) (o : IsOpen (D : Set Γ)) :
    IsOpen ((h.map toZMod).ker : Set Γ) ∧ ∃ m, (h.map toZMod).ker.relIndex D = p ^ m := by
  obtain ⟨N, a, b, m⟩ := h.exists_sub' c o 1
  rw [show (h.map toZMod).ker = N by ext; rw [m, Hom.mem_ker, red_eq_zero, pow_one]]; exact ⟨a, b⟩

structure Loc (D : Subgroup Γ) (ρ : Fin p × Fin p → Γ → ZMod p) (a c : Γ → ℤ_[p]) : Prop where
  hρ : ∀ i, Hom D (ρ i)
  ha : Hom D a ∧ ContinuousOn a D
  hc : Hom D c ∧ ContinuousOn c D
  onto : ∀ s t, ∃ g ∈ D, a g = s ∧ c g = t
  tower : ∀ i, ∀ g ∈ D, ∀ n : ℕ, ∃ x ∈ D, (p : ℤ_[p]) ^ n ∣ a x ∧ ρ i x = ρ i g
  y : ∃ γ ∈ D, a γ = 1 ∧ ∃ y : Γ → ℤ_[p], (Hom (ha.1.map toZMod).ker y ∧ ContinuousOn y (ha.1.map toZMod).ker) ∧
    (∃ x ∈ (ha.1.map toZMod).ker ⊓ (hc.1.map toZMod).ker, ∑ i, toZMod (cj γ y x i) ≠ 0) ∧
    ∀ i, ∀ g ∈ D, ∃ x ∈ (ha.1.map toZMod).ker ⊓ (hc.1.map toZMod).ker, ∑ i, toZMod (cj γ y x i) = 0 ∧ ρ i x = ρ i g

variable {d : PadicAbsoluteGaloisGroup₂ p →ₜ* Γ} (inj : Function.Injective d) (ra : ∀ g ∈ D, ∃ s, d s = g) (op : IsOpen (d ⁻¹' D))
include inj ra op

theorem exists_field : ∃ (K : PField p) (_ : FiniteDimensional ℚ_[p] K), Module.finrank ℚ_[p] K = (D.comap d.toMonoidHom).index ∧ IsCompact (D : Set Γ) ∧
    (∀ s, s ∈ K.fixingSubgroup ↔ d s ∈ D) ∧ ∀ φ : K.fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∃ f : Γ → ℤ_[p], (Hom D f ∧ ContinuousOn f D) ∧ ∀ s, φ s = .ofAdd (f (d s)) := by
  obtain ⟨K, e⟩ : ∃ K : PField p, K.fixingSubgroup = D.comap d.toMonoidHom := ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨_, (D.comap d.toMonoidHom).isClosed_of_isOpen op⟩⟩
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  have em : Topology.IsClosedEmbedding fun s : K.fixingSubgroup => d s := (d.continuous.comp continuous_subtype_val).isClosedEmbedding (inj.comp Subtype.val_injective)
  have r : (D : Set Γ) = .range fun s : K.fixingSubgroup => d s :=
    subset_antisymm (fun g m => by obtain ⟨s, rfl⟩ := ra g m; exact ⟨⟨s, e.ge m⟩, rfl⟩) (Set.range_subset_iff.2 fun s => e.le s.2)
  refine ⟨K, (InfiniteGalois.isOpen_iff_finite _).1 (e ▸ op), e ▸ K.finrank_eq_fixingSubgroup_index, r ▸ isCompact_range em.continuous, SetLike.ext_iff.1 e, fun φ => ?_⟩
  obtain ⟨f, h⟩ : ∃ f : Γ → ℤ_[p], ∀ s : K.fixingSubgroup, f (d s) = (φ s).toAdd := ⟨_, em.injective.extend_apply _ 0⟩
  refine ⟨f, ⟨fun a x b y => ?_, ?_⟩, fun s => (h s).symm⟩
  · obtain ⟨a, rfl⟩ := r.subset x
    obtain ⟨b, rfl⟩ := r.subset y
    simpa [h] using h (a * b)
  rw [r, ← Set.image_univ, em.isInducing.continuousOn_image_iff]
  exact ((continuous_toAdd.comp φ.continuous).congr fun s => (h s).symm).continuousOn

theorem exists_loc (dim : 12 ≤ (D.comap d.toMonoidHom).index) {ρ : Fin p × Fin p → Γ → ZMod p} (hρ : ∀ i, Hom D (ρ i)) : ∃ a c, Loc D ρ a c := by
  obtain ⟨K, _, rk, cp, mK, tK⟩ := exists_field inj ra op
  rw [← rk] at dim
  have many : Many (p := p) D (ContinuousOn · D) := by
    obtain ⟨u, h⟩ := exists_six le_rfl dim 1 (one_mem _) fun _ m _ => m
    refine ⟨fun i => ⟨_, (mK _).1 (art K (u i)).2⟩, fun t => ?_⟩
    obtain ⟨f, hf, e⟩ := h t
    obtain ⟨φ, hφ⟩ := exists_gal f hf
    obtain ⟨B, hB, k⟩ := tK φ
    exact ⟨B, hB.1, hB.2, fun i => (congrArg (toZMod ·.toAdd) ((k _).symm.trans (hφ (u i)))).trans (e i)⟩
  obtain ⟨a, ha, ca, ia⟩ := many.avoid hρ hom_zero hom_zero
  obtain ⟨c, hc, cc, ic⟩ := many.avoid hρ (ha.map toZMod) hom_zero
  have onto (s t) : ∃ g ∈ D, a g = s ∧ c g = t := by
    obtain ⟨x, hx, -, nx⟩ := ia default
    obtain ⟨y, hy, -, ny⟩ := ic default
    simpa using Hom.onto (φ := fun g => ![a g, c g]) (fun x u y v => by simp [ha x u y v, hc x u y v]) (continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨ca, cc⟩)) cp
      (g := ![x, y]) (Fin.forall_fin_two.2 ⟨hx.1.1, hy.1.1⟩) (fun v h => by
        have h1 : v 1 = 0 := by simpa [show toZMod (a y) = 0 from hy.1.2, ny] using h 1
        exact funext (Fin.forall_fin_two.2 ⟨by simpa [h1, nx] using h 0, h1⟩)) ![s, t]
  obtain ⟨γ, hγ, γ1, -⟩ := onto 1 0
  have ab := ha.map toZMod
  have many : Many (p := p) D fun B => ∃ y, (Hom ab.ker y ∧ ContinuousOn y ab.ker) ∧ ∀ x ∈ ab.ker, ∑ i, cj γ y x i = B x := by
    obtain ⟨M, _, -, -, mM, tM⟩ := exists_field (D := ab.ker) inj (fun g m => ra g m.1) (Hom.open_ker (D := D.comap d.toMonoidHom) (φ := fun s => a (d s))
      (fun x u y v => by simpa using ha _ u _ v) (ca.comp d.continuous.continuousOn fun _ m => m) op).1
    obtain ⟨γ, rfl⟩ := ra γ hγ
    have le : K ≤ M := fun x m => (InfiniteGalois.fixedField_fixingSubgroup M).le fun s => (mK s).2 ((mM s).1 s.2).1 ⟨x, m⟩
    have γK := (mK γ).2 hγ
    have bij (g) (m : g ∈ K.fixingSubgroup) : ∃! i : ZMod p, (γ ^ i.val)⁻¹ * g ∈ M.fixingSubgroup := by
      rw [mK] at m
      have pw := pow_mem hγ
      simp only [mM]
      simp [Hom.mem_ker, fun n => mul_mem (inv_mem (pw n)) m, fun n => ha _ (inv_mem (pw n)) _ m, fun n => ha.inv (pw n), ha.pow hγ, γ1, neg_add_eq_zero,
        -ZMod.natCast_val, ZMod.natCast_zmod_val]
    obtain ⟨u, h⟩ := exists_six le dim γ γK fun x m e => (InfiniteGalois.fixedField_fixingSubgroup K).le fun s => by
      obtain ⟨i, h, -⟩ := bij s s.2
      exact ((MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) x).mul_mem_cancel_left (inv_mem (pow_mem (x := γ) e _))).1 (h ⟨x, m⟩)
    refine ⟨fun i => ⟨_, (mK _).1 (art K (u i)).2⟩, fun t => ?_⟩
    obtain ⟨f, hf, e⟩ := h t
    obtain ⟨ψ, hψ⟩ := exists_gal f hf
    obtain ⟨φ, hφ⟩ := exists_gal (fun u => f (inclUnits le u)) (by simp [hf])
    obtain ⟨B, hB, k⟩ := tK φ
    obtain ⟨y, hy, k'⟩ := tM ψ
    refine ⟨B, hB.1, ⟨y, hy, fun x m => ?_⟩, fun i => (congrArg (toZMod ·.toAdd) ((k _).symm.trans (hφ (u i)))).trans (e i)⟩
    obtain ⟨x, rfl⟩ := ra x m.1
    simpa [k, k', cj] using congrArg Multiplicative.toAdd (cores le (fun i : ZMod p => pow_mem γK i.val) bij
      (fun g u x v => (mM _).2 (by simpa using ab.galois.2 _ ((mK g).1 u) _ ((mM x).1 v))) (fun u => (hφ u).trans (hψ _).symm) ⟨x, (mM x).2 m⟩)
  obtain ⟨B, hB, ⟨y, hy, sum⟩, iB⟩ := many.avoid hρ ab (hc.map toZMod)
  have tower (i g) (m : g ∈ D) (n : ℕ) : ∃ x ∈ D, (p : ℤ_[p]) ^ n ∣ a x ∧ ρ i x = ρ i g := let ⟨_, l, z, ne⟩ := ia i; ha.exchange (hρ i) le_rfl l.1.1 z ne m n
  refine ⟨a, c, hρ, ⟨ha, ca⟩, ⟨hc, cc⟩, onto, tower, γ, hγ, γ1, y, hy, (iB default).imp fun x h => ⟨h.1, by rw [← map_sum, sum x h.1.1]; exact h.2.2⟩, fun i g m => ?_⟩
  have red {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ 1 ∣ x) := red_eq_zero.2 ((dvd_pow_self _ one_ne_zero).trans h)
  obtain ⟨g, m, z, e1⟩ := tower i g m 1
  obtain ⟨_, l, r, ne⟩ := ic i
  obtain ⟨g, m, z, e2⟩ := hc.exchange (hρ i) ab.galois.1 l.1 r ne ⟨m, red z⟩ 1
  obtain ⟨_, l, r, ne⟩ := iB i
  obtain ⟨g, m, z, e3⟩ := hB.exchange (hρ i) (inf_le_left.trans ab.galois.1) l r ne ⟨m, m.1, red z⟩ 1
  exact ⟨g, m, by rw [← map_sum, sum g m.1, red z], by rw [e3, e2, e1]⟩

end ArtinSoluble.L.Purity₂.WreathDefect
