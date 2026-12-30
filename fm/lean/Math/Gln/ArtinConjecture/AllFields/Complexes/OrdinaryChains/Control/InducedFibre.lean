import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.PartitionsOfUnity
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}

variable (n K) in
def pb : Subgroup (GA K (n + 1)) where
  carrier := {g | ∃ w m, g = rad true w * levi m}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by rintro _ _ ⟨w, m, rfl⟩ ⟨w', m', rfl⟩; exact ⟨_, _, rad_levi_mul ..⟩
  inv_mem' := by rintro _ ⟨w, m, rfl⟩; exact ⟨_, _, by rw [_root_.mul_inv_rev, ← map_inv, ← rad_neg, levi_mul_rad]⟩

theorem mem_hyperplaneParabolic {g : GA K (n + 1)} : g ∈ pb n K ↔ ∀ j : Fin n, g.val (.last n) j.castSucc = 0 := exists_rad_levi_iff true

variable (p n S) in
def hb : Subgroup (GA K (n + 1)) := (pb n K).comap (part S) ⊓ (cong p K (n + 1)).comap (part Sᶜ)

theorem mem_hyperplaneLevel {g : GA K (n + 1)} : g ∈ hb p n S ↔ part S g ∈ pb n K ∧ part Sᶜ g ∈ cong p K (n + 1) := .rfl
theorem part_mem_hb_of_mem_pb {g} (h : g ∈ pb n K) : part S g ∈ hb p n S := by
  obtain ⟨w, m, rfl⟩ := h
  exact mem_hyperplaneLevel.2 ⟨⟨_, _, by rw [part_part, map_mul, part_rad, part_levi]⟩, by simp [part_part]⟩
theorem part_compl_mem_hb_of_mem_cong {g} (h : g ∈ cong p K (n + 1)) : part Sᶜ g ∈ hb p n S := mem_hyperplaneLevel.2 ⟨by simp [part_part], part_mem_cong _ (part_mem_cong _ h)⟩
theorem part_rad_mem_hb (w : Fin n → Af K) : part S (rad true w) ∈ hb p n S := part_mem_hb_of_mem_pb ⟨w, 1, by simp⟩
theorem part_levi_mem_hb (m : GA K n × GA K 1) : part S (levi m) ∈ hb p n S := part_mem_hb_of_mem_pb ⟨0, m, by simp⟩

theorem isClosed_hyperplaneLevel : IsClosed (hb p n S : Set (GA K (n + 1))) := by
  refine .inter (.preimage (t := {g | g ∈ pb n K}) (continuous_part S) ?_) (isCompact_cong.isClosed.preimage (continuous_part Sᶜ))
  simp only [mem_hyperplaneParabolic, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_eq (Units.continuous_val.matrix_elem _ _) continuous_const

def lv : hb p n S →* GA K n × GA K 1 := .mk' (fun h => (split true (part S h.1)).2) fun h k => by
  obtain ⟨w, m, e⟩ := (mem_hyperplaneLevel.1 h.2).1
  obtain ⟨w', m', e'⟩ := (mem_hyperplaneLevel.1 k.2).1
  simp only [Subgroup.coe_mul, map_mul (part (B := Mat K (n + 1) (n + 1)) S), e, e', rad_levi_mul, split_eq]

theorem leviPart_apply₂ (h : hb p n S) : lv h = (split true (part S h.1)).2 := rfl

theorem exists_part_eq_rad_mul_levi_leviPart (h : hb p n S) : ∃ w, part S h.1 = rad true w * levi (lv h) := by
  obtain ⟨w, m, e⟩ := (mem_hyperplaneLevel.1 h.2).1
  exact ⟨w, by rw [leviPart_apply₂, e, split_eq]⟩

theorem part_leviPart_fst (h : hb p n S) : part S (lv h).1 = (lv h).1 := by
  obtain ⟨w, e⟩ := exists_part_eq_rad_mul_levi_leviPart h
  replace e := congrArg (part S) e
  rw [part_part, Set.inter_self, map_mul, part_rad, part_levi] at e
  conv_rhs => rw [leviPart_apply₂, e, split_eq]

theorem leviPart_val (h : hb p n S) : (lv h).1.val = (part S h.1).val.submatrix Fin.castSucc Fin.castSucc ∧
    (lv h).2.val = (part S h.1).val.submatrix (fun _ => .last n) fun _ => .last n := by
  obtain ⟨w, e⟩ := exists_part_eq_rad_mul_levi_leviPart h
  rw [e]
  exact ⟨Matrix.ext fun i j => by simp [mul_apply, Fin.sum_univ_castSucc],
    Matrix.ext fun i j => by simp [mul_apply, Fin.sum_univ_castSucc, Subsingleton.elim i 0, Subsingleton.elim j 0]⟩

theorem continuous_leviPart : Continuous (lv : hb p n S → _) := by
  have c : Continuous fun h : hb p n S => (part S h.1).val := Units.continuous_val.comp ((continuous_part S).comp continuous_subtype_val)
  exact (continuous_of_val (f := (MonoidHom.fst _ _).comp lv) ((c.matrix_submatrix _ _).congr fun h => (leviPart_val h).1.symm)).prodMk
    (continuous_of_val (f := (MonoidHom.snd _ _).comp lv) ((c.matrix_submatrix _ _).congr fun h => (leviPart_val h).2.symm))

theorem levi_mul (g h : GA K n) : levi (g * h, 1) = levi (g, 1) * levi (h, 1) := by rw [← map_mul, Prod.mk_mul_mk, mul_one]

theorem padic_torsion (odd : p ≠ 2) {k} {x : ℤ_[p]} (h : x ^ p ^ k = 1) : x = 1 := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    have e : x ^ p = 1 := ih (by rwa [← pow_mul, ← pow_succ'])
    have d : (p : ℤ_[p]) ∣ x - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, ← e, map_pow, ZMod.pow_card]
    have := emultiplicity_geom_sum₂_eq_one PadicInt.prime_p ((Fact.out : p.Prime).odd_of_ne_two odd) d
      fun k => PadicInt.prime_p.not_dvd_one ((dvd_sub_right k).1 d)
    refine sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum₂_mul x 1 p).trans (by simp [e]))).resolve_left fun z => ?_)
    rw [z] at this
    simp at this

variable [Algebra ℤ_[p] R] {π : Submodule R (GA K n → W)}

variable (X R) in
def nm : GA K n × GA K 1 →* Rˣ := (eps p X.P R).comp (X.cls.coprod (X.cls ^ n)⁻¹)

theorem leviNormCharacter_apply (m : GA K n × GA K 1) : nm R X m = eps p X.P R (X.cls m.1) * (eps p X.P R (X.cls m.2) ^ n)⁻¹ := by
  rw [← map_pow, ← map_inv, ← map_mul]; rfl

theorem map_eq_one_of_prime_pow_torsion {m : GA K n × GA K 1} {k} (h : m ^ p ^ k = 1) : nm R X m = 1 :=
  Units.ext ((congrArg (algebraMap ℤ_[p] R) (padic_torsion X.odd (k := k) (x := (nm ℤ_[p] X m).val)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one]))).trans (map_one _))

variable (X R) in
def up (φ : GA K n → W) (h : hb p n S) : W := (nm R X (lv h) : R) • φ (lv h).1

variable (X R) in
def down (f : hb p n S → W) (g : GA K n) : W :=
  if part Sᶜ g ∈ cong p K n then (eps p X.P R (X.cls g)⁻¹ : R) • f ⟨_, part_levi_mem_hb (g, 1)⟩ else 0

theorem down_mem {f} (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1)) (lev : IsLev p S) (nil : IsNilpotent (p : R))
    (ep : ∀ x, eps p X.P R (part S x) = eps p X.P R x) : down R X (fun h : hb p n S => f h) ∈ coef S (cong p K n) π := by
  refine ⟨fun x => ?_, fun u hu a => ?_, ?_, _, isCompact_cong (p := p), fun _ h => if_neg h⟩
  · convert π.smul_mem (if part Sᶜ x ∈ cong p K n then (eps p X.P R (X.cls x)⁻¹ : R) else 0) (End.ind_iff.1 hf.1 (part S (levi (x, 1)))).2.2 using 1
    funext g
    by_cases h : part Sᶜ x ∈ cong p K n <;> simp [down, h, part_part, cls_part, ep, levi_mul, part_levi, smul_smul, mul_comm]
  · have : eps p X.P R (X.cls (part Sᶜ u)) = 1 := by rw [← ep, cls_part, part_part]; simp
    simp [down, this, part_levi, part_part, mul_mem_cancel_right (part_mem_cong Sᶜ hu)]
  · filter_upwards [(isOpen_cong (p := p)).mem_nhds (one_mem _),
      ((eps_smooth X.P nil X.totallyComplex).comp_continuous (continuous_cls X)).eventually_eq (1 : GA K n),
      (Continuous.tendsto' (f := fun g : GA K n => part S (levi (g, 1))) ((continuous_part S).comp (continuous_levi.comp (.prodMk_left 1))) 1 1
        (by simp [Prod.mk_one_one])).eventually hf.2.2.1] with g hg e inv a
    simp only [Function.comp_apply, map_one] at e
    simp [down, e, levi_mul, inv, mul_mem_cancel_left (part_mem_cong Sᶜ hg)]

variable (lev : IsLev p S)
include lev

theorem eps_part (x) : eps p X.P R (part S x) = eps p X.P R x := by
  simp only [eps, MonoidHom.comp_apply, part_part, Set.inter_eq_left.2 (X.nonempty.2.1.trans lev.wild)]

theorem up_levi (φ : GA K n → W) (h : hb p n S) (m) :
    up R X φ (h * ⟨_, part_levi_mem_hb m⟩) = (nm R X m : R) • (nm R X (lv h) : R) • φ ((lv h).1 * part S m.1) := by
  have : lv (⟨_, part_levi_mem_hb m⟩ : hb p n S) = (part S m.1, part S m.2) := by simp [leviPart_apply₂, part_part, part_levi]
  rw [up, map_mul, this, map_mul, Units.val_mul, mul_smul, smul_comm]
  simp only [leviNormCharacter_apply, cls_part, eps_part lev, Prod.fst_mul]

theorem down_up (φ : GA K n → W) (k : hb p n S) (g) :
    down R X (fun h => up R X φ (k * h)) g = if part Sᶜ g ∈ cong p K n then (nm R X (lv k) : R) • φ ((lv k).1 * part S g) else 0 := by
  rw [down, up_levi lev, smul_smul, leviNormCharacter_apply]; simp

theorem up_down {f} (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1)) (h : hb p n S) : up R X (down R X fun h : hb p n S => f h) h = f h := by
  obtain ⟨w, e⟩ := exists_part_eq_rad_mul_levi_leviPart h⁻¹
  have ind := End.ind_iff.1 hf.1
  have : h.1 = part S (levi ((lv h).1, 1) * levi (1, (lv h).2) * rad true (-w)) * part Sᶜ (part Sᶜ h.1) := by
    rw [Subgroup.coe_inv, map_inv, map_inv, map_inv, inv_eq_iff_eq_inv, _root_.mul_inv_rev, inv_inv] at e
    rw [← map_mul levi, Prod.fst_mul_snd, rad_neg, ← e, part_part, part_part, Set.inter_self, Set.inter_self, part_mul_compl]
  rw [congrArg f this, hf.2.1 _ (mem_hyperplaneLevel.1 h.2).2, map_mul, (ind _).1, map_mul, (ind _).2.1, up, down, if_pos (by rw [← part_leviPart_fst, part_part]; simp),
    smul_smul, ← Units.val_mul, leviNormCharacter_apply, map_inv, mul_inv_cancel_comm]
  simp [eps_part lev]

attribute [local irreducible] lv nm

omit lev in
theorem exists_extend {G : Type} [Group G] {U B : Subgroup G} {φ : B → W} (inv : ∀ k : B, k.1 ∈ U → ∀ h, φ (k * h) = φ h) :
    ∃ f : G → W, (∀ h : B, f h = φ h) ∧ (∀ u ∈ U, ∀ x, f (u * x) = f x) ∧ (∀ x, f x ≠ 0 → ∃ u ∈ U, ∃ h ∈ B, u * h = x) ∧
      ∀ x, ∃ (r : R) (k : B), f x = r • φ k ∧ ∀ g (m : g ∈ B), f (x * g) = r • φ (k * ⟨g, m⟩) := by
  obtain ⟨f, on, off⟩ : ∃ f : G → W, (∀ u ∈ U, ∀ h : B, f (u * h) = φ h) ∧ ∀ x, (¬ ∃ y : U × B, y.1.1 * y.2 = x) → f x = 0 := by
    refine ⟨Function.extend (fun y : U × B => y.1.1 * y.2.1) (fun y => φ y.2) 0, fun u hu h => ?_, fun x => Function.extend_apply' _ _ x⟩
    refine Function.FactorsThrough.extend_apply (f := fun y : U × B => y.1.1 * y.2.1) (fun y z e => ?_) 0 (⟨u, hu⟩, h)
    have : (y.2 * z.2⁻¹).1 = (y.1⁻¹ * z.1).1 := by simp [eq_inv_mul_of_mul_eq e, mul_assoc]
    exact (congrArg φ (inv_mul_cancel_right y.2 z.2).symm).trans (inv _ (this.symm ▸ (y.1⁻¹ * z.1).2) z.2)
  refine ⟨f, fun h => by simpa using on 1 (one_mem _) h, fun u hu x => ?_, fun x h => ?_, fun x => ?_⟩ <;>
    obtain ⟨y, rfl⟩ | no := em (∃ y : U × B, y.1.1 * y.2 = x)
  · rw [← mul_assoc, on _ (mul_mem hu y.1.2), on _ y.1.2]
  · rw [off x no, off (u * x) fun ⟨y, e⟩ => no ⟨(⟨u, hu⟩⁻¹ * y.1, y.2), by simp [mul_assoc, e]⟩]
  · exact ⟨_, y.1.2, _, y.2.2, rfl⟩
  · exact (h (off x no)).elim
  · exact ⟨1, y.2, by rw [on _ y.1.2, one_smul], fun g m => by rw [one_smul, mul_assoc]; exact on _ y.1.2 (y.2 * ⟨g, m⟩)⟩
  · exact ⟨0, 1, by rw [off x no, zero_smul], fun g m => by
      rw [zero_smul]; exact off _ fun ⟨y, e⟩ => no ⟨(y.1, y.2 * ⟨g, m⟩⁻¹), by simp [← mul_assoc, e]⟩⟩

omit lev in
theorem up_smooth (nil : IsNilpotent (p : R)) {φ} (hφ : φ ∈ coef S (cong p K n) π) : ∃ U : Subgroup (GA K (n + 1)),
    IsOpen (U : Set (GA K (n + 1))) ∧ U ≤ cong p K _ ∧ ∀ k : hb p n S, k.1 ∈ U → ∀ h, up R X φ (k * h) = up R X φ h := by
  have s (N) : ∀ᶠ g : GA K N in 𝓝 1, eps p X.P R (X.cls g) = 1 := by
    simpa only [Function.comp_apply, map_one] using ((eps_smooth X.P nil X.totallyComplex).comp_continuous (continuous_cls X)).eventually_eq (1 : GA K N)
  have t := (continuous_leviPart (p := p) (n := n) (S := S)).tendsto 1
  rw [map_one, Prod.one_eq_mk, nhds_subtype, OneMemClass.coe_one] at t
  obtain ⟨q, hq, H⟩ := (hasBasis_cong.comap Subtype.val).eventually_iff.1 (t.eventually (((s n).and hφ.2.2.1).prod_nhds (s 1)))
  have : NeZero q := ⟨hq⟩
  refine ⟨cong q K _ ⊓ cong p K _, isOpen_cong.inter isOpen_cong, inf_le_right, fun k m h => ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := @H k (Subgroup.mem_inf.1 m).1
  rw [up, map_mul lv, map_mul, leviNormCharacter_apply, a, c, Prod.fst_mul, b, one_pow, inv_one, one_mul, one_mul, up]

theorem exists_up (nil : IsNilpotent (p : R)) {φ} (hφ : φ ∈ coef S (cong p K n) π) :
    ∃ f ∈ coef S (cong p K (n + 1)) (X.ind S π 1), ∀ h : hb p n S, f h = up R X φ h := by
  obtain ⟨U, o, le, inv⟩ := up_smooth (X := X) nil hφ
  obtain ⟨f, on, left, supp, key⟩ := exists_extend (R := R) inv
  have same (x) {g} (m : g ∈ hb p n S) (e : lv ⟨g, m⟩ = 1) : f (x * g) = f x := by
    obtain ⟨r, k, H₁, H⟩ := key x
    rw [H g m, H₁, up, up, map_mul lv, e, mul_one]
  refine ⟨f, ⟨End.ind_iff.2 fun x => ⟨fun w => same x (part_rad_mem_hb w) (by simp [leviPart_apply₂, part_rad]), ?_⟩,
    fun u hu x => same x (part_compl_mem_hb_of_mem_cong hu) ?_, (o.eventually_mem (one_mem U)).mono left, _, isCompact_cong (p := p), fun x h => by_contra fun ne => ?_⟩, on⟩
  · obtain ⟨r, k, H₁, H⟩ := key x
    replace H (m : GA K n × GA K 1) := H _ (part_levi_mem_hb m)
    simp only [up_levi lev] at H
    rw [up] at H₁
    generalize nm R X (lv k) = c at H H₁
    refine ⟨fun t => by rw [H, H₁, smul_comm r]; simp [leviNormCharacter_apply, eps_part lev], ?_⟩
    convert π.smul_mem r (π.smul_mem c.val (hφ.1 (lv k).1)) using 1
    funext g
    rw [H, smul_comm r, smul_smul]; simp [leviNormCharacter_apply]
  · rw [leviPart_apply₂, part_part, Set.inter_compl_self, part_empty, ← rad_zero true, split_rad]
  · obtain ⟨u, hu, k, hk, rfl⟩ := supp x ne
    exact h (by rw [map_mul]; exact mul_mem (part_mem_cong _ (le hu)) (mem_hyperplaneLevel.1 hk).2)

end ArtinAllFields.Cx.OrdinaryControl
