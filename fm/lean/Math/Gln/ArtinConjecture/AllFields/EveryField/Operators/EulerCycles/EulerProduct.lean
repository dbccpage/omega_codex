import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocalRules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.DirichletSeries
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open _root_.ArtinAllFields.Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (val)
variable {p N : ℕ} {k K R M I J : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing R] [Fintype J] {S T : Set (Pl K)}
  {𝒜 𝒜' : Set (Mat K N N → R)} {𝒮 : Submodule R (Mat K N N → R)} {A : Pl K → ℕ → Matrix J J R} {s : J → Finset I} {x : I → (Af K)ˣ} {r : I → List (MatrixSiteVertex k K N)}
  {h : I → Mat K N N → R} {B : (Af K)ˣ → List (MatrixSiteVertex k K N) → (Mat K N N → R) →ₗ[R] R} {G : List (MatrixSiteVertex k K N) → (Mat K N N → R) →ₗ[R] R}
open WithZero

theorem IsCo.mul (c : IsCo S 𝒮 B) (φ : (Af K)ˣ → Mat K N N → R) (mem : ∀ x, ∀ h ∈ locs S 𝒜, φ x * h ∈ 𝒮) (un : ∀ x u, IsSUnit S u → φ (x * u) = φ x)
    (inv : ∀ x (γ : GeneralLinearOver K N × GeneralLinearOver K N), ∀ y ∈ invOn N S, φ (x * princ (γ.1.det / γ.2.det)) (move .univ γ y) = φ x y) :
    IsCo S (locs S 𝒜) fun x r => B x r ∘ₗ .mulLeft R (φ x) where
  dead x r d h m := c.dead x r d _ (mem x h m)
  unram x u hu r h m := by rw [un x u hu]; exact c.unram x u hu r _ (mem x h m)
  inv x γ r h m := (c.inv x γ r _ (mem _ h m)).trans <| congrArg (B x r) <| funext fun y => by
    change φ _ _ * h _ = φ x y * h _
    by_cases z : h (move .univ γ y) = 0
    · simp [z]
    · rw [inv x γ y fun v hv e => invOn_of_ne m z v hv (by simp only [move_univ, det_mul, map_mul, e, mul_zero, zero_mul])]

theorem part_unif {v} (hv : v ∉ S) : part Sᶜ (unif v) = unif v := by
  rw [unif, part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Set.mem_compl hv))]

theorem IsEuler.sum {h : M → I → Mat K N N → R} (E : ∀ m, IsEuler S 𝒮 A s x r (h m)) (t : Finset M) (c : M → R) :
    IsEuler S 𝒮 A s x r fun i => ∑ m ∈ t, c m • h m i := by
  have e (L : I → (Mat K N N → R) →ₗ[R] R) (h : M → I → Mat K N N → R) j : ∑ i ∈ s j, L i (∑ m ∈ t, c m • h m i) = ∑ m ∈ t, c m * ∑ i ∈ s j, L i (h m i) := by
    simp only [map_sum, map_smul, Finset.mul_sum]; exact Finset.sum_comm
  refine ⟨fun i => sum_mem fun m _ => 𝒮.smul_mem _ ((E m).mem i), fun i y n => ?_, fun B b j => ?_, fun B b cl v hv j => ?_⟩
  · rw [Finset.sum_apply] at n
    obtain ⟨m, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    exact (E m).int i y (right_ne_zero_of_mul n)
  · have k x h r : cob (B x · h) r = cob (B x) r h := (ArtinSoluble.Z.K.map_cob (LinearMap.applyₗ (R := R) h) (B x) r).symm
    have z m := (E m).cycle B b j
    simp only [k] at z ⊢
    simp only [e, z, mul_zero, Finset.sum_const_zero]
  · have k (U : Set _) i : U.indicator (∑ m ∈ t, c m • h m i) = ∑ m ∈ t, c m • U.indicator (h m i) := funext fun y => by by_cases y ∈ U <;> simp [*]
    simp only [k, e, (E _).euler B b cl v hv, Finset.mul_sum, Finset.sum_comm (s := t), mul_left_comm]

theorem isClopen_val (v : Pl K) (n : ℤ) : IsClopen {a : Af K | val v a = exp n} := by
  have c (n : ℤ) : IsClopen {a : Af K | val v a ≤ exp n} := by
    obtain ⟨m, e⟩ := v.valuation_surjective K (exp n)
    exact e ▸ (ArtinSoluble.Z.K.Ad.isClopen_v v (m := m) (by rintro rfl; exact exp_ne_zero (e.symm.trans (map_zero _)))).preimage (ArtinSoluble.Z.K.Ad.continuous_ev v)
  convert (c n).diff (c (n - 1)) using 1
  ext a
  change val v a = _ ↔ val v a ≤ _ ∧ ¬ val v a ≤ _
  induction val v a using expRecOn
  · simp [exp_ne_zero.symm]
  · simp only [exp_le_exp, exp_inj]; omega

variable (R) in
def cut (Z : ({v // v ∉ S} → ℤᵐ⁰) → Prop) (x : (Af K)ˣ) (y : Mat K N N) : R := if Z fun v => val v.1 (x.val * y.det) then 1 else 0

def IsCut (Z : ({v // v ∉ S} → ℤᵐ⁰) → Prop) : Prop := IsClopen {a : Af K | Z fun v => val v.1 a}

section
variable {Z : ({v // v ∉ S} → ℤᵐ⁰) → Prop}
theorem IsCut.and (c : IsCut Z) (v) (n : ℤ) : IsCut fun e => e v = exp n ∧ Z e := (isClopen_val v.1 n).inter c

theorem isCut_all (U : Finset {v // v ∉ S}) : IsCut fun e => ∀ u ∈ U, e u = 1 := by
  simp only [IsCut, Set.setOf_forall]; exact isClopen_biInter_finset fun u _ => isClopen_val u.1 0

theorem IsCut.isOff (c : IsCut Z) (le : T ⊆ S) (x) : IsOff S T (cut (N := N) R Z x) where
  smooth y _ := ((LocallyConstant.charFn R c).2.comp_continuous (f := fun y : Mat K N N => x.val * y.det) (by fun_prop)).eventually_eq y
  off y _ y' _ e := by
    have (v : {v // v ∉ S}) : val v.1 y.det = val v.1 y'.det := congrArg Valued.v (ev_det_congr e fun m => v.2 (le m))
    simp only [cut, map_mul, this]
end

theorem IsOff.mul {φ ψ : Mat K N N → R} (a : IsOff S T φ) (b : IsOff S T ψ) : IsOff S T (φ * ψ) :=
  ⟨fun y m => ((a.1 y m).and (b.1 y m)).mono fun _ h => congrArg₂ (· * ·) h.1 h.2, fun y m y' m' e => congrArg₂ (· * ·) (a.2 y m y' m' e) (b.2 y m y' m' e)⟩

theorem isOff_cl (fin : S.Finite) {ξ : (Af K)ˣ →* R} (sm : IsLocallyConstant ξ) (one : ∀ u, ξ (part T u) = 1) (x) : IsOff (N := N) S T fun y => ξ (cl S x y) where
  smooth := smooth_cl fin sm x
  off y m y' m' e := by
    obtain ⟨g, a⟩ := exists_rel fin m
    obtain ⟨g', b⟩ := exists_rel fin m'
    have : part (Tᶜ ∩ S) g = part (Tᶜ ∩ S) g' := by
      rw [part_eq_iff, ← rel_mono a Set.inter_subset_right, ← rel_mono b Set.inter_subset_right, ← MayerVietoris₅.idem_mul Set.inter_subset_left, mul_smul, mul_smul, e]
    rw [← part_mul_compl T (cl S x y), ← part_mul_compl T (cl S x y'), map_mul, map_mul, one, one]
    simp only [cl, detOn_eq a, detOn_eq b, map_div (part (B := Af K) Tᶜ), part_part, ← det_part, this]

theorem hasSum_fin {f : J × M → ℂ} {c : J → ℂ} (h : ∀ j, HasSum (fun m => f (j, m)) (c j)) : HasSum f (∑ j, c j) := by
  have : Summable f := .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun j => (h j).summable.norm, .of_finite⟩)
  exact (this.hasSum.prod_fiberwise h).unique (hasSum_fintype c) ▸ this.hasSum

variable (S G s x r h) in
def cutVal (Z : ({v // v ∉ S} → ℤᵐ⁰) → Prop) (j : J) : R := ∑ i ∈ s j, G (r i) (cut R Z (x i) * h i)

namespace IsEuler

theorem central (E : IsEuler S 𝒮 A s x r h) {z} (hz : IsSUnit S z) (mem : ∀ h ∈ 𝒮, h ∘ (z.val • ·) ∈ 𝒮) : IsEuler S 𝒮 A s x r fun i => h i ∘ (z.val • ·) := by
  have e (x : Af K) (y : Mat K N N) v (hv : v ∉ S) : val v (x * (z.val • y).det) = val v (x * y.det) := by simp [hz v hv]
  have co {B} (b : IsCo (k := k) S 𝒮 B) : IsCo S 𝒮 fun x r => B x r ∘ₗ .funLeft R R (z.val • ·) :=
    ⟨fun x r d h m => b.dead x r d _ (mem h m), fun x u hu r h m => b.unram x u hu r _ (mem h m), fun x γ r h m =>
      (b.inv x γ r _ (mem h m)).trans (congrArg (B x r) (funext fun y => congrArg h (by simp only [move, Matrix.mul_smul, Matrix.smul_mul])))⟩
  refine ⟨fun i => mem _ (E.mem i), fun i y n v hv => (e _ y v hv).ge.trans (E.int i _ n v hv), fun B b => E.cycle _ (co b), fun B b cl v hv j =>
    .trans (Finset.sum_congr rfl fun i _ => congrArg (B _ _) (funext fun y => ?_)) (E.euler _ (co b) (fun x r h m => cl x r _ (mem h m)) v hv j)⟩
  simp only [LinearMap.funLeft_apply, Set.indicator_apply, Set.mem_setOf_eq, e _ y v hv, Function.comp]

variable (E : IsEuler S (locs S 𝒜) A s x r h) (fin : S.Finite)
include E fin

theorem twist (χ : (Af K)ˣ →* R) (pr : ∀ u, χ (princ u) = 1) (un : ∀ u, IsSUnit S u → χ (part Sᶜ u) = 1)
    (mem : ∀ x, ∀ h ∈ locs S 𝒜, (fun y => χ (cl S x y)) * h ∈ 𝒮) :
    IsEuler S 𝒮 (fun v n => χ (unif v) ^ n • A v n) s x r fun i => (fun y => χ (cl S (x i) y)) * h i := by
  have co {B} (b : IsCo (k := k) S 𝒮 B) := b.mul (fun x y => χ (cl S x y)) mem (fun x u hu => by simp only [cl_mul, map_mul, un u hu, mul_one])
    fun x γ y m => by rw [cl_move fin m, map_mul, pr, mul_one]
  refine ⟨fun i => mem _ _ (E.mem i), fun i y n => E.int i y (right_ne_zero_of_mul n), fun B b => E.cycle _ (co b), fun B b cl v hv j =>
    .trans (Finset.sum_congr rfl fun i _ => congrArg (B _ _) (funext fun y => ?_)) ((E.euler _ (co b) (fun x r h m => cl x r _ (mem x h m)) v hv j).trans ?_)⟩
  · simp [Set.indicator_apply]
  have e x (n : ℕ) : (fun y : Mat K N N => χ (EulerCycleRatio.cl S (x * unif v ^ n) y)) = χ (unif v) ^ n • fun y => χ (EulerCycleRatio.cl S x y) := funext fun y => by
    rw [cl_mul, map_mul, map_pow, map_pow, part_unif hv]; exact mul_comm ..
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, e, smul_mul_assoc, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

variable (co : IsCo S (locs S 𝒜) fun _ => G) (closed : ∀ r, ∀ h ∈ locs S 𝒜, cob (G · h) r = 0)
include co closed

theorem cut_rec {Z} (c : IsCut Z) (v : {v // v ∉ S}) : cutVal S s x r h G (fun e => e v = 1 ∧ Z e) =
    ∑ n ∈ .range (N + 1), A v n *ᵥ cutVal S s x r h G fun e => Z (update e v (e v * exp (-n : ℤ))) := by
  have mem x h (m : h ∈ locs S 𝒜) := mul_mem_locs_of_locally_constant fin (c.isOff (R := R) le_rfl x).1 m
  ext j
  have := E.euler _ (co.mul (cut R Z) mem (fun x u hu => funext fun y => by
    simp only [cut, Units.val_mul, map_mul, fun v : {v // v ∉ S} => hu v v.2, mul_one]) fun x γ y _ => by simp only [cut, det_move])
    (fun x r h m => closed r _ (mem x h m)) v v.2 j
  have e x (n : ℕ) : cut (N := N) R Z (x * unif v.1 ^ n) = cut R (fun e => Z (update e v (e v * exp (-n : ℤ)))) x :=
    funext fun y => if_congr (iff_of_eq (congrArg Z (funext fun u => by
      by_cases c : u = v
      · simp [c, valuation_unif, ← WithZero.exp_nsmul, -WithZero.exp_neg, mul_right_comm]
      · simp [c, valuation_unif, Subtype.val_inj]))) rfl rfl
  simp only [e] at this
  rw [Finset.sum_apply]
  refine .trans (Finset.sum_congr rfl fun i _ => congrArg (G _) (funext fun y => ?_)) this
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply, cut, Set.indicator_apply, Set.mem_setOf_eq, ite_and]
  split_ifs <;> simp_all

theorem cut_rel {a : Pl K → ℕ → R} (one : ∀ v ∉ S, A v 0 = 1)
    (eig : ∀ v ∉ S, ∀ n, (A v n *ᵥ fun j => ∑ i ∈ s j, G (r i) (h i)) = a v n • fun j => ∑ i ∈ s j, G (r i) (h i)) (U : Finset {v // v ∉ S}) (v) (hv : v ∉ U) (q : ℤ) :
    cutVal S s x r h G (fun e => e v = 1 ∧ e v = exp (-q) ∧ ∀ u ∈ U, e u = 1) =
      ∑ n ∈ .range (N + 1), a v n • cutVal S s x r h G fun e => e v = exp (-(q - n)) ∧ ∀ u ∈ U, e u = 1 := by
  obtain ⟨V, hV⟩ : ∃ V : Submodule R (J → R), ∀ w, w ∈ V ↔ ∀ v ∉ S, ∀ n, A v n *ᵥ w = a v n • w :=
    ⟨⨅ v ∉ S, ⨅ n, Module.End.eigenspace (A v n).mulVecLin (a v n), by simp⟩
  have st (v : {v // v ∉ S}) n {w} (m : w ∈ V) : A v n *ᵥ w ∈ V := (hV w).1 m v v.2 n ▸ V.smul_mem _ m
  have up {U : Finset {v // v ∉ S}} {v} (hv : v ∉ U) (e : _ → ℤᵐ⁰) c : (∀ u ∈ U, update e v c u = 1) ↔ ∀ u ∈ U, e u = 1 :=
    forall₂_congr fun u m => by rw [update_of_ne (ne_of_mem_of_not_mem m hv)]
  have all (U : Finset {v // v ∉ S}) : cutVal S s x r h G (fun e => ∀ u ∈ U, e u = 1) ∈ V := by
    induction U using Finset.induction with
    | empty => convert (hV _).2 eig using 1; ext; simp [cutVal, Pi.mul_def, cut]
    | insert v U hv ih => simp only [Finset.forall_mem_insert, E.cut_rec fin co closed (isCut_all U), up hv]; exact sum_mem fun _ _ => st _ _ ih
  have rc (q : ℤ) := E.cut_rec fin co closed ((isCut_all U).and v (-q)) v
  have ex (e : ℤᵐ⁰) (n q : ℤ) : e * exp (-n) = exp (-q) ↔ e = exp (-(q - n)) := by rw [← eq_div_iff exp_ne_zero, ← exp_sub, neg_sub']
  simp only [up hv, update_self, ex] at rc
  refine (rc q).trans (Finset.sum_congr rfl fun n _ => (hV _).1 ?_ v v.2 n)
  induction q - n using Int.strongRec (m := 0) with
  | lt q lt =>
    convert V.zero_mem using 1
    refine funext fun j => Finset.sum_eq_zero fun i _ => (congrArg _ (funext fun y => by_contra fun n => ?_)).trans (G (r i)).map_zero
    have := E.int i y (right_ne_zero_of_mul n) v v.2
    refine n (mul_eq_zero_of_left (if_neg fun c => ?_) _)
    have := exp_le_exp.1 (c.1.ge.trans this)
    omega
  | ge q _ ih =>
    have := rc q
    rw [Finset.sum_range_succ', one v v.2, one_mulVec, Nat.cast_zero, sub_zero, ← sub_eq_iff_eq_add'] at this
    refine this ▸ sub_mem ?_ (sum_mem fun _ _ => st _ _ (ih _ (by omega)))
    by_cases c : q = 0
    · simpa only [c, neg_zero, exp_zero, and_self_left, Finset.forall_mem_insert] using all (insert v U)
    convert V.zero_mem using 1
    refine funext fun j => Finset.sum_eq_zero fun i _ => (congrArg _ (funext fun y => ?_)).trans (G (r i)).map_zero
    exact mul_eq_zero_of_left (if_neg fun e => c (by simpa using e.2.1.symm.trans e.1)) _

omit E co closed in
set_option maxHeartbeats 600000 in
theorem isL {R : Type} [Field R] {𝒜 : Set (Mat K N N → R)} {A h} (E : IsEuler S (locs S 𝒜) A s x r h) {G : List (MatrixSiteVertex k K N) → (Mat K N N → R) →ₗ[R] R}
    (co : IsCo S (locs S 𝒜) fun _ => G) (closed : ∀ r, ∀ h ∈ locs S 𝒜, cob (G · h) r = 0)
    {ι : ℂ →+* R} (le : T ⊆ S) (ser : ∀ r, IsSeries S T (locs S 𝒜) ι (G r)) {a : Pl K → ℕ → ℂ} (one : ∀ v ∉ S, A v 0 = 1 ∧ a v 0 = 1)
    (ξ : M → (Af K)ˣ →* ℂ) (cls : ∀ m, IsClassFn S (ξ m)) (tr : ∀ m u, ξ m (part T u) = 1) {V : M → J → R}
    (hV : ∀ m j, ∑ i ∈ s j, G (r i) ((fun y => ι (ξ m (cl S (x i) y))) * h i) = V m j) (eig : ∀ m, ∀ v ∉ S, ∀ n, A v n *ᵥ V m = ι (a v n) • V m) (j) :
    IsEulerProductMultiple ι (fun m (v : {v // v ∉ S}) => ∑ n ∈ .range (N + 1), ξ m (unif v.1) ^ n * a v n) (V · j) := by
  refine isEulerProductMultiple_of_forms fun ℓ lin => ?_
  choose ω hω using fun i => ser (r i) ℓ lin _ (E.mem i)
  let D (l : s j × GeneralLinearOver K N) : (Af K)ˣ := x l.1 * (rat l.2).det
  obtain ⟨n, hn⟩ : ∃ n : _ → {v // v ∉ S} → ℤ, ∀ l v, val v.1 (D l).val = exp (-n l v) :=
    ⟨fun l v => -log (val v.1 (D l).val), fun l v => by rw [neg_neg, exp_log ((D l).isUnit.map _).ne_zero]⟩
  refine ⟨mass (fun l : s j × _ => ω l.1 l.2) fun l => ∀ v, n l v = 0, fun m => ?_⟩
  have pr u : ξ m (princ u) = 1 := by simpa using (cls m).princ 1 u
  have un u (hu : IsSUnit S u) : ξ m (part Sᶜ u) = 1 := by simpa using (cls m).unram 1 u hu
  have E' := E.twist fin (ι.toMonoidHom.comp (ξ m)) (by simp [pr]) (by simp +contextual [un]) fun x h => mul_mem_locs_of_locally_constant fin (smooth_cl fin ((cls m).smooth.comp ι) x)
  let Ω (l : s j × GeneralLinearOver K N) := ξ m (cl S (x l.1) (rat l.2).val) * ω l.1 l.2
  have off := isOff_cl (N := N) fin (cls m).smooth (tr m)
  have s₀ (i : s j) := hω i _ (off (x i))
  have s₁ := hasSum_fin (f := Ω) s₀
  have su := s₁.summable
  have ms {Z} (c : IsCut Z) : ℓ (cutVal S s x r (fun i => (fun y => ι (ξ m (cl S (x i) y))) * h i) G Z j) = mass Ω fun l => Z fun v => exp (-n l v) := by
    rw [cutVal, map_sum, ← Finset.sum_coe_sort]
    refine (hasSum_fin fun i : s j => ?_).tsum_eq.symm
    have := hω i _ ((c.isOff le (x i)).mul (off (x i)))
    rw [show ι ∘ (cut ℂ Z (x i) * fun y : Mat K N N => ξ m (cl S (x i) y)) = cut R Z (x i) * fun y => ι (ξ m (cl S (x i) y)) from
      funext fun y => by simp only [Function.comp, Pi.mul_apply, ι.map_mul, cut, apply_ite ι, ι.map_one, ι.map_zero], mul_assoc] at this
    exact this.congr_fun fun l => by simp only [← hn, Pi.mul_apply, cut, ite_mul, one_mul, zero_mul, D, Ω, Units.val_mul, GeneralLinearGroup.val_det_apply]
  have key := tendsto_euler su (n := n) (N := N) (a := fun v n => ξ m (unif v.1) ^ n * a v n) ?_ ?_ (fun v => by simp [(one v v.2).2]) ?_
  · have e₁ : ∑' l, Ω l = ℓ (V m j) := by rw [← hV, map_sum, ← Finset.sum_coe_sort]; exact s₁.tsum_eq
    have e₂ : mass Ω (fun l => ∀ v, n l v = 0) = mass (fun l : s j × _ => ω l.1 l.2) fun l => ∀ v, n l v = 0 := tsum_congr fun l => by
      split_ifs with z
      swap; · rfl
      have : cl S (x l.1) (rat l.2).val * princ l.2.det = part Sᶜ (D l) := by
        rw [cl, detOn_eq rfl, ← part_mul_compl S (princ _), ← det_rat, ← mul_assoc, div_mul_cancel, ← map_mul]
      change ξ m _ * _ = _
      rw [← (cls m).princ _ l.2.det, this, un _ fun v hv => (hn l ⟨v, hv⟩).trans (by rw [z]; rfl), one_mul]
    rwa [e₁, e₂] at key
  · exact fun l => (Set.Finite.preimage Subtype.val_injective.injOn (IsDedekindDomain.FiniteAdeleRing.isUnit_iff.1 (D l).isUnit).2).subset fun v c e =>
      c (by simpa using (hn l v).symm.trans e)
  · intro U v q lt
    refine .trans (by simp only [exp_inj, neg_inj, exp_eq_one, neg_eq_zero]) ((ms ((isCut_all U).and v (-q))).symm.trans ((congrArg ℓ ?_).trans ℓ.map_zero))
    refine Finset.sum_eq_zero fun i _ => (congrArg _ (funext fun y => by_contra fun n => ?_)).trans (G (r i)).map_zero
    have := E'.int i y (right_ne_zero_of_mul n) v v.2
    refine n (mul_eq_zero_of_left (if_neg fun c => ?_) _)
    have := exp_le_exp.1 (c.1.ge.trans this)
    omega
  · intro U v hv q
    have := congrArg (fun w => ℓ (w j)) (E'.cut_rel fin co closed (a := fun v n => ι (ξ m (unif v) ^ n * a v n)) (fun v hv => by simp [(one v hv).1])
      (fun v hv n => by simp [hV, smul_mulVec, eig m v hv, mul_smul]) U v hv q)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum] at this
    refine .trans (congrArg _ ?_) (((ms (((isCut_all U).and v (-q)).and v 0)).symm.trans this).trans (Finset.sum_congr rfl fun i _ =>
      (lin _ _).trans (congrArg _ ((ms ((isCut_all U).and v _)).trans (congrArg _ ?_)))))
    all_goals simp only [exp_inj, neg_inj, exp_eq_one, neg_eq_zero, eq_sub_iff_add_eq, and_left_comm]

end ArtinAllFields.EF.Op.EulerCycleRatio.IsEuler
