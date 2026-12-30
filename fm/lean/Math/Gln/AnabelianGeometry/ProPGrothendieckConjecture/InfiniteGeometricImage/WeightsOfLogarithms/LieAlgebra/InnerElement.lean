import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.InnerLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Congruence.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.FiniteOrbitCyclicClasses

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Submodule ProPGrothendieck.VirtuallySolubleAction AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical TensorProduct
variable {p : ℕ} [hp : Fact p.Prime]
theorem in_core {R A S : Type} [CommRing R] [IsDomain R] [Finite S] [Ring A] [Algebra R A] {J : Submodule R A} {y Y : S → A} {a b z z' : S} {c : ℕ} (e : Basis {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} R A)
    (he : ∀ w, e w = (w.1.map y).prod) (h : ∀ k ≠ 0, ∀ x, x ∈ J ^ k ↔ ∀ w, w.1.length < k → e.repr x w = 0) (m : ∀ s, y s ∈ J) (za : z ≠ a) (zb : z ≠ b) (za' : z' ≠ a) (zb' : z' ≠ b) (zz : z ≠ z') (j1 : J * J ≤ J)
    {n : A} {q : R} (q0 : q ≠ 0) (hY : ∀ s, Y s ∈ J) (n1 : n - q • 1 ∈ J) (o : ∀ s, n * Y s = y s * n) : ∃ u, u - 1 ∈ J ∧ ∀ s, u * Y s = y s * u := by
  have tf : ∀ k ≠ 0, ∀ x, q • x ∈ J ^ k → x ∈ J ^ k := fun k k0 x i => (h k k0 x).2 fun w r => by simpa [q0] using (h k k0 _).1 i w r
  have cm : ∀ s k u, n - q • u ∈ J ^ k → q • (u * Y s - y s * u) = y s * (n - q • u) - (n - q • u) * Y s ∧ q • (u * Y s - y s * u) ∈ J ^ (k + 1) := fun s k u i =>
    have r : q • (u * Y s - y s * u) = y s * (n - q • u) - (n - q • u) * Y s := by simp only [mul_sub, sub_mul, smul_sub, o, mul_smul_comm, smul_mul_assoc]; abel
    ⟨r, r ▸ sub_mem (pow_succ' J k ▸ mul_mem_mul (m s) i) (pow_succ J k ▸ mul_mem_mul i (hY s))⟩
  have y2 : ∀ s, Y s - y s ∈ J ^ 2 := fun s => by simpa using tf 2 two_ne_zero _ (cm s 1 1 ((pow_one J).ge n1)).2
  have : ∀ k, k = 0 ∨ k + 1 < c → ∃ u, u - 1 ∈ J ∧ n - q • u ∈ J ^ (k + 1) := fun k => by
    induction k with
    | zero => exact fun _ => ⟨1, by simp, (pow_one J).ge n1⟩
    | succ k i =>
      intro l
      obtain ⟨u, u1, i⟩ := i (by omega)
      have ad := fun s (sa : s ≠ a) (sb : s ≠ b) => cl_ad e he h m sa sb k.succ_ne_zero (by omega) i (u := u * Y s - y s * u) (q := q) (by
        rw [(cm s _ u i).1, sub_sub_sub_cancel_left, ← mul_sub, pow_add]; exact mul_mem_mul i (y2 s))
      obtain ⟨t, w, w1, w2⟩ := ad z za zb
      obtain ⟨t', w', -, w2'⟩ := ad z' za' zb'
      let v : ∀ s, s ≠ a → {w : List S // w.length < c ∧ ¬ [a, b] <:+: w} := fun s sa => ⟨List.replicate (k + 1) s, by simp; omega, fun r => sa (List.eq_of_mem_replicate (r.subset (by simp))).symm⟩
      have ev : ∀ s sa, y s ^ (k + 1) = e (v s sa) := fun s sa => by simp [he, v]
      have := (h _ (by omega) _).1 (sub_mem w2' w2) (v z za) (by simp [v])
      rw [ev z za, ev z' za'] at this
      simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, Finsupp.single_eq_of_ne (show v z za ≠ v z' za' by simp [v, zz])] at this
      have k1 := add_mem w1 (smul_mem _ (e.repr w' (v z za) - e.repr w (v z za)) (pow_mem_pow J (m z) (k + 1)))
      refine ⟨u + _, add_sub_right_comm u _ 1 ▸ add_mem u1 ((pow_one J).le (submodule_pow_le_pow_of_mul_le j1 one_ne_zero k.succ_pos k1)), Set.mem_of_eq_of_mem ?_ w2⟩
      rw [show t = q * (e.repr w' (v z za) - e.repr w (v z za)) by linear_combination this]; module
  obtain ⟨u, u1, i⟩ := this (c - 2) (by omega)
  exact ⟨u, u1, fun s => sub_eq_zero.1 (e.ext_elem fun w => ((h _ (Nat.succ_ne_zero _) _).1 (tf _ (Nat.succ_ne_zero _) _ (cm s _ u i).2) w (by have := w.2.1; omega)).trans (by simp))⟩
theorem exists_conj_of_augmentation_one_intertwiner {G S : Type} [Group G] [Finite G] (hG : IsPGroup p G) {x y : S → G} {u : MonoidAlgebra (ZMod p) G} (a : MonoidAlgebra.lift (ZMod p) (ZMod p) G 1 u = 1)
    (e : ∀ s, u * .single (y s) 1 = .single (x s) 1 * u) : ∃ g, ∀ s, y s = g * x s * g⁻¹ := by
  have := Fintype.ofFinite G
  obtain ⟨v, hv⟩ : ∃ v, ¬ p ∣ Fintype.card {g // u.coeff g = v} := by
    by_contra! o
    rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp), ← Finset.sum_fiberwise _ u.coeff, Finset.sum_eq_zero fun v _ => ?_] at a
    · exact zero_ne_one a
    rw [Finset.sum_congr rfl (g := fun _ => v) fun g m => by simpa using m, Finset.sum_const, ← Fintype.card_subtype, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).2 (o v), zero_mul]
  let H : Subgroup (G × G) := ⟨⟨⟨{w | ∀ g, u.coeff (w.1 * g * w.2⁻¹) = u.coeff g}, fun {w w'} s t g => by rw [← t g, ← s (w'.1 * g * w'.2⁻¹)]; simp [mul_assoc]⟩, by simp⟩, fun {w} s g => (s _).symm.trans (by simp [mul_assoc])⟩
  let _ : MulAction H {g // u.coeff g = v} := { smul := fun w g => ⟨w.1.1 * g * w.1.2⁻¹, (w.2 g).trans g.2⟩, one_smul := fun g => Subtype.ext (show 1 * g.1 * 1⁻¹ = g by simp)
                                                mul_smul := fun w w' g => Subtype.ext (show w.1.1 * w'.1.1 * g * (w.1.2 * w'.1.2)⁻¹ = w.1.1 * (w'.1.1 * g * w'.1.2⁻¹) * w.1.2⁻¹ by group) }
  obtain ⟨n, hn⟩ := hG.exists_card_eq
  obtain ⟨g, hg⟩ := ((IsPGroup.of_card (G := G × G) (n := n + n) (by rw [Nat.card_prod, hn, pow_add])).to_subgroup H).nonempty_fixed_point_of_prime_not_dvd_card {g // u.coeff g = v} (by rwa [Nat.card_eq_fintype_card])
  refine ⟨g.1⁻¹, fun s => ?_⟩
  have : x s * g * (y s)⁻¹ = g := congrArg Subtype.val (hg ⟨(x s, y s), fun g => by simpa using congrArg (fun z => z.coeff (x s * g)) (e s)⟩)
  rw [inv_inv, mul_assoc, mul_inv_eq_iff_eq_mul.1 this, inv_mul_cancel_left]
variable {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k)
include s
theorem in_h1 {l : Y.Q → ℂ_[p]} (h : PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (t : ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (l ((k ^ p ^ n) y) - l y)) atTop (𝓝 0)) (y) : l (k y) = l y := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have zc : ∀ l : Y.Q → ℂ_[p], PadicSimpsonCocycles.NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ↔ Continuous l ∧ ∀ a b, l (a * b) = l a + l b := fun l => ⟨fun h => ⟨continuousOn_univ.1 h.2.1, fun a b => by simpa using (h.2.2.2 a trivial b trivial).2⟩,
    fun h => ⟨continuousOn_const, h.1.continuousOn, rfl, fun a _ b _ => by simp [h.2]⟩⟩
  let R : Subring (End ℂ_[p] (Y.Q → ℂ_[p])) := {
    carrier := {r | ∀ l, (Continuous l ∧ ∀ a b, l (a * b) = l a + l b) → (Continuous (r l) ∧ ∀ a b, r l (a * b) = r l a + r l b) ∧ ∀ C, (∀ y, ‖l y‖ ≤ C) → ∀ y, ‖r l y‖ ≤ C}
    mul_mem' := fun a b l h => ⟨(a _ (b l h).1).1, fun C o => (a _ (b l h).1).2 C ((b l h).2 C o)⟩
    one_mem' := fun l h => ⟨h, fun _ o => o⟩
    add_mem' := fun a b l h => ⟨⟨(a l h).1.1.add (b l h).1.1, fun u v => by simp only [LinearMap.add_apply, Pi.add_apply, (a l h).1.2, (b l h).1.2, add_add_add_comm]⟩,
      fun C o y => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((a l h).2 C o y) ((b l h).2 C o y))⟩
    zero_mem' := fun l h => ⟨⟨continuous_const, by simp⟩, fun C o y => by simpa using (norm_nonneg _).trans (o y)⟩
    neg_mem' := fun a l h => ⟨⟨(a l h).1.1.neg, fun u v => by simp [(a l h).1.2, add_comm]⟩, fun C o y => (norm_neg _).trans_le ((a l h).2 C o y)⟩ }
  let T : End ℂ_[p] (Y.Q → ℂ_[p]) := LinearMap.funLeft _ _ k
  obtain ⟨Z, e⟩ : ∃ Z, Z = (p : ℂ_[p])⁻¹ • (T - 1) := ⟨_, rfl⟩
  have e1 : 1 + (p : End ℂ_[p] (Y.Q → ℂ_[p])) * Z = T := by rw [e, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_inv_smul₀ p0, add_sub_cancel]
  have mZ : Z ∈ R := fun l h => e ▸ ⟨⟨((h.1.comp s.1).sub h.1).const_smul (p : ℂ_[p])⁻¹, fun a b => show _ * (l (k _) - l _) = _ * (l (k _) - l _) + _ * (l (k _) - l _) by rw [map_mul, h.2, h.2]; ring⟩, fun C o y => by
    obtain ⟨v, -, q⟩ := s.2.2 y trivial
    change ‖_ * (l (k y) - l y)‖ ≤ C
    rw [q l ((zc l).2 h), add_sub_cancel_left, inv_mul_cancel_left₀ p0]; exact o v⟩
  have tp : ∀ (m : ℕ) y, (T ^ m) l y = l ((k ^ m) y) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun y => by rw [pow_succ', pow_succ]; exact ih _
  have w := (mZ l ((zc l).1 h)).1
  obtain ⟨y₀, -, mx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty w.1.norm.continuousOn
  have n1 : ‖(p : ℂ_[p])‖ < 1 := by rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄]; exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
  have : ‖Z l y₀‖ ≤ 0 := by_contra fun o => by
    have t' := ((t y₀).const_mul (p : ℂ_[p])⁻¹).norm
    rw [mul_zero, norm_zero] at t'
    refine (not_le.1 o).ne' (tendsto_nhds_unique tendsto_const_nhds (t'.congr fun n => ?_))
    obtain ⟨r, m, q⟩ := exists_geom_sum_one_add_mul_eq (hp.out.odd_of_ne_two Y.odd) R mZ (zero_mem R) (Commute.zero_right Z) n
    simp only [mul_zero, add_zero, one_pow, mul_one, e1] at q
    have := congrArg (fun f : End ℂ_[p] (Y.Q → ℂ_[p]) => f l y₀) (geom_sum_mul T (p ^ n))
    simp only [q, show T - 1 = (p : End ℂ_[p] (Y.Q → ℂ_[p])) * Z by rw [← e1, add_sub_cancel_left]] at this
    rw [← tp, show (T ^ p ^ n) l y₀ - l y₀ = p ^ n * (p * (Z l y₀ + p * r (Z l) y₀)) from this.symm.trans (by
      rw [← Nat.cast_pow, ← Nat.cast_pow]
      simp only [End.mul_apply, End.natCast_apply, map_nsmul, LinearMap.add_apply, End.one_apply, Pi.smul_apply, Pi.add_apply]
      simp only [nsmul_eq_mul]
      exact mul_left_comm _ _ _), inv_mul_cancel_left₀ (pow_ne_zero _ p0), inv_mul_cancel_left₀ p0]
    have : ‖p * r (Z l) y₀‖ < ‖Z l y₀‖ := (norm_mul _ _).trans_lt ((mul_le_mul_of_nonneg_left ((m _ w).2 _ (fun y => mx trivial) y₀) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left (not_le.1 o) n1))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le]
  have : Z l y = 0 := norm_le_zero_iff.1 ((mx trivial).trans this)
  exact show T l y = l y by simpa [this] using (congrFun (LinearMap.congr_fun e1 l) y).symm
theorem exists_sub_one_mem_and_mul_algHom_eq_mul {c : ℕ} {b : Y.Q →₀ ℂ_[p]} (hb : ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ l : List Y.Q, l.length = c → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) → lg k f = b.sum fun q a => a • lg (MulAut.conj q) f)
    {B : Type} [Ring B] [Algebra ℚ_[p] B] [FiniteDimensional ℚ_[p] B] (ι : Y.Q →* B) (nl : ∀ l : List Y.Q, l.length = c → (l.map (ι · - 1)).prod = 0) (ct : ∀ g : Dual ℚ_[p] B, Continuous (g ∘ ι))
    {N : Submodule ℚ_[p] B} (hN : N = span _ (Set.range (ι · - 1))) (tp : 1 ⊔ N = ⊤) (κ : B →ₐ[ℚ_[p]] B) (hk : ∀ y, κ (ι y) = ι (k y)) : ∃ u, u - 1 ∈ N ∧ ∀ a, u * κ a = a * u := by
  let _ := moduleTopology ℚ_[p] B
  have : IsModuleTopology ℚ_[p] B := ⟨rfl⟩
  let _ := moduleTopology ℚ_[p] (End ℚ_[p] B)
  have : IsModuleTopology ℚ_[p] (End ℚ_[p] B) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing ℚ_[p] B
  have := in_t2 p B
  have pp : ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  obtain ⟨nn, hc⟩ := augmentation_mul_le_and_pow_eq_bot ι nl hN
  have mN : ∀ y, ι y - 1 ∈ N := fun y => hN ▸ subset_span ⟨y, rfl⟩
  have sp : ⊤ ≤ span ℚ_[p] (Set.range ι) := tp.ge.trans (sup_le (one_le.2 (subset_span ⟨1, map_one ι⟩)) (hN.le.trans (span_le.2 (Set.range_subset_iff.2 fun y => sub_mem (subset_span ⟨y, rfl⟩) (subset_span ⟨1, map_one ι⟩)))))
  have cι : ∀ {x : ℕ → Y.Q} {y}, Tendsto x atTop (𝓝 y) → Tendsto (fun n => ι (x n)) atTop (𝓝 (ι y)) := fun h => tendsto_of_forall_dual_tendsto fun g => ((ct g).tendsto _).comp h
  have kp : ∀ (m : ℕ) y, (κ.toLinearMap ^ m) (ι y) = ι ((k ^ m) y) := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih => exact fun y => by rw [pow_succ, pow_succ, End.mul_apply, AlgHom.toLinearMap_apply, hk, ih]; rfl
  obtain ⟨D, hD⟩ := in_log (p := p) (u := κ.toLinearMap) (tendsto_end_of_tendsto_on_span sp fun y => (cι (tendsto_aut_pow_apply pp Y.sf s y)).congr fun n => (kp _ y).symm)
  have q1 : ∀ q : Y.Q, Tendsto (fun n : ℕ => ι q ^ p ^ n) atTop (𝓝 1) := fun q => by
    simpa only [map_one, map_pow] using cι (MarkedSurfaceGroups.tendsto_pow_pow_iff_forall_openNormal.2 fun N => (Y.pro N.toOpenSubgroup).imp fun e o => o ▸ N.toSubgroup.pow_index_mem q)
  choose β hβ using fun q : Y.Q => in_log (q1 q)
  let F : Dual ℚ_[p] B → B →ₗ[ℚ_[p]] ℂ_[p] := fun g => Algebra.linearMap _ _ ∘ₗ g
  have lim : ∀ (g) (σ : MulAut Y.Q) y x, Tendsto (fun n : ℕ => ((p : ℚ_[p]) ^ n)⁻¹ • (ι ((σ ^ p ^ n) y) - ι y)) atTop (𝓝 x) →
      Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (F g (ι ((σ ^ p ^ n) y)) - F g (ι y))) atTop (𝓝 (F g x)) := fun g σ y x h => (((F g).continuous_of_finiteDimensional.tendsto _).comp h).congr fun n => by
    rw [Function.comp_apply, map_smul, map_sub, Algebra.smul_def, map_inv₀, map_pow, map_natCast]
  have l1 := fun g y => lim g k y (D (ι y)) ((((IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (ι y) : End ℚ_[p] B →ₗ[ℚ_[p]] B)).tendsto _).comp hD).congr fun n => by simp [kp])
  have l2 := fun g q y => lim g (MulAut.conj q) y (β q * ι y - ι y * β q) (by
    have := (((hβ q).mul_const (ι y)).sub ((hβ q).const_mul (ι y))).mul (q1 q⁻¹)
    rw [mul_one] at this
    refine this.congr fun n => ?_
    simp only [← map_pow, smul_mul_assoc, mul_smul_comm, ← smul_sub, inv_pow, sub_mul, mul_sub, one_mul, mul_one, ← map_mul, MulAut.conj_apply, mul_inv_cancel_right, sub_sub_sub_cancel_right])
  obtain ⟨τ, hτ⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  have bN : (b.sum fun q a => τ a • β q) ∈ N := sum_mem fun q _ => smul_mem _ _ (N.closed_of_finiteDimensional.mem_of_tendsto (hβ q) (.of_forall fun n => smul_mem _ _ (map_pow ι q _ ▸ mN _)))
  have ad : ∀ y, D (ι y) = (b.sum fun q a => τ a • β q) * ι y - ι y * b.sum fun q a => τ a • β q := fun y => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun g => by
    have := congrArg τ (congrFun (hb (F g ∘ ι) ((continuous_algebraMap _ _).comp (ct g)) fun l o => (SurfaceGroupOuterActions.A.a2_map (F g).toAddMonoidHom l ι).trans (funext fun y => by
      rw [Function.comp_apply, Dl_eq_prod_sub_one_mul, nl _ (by simpa using o), zero_mul, map_zero]; rfl)) y)
    rw [show lg k (F g ∘ ι) y = _ from (l1 g y).limUnder_eq, Finsupp.sum, Finset.sum_apply, map_sum, Finset.sum_congr rfl fun q _ => show τ ((b q • lg (MulAut.conj q) (F g ∘ ι)) y) = g (β q * ι y - ι y * β q) * τ (b q) by
      rw [Pi.smul_apply, show lg _ (F g ∘ ι) y = _ from (l2 g q y).limUnder_eq, smul_eq_mul, mul_comm]; exact dual_apply_algebraMap_mul τ _ _] at this
    rw [map_sub, ← mul_one (g (D _)), ← hτ, ← dual_apply_algebraMap_mul, mul_one, sub_eq_zero]
    refine this.trans ?_
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul, smul_eq_mul, mul_comm])
  generalize (b.sum fun q a => τ a • β q) = γ at bN ad
  obtain rfl : D = LinearMap.mulLeft ℚ_[p] γ - LinearMap.mulRight ℚ_[p] γ := LinearMap.ext_on_range (top_le_iff.1 sp) ad
  refine in_ad nn tp hc κ (fun y o => mem_comap.1 ((span_le (p := (N * N).comap (κ.toLinearMap - LinearMap.id))).2 (Set.range_subset_iff.2 fun y => mem_comap.2 ?_) (hN.le o) :)) bN hD
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun g m => ?_
  have z := fun a u b v => (mem_dualAnnihilator g).1 m _ (mul_mem_mul (m := a) (n := b) u v)
  have := in_h1 s (l := fun y => F g (ι y) - F g 1) ⟨continuousOn_const, (((continuous_algebraMap _ _).comp (ct g)).sub continuous_const).continuousOn, rfl, fun u _ v _ => ⟨by simp, by
    have := congrArg (algebraMap _ ℂ_[p]) (z _ (mN u) _ (mN v))
    simp only [sub_mul, mul_sub, one_mul, mul_one, map_sub, map_zero, ← map_mul ι] at this
    simp only [F, LinearMap.comp_apply, Algebra.linearMap_apply, Pi.one_apply]
    linear_combination this⟩⟩ (fun y => by
    have := l1 g y
    rw [ad, show γ * ι y - ι y * γ = γ * (ι y - 1) - (ι y - 1) * γ by noncomm_ring, map_sub, show F g (γ * (ι y - 1)) = 0 from (congrArg (algebraMap _ ℂ_[p]) (z _ bN _ (mN y))).trans (map_zero _),
      show F g ((ι y - 1) * γ) = 0 from (congrArg (algebraMap _ ℂ_[p]) (z _ (mN y) _ bN)).trans (map_zero _), sub_self] at this
    simpa only [sub_sub_sub_cancel_right] using this) y
  simpa [hk, sub_eq_zero] using (algebraMap ℚ_[p] ℂ_[p]).injective (sub_left_injective this)
end ProPGrothendieck.SO.F
