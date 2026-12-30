import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Coinduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotients

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.SO.V ProPGrothendieck.SO.D Multiplicative Subgroup PadicInt
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] (l : Bool → G →* Multiplicative ℤ_[p])
def CupProductBoundsModP : Prop := ∃ u : G → ZMod p, Continuous u ∧ ∀ g h, u (g * h) = u g + u h + toZMod (l true g).toAdd * toZMod (l false h).toAdd
variable {l}
theorem hb_of_comp_subtype_of_not_dvd_index [IsTopologicalGroup G] {O : Subgroup G} (o : IsOpen (O : Set G)) (i : ¬ p ∣ O.index) (h : CupProductBoundsModP fun b => (l b).comp O.subtype) : CupProductBoundsModP l := by
  obtain ⟨u, c, e⟩ := h
  have := O.fintypeOfIndexNeZero fun z => i (z ▸ dvd_zero p)
  have := QuotientGroup.discreteTopology o
  let σ : SO.V.Sc O := ⟨Quotient.out, Quotient.out_eq⟩
  let a (b) (g : G) := toZMod (l b g).toAdd
  have n : (Fintype.card (G ⧸ O) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.card_eq_fintype_card (α := G ⧸ O) ▸ i)
  refine ⟨fun g => (∑ q, (u (ka σ g q) + a true (σ.1 q) * a false (σ.1 (g⁻¹ • q)) - a true (σ.1 q) * a false (σ.1 q))) / Fintype.card (G ⧸ O), (continuous_of_discreteTopology (f := (· / _))).comp (continuous_finsetSum _ fun q _ =>
    ((c.comp (continuous_sectionCocycle₂ o σ q)).add ((continuous_of_discreteTopology (f := fun r => _ * a false (σ.1 r))).comp (continuous_inv.smul continuous_const))).sub continuous_const), fun g h => ?_⟩
  have s (f : G ⧸ O → ZMod p) (g : G) : ∑ q, f (g⁻¹ • q) = ∑ q, f q := Equiv.sum_comp (MulAction.toPerm g⁻¹) f
  have k (b g q) : toZMod ((l b).comp O.subtype (ka σ g q)).toAdd = -a b (σ.1 q) + a b g + a b (σ.1 (g⁻¹ • q)) := by simp [ka, a]
  have s1 := s (fun q => a true (σ.1 q)) g
  have s2 := s (fun q => a false (σ.1 (g⁻¹ • q))) (g * h * g⁻¹)
  have s3 := s (fun q => u (ka σ h q)) g
  have s4 := s (fun q => a true (σ.1 q) * a false (σ.1 (h⁻¹ • q))) g
  have s5 := s (fun q => a true (σ.1 q) * a false (σ.1 q)) g
  beta_reduce
  rw [← add_div, div_add' _ _ _ n, div_left_inj' n]
  simp only [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, sectionCocycle_mul₃, e, k, add_mul, mul_add, neg_mul, mul_neg, neg_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s2 ⊢
  linear_combination s3 + s4 - s5 + a false h * s1 + a true g * s2
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {m : Bool → Y.Q →* Multiplicative ℤ_[p]} (c : ∀ b, Continuous (m b))
include c
theorem hb_of_not_isUnit_om (n : ¬ IsUnit (om p Y.a Y.b (m true) (m false))) : CupProductBoundsModP m := by
  let r (y) : cuH (ZMod p) := ⟨0, 0, toZMod (m true y).toAdd, toZMod (m false y).toAdd, 0⟩
  obtain ⟨t, ⟨a, b, d⟩, -⟩ := Y.sf.2.2 _ (fun a => ⟨1, by simpa using centralExtension_pow_prime Y.odd a⟩) (r ∘ Y.a) (r ∘ Y.b) (by
    rw [centralExtension_relator, centralExtension_one]; congr; simpa [om, r] using show toZMod _ = 0 from ker_toZMod.ge n)
  have k (f : cuH (ZMod p) → ZMod p) (h) (s : Y.Q →* Multiplicative (ZMod p)) (x : Continuous s) (w : ∀ y, f (r y) = (s y).toAdd) : ∀ y, f (t y) = (s y).toAdd := DFunLike.congr_fun (zmod_character_ext_on_generators Y (t := (cuP f h).comp t) (a.comp _) ((IsLocallyConstant.iff_continuous _).2 x)
    (funext fun i => (congrArg f (congrFun b i)).trans (w _)) (funext fun i => (congrArg f (congrFun d i)).trans (w _)))
  let ζ := AddMonoidHom.toMultiplicative (toZMod (p := p)).toAddMonoidHom
  refine ⟨fun y => (t y).z, (a.comp _).continuous, fun g h => ?_⟩
  simp only [map_mul, centralExtension_mul, k (·.x) (fun _ _ => rfl) 1 continuous_const fun _ => rfl, k (·.v) (fun _ _ => rfl) (ζ.comp (m true)) (SO.U.continuous_padicInt_toZMod₂.comp (c _)) fun _ => rfl, k (·.w) (fun _ _ => rfl) (ζ.comp (m false)) (SO.U.continuous_padicInt_toZMod₂.comp (c _)) fun _ => rfl]
  simp [ζ]
theorem not_isUnit_om_of_hb_comp [IsTopologicalGroup G] {q : G →* Y.Q} (cq : Continuous q) (s : Function.Surjective q) (k : q.ker ≤ primeSetResidualKernel {p} {1}) (h : CupProductBoundsModP fun b => (m b).comp q) : ¬ IsUnit (om p Y.a Y.b (m true) (m false)) := by
  obtain ⟨u, cu, e⟩ := h
  let t : G →* cuH (ZMod p) := .mk' (fun g => ⟨0, 0, toZMod (m true (q g)).toAdd, toZMod (m false (q g)).toAdd, u g⟩) fun g h => by simp [centralExtension_mul, e]
  have z (b) := SO.U.continuous_padicInt_toZMod₂.comp ((c b).comp cq)
  obtain ⟨τ, w⟩ : ∃ τ : Y.Q →* cuH (ZMod p), ∀ g, τ (q g) = t g := ⟨_, q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨t, k.trans (sInf_le ⟨inferInstance, (((IsLocallyConstant.iff_continuous _).2 ((z true).prodMk ((z false).prodMk cu))).comp
    fun x => (⟨0, 0, x.1, x.2.1, x.2.2⟩ : cuH (ZMod p))).isOpen_fiber 1, fun r a b => (IsPGroup.to_subgroup (fun a => ⟨1, by simpa using centralExtension_pow_prime Y.odd a⟩) t.range).exists_card_eq.elim fun j d =>
      (Nat.prime_dvd_prime_iff_eq a hp.1).1 (a.dvd_of_dvd_pow (d ▸ index_ker t ▸ b)), by simp⟩)⟩⟩
  have v : ∀ y, (τ y).x = 0 ∧ (τ y).v = toZMod (m true y).toAdd ∧ (τ y).w = toZMod (m false y).toAdd := s.forall.2 fun g => w g ▸ ⟨rfl, rfl, rfl⟩
  have := congrArg cuH.z ((centralExtension_relator _ _).symm.trans ((map_relator₂ τ _ _).symm.trans ((congrArg τ Y.sf.2.1).trans τ.map_one)))
  exact ker_toZMod.le (show toZMod _ = 0 by simpa [om, v, centralExtension_one] using this)
omit c in
theorem exists_two_forms_killing_om_eq_one (z : Y.Q) : ∃ m : Bool → Y.Q →* Multiplicative ℤ_[p], (∀ b, Continuous (m b) ∧ m b z = 1) ∧ om p Y.a Y.b (m true) (m false) = 1 := by
  classical
  choose f f1 f2 f3 using fun j : Fin Y.g ⊕ Fin Y.g => FinitelyGeneratedFields.et_ex Y.sf (Pi.single j 1 ∘ .inl) (Pi.single j 1 ∘ .inr)
  have : Nontrivial (Fin Y.g) := Fin.nontrivial_iff_two_le.2 Y.sf.1
  obtain ⟨j, h⟩ := Finite.exists_max fun j => ‖(f j z).toAdd‖
  obtain ⟨i, n⟩ := exists_ne (j.elim id id)
  choose s hs using fun k => show (f j z).toAdd ∣ (f k z).toAdd from (ValuationRing.dvd_total _ _).elim id fun ⟨y, e⟩ => (eq_or_ne (f k z).toAdd 0).elim (· ▸ dvd_zero _) fun o => e ▸ (isUnit_iff.2 (y.norm_le_one.antisymm
    ((le_mul_iff_one_le_right (norm_pos_iff.2 o)).1 ((h k).trans_eq ((congrArg _ e).trans (norm_mul _ _)))))).mul_right_dvd.2 dvd_rfl
  let g (k) : Y.Q →* Multiplicative ℤ_[p] := .mk' (fun y => ofAdd ((f k y).toAdd - (f j y).toAdd * s k)) fun a b => toAdd.injective (by simp; ring)
  refine ⟨fun b => g (b.rec (.inr i) (.inl i)), fun b => ⟨(continuous_toAdd.comp (f1 _)).sub ((continuous_toAdd.comp (f1 _)).mul_const _), sub_eq_zero.2 (hs _)⟩, (Finset.sum_eq_single i (fun k _ o => ?_) (by simp)).trans ?_⟩
  · rcases j with j | j <;> simp [g, f2, f3, Pi.single_apply, o]
  · rcases j with j | j <;> simp [g, f2, f3, show i ≠ j from n]
end ProPGrothendieck.SO.W
end
section
namespace ProPGrothendieck.SO.W
open Subgroup
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [CommGroup C] (c : ∀ f : C, ∀ n : ℕ, ¬ p ∣ n → f ^ n = 1 → f = 1)
theorem exists_commute_of_coprime_action (n : ℕ) : ∀ (N A : Type) [Group N] [Finite N] [Group A] [Finite A] (a : A →* N) (S : Subgroup N) [S.Normal] (f : N →* C), Nat.card N = n → ¬ p ∣ Nat.card A → IsPGroup p S → ∀ y ∈ S, ∃ x ∈ S, f x = f y ∧ ∀ g, Commute (a g) x := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  rintro N A _ _ _ _ a S nS f rfl k s y m
  by_cases o : S ⊓ f.ker = ⊥
  · exact ⟨y, m, rfl, fun g => mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (o.le ⟨S.mul_mem (nS.conj_mem y m _) (S.inv_mem m), by simp⟩))⟩
  let Z := S ⊓ f.ker ⊓ centralizer (S ⊓ f.ker : Subgroup N)
  have z : Z ≠ ⊥ := fun e => by
    have := (nontrivial_iff_ne_bot _).2 o
    have := (s.to_le (inf_le_left (b := f.ker))).center_nontrivial
    obtain ⟨x, u⟩ := exists_ne (1 : center (S ⊓ f.ker : Subgroup N))
    exact u (Subtype.ext (Subtype.ext (e.le ⟨x.1.2, fun g v => congrArg Subtype.val (mem_center_iff.1 x.2 ⟨g, v⟩)⟩)))
  have := nS.map _ (QuotientGroup.mk'_surjective Z)
  obtain ⟨_, ⟨x, u, rfl⟩, v, w⟩ := ih _ ((card_eq_card_quotient_mul_card_subgroup Z).symm ▸ lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).2 z)) (N ⧸ Z) A ((QuotientGroup.mk' Z).comp a) (S.map (QuotientGroup.mk' Z))
    (QuotientGroup.lift Z f fun _ h => h.1.2) rfl k (s.map _) _ ⟨y, m, rfl⟩
  let : CommGroup Z := { mul_comm := fun a b => Subtype.ext (b.2.2 _ a.2.1) }
  let d (g) : Z := ⟨x⁻¹ * (a g * x * (a g)⁻¹), QuotientGroup.eq.1 (mul_inv_eq_iff_eq_mul.2 (w g).eq).symm⟩
  have := Fintype.ofFinite A
  obtain ⟨t, e⟩ := ((s.to_le (inf_le_left.trans inf_le_left : Z ≤ S)).powEquiv' k).surjective (∏ g, d g)
  refine ⟨x * t, mul_mem u t.2.1.1, by rw [map_mul, show f t = 1 from t.2.1.2, mul_one]; exact v, fun g => mul_inv_eq_iff_eq_mul.1 ?_⟩
  have : d g * MulAut.conjNormal (a g) t = t := ((s.to_le (inf_le_left.trans inf_le_left : Z ≤ S)).powEquiv' k).injective ((show (d g * MulAut.conjNormal (a g) t) ^ Nat.card A = ∏ g, d g by
    rw [mul_pow, ← map_pow, show t ^ Nat.card A = _ from e, map_prod, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Equiv.prod_comp (Equiv.mulLeft g) d]
    exact Finset.prod_congr rfl fun h _ => Subtype.ext (by simp [d, mul_assoc])).trans e.symm)
  exact .trans (by simp [d, mul_assoc]) (congrArg (x * ·.1) this)
include c in
theorem exists_invariant_class_pElement {Φ : Type} [Group Φ] [Finite Φ] (H : Subgroup Φ) [H.Normal] (i : ¬ p ∣ H.index) (f : H →* C) (n : f ≠ 1) (e : ∀ g x, f (MulAut.conjNormal g x) = f x) :
    ∃ x : H, f x ≠ 1 ∧ (∃ k, x ^ p ^ k = 1) ∧ ∀ g : Φ, ∃ h ∈ H, g * x * g⁻¹ = h * x * h⁻¹ := by
  obtain ⟨P⟩ : Nonempty (Sylow p H) := inferInstance
  have t (x : H) : f.transfer x = f x ^ H.index := by
    let := H.fintypeQuotientOfFiniteIndex
    rw [f.transfer_def default, leftTransversals.diff, index, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun q _ => .trans (congrArg f (Subtype.ext ?_)) (e ((default : H.LeftTransversal).2.leftQuotientEquiv q).1⁻¹ x)
    have : x.1⁻¹ • q = q := by
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      exact QuotientGroup.eq.2 (by simpa using ‹H.Normal›.conj_mem' _ x.2 y)
    simp [smul_apply_eq_smul_apply_inv_smul, this, mul_assoc]
  obtain ⟨y, m, o⟩ : ∃ y ∈ P.1, f y ≠ 1 := by
    by_contra! o
    exact n (MonoidHom.ext fun x => c _ _ (mt (dvd_trans · (index_dvd_of_le (show P.1 ≤ f.ker from o))) P.not_dvd_index) ((map_pow f _ _).symm.trans (f.ker.pow_index_mem x)))
  let S := P.1.map H.subtype
  have s : IsPGroup p (S.subgroupOf (normalizer (S : Set Φ))) := (P.2.map _).comap_subtype
  have k : ¬ p ∣ (S.subgroupOf (normalizer (S : Set Φ))).index := fun h => (hp.1.dvd_mul.1 (index_map_subtype P.1 ▸ h.trans (relIndex_dvd_index_of_le le_normalizer))).elim P.not_dvd_index i
  obtain ⟨A, a⟩ := exists_right_complement'_of_coprime (N := S.subgroupOf (normalizer (S : Set Φ))) (s.exists_card_eq.elim fun j h => h ▸ (hp.1.coprime_iff_not_dvd.2 k).pow_left j)
  obtain ⟨⟨_, x0⟩, ⟨x, u, rfl⟩, v, w⟩ := exists_commute_of_coprime_action _ _ A A.subtype _ (f.transfer.comp (Subgroup.subtype _)) rfl (a.symm.index_eq_card ▸ k) s ⟨y, le_normalizer ⟨y, m, rfl⟩⟩ ⟨y, m, rfl⟩
  refine ⟨x, fun z => o (c _ _ i ((t y).symm.trans (v.symm.trans ((t x).trans (by rw [z, one_pow]))))), (P.2 ⟨x, u⟩).imp fun _ => congrArg Subtype.val, fun g => ?_⟩
  obtain ⟨h, b, r, d, rfl⟩ := mem_sup_of_normal_left.1 (((sup_comm _ _).trans P.normalizer_sup_eq_top).ge (mem_top g))
  obtain ⟨⟨l, z⟩, q⟩ := a.2 ⟨r, d⟩
  obtain rfl : l.1.1 * z.1.1 = r := congrArg Subtype.val q
  exact ⟨_, mul_mem b (map_subtype_le _ l.2), by simp [mul_assoc, (show Commute z.1.1 x.1 from congrArg Subtype.val (w z).eq).left_comm]⟩
end ProPGrothendieck.SO.W
end
