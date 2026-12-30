import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.ProportionalLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.SmallElements

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (W2)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {S : Set (MulAut Y.Q)} {O O₁ : Subgroup Y.Q} {k k' : MulAut Y.Q} {l l₁ : Y.Q → ℂ_[p]} {γ : ℂ_[p]}
theorem finite_orbit_of_class_fixed_by_pow (o : IsOpenCharacteristicSubgroup O) (c : Continuous k) {t : Y.Q} {d : ℕ} (d0 : d ≠ 0) (hd : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((k ^ d) t) = l t) : HomologyLineHasFiniteOrbit p (.zpowers k) O t := by
  let T : Subgroup (MulAut Y.Q) := ⟨⟨⟨{g | Continuous g ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l (g t) = l t}, fun {a b} x y => ⟨x.1.comp y.1, fun l w => (y.2 _ (isForm_comp_of_isOpenInvariant w x.1 (Ke_of_Cr o x.1))).trans (x.2 l w)⟩⟩, continuous_id, fun _ _ => rfl⟩,
    fun {a} x => ⟨continuous_inv_mulAut_of_t2 x.1, fun l w => by simpa using (x.2 _ (isForm_comp_of_isOpenInvariant w (continuous_inv_mulAut_of_t2 x.1) (Ke_of_Cr o (continuous_inv_mulAut_of_t2 x.1)))).symm⟩⟩
  refine ⟨T ⊓ .zpowers k, inf_le_right, relIndex_zpowers_ne_zero_of_pow_mem d0 ⟨⟨continuous_coe_pow c d, hd⟩, Subgroup.npow_mem_zpowers _ d⟩, fun g w => ⟨(Ke_of_Cr o w.1.1).2, fun l l' a a' => ?_⟩⟩
  rw [zC_injective (w.1.2 _ (isForm_padicComplex_comp a)), zC_injective (w.1.2 _ (isForm_padicComplex_comp a'))]
theorem f1_in (o : IsOpenCharacteristicSubgroup O) (c : Continuous k) {n : ℕ} (n0 : n ≠ 0) (h : k ^ n ∈ In Y) {t : Y.Q} (mt : t ∈ O) : HomologyLineHasFiniteOrbit p (.zpowers k) O t := by
  obtain ⟨q, hq⟩ := h
  have := O.quotient_finite_of_isOpen o.1
  obtain ⟨j, j0, -, a⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O) Subgroup.index_ne_zero_of_finite q
  refine finite_orbit_of_class_fixed_by_pow o c (mul_ne_zero n0 j0.ne') fun l w => ?_
  rw [pow_mul, ← hq, ← map_pow, MulAut.conj_apply]
  have e := w.2.2 _ (mul_mem (mul_mem a mt) (inv_mem a)) _ a
  rw [inv_mul_cancel_right, w.2.2 _ a _ mt] at e
  exact add_right_cancel (e.symm.trans (add_comm _ _))
theorem log_multiplier_eq_zero_of_isOfFinOrder {χ : Z.E →* ℤ_[p]ˣ} (h : ∀ e, HasMultiplier₂ (Z.κ e) (χ e)) {e} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (f : IsOfFinOrder (χ e)) : lm p (zC p (χ e)) = 0 := by
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have t := fun (l : Y.Q →* Multiplicative ℤ_[p]) (c : Continuous l) y => ((continuous_toAdd.comp c).tendsto _).comp (tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf s y)
  have t1 : Tendsto (fun k : ℕ => (χ e : ℤ_[p]) ^ p ^ k) atTop (𝓝 1) := o ▸ (tendsto_finsetSum _ fun i _ => ((t l cl _).mul (t m cm _)).sub ((t l cl _).mul (t m cm _))).congr fun k => by
    have := (h (e ^ p ^ k)).2 l m cl cm
    rw [o, mul_one, map_pow, map_pow] at this
    exact this
  obtain ⟨c, a⟩ := exists_log_of_tendsto_pow_one (p := p) (u := ((χ e : ℤ_[p]) : ℚ_[p])) (((continuous_subtype_val.tendsto _).comp t1).congr fun k => PadicInt.coe_pow ..)
  have u : lm p (zC p (χ e)) = algebraMap ℚ_[p] ℂ_[p] c := Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp a).congr fun k => by simp; exact .inl rfl)
  obtain ⟨k, k0, v⟩ := isOfFinOrder_iff_pow_eq_one.1 f
  have := isLog_pow a k
  rw [← PadicInt.coe_pow, ← Units.val_pow_eq_pow_val, v] at this
  rw [u, show c = 0 by simpa [k0.ne'] using tendsto_nhds_unique this log_one_eq_zero, map_zero]
section
variable (hs : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (hS : ∀ k ∈ S, ∃ e, Z.κ e = k)
include hs hS
theorem f1_ho (m : k ∈ S) (o : IsOpenCharacteristicSubgroup O) (h : IsZeroExtendedHom O l) : IsZeroExtendedHom O (lg k l) ∧ (∀ a : ℂ_[p], lg k (a • l) = a • lg k l) ∧ ∀ r : ℕ, lg (k ^ r) l = (r : ℂ_[p]) • lg k l ∧ ∀ N, IsUnipotentLogarithm O (k ^ r) N → N l = (r : ℂ_[p]) • lg k l := by
  obtain ⟨e, rfl⟩ := hS k m
  obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
  replace K : layerInCoordinates O ρ φ := K
  have hJ : ∀ e ∈ (⊤ : Subgroup Z.E), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e _ => hs e
  have he : e ∈ (⊤ : Subgroup Z.E) := trivial
  exact ⟨K.ho hJ he h, K.sm hJ he h, fun r => ⟨K.np hJ he h r, fun N g => K.Lgv hJ he g h⟩⟩
theorem exists_logarithm_proportional (hW : ∀ W, ¬ W2 S W) (ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup S s O G) (m : k ∈ S) (o₁ : IsOpenCharacteristicSubgroup O₁) (h₁ : IsZeroExtendedHom O₁ l₁) (z : lg k l₁ ≠ 0) (m' : k' ∈ S) : ∃ γ, f1S k k' γ := by
  have c : Continuous k := (hS k m).elim fun e q => q ▸ continuous_kappa Z e
  have c' : Continuous k' := (hS k' m').elim fun e q => q ▸ continuous_kappa Z e
  have ab : ∀ O, IsOpenCharacteristicSubgroup O → O ≤ O₁ → ∃ γ : ℂ_[p], ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l = γ • lg k l := fun O o le => by_contra fun no => by
    obtain ⟨s, G, u⟩ := ug O o
    obtain ⟨r, r0, a⟩ := u.2.2.1 k m
    obtain ⟨r', r0', a'⟩ := u.2.2.1 k' m'
    obtain ⟨-, N, g⟩ := u.2.2.2.1 (k ^ (r * r')) (by rw [pow_mul]; exact pow_mem a _)
    obtain ⟨-, N', g'⟩ := u.2.2.2.1 (k' ^ (r * r')) (by rw [pow_mul']; exact pow_mem a' _)
    refine hW O ⟨o, k, m, k', m', _, N, N', g, g', fun a b E => ?_⟩
    have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → a • lg k l + b • lg k' l = 0 := fun l h => by
      have : a • N l + b • N' l = 0 := E l h
      rw [((f1_ho hs hS m o h).2.2 _).2 N g, ((f1_ho hs hS m' o h).2.2 _).2 N' g', smul_comm a, smul_comm b, ← smul_add] at this
      exact (smul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (mul_ne_zero r0 r0'))
    obtain rfl : b = 0 := by_contra fun b0 => no ⟨b⁻¹ * -a, fun l h => by rw [mul_smul, neg_smul, neg_eq_of_add_eq_zero_right (q l h), inv_smul_smul₀ b0]⟩
    refine ⟨by_contra fun a0 => z (f1_inj o.1 (f1_ho hs hS m o₁ h₁).1 fun y my => ?_), rfl⟩
    have := q _ (isForm_indicator_of_le o.1 le h₁)
    rw [zero_smul, add_zero] at this
    rw [← log_indicator_apply_of_mem o c l₁ my, (smul_eq_zero.1 this).resolve_left a0]; rfl
  have dn : ∀ O O', IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → ∀ γ : ℂ_[p], (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O' l → lg k' l = γ • lg k l) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l = γ • lg k l := fun O O' o o' le γ h l a =>
    sub_eq_zero.1 (f1_inj o'.1 (f1_hs (f1_ho hs hS m' o a).1 (f1_ho hs hS m o a).1 γ) fun y my => by
      show lg k' l y - γ * lg k l y = 0
      rw [← log_indicator_apply_of_mem o' c' l my, ← log_indicator_apply_of_mem o' c l my, h _ (isForm_indicator_of_le o'.1 le a)]; simp)
  obtain ⟨γ, h⟩ := ab O₁ o₁ le_rfl
  refine ⟨γ, fun O o => ?_⟩
  have o' : IsOpenCharacteristicSubgroup (O ⊓ O₁) := ⟨o.1.inter o₁.1, fun g cg u a => ⟨o.2 g cg u a.1, o₁.2 g cg u a.2⟩⟩
  obtain ⟨γ', h'⟩ := ab _ o' inf_le_right
  obtain rfl : γ = γ' := smul_left_injective ℂ_[p] z ((h _ h₁).symm.trans (dn _ _ o₁ o' inf_le_right _ h' _ h₁))
  exact dn _ _ o o' inf_le_left _ h'
theorem f1_w1 (m : k ∈ S) (h : ∀ k' ∈ S, ∃ γ, f1S k k' γ) {s e} (w : W1 S s e) : W1 {k} s e := by
  classical
  intro O o k₀ hk
  replace hk : k = k₀ := Eq.symm hk
  subst hk
  obtain ⟨c, c1, c2⟩ := w O o _ m
  choose g hg using h
  let R : List S → List ({k} : Set (MulAut Y.Q)) := List.map fun _ => ⟨k, rfl⟩
  let Λ : List S → ℂ_[p] := fun w => (w.map fun x => g x.1 x.2).prod
  have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ w : List S, IsZeroExtendedHom O ((R w).foldr (lg ·.1) l) ∧ w.foldr (lg ·.1) l = Λ w • (R w).foldr (lg ·.1) l := fun l a w => by
    induction w with
    | nil => exact ⟨a, (one_smul _ _).symm⟩
    | cons x w i =>
      refine ⟨(f1_ho hs hS m o i.1).1, ?_⟩
      show lg x.1 (w.foldr (lg ·.1) l) = (g x.1 x.2 * Λ w) • lg k ((R w).foldr (lg ·.1) l)
      rw [i.2, (f1_ho hs hS x.2 o i.1).2.1, hg x.1 x.2 O o _ i.1, smul_smul, mul_comm]
  refine ⟨c.sum fun w a => .single (R w) (a * Λ w), fun w u => ?_, fun l a => ?_⟩
  · obtain ⟨v, v1, v2⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum u)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset v2), List.length_map]
    exact c1 v v1
  · rw [c2 l a, Finsupp.sum_sum_index (h := fun (w : List ({k} : Set (MulAut Y.Q))) (a : ℂ_[p]) => a • w.foldr (lg ·.1) l) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _]
    refine congrArg _ (Finsupp.sum_congr fun w _ => ?_)
    rw [Finsupp.sum_single_index (h := fun (w : List ({k} : Set (MulAut Y.Q))) (a : ℂ_[p]) => a • w.foldr (lg ·.1) l) (zero_smul _ _), (q l a w).2, smul_smul]
theorem node_of_logarithm_proportional (ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup S s O G) (m : k ∈ S) (m' : k' ∈ S) (R : f1S k k' γ) {x} (h : HoldsForPowersOnAllLayers p (.zpowers k) x) : HoldsForPowersOnAllLayers p (.zpowers k') x := ⟨h.1, fun O n o mx => by
  obtain ⟨P, -, i, H⟩ := h.2 O n o mx
  generalize x ^ n = t at H
  obtain ⟨r, r0, -, mr, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero i (Subgroup.mem_zpowers k)
  obtain ⟨s, G, u⟩ := ug O o
  obtain ⟨r', r0', N, g⟩ := exists_Lg_pow_of_mem_zpowers u m (k ^ r) (Subgroup.npow_mem_zpowers k r)
  have c := continuous_coe_pow (continuous_coe_pow ((hS k m).elim fun e q => q ▸ continuous_kappa Z e : Continuous k) r) r'
  have q : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → lg k' l t = 0 := fun l a => by
    have := log_apply_eq_zero_of_forms_fixed o c (form_fixed_of_unipotent_of_keeps_line o c g (H _ (pow_mem mr r')).2) a
    rw [← pow_mul, ((f1_ho hs hS m o a).2.2 _).1] at this
    rw [R O o l a]
    exact mul_eq_zero_of_right γ ((mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 (mul_ne_zero r0.ne' r0')))
  obtain ⟨e, rfl⟩ := hS k' m'
  obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
  obtain ⟨d, d0, hd⟩ := layerInCoordinates.fx K (J := ⊤) (fun e _ => hs e) trivial q
  exact finite_orbit_of_class_fixed_by_pow o (continuous_kappa Z e) d0 hd⟩
end
end ProPGrothendieck.SO.S
