import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.AdelicCell
noncomputable section
open scoped Classical
open Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa localToAdelicGL localComponentGL prodGL transl transl_single)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
open Top.InductionDescent₂
open GaloisLifts.Classicality₂.ClassicalControl (upU mem_upperUnipotent_iff₂ val_diag integralGL_eq_maxCompact loc_mem)

open MulAction in
theorem hs_flip {G : Type} [Group G] {U : Subgroup G} {a b : G} (h : a * b ∈ U) (z : G) {F : G → ℂ} (on : ∀ y ∈ U, F y = F 1) (off : ∀ y ∉ U, F y = 0) :
    hs U b (fun y => F (z * y)) = hs U a fun y => F (y⁻¹ * z) := by
  have e (x y : G) : F (x⁻¹ * y) = if (x : G ⧸ U) = y then F 1 else 0 := by
    split_ifs with c
    exacts [on _ (QuotientGroup.eq.1 c), off _ (mt QuotientGroup.eq.2 c)]
  have s (O : Set (G ⧸ U)) (z : G ⧸ U) : (∑ᶠ y ∈ O, if y = z then F 1 else 0) = if z ∈ O then F 1 else 0 := by
    rw [finsum_eq_single _ z fun y n => by simp [n], finsum_eq_if, if_pos rfl]
  have i (a z : G) (m : (z : G ⧸ U) ∈ orbit U (a : G ⧸ U)) : ((z⁻¹ : G) : G ⧸ U) ∈ orbit U ((a⁻¹ : G) : G ⧸ U) := by
    obtain ⟨k, m⟩ := m
    exact ⟨⟨((k * a)⁻¹ * z)⁻¹, inv_mem (QuotientGroup.eq.1 m)⟩, QuotientGroup.eq.2 (by simp [mul_assoc])⟩
  have e' := e z⁻¹
  simp only [inv_inv, eq_comm (a := ((z⁻¹ : G) : G ⧸ U))] at e'
  simp only [hs, e, e', QuotientGroup.out_eq', s]
  rw [← (QuotientGroup.eq (a := a⁻¹) (b := b)).2 (by rwa [inv_inv])]
  exact if_congr ⟨fun m => by simpa using i _ _ m, i _ _⟩ rfl rfl

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {v : Pl K} {S : Finset (Pl K)} {r : Pl K → ℕ} {ξ : Top.Chars K N ℂ}

variable (S ξ) in
def chr : Tor N S →* ℂ := ⟨⟨fun t => ∏ v : S, ∏ i, ξ v i (t v i), by simp⟩, by simp [Finset.prod_mul_distrib]⟩

theorem chr_single (v : S) (t : Fin N → (Fv K v)ˣ) : chr S ξ (Pi.mulSingle v t) = ∏ i, ξ v i (t i) :=
  (Fintype.prod_eq_single v fun w ne => by simp [ne]).trans (by simp)

variable (ξ) in
theorem isBor {u} (hu : u ∈ uni N S) (t : Tor N S) : ∃ t', (ξ.on S fun _ => ⊤).IsBorelAt (u * tor t) t' ∧ ∏ v ∈ S, ∏ i, ξ v i (t' v i) = chr S ξ t := by
  have U (v) (h : v ∈ S) := mem_upperUnipotent_iff₂.1 ((mem_uni.1 hu).1 ⟨v, h⟩)
  refine ⟨fun v => if h : v ∈ S then t ⟨v, h⟩ else 1, ⟨fun v n => by simpa [tor_off n] using (mem_uni.1 hu).2 v n, fun v h i j c => ?_, fun v (h : v ∈ S) i => ?_⟩, ?_⟩
  · simp [cmp_tor ⟨v, h⟩, val_diag, (U v h).1 c]
  · simp [cmp_tor ⟨v, h⟩, val_diag, (U v h).2, h]
  · rw [← Finset.prod_coe_sort]; simp [chr]

theorem of_isBor {h t} (H : (ξ.on S fun _ => ⊤).IsBorelAt h t) : ∃ u ∈ uni N S, h = u * tor fun v : S => t v := by
  refine ⟨h * tor (fun v : S => t v)⁻¹, mem_uni.2 ⟨fun v => ?_, fun v n => by simpa [tor_off n] using H.off v n⟩, by rw [map_inv, inv_mul_cancel_right]⟩
  rw [map_mul, cmp_tor, mem_upperUnipotent_iff₂, Units.val_mul, val_diag]
  exact ⟨fun i j c => by simp [H.tri v v.2 i j c], fun i => by simp [(H.diag v v.2 i).1]⟩

variable {lev : ∀ v, 0 < r v ↔ v ∈ S}

theorem hecke_fn (n : v ∉ S) (i : Fin N) (φ z) : transl ℂ (ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N (i + 1))) ((cell N lev).fn φ).1 z =
    Top.hecke v i (fun g => ((cell N lev).fn φ).1 g⁻¹) z⁻¹ := by
  obtain ⟨z, y, h, rfl⟩ : ∃ z' y, localComponentGL v z' = 1 ∧ z = z' * localToAdelicGL v y := ⟨z * (localToAdelicGL v (localComponentGL v z))⁻¹, localComponentGL v z, by simp [cmp_loc], by group⟩
  rw [← IwahoriCellEigenvector.zero, transl_dbl, IwahoriCellEigenvector.zero, integralGL_eq_maxCompact, hecke_eq_hs]
  have := hs_flip (U := Loc.maxCompact _ _) (a := dg v i) (b := UnitaryTraceFormula.tk v N (i + 1)) (F := fun y => ((cell N lev).fn φ).1 (z * localToAdelicGL v y))
    (by simpa [dg, GaloisLifts.Classicality₂.ClassicalControl.it_diag_eq_inv] using GaloisLifts.Classicality₂.ClassicalControl.inv_it_dg_mul_tk_mem_maxCompact (v := v) i) y
    (fun k m => by rw [map_one, mul_one]; exact mem_fn.1 ((cell N lev).fn φ).2 _ _ (loc_mem ((km_eq_maxCompact_of_not_mem lev n).ge m)))
    fun k m => Cell.fn_off fun ⟨t, u, hu, j, hj, (e : _ = u * tor t * j)⟩ => m (by
      rw [show k = localComponentGL v u * localComponentGL v j by simpa [h, cmp_loc, tor_off n] using congrArg (localComponentGL v) e]
      exact mul_mem ((mem_uni.1 hu).2 v n) (((mem_principalLevel_iff₃ lev).1 hj).2 v n))
  simpa only [mul_inv_rev, inv_inv, (localToAdelicGL v).map_mul, ← (localToAdelicGL v).map_inv, ← mul_assoc, ← comm_loc h] using this

variable (hξ : (cell N lev).Inv (chr S ξ))

include hξ in
theorem fn_mem : (fun g => ((cell N lev).fn (chr S ξ)).1 g⁻¹) ∈ (ξ.on S fun _ => ⊤).ind ℂ := by
  refine ⟨(fn_smooth (isOpen_principalLevel₂ lev) _).comp_continuous continuous_inv, fun h t H g => ?_, _, (cell N lev).cpt, fun g ne => ?_⟩
  · obtain ⟨u, hu, e : h = u * (cell N lev).d _⟩ := of_isBor H
    rw [← Finset.prod_coe_sort]
    refine (Cell.fn_mul_d_mul_eq_character_mul hξ hu (fun v => t v) _).symm.trans ?_
    rw [← e, mul_inv_rev, mul_inv_cancel_left]
  · obtain ⟨t, u, hu, j, hj, e : _ = u * tor t * j⟩ := Cell.fn_ne ne
    obtain ⟨t', H, -⟩ := isBor ξ hu t
    exact ⟨_, t', H, by rw [← mul_inv_eq_of_eq_mul e, mul_inv_cancel_left]; exact inv_mem hj⟩

def toInd : MonoidAlgebra ℂ (GLa K N) →ₗ[ℂ] (ξ.on S fun _ => ⊤).ind ℂ :=
  (LinearMap.funLeft ℂ ℂ (·⁻¹) ∘ₗ (transl ℂ).toLinearMap.flip ((cell N lev).fn (chr S ξ)).1).codRestrict _ fun x => by
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single g c =>
      refine (congrArg (· ∈ _) (funext fun y => ?_)).mp (Submodule.smul_mem _ c (Top.Chr.left_mem _ _ (fn_mem hξ) g⁻¹))
      simp [transl_single]

theorem toInd_apply (x g) : (toInd hξ x).1 g = transl ℂ x ((cell N lev).fn (chr S ξ)).1 g⁻¹ := rfl

theorem toInd_zero (x) : toInd hξ x = 0 ↔ transl ℂ x ((cell N lev).fn (chr S ξ)).1 = 0 :=
  ⟨fun h => funext fun g => by simpa [h] using (toInd_apply hξ x g⁻¹).symm, fun h => by ext g; simp [toInd_apply, h]⟩

theorem toInd_left (g x h) : (toInd hξ (.single g 1 * x)).1 h = (toInd hξ x).1 (g⁻¹ * h) := by simp [toInd_apply, transl_single]

theorem toInd_hecke (n : v ∉ S) (i : Fin N) {T} (hT : T - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N (i + 1)) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (lv N r)).ideal) (x) :
    (toInd hξ (x * T)).1 = Top.hecke v i (toInd hξ x).1 := by
  ext g
  rw [toInd_apply, map_mul, Module.End.mul_apply, ArithmeticGroupCohomology.Level.Act.congr ℂ hT (Subtype.prop _)]
  simp only [hecke_eq_sum, toInd_apply]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, Finset.sum_add_distrib]
  | single y c => simp only [transl_single, hecke_fn n, hecke_eq_sum, Finset.smul_sum, mul_inv_rev, inv_inv, mul_assoc]

theorem toInd_onto {P} (T : (cell N lev).IsCellTranslationOperator P (cell N lev).τ) : Function.Surjective (toInd hξ) := by
  rintro ⟨f, sm, eq, D, cpt, supp⟩
  obtain ⟨s, -, cov⟩ := cpt.elim_nhds_subcover (fun y => (·⁻¹ * y) ⁻¹' lv N r) fun y _ =>
    ((isOpen_principalLevel₂ lev).preimage (continuous_inv.mul continuous_const)).mem_nhds (by simp)
  refine (T.onto hξ (f := fun g => f g⁻¹) (sm.comp_continuous continuous_inv) (fun u hu t g => ?_) s fun y ne => ?_).imp fun x h =>
    by ext g; simp [toInd_apply, h]
  · obtain ⟨t', H, e⟩ := isBor ξ hu t
    refine (eq _ _ H (u * tor t * g)⁻¹).symm.trans ?_
    rw [mul_inv_rev, inv_mul_cancel_right, ← e]; rfl
  · obtain ⟨h, t, H, m⟩ := supp _ ne
    obtain ⟨u, hu, e : h = u * (cell N lev).d _⟩ := of_isBor H
    obtain ⟨g, hg, m⟩ := Set.mem_iUnion₂.1 (cov m)
    exact ⟨g, hg, fun v => t v, u, hu, (y⁻¹ * h)⁻¹ * g, m, by rw [← e]; group⟩

def vals : Additive (Tor N S) →+ S × Fin N → ℤ := .mk' (fun t i => ord (t.toMul i.1 i.2)) fun _ _ => funext fun _ => ord_mul ..

theorem vals_onto : Function.Surjective (vals (N := N) (S := S)) := fun n => by
  choose t h using fun (v : S) i => ord_onto v.1 (n (v, i))
  exact ⟨.ofMul t, funext fun i => h i.1 i.2⟩

theorem cofinal (t : Tor N S) : ∃ n : ℕ, ∀ v, Antitone fun i => ‖(t v i * tau v.1 i ^ n).1‖ := by
  refine Eventually.exists (f := atTop) ?_
  simp only [antitone_iff_forall_lt, eventually_all, ord_le, ord_mul, ord_pow, ord_tau]
  intro v i j h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (ord (t v i) - ord (t v j))] with n hn
  nlinarith [show (i : ℤ) + 1 ≤ j by omega]

variable (lev)
include lev

theorem vals_ker (t : Tor N S) (h : tor t ∈ lv N r) : vals (.ofMul t) = 0 := funext fun ⟨v, i⟩ => by
  have := Loc.mem_maxCompact.1 (integralGL_eq_maxCompact.le (IwahoriCellEigenvector.le_max ((tor_mem lev).1 h v))) i i
  rw [← map_inv, val_diag, val_diag] at this
  exact ord_zero.2 (le_antisymm_iff.2 (by simpa [inv_le_one₀] using this))

theorem vals_fin : ∃ s : Finset (Tor N S), ∀ t : Tor N S, vals (.ofMul t) = 0 → ∃ b ∈ s, tor (b⁻¹ * t) ∈ lv N r := by
  have cpt : IsCompact {t : Tor N S | ∀ v i, (t v i).1 ∈ Metric.sphere 0 1} := isCompact_pi_infinite fun v : S => isCompact_pi_infinite fun _ : Fin N =>
    Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : Fv K v) 1) fun x h => ⟨.mk0 x (by rintro rfl; simp at h), rfl⟩
  obtain ⟨s, -, cov⟩ := cpt.elim_nhds_subcover (fun b => {t | tor (b⁻¹ * t) ∈ lv N r}) fun b _ => by
    show ∀ᶠ t in 𝓝 b, tor (b⁻¹ * t) ∈ lv N r
    simp only [tor_mem lev, fun (v : S) t => IwahoriCellEigenvector.diag_mem (v := v.1) (N := N) (t := t) ((lev v).2 v.2), eventually_all]
    intro v i
    have : Continuous fun t : Tor N S => ‖((b v i)⁻¹).1 * (t v i).1 - 1‖ := by fun_prop
    exact (this.tendsto' b 0 (by simp)).eventually_le_const (pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ v.1)) _)
  refine ⟨s, fun t h => ?_⟩
  obtain ⟨b, hb, m⟩ := Set.mem_iUnion₂.1 (cov (a := t) fun v i => mem_sphere_zero_iff_norm.2 (ord_zero.1 (congrFun h (v, i))))
  exact ⟨b, hb, m⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
