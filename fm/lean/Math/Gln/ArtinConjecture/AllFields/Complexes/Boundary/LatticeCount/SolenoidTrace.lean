import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.BlockTriangular
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.SmoothFamilies
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.HaarMeasure
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist kuhn)
attribute [-simp] coe_units_inv
open Blk (pm)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (b : Bool)
  (T : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) → LeviMatrix₅ n K → Set (Fin n → Af K) → R)

def tau (s : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1))) (m : LA n K) (U : Set (Fin n → Af K)) : R := wt R X b m * T s (vl m⁻¹) (zt X b m '' U)
def sol (s : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1))) (ψ : AdelicParabolicSubgroup n X b → R) (m : LA n K) : R := integ (tau X b T s m) fun w => ψ (pc X b w m)

variable {X b T} {s : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1))} {m m' : LA n K} {U : Set (Fin n → Af K)} {y y' : LeviMatrix₅ n K} {z : Fin n → Af K} {ψ : AdelicParabolicSubgroup n X b → R}

theorem isSchwartz_comp_parabolicCell₂ (h : IsSch .univ ψ) : IsSch .univ fun x : LA n K × _ => ψ (pc X b x.2 x.1) :=
  h.precomp (Function.LeftInverse.isClosedEmbedding (f := fun a => (lv a, wOf a)) (g := fun x : LA n K × _ => pc X b x.2 x.1) (fun _ => by simp)
    (continuous_leviComponent.prodMk cont_wOf) (by simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using (continuous_parabolicCell₂ (n := n) X b).comp continuous_swap))
theorem isSchwartz_parabolicCell_slice (h : IsSch .univ ψ) (m) : IsSch .univ fun w => ψ (pc X b w m) := isSchwartz_slice₂ (isSchwartz_comp_parabolicCell₂ h) m

variable (hT : IsRadTrace X b T)
include hT

theorem T_tame (t : IsTest .univ U) (e : idem (wild p K) • y = idem (wild p K) • y') (h : idem (wild p K) • z = 0) : T s y ((z + ·) '' U) = T s y' U := by
  rw [hT.tame s y U z t h, e, ← hT.tame s y' U 0 t (smul_zero _)]; simp
theorem T_wild (t : IsTest .univ U) (e : idem (wild p K) • y = idem (wild p K) • y') : T s y U = T s y' U := by
  simpa using T_tame hT t e (smul_zero _)

theorem tau_dist (s m) : IsDist .univ (tau X b T s m) := (dist_image (zt X b m).isHomeomorph (hT.dist _ _)).const_mul _
theorem tau_closed (s m) (t : IsTest .univ U) : cob (tau X b T · m U) s = 0 :=
  (ArtinSoluble.Z.K.cob_mul _).trans (by rw [hT.closed _ _ _ (test_image (zt X b m).isHomeomorph t), mul_zero])
theorem tau_tame (t : IsTest .univ U) (h : idem (wild p K) • z = 0) : tau X b T s m ((z + ·) '' U) = tau X b T s m U := by
  rw [tau, tau, ← T_tame hT (z := zt X b m z) (test_image (zt X b m).isHomeomorph t) rfl (by rw [smul_inverseOffDiagonal, h]; simp [inverseOffDiagonal_apply])]
  simp only [Set.image_image, inverseOffDiagonal_add]

theorem tau_wild (t : IsTest .univ U) (e : pm (wild p K) m = pm (wild p K) m') : tau X b T s m U = tau X b T s m' U := by
  have k := test_image (zt X b m').isHomeomorph t
  rw [tau, tau, show zt X b m '' U = ((lm X b (m⁻¹ * m')).val *ᵥ ·) '' (zt X b m' '' U) by rw [Set.image_image]; exact Set.image_congr (by simp [inverseOffDiagonal_apply]),
    scale X (hT.dist _ _) (fun _ _ t => T_tame hT t rfl) (by simp [part_lm, e]) k,
    T_wild hT k ((leviPart_eq_iff₂ m⁻¹ m'⁻¹ _).1 (by rw [map_inv, map_inv, e]))]
  simp [wt, mul_assoc]

theorem integ_tame {W : Type} [AddCommGroup W] [Module R W] {F : _ → W} (k : IsSch .univ F) (e : pm (wild p K) m = pm (wild p K) m')
    (h : idem (wild p K) • z = 0) : (integ (tau X b T s m) fun w => F (z + w)) = integ (tau X b T s m') F := integ_eq fun x ne => by
  rw [← tau_wild hT (k.fibre ne) e, ← tau_tame hT (z := -z) (k.fibre ne) (by simp [h]), Set.image_add_left']; rfl

theorem tau_smooth (nil : IsNilpotent (p : R)) (s U) (t : IsTest .univ U) : IsLocallyConstant (tau X b T s · U) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun m => ?_
  have k := test_image (zt X b m).isHomeomorph t
  have w : IsLocallyConstant (wt R X b (n := n)) :=
    (eps_smooth (p := p) (.univ : Set (Pl K)) nil).comp_continuous (continuous_of_val (f := GeneralLinearGroup.det.comp (lm X b)) (cont_lm X b).matrix_det)
  have c : Continuous fun x : LA n K × _ => zt X b x.1 x.2 := by
    simp only [inverseOffDiagonal_apply]; exact ((cont_lm X b).comp continuous_inv).fst'.matrix_mulVec (continuous_snd.const_smul (sg X))
  have c' : Continuous fun x : LA n K × _ => (zt X b x.1).symm x.2 := by
    simp only [inverseOffDiagonal_symm_apply]; exact ((cont_lm X b).fst'.matrix_mulVec continuous_snd).const_smul (sg X)
  filter_upwards [w.eventually_eq m, ((hT.smooth s _ k).comp_continuous (continuous_leviVal₂.comp continuous_inv)).eventually_eq m,
    t.1.eventually_forall_of_forall_eventually (x₀ := m) (P := fun x w => zt X b x w ∈ zt X b m '' U) fun w h => (k.2.preimage c).mem_nhds ⟨w, h, rfl⟩,
    k.1.eventually_forall_of_forall_eventually (x₀ := m) (P := fun x w => (zt X b x).symm w ∈ U)
      fun _ ⟨w, h, e⟩ => (t.2.preimage c').mem_nhds (by simpa [← e])] with x a1 a2 a3 a4
  rw [tau, a1, (show zt X b x '' U ⊆ zt X b m '' U from Set.image_subset_iff.2 a3).antisymm fun w h => ⟨_, a4 w h, by simp⟩]
  exact congrArg _ a2

theorem tau_eqv (γ δ : par (endSub n K b)) (t : IsTest .univ U) (e : (el X (ql b γ))⁻¹ * m' * el X (ql b δ) = m) :
    tau X b T (s.map ((γ.1, δ.1) * ·)) m' {w | wOf ((ep X b γ)⁻¹ * pc X b w m' * ep X b δ) ∈ U} = tau X b T s m U := by
  obtain ⟨V, v, hV⟩ := extend_test (i := blockMat X b (vl m⁻¹)) (by simpa only [Function.comp_def] using (continuous_blockMat₂ X b).comp (.prodMk_right (vl m⁻¹))) cont_zOf (offDiagonal_blockMat X b _)
    (test_image (zt X b m).isHomeomorph t)
  have H := hT.eqv γ γ.2 δ δ.2 s (vl m⁻¹) V v
  have e1 : (X.mvMat ((split b γ.1).2.1, (split b δ.1).2.1) (vl m⁻¹).1, X.mvMat ((split b γ.1).2.2, (split b δ.1).2.2) (vl m⁻¹).2) = vl m'⁻¹ := by
    simp [← e, leviVal_apply₂, Side.mvMat, el, ql]
  have e2 : blockMat X b (vl m'⁻¹) ⁻¹' (X.mvMat (γ.1, δ.1) '' V) = zt X b m' '' {w | wOf ((ep X b γ)⁻¹ * pc X b w m' * ep X b δ) ∈ U} := by
    refine Set.ext ((zt X b m').surjective.forall.2 fun w => ?_)
    have := parabolicCell_radicalCoord_leviComponent ((ep X b γ)⁻¹ * pc X b w m' * ep X b δ)
    simp only [map_mul, map_inv, leviComponent_parabolicEmbedding, leviComponent_parabolicCell, e] at this
    rw [(zt X b m').injective.mem_set_image, Set.mem_setOf, ← (zt X b m).injective.mem_set_image (s := U), ← hV, Set.mem_preimage, Set.mem_preimage,
      ← cell_inv, ← cell_inv, ← parabolicCell_val₂ X b _ m, this, Set.mem_image_iff_of_inverse (g := X.mvMat (γ.1, δ.1)⁻¹) (fun _ => ?_) fun _ => ?_] <;>
    simp [Side.mvMat, mul_assoc]
  dsimp only at H
  rw [e1, alongRad, alongRad, hV, e2, orientation_embedding, mul_comm (wt R X b _).val, mul_assoc] at H
  replace H := ((Units.isUnit _).mul (Units.isUnit _)).mul_left_cancel H
  rw [tau, tau, ← H, ← mul_assoc, ← Units.val_mul]
  refine congrArg (fun u : Rˣ => u.val * _) (Additive.ofMul.injective ?_)
  simp only [← e, map_mul, map_inv, ofMul_mul, ofMul_inv]; abel

theorem isSchwartz_solenoid (nil : IsNilpotent (p : R)) (h : IsSch .univ ψ) : IsSch .univ (sol X b T s ψ) := isSchwartz_integral (tau_dist hT s) (tau_smooth hT nil s) (isSchwartz_comp_parabolicCell₂ h)

omit hT in
theorem wild_off {S : Set (Pl K)} (le : wild p K ⊆ S) (z : Fin n → Af K) : idem (wild p K) • idem Sᶜ • z = 0 := funext fun _ =>
  ArtinSoluble.Z.K.Ad.ev_ext fun v => by by_cases h : v ∈ wild p K; simp [ArtinSoluble.Z.K.Ad.ev_idem, le h]; simp [ArtinSoluble.Z.K.Ad.ev_idem, h]

theorem sol_eqv {S : Set (Pl K)} (le : wild p K ⊆ S) (h : IsSch .univ ψ) (γ δ : par (endSub n K b)) (m) :
    sol X b T (s.map ((γ.1, δ.1) * ·)) (fun a => ψ ((ep X b γ)⁻¹ * a * pp S (ep X b δ))) m = sol X b T s ψ ((el X (ql b γ))⁻¹ * m * pm S (el X (ql b δ))) := by
  obtain ⟨z, d, e⟩ := exists_parabolicCell_eq₂ (ep X b δ)⁻¹
  have k : pp S (ep X b δ) = ep X b δ * pp Sᶜ (pc X b z d) := by rw [e, map_inv, eq_mul_inv_iff_mul_eq]; exact Subtype.ext (part_mul_compl _ _)
  rw [← leviComponent_parabolicEmbedding δ, ← leviComponent_parabolicPart, k, map_mul, leviComponent_parabolicEmbedding, leviComponent_parabolicPart, leviComponent_parabolicCell, ← mul_assoc]
  generalize em : (el X (ql b γ))⁻¹ * m * el X (ql b δ) = m'
  trans sol X b T s (fun a => ψ (a * pp Sᶜ (pc X b z d))) m'
  · have h' : IsSch .univ fun a => ψ (a * pp Sᶜ (pc X b z d)) := h.precomp (Homeomorph.mulRight _).isClosedEmbedding
    refine integ_eq fun x ne => ?_
    rw [← tau_eqv hT γ δ ((isSchwartz_parabolicCell_slice h' m').fibre ne) em]
    refine congrArg _ (Set.ext fun w => ?_)
    have := parabolicCell_radicalCoord_leviComponent ((ep X b γ)⁻¹ * pc X b w m * ep X b δ)
    simp only [map_mul, map_inv, leviComponent_parabolicEmbedding, leviComponent_parabolicCell, em] at this
    simp only [Set.mem_preimage, Set.mem_setOf, this, ← mul_assoc]
  simp only [sol, parabolicPart_parabolicCell₂, parabolicCell_mul₂, mulVec_smul, add_comm _ (idem Sᶜ • _ : Fin n → Af K)]
  exact integ_tame hT (isSchwartz_parabolicCell_slice h _) (by simp [Blk.partPair_apply, part_part, ← Set.diff_eq, Set.diff_eq_empty.2 le]) (wild_off le _)

theorem tau_left (γ : par (endSub n K b)) (t : IsTest .univ U) :
    tau X b T (s.map ((γ.1, 1) * ·)) (el X (ql b γ) * m) ((fun w => (split b (rat γ.1 * rad b w)).1) '' U) = tau X b T s m U := by
  rw [← tau_eqv hT γ 1 t (m' := el X (ql b γ) * m) (by simp)]
  have e (w) : pc X b (split b (rat γ.1 * rad b w)).1 (el X (ql b γ) * m) = ep X b γ * pc X b w m := by
    have a := Blk.split_rat (b := b) (split b γ.1).1 (split b γ.1).2 w
    have c := Blk.emb_mul_cell (b := b) X (split b γ.1).1 (split b γ.1).2 w m
    rw [split_spec γ.2] at a c
    rw [a]; exact Subtype.ext c.symm
  refine congrArg _ (congrFun (Set.image_eq_preimage_of_inverse (g := fun w => wOf ((ep X b γ)⁻¹ * pc X b w (el X (ql b γ) * m) * ep X b 1))
    (fun w => by simp [e]) fun w => ?_) U)
  have := parabolicCell_radicalCoord_leviComponent ((ep X b γ)⁻¹ * pc X b w (el X (ql b γ) * m))
  simp only [map_mul, map_inv, leviComponent_parabolicEmbedding, leviComponent_parabolicCell, inv_mul_cancel_left, map_one, mul_one] at this ⊢
  rw [eq_inv_mul_iff_mul_eq, ← e] at this
  simpa only [radicalCoord_parabolicCell] using congrArg wOf this

theorem tau_period (nil : IsNilpotent (p : R)) {g : ℕ} {t : Fin g → Fin n → K} {V : AddSubgroup (Fin n → Af K)}
    (v : IsTest .univ (V : Set (Fin n → Af K))) (ht : ∀ i, algebraMap K (Af K) ∘ t i ∈ V) (m) :
    kuhn (tau X b T · m V) (fun I => (rad b (∑ i ∈ I, t i), 1)) = kuhn (tau X b T · 1 V) fun I => (rad b (∑ i ∈ I, t i), 1) := by
  obtain ⟨f, hf⟩ : ∃ f : LA n K → R, ∀ m, f m = kuhn (tau X b T · m V) fun I => (rad b (∑ i ∈ I, t i), 1) := ⟨_, fun _ => rfl⟩
  have sm : IsLocallyConstant f := by
    let _ : TopologicalSpace R := ⊥
    have : DiscreteTopology R := ⟨rfl⟩
    rw [funext hf, IsLocallyConstant.iff_continuous]
    exact continuous_finset_sum _ fun _ _ => ((tau_smooth hT nil _ _ v).comp _).continuous
  have w {m m'} (e : pm (wild p K) m = pm (wild p K) m') : f m = f m' := by simp only [hf, tau_wild hT v e]
  rw [← hf, ← hf]
  suffices H : ∀ δ, f (el X δ) = f 1 from
    const_of_emb X (f := fun a => f (a, m.2)) (sm.comp_continuous (.prodMk_left _)) (fun _ => w (by simp [Blk.partPair_apply, part_part])) (fun γ =>
      const_of_emb X (f := fun a => f (X.emb γ, a)) (sm.comp_continuous (.prodMk_right _)) (fun _ => w (by simp [Blk.partPair_apply, part_part]))
        (fun δ => H (γ, δ)) m.2) m.1
  intro δ
  have e (s) : tau X b T s (el X δ) V = tau X b T (s.map ((1, levi δ) * ·)) 1 V := by
    rw [← tau_eqv hT 1 ⟨_, levi_mem_par b δ⟩ v (m' := 1) (m := el X δ) (by rw [map_one]; simp [ql]), map_one]
    simp [parabolicEmbedding_eq_parabolicCell, parabolicCell_mul₂]
  have := kuhn_base t (c := fun s : List (_ × _) => tau X b T (s.map fun x => (rad b x.1, x.2)) 1 V)
    (fun s => (ArtinSoluble.Z.K.cob_map _ (tau X b T · 1 V) s).symm.trans (tau_closed hT _ _ v)) (fun i s => ?_) (levi δ) 1
  · simp only [hf, e]
    simpa only [Kron.kuhn_map _ _ (tau X b T · 1 V), Prod.mk_mul_mk, one_mul, mul_one] using this
  refine .trans ?_ (tau_left hT ⟨_, rad_mem_par b (t i)⟩ v)
  have : (fun x => algebraMap K (Af K) (t i x)) ∈ V := ht i
  simp [ql, rat_rad, ← rad_add, Function.comp_def, Set.preimage, add_mem_cancel_left (neg_mem this)]

end ArtinAllFields.Bd.LatticeCount₂
