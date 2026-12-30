import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.CentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.CentralUnits
open CategoryTheory _root_.ArtinAllFields.Cx Filter Topology CochainComplex _root_.ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Weight)
variable {p N M : ℕ} [Fact p.Prime] {K R R' G : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Group G]

def ActsByScalar (g : G) (c : R) (V : _root_.Rep.{0} R G) : Prop := ∀ v, V.ρ g v = c • v

section
variable {g : G} {c : R} {V V' : _root_.Rep.{0} R G}

theorem ActsByScalar.hom (h : ActsByScalar g c V) (f : V ⟶ V') (v) : V'.ρ g (f.hom v) = c • f.hom v := by rw [← _root_.Rep.hom_comm_apply, h, map_smul]

theorem sc_cone {Y Z : Sh.RepCochainComplex R G} (f : Y ⟶ Z) (h : ∀ i, ActsByScalar g c (Y.X i)) (k : ∀ i, ActsByScalar g c (Z.X i)) (i) : ActsByScalar g c ((mappingCone f).X i) := fun v => by
  obtain ⟨a, b, rfl⟩ : ∃ a b, ((mappingCone.inl f).v (i + 1) i (by omega)).hom a + ((mappingCone.inr f).f i).hom b = v :=
    ⟨_, _, congr($(mappingCone.id_X f i _ rfl).hom v)⟩
  rw [map_add, (h _).hom, (k _).hom, smul_add]

theorem sc_kos {ι : Type} (A : Sh.Kos ι (_root_.Rep.{0} R G)) (h : ∀ i, ActsByScalar g c (A.C.X i)) (l) : ∀ i, ActsByScalar g c (((Sh.Kos.cones l).obj A).C.X i) := by
  induction l; exacts [h, sc_cone _ ‹_› ‹_›]

theorem ActsByScalar.one (h : ActsByScalar g c V) (i) : ActsByScalar g c (((HomologicalComplex.single _ (.up ℤ) 0).obj V).X i) := fun v => by
  obtain ⟨a, b, e⟩ : ∃ (a : _ ⟶ V) (b : _), a ≫ b = 𝟙 (((HomologicalComplex.single _ (.up ℤ) 0).obj V).X i) := by
    obtain rfl | n := eq_or_ne i 0
    exacts [⟨_, _, (HomologicalComplex.singleObjXSelf ..).hom_inv_id⟩, ⟨0, 0, (HomologicalComplex.isZero_single_obj_X _ _ _ _ n).eq_of_src _ _⟩]
  rw [← show b.hom (a.hom v) = v from congr($(e).hom v), h.hom]
end

section
variable {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L] [ArtinSoluble.L.HasQuad L] [ArtinSoluble.PComplete p R] [ArtinSoluble.PComplete p R'] (s : Bool) (j : NormalClosureIntegers L →+* R) (w : R) (hp : 2 < p)

def wp : Lˣ →* R := letI := (Polynomial.eval₂RingHom j w).toAlgebra
  { toFun z := characterPow s R z.val
    map_mul' := characterPow_mul hp
    map_one' := sub_eq_zero.1 <| (ArtinSoluble.PComplete.out (p := p)).haus _ fun e => by
      simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
        (pow_dvd_pow _ e.le_succ).trans (pow_dvd_wpow_sub_one_of_norm_le (R := R) (s := s) (e := e) (z := (1 : L)) hp (by simp)) }

theorem wp_zero (z) : wp s j 0 hp z = 1 := letI := (Polynomial.eval₂RingHom j 0).toAlgebra
  sub_eq_zero.1 (zero_dvd_iff.1 (dvd_trans (by simp [RingHom.algebraMap_toAlgebra]) (mul_X_dvd_wpow_sub_one (s := s) (R := R) hp z)))

theorem map_wp (φ : R →+* R') (z) : φ (wp s j w hp z) = wp s (φ.comp j) (φ w) hp z :=
  letI := (Polynomial.eval₂RingHom j w).toAlgebra
  letI := (Polynomial.eval₂RingHom (φ.comp j) (φ w)).toAlgebra
  map_evalAtWeight (K := L) ⟨φ, fun _ => Polynomial.hom_eval₂ ..⟩ (exists_near_pw_prod_embIn hp z)

def eo : L →* NormalClosureIntegers L := ⟨⟨normUnitPart, normUnitPart_one⟩, normUnitPart_mul⟩

theorem epsO_mul_prod_embO_eq_prod_eo [NeZero N] (𝒱 : Weight N) (k : ℤ) {z : Lˣ} (h : ‖z.val‖ = 1) :
    normUnitPart (z.val ^ (N * k)) * (∏ σ, integralEmbedding σ z.val) ^ ∑ i, 𝒱.hw i = ∏ i, eo (z.val ^ (k + 𝒱.hw i)) := by
  rw [show ∏ σ, integralEmbedding σ z.val = eo z.val from Subtype.ext (.trans (by simp [coe_integralEmbedding _ h.le]) (normUnitPart_eq_prod_of_norm_eq_one h).symm), zpow_mul']
  change eo _ * _ = _
  simp [zpow_add₀, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem rows_centre [NeZero N] (𝒱 : Weight N) (k) (z : Lˣ) : (LocalMonoidModule.rows 𝒱 k j).A (dg N 0 z) = j (normUnitPart (z.val ^ (N * k)) * (∏ σ, integralEmbedding σ z.val) ^ ∑ i, 𝒱.hw i) • 1 := by
  have d : (dg N 0 z).val = .diagonal fun _ => z.val := rfl
  have m (σ) : (dg N 0 z).val.map (integralEmbedding σ) = integralEmbedding σ z.val • 1 := by rw [d, Matrix.diagonal_map (by simp [integralEmbedding] <;> rfl), Matrix.smul_one_eq_diagonal]
  have r (a b) : rho 𝒱 (dg N 0 z) a b = if a = b then (∏ σ, integralEmbedding σ z.val) ^ ∑ i, 𝒱.hw i else 0 := by
    simp [rho, m, 𝒱.ρ_smul, ArtinSoluble.L.Loc.Weight.tens, Matrix.one_apply, Finset.prod_ite_zero, funext_iff, Finset.prod_pow]
  refine LinearMap.ext fun (v : _ → R) => funext fun b => ?_
  change j _ * ∑ a, v a * j (rho 𝒱 _ a b) = j _ * v b
  simp only [r, apply_ite j, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, d, Matrix.det_diagonal, Fin.prod_const, zpow_mul, zpow_natCast, map_mul]
  ring
end

variable (X : Side p K) (V : Places p K)

def ζ (u) : (Af K)ˣ →* (V.𝒦 u)ˣ := (Units.map (V.π u).toMonoidHom).comp ((mix X.P).comp (invMonoidHom.prod (.id _)))

theorem loc_z (u x) : V.loc u (X.nat (Cx.diag fun _ : Fin N => x)) = dg N 0 (ζ X V u x) := by
  rw [Lc.nat_diag]; exact Units.ext (Matrix.diagonal_map (map_zero (V.π u)))

theorem continuous_diag_zeta (u) : Continuous fun x => dg 1 0 (ζ X V u x) :=
  have c : Continuous (ζ X V u) := (Continuous.units_map _ (V.cont u)).comp
    (show Continuous fun x : (Af K)ˣ => mix X.P (x⁻¹, x) from (((continuous_part X.P).comp continuous_inv).mul (continuous_part X.Pᶜ)).congr fun x => (mix_eq ..).symm)
  Units.continuous_iff.2 ⟨(continuous_pi fun _ : Fin 1 => Units.continuous_val.comp c).matrix_diagonal, (continuous_pi fun _ : Fin 1 => Units.continuous_coe_inv.comp c).matrix_diagonal⟩

theorem cont_ζ (u) : Continuous fun x => (ζ X V u x).val := (Units.continuous_val.comp (continuous_diag_zeta X V u)).matrix_elem 0 0

theorem norm_ζ [TopologicalSpace G] [CompactSpace G] (e : G →* (Af K)ˣ) (c : Continuous e) (z u) : ‖(ζ X V u (e z)).val‖ = 1 := by
  obtain ⟨B, h⟩ := (isCompact_range ((cont_ζ X V u).comp c).norm).bddAbove
  have le (z) : ‖(ζ X V u (e z)).val‖ ≤ 1 := not_lt.1 fun l => (pow_unbounded_of_one_lt B l).elim fun n l => l.not_ge (h ⟨z ^ n, by simp⟩)
  have := le z⁻¹
  rw [map_inv, map_inv, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at this
  exact (le z).antisymm this

variable [NeZero N] (𝒱 : Weight N) (k : V.ι → ℤ) (hp : 2 < p) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (w : R) [ArtinSoluble.PComplete p R] [ArtinSoluble.PComplete p R'] {x : (Af K)ˣ}

def sc : (Af K)ˣ →* Rˣ := MonoidHom.toHomUnits
  { toFun x := ∏ u, j u (∏ i, eo ((ζ X V u x).val ^ (k u + 𝒱.hw i))) * wp (V.s u) (j u) w hp (ζ X V u x)
    map_one' := by simp
    map_mul' _ _ := by simp only [map_mul, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]; ring }

theorem sc_val : (sc X V 𝒱 k hp j w x).val = ∏ u, j u (∏ i, eo ((ζ X V u x).val ^ (k u + 𝒱.hw i))) * wp (V.s u) (j u) w hp (ζ X V u x) := rfl

theorem map_sc (φ : R →+* R') : Units.map φ.toMonoidHom (sc X V 𝒱 k hp j w x) = sc X V 𝒱 k hp (fun u => φ.comp (j u)) (φ w) x := Units.ext (by simp [sc_val, map_wp])

theorem smooth_sc (nil : IsNilpotent (p : R)) : IsLocallyConstant (sc X V 𝒱 k hp j w) := by
  have ⟨e, z⟩ := nil
  have a (u) (m : ℤ) : ∀ᶠ x in 𝓝 1, j u (eo ((ζ X V u x).val ^ m)) = 1 :=
    (((continuous_diag_zeta X V u).tendsto' 1 1 (by rw [map_one]; exact Units.ext Matrix.diagonal_one)).eventually (LocalMonoidModule.near_eps m (j u) nil)).mono fun x h => by
      rwa [Matrix.det_fin_one] at h
  have b (u) : ∀ᶠ x in 𝓝 1, wp (V.s u) (j u) w hp (ζ X V u x) = 1 := by
    let _ := (Polynomial.eval₂RingHom (j u) w).toAlgebra
    filter_upwards [(cont_ζ X V u).tendsto' 1 1 (by simp) (Metric.closedBall_mem_nhds 1 (ε := (p : ℝ)⁻¹ ^ (e + 1)) (by positivity))] with x h
    have := pow_dvd_wpow_sub_one_of_norm_le (R := R) (s := V.s u) hp (mem_closedBall_iff_norm.1 h)
    rwa [pow_succ, z, zero_mul, zero_dvd_iff, sub_eq_zero] at this
  have c : ∀ᶠ x in 𝓝 1, sc X V 𝒱 k hp j w x = 1 := by
    filter_upwards [eventually_all.2 fun u => eventually_all.2 fun i => a u (k u + 𝒱.hw i), eventually_all.2 b] with x a b
    exact Units.ext (by simp [sc_val, a, b])
  exact (IsLocallyConstant.iff_eventually_eq _).2 fun x => (((continuous_div_right' x).tendsto' x 1 (div_self' x)).eventually c).mono fun y h => by
    rwa [map_div, div_eq_one] at h

theorem sc_test {P : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good P) (n : ∀ u, ‖(ζ X V u x).val‖ = 1) {c : V.ι → R} (hc : ∀ u, (P u).A (dg N 0 (ζ X V u x⁻¹)) = c u • 1) (e r) :
    ∀ i, ActsByScalar (part V.set (X.nat (Cx.diag fun _ => x))) (∏ u, c u) ((V.test P e r).X i) := by
  set b := part V.set (X.nat (Cx.diag fun _ : Fin N => x)) with hb
  have l (u) : V.loc u b = dg N 0 (ζ X V u x) := by rw [V.loc_part, if_pos ⟨u, rfl⟩, loc_z]
  have J : b ∈ V.J N := ⟨show part V.set b = b by rw [hb, part_part, Set.inter_self], Subgroup.mem_iInf.2 fun u => show V.loc u b ∈ iwahoriSubgroup₈ _ N by
    rw [l]
    have le {z : (V.𝒦 u)ˣ} (h : ‖z.val‖ = 1) (i j) : ‖Matrix.diagonal (fun _ : Fin N => z.val) i j‖ ≤ 1 := by rw [Matrix.diagonal_apply]; split_ifs; exacts [h.le, by simp]
    have a := le (n u)
    have a' : ‖(Matrix.diagonal fun _ : Fin N => (ζ X V u x).val).det‖ = 1 := by rw [Matrix.det_diagonal, norm_prod, n, Finset.prod_const_one]
    exact Subgroup.subset_closure ⟨⟨a, a'⟩, fun i j l => by
      change ‖Matrix.diagonal _ i j‖ < 1; simp [l.ne']⟩⟩
  have cm (g) : Commute b g := by rw [hb, Lc.nat_diag, part_diag]; exact Units.ext (Matrix.scalar_commute _ (Commute.all _) g.val)
  clear_value b
  refine sc_kos (V.ops P e r) (ActsByScalar.one (V := V.ind P) fun f => Subtype.ext (funext fun g => ?_)) _
  have := f.2.1 (b, ⟨b, J⟩, 1) ⟨J.1, rfl⟩ (g * b⁻¹)
  rw [one_smul, h.rep_apply, inv_mul_cancel_right, ← (cm g).inv_left.eq] at this
  refine this.symm.trans (LinearMap.congr_fun (g := (∏ u, c u) • 1) (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)) (f.1 g))
  have hc' (u) : (P u).A (V.loc u b⁻¹) = c u • 1 := by rw [← hc, map_inv, map_inv, l]; rfl
  simp only [hc']; simp [MultilinearMap.map_smul_univ]

section
variable (nil : IsNilpotent (p : R)) (n : ∀ u, ‖(ζ X V u x).val‖ = 1)
include n

theorem norm_opp (u) : ‖(ζ X V u x⁻¹).val‖ = 1 := by rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, n, inv_one]

include nil

theorem sc_crit (e r) : ∀ i, ActsByScalar (part V.set (X.nat (Cx.diag fun _ => x))) (sc X V 𝒱 k hp j w x⁻¹).val ((V.test (V.crit 𝒱 k j w) e r).X i) :=
  sc_test X V (V.good_crit 𝒱 k j hp nil w) n (fun u => by rw [← epsO_mul_prod_embO_eq_prod_eo _ _ (norm_opp X V n u)]; exact V.crit_centre 𝒱 k j hp nil w u (norm_opp X V n u).le) e r

theorem sc_comp (e r) : ∀ i, ActsByScalar (part V.set (X.nat (Cx.diag fun _ => x))) (sc X V 𝒱 k hp j 0 x⁻¹).val ((mappingCone (V.toCrit e r 𝒱 k j)).X i) :=
  sc_cone _ (sc_test X V (V.good_alg 𝒱 k j nil) n (fun u => by rw [← epsO_mul_prod_embO_eq_prod_eo _ _ (norm_opp X V n u), wp_zero, mul_one]; exact rows_centre ..) e r)
    (sc_crit X V 𝒱 k hp j 0 nil n e r)
end

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] {S : Set (Pl K)}

theorem sc_ord {δ a} (h : V.IsOrd 𝒱 k j X δ a) (n : ∀ u, ‖(ζ X V u x).val‖ = 1) : X.wt V.set δ (fun _ => x) = sc X V 𝒱 k hp j 0 x := by
  have e (u) (i : Fin N) : V.loc u (X.nat (Cx.diag fun _ => x)) i i = (ζ X V u x).val := by rw [loc_z]; exact Matrix.diagonal_apply_eq ..
  refine Units.ext ((h (X.nat (Cx.diag fun _ => x)) _ (fun _ _ _ => rfl) (fun _ _ => 0) fun u i => by rw [e, n, zpow_zero]).trans ?_)
  simp only [e, sc_val, wp_zero, neg_zero, zpow_zero, Units.val_one, mul_one, map_prod]; rfl

omit [ArtinSoluble.PComplete p R] [ArtinSoluble.PComplete p R']
variable {δ : Fin M → (Af K)ˣ →* Rˣ}

theorem map_wt (nil : IsNilpotent (p : R')) (φ : R →+* R') {δ' : Fin M → (Af K)ˣ →* R'ˣ} (e : ∀ i x, Units.map φ.toMonoidHom (δ i (part S x)) = δ' i (part S x)) (t) :
    Units.map φ.toMonoidHom (X.wt S δ t) = X.wt S δ' t := by
  have ep (T : Set (Pl K)) (x) : Units.map φ.toMonoidHom (eps p T R x) = eps p T R' x := by
    obtain ⟨m, z⟩ := nil
    have al (a : ℤ_[p]) : φ (algebraMap _ R a) = algebraMap _ R' a := by
      obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m a)
      rw [sub_eq_iff_eq_add.1 h]; simp [z]
    exact Units.ext (al _)
  simp only [BorelIwasawa.wt_apply, map_prod, map_inv, map_mul, map_pow, e, ep]

theorem parChar_eq {o : ℕ} (h : o + N ≤ M) (le : V.set ⊆ S) (ξ : (Af K)ˣ →* Rˣ) : Op.Bd.parChar X S δ (⟨V.set, fun _ => o, fun _ => h⟩ : Sh.Blk M N K) ξ x =
    X.wt S δ (fun _ => x) / X.wt V.set (fun i : Fin N => δ ⟨o + i, by omega⟩) (fun _ => x) / ξ x := by
  let E : (Af K)ˣ →* Rˣ := eps p X.P R ^ o * eps p X.Pᶜ R ^ (M - N - o)
  let T (i : Fin M) := {v | v ∈ V.set ∧ o ≤ i ∧ i < o + N}
  have a : (∏ᶠ v ∈ V.set, (eps p {v} R ^ N) ^ if v ∈ X.P then o else M - N - o) x = E (part V.set x) ^ N := by
    rw [finprod_mem_range V.pl.injective, finprod_eq_prod_of_fintype, MonoidHom.finsetProd_apply, BlockExistence.part_range, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun u _ => ?_
    simp only [E, eps, MonoidHom.pow_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, part_part]
    split_ifs with m
    · simp [m, Set.inter_singleton_of_notMem, Set.inter_singleton_of_mem, pow_right_comm _ N]
    · simp [m, Set.inter_singleton_of_notMem, Set.inter_singleton_of_mem, pow_right_comm _ N]
  have b : X.wt S δ (fun _ => x) = X.wt S δ (fun i => part (T i) x) * X.wt S δ fun i => part (T i)ᶜ x := by
    rw [← map_mul]; exact congrArg _ (funext fun i => (part_mul_compl _ x).symm)
  have c : X.wt V.set (fun i : Fin N => δ ⟨o + i, by omega⟩) (fun _ => x) / E (part V.set x) ^ N = X.wt S δ fun i => part (T i) x := by
    rw [BorelIwasawa.wt_apply, BorelIwasawa.wt_apply, ← Fin.prod_const, ← Finset.prod_div_distrib]
    refine Fintype.prod_of_injective (fun i : Fin N => (⟨o + i, by omega⟩ : Fin M)) (fun i j e => by simpa [Fin.val_inj] using e) _ _ (fun i n => ?_) fun i => ?_
    · rw [show T i = ∅ from Set.eq_empty_of_forall_notMem fun v ⟨_, _, _⟩ => n ⟨⟨i - o, by omega⟩, Fin.ext (by simp; omega)⟩]; simp
    · rw [show T ⟨o + i, by omega⟩ = V.set from Set.ext fun v => and_iff_left (by simp), part_part, Set.inter_eq_right.2 le,
        show (Fin.rev ⟨o + i, by omega⟩ : Fin M).1 = i.rev + (M - N - o) by simp; omega, div_eq_mul_inv, ← mul_inv]
      have ac (a b c d e : Rˣ) : a * b * c * (d * e) = a * (d * b) * (c * e) := Units.ext (by push_cast; ring)
      simp only [E, MonoidHom.mul_apply, MonoidHom.pow_apply, pow_add]; exact congrArg _ (ac ..)
  refine congrArg (· / ξ x) ((congrArg (X.wt S δ (fun i => part (T i)ᶜ x) / ·) a).trans ?_)
  rw [b, ← c, div_mul_comm, mul_div_cancel_right]

theorem hasCen_ord : Sh.HasCen X S (X.principalSeriesAt R S δ) {(x, (X.wt S δ fun _ => x)⁻¹.val)} := by
  rintro _ rfl f m a
  rw [m _ (fun _ => x) (fun _ _ _ => rfl) a, smul_smul, Units.inv_mul, one_smul]

theorem hasCen_ind {Z : Type} [TopologicalSpace Z] {e : Z → _} {𝔅} {P : _root_.Rep.{0} R G} {ω} (h : Op.Bd.Acts (N := M) X e (Sh.indSub 𝔅 P) ω) (lev : IsLev p S) {z}
    (wi : part (wild p K)ᶜ (e z) = 1) : Sh.HasCen X S (Sh.indSub 𝔅 P) {(e z, (ω (e z))⁻¹.val)} := by
  rintro _ rfl f m a
  have : f (a⁻¹⁻¹ * X.nat (Cx.diag fun _ => e z)) = (ω (e z)).val • f (a⁻¹⁻¹ * 1) := h.eq z _ (((Sh.ind 𝔅).obj P).ρ a⁻¹ ⟨f, m⟩).2
  rw [inv_inv, mul_one] at this
  rw [Op.Bd.CentralCharacter₄.part_eq X lev wi, this, smul_smul, Units.inv_mul, one_smul]

end ArtinAllFields.EF.An.CentralUnits
