import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ExactFunctorDefs
import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Membership
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical Pointwise
namespace ArtinAllFields.EF.Sh.ExactFreeChains
open CategoryTheory MonoidalCategory Function Topology Ch _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R H W W' : Type} [Group H] [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (X : Side p K) {S T : Set (Pl K)} {A : Set (Pos K)} {Q : Set (Pl K)} {x y : GA K N}

theorem mem_sph : x ∈ sph N Q ↔ part Q x ∈ cong 1 K N := by
  have k (x : GA K N) : (∀ i j, (part Q x).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) ↔ ∀ w ∈ Q, ∀ i j, ‖(atPlace₂ w x).val i j‖ ≤ 1 := by
    have e (w i j) : ArtinSoluble.Z.K.Ad.val w ((part Q x).val i j) ≤ 1 ↔ (w ∈ Q → ‖(atPlace₂ w x).val i j‖ ≤ 1) := by
      rw [ArtinSoluble.Z.K.Ad.val_eq, ← Valued.toNormedField.norm_le_one_iff, ← Matrix.map_apply (f := ev w) (M := (part Q x).val), Lc.map_part]
      split_ifs with h
      · exact (imp_iff_right h).symm
      · rw [Matrix.one_apply]; split_ifs <;> simp [h]
    exact ⟨fun h w m i j => (e w i j).1 (h i j w) m, fun h i j w => (e w i j).2 (h w · i j)⟩
  simp only [Lc.mem_cong_one, ← map_inv, k, sph, Subgroup.mem_iInf, Subgroup.mem_comap, Loc.IwahoriGroup₂.mem_maxCompact', forall_and]

theorem mk_sph (e : part Q x = part Q y) : (x : GA K N ⧸ sph N Q) = y := QuotientGroup.eq.2 (by simp [mem_sph, e])

theorem finite_sph {C : Set (GA K N)} (c : IsCompact C) (x y : GA K N) : ((fun g => ((x * g * y : GA K N) : GA K N ⧸ sph N Q)) '' C).Finite := by
  have o : IsOpen (sph N Q : Set (GA K N)) := by
    rw [show (sph N Q : Set (GA K N)) = part Q ⁻¹' (cong 1 K N) from Set.ext fun _ => mem_sph]
    exact Lc.isOpen_cong.preimage (Lc.continuous_part Q)
  have := QuotientGroup.discreteTopology o
  exact (c.image (QuotientGroup.continuous_mk.comp ((continuous_const_mul x).mul_const y))).finite_of_discrete

omit [NumberField K] in
theorem three (le : T ⊆ S) (v) : v ∈ T ∧ v ∈ S ∨ v ∉ T ∧ v ∈ S ∨ v ∉ T ∧ v ∉ S := by have := @le v; tauto

local macro "places " le:term : tactic => `(tactic| (refine Lc.ga_ext fun v => ?_; obtain ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ := three $le v <;> simp [a, b, mul_assoc]))

section
variable {V V' : Rep.{0} R (GA K N)} (le : T ⊆ S) (hV : ∀ g, V.ρ (part T g) = V.ρ g) {E : V' ≃ₗ[R] GA K N ⧸ sph N (S \ T) →₀ V}
  (hE : ∀ (g x : GA K N) z, E (V'.ρ g z) ↑(g * x) = V.ρ g (E z x))
include le hV hE

theorem coord_eq {F} (m : F ∈ coef S (cong p K N) (indSub (idRel N R S) V')) (a x : GA K N) : E (F a) x = E (F (a * part (S \ T) x)) (1 : GA K N) := by
  rw [← (mem_coef_id.1 m).1 a (part (S \ T) x), show part S (part (S \ T) x) = part (S \ T) x by places le,
    mk_sph (x := x) (y := part (S \ T) x * 1) (by simp [part_part]), hE, ← hV]
  simp [part_part]

theorem coord_mem {F} (m : F ∈ coef S (cong p K N) (indSub (idRel N R S) V')) : (fun a => E (F a) (1 : GA K N)) ∈ coef T (cong p K N) (indSub (idRel N R T) V) := by
  obtain ⟨ty, b, c, C, k, e⟩ := mem_coef_id.1 m
  have key (a x : GA K N) : V.ρ (part S x) (E (F (a * part S x)) (1 : GA K N)) = E (F a) x := by rw [← hE, ty, mk_sph (y := x) (by places le)]
  have fin : (F '' C).Finite := by
    let _ : TopologicalSpace V' := ⊥
    have : DiscreteTopology V' := ⟨rfl⟩
    exact (k.image (Ind.lc_of_smooth c).continuous).finite_of_discrete
  refine mem_coef_id.2 ⟨fun a x => ?_, fun u hu a => ?_, c.mono fun x h a => by simp only [h], _, fin.isCompact_biUnion fun z _ =>
    (E z).support.isCompact_biUnion fun q _ => k.mul ((Lc.isCompact_cong (p := 1) (K := K) (N := N)).smul (part (S \ T) q.out)), fun a => not_imp_comm.1 fun n => ?_⟩
  · rw [show part T x = part S (part T x) by places le, key, mk_sph (y := 1) (by places le)]
  · dsimp only
    rw [show a * part Tᶜ u = a * part (S \ T) u * part Sᶜ u by places le, b u hu, ← coord_eq le hV hE m]
    exact congrArg _ (QuotientGroup.eq.2 (by simpa [mem_sph] using Lc.part_mem_cong _ (Lc.cong_anti (one_dvd p) hu)))
  have n : E (F (part Sᶜ a)) a ≠ 0 := by rwa [← key, map_ne_zero_iff _ (V.ρ.apply_bijective _).1, show part Sᶜ a * part S a = a by places le]
  have mC : part Sᶜ a ∈ C := not_not.1 fun h => n (by simp [e (part Sᶜ a) (by simpa [part_part] using h)])
  refine Set.mem_iUnion₂.2 ⟨_, ⟨_, mC, rfl⟩, Set.mem_iUnion₂.2 ⟨_, Finsupp.mem_support_iff.2 n, _, mC, part (S \ T) a, ?_, by places le⟩⟩
  rw [mem_leftCoset_iff, ← map_inv, ← map_mul]
  exact mem_sph.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))

theorem coord_surj (lev : IsLev p T) {f} (m : f ∈ coef T (cong p K N) (indSub (idRel N R T) V)) :
    ∃ F ∈ coef S (cong p K N) (indSub (idRel N R S) V'), (fun a => E (F a) (1 : GA K N)) = f := by
  obtain ⟨ty, b, c, C, k, e⟩ := mem_coef_id.1 m
  have ex (a) : ∃ z, ∀ x : GA K N, E z x = f (a * part (S \ T) x) := by
    refine ⟨E.symm (.ofSupportFinite (fun q => f (a * part (S \ T) q.out)) ((finite_sph k a⁻¹ 1).subset fun q n =>
      ⟨_, not_not.1 (mt (e _) n), (mk_sph (by places le)).trans q.out_eq'⟩)), fun x => ?_⟩
    obtain ⟨u, q⟩ := QuotientGroup.mk_out_eq_mul (sph N (S \ T)) x
    simp only [E.apply_symm_apply, Finsupp.ofSupportFinite_coe, q]
    rw [← b _ (Lc.part_mem_cong_of_tame (T := S \ T) (fun v h w => h.2 (lev.wild w)) (mem_sph.1 u.2)) (a * part (S \ T) x)]
    exact congrArg f (by places le)
  choose F hF using ex
  refine ⟨F, mem_coef_id.2 ⟨fun a x => ?_, fun u hu a => ?_, c.mono fun x h a => ?_, _, k.image (Lc.continuous_part Sᶜ), fun a n => ?_⟩, by simp [hF]⟩ <;>
    refine E.injective (Finsupp.ext (QuotientGroup.forall_mk.2 fun y => ?_))
  · rw [hF, ← ty _ x, ← mul_inv_cancel_left (part S x) y, hE, hF, ← hV]
    exact congrArg₂ (fun g a => V.ρ g (f a)) (by places le) (by places le)
  · rw [hF, hF, ← b _ (Lc.part_mem_cong Sᶜ hu) (a * _)]; exact congrArg f (by places le)
  · rw [hF, hF, mul_assoc, h]
  · rw [hF, e _ fun h => n ⟨_, h, by places le⟩]; simp

theorem same_coord (lev : IsLev p T) (hA : A = ∅ ∨ A = .univ) :
    Same X S T A (indSub (idRel N R S) V') (indSub (idRel N R T) V) (Finsupp.lapply (QuotientGroup.mk 1) ∘ₗ E.toLinearMap) :=
  ⟨fun _ => coord_mem le hV hE, fun _ _ m z a ha => E.map_eq_zero_iff.1 (Finsupp.ext (QuotientGroup.forall_mk.2 fun x =>
    (coord_eq le hV hE m a x).trans (z _ (mem_alive_of_mem_alive X hA ha _)))), fun _ => coord_surj le hV hE lev⟩
end

variable (Q) (V : Rep.{0} R (GA K N))

def coords : (V ⊗ lat N R Q : Rep.{0} R _) ≃ₗ[R] GA K N ⧸ sph N Q →₀ V := TensorProduct.finsuppScalarRight R R V _

def pure (v : V) (l : GA K N ⧸ sph N Q →₀ R) : (V ⊗ lat N R Q : Rep.{0} R _) := v ⊗ₜ l

theorem coords_pure (v l q) : coords Q V (pure Q V v l) q = l q • v := TensorProduct.finsuppScalarRight_apply_tmul_apply v l q

theorem lat_ind {P : (V ⊗ lat N R Q : Rep.{0} R _) → Prop} (of : ∀ v (x : GA K N), P (pure Q V v (.single x 1))) (add : ∀ x y, P x → P y → P (x + y)) (z) : P z := by
  have s (q v) : P ((coords Q V).symm (.single q v)) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    convert of v x
    rw [LinearEquiv.symm_apply_eq]; ext; simp only [coords_pure, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
  obtain ⟨z, rfl⟩ := (coords Q V).symm.surjective z
  induction z using Finsupp.induction_linear with
  | zero => simpa only [Finsupp.single_zero] using s default 0
  | add _ _ a b => rw [map_add]; exact add _ _ a b
  | single q v => exact s q v

theorem coords_act (g x : GA K N) : ∀ z, coords Q V ((V ⊗ lat N R Q).ρ g z) ↑(g * x) = V.ρ g (coords Q V z x) := by
  refine lat_ind Q V (fun v y => ?_) fun _ _ a b => by simp only [map_add, Finsupp.add_apply, a, b]
  rw [show (V ⊗ lat N R Q).ρ g (pure Q V v (.single y 1)) = pure Q V (V.ρ g v) (.mapDomain (g • ·) (.single (y : GA K N ⧸ sph N Q) 1)) from rfl, coords_pure, coords_pure, map_smul]
  exact congrArg (· • _) (Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ (x : GA K N ⧸ sph N Q))

variable {Q} {w : Pl K} (hw : w ∈ Q) (i : Fin N)
include hw

theorem latticeHecke_single (x : GA K N) : (latticeHecke N R Q w i).hom (Finsupp.single (x : GA K N ⧸ sph N Q) 1) (1 : GA K N) =
    heckeT w (i + 1) (fun y : GA K N => Finsupp.single (x : GA K N ⧸ sph N Q) (1 : R) y) 1 := by
  have le : {w} ⊆ Q := by simpa
  have e : (Cx.diag fun j => if j ≤ i then unif w else 1) = (Cx.diag fun j : Fin N => if j.1 < i + 1 then (unif w)⁻¹ else 1)⁻¹ := by
    rw [← map_inv]; congr 1; funext j; by_cases h : j ≤ i <;> simp [h]
  obtain ⟨t, ht⟩ : ∃ t, (Cx.diag fun j : Fin N => if j.1 < i + 1 then (unif w)⁻¹ else 1) = part {w} t :=
    ⟨HeckeOperators.put w ((HeckeOperators.completionValuationRing w).uniformiserDiagonal₃ N (i + 1)), by rw [HeckeOperators.diag_unif_inv_eq_put_dia, HeckeOperators.part_singleAt₂, if_pos (Set.mem_singleton w)]⟩
  have hom (g) : ⇑(hk N R (sph N Q) g).hom = Loc.hk R (sph N Q) (sph N Q) g := by
    have ex : ∃ φ : lat N R Q ⟶ lat N R Q, ⇑φ.hom = Loc.hk R (sph N Q) (sph N Q) g := ⟨Rep.ofHom ⟨_, fun x => LinearMap.ext (Loc.hecke_mapDomain_smul _ _ g x)⟩, rfl⟩
    rw [show hk N R (sph N Q) g = ex.choose from dif_pos ex]; exact ex.choose_spec
  rw [latticeHecke, e, hom, heckeT, if_pos (show i.1 + 1 ≤ N from i.2), ht,
    Loc.hecke_single_one_apply ((finite_sph (Lc.isCompact_cong (p := 1)) 1 (part {w} t)⁻¹).subset
      (by rintro _ ⟨j, rfl⟩; exact ⟨_, mem_sph.1 j.2, mk_sph (y := j.1 * (part {w} t)⁻¹) (by simp [part_part])⟩))]
  dsimp only
  let U := (cong 1 K N).map (part {w})
  have hU : (cong 1 K N).map (part {w}) = U := rfl
  change _ = ∑ᶠ (q : GA K N ⧸ U) (_ : q ∈ MulAction.orbit U ((part {w} t : GA K N) : GA K N ⧸ U)),
    Finsupp.single (x : GA K N ⧸ sph N Q) (1 : R) ((1 * q.out : GA K N) : GA K N ⧸ sph N Q)
  clear_value U
  have UJ : U ≤ sph N Q := by subst hU; rintro _ ⟨u, m, rfl⟩; exact mem_sph.2 (Lc.part_mem_cong _ (Lc.part_mem_cong _ m))
  have JU {j} (m : j ∈ sph N Q) : part {w} j ∈ U := hU ▸ ⟨_, mem_sph.1 m, by rw [part_part, Set.inter_eq_left.2 le]⟩
  have fix (u : U) : part {w} u.1 = u := by subst hU; obtain ⟨_, u, m, rfl⟩ := u; simp [part_part]
  have out (y : GA K N) : ((1 * (y : GA K N ⧸ U).out : GA K N) : GA K N ⧸ sph N Q) = y := by
    rw [one_mul]; exact QuotientGroup.eq.2 (UJ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))
  have orb (q) : q ∈ MulAction.orbit U ((part {w} t : GA K N) : GA K N ⧸ U) ↔ ∃ u : U, ((u.1 * part {w} t : GA K N) : GA K N ⧸ U) = q := Iff.rfl
  split_ifs with h
  · obtain ⟨a, ha, b, hb, h⟩ := h
    obtain ⟨u, hx⟩ : ∃ u : U, (x : GA K N ⧸ sph N Q) = ↑(u.1 * part {w} t) := by
      refine ⟨⟨_, JU (inv_mem hb)⟩, QuotientGroup.eq.2 ?_⟩
      rw [mul_one] at h
      convert mul_mem (mul_mem ha hb) (UJ (JU (inv_mem hb))) using 1
      rw [h]; exact Lc.ga_ext fun v => by by_cases c : v = w <;> simp [c, mul_assoc]
    rw [hx, finsum_eq_single _ (↑(u.1 * part {w} t) : GA K N ⧸ U), finsum_eq_if, if_pos ((orb _).2 ⟨u, rfl⟩), out, Finsupp.single_eq_same]
    refine fun q n => finsum_eq_if.trans (ite_eq_right_iff.2 fun m => ?_)
    obtain ⟨u', rfl⟩ := (orb q).1 m
    rw [out]
    exact Finsupp.single_eq_of_ne fun e => n (QuotientGroup.eq.2 (by simpa [fix, part_part] using JU (QuotientGroup.eq.1 e)))
  · refine (finsum_mem_eq_zero_of_forall_eq_zero fun q m => ?_).symm
    obtain ⟨u, rfl⟩ := (orb q).1 m
    rw [out]
    exact Finsupp.single_eq_of_ne fun e => h ⟨_, QuotientGroup.eq.1 e.symm, _, inv_mem (UJ u.2), by simp [mul_assoc]⟩

theorem coords_latticeHecke : ∀ z, coords Q V ((V ◁ latticeHecke N R Q w i).hom z) (1 : GA K N) = heckeT w (i + 1) (fun y : GA K N => coords Q V z y) 1 := by
  refine lat_ind Q V (fun v x => ?_) fun _ _ a b => by simp only [map_add, Finsupp.add_apply, a, b, HeckeOperators.heckeT_out, Finset.sum_add_distrib]
  rw [show (V ◁ latticeHecke N R Q w i).hom (pure Q V v (.single x 1)) = pure Q V v ((latticeHecke N R Q w i).hom (.single x 1)) from rfl, coords_pure, latticeHecke_single hw]
  simp only [coords_pure, HeckeOperators.heckeT_out, Finset.sum_smul]

theorem heckeT_part (i) (f : GA K N → W) (a) : heckeT w i (fun y => f (a * part Q y)) 1 = heckeT w i f a := by
  simp only [HeckeOperators.heckeT_out, one_mul]
  refine Finset.sum_congr rfl fun Z _ => ?_
  obtain ⟨⟨_, u, _, rfl⟩, q⟩ := QuotientGroup.mk_out_eq_mul ((cong 1 K N).map (part {w})) (HeckeOperators.put w (HeckeOperators.Dvr.rep Z))
  simp [q, HeckeOperators.part_singleAt₂, part_part, hw]

omit hw
variable (lev : IsLev p T) (le : T ⊆ S) (hA : A = ∅ ∨ A = .univ) (h : IsAt T V)

include lev le hA h in
theorem same_lat : Same X S T A (indSub (idRel N R S) (V ⊗ lat N R (S \ T))) (indSub (idRel N R T) V) (Finsupp.lapply (QuotientGroup.mk 1) ∘ₗ (coords (S \ T) V).toLinearMap) :=
  same_coord X le h.2 (coords_act _ V) lev hA

theorem lat_nat (V' h') (f : V ⟶ V') : chMap X S _ (f ▷ lat N R (S \ T)) le_rfl ≫ (same_lat X V' lev le hA h').iso.hom = (same_lat X V lev le hA h).iso.hom ≫ chMap X T _ f le_rfl := by
  have e (Q q) : ∀ z, coords Q V' ((f ▷ lat N R Q).hom z) q = f.hom (coords Q V z q) :=
    lat_ind Q V (fun v x => by rw [coords_pure, map_smul]; exact coords_pure Q V' (f.hom v) _ q) fun _ _ a b => by simp only [map_add, Finsupp.add_apply, a, b]
  exact square (isMap_sysOf X S _ (f ▷ lat N R (S \ T)) le_rfl) (same_lat X V' lev le hA h').isMap (same_lat X V lev le hA h).isMap (isMap_sysOf X T _ f le_rfl)
    X.valid_sys X.valid_sys X.valid_sys X.valid_sys fun _ F _ => funext fun a => e _ _ (F a)

theorem lat_hecke (hw : w ∈ S \ T) : chMap X S _ (((-1) ^ (i.1 + 1) * Ideal.absNorm w.asIdeal ^ (i.1 + 1).choose 2 : ℤ) • V ◁ latticeHecke N R (S \ T) w i) le_rfl ≫
    (same_lat X V lev le hA h).iso.hom = (same_lat X V lev le hA h).iso.hom ≫ (Oper.hecke X T w (i + 1)).on _ A := by
  have k := (same_lat X V lev le hA h).isMap
  rw [Oper.on, dif_pos (isSupp_of X hA), ← Oper.toHom_chainMap, Oper.ch_hecke_eq_hecke_sy lev hw.2]
  refine square (isMap_sysOf X S _ _ le_rfl) k k (X.isMap_hecke lev hw.2 (isSupp_of X hA) _) X.valid_sys X.valid_sys X.valid_sys X.valid_sys fun _ F m => funext fun a => ?_
  have e (n : ℤ) : coords _ V (n • (V ◁ latticeHecke N R (S \ T) w i).hom (F a)) (1 : GA K N) = n • heckeT w (i + 1) (fun a => coords _ V (F a) (1 : GA K N)) a := by
    rw [map_zsmul, Finsupp.smul_apply, coords_latticeHecke V hw, ← heckeT_part hw _ _ a, funext (coord_eq le h.2 (coords_act _ V) m a)]
  exact e _
end ArtinAllFields.EF.Sh.ExactFreeChains
