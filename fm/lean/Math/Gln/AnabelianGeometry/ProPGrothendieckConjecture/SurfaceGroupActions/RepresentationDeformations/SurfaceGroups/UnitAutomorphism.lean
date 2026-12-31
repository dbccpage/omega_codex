import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.EquicontinuousEndomorphisms

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
section
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem endomorphism_unit_inv_apply_apply (u : (meM Q)ˣ) (x : Q) : meF (u⁻¹).1 (meF u.1 x) = x := by rw [← endomorphism_mul_apply, Units.inv_mul, endomorphism_one_apply]
theorem endomorphism_unit_apply_inv_apply (u : (meM Q)ˣ) (x : Q) : meF u.1 (meF (u⁻¹).1 x) = x := by rw [← endomorphism_mul_apply, Units.mul_inv, endomorphism_one_apply]
def meK : (meM Q)ˣ →* MulAut Q where
  toFun u := { toFun := meF u.1, invFun := meF (u⁻¹).1, left_inv := endomorphism_unit_inv_apply_apply u, right_inv := endomorphism_unit_apply_inv_apply u, map_mul' := map_mul _ }
  map_one' := rfl
  map_mul' _ _ := rfl
def unitOfContinuousMulAut (k : MulAut Q) (h : Continuous k) (h' : Continuous k.symm) : (meM Q)ˣ :=
  ⟨⟨k.toMonoidHom, h⟩, ⟨k.symm.toMonoidHom, h'⟩, endomorphism_coe_injective (funext k.apply_symm_apply), endomorphism_coe_injective (funext k.symm_apply_apply)⟩
def innerAutomorphismUnit [IsTopologicalGroup Q] : Q →* (meM Q)ˣ :=
  .mk' (fun q => unitOfContinuousMulAut (MulAut.conj q) (show Continuous fun x => q * x * q⁻¹ by fun_prop) (show Continuous fun x => q⁻¹ * x * q by fun_prop))
    fun q r => Units.ext (endomorphism_coe_injective (funext fun x => show q * r * x * (q * r)⁻¹ = q * (r * x * r⁻¹) * q⁻¹ by group))
theorem innerAutomorphismUnit_apply [IsTopologicalGroup Q] (q x : Q) : meF (innerAutomorphismUnit q).1 x = q * x * q⁻¹ := rfl
theorem continuous_innerAutomorphismUnit [IsTopologicalGroup Q] : Continuous (innerAutomorphismUnit : Q → (meM Q)ˣ) :=
  Units.continuous_iff.2 ⟨continuous_of_continuous_meF_apply fun x => show Continuous fun q : Q => q * x * q⁻¹ by fun_prop, continuous_of_continuous_meF_apply fun x => show Continuous fun q : Q => q⁻¹ * x * q by fun_prop⟩
variable (p : ℕ) [Fact p.Prime] {g : ℕ} (a b : Fin g → Q)
def similitudesTrivialModP : Subgroup ((meM Q)ˣ × ℤ_[p]ˣ) where
  carrier := {e | (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (meF e.1.1 ∘ a) (meF e.1.1 ∘ b) l m = e.2 * om p a b l m) ∧
    ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (meF e.1.1 q / q)).toAdd}
  one_mem' := ⟨fun l m _ _ => (one_mul _).symm, fun l _ q => by
    change _ ∣ (l (q / q)).toAdd
    simp⟩
  mul_mem' := by
    rintro e f ⟨e1, e2⟩ ⟨f1, f2⟩
    refine ⟨fun l m hl hm => ?_, fun l hl q => ?_⟩
    · have h1 := f1 (l.comp (meF e.1.1)) (m.comp (meF e.1.1)) (hl.comp (continuous_endomorphism_apply _)) (hm.comp (continuous_endomorphism_apply _))
      have h2 : om p a b (l.comp (meF e.1.1)) (m.comp (meF e.1.1)) = _ := e1 l m hl hm
      rw [h2, ← mul_assoc, mul_comm f.2.1] at h1
      exact h1
    · have h := dvd_add (e2 l hl (meF f.1.1 q)) (f2 l hl q)
      rw [← toAdd_mul, ← map_mul, div_mul_div_cancel] at h
      exact h
  inv_mem' := by
    rintro e ⟨e1, e2⟩
    refine ⟨fun l m hl hm => ?_, fun l hl q => ?_⟩
    · have h1 := e1 (l.comp (meF (e.1⁻¹).1)) (m.comp (meF (e.1⁻¹).1)) (hl.comp (continuous_endomorphism_apply _)) (hm.comp (continuous_endomorphism_apply _))
      have h2 : om p (meF e.1.1 ∘ a) (meF e.1.1 ∘ b) (l.comp (meF (e.1⁻¹).1)) (m.comp (meF (e.1⁻¹).1)) = om p a b l m := by
        simp only [om, MonoidHom.comp_apply, Function.comp_apply, endomorphism_unit_inv_apply_apply]
      rw [h2] at h1
      rw [h1, Prod.snd_inv, Units.inv_mul_cancel_left]
      rfl
    · have h := (e2 l hl (meF (e.1⁻¹).1 q)).neg_right
      rw [endomorphism_unit_apply_inv_apply, ← toAdd_inv, ← map_inv, inv_div] at h
      exact h
theorem isClosed_similitudesTrivialModP [IsTopologicalGroup Q] : IsClosed (similitudesTrivialModP p a b : Set ((meM Q)ˣ × ℤ_[p]ˣ)) := by
  have h1 : ∀ q, Continuous fun e : (meM Q)ˣ × ℤ_[p]ˣ => meF e.1.1 q := fun q => (continuous_meF_apply q).comp (Units.continuous_val.comp continuous_fst)
  have h2 : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, Continuous fun e : (meM Q)ˣ × ℤ_[p]ˣ => (l (meF e.1.1 q)).toAdd :=
    fun l hl q => continuous_toAdd.comp (hl.comp (h1 q))
  refine IsClosed.inter (s₁ := {e : (meM Q)ˣ × ℤ_[p]ˣ | ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → _})
    (s₂ := {e : (meM Q)ˣ × ℤ_[p]ˣ | ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q : Q, _}) ?_ ?_ <;> simp only [Set.setOf_forall]
  · refine isClosed_iInter fun l => isClosed_iInter fun m => isClosed_iInter fun hl => isClosed_iInter fun hm => isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun i _ => ((h2 l hl _).mul (h2 m hm _)).sub ((h2 l hl _).mul (h2 m hm _))
    · exact (Units.continuous_val.comp continuous_snd).mul continuous_const
  · refine isClosed_iInter fun l => isClosed_iInter fun hl => isClosed_iInter fun q => ?_
    have h3 : IsClosed (Set.range fun y : ℤ_[p] => p * y) := (isCompact_range (by fun_prop)).isClosed
    have h4 := h3.preimage (continuous_toAdd.comp (hl.comp ((h1 q).div' (continuous_const (y := q)))))
    convert h4 using 1
    ext e
    exact ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩
theorem innerAutomorphismUnit_mem_similitudesTrivialModP [IsTopologicalGroup Q] (q : Q) : (innerAutomorphismUnit q, 1) ∈ similitudesTrivialModP p a b := by
  have h : ∀ (l : Q →* Multiplicative ℤ_[p]) x, l (meF (innerAutomorphismUnit q).1 x) = l x := fun l x => by
    rw [innerAutomorphismUnit_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  refine ⟨fun l m _ _ => ?_, fun l _ x => ?_⟩
  · simp only [om, Function.comp_apply, h, Units.val_one, one_mul]
  · simp only [map_div, h, div_self', toAdd_one, dvd_zero]
variable {p a b} [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_similitude_lift (hl : PadicCharacterCoordinates) (ml : SimilitudesLift) (hP : ProP p Q) (h : IsProPSurfaceGroup p a b) (u v : Fin g → Q) (c : ℤ_[p]ˣ)
    (h1 : ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = c * om p a b l m)
    (h2 : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (u i / a i)).toAdd ∧ (p : ℤ_[p]) ∣ (l (v i / b i)).toAdd) :
    ∃ e : similitudesTrivialModP p a b, e.1.2 = c ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (meF e.1.1.1 (a i)) = l (u i) ∧ l (meF e.1.1.1 (b i)) = l (v i) := by
  have h3 : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (Sum.elim u v i / Sum.elim a b i)).toAdd := by
    rintro l hl (i | i)
    exacts [(h2 l hl i).1, (h2 l hl i).2]
  obtain ⟨k, k1, k2⟩ := ml p Q g a b hP h u v c h1 h3
  obtain ⟨L, -, -, L3, -⟩ := hl p Q g a b hP h
  have k3 : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (k (a i)) = l (u i) ∧ l (k (b i)) = l (v i) :=
    fun l hl i => ⟨k2 l hl (.inl i), k2 l hl (.inr i)⟩
  refine ⟨⟨(unitOfContinuousMulAut k k1 (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := k.toEquiv) k1), c), fun l m hl hm => ?_, fun l hl q => ?_⟩, rfl, k3⟩
  · change om p (k ∘ a) (k ∘ b) l m = c * _
    rw [← h1 l m hl hm]
    simp only [om, Function.comp_apply, k3 l hl _, k3 m hm _]
  · change _ ∣ (l (k q / q)).toAdd
    have h4 : (l (k q)).toAdd = ∑ i, (L i q).toAdd * (l (k (Sum.elim a b i))).toAdd := L3 (l.comp k.toMonoidHom) (hl.comp k1) q
    rw [map_div, toAdd_div, h4, L3 l hl q, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [← mul_sub, k2 l hl, ← toAdd_div, ← map_div]
    exact (h3 l hl i).mul_left _
theorem exists_meE_unit_eq_one_add_p_mul (hl : PadicCharacterCoordinates) (ml : SimilitudesLift) (hP : ProP p Q) (h : IsProPSurfaceGroup p a b) (k : ℕ) : ∃ e : similitudesTrivialModP p a b, e.1.2.1 = ((1 + p * k : ℕ) : ℤ_[p]) := by
  have hu : IsUnit ((1 + p * k : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨e, he, -⟩ := exists_similitude_lift hl ml hP h (fun i => a i ^ (1 + p * k)) b hu.unit (fun l m _ _ => by
    simp only [om, map_pow, toAdd_pow, nsmul_eq_mul, IsUnit.unit_spec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring) fun l _ i => ⟨⟨k * (l (a i)).toAdd, by
      simp only [map_div, map_pow, toAdd_div, toAdd_pow, nsmul_eq_mul]
      push_cast; ring⟩, by simp⟩
  exact ⟨e, by rw [he, hu.unit_spec]⟩
end
theorem frattiniTrivialActionExists_of_similitudesLift (hl : PadicCharacterCoordinates) (ml : SimilitudesLift) : FrattiniTrivialActionExists := by
  intro p _ g hp hg
  obtain ⟨Q, _, _, _, _, _, _, a, b, hP, h⟩ := exists_isProPSurfaceGroup p g hp hg
  have he := endomorphismsEquicontinuous_of_proP hP h
  have := continuousMul_meM_of_equicontinuous he
  have := compactSpace_meM_of_equicontinuous he
  have : CompactSpace (similitudesTrivialModP p a b) := isCompact_iff_compactSpace.1 (isClosed_similitudesTrivialModP p a b).isCompact
  have c1 : Continuous fun e : similitudesTrivialModP p a b => e.1.1.1 := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have c2 : Continuous fun e : similitudesTrivialModP p a b => e.1.2 := continuous_snd.comp continuous_subtype_val
  have : TotallyDisconnectedSpace (similitudesTrivialModP p a b) :=
    ⟨isTotallyDisconnected_of_image (f := fun e : similitudesTrivialModP p a b => ((meF e.1.1.1 : Q → Q), e.1.2.1))
      ((isEmbedding_meF.continuous.comp c1).prodMk (Units.continuous_val.comp c2)).continuousOn
      (fun e f k => Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (congrArg Prod.fst k))) (Units.ext (congrArg Prod.snd k))))
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let χ : similitudesTrivialModP p a b →* ℤ_[p]ˣ := (MonoidHom.snd _ _).comp (similitudesTrivialModP p a b).subtype
  refine ⟨{ Q := Q, E := similitudesTrivialModP p a b, g := g, a := a, b := b, j := ((MonoidHom.inl _ _).comp innerAutomorphismUnit).codRestrict _ (innerAutomorphismUnit_mem_similitudesTrivialModP p a b)
            κ := meK.comp ((MonoidHom.fst _ _).comp (similitudesTrivialModP p a b).subtype), G := χ.ker, χ := χ, odd := hp, pro := hP, sf := h
            con := ⟨(continuous_innerAutomorphismUnit.prodMk continuous_const).subtype_mk _, c2, (continuous_meF_uncurry_of_equicontinuous he).comp (c1.prodMap continuous_id)⟩
            inn := fun e q => ⟨?_, rfl, rfl⟩, geo := ⟨inferInstance, isClosed_singleton.preimage c2, le_rfl, ?_⟩
            h2 := fun e => e.2.1, sm := fun e => e.2.2, op := ⟨1, fun u v h1 h2 => ?_⟩ }, rfl⟩
  · refine Subtype.ext (Prod.ext (Units.ext (endomorphism_coe_injective (funext fun x => ?_))) ?_)
    · change meF e.1.1.1 q * x * (meF e.1.1.1 q)⁻¹ = meF e.1.1.1 (q * meF (e.1.1⁻¹).1 x * q⁻¹)
      rw [map_mul, map_mul, endomorphism_unit_apply_inv_apply, map_inv]
    · change 1 = e.1.2 * 1 * e.1.2⁻¹
      simp
  · choose e k using exists_meE_unit_eq_one_add_p_mul hl ml hP h
    refine Infinite.of_injective (fun n : ℕ => (⟨χ (e n), e n, rfl⟩ : χ.range)) fun n m r => ?_
    have r1 : (e n).1.2.1 = (e m).1.2.1 := congrArg (fun x : χ.range => x.1.1) r
    rw [k, k, Nat.cast_inj, add_right_inj] at r1
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos r1
  · obtain ⟨e, e1, e2⟩ := exists_similitude_lift hl ml hP h u v 1 (by simpa using h1) (by simpa only [pow_one] using h2)
    exact ⟨e, e1, e2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
