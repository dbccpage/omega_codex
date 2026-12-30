import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.Part01
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.KummerCharacters.FrobeniusPower

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
theorem place_comap_and_local_condition (lk : LocalPowersAndCharacters) {p m : ℕ} [Fact p.Prime] {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N] [IsAlgClosure F N] (p2 : p ≠ 2) (pm : p ∣ m) (m0 : m ≠ 0) (z : ∃ ζ : F, IsPrimitiveRoot ζ p)
    {w : Ideal (𝓞 N)} (pw : IsPlaceOver₃ m w) {γ : N ≃ₐ[F] N} (a : γ • w = w) (j) (b : ∀ z : N, z ^ p ^ j = 1 → γ z = z) : IsPlaceOver₃ m (w.comap (algebraMap (𝓞 F) _)) ∧ clL (p ^ j) γ (w.comap (algebraMap (𝓞 F) _)) := by
  refine ⟨⟨have := pw.1; CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w, by simpa using pw.2⟩, ((lk p m F N p2 pm m0 z w pw _ rfl).1 j).imp fun r h ν o y hy => ?_⟩
  obtain ⟨u, c, f⟩ := h ν o
  obtain rfl | y0 := eq_or_ne y 0
  · exact map_zero γ
  have u0 : u ^ p ^ j ≠ 0 := by rw [c, ← hy]; exact pow_ne_zero _ y0
  have := b (y / u) (by rw [div_pow, hy, ← c, div_self u0])
  rwa [map_div₀, f γ a, div_left_inj' (ne_zero_pow (NeZero.ne _) u0)] at this
section
variable {K M N : Type} [Field K] [Field M] [Field N] [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N] [IsGalois K M]
theorem cl_r {s : N ≃ₐ[K] N} {g : M ≃ₐ[K] M} : AlgEquiv.restrictNormalHom M s = g ↔ ∀ z, s (algebraMap M N z) = algebraMap M N (g z) :=
  ⟨fun h z => h ▸ (s.restrictNormal_commutes M z).symm, fun h => AlgEquiv.ext fun y => (algebraMap M N).injective ((s.restrictNormal_commutes M y).trans (h y))⟩
variable {V : Subgroup (M ≃ₐ[K] M)} {E : IntermediateField K N} (ρ : (N ≃ₐ[E] N) →* V)
def clF : Prop := E.fixingSubgroup = V.comap (AlgEquiv.restrictNormalHom M) ∧ ∀ s, AlgEquiv.restrictNormalHom M (rs E s) = ρ s
variable {ρ} (h : clF ρ)
def clI : (N ≃ₐ[M] N) →* (N ≃ₐ[E] N) := E.fixingSubgroupEquiv.toMonoidHom.comp ((AlgEquiv.restrictScalarsHom K).codRestrict _ fun t => h.1.ge (V.ker_le_comap _ (cl_r.2 t.commutes)))
include h
theorem cl_k {s} (o : ρ s = 1) : ∃ t, clI h t = s := ⟨{ s with commutes' := cl_r.1 ((h.2 s).trans (congrArg Subtype.val o)) }, rfl⟩
theorem cl_l {s : N ≃ₐ[K] N} (o : AlgEquiv.restrictNormalHom M s ∈ V) : ∃ t, rs E t = s := (range_galoisRestrictScalars E).ge (h.1.ge o)
variable [IsGalois K N]
theorem cl_s : Function.Surjective ρ := fun v => by
  obtain ⟨s, a⟩ := AlgEquiv.restrictNormalHom_surjective N v.1
  obtain ⟨t, rfl⟩ := cl_l h (a ▸ v.2)
  exact ⟨t, Subtype.ext ((h.2 t).symm.trans a)⟩
theorem cl_c : Continuous ρ := continuous_induced_rng.2 (continuous_algEquiv_of_eventually_eq₂ _ fun s y => (eventually_algEquiv_apply_eq₃ s (algebraMap M N y)).mono fun r q => (algebraMap M N).injective
  ((cl_r.1 (h.2 r) y).symm.trans (q.trans (cl_r.1 (h.2 s) y))))
theorem cl_o {m : ℕ} {w w' : Ideal (𝓞 N)} (a : IsPlaceOver₃ m w) (b : IsPlaceOver₃ m w') (o : w.comap (algebraMap (𝓞 E) _) = w'.comap (algebraMap (𝓞 E) _)) : w'.comap (algebraMap (𝓞 M) _) ∈ orbit V (w.comap (algebraMap (𝓞 M) _)) := by
  have := a.1
  have := b.1
  obtain ⟨t, i⟩ := exists_eq_smul_of_comap_eq E N w w' o
  rw [i]
  rw [comap_smul_algebraMap (γ := t) (g := (ρ t).1) (cl_r.1 (h.2 t)) w]
  exact mem_orbit _ (ρ t)
theorem cl_st {A : Type} [CommGroup A] {ψ : V →* A} {w : Ideal (𝓞 N)} (a : w.IsMaximal) (o : ∀ u : V, u.1 • w.comap (algebraMap (𝓞 M) (𝓞 N)) = w.comap (algebraMap (𝓞 M) (𝓞 N)) → ψ u = 1)
    (W : Ideal (𝓞 N)) (i : W.IsMaximal) (u : W.comap (algebraMap (𝓞 E) (𝓞 N)) = w.comap (algebraMap (𝓞 E) (𝓞 N))) : stabilizer _ W ≤ (ψ.comp ρ).ker := fun t v => by
  obtain ⟨r, k⟩ := exists_eq_smul_of_comap_eq E N w W u.symm
  rw [k, mem_stabilizer_iff] at v
  have := comap_smul_algebraMap (γ := r⁻¹ * t * r) (g := (ρ (r⁻¹ * t * r)).1) (cl_r.1 (h.2 (r⁻¹ * t * r))) w
  rw [mul_smul, mul_smul, v, inv_smul_smul] at this
  simpa using o _ this.symm
variable (V) in
def clQ (m : ℕ) {n : ℕ} (e : Multiplicative (ZMod n) →* Nˣ) (σ : N → N) (ψ : V →* Multiplicative (ZMod n)) : Prop :=
  ∀ (E : IntermediateField K N) [NumberField E] (ρ : (N ≃ₐ[E] N) →* V), clF ρ → ∃ d, Fd m (ψ.comp ρ) d ∧ clR m e d σ
omit h in
theorem cl_tr [IsAlgClosure K N] [NumberField E] {V' : Subgroup (M ≃ₐ[K] M)} {ρ : (N ≃ₐ[E] N) →* V'} (h : clF ρ) (tf : TransferIsIdealExtension) {m n : ℕ} (un : ∀ q : Ideal (𝓞 M), q.IsMaximal → (m : 𝓞 M) ∉ q → q.inertia (M ≃ₐ[K] M) = ⊥)
    (o : IsOpen (V : Set (M ≃ₐ[K] M))) (le : V ≤ V') [(V.subgroupOf V').FiniteIndex] {e : Multiplicative (ZMod n) →* Nˣ} {σ ψ} (b : clQ V m e σ ψ) :
    ∃ d, Fd m ((ψ.comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom).transfer.comp ρ) d ∧ clR m e d σ := by
  have : IsAlgClosure E N := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  have op := (o.preimage continuous_subtype_val).preimage (cl_c h)
  obtain ⟨L, _, k⟩ := exists_finiteDimensional_fixingSubgroup_eq ((V.subgroupOf V').comap ρ) op
  have : NumberField L := .of_module_finite E L
  have : Finite (_ ⧸ L.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ (k ▸ op)
  have := Subgroup.finiteIndex_of_finite_quotient (H := L.fixingSubgroup)
  let η : (N ≃ₐ[L] N) →* V := ((V'.subtype.comp ρ).comp (rs L)).codRestrict V fun s => k.le (range_galoisRestrictScalars L ▸ ⟨s, rfl⟩)
  obtain ⟨d, c, f⟩ : ∃ d : Ideal (𝓞 L) → _, Fd m (ψ.comp η) d ∧ clR m e d σ := @b (L.restrictScalars K) ‹NumberField L› η ⟨Subgroup.ext fun s => ⟨fun i => by
    obtain ⟨t, rfl⟩ := (range_galoisRestrictScalars E).ge (IntermediateField.fixingSubgroup_le (fun y u => L.algebraMap_mem ⟨y, u⟩) i)
    exact Subgroup.mem_comap.2 ((h.2 t).symm ▸ k.le (x := t) i), fun i => by
    obtain ⟨t, rfl⟩ := cl_l h (le i)
    exact k.ge (x := t) (h.2 t ▸ Subgroup.mem_comap.1 i :)⟩, fun s => h.2 (rs L s)⟩
  have inj := FaithfulSMul.algebraMap_injective (𝓞 E) (𝓞 L)
  refine ⟨_, cl_t1 ((ψ.comp η).comp L.fixingSubgroupEquiv.toMonoidHom) (ψ.comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom) ρ (cl_s h) (SetLike.ext_iff.1 k) (fun _ => rfl) ▸ tf m E N _ L _ d (fun q i u t v => k.ge ?_) c, fun ν I y ⟨⟨i, i'⟩, J, r, u, v⟩ hy => ?_⟩
  swap
  · have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := 𝓞 M) q
    have : (ρ t).1 = 1 := (un _ this (by simpa using u)).le fun y => by
      have := v (algebraMap (𝓞 M) (𝓞 N) y)
      rwa [show t • algebraMap (𝓞 M) (𝓞 N) y = algebraMap (𝓞 M) (𝓞 N) ((ρ t).1 • y) from RingOfIntegers.ext (cl_r.1 (h.2 t) y), ← map_sub] at this
    exact (this ▸ V.one_mem : (ρ t).1 ∈ V)
  · have ne : ∀ {I : Ideal (𝓞 E)}, I ≠ ⊥ → I.map (algebraMap _ (𝓞 L)) ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective inj).not.2
    rw [idealExtension_eq_of_map_mul (fun q => om d (q.map (algebraMap _ (𝓞 L)))) (by rw [Ideal.map_top, idealExtension_top₂]) (fun I J a b => by rw [Ideal.map_mul, idealExtension_mul₂ _ (ne a) (ne b)]) i]
    refine f (algebraMap _ _ ν) _ y ⟨⟨ne i, ?_⟩, J.map (algebraMap _ _), r, ?_, by simpa using Ideal.mem_map_of_mem (algebraMap _ (𝓞 L)) v⟩ hy
    · simpa [Ideal.map_sup, Ideal.map_span, Ideal.map_top] using congrArg (Ideal.map (algebraMap _ (𝓞 L))) i'
    · rw [← Ideal.map_mul, ← u, Ideal.map_span, Set.image_singleton]
end
theorem character_eq_one_of_fixes_kummer_roots {p : ℕ} [Fact p.Prime] {K N : Type} [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N] {ζ : K} (z : IsPrimitiveRoot ζ p) {φ} (φo : φ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N))
    {E : IntermediateField K N} (s : N ≃ₐ[E] N) (q : ∀ y ν, y ^ p ^ 1 = algebraMap E N ν → s y = y) : φ (rs E s) = 1 := by
  let u := (AddChar.zmodChar _ (z.map_of_injective (algebraMap K N).injective).1).toMonoidHom.toHomUnits.comp φ
  have hu : ∀ t, (u t : N) = algebraMap K N ζ ^ (φ t).toAdd.val := fun _ => rfl
  obtain ⟨y, y0, hy⟩ := kummer_intermediate_field K N E u ((IsLocallyConstant.iff_eventually_eq _).2 fun t => Filter.mem_of_superset ((φo.preimage (continuous_const_mul t⁻¹)).mem_nhds (by simp))
    fun r i => Units.ext (by rw [hu, hu, show φ t = φ r from inv_mul_eq_one.1 (by simpa using i)])) fun t _ r _ => by rw [map_mul, Units.val_mul, hu r, map_pow, t.commutes]
  obtain ⟨ν, hν⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := E) (y ^ p ^ 1)).2 fun t => by
    rw [map_pow, show t y = _ from hy (rs E t) (range_galoisRestrictScalars E ▸ ⟨_, rfl⟩), mul_pow, hu, pow_right_comm, pow_one, ← map_pow, z.1, map_one, one_pow, one_mul]
  have := (hu _).symm.trans ((mul_eq_right₀ y0).1 ((hy (rs E s) (range_galoisRestrictScalars E ▸ ⟨_, rfl⟩)).symm.trans (q y ν hν.symm)))
  exact (congrArg ofAdd ((ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt ((z.map_of_injective (algebraMap K N).injective).2 _ this) (ZMod.val_lt _))))
theorem cl_of0 (tf : TransferIsIdealExtension) (ck : ClosedFieldProperties) (lk : LocalPowersAndCharacters) (rm : ReciprocityAllExponents) (ej : CharacterExistenceAllPowers) (lj : LocalCompatibilityAllPowers) : CharactersAtTwoLocalElements := by
  rintro p m _ K M N _ _ _ _ _ _ _ _ _ _ p2 pm m0 cs w w' _ _ γ γ' g Z ⟨ζ, z⟩ pw pw' rfl rfl no gw gw' gk gz hr ⟨φ, φo, φγ⟩
  obtain ⟨-, mu, -, ck4⟩ := ck p m K M N p2 pm m0 cs
  have := IsAlgClosure.isAlgClosed K (K := N)
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  have := IsGalois.tower_top_of_isGalois K M N
  obtain ⟨e, he⟩ := cl_e p N
  have n0 : ∀ j, p ^ j ≠ 0 := fun j => NeZero.ne _
  have fx : ∀ j (y : N), y ^ p ^ j = 1 → γ y = y ∧ γ' y = y := fun j y o => by
    obtain ⟨c, rfl⟩ := mu j y o
    simpa only [show g c = c from Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 gk c) ⟨j, (algebraMap M N).injective (by simpa using o)⟩] using hr c
  have fr : ∀ V ≥ Z, IsOpen (V : Set (M ≃ₐ[K] M)) → ∃ (E : IntermediateField K N) (_ : NumberField E) (_ : IsAlgClosure E N) (ρ : (N ≃ₐ[E] N) →* V) (s s' : N ≃ₐ[E] N), clF ρ ∧ rs E s = γ ∧ rs E s' = γ' ∧
      (∃ ζ : E, IsPrimitiveRoot ζ p) ∧ ∀ j, (IsPlaceOver₃ m (w.comap (algebraMap (𝓞 E) _)) ∧ clL (p ^ j) s (w.comap (algebraMap (𝓞 E) _))) ∧ IsPlaceOver₃ m (w'.comap (algebraMap (𝓞 E) _)) ∧ clL (p ^ j) s' (w'.comap (algebraMap (𝓞 E) _)) := fun V l o => by
    obtain ⟨E, _, k⟩ := exists_finiteDimensional_fixingSubgroup_eq (V.comap (AlgEquiv.restrictNormalHom M : (N ≃ₐ[K] N) →* _)) (o.preimage (continuous_algEquiv_of_eventually_eq₂ _ fun s y => (eventually_algEquiv_apply_eq₃ s (algebraMap M N y)).mono fun r q => (algebraMap M N).injective
      ((r.restrictNormal_commutes M y).trans (q.trans (s.restrictNormal_commutes M y).symm))))
    have : NumberField E := .of_module_finite K E
    have : IsAlgClosure E N := ⟨inferInstance, inferInstance⟩
    have h : clF (((AlgEquiv.restrictNormalHom M).comp (rs E)).codRestrict V fun s => k.le (range_galoisRestrictScalars E ▸ ⟨s, rfl⟩)) := ⟨k, fun _ => rfl⟩
    obtain ⟨s, rfl⟩ := cl_l h (cl_r.2 (fun y => (hr y).1) ▸ l gz)
    obtain ⟨s', rfl⟩ := cl_l h (cl_r.2 (fun y => (hr y).2) ▸ l gz)
    have zE : ∃ ζ : E, IsPrimitiveRoot ζ p := ⟨_, z.map_of_injective (algebraMap K E).injective⟩
    exact ⟨E, ‹_›, ‹_›, _, s, s', h, rfl, rfl, zE, fun j => ⟨place_comap_and_local_condition lk p2 pm m0 zE pw gw j fun y o => (fx j y o).1, place_comap_and_local_condition lk p2 pm m0 zE pw' gw' j fun y o => (fx j y o).2⟩⟩
  refine ⟨fun V j => {ψ | ψ ∈ ContinuousCharactersModN _ V ∧ clQ V m (e j) ⇑(γ'⁻¹ * γ) ψ},
    fun V l o j => ⟨?_, ?_, fun _ h => h.1, fun ψ ⟨a, b⟩ => ⟨Subgroup.isOpen_mono (fun u (k : ψ u = 1) => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, k, map_one]) a, fun E _ ρ h => ?_⟩, fun V' le _ ψ ⟨a, b⟩ => ⟨?_, fun E _ ρ h => ?_⟩⟩,
    fun ψ ⟨a, b⟩ => ?_, fun V l o j ψ ⟨a, b⟩ x px n n' v hv => ?_⟩
  · obtain ⟨E, _, _, ρ, _, _, h, -, -, -, k⟩ := fr V l o
    exact Set.Finite.of_injOn (f := (·.comp ρ)) (fun ψ a => by exact ⟨a.1.preimage (cl_c h), a.2 E ρ h⟩) (fun _ _ _ _ => (MonoidHom.cancel_right (cl_s h)).1) (cl_fin m0 (n0 j) (he j).1 ⇑(γ'⁻¹ * γ) (k j).1.1)
  · obtain ⟨E, _, _, ρ, s, s', h, rfl, rfl, zE, k⟩ := fr V l o
    obtain ⟨d, hd⟩ := cl_d m0 (n0 j) (he j).1 (s'⁻¹ * s) (fun q a b => Ideal.mem_of_dvd _ (Nat.cast_dvd_cast pm) (a.isPrime.mem_of_pow_mem j (Nat.cast_pow (α := 𝓞 N) p j ▸ b))) fun ν y y0 hy un => by
      obtain ⟨c, hc⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (algebraMap E N ν)).2 fun t => (clI h t).commutes ν
      obtain ⟨θ, a, b⟩ := exists_kummer_character₄ (he j).1 (mu j) y0 (hy.trans hc.symm)
      obtain ⟨t, ht⟩ := cl_k h (s := s'⁻¹ * s) (by
        rw [map_mul, map_inv, inv_mul_eq_one]
        exact Subtype.ext ((h.2 _).symm.trans ((cl_r.2 fun y => (hr y).2).trans ((cl_r.2 fun y => (hr y).1).symm.trans (h.2 _)))))
      rw [← ht]
      exact (b t).1 (DFunLike.congr_fun (ck4 j θ a fun q c f τ i => (b τ).2 (un q c f (clI h τ) i)) t)
    obtain ⟨ψ, a, b⟩ := ej p m E N p2 pm m0 zE j d (cl_lt m0 (n0 j) (k j).1.1 (k j).2.1 (k j).1.2 (k j).2.2 hd (he j).1 id (.inl id))
    have c := ck4 j (ψ.comp (clI h)) (a.preimage (continuous_algEquiv_of_eventually_eq₂ (clI h) fun t y => eventually_algEquiv_apply_eq₃ t y)) fun q c f τ i => ((holdsFE E N).2 _ m ψ).1 ⟨d, b⟩ q c f (x := clI h τ) i
    obtain ⟨θ, rfl⟩ : ∃ θ : V →* _, θ.comp ρ = ψ := ⟨_, ρ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv (cl_s h)) ⟨ψ, fun u i => by
      obtain ⟨t, rfl⟩ := cl_k h i
      exact DFunLike.congr_fun c t⟩⟩
    refine ⟨θ, ((cl_c h).isClosedMap.isQuotientMap (cl_c h) (cl_s h)).isOpen_preimage.1 a, fun E' _ ρ' h' => ?_⟩
    obtain rfl : E = E' := by rw [← InfiniteGalois.fixedField_fixingSubgroup E, h.1, ← h'.1, InfiniteGalois.fixedField_fixingSubgroup]
    obtain rfl : ρ = ρ' := MonoidHom.ext fun s => Subtype.ext ((h.2 s).symm.trans (h'.2 s))
    exact ⟨d, b, hd⟩
  · obtain ⟨d, c, f⟩ := b E ρ h
    refine ⟨fun q => (ZMod.castHom (pow_dvd_pow p j.le_succ) (ZMod (p ^ j))).toAddMonoidHom.toMultiplicative (d q), fun s q i k t => congrArg _ (c s q i k t), fun ν I y pt hy => ?_⟩
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
    rw [idealExtension_map, (he j).2, map_pow, f ν I y pt (by rwa [pow_succ', pow_mul]), mul_pow, Units.val_pow_eq_pow_val]
  · obtain ⟨W, c, f⟩ := isOpen_induced_iff.1 a
    obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one c (f.ge ψ.ker.one_mem)
    exact Subgroup.isOpen_mono (cl_t2 _ (U.toSubgroup.subgroupOf V') fun x i => by exact (Set.ext_iff.1 f ⟨x.1.1, x.2⟩).1 (u i)) (U.isOpen.preimage continuous_subtype_val)
  · exact cl_tr h tf cs.2.1 o le b
  · obtain ⟨E, _, _, ρ, s, s', h, rfl, rfl, zE, k⟩ := fr ⊤ le_top isOpen_univ
    obtain ⟨d, c, f⟩ := b E ρ h
    by_contra! o
    have q := cl_nz m0 (n0 1) (k 1).1.1 (k 1).2.1 (k 1).1.2 (k 1).2.2 f (fun i => no (orbit_subgroup_subset _ _ (cl_o h pw pw' i.symm))) (by exact cl_st h pw.1 o) (rm p m E N p2 pm m0 zE 1 _ (a.preimage (cl_c h)) d c)
    exact φγ (character_eq_one_of_fixes_kummer_roots z φo s q)
  · obtain ⟨E, _, _, ρ, s, s', h, rfl, rfl, zE, k⟩ := fr V l o
    obtain ⟨d, c, f⟩ := b E ρ h
    obtain ⟨W, t, pW, rfl, i, u⟩ := exists_place_lift_smul_eq (N := N) v.1 px hv
    obtain ⟨t, rfl⟩ := cl_l h (cl_r.2 u ▸ v.2)
    rw [← show ρ t = v from Subtype.ext ((h.2 t).symm.trans (cl_r.2 u))]
    exact lj p m E N p2 pm m0 zE j _ (a.preimage (cl_c h)) d W c pW (cl_lt m0 (n0 j) (k j).1.1 (k j).2.1 (k j).1.2 (k j).2.2 f (he j).1 (mt (cl_o h pw pW) n)
      (n'.imp (mt (cl_o h pw' pW)) fun r : rs E s' = 1 => AlgEquiv.ext fun y => (DFunLike.congr_fun r y :))) (x := t) i
theorem cl_of (ck : ProPGrothendieck.RestrictedRamification.ClosedFieldProperties) (lk : ProPGrothendieck.RestrictedRamification.LocalPowersAndCharacters) (rm : ProPGrothendieck.RestrictedRamification.ReciprocityAllExponents) (ej : ProPGrothendieck.RestrictedRamification.CharacterExistenceAllPowers) (lj : ProPGrothendieck.RestrictedRamification.LocalCompatibilityAllPowers) : ProPGrothendieck.RestrictedRamification.CharactersAtTwoLocalElements := cl_of0 transferIsIdealExtension_holds ck lk rm ej lj
end ProPGrothendieck.RestrictedRamification
