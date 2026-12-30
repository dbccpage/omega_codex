import Mathlib
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CyclotomicCharacter
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.InertiaFixesTowerGeneral
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.PushforwardCocycleRestriction
open SpecializationOpenStabilizer PushforwardCyclotomicCharacter LocalSystemEquidistribution HE
variable {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
theorem res (e : FractionFieldClosure A →+* FractionFieldClosure B) (he : ∀ (g : FractionFieldGaloisGroup B) (x : A), g (e (algebraMap A _ x)) = e (algebraMap A _ x)) :
    ∃ q : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A, Continuous q ∧ ∀ g x, e (q g x) = g (e x) := by
  choose s hs using stable e he
  have h : ∀ g : FractionFieldGaloisGroup B, ∃ τ : FractionFieldGaloisGroup A, ∀ x, e (τ x) = g (e x) := fun g => by
    let ψ : FractionFieldClosure A →ₐ[FractionRing A] FractionFieldClosure A :=
      { toFun := s g
        map_one' := e.injective (by simp [← hs])
        map_zero' := e.injective (by simp [← hs])
        map_mul' := fun a b => e.injective (by simp [← hs])
        map_add' := fun a b => e.injective (by simp [← hs])
        commutes' := fun k => e.injective (by rw [← hs, galois_fixes_fractionRing_image e he]) }
    exact ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), fun x => (hs g x).symm⟩
  choose τ hτ using h
  refine ⟨MonoidHom.mk' τ fun a b => AlgEquiv.ext fun x => e.injective (by simp only [AlgEquiv.mul_apply, hτ]), SpecializationFixedPointsVariant.cont _ fun x => ?_, hτ⟩
  convert stab_open (K := FractionRing B) (e x) using 2
  ext g; rw [← hτ, e.injective.eq_iff]; rfl
def CocycleSubmodule₃ (R : LadicGaloisSystem l B) (H J : Set (FractionFieldGaloisGroup B)) : Submodule (PadicAlgCl l) (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) where
  carrier := ContinuousRowCocycles R H J
  zero_mem' := ⟨continuousOn_const, by simp, by simp⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun g hg h hh => by
    simp only [Pi.add_apply, ha.2.1 g hg h hh, hb.2.1 g hg h hh, add_vecMul]; abel, fun g hg => by simp [ha.2.2 g hg, hb.2.2 g hg]⟩
  smul_mem' := fun r a ha => ⟨ha.1.const_smul r, fun g hg h hh => by
    simp only [Pi.smul_apply, ha.2.1 g hg h hh, smul_vecMul, smul_add], fun g hg => by simp [ha.2.2 g hg]⟩
theorem gdρ (R : LadicGaloisSystem l B) (i j) : (fun g => (R.ρ g⁻¹).val i j) ∈ Gd l (FractionFieldGaloisGroup B) :=
  finiteExtensionValued_comp (f := fun g => (R.ρ g).val i j) ⟨R.cont i j, R.fin.imp fun _ h => ⟨h.1, fun g => h.2 g i j⟩⟩ continuous_inv
theorem vecMul_inv_mem_Gd (R : LadicGaloisSystem l B) (f : FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l) (hf : ∀ k, (fun g => f g k) ∈ Gd l (FractionFieldGaloisGroup B)) (k) : (fun g => (f g ᵥ* (R.ρ g⁻¹).val) k) ∈ Gd l (FractionFieldGaloisGroup B) := by
  have := (Gd l (FractionFieldGaloisGroup B)).sum_mem (t := Finset.univ) fun i _ => (Gd l (FractionFieldGaloisGroup B)).mul_mem (hf i) (gdρ R i k)
  convert this using 1
  ext g; simp [vecMul, dotProduct]
theorem vals (R : LadicGaloisSystem l B) (H J : Set (FractionFieldGaloisGroup B)) (T : Finset (FractionFieldGaloisGroup B)) (hT : ∀ c ∈ ContinuousRowCocycles R H J, (∀ g ∈ T, c g = 0) → c = 0) (c) (hc : c ∈ ContinuousRowCocycles R H J) :
    ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g k, c g k ∈ E := by
  obtain ⟨E, _, hE⟩ := R.fin
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := Set.range fun p : T × Fin R.d => c p.1 p.2) fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E ⊔ IntermediateField.adjoin _ (Set.range fun p : T × Fin R.d => c p.1 p.2), inferInstance, fun g k => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (E ⊔ _), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have hs : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ fun x => (spectralNorm_eq_of_equiv σ x).symm).continuous
  have h1 : (fun g k => σ (c g k)) ∈ CocycleSubmodule₃ R H J := ⟨continuousOn_pi.2 fun k => hs.comp_continuousOn (continuousOn_pi.1 hc.1 k), fun g hg h hh => by
    ext k
    simp only [hc.2.1 g hg h hh, Pi.add_apply, vecMul, dotProduct, map_add, map_sum, map_mul, fun i j => hσ _ (le_sup_left (a := E) (hE g⁻¹ i j))],
    fun g hg => by ext k; simp [hc.2.2 g hg]⟩
  have := hT _ ((CocycleSubmodule₃ R H J).sub_mem h1 hc) fun t ht => funext fun k => sub_eq_zero.2
    (hσ _ (le_sup_right (a := E) (IntermediateField.subset_adjoin _ _ ⟨(⟨t, ht⟩, k), rfl⟩)))
  exact sub_eq_zero.1 (congrFun (congrFun this g) k)
theorem mem_cofix (R : LadicGaloisSystem l B) (H : Set (FractionFieldGaloisGroup B)) (v) : v ∈ R.cofix H ↔ ∀ g ∈ H, v ᵥ* (R.ρ g).val = v := by
  simp [LadicGaloisSystem.cofix, Submodule.mem_iInf]
theorem vv (R : LadicGaloisSystem l B) (v) (g h : FractionFieldGaloisGroup B) : v ᵥ* (R.ρ g).val ᵥ* (R.ρ h).val = v ᵥ* (R.ρ (g * h)).val := by
  rw [vecMul_vecMul, map_mul, Units.val_mul]
variable (R : LadicGaloisSystem l B) (N : Subgroup (FractionFieldGaloisGroup B)) [hN : N.Normal] (J : Set (FractionFieldGaloisGroup B)) (hJ : ∀ g, ∀ h ∈ J, g⁻¹ * h * g ∈ J)
include hJ in
theorem conj_mem_cocycles (g : FractionFieldGaloisGroup B) (c) (hc : c ∈ ContinuousRowCocycles R N J) : cj R g c ∈ ContinuousRowCocycles R N J := by
  refine ⟨?_, fun h hh k hk => ?_, fun h hh => ?_⟩
  · exact (continuous_id.matrix_vecMul continuous_const).comp_continuousOn
      (hc.1.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn fun h hh => hN.conj_mem' h hh g)
  · unfold cj
    rw [show g⁻¹ * (h * k) * g = g⁻¹ * h * g * (g⁻¹ * k * g) by group, hc.2.1 _ (hN.conj_mem' h hh g) _ (hN.conj_mem' k hk g), add_vecMul, vv, vv]
    congr 4; group
  · unfold cj
    rw [hc.2.2 _ (hh.imp (hJ g h) fun a b => a (by simpa [mul_assoc] using hN.conj_mem _ b g)), zero_vecMul]
def aZ : FractionFieldGaloisGroup B →* Module.End (PadicAlgCl l) (CocycleSubmodule₃ R N J) where
  toFun g :=
    { toFun := fun c => ⟨cj R g c, conj_mem_cocycles R N J hJ g c c.2⟩
      map_add' := fun a b => Subtype.ext (funext fun h => add_vecMul (R.ρ g⁻¹).val (a.1 _) (b.1 _))
      map_smul' := fun r a => Subtype.ext (funext fun h => smul_vecMul r (a.1 _) (R.ρ g⁻¹).val) }
  map_one' := LinearMap.ext fun c => Subtype.ext (funext fun h => show cj R 1 c.1 h = c.1 h by simp [cj])
  map_mul' g g' := LinearMap.ext fun c => Subtype.ext (funext fun h => by
    change cj R (g * g') c h = cj R g (cj R g' c) h
    unfold cj; rw [vv]; simp only [_root_.mul_inv_rev, mul_assoc])
def aK : FractionFieldGaloisGroup B →* Module.End (PadicAlgCl l) (R.cofix N) where
  toFun g := (Matrix.vecMulLinear (R.ρ g⁻¹).val).restrict fun v hv => (mem_cofix _ _ _).2 fun h hh => by
    rw [vecMulLinear_apply, vv, show g⁻¹ * h = g⁻¹ * h * g * g⁻¹ by group, ← vv, (mem_cofix _ _ _).1 hv _ (hN.conj_mem' h hh g)]
  map_one' := LinearMap.ext fun c => Subtype.ext (by simp [LinearMap.restrict_apply])
  map_mul' g g' := LinearMap.ext fun c => Subtype.ext (by
    change c.1 ᵥ* (R.ρ _).val = c.1 ᵥ* (R.ρ _).val ᵥ* (R.ρ _).val
    rw [vv, _root_.mul_inv_rev])
def cb (h1 : ∀ g ∈ J, R.ρ g = 1) : (Fin R.d → PadicAlgCl l) →ₗ[PadicAlgCl l] CocycleSubmodule₃ R N J where
  toFun v := ⟨fun h => if h ∈ N then v ᵥ* (R.ρ h⁻¹).val - v else 0,
    ((continuous_const.matrix_vecMul (continuous_matrix fun i j => (gdρ R i j).1)).sub continuous_const).continuousOn.congr fun h hh => if_pos hh,
    fun g hg h hh => by
      simp only [if_pos (show g ∈ N from hg), if_pos (show h ∈ N from hh), if_pos (N.mul_mem hg hh), sub_vecMul, vv, _root_.mul_inv_rev]; abel,
    fun g hg => by
      rcases hg with hg | hg
      · simp [h1 g hg]
      · exact if_neg hg⟩
  map_add' a b := Subtype.ext (funext fun h => by
    simp only [Submodule.coe_add, Pi.add_apply, add_vecMul]; split_ifs; abel; simp)
  map_smul' r a := Subtype.ext (funext fun h => by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_vecMul, RingHom.id_apply]; split_ifs; rw [smul_sub]; simp)
include hJ in
theorem reps (h1 : ∀ g ∈ J, R.ρ g = 1) (T : Finset (FractionFieldGaloisGroup B)) (hTN : ∀ t ∈ T, t ∈ N) (hT : ∀ c ∈ ContinuousRowCocycles R N J, (∀ g ∈ T, c g = 0) → c = 0)
    (q : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A) (hq : Function.Surjective q) (hc : Continuous q) (hk : ∀ g, q g = 1 → g ∈ N)
    (χ : FractionFieldGaloisGroup A →* (PadicAlgCl l)ˣ) (hχ : (fun g => (χ g).val) ∈ Gd l (FractionFieldGaloisGroup A)) :
    ∃ (R1 R2 : LadicGaloisSystem l A) (i : (Fin R2.d → PadicAlgCl l) ≃ₗ[PadicAlgCl l] R.cofix N) (m : ℕ) (c : Fin m → FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l),
      LinearIndependent (PadicAlgCl l) c ∧ (Submodule.span (PadicAlgCl l) (Set.range c) : Set (FractionFieldGaloisGroup B → Fin R.d → PadicAlgCl l)) = ContinuousRowCocycles R N J ∧ ∀ g,
      (∀ v, (χ (q g)).val • (i (v ᵥ* (R2.ρ (q g)).val) : Fin R.d → PadicAlgCl l) = (i v).1 ᵥ* (R.ρ g).val) ∧
      (χ (q g) = 1 → R.ρ g = 1 → (∀ c ∈ ContinuousRowCocycles R N J, cj R g c = c) → R1.ρ (q g) = 1 ∧ R2.ρ (q g) = 1) ∧
      ∃ M : Matrix (Fin m) (Fin m) (PadicAlgCl l), (∀ i, cj R g (c i) = ∑ j, M i j • c j) ∧
        (R2.ρ (q g)⁻¹).val.trace - (R1.ρ (q g)⁻¹).val.trace = (χ (q g)).val * ((R.ρ g⁻¹).val.trace - M.trace) := by
  have : CompactSpace (FractionFieldGaloisGroup B) := absoluteGaloisCompact_holds _
  let j : CocycleSubmodule₃ R N J →ₗ[PadicAlgCl l] (T × Fin R.d → PadicAlgCl l) := ⟨⟨fun c p => c.1 p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun c h => Subtype.ext (hT _ c.2 fun t ht => funext fun k => congrFun h (⟨t, ht⟩, k))
  have := Module.Finite.of_injective j hj
  have e2 : ∀ g v, aZ R N J hJ g (cb R N J h1 v) = cb R N J h1 (v ᵥ* (R.ρ g⁻¹).val) := fun g v => Subtype.ext (funext fun h => by
    change (if g⁻¹ * h * g ∈ N then _ else _) ᵥ* (R.ρ g⁻¹).val = if h ∈ N then _ else _
    by_cases hh : h ∈ N
    · rw [if_pos hh, if_pos (hN.conj_mem' h hh g), sub_vecMul, vv, vv]; congr 4; group
    · rw [if_neg hh, if_neg (fun b => hh (by simpa [mul_assoc] using hN.conj_mem _ b g)), zero_vecMul])
  let aH := Representation.quotient (aZ R N J hJ) (LinearMap.range (cb R N J h1)) fun g => by
    rintro _ ⟨v, rfl⟩; exact ⟨_, (e2 g v).symm⟩
  have e3 : ∀ g z, aH g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (aZ R N J hJ g z) := fun _ _ => rfl
  obtain ⟨R1, i1, a1⟩ := mk q hq hc aH (fun g hg => by
    have hg := hk g hg
    refine LinearMap.ext fun z => ?_
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [e3]
    refine (Submodule.Quotient.eq _).2 ⟨c.1 g, Subtype.ext (funext fun h => ?_)⟩
    change (if h ∈ N then _ else _) = cj R g c.1 h - c.1 h
    by_cases hh : h ∈ N
    · have c1 : c.1 1 = 0 := by simpa using c.2.2.1 1 N.one_mem 1 N.one_mem
      have c2 := c.2.2.1 g hg _ (N.inv_mem hg)
      rw [mul_inv_cancel, c1] at c2
      unfold cj
      rw [if_pos hh, mul_assoc, c.2.2.1 _ (N.inv_mem hg) _ (N.mul_mem hh hg), add_vecMul, vv, inv_mul_cancel, map_one, Units.val_one, vecMul_one,
        c.2.2.1 h hh g hg, eq_neg_of_add_eq_zero_right c2.symm]
      abel
    · rw [if_neg hh, (conj_mem_cocycles R N J hJ g _ c.2).2.2 h (Or.inr hh), c.2.2.2 h (Or.inr hh), sub_self]) (fun z φ => by
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨E, hE, h⟩ := vals R N J T hT _ c.2
    exact finiteExtensionValued_dual_apply j hj (fun g => aZ R N J hJ g c) (fun p => vecMul_inv_mem_Gd R (fun g => c.1 (g⁻¹ * p.1 * g)) (fun k => ⟨(continuous_apply k).comp
      (c.2.1.comp_continuous ((continuous_inv.mul continuous_const).mul continuous_id) fun g => hN.conj_mem' _ (hTN _ p.1.2) g), E, hE, fun _ => h _ _⟩) p.2)
      (φ ∘ₗ Submodule.mkQ _)) χ hχ
  obtain ⟨R2, i2, a2⟩ := mk q hq hc (aK R N) (fun g hg => LinearMap.ext fun v => Subtype.ext ((mem_cofix _ _ _).1 v.2 _ (N.inv_mem (hk g hg))))
    (fun v φ => finiteExtensionValued_dual_apply _ (Submodule.subtype_injective _) (fun g => aK R N g v) (vecMul_inv_mem_Gd R (fun _ => v.1) fun k => (Gd l _).algebraMap_mem _) φ) χ hχ
  let b := Module.finBasis (PadicAlgCl l) (CocycleSubmodule₃ R N J)
  refine ⟨R1, R2, i2, _, fun i => (b i).1, b.linearIndependent.map' (CocycleSubmodule₃ R N J).subtype (by simp), ?_, fun g => ⟨fun v => ?_, fun x1 x2 x3 =>
    ⟨(a1 g).2.2 x1 (LinearMap.ext fun z => ?_), (a2 g).2.2 x1 (LinearMap.ext fun v => Subtype.ext ?_)⟩, (LinearMap.toMatrix b b (aZ R N J hJ g))ᵀ, fun i => ?_, ?_⟩⟩
  · rw [show (fun i => (b i).1) = (CocycleSubmodule₃ R N J).subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]; rfl
  · refine (congrArg Subtype.val ((a2 g).1 v)).trans ?_
    change _ ᵥ* (R.ρ g⁻¹⁻¹).val = _
    rw [inv_inv]; rfl
  · obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [e3]; exact congrArg _ (Subtype.ext (x3 _ c.2))
  · change v.1 ᵥ* (R.ρ g⁻¹).val = v.1
    simp [x2]
  · have := congrArg Subtype.val (b.sum_repr (aZ R N J hJ g (b i)))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    simp only [transpose_apply, LinearMap.toMatrix_apply]
    exact this.symm
  · rw [(a1 g).2.1, (a2 g).2.1, ← mul_sub, trace_transpose, ← LinearMap.trace_eq_matrix_trace,
      ← four (cb R N J h1) _ _ (aK R N g) (Matrix.vecMulLinear (R.ρ g⁻¹).val) (aZ R N J hJ g) (aH g) (fun _ => rfl) (e2 g) (e3 g)]
    · congr 2
      rw [← mulVecLin_transpose, ← trace_transpose, ← trace_toLin'_eq]; rfl
    · ext v
      rw [mem_cofix, LinearMap.mem_ker, Subtype.ext_iff]
      refine ⟨fun h => funext fun g => ?_, fun h g hg => ?_⟩
      · change (if g ∈ N then _ else _) = _
        split_ifs with hg
        exacts [sub_eq_zero.2 (h _ (N.inv_mem hg)), rfl]
      · have := (if_pos (N.inv_mem hg)).symm.trans (congrFun h g⁻¹)
        rw [inv_inv] at this; exact sub_eq_zero.1 this
end PadicSections.G.FunctionFieldLanglands.PushforwardCocycleRestriction
