import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Dichotomy
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Restriction
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Saturation

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Azumaya

open Matrix Saturation Restriction

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T] {F : TraceFamily ρ T} (P : F.PlaneRepresentation)

theorem isAddTorsionFree_matrix (ι R : Type) [AddCommGroup R] [IsAddTorsionFree R] :
    IsAddTorsionFree (Matrix ι ι R) :=
  inferInstanceAs (IsAddTorsionFree (ι → ι → R))

attribute [local instance] isAddTorsionFree_matrix

abbrev Saturated : Type := saturation p (MulAut.conjNormal : G →* MulAut (kernel ρ)) (kernelRep P)

theorem exists_trace : ∃ t : Saturated P → Iwasawa p T, Extends (fun ν : kernel ρ => F.trace ν) t := by
  have (z : Saturated P) :
      (p : Iwasawa p T) ^ z.1.1.toAdd ∣ extend (fun ν : kernel ρ => F.trace ν) z.1.2 := by
    refine pow_dvd_of_forall F fun γ => ?_
    obtain ⟨x, hx⟩ := z.2 γ
    have := congrArg (traceAddMonoidHom _ _) hx
    rw [extend_conj, map_extend, map_nsmul, nsmul_eq_mul, Nat.cast_pow] at this
    simp only [traceAddMonoidHom_apply, trace_kernelRep, F.trace_conjNormal] at this
    exact ⟨_, (map_extend ((Iwasawa.map p F.toPlane).comp (Iwasawa.map p (F.act γ))).toAddMonoidHom
      _ _).trans this.symm⟩
  choose t ht using this
  exact ⟨t, fun z => by rw [ht, nsmul_eq_mul, Nat.cast_pow]⟩

variable {P} {t : Saturated P → Iwasawa p T} (ht : Extends (fun ν : kernel ρ => F.trace ν) t)
  {r : Saturated P →* Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p))} (hr : Extends (kernelRep P) r)

include ht in
theorem isTrace : IsTrace (Index n) t := by
  obtain ⟨Ω, _, i, s, hi, hs⟩ := F.isTrace_kernel
  have : CharZero Ω := charZero_of_injective_ringHom hi
  obtain ⟨s', hs'⟩ : ∃ s' : Saturated P →* _, Extends s s' := exists_monoidHom s fun z =>
    ⟨((p ^ z.1.1.toAdd : ℕ) : Ω)⁻¹ • extend s z.1.2, by
      rw [← Nat.cast_smul_eq_nsmul Ω, smul_inv_smul₀ (NeZero.ne _)]⟩
  exact ⟨Ω, _, i, s', hi, (hs'.map (traceAddMonoidHom _ _)).unique (ht.map i.toAddMonoidHom) hs⟩

include ht in
theorem trace_act (γ : G) (z : Saturated P) : t (act _ _ _ γ z) = Iwasawa.map p (F.act γ) (t z) :=
  (ht.comp_act γ).unique (ht.map (Iwasawa.map p (F.act γ)).toAddMonoidHom) (F.trace_conjNormal γ) z

include ht hr in
theorem trace_rep (z : Saturated P) : (r z).trace = Iwasawa.map p F.toPlane (t z) :=
  (hr.map (traceAddMonoidHom _ _)).unique (ht.map (Iwasawa.map p F.toPlane).toAddMonoidHom)
    (trace_kernelRep P) z

include hr in
theorem symmetry {γ : G} {B : Matrix (Fin 2) (Fin 2) ℤ_[p]} {A : Matrix (Index n) (Index n) ℤ_[p]}
    (hA : A ∈ symplecticGroup (Fin n) ℤ_[p]) (hγ : ρ.hom γ = block B A) :
    ∃ u : Matrix (Index n) (Index n) (Iwasawa p (PlaneGroup p)), u.map (Iwasawa.augmentation p _) = A ∧
      ∀ z, r (act _ _ _ γ z) * u = u * (r z).map (Iwasawa.map p (planeMap B)) := by
  obtain ⟨u, hu, h⟩ := exists_intertwiner P hA hγ
  exact ⟨u, hu, ((hr.comp_act γ).map (.mulRight u)).unique
    ((hr.map (Iwasawa.map p (planeMap B)).toAddMonoidHom.mapMatrix).map (.mulLeft u)) h⟩

include ht hr in
theorem involution :
    ∃ γ, ρ.hom γ = block (-1) 1 ∧ ∀ z z', t (act _ _ _ γ (act _ _ _ γ z) * z') = t (z * z') := by
  obtain ⟨γ, ν, hγ, e, h⟩ := exists_involution P
  refine ⟨γ, hγ, fun z z' => eq_of_forall F fun δ => ?_⟩
  have := (((hr.comp_act δ).comp_act γ).comp_act γ).unique (hr.comp_act δ) (fun x => by
    have : MulAut.conjNormal γ (MulAut.conjNormal γ x) * ν = ν * x :=
      Subtype.ext (by simp [← e, mul_assoc])
    simpa only [map_mul, h, mul_one, one_mul] using
      congrArg (fun y => kernelRep P (MulAut.conjNormal δ y)) this) z
  simp only [← trace_act ht, ← trace_rep ht hr, map_mul, this]

include hr in
theorem exists_not_dvd_discriminant (hF : F.IsIrreducible) : ∃ z : Index n × Index n → Saturated P,
    ¬(p : Iwasawa p _) ∣ Burnside.discriminant fun i => r (z i) := by
  obtain ⟨K, _, f, hf⟩ : ∃ (K : Type) (_ : Field K) (f : Iwasawa p (PlaneGroup p) →+* K),
      ∀ a, f a = 0 ↔ (p : Iwasawa p _) ∣ a :=
    ⟨(Ideal.span {(p : Iwasawa p (PlaneGroup p))}).ResidueField, inferInstance, algebraMap _ _, fun _ =>
      Ideal.algebraMap_residueField_eq_zero.trans Ideal.mem_span_singleton⟩
  obtain h | h := Dichotomy.scalar_or_span_eq_top (Iwasawa.augmentation p (PlaneGroup p)).toRingHom f
    (by simpa only [map_ofNat] using F.isUnit_two.map (algebraMap _ (Iwasawa p (PlaneGroup p)))) r
    fun v => by
      obtain ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one (Symplectic.transvection_mem v 1))
      obtain ⟨u, hu, h⟩ := symmetry hr (Symplectic.transvection_mem v 1) hγ
      exact ⟨u, hu, fun z => ⟨_, ((h z).trans <| congrArg _ <| Matrix.ext fun _ _ =>
        Iwasawa.map_eq_self (fun x => congrArg Multiplicative.ofAdd (one_mulVec x.toAdd)) _).symm⟩⟩
  · have hdvd (z) (hz : (r z).trace = 0) : ∃ x, p • x = r z := by
      obtain ⟨c, hc⟩ := h z
      have e := AddMonoidHom.map_trace f (r z)
      rw [hz, hc, map_zero, trace_smul, trace_one] at e
      obtain rfl : c = 0 := (mul_eq_zero.1 e.symm).resolve_right <| by
        simpa only [map_natCast] using (F.isUnit_card.map (f.comp (algebraMap _ _))).ne_zero
      choose x hx using fun i j => (hf (r z i j)).1 (by simpa using congr_fun₂ hc i j)
      exact ⟨.of x, Matrix.ext fun i j => (nsmul_eq_mul p (x i j)).trans (hx i j).symm⟩
    obtain ⟨ν, ν', hν⟩ := exists_not_commute P hF
    refine (hν (sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_pow_dvd fun k => ?_))).elim
    obtain ⟨x, hx⟩ := exists_smul_eq_commutator hr (traceAddMonoidHom _ _) trace_mul_comm hdvd ν ν' k
    exact ⟨x i j, by rw [← hx, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_pow]⟩
  · simpa only [Burnside.discriminant_map, ne_eq, hf] using
      (Burnside.span_eq_top_iff_discriminant_ne_zero _).1 h

include ht hr in
theorem discriminant (hF : F.IsIrreducible) : Iwasawa.augmentationIdeal p T ≤ (Ideal.span (Set.range
    fun z : Index n × Index n → Saturated P => (Matrix.of fun i j => t (z i * z j)).det)).radical := by
  have := F.isFree
  set d := fun z : Index n × Index n → Saturated P => (Matrix.of fun i j => t (z i * z j)).det
  have hd {R : Type} [CommRing R] [Algebra ℤ_[p] R] (f : Iwasawa p T →ₐ[ℤ_[p]] R) (z) :
      f (d z) = (Matrix.of fun i j => f (t (z i * z j))).det := f.map_det _
  have hmem (z) : d z ∈ Ideal.span (Set.range d) := Ideal.subset_span ⟨z, rfl⟩
  have hstable : Iwasawa.IsVirtuallyStable F.equiv (Ideal.span (Set.range d)) := by
    refine .of_full ρ F.equiv_act fun γ => ?_
    change _ ≤ (Ideal.span (Set.range d)).comap (Iwasawa.map p (F.act γ))
    refine Ideal.span_le.2 (Set.range_subset_iff.2 fun z => Ideal.mem_comap.2 ?_)
    simp only [hd, ← trace_act ht, map_mul]
    exact hmem _
  have hp : ¬Ideal.span (Set.range d) ≤ Ideal.span {(p : Iwasawa p T)} := fun h => by
    obtain ⟨z, hz⟩ := exists_not_dvd_discriminant hr hF
    have := map_dvd (Iwasawa.map p F.toPlane) (Ideal.mem_span_singleton.1 (h (hmem z)))
    simp only [hd, ← trace_rep ht hr, map_mul, map_natCast] at this
    exact hz this
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q ⟨hq, _⟩ => ?_
  by_cases hpq : (p : Iwasawa p T) ∈ q
  · rw [IsLocalRing.eq_maximalIdeal (hstable.isMaximal_of_le hp hpq hq)]
    exact (Iwasawa.augmentationIdeal_lt_maximalIdeal p T).le
  obtain ⟨χ, hχ, rfl⟩ := hstable.exists_eq_ker_eval_of_le (fun h => hp (h ▸ bot_le)) hpq hq
  obtain rfl | h1 := eq_or_ne χ 1
  · intro a ha
    rw [RingHom.mem_ker, Iwasawa.eval_trivial, Iwasawa.mem_augmentationIdeal.1 ha, map_zero]
  obtain ⟨s, hs⟩ := F.member χ hχ _ h1 (F.kernel_le_stabilizer χ)
  obtain ⟨ν, hν⟩ := (Burnside.span_eq_top_iff_discriminant_ne_zero s).1
    (hF χ hχ h1 s.toMonoidHom fun ν => (hs ν).1)
  refine (hν (.trans ?_ (hq (hmem fun i => Saturation.of _ _ _ (ν i))))).elim
  simp only [hd, Burnside.discriminant, ← map_mul, ht.apply_of, (hs _).1]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Azumaya
