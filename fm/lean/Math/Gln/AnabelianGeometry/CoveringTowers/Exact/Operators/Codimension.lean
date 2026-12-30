import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.FixedSpace
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.LevelIdeal
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Syzygies
import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Transpose

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Iwasawa Module

variable {p : ℕ} [Fact p.Prime]

section Crowell

variable {T : Type} [CommGroup T] [TopologicalSpace T] {n : ℕ} {x : Fin n → Iwasawa p T}

private theorem mem_iff_exists_dotProduct (hx : Ideal.span (Set.range x) = augmentationIdeal p T)
    {a : Iwasawa p T} : a ∈ augmentationIdeal p T ↔ ∃ d, d ⬝ᵥ x = a :=
  hx ▸ Ideal.mem_span_range_iff_exists_fun

theorem isUniformizerModulo (hx : Ideal.span (Set.range x) = augmentationIdeal p T) :
    IsUniformizerModulo (p : Iwasawa p T) x where
  cancel c v h := (mem_iff_exists_dotProduct hx).1 <| by
    simpa [mem_augmentationIdeal, (Fact.out : p.Prime).ne_zero] using (mem_iff_exists_dotProduct hx).2 ⟨v, h⟩
  residue a := by
    obtain ⟨m, -, hm⟩ := (augmentation p T a).exists_mem_range
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    obtain ⟨c, hc⟩ := hm
    obtain ⟨d, hd⟩ := (mem_iff_exists_dotProduct hx (a := a - m - p * algebraMap _ _ c)).1
      (by simp [mem_augmentationIdeal, hc])
    exact ⟨m, algebraMap _ _ c, d, by rw [hd]; ring⟩

variable [IsTopologicalGroup T] (K : Crowell p T) (L : OpenSubgroup T)

theorem exists_obstructions (hp : p ≠ 2) :
    ∃ c : Fin K.rank × Fin K.rank → K.module, ∀ t : K.module →+ ZMod p,
      (∀ a ∈ levelIdeal p L, ∀ v, t (a • v) = 0) → (∀ i, t (c i) = 0) →
      ∃ w, w ⬝ᵥ K.relation ∈ levelIdeal p L ∧ ∀ v, t (K.mkQ v) = mass p L (v.1 ⬝ᵥ w) := by
  have := K.isFree
  obtain ⟨y, hy, hreg, hL⟩ := exists_parameters L K.isBasis
  choose u hu using fun j => (mem_iff_exists_dotProduct K.span_param).1 (hy j)
  have hc (i j) : y j • u i - y i • u j ∈ K.cycles := K.mem_cycles.2 (by simp [hu, mul_comm])
  have h₂ : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 <|
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
  refine ⟨fun i => K.mkQ ⟨_, hc i.1 i.2⟩, fun t ht htc => ?_⟩
  obtain ⟨t', ht'⟩ : ∃ t' : K.cycles →+ ZMod p, ∀ v, t' v = t (K.mkQ v) :=
    ⟨t.comp K.mkQ.toAddMonoidHom, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : AddSubgroup (Fin K.rank → Iwasawa p T), ∀ v : K.cycles, v.1 ∈ N ↔ t' v = 0 :=
    ⟨t'.ker.map K.cycles.subtype.toAddMonoidHom, fun v =>
      AddSubgroup.mem_map_iff_mem (f := K.cycles.subtype.toAddMonoidHom) (x := v) Subtype.val_injective⟩
  replace h₂ := h₂.map (algebraMap _ (Iwasawa p T))
  rw [map_natCast, Nat.cast_ofNat] at h₂
  obtain ⟨w, hw⟩ := exists_mass_dotProduct (L := L) t' fun v hv => by
    rw [hL] at hv ht
    refine (hN v).1 ((isUniformizerModulo K.span_param).syzygy_mem hu hreg h₂ (fun a ha v hv => ?_)
      (fun i j => ?_) (K.mem_cycles.1 v.2) hv)
    · lift v to K.cycles using K.mem_cycles.2 hv
      rw [← Submodule.coe_smul, hN, ht', K.mkQ.map_smul]
      exact ht a (Ideal.subset_span ha) _
    · exact (hN ⟨_, hc i j⟩).2 ((ht' _).trans (htc (i, j)))
  simp only [ht'] at hw
  refine ⟨w, mem_levelIdeal_of_mass fun a => ?_, hw⟩
  obtain ⟨v, hv⟩ : ∃ v : K.cycles, v.1 = a • K.relation :=
    ⟨⟨_, K.cycles.smul_mem a (K.mem_cycles.2 K.relation_dotProduct)⟩, rfl⟩
  rw [dotProduct_comm, ← smul_eq_mul, ← smul_dotProduct, ← hv, ← hw, (K.mkQ_eq_zero_iff v).2 ⟨a, hv⟩, t.map_zero]

theorem exists_cocycles : ∃ u : Fin K.rank → K.cycles → ZMod p, ∀ w, w ⬝ᵥ K.relation ∈ levelIdeal p L →
    ∃ (m : Fin K.rank → ℕ) (l : Dual (Iwasawa p T) K.module),
      ∀ v, mass p L (v.1 ⬝ᵥ w) = mass p L (l (K.mkQ v)) + ∑ j, m j • u j v := by
  have := K.isFree
  obtain ⟨y, hy, -, hL⟩ := exists_parameters L K.isBasis
  choose u hu using fun j => (mem_iff_exists_dotProduct K.span_relation).1 (hy j)
  refine ⟨fun j v => mass p L (v.1 ⬝ᵥ u j), fun w hw => ?_⟩
  obtain ⟨m, w', e, hw', he, rfl⟩ := (isUniformizerModulo K.span_relation).exists_syzygy hu (hL ▸ hw)
  refine ⟨m, K.boundaries.liftQ (Fintype.linearCombination _ w' ∘ₗ K.cycles.subtype)
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((dotProduct_comm K.relation w').trans hw')), fun v => ?_⟩
  have : mass p L (v.1 ⬝ᵥ e) = 0 := mass_eq_zero (sum_mem fun i _ => Ideal.mul_mem_left _ _ (hL ▸ he i))
  simp only [dotProduct_add, dotProduct_sum, dotProduct_smul, map_add, map_sum, map_nsmul, this, add_zero]
  rfl

theorem finrank_le_of_forms (hp : p ≠ 2) {H : Type} [AddCommGroup H] [Module (ZMod p) H]
    {B : H →ₗ[ZMod p] K.module →+ ZMod p} (hB : Function.Injective B)
    (D : Submodule (Iwasawa p T) (Dual (Iwasawa p T) K.module)) [Finite (_ ⧸ D)]
    {A V : Submodule (ZMod p) H} (hAV : A ≤ V) (hV : ∀ t ∈ V, ∀ a ∈ levelIdeal p L, ∀ v, B t (a • v) = 0)
    (hA : ∀ l ∈ D, ∃ t ∈ A, ∀ v, B t v = mass p L (l v)) :
    finrank (ZMod p) V ≤ finrank (ZMod p) A + (Nat.card (_ ⧸ D) + K.rank + K.rank * K.rank) := by
  by_cases hfin : Module.Finite (ZMod p) V
  swap
  · simp [finrank_of_not_finite hfin]
  have := Submodule.finiteDimensional_of_le hAV
  have := Fintype.ofFinite (_ ⧸ D)
  obtain ⟨c, hc⟩ := exists_obstructions K L hp
  obtain ⟨u, hu⟩ := exists_cocycles K L
  choose out hout using D.mkQ_surjective
  let ev {ι : Type} (v : ι → K.module) : H →ₗ[ZMod p] ι → ZMod p :=
    ⟨⟨fun t i => B t (v i), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  let f := Sum.elim (fun q v => mass p L (out q (K.mkQ v))) u
  have := Module.Finite.span_of_finite (ZMod p) (Set.finite_range f)
  have key : (V ⊓ LinearMap.ker (ev c)).map (ev K.mkQ) ≤ A.map (ev K.mkQ) ⊔ .span _ (Set.range f) := by
    rintro _ ⟨t, ⟨ht, htc⟩, rfl⟩
    obtain ⟨w, hw, htw⟩ := hc (B t) (hV t ht) (congrFun htc)
    obtain ⟨m, l, hl⟩ := hu w hw
    obtain ⟨s, hs, hsl⟩ := hA (l - out (D.mkQ l)) ((Submodule.Quotient.eq D).1 (hout _).symm)
    refine Submodule.mem_sup.2 ⟨_, ⟨s, hs, rfl⟩, f (.inl (D.mkQ l)) + ∑ j, m j • f (.inr j),
      add_mem (Submodule.subset_span ⟨_, rfl⟩)
        (sum_mem fun j _ => nsmul_mem (Submodule.subset_span (Set.mem_range_self _)) _), funext fun v => ?_⟩
    simp [ev, f, hsl, htw, hl, ← add_assoc]
  have hinj : Function.Injective (ev K.mkQ) := fun s t h =>
    hB (AddMonoidHom.ext (K.mkQ_surjective.forall.2 (congrFun h)))
  have h₁ := FixedSpace.finrank_le_inf_ker V (ev c)
  have h₂ := ((Submodule.equivMapOfInjective _ hinj _).finrank_eq.trans_le (Submodule.finrank_mono key)).trans <|
    (Submodule.finrank_add_le_finrank_add_finrank _ _).trans <|
      add_le_add (Submodule.finrank_map_le _ A) (finrank_range_le_card f)
  simp only [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Nat.card_eq_fintype_card] at h₁ h₂ ⊢
  omega

theorem integralMod_indicator [CompactSpace T] : integralMod (indicator (ZMod p) L) = mass p L := by
  classical
  refine hom_ext (continuous_integralMod _) continuous_mass fun x => ?_
  simp [mass_apply, indicator_apply, Finsupp.single_apply]

end Crowell

variable {g : ℕ} {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}

theorem hasBoundedCodimension (h : Setting ρ Φ) : HasBoundedCodimension (translation Φ) := by
  intro U
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  let D := levelIdeal p U • (⊤ : Submodule (Iwasawa p (Layer Φ.kernel))
    (Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module))
  have : Finite (_ ⧸ D) := Submodule.finite_quotient_smul _ (IsNoetherian.noetherian _)
  refine ⟨_, fun L A hAV hA => finrank_le_of_forms M.complex L h.ne_two (B := M.duality)
    (fun s t hst => M.duality_ext (DFunLike.congr_fun hst)) D hAV (fun t ht a ha => ?_) fun l hl => ?_⟩
  · induction ha using Submodule.span_induction with
    | mem a ha =>
      intro v
      obtain rfl | ⟨x, hx, rfl⟩ := ha
      · rw [Nat.cast_smul_eq_nsmul, M.duality_p_smul]
      · simpa [ht _ (L.inv_mem hx), sub_smul, sub_eq_zero] using (M.duality_translation x⁻¹ t v).symm
    | zero => simp
    | add a b _ _ ha hb => simp [add_smul, ha, hb]
    | smul c a _ ha => exact fun v => by rw [smul_eq_mul, mul_comm, mul_smul, ha]
  · let F : Dual (Iwasawa p (Layer Φ.kernel)) M.complex.module →+ DualModule Φ :=
      .mk' (transposeForm M · (indicator _ L)) fun _ _ => by ext; simp
    refine ⟨F l, Submodule.smul_induction_on (p := (F · ∈ A)) hl (fun a ha l hl => ?_)
      fun l l' hl hl' => (map_add F l l').symm ▸ add_mem hl hl', fun v => ?_⟩
    · clear hl
      induction ha using Submodule.span_induction generalizing l with
      | mem a ha =>
        obtain rfl | ⟨x, hx, rfl⟩ := ha
        · convert A.zero_mem
          ext
          simp [F]
        · convert hA _ (intertwines_transposeForm M l) _ (U.inv_mem hx)
          ext
          simp [F, integralMod_regular, sub_mul]
      | zero => simp
      | add a b _ _ ha hb => simpa [add_smul] using add_mem (ha l) (hb l)
      | smul c a _ ha => simpa only [smul_eq_mul, mul_comm c, mul_smul] using ha (c • l)
    · obtain ⟨z, rfl⟩ := M.exists_hom_eq v
      simp [F, integralMod_indicator]

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
