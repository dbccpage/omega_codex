import Gln.ArtinConjecture.AllFields.PatchedComplexes.RingTheory.TorusStalk
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Ring
namespace ArtinAllFields.CyclicPatchedModules.LocalRingTheory
open ArtinSoluble ArtinSoluble.CA IsLocalRing Fld.Lev Ideal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R R₀ : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R₀] [IsCNL R] [IsCNL R₀]

theorem cyc_map [IsCM R] [IsCM R₀] {y : Pt O (S.Tor N) R₀} {𝔞 : Ideal R₀} (h : IsCyc S y 𝔞) {g : R₀ →+* R} (fl : g.Flat) (ne : 𝔞.map g ≠ ⊤) :
    IsCyc S (y.map g) (𝔞.map g) :=
  let ⟨f, k, e⟩ := h.flat
  ⟨ne, cm_map fl h.cm ne, reg_flat fl h.reg, ⟨_, k.comp (Stalk.flat_quotient fl 𝔞), fun t => by rw [RingHom.comp_apply, e]; rfl⟩,
    height_map fl h.cm ne ▸ h.height⟩

variable [PComplete p R]

theorem Ov.cyc_one [FFinite p R] [FFinite p R₀] {δ : S.Tor (0 + 1) →ₜ* Γ} {y : Pt O Γ R} {y₀ : Pt O (S.Tor 0) R₀} {ι} (o : Ov δ y y₀ ι) (fl : y₀.Flat) :
    IsCyc S (y.pull δ) (AugmentationIdeal₃ (onU δ y)) := by
  have reg : Reg ⊥ (p : R₀) := by simpa using reg_flat fl reg_iwasawa
  refine ⟨o.rel.ne, o.rel.cm, by simpa using o.rel.reg reg, ?_, fun r b hb => ?_⟩
  · simp only [Pt.chr_pull]
    refine ((isDiagonalComplement_one (Fld.Lev.Ample.hypU o.full)).torsFlat ((ch y).comp δ.toMonoidHom) _).2 (fun a ha => ?_) ?_
    · rw [show (fun _ => a) = S.emb (Fin.last 0) a by simp [funext_iff, Sd.emb_apply]]
      exact sub_one_mem_augmentationIdeal (onU δ y) ⟨a, ha⟩
    have e : MonoidAlgebra ℤ Unit ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv _
    have h1 : (algebraMap ℤ O).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
    have h2 : (algebraMap O (S.𝔸 O 0)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
    have := o.flatOver (𝔠 := ⊥) (G := Unit) (k := 1) (flatOver_iff.2 ⟨_, ((((RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp h1).comp h2).comp
      fl).comp (.of_bijective (f := (RingEquiv.quotientBot R₀).symm.toRingHom) (RingEquiv.bijective _)), fun _ => (RingHom.map_one _).trans (by simp)⟩)
    rw [Ideal.map_bot, bot_sup_eq] at this
    obtain ⟨f, fl, hf⟩ := flatOver_iff.1 this
    exact flatOver_iff.2 ((flat_transport MulEquiv.prodUnique.symm fl).imp fun _ h => ⟨h.1, by simp [h.2, hf]⟩)
  · rw [show (AugmentationIdeal₃ (onU δ y)).height = r by simpa using o.height hb bot_ne_top reg]
    simp

theorem cyc_one (hS : S.Ample) [IsCM R] {y : Pt O (S.Tor 1) R} (fl : y.Flat) (le : S.GlobalCharacterIdeal O 0 ≤ y.centre) : IsCyc S y ((S.GlobalCharacterIdeal O 0).map y) := by
  have cnl (N) : IsCNL (S.𝔸 O N) := {}
  have := FFinite.of_completeNoetherianLocal p O
  have : IsCM O := by
    have := OneModule₂.cm_up (b := ⊥) (PComplete.mem_maximalIdeal p O) (mem_nonZeroDivisors_of_ne_zero (NeZero.ne (p : O))).1
      (by rw [bot_sup_eq, ← IsCoef.maximalIdeal_eq]; exact inferInstanceAs (IsCM (IsLocalRing.ResidueField O)))
    exact .of_equiv (RingEquiv.quotientBot O)
  have P (N) : IsPatch p (ch (.univ O (S.Tor N))) := Common.isPatch (.of_bijective Function.bijective_id)
  have o : Ov (.id _) (.univ O (S.Tor (0 + 1))) (.univ O (S.Tor 0)) (Iwasawa.push O (S.trunc 0)).toRingHom :=
    ⟨hS, ⟨.id _, fun _ => rfl⟩, ⟨P _, P _, fun _ => Iwasawa.push_of .., PComplete.mem_maximalIdeal p _⟩, ⟨(Iwasawa.isLocalHom_push _).1⟩,
      AI_le_iff_sub_one_mem.2 fun a u => (u.map (Iwasawa.aug O _)).ne_zero (by simp [onU, ch, Pt.univ])⟩
  have h := o.cyc_one (.id _)
  rw [← map_IU_last_eq_AI, Pt.pull_id, Pt.univ, Ideal.map_id] at h
  exact cyc_map h fl (ne_top_of_le_ne_top IsPrime.ne_top' (map_le_of_le_comap le))

variable [FFinite p R] [FFinite p R₀] {δ : S.Tor (n + 2) →ₜ* Γ} {y : Pt O Γ R} {y₀ : Pt O (S.Tor (n + 1)) R₀} {ι : R₀ →+* R} {𝔞₀ : Ideal R₀} {𝔞 𝔯 : Ideal R}
namespace Ov
variable (o : Ov δ y y₀ ι) (cyc : IsCyc S y₀ 𝔞₀) (h𝔯 : 𝔯 = 𝔞₀.map ι ⊔ AugmentationIdeal₃ (onU δ y))
include o cyc h𝔯

theorem simple {μ : Iwasawa R S.LevelClassGroup} {W} (hW : W = (maximalIdeal R₀).map ι ⊔ AugmentationIdeal₃ (onU δ y) ⊔ (tors O Γ).map y)
    (mem : S.int μ 1 ∈ maximalIdeal R) (mem' : S.int μ F.dε ∈ maximalIdeal R) (reg : Reg W (S.int μ 1)) (reg' : Reg (W ⊔ span {S.int μ 1}) (S.int μ F.dε))
    {s : S.U} (hs : orderOf s = F.q) (X : Type) (σ : X) (L L' : R) (dL : X → R) (e : L - S.int μ 1 ∈ 𝔯 ⊔ span {(p : R)})
    (e' : ∀ I : Ideal R, L' ∈ I ↔ S.int μ F.dε ∈ I) (hσ : dL σ - S.der μ (S.kummerClass s) ∈ 𝔯) (un : ∃ a, IsUnit (dL a)) :
    IsSimple p σ 𝔯 L L' dL ∧ Reg (𝔯 ⊔ span {(p : R), L}) L' := by
  subst hW
  obtain ⟨rel, r1⟩ := o.rel.cut o.tors_le mem reg
  have r2 := (rel.cut o.tors_le mem' (by rwa [← sup_assoc, sup_right_comm])).2 (𝔞₀ ⊔ span {(p : R₀)})
  specialize r1 (𝔞₀ ⊔ span {(p : R₀)})
  have k : (𝔞₀ ⊔ span {(p : R₀)}).map ι ⊔ AugmentationIdeal₃ (onU δ y) = 𝔯 ⊔ span {(p : R)} := by
    rw [Ideal.map_sup, map_span, Set.image_singleton, map_natCast, sup_right_comm, h𝔯]
  have c := mem_congr e
  simp only [sup_le_iff, span_singleton_le_iff_mem] at c
  rw [k] at r1
  rw [← sup_assoc, k, show 𝔯 ⊔ span {(p : R)} ⊔ span {S.int μ 1} = 𝔯 ⊔ span {(p : R), L} by
    above I; rw [← and_assoc]; exact (and_congr_right (c I)).symm] at r2
  have le : 𝔯 ≤ maximalIdeal R := h𝔯 ▸ sup_le (o.map_le cyc.ne) o.le
  have hp := o.tower.p_mem
  have d (I) (le : 𝔯 ≤ I) (hp : (p : R) ∈ I) := (mem_congr hσ I le).trans (der_root o.full μ hp hs)
  refine ⟨⟨h𝔯 ▸ o.rel.cm_sup cyc.cm cyc.ne, by simpa [h𝔯] using o.rel.reg cyc.reg, fun z h => r1 z ?_, un.imp fun a u => ⟨?_, u⟩, fun h => ?_, ?_⟩,
    fun z h => r2 z (mem_of_dvd _ (mul_dvd_mul_right (mem_span_singleton.1 ((e' _).1 (mem_span_singleton_self _))) z) h)⟩
  · exact OneModule₂.mem_eq (Ideal.sub_mem _ h (mul_mem_right z _ e)) (by ring)
  · rintro rfl; exact (d _ le hp).2 mem' u
  · refine (?_ : _ ≤ maximalIdeal R) (r2 1 (by rwa [mul_one, ← e'])) isUnit_one
    simp only [span_insert, sup_le_iff, span_singleton_le_iff_mem]
    exact ⟨le, hp, (c _ ⟨le, hp⟩).2 mem⟩
  · above I
    exact and_congr_right fun a => and_congr_right fun b => by rw [e', d I a b]

variable {σ : S.U} {L L' : R} {dL : S.U → R} (hσ : orderOf σ = F.q) (d : IsSimple p σ 𝔯 L L' dL)
  (h : IsStep p F.q (fun a => onU δ y a - 1) σ 𝔯 𝔞 L L' dL) (central : ∀ a ∈ S.U, ch y (δ fun _ => a) - 1 ∈ 𝔞)
include hσ d h central

theorem isCyc : IsCyc S (y.pull δ) 𝔞 := by
  obtain ⟨fl, cm⟩ := o.flat_cm
  have := ((cm_iff fl o.loc).1 cm).1
  have hr := isRoot (onU δ y) hσ
  obtain ⟨a, -, u⟩ := d.unit
  have n1 : 𝔯 ⊔ span {L} ≠ ⊤ := fun e => d.ne (by rw [span_insert, sup_left_comm, e]; simp)
  have ne : 𝔞 ≠ ⊤ := ne_top_of_le_ne_top n1 (le_sup_left.trans (h.quot a u).le)
  refine ⟨ne, h.cm, h.reg_p, ?_, fun r b hb => ?_⟩
  · obtain ⟨G, _, k, hk⟩ := exists_isDiagonalComplement o.full hσ n
    obtain ⟨s, s1, hs⟩ := hk.succ o.full hσ
    have := hk.finite
    have := hs.finite
    have pg := (isPGroup _ fun g e => hs.inj g 1 (one_mem _) (congrFun e)).of_injective (.inl _ _) (Prod.mk_left_injective _)
    simp only [Pt.chr_pull]
    refine (hs.torsFlat ((ch y).comp δ.toMonoidHom) _).2 central (h.flat hr d pg _ (by simp [s1, onU]) ?_)
    rw [MonoidHom.comp_assoc, MonoidHom.coprod_comp_inl, h𝔯]
    exact o.flatOver ((hk.torsFlat _ _).1 cyc.flat)
  · rw [height_of_dim (ne_top_of_le_ne_top n1 le_sup_left) ne 1 (h.dim hr d), h𝔯, o.height hb cyc.ne cyc.reg,
      height_map fl cyc.cm (ne_top_of_le_ne_top IsPrime.ne_top' (o.map_le cyc.ne)), Nat.cast_succ (n + 1), add_mul, ← cyc.height r b hb]
    push_cast; ring

theorem circ (reg : Reg (𝔯 ⊔ span {(p : R), L}) L') {J : Ideal R} (hJ : J = 𝔞 ⊔ (tors O _).map (y.pull δ)) : IsCM (R ⧸ J) ∧ Reg J (p : R) ∧ ∀ a, IsUnit (dL a) → ∀ t : R, t = onU δ y a - 1 →
    ∃ γ, Ann J t γ ∧ Ann J γ t ∧ J ⊔ span {t, γ} = J ⊔ span {t, L'} := by
  have hr := isRoot (onU δ y) hσ
  obtain ⟨G, _, k, hk⟩ := exists_isDiagonalComplement o.full hσ n
  obtain ⟨s, s1, hs⟩ := hk.succ o.full hσ
  have := hk.finite
  have := q_ne F
  have pg := (isPGroup _ fun g e => hs.inj g 1 (one_mem _) (congrFun e)).of_injective (.inl _ _) (Prod.mk_left_injective _)
  have fl := o.flatOver ((hk.torsFlat _ _).1 cyc.flat)
  generalize (lastTors S (n + 1)).coprod ((S.trunc (n + 1)).toMonoidHom.comp k) = κ at fl hs
  let D := (ch y).comp δ.toMonoidHom
  obtain ⟨h', d'⟩ := h.quotient hr d pg (D.comp κ) (h𝔯 ▸ fl) (𝔣 := AugmentationIdeal₃ (D.comp κ)) rfl
  obtain rfl : J = 𝔞 ⊔ AugmentationIdeal₃ (D.comp κ) ⊔ span {onU δ y σ - 1} := by
    rw [hJ, tors, Pt.map_augIdeal, sup_assoc]
    above I
    rw [span_le, AI_le_iff_sub_one_mem, Set.image_subset_iff]
    simp only [Pt.chr_pull]
    refine and_congr_right fun le => ⟨fun H => ⟨fun g => H (κ.isOfFinOrder (isOfFinOrder_of_finite g)),
      H (((S.emb (Fin.last _)).toMonoidHom.comp S.U.subtype).isOfFinOrder (finOrder hσ))⟩, fun H t ht => ?_⟩
    have e (t) : t ∈ ((Ideal.Quotient.mk I).toMonoidHom.comp D).ker ↔ D t - 1 ∈ I := Ideal.Quotient.eq
    obtain ⟨⟨g, z⟩, a, ha, w⟩ := hs.surj t (IsOfFinOrder.apply ht)
    obtain rfl : t = κ g * s z * fun _ => a := funext w
    refine (e _).1 (mul_mem (mul_mem ((e _).2 (H.1 g)) ?_) ((e _).2 (le (central a ha))))
    rw [show z = .ofAdd 1 ^ z.toAdd.val by simp [← ofAdd_nsmul], s.map_pow, s1]
    exact Subgroup.pow_mem _ ((e _).2 H.2) _
  obtain ⟨c1, c2⟩ := h'.coinv hr (d' reg).1
  refine ⟨c1, c2, ?_⟩
  rintro a u t rfl
  have m := (h'.quot a u).ge (mem_sup_left (h'.u_mem σ))
  obtain ⟨γ, hγ⟩ := OneModule₂.mem_sup.1 m
  refine ⟨γ, (h'.pair a γ u hγ).1, (h'.pair a γ u hγ).2, ?_⟩
  convert h'.gamma a γ u hγ using 1 <;>
    rw [span_insert, ← sup_assoc, sup_right_comm _ (span {onU δ y σ - 1}), OneModule₂.sup_of_mem m, h'.quot a u, span_insert, ← sup_assoc]

end Ov
end ArtinAllFields.CyclicPatchedModules.LocalRingTheory
