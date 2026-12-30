import Gln.ArtinConjecture.AllFields.CharacterSpaces.ProductStalk
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.CharacterSpaces.EtaleCoordinates
import Gln.ArtinConjecture.AllFields.Complexes.Ends
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.Common
open IsLocalRing ArtinSoluble CA Iwasawa Function Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O A R Γ : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

theorem isPatch {x : Pt O Γ R} (h : PEtale p x) : IsPatch p (x.toMonoidHom.comp (of O)) := by
  have := FFinite.of_completeNoetherianLocal p O
  have := Sheet.IsCoord.charP_residue (PComplete.mem_maximalIdeal p O)
  have H : ∀ a : O, (p : O) ∣ a ↔ residue O a = 0 := fun a => by
    rw [residue_eq_zero_iff, IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine (IsPatch.iwasawa Γ (.of_perfect (mem_nonZeroDivisors_of_ne_zero (NeZero.ne _)) (fun a => ?_) fun a => ?_)).comp h
  · simp +contextual [H]
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (residue O a) (NeZero.pos p)
    obtain ⟨b, rfl⟩ := residue_surjective b
    exact ⟨b, by simp [H, hb]⟩

theorem trunc_eq (t : S.Tor N) : S.trunc N t = Fin.snoc t 1 := rfl
theorem emb_eq (i : Fin N) (a : S.H) : S.emb i a = Pi.mulSingle i a := rfl
theorem trunc_mul_emb (t : S.Tor (N + 1)) : S.trunc N (fun i => t i.castSucc) * S.emb (Fin.last N) (t (Fin.last N)) = t :=
  funext fun i => by induction i using Fin.lastCases <;> simp [trunc_eq, emb_eq]

theorem flat_trunc {x : Pt O (S.Tor (N + 1)) R} (h : x.Flat) : (x.pull (S.trunc N)).Flat := by
  let f := (S.trunc N).coprod (S.emb (Fin.last N))
  let e : S.Tor N × S.H ≃ₜ* S.Tor (N + 1) :=
    { toFun := f
      invFun t := (fun i => t i.castSucc, t (Fin.last N))
      left_inv t := by simp [f, trunc_eq, emb_eq]
      right_inv := trunc_mul_emb
      map_mul' := map_mul f
      continuous_toFun := f.continuous
      continuous_invFun := by fun_prop }
  let e' := (prodEquiv O (S.Tor N) S.H).symm.trans (pushEquiv O e)
  have : (push O (S.trunc N)).toRingHom = e'.toAlgHom.toRingHom.comp (algebraMap _ _) := RingHom.ext fun a => by
    change push O _ a = pushEquiv O e ((prodEquiv O (S.Tor N) S.H).symm (algebraMap _ _ a))
    rw [← prodEquiv_push_inl, AlgEquiv.symm_apply_apply, pushEquiv_apply, push_push]
    exact congrArg (push O · a) (ContinuousMonoidHom.ext fun t => (by simp [f] : f (t, 1) = S.trunc N t).symm)
  refine RingHom.Flat.comp ?_ h
  rw [this]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp (.of_bijective e'.bijective)

omit [IsCoef p O] in
theorem bdry_le_iff {x : Pt O (S.Tor N) R} [IsDomain R] : S.bdry O N ≤ RingHom.ker x ↔
    ∃ I : Finset (Fin N), (∃ i, i ∈ I) ∧ (∃ i, i ∉ I) ∧ ∀ a ∈ S.U, x.chr (fun i => if i ∈ I then a else 1) = 1 := by
  rw [bdry, (RingHom.ker_isPrime x).prod_le]
  simp [famIdeal, Pt.augIdeal_le_ker, torusElementOfFamily_const, Finset.eq_univ_iff_forall, Finset.eq_empty_iff_forall_notMem, and_assoc]

omit [IsCoef p O] in
theorem bdry_trunc {x : Pt O (S.Tor (N + 1)) R} [IsDomain R] (c : ∀ a ∈ S.U, x.chr (fun _ => a) = 1)
    (n : ¬ S.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x) (h : S.bdry O (N + 1) ≤ RingHom.ker x) : S.bdry O N ≤ RingHom.ker (x.pull (S.trunc N)) := by
  have H : ∀ I : Finset (Fin (N + 1)), (∀ a ∈ S.U, x.chr (fun i => if i ∈ I then a else 1) = 1) →
      ∀ a ∈ S.U, x.chr (fun i => if i ∈ Iᶜ then a else 1) = 1 := fun I h a ha => by
    rw [← mul_one (x.chr _)]
    nth_rw 1 [← h a ha, ← map_mul, ← c a ha]
    exact congrArg _ (funext fun i => by by_cases hi : i ∈ I <;> simp [hi])
  obtain ⟨I, ⟨i, hi⟩, hl, h⟩ : ∃ I : Finset (Fin (N + 1)), (∃ i, i ∈ I) ∧ Fin.last N ∉ I ∧
      ∀ a ∈ S.U, x.chr (fun i => if i ∈ I then a else 1) = 1 := by
    obtain ⟨I, h1, h2, h3⟩ := bdry_le_iff.1 h
    by_cases hl : Fin.last N ∈ I
    exacts [⟨Iᶜ, by simpa, by simpa, H I h3⟩, ⟨I, h1, hl, h3⟩]
  obtain ⟨i, rfl⟩ := i.eq_castSucc_or_eq_last.resolve_right (by rintro rfl; exact hl hi)
  refine bdry_le_iff.2 ⟨Finset.univ.filter fun i : Fin N => i.castSucc ∈ I, ⟨i, by simpa⟩, ?_, fun a ha => ?_⟩
  · by_contra! k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at k
    refine n (x.augIdeal_le_ker.2 ?_)
    rintro _ ⟨a, ha, rfl⟩
    rw [← H I h a ha]
    exact congrArg _ (funext fun i => by induction i using Fin.lastCases <;> simp [emb_eq, k, hl])
  · rw [Pt.chr_pull, ← h a ha]
    exact congrArg _ (funext fun i => by induction i using Fin.lastCases <;> simp [trunc_eq, hl])

theorem exists_field [PComplete p R] {x : Pt O Γ R} (h : PEtale p x) {f : Γ → ℤ_[p]} (c : Continuous f) (hf : ∀ a b, f (a * b) = f a + f b) :
    ∃ D, Sheet.IsDer (.id R) D ∧ ∀ μ, D (x μ) = measureIntegral (x.taylor μ) f := by
  refine (Sheet.IsDer.extend h ⟨fun a b => by rw [map_add, moment_add_left _ _ c], fun a b => ?_⟩).exists
  have := dvd_moment_mul_sub_sum (x.taylor a) (x.taylor b) (u := ![f, 1]) (v := ![1, f]) c (by simp [Fin.forall_fin_two, c, continuous_one])
    (by simp [Fin.forall_fin_two, c, continuous_one]) (c := 0) (by simp [hf])
  simp at this ⊢
  linear_combination this

variable [IsLocalRing A] [IsLocalRing R]

theorem p_mem {x : Pt O (S.Tor N) R} (h : S.IsSeedPt x.centre) : (p : R) ∈ maximalIdeal R := by
  rw [← map_natCast x]; exact h.eis_le p_mem_eis

theorem map_globalCharacterIdeal_le_maximalIdeal {x : Pt O (S.Tor N) R} (h : S.IsSeedPt x.centre) (i) : (S.GlobalCharacterIdeal O i).map x ≤ maximalIdeal R :=
  Ideal.map_le_of_le_comap ((IU_le_eis_ideal i).trans h.eis_le)

theorem tors_le {x : Pt O (S.Tor N) R} (h : S.IsSeedPt x.centre) : (tors O _).map x ≤ maximalIdeal R := by
  have := Sheet.IsCoord.charP_residue (p_mem h)
  rw [tors, x.map_augIdeal, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ha
  refine (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero (n := p ^ n) ?_)
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hn]
  simp

structure Lower (x : Pt O (S.Tor (N + 1)) R) (y : Pt O (S.Tor N) A) (g : A →+* R) : Prop where
  up : S.IsStalkPt x
  down : S.IsStalkPt y
  isLocalHom : IsLocalHom g
  surj : Surjective ((residue R).comp g)
  eq : x.pull (S.trunc N) = y.map g

variable {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R}

theorem exists_lower (h : S.IsStalkPt x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (y : Pt O (S.Tor N) A) (g : A →+* R), Lower x y g := by
  have := FFinite.of_completeNoetherianLocal p O
  have := Sheet.IsCoord.charP_residue (p_mem h.seed)
  have := h.closed
  have := h.stalk.cnl
  obtain ⟨A, _, y, r, hy, hr⟩ := exists_isStalk p ((residue R).comp (x.pull (S.trunc N)))
  have := hy.cnl
  obtain ⟨g, ⟨e, rfl⟩, -⟩ := Stalk.lift hy.etale residue_surjective _ r hr
  have := IsLocalHom.of_surjective _ hy.surj
  have lg := isLocalHom_of_comp g (residue R)
  refine ⟨A, _, inferInstance, y, g, h, ⟨?_, ⟨hy.cnl, residue_surjective, hy.etale, hy.flat⟩, ?_⟩, lg, hy.surj, e.symm⟩
  · rw [← Pt.centre_map y g, Pt.map, e]; exact h.seed.trunc
  · exact .of_ringEquiv _ _ (RingEquiv.ofBijective (ResidueField.lift ((residue R).comp g))
      ⟨RingHom.injective _, .of_comp (g := residue A) hy.surj⟩).symm

def ratio (x : Pt O (S.Tor (N + 1)) R) (i : Fin N) : Pt ℤ_[p] S.LevelClassGroup R := (x.pull (S.glob i.castSucc / S.glob (Fin.last N))).zp
def fibre (x : Pt O (S.Tor (N + 1)) R) (g : A →+* R) : Ideal R :=
  (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x ⊔ (maximalIdeal A).map g

namespace Lower
variable (h : Lower x y g)
include h

theorem chr (a) : g (y.chr a) = x.chr (S.trunc N a) := by rw [← Pt.chr_pull, h.eq]; rfl

theorem fibre_le : fibre x g ≤ maximalIdeal R :=
  sup_le (sup_le (map_globalCharacterIdeal_le_maximalIdeal h.up.seed _) (tors_le h.up.seed)) (((local_hom_TFAE g).out 1 3).1 h.isLocalHom)

theorem eis_le : (S.eis O _).map x ≤ fibre x g := by
  rw [eis_succ, Ideal.map_sup]
  refine sup_le (le_sup_of_le_right (Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun a ha => ?_))) (le_sup_of_le_left le_sup_left)
  change x.pull (S.trunc N) a ∈ (maximalIdeal A).map g
  rw [h.eq]
  exact Ideal.mem_map_of_mem g (h.down.seed.eis_le ha)

theorem smooth (hU : S.HasSplitArtinAndInjectiveUnits) : ∃ V, Smooth g V ∧ V ⊔ ((tors O _).map y).map g = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x := by
  have := Sheet.IsCoord.charP_residue (p_mem h.up.seed)
  have := h.up.closed
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have : PComplete p A := .of_mem _ (p_mem h.down.seed)
  let r : S.Tor (N + 1) →* S.Tor N := .pi fun i => Pi.evalMonoidHom _ i.castSucc
  let l : S.Tor (N + 1) →* S.LevelClassGroup := S.art.toMonoidHom.comp (Pi.evalMonoidHom _ (Fin.last N))
  let c := (QuotientGroup.mk' (CommGroup.torsion S.LevelClassGroup)).comp l
  obtain ⟨s, hs⟩ : ∃ s : S.LevelClassGroup ⧸ CommGroup.torsion S.LevelClassGroup →* S.LevelClassGroup, ∀ a, QuotientGroup.mk (s a) = a := by
    obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
    refine ⟨QuotientGroup.lift _ (.mk' (fun a => a / (e a).1) fun a b => by simp [div_mul_div_comm]) fun a ha => ?_, ?_⟩
    · have : e a = (⟨a, ha⟩, 1) := (e.symm_apply_eq.1 (he ⟨a, ha⟩)).symm
      simp [this]
    · exact QuotientGroup.mk_surjective.forall.2 fun a => by simp
  have re : ∀ a, r (S.emb (Fin.last N) a) = 1 := fun a => funext fun i => by simp [r, emb_eq]
  have le : ∀ a, l (S.emb (Fin.last N) a) = S.art a := fun a => by simp [l, emb_eq]
  have hc : ∀ a, c a = 1 ↔ IsOfFinOrder (l a) := fun a => QuotientGroup.eq_one_iff _
  have mul : ∀ {I J : Ideal R} {a b}, (x.chr a : R) - 1 ∈ I → (x.chr b : R) - 1 ∈ J → (x.chr (a * b) : R) - 1 ∈ I ⊔ J := fun {I J a b} ha hb =>
    Submodule.mem_sup.2 ⟨_, ha, _, J.mul_mem_left (x.chr a) hb, by simp; ring⟩
  have H : ∀ a, r a = 1 → c a = 1 → (x.chr a : R) - 1 ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x := fun a h1 h2 => by
    have : S.emb (Fin.last N) (a (Fin.last N) / S.sec (l a)) * S.emb (Fin.last N) (S.sec (l a)) = a := by
      rw [← map_mul, div_mul_cancel]
      conv_rhs => rw [← trunc_mul_emb a, show (fun i : Fin N => a i.castSucc) = 1 from h1, map_one, one_mul]
    rw [← this]
    rw [GlobalCharacterIdeal, tors, x.map_augIdeal, x.map_augIdeal]
    exact mul (Ideal.subset_span ⟨_, ⟨_, S.mem_U.2 (by simp [hU.artin_section, l]), rfl⟩, rfl⟩)
      (Ideal.subset_span ⟨_, (S.glob (Fin.last N)).toMonoidHom.isOfFinOrder ((hc a).1 h2), rfl⟩)
  obtain ⟨π, su, e, k⟩ := exists_split (p := p) (isPatch h.up.stalk.etale) (isPatch h.down.stalk.etale) r c (S.trunc N).toMonoidHom
    ((S.glob (Fin.last N)).toMonoidHom.comp s) (fun a => funext fun i => by simp [r, trunc_eq]) (fun a => by simp [c, l, trunc_eq])
    (fun a => re _) (fun a => (congrArg QuotientGroup.mk ((le _).trans (hU.artin_section _))).trans (hs a)) g h.chr (residue R) h.surj
    fun a h1 h2 => Ideal.Quotient.eq.2 (h.fibre_le (Ideal.mem_sup_left (H a h1 h2)))
  have k' : ∀ a, IsOfFinOrder (S.art a) → (x.chr (S.emb (Fin.last N) a) : R) - 1 ∈ RingHom.ker π := fun a ha =>
    k.ge (Ideal.subset_span ⟨_, ⟨re a, by rwa [hc, le]⟩, rfl⟩)
  rw [Ideal.map_map, ← Pt.map, ← h.eq]
  refine ⟨_, .of_iwasawa (p := p) su e, le_antisymm (sup_le ?_ (le_sup_of_le_right ?_)) (sup_le (le_sup_of_le_left ?_) ?_)⟩
  · rw [k, Ideal.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact H a ha.1 ha.2
  all_goals simp only [tors, GlobalCharacterIdeal, Pt.map_augIdeal, Ideal.span_le, Pt.chr_pull]
  · rintro _ ⟨a, ha, rfl⟩
    exact Ideal.subset_span ⟨_, (S.trunc N).toMonoidHom.isOfFinOrder ha, rfl⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact k' a (by simp [S.mem_U.1 ha])
  · rintro _ ⟨a, ha, rfl⟩
    rw [← trunc_mul_emb a, mul_comm]
    exact mul (k' _ (l.isOfFinOrder ha)) (Ideal.subset_span ⟨_, r.isOfFinOrder ha, rfl⟩)

theorem deriv (hU : S.HasSplitArtinAndInjectiveUnits) {η} (hη : η ∈ S.homs ℤ_[p]) {i : Fin N} {a b : R} {μ ν : S.Λ} (hμ : ratio x i μ ∈ maximalIdeal R)
    (hν : ratio x i ν ∈ maximalIdeal R) (e : a * ratio x i μ + b * ratio x i ν ∈ fibre x g ⊔ maximalIdeal R ^ 2) :
    a * S.int ((ratio x i).taylor μ) η + b * S.int ((ratio x i).taylor ν) η ∈ maximalIdeal R := by
  have := h.up.stalk.cnl
  have : PComplete p R := .of_mem _ (p_mem h.up.seed)
  obtain ⟨f₀, h₀⟩ := S.mem_homs_iff.1 hη
  obtain ⟨f, hf⟩ : ∃ f : S.Tor (N + 1) →* Multiplicative ℤ_[p], ∀ t, f t = (f₀ (S.art (t (Fin.last N))))⁻¹ :=
    ⟨f₀⁻¹.comp (S.art.toMonoidHom.comp (Pi.evalMonoidHom _ (Fin.last N))), fun _ => rfl⟩
  have c : Continuous fun t => (f t).toAdd := IsFiniteZpModule.continuous (p := p) f
  obtain ⟨D, hD, Dx⟩ := exists_field h.up.stalk.etale c (by simp)
  have Dp : ∀ {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] (φ : Δ →ₜ* S.Tor (N + 1)) μ,
      D (x.pull φ μ) = measureIntegral ((x.pull φ).taylor μ) fun t => (f (φ t)).toAdd := fun φ μ => by
    rw [Pt.pull_apply, Dx, ← Pt.pull_apply, Pt.taylor_pull]
    exact moment_push c φ _
  have Dg : (fun a => D (g a)) = fun _ => 0 := (Sheet.IsDer.extend (z := g) (D := fun _ => 0) h.down.stalk.etale ⟨by simp, by simp⟩).unique
    ⟨⟨by simp [hD.add], by simp [hD.mul]⟩, fun μ => by
      change D (y.map g μ) = 0
      rw [← h.eq, Dp]
      simpa [hf, trunc_eq, Pi.zero_def] using moment_smul_right ((x.pull (S.trunc N)).taylor μ) (f := (1 : S.Tor N → ℤ_[p])) continuous_one 0⟩
    ⟨⟨by simp, by simp⟩, fun _ => rfl⟩
  have Dr : ∀ μ, D (ratio x i μ) = S.int ((ratio x i).taylor μ) η := fun μ => (Dp _ _).trans <| by
    rw [Pt.taylor_mapCoeff]
    refine congrArg _ (funext fun t => ?_)
    change (f (S.emb _ (S.sec t) / S.emb _ (S.sec t))).toAdd = _
    simp [hf, emb_eq, h₀, hU.artin_section]
  let I : Ideal R :=
    { carrier := {w | residue R w = 0 ∧ residue R (D w) = 0}
      zero_mem' := by simp [hD.zero]
      add_mem' := fun a b => by simp only [Set.mem_setOf_eq, hD.add, map_add, a.1, a.2, b.1, b.2, add_zero, and_self]
      smul_mem' := fun c _ a => by
        simp only [Set.mem_setOf_eq, smul_eq_mul, hD.mul, RingHom.id_apply, map_add, map_mul, a.1, a.2, mul_zero, zero_mul, add_zero, and_self] }
  have aug : ∀ s : Set (S.Tor (N + 1)), (augIdeal O s).map x ≤ maximalIdeal R → (∀ t ∈ s, f t = 1) → (augIdeal O s).map x ≤ I := fun s h1 h2 => by
    rw [x.map_augIdeal, Ideal.span_le] at h1 ⊢
    refine fun w hw => ⟨(residue_eq_zero_iff _).2 (h1 hw), ?_⟩
    obtain ⟨t, ht, rfl⟩ := hw
    rw [hD.sub, hD.one, Pt.coe_chr, Dx, Pt.taylor_of, ← Algebra.smul_def, moment_smul_left _ c, measureIntegral_of c, h2 t ht]
    simp
  have le : fibre x g ⊔ maximalIdeal R ^ 2 ≤ I := by
    refine sup_le (sup_le (sup_le (aug _ (map_globalCharacterIdeal_le_maximalIdeal h.up.seed _) ?_) (aug _ (tors_le h.up.seed) fun t ht => (f.isOfFinOrder ht).eq_one')) ?_) ?_
    · rintro _ ⟨a, ha, rfl⟩
      simp [hf, emb_eq, S.mem_U.1 ha]
    · refine Ideal.map_le_of_le_comap fun a ha => ⟨(residue_eq_zero_iff _).2 (h.fibre_le (Ideal.mem_sup_right (Ideal.mem_map_of_mem g ha))), ?_⟩
      rw [congrFun Dg a, map_zero]
    · rw [sq, Ideal.mul_le]
      intro a ha b hb
      rw [← residue_eq_zero_iff] at ha hb
      exact ⟨by rw [map_mul, ha, zero_mul], by simp only [hD.mul, RingHom.id_apply, map_add, map_mul, ha, hb, zero_mul, add_zero]⟩
  rw [← residue_eq_zero_iff] at hμ hν ⊢
  simpa only [hD.add, hD.mul, Dr, RingHom.id_apply, map_add, map_mul, hμ, hν, zero_mul, add_zero] using (le e).2

theorem isPair_zeta (hU : S.HasSplitArtinAndInjectiveUnits) {i : Fin N} (hi : S.IsLink (ratio x i).centre) :
    IsPair (fibre x g) (ratio x i S.zeta) (ratio x i S.zeta') := by
  have := h.up.stalk.cnl
  have : PComplete p R := .of_mem _ (p_mem h.up.seed)
  refine ⟨hi.zeta_mem, hi.zeta'_mem, fun a b e => ?_⟩
  have H : ∀ η ∈ S.homs ℤ_[p], a * ratio x i (S.zetaMul η) + b * ratio x i (S.zetaMul (F.dε * η)) ∈ maximalIdeal R := fun η hη => by
    rw [apply_zetaMul (isFn_of_mem hη), apply_zetaMul (isFn_dε.mul (isFn_of_mem hη))]
    convert h.deriv hU hη hi.zeta_mem hi.zeta'_mem e using 3
    exact (moment_moment_taylor₂ S.zeta isFn_dε.continuous (isFn_of_mem hη).continuous _).symm
  obtain ⟨η, hη, η', hη', n⟩ := hi.exists_minor
  have h1 := H η hη
  have h2 := H η' hη'
  simp only [Ideal.mem_comap, ← residue_eq_zero_iff, map_add, map_sub, map_mul] at h1 h2 n ⊢
  constructor <;> apply mul_left_cancel₀ n
  · linear_combination residue R (ratio x i (S.zetaMul (F.dε * η'))) * h1 - residue R (ratio x i (S.zetaMul (F.dε * η))) * h2
  · linear_combination residue R (ratio x i (S.zetaMul η)) * h2 - residue R (ratio x i (S.zetaMul η')) * h1

theorem isPair (hU : S.HasSplitArtinAndInjectiveUnits) (hN : 0 < N) {μ c : Iwasawa R S.LevelClassGroup} (hc : IsUnit c)
    (e : μ - c * ∏ i, (ratio x i).taylor S.zeta ∈ (fibre x g).map (algebraMap R _)) :
    IsPair (fibre x g) (aug R _ μ) (S.int μ F.dε) ∧ ∃ η ∈ S.homs (ZMod p), IsUnit (S.der μ η) := by
  have := h.up.stalk.cnl
  have := Sheet.IsCoord.charP_residue (p_mem h.up.seed)
  obtain ⟨i, lt, hi, un⟩ := h.up.seed.seed (Fin.last N) hN
  obtain ⟨i, rfl⟩ := i.eq_castSucc_or_eq_last.resolve_right lt.ne
  replace hi : S.IsLink (ratio x i).centre := hi
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc] at e
  replace hc : IsUnit (c * ∏ j ∈ Finset.univ.erase i, (ratio x j).taylor S.zeta) := hc.mul <| IsUnit.prod_iff.2 fun j hj => by
    rw [Iwasawa.isUnit_iff (p := p), Pt.aug_taylor]
    by_contra n
    exact Finset.ne_of_mem_erase hj (Fin.castSucc_injective _ (un _ j.castSucc_lt_last n))
  generalize c * ∏ j ∈ Finset.univ.erase i, (ratio x j).taylor S.zeta = c at e hc
  replace hc := ((hc.map (aug R _)).map (residue R)).ne_zero
  have H : ∀ {f}, S.IsFn f → S.int μ f - S.int (c * (ratio x i).taylor S.zeta) f ∈ fibre x g := fun {f} hf => by
    have : PComplete p (R ⧸ fibre x g) := .of_isNilpotent ⟨1, by
      simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h.eis_le (Ideal.mem_map_of_mem x p_mem_eis))⟩
    rw [← Ideal.mk_ker (I := fibre x g), ← ker_mapCoeff (p := p) _ (IsNoetherian.noetherian _), RingHom.sub_mem_ker_iff] at e
    rw [← Ideal.Quotient.eq, map_int _ hf, map_int _ hf, e]
  have res : ∀ {a b : R}, a - b ∈ fibre x g → residue R a = residue R b := fun e => Ideal.Quotient.eq.2 (h.fibre_le e)
  have resp : ∀ {a b : R}, (p : R) ∣ a - b → residue R a = residue R b := fun e => Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ e (p_mem h.up.seed))
  have P := h.isPair_zeta hU hi
  have z := (residue_eq_zero_iff _).2 P.mem
  have z' := (residue_eq_zero_iff _).2 P.mem'
  constructor
  · have h1 := H isFn_one
    have h2 := H isFn_dε
    rw [int_one, int_one, map_mul, Pt.aug_taylor] at h1
    rw [int_dε_mul, Pt.aug_taylor, ← apply_zetaMul isFn_dε] at h2
    refine ⟨(residue_eq_zero_iff _).1 ?_, (residue_eq_zero_iff _).1 ?_, fun a b k => ?_⟩
    · rw [res h1, map_mul, z, mul_zero]
    · rw [res h2, map_add, map_mul, map_mul, z, z']; ring
    have := P.indep (a * aug R _ c + b * S.int c F.dε) (b * (aug R _ c + F.q * S.int c F.dε)) (by
      convert Ideal.sub_mem _ k (Ideal.mem_sup_left (Ideal.add_mem _ (Ideal.mul_mem_left _ a h1) (Ideal.mul_mem_left _ b h2))) using 1
      ring)
    have q : residue R F.q = 0 := by
      obtain ⟨n, h0, e⟩ := F.q_spec
      rw [map_natCast, e, Nat.cast_pow, CharP.cast_eq_zero, zero_pow h0.ne']
    simp only [← residue_eq_zero_iff, map_add, map_mul, q, zero_mul, add_zero, mul_eq_zero, hc, or_false] at this ⊢
    exact ⟨by simpa only [this.2, zero_mul, add_zero, mul_eq_zero, hc, or_false] using this.1, this.2⟩
  · obtain ⟨η, hη, n⟩ : ∃ η ∈ S.homs ℤ_[p], S.zetaMul η ∉ (ratio x i).centre := by
      by_contra! k
      exact hi.prime.one_notMem (hi.smooth 1 0 0 1 fun η hη => by simpa only [one_mul, zero_mul, add_zero] using k η hη).1
    have m : PadicInt.toZMod ∘ η ∈ S.homs (ZMod p) := ⟨fun a b => by simp [hη.1], fun a ha => by simp [hη.2 a ha]⟩
    refine ⟨_, m, (residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [show residue R (S.der μ _) = residue R (S.der _ _) from res (H (isFn_val m)), resp (der_mul _ _ m), Pt.aug_taylor, map_add, map_mul,
      map_mul, z, mul_zero, zero_add, resp (der_toZMod _ hη), ← apply_zetaMul (isFn_of_mem hη)]
    exact mul_ne_zero hc (mt (residue_eq_zero_iff _).1 n)

end Lower
end ArtinAllFields.Common
