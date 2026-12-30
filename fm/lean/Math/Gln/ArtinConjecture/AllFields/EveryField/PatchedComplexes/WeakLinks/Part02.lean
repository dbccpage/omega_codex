import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.WeakLinks.Part01
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
section
namespace ArtinAllFields.Common
open IsLocalRing ArtinSoluble CA Iwasawa Function Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {O A R Γ : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
variable [IsLocalRing A] [IsLocalRing R]
theorem prime_mem_maximalIdeal_of_weakSeed {x : Pt O (S.Tor N) R} (h : S.IsWeakSeedPoint x.centre) : (p : R) ∈ maximalIdeal R := by
  rw [← map_natCast x]; exact h.eis_le p_mem_eis

theorem map_IU_le_maximalIdeal_of_isWeakSeedPoint {x : Pt O (S.Tor N) R} (h : S.IsWeakSeedPoint x.centre) (i) : (S.GlobalCharacterIdeal O i).map x ≤ maximalIdeal R :=
  Ideal.map_le_of_le_comap ((IU_le_eis_ideal i).trans h.eis_le)

theorem torsion_map_le_maximalIdeal_of_weakSeed {x : Pt O (S.Tor N) R} (h : S.IsWeakSeedPoint x.centre) : (tors O _).map x ≤ maximalIdeal R := by
  have := Sheet.IsCoord.charP_residue (prime_mem_maximalIdeal_of_weakSeed h)
  rw [tors, x.map_augIdeal, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨n, hn⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ha
  refine (residue_eq_zero_iff _).1 (eq_zero_of_pow_eq_zero (n := p ^ n) ?_)
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, hn]
  simp

structure WeakLowering (x : Pt O (S.Tor (N + 1)) R) (y : Pt O (S.Tor N) A) (g : A →+* R) : Prop where
  up : S.IsWeakStalkPoint x
  down : S.IsWeakStalkPoint y
  isLocalHom : IsLocalHom g
  surj : Surjective ((residue R).comp g)
  eq : x.pull (S.trunc N) = y.map g

variable {x : Pt O (S.Tor (N + 1)) R} {y : Pt O (S.Tor N) A} {g : A →+* R}
theorem exists_weakLowering (h : S.IsWeakStalkPoint x) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (y : Pt O (S.Tor N) A) (g : A →+* R), WeakLowering x y g := by
  have := FFinite.of_completeNoetherianLocal p O
  have := Sheet.IsCoord.charP_residue (prime_mem_maximalIdeal_of_weakSeed h.seed)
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

namespace WeakLowering
variable (h : WeakLowering x y g)
include h
theorem chr (a) : g (y.chr a) = x.chr (S.trunc N a) := by rw [← Pt.chr_pull, h.eq]; rfl

theorem fibre_le : fibre x g ≤ maximalIdeal R :=
  sup_le (sup_le (map_IU_le_maximalIdeal_of_isWeakSeedPoint h.up.seed _) (torsion_map_le_maximalIdeal_of_weakSeed h.up.seed)) (((local_hom_TFAE g).out 1 3).1 h.isLocalHom)

theorem eis_le : (S.eis O _).map x ≤ fibre x g := by
  rw [eis_succ, Ideal.map_sup]
  refine sup_le (le_sup_of_le_right (Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun a ha => ?_))) (le_sup_of_le_left le_sup_left)
  change x.pull (S.trunc N) a ∈ (maximalIdeal A).map g
  rw [h.eq]
  exact Ideal.mem_map_of_mem g (h.down.seed.eis_le ha)

theorem smooth (hU : S.HasSplitArtinAndInjectiveUnits) : ∃ V, Smooth g V ∧ V ⊔ ((tors O _).map y).map g = (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ (tors O _).map x := by
  have := Sheet.IsCoord.charP_residue (prime_mem_maximalIdeal_of_weakSeed h.up.seed)
  have := h.up.closed
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have : PComplete p A := .of_mem _ (prime_mem_maximalIdeal_of_weakSeed h.down.seed)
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
  have : PComplete p R := .of_mem _ (prime_mem_maximalIdeal_of_weakSeed h.up.seed)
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
    refine sup_le (sup_le (sup_le (aug _ (map_IU_le_maximalIdeal_of_isWeakSeedPoint h.up.seed _) ?_) (aug _ (torsion_map_le_maximalIdeal_of_weakSeed h.up.seed) fun t ht => (f.isOfFinOrder ht).eq_one')) ?_) ?_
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

theorem isPair_zeta (hU : S.HasSplitArtinAndInjectiveUnits) {i : Fin N} (hi : S.IsWeakLink (ratio x i).centre) :
    IsPair (fibre x g) (ratio x i S.zeta) (ratio x i S.zeta') := by
  have := h.up.stalk.cnl
  have : PComplete p R := .of_mem _ (prime_mem_maximalIdeal_of_weakSeed h.up.seed)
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
  have := Sheet.IsCoord.charP_residue (prime_mem_maximalIdeal_of_weakSeed h.up.seed)
  obtain ⟨i, lt, hi, un⟩ := h.up.seed.seed (Fin.last N) hN
  obtain ⟨i, rfl⟩ := i.eq_castSucc_or_eq_last.resolve_right lt.ne
  replace hi : S.IsWeakLink (ratio x i).centre := hi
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
  have resp : ∀ {a b : R}, (p : R) ∣ a - b → residue R a = residue R b := fun e => Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ e (prime_mem_maximalIdeal_of_weakSeed h.up.seed))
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
      exact hi.prime.one_notMem (hi.smooth 1 0 fun η hη => by simpa only [one_mul, zero_mul, add_zero] using k η hη).1
    have m : PadicInt.toZMod ∘ η ∈ S.homs (ZMod p) := ⟨fun a b => by simp [hη.1], fun a ha => by simp [hη.2 a ha]⟩
    refine ⟨_, m, (residue_ne_zero_iff_isUnit _).1 ?_⟩
    rw [show residue R (S.der μ _) = residue R (S.der _ _) from res (H (isFn_val m)), resp (der_mul _ _ m), Pt.aug_taylor, map_add, map_mul,
      map_mul, z, mul_zero, zero_add, resp (der_toZMod _ hη), ← apply_zetaMul (isFn_of_mem hη)]
    exact mul_ne_zero hc (mt (residue_eq_zero_iff _).1 n)

end WeakLowering
end ArtinAllFields.Common
end

section
namespace ArtinAllFields
open AdicCompletionLimits
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O B R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing B] [CommRing R] [CommRing R'] [IsLocalRing B] [IsLocalRing R] [IsLocalRing R']
namespace AdicCompletionLimits
variable {x : Pt O (S.Tor N) R}
theorem near_of_nilpotentAtWeakSeed (h : S.NilpotentAtWeakSeed x) : S.NearWeakSeed x := .of_nilpotent h.seed h.nil.choose_spec

theorem nilpotentAtWeakSeed_of_isArtinian [IsArtinianRing R] (h : S.IsWeakSeedPoint x.centre) : S.NilpotentAtWeakSeed x := by
  obtain ⟨k, e⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  exact ⟨h, k, (Ideal.pow_right_mono h.eis_le k).trans ((Ideal.le_comap_pow _ _).trans (Ideal.comap_mono e.le))⟩

theorem nil_weakMap [IsArtinianRing R'] (h : S.IsWeakSeedPoint x.centre) (q : R →+* R') [IsLocalHom q] : S.NilpotentAtWeakSeed (x.map q) := nilpotentAtWeakSeed_of_isArtinian (by rwa [Pt.centre_map])

omit [IsLocalRing R] in
theorem exists_eisenstein_pow_le_ker {g : R →+* R'} (h : S.NilpotentAtWeakSeed (x.map g)) : ∃ k : ℕ, (S.eis O N).map x ^ k ≤ RingHom.ker g :=
  h.nil.imp fun k hk => by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 hk

theorem exists_nilpotentAtWeakSeed [IsNoetherianRing R] (h : S.IsWeakSeedPoint x.centre) (k : ℕ) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (q : R →+* C),
      Function.Surjective q ∧ RingHom.ker q ≤ (S.eis O N).map x ^ k ∧ S.NilpotentAtWeakSeed (x.map q) := by
  obtain ⟨C, _, l, n, q, _, su, e⟩ := exists_quot ((Ideal.pow_le_self k.succ_ne_zero).trans (Ideal.map_le_iff_le_comap.2 h.eis_le))
  refine ⟨C, _, l, n, q, su, e.le.trans (Ideal.pow_le_pow_right k.le_succ), by rwa [Pt.centre_map], k + 1, ?_⟩
  rw [← Ideal.map_pow] at e
  exact fun a ha => e.ge (Ideal.mem_map_of_mem x ha)

end AdicCompletionLimits
namespace Ends.WeakAtLevel
variable [IsNoetherianRing R] [IsNoetherianRing R'] {D : Ends E O} (h : D.WeakAtLevel S N) (e : ℕ → Bool) {x : Pt O (S.Tor N) R}
theorem _root_.ArtinAllFields.AdicCompletionLimits.hat_eq_of_artinian_weakSeed (hx : S.IsWeakSeedPoint x.centre) {J : Ideal R}
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C), S.NilpotentAtWeakSeed (x.map q) → D.T e (x.map q) = J.map q) : D.weakLinkIdeal e x = J := by
  refine le_antisymm (fun b hb => ?_) (le_sInf ?_)
  · obtain rfl | ne := eq_or_ne J ⊤
    · trivial
    refine mem_of_forall (maximalIdeal_le_jacobson _) fun k => sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) J (Ideal.mem_sInf.1 hb ?_)
    set K := J ⊔ maximalIdeal R ^ k.succ
    have : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.2
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (sup_le (le_maximalIdeal ne) (Ideal.pow_le_self k.succ_ne_zero)))
    have su := Ideal.Quotient.mk_surjective (I := K)
    have l := IsLocalRing.of_surjective' _ su
    have := IsLocalHom.of_surjective _ su
    have a : IsArtinianRing (R ⧸ K) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨k + 1, by
      rw [← map_maximalIdeal_of_surjective _ su, ← Ideal.map_pow]
      exact Ideal.map_mk_eq_bot_of_le le_sup_right⟩
    exact ⟨a, l, nil_weakMap hx _, (H _ _ (nil_weakMap hx _)).trans (Ideal.map_mk_eq_bot_of_le le_sup_left)⟩
  · rintro K ⟨_, _, n, z⟩
    rwa [H _ _ n, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at z

include h
theorem hat_eq (hx : S.NilpotentAtWeakSeed x) : D.weakLinkIdeal e x = D.T e x := hat_eq_of_artinian_weakSeed e hx.seed fun _ _ _ _ q => h.T_map e x q hx

theorem ideal_eq_weakLinkIdeal_map_of_artinian (hx : S.NearWeakSeed x) : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C),
    S.NilpotentAtWeakSeed (x.map q) → D.T e (x.map q) = (D.weakLinkIdeal e x).map q := by
  have := hx.complete
  have ex (k : ℕ) : ∃ J : Ideal R, ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C),
      S.NilpotentAtWeakSeed (x.map q) → (S.eis O N).map x ^ k ≤ RingHom.ker q → D.T e (x.map q) = J.map q := by
    obtain ⟨B, _, _, _, r, su, le, nil⟩ := exists_nilpotentAtWeakSeed hx.seed k
    refine ⟨(D.T e (x.map r)).comap r, fun C _ _ _ q hq hk => ?_⟩
    obtain ⟨g, rfl⟩ := exists_factor su (le.trans hk)
    rw [← Ideal.map_map, Ideal.map_comap_of_surjective r su]
    exact h.T_map e (x.map r) g nil hq
  choose J hJ using ex
  obtain ⟨L, hL⟩ := exists_ideal ((S.eis O N).map x) J fun k m n hm hn => ideal_le_of_artinian_localHom fun C _ _ _ q _ z => by
    rw [Ideal.map_eq_bot_iff_le_ker, sup_le_iff] at z
    rw [← hJ m C q (nil_weakMap hx.seed q) ((Ideal.pow_le_pow_right hm).trans z.2),
      hJ n C q (nil_weakMap hx.seed q) ((Ideal.pow_le_pow_right hn).trans z.2), Ideal.map_eq_bot_iff_le_ker]
    exact z.1
  have H (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) (hq : S.NilpotentAtWeakSeed (x.map q)) : D.T e (x.map q) = L.map q := by
    obtain ⟨k, hk⟩ := exists_eisenstein_pow_le_ker hq
    simpa only [hJ k C q hq hk, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker q).2 hk, sup_bot_eq] using congrArg (Ideal.map q) (hL k).symm
  rwa [hat_eq_of_artinian_weakSeed e hx.seed H]

theorem hat_map (hx : S.NearWeakSeed x) {g : R →+* R'} (hg : S.NearWeakSeed (x.map g)) : D.weakLinkIdeal e (x.map g) = (D.weakLinkIdeal e x).map g :=
  hat_eq_of_artinian_weakSeed e hg.seed fun C _ _ _ q hq => (h.ideal_eq_weakLinkIdeal_map_of_artinian e hx C (q.comp g) hq).trans (Ideal.map_map _ _).symm

theorem on_iff (hx : S.NearWeakSeed x) {g : R →+* R'} (hg : S.NilpotentAtWeakSeed (x.map g)) : D.OnWeakSeed e (x.map g) ↔ D.weakLinkIdeal e x ≤ RingHom.ker g := by
  rw [← Ideal.map_eq_bot_iff_le_ker, ← h.hat_map e hx (near_of_nilpotentAtWeakSeed hg), h.hat_eq e hg]
  exact ⟨OnWeakSeed.eq_bot, OnWeakSeed.mk hg⟩

end Ends.WeakAtLevel
end ArtinAllFields
end
