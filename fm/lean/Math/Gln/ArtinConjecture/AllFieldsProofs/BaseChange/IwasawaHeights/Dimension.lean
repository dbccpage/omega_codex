import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ContributingFamilies
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Rank
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Unmixed
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.IwasawaPointHeight
open ArtinAllFields ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}

theorem additive_eq (φ : ℤ_[p] → ℤ_[p]) (h : ∀ x y, φ (x + y) = φ x + φ y) (hc : Continuous φ) (x : ℤ_[p]) :
    φ x = x * φ 1 := by
  have h0 : φ 0 = 0 := by simpa using h 0 0
  refine congrFun (PadicInt.denseRange_natCast.equalizer hc (continuous_id.mul continuous_const) (funext fun m => ?_)) x
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    simp only [Function.comp_apply, Pi.mul_apply, id_eq] at ih ⊢
    rw [Nat.cast_succ, h, ih, add_mul, one_mul]

theorem finrank_homs_eq {m : ℕ} (e : S.LevelClassGroup ≃ₜ* CommGroup.torsion S.LevelClassGroup × Multiplicative (Fin m → ℤ_[p])) :
    Module.finrank ℤ_[p] (S.homs ℤ_[p]) = m := by
  let b (i : Fin m) : S.LevelClassGroup := e.symm (1, Multiplicative.ofAdd (Pi.single i 1))
  let L := LinearMap.funLeft ℤ_[p] ℤ_[p] (fun i => S.out (b i)) ∘ₗ (S.homs ℤ_[p]).subtype
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun η h => by
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 η.2
    have hc : Continuous f := IsFiniteZpModule.continuous f
    have hb : ∀ i, (f (b i)).toAdd = 0 := fun i => by
      have := (hf _).symm.trans (congrFun h i)
      rwa [Lev.toCl_out] at this
    have ht : ∀ t : CommGroup.torsion S.LevelClassGroup, f t = 1 := fun t => by
      obtain ⟨k, hk, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 t.2
      have := congrArg (fun c => (f c).toAdd) e'
      simp only [map_pow, map_one, toAdd_pow, toAdd_one, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, hk.ne', false_or] at this
      exact Multiplicative.toAdd.injective (this.trans toAdd_one.symm)
    let φ : (Fin m → ℤ_[p]) → ℤ_[p] := fun a => (f (e.symm (1, Multiplicative.ofAdd a))).toAdd
    have φadd : ∀ a a', φ (a + a') = φ a + φ a' := fun a a' => by
      simp only [φ]
      rw [← toAdd_mul, ← map_mul, ← map_mul, Prod.mk_mul_mk, one_mul, ← ofAdd_add]
    have φc : Continuous φ := continuous_toAdd.comp (hc.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_ofAdd)))
    have φ0 : ∀ a, φ a = 0 := fun a => by
      have hs := map_sum (AddMonoidHom.mk' φ φadd) (fun i => Pi.single i (a i)) Finset.univ
      rw [Finset.univ_sum_single] at hs
      refine hs.trans (Finset.sum_eq_zero fun i _ => ?_)
      show φ _ = 0
      rw [additive_eq (fun x => φ (Pi.single i x)) (fun x y => by rw [Pi.single_add, φadd])
        (φc.comp (show Continuous fun x : ℤ_[p] => (Pi.single i x : Fin m → ℤ_[p]) from continuous_const.update i continuous_id)) (a i)]
      exact mul_eq_zero_of_right _ (hb i)
    refine Subtype.ext (funext fun g => (hf g).trans ?_)
    obtain ⟨⟨t, a⟩, hta⟩ : ∃ x, e.symm x = S.toCl g := ⟨_, e.symm_apply_apply _⟩
    have e1 : f (e.symm (t, 1)) = 1 := by
      have fin : IsOfFinOrder (e.symm (t, 1)) := by
        obtain ⟨k, hk, e'⟩ := isOfFinOrder_iff_pow_eq_one.1 t.2
        refine isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, ?_⟩
        rw [← map_pow, Prod.pow_mk, show t ^ k = 1 from Subtype.ext (by simpa using e'), one_pow, Prod.mk_one_one, map_one]
      exact ht ⟨_, fin⟩
    rw [← hta, show (t, a) = (t, (1 : Multiplicative (Fin m → ℤ_[p]))) * (1, a) by simp, map_mul, map_mul, e1, one_mul]
    exact φ0 a.toAdd
  have surj : Function.Surjective L := fun x => by
    let f : S.LevelClassGroup →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun c => Multiplicative.ofAdd (∑ i, x i * (e c).2.toAdd i)) fun c c' => by
      simp only [map_mul, Prod.snd_mul, toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofAdd_add]
    refine ⟨⟨fun g => (f (S.toCl g)).toAdd, S.mem_homs_iff.2 ⟨f, fun _ => rfl⟩⟩, funext fun j => ?_⟩
    show (f (S.toCl (S.out (b j)))).toAdd = x j
    rw [Lev.toCl_out]
    simp [f, b, Pi.single_apply]
  rw [(LinearEquiv.ofBijective L ⟨inj, surj⟩).finrank_eq, Module.finrank_fin_fun]

theorem isCohenMacaulay_of_isCoef (O : Type) [CommRing O] [IsCoef p O] : IsCM O := by
  have := isDiscreteValuationRing_of_isCoef O
  refine IsCM.of_regular (l := [(p : O)]) ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 ?_, ?_⟩ ?_
  · exact IsSMulRegular.of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  · rw [Ideal.ofList_singleton, smul_eq_mul, Ideal.mul_top]
    exact fun h => (IsLocalRing.mem_maximalIdeal _).1 (PComplete.mem_maximalIdeal p O) (Ideal.span_singleton_eq_top.1 h.symm)
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one O]
    simp

theorem dim_eq (S : F.Lev) : ringKrullDim (Iwasawa O S.LevelClassGroup) = ((Module.finrank ℤ_[p] (S.homs ℤ_[p]) + 1 : ℕ) : ℕ∞) := by
  have := isDiscreteValuationRing_of_isCoef O
  obtain ⟨m, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) S.LevelClassGroup
  rw [finrank_homs_eq e, (ArtinSoluble.R.Divides.unmixed_iwasawa O e).2,
    IsDiscreteValuationRing.ringKrullDim_eq_one O]
  push_cast
  exact add_comm _ _

theorem height_add (S : F.Lev) {I : Ideal (Iwasawa O S.LevelClassGroup)} (hI : I ≠ ⊤) : ∃ a b : ℕ, I.height = a ∧
    ringKrullDim (Iwasawa O S.LevelClassGroup ⧸ I) = (b : ℕ∞) ∧ a + b = Module.finrank ℤ_[p] (S.homs ℤ_[p]) + 1 := by
  have := isCohenMacaulay_of_isCoef (p := p) O
  have h := IsCM.height_add_dim hI
  rw [dim_eq S] at h
  have : Nontrivial (Iwasawa O S.LevelClassGroup ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1
    ((WithBot.bot_lt_coe _).trans_le (ringKrullDim_nonneg_of_nontrivial (R := Iwasawa O S.LevelClassGroup ⧸ I))).ne'
  rw [← hb, ← WithBot.coe_add, WithBot.coe_inj] at h
  rw [← hb]
  obtain ⟨ha, hb'⟩ : I.height ≠ ⊤ ∧ b ≠ ⊤ := by
    constructor <;> rintro k <;> simp only [k, top_add, add_top] at h <;> exact ENat.natCast_ne_top _ h.symm
  lift I.height to ℕ using ha with a ha'
  lift b to ℕ using hb'
  exact ⟨a, b, rfl, rfl, by exact_mod_cast h⟩

theorem lower_surjective (l : U ≤ T) : Function.Surjective (Lev.lower l) := fun c =>
  ⟨T.toCl (U.out c), by rw [Lev.Sd.lower_toCl, Lev.toCl_out]⟩

theorem height_raise_add (l : U ≤ T) (𝔴 : Ideal (Iwasawa O U.LevelClassGroup)) [𝔴.IsPrime] : ∃ a b c : ℕ,
    (EisensteinLadder.LinkLocus.raise 𝔴 l).height = a ∧ 𝔴.height = b ∧ ringKrullDim (Iwasawa O U.LevelClassGroup ⧸ 𝔴) = (c : ℕ∞) ∧
      a + c = Module.finrank ℤ_[p] (T.homs ℤ_[p]) + 1 ∧ b + c = Module.finrank ℤ_[p] (U.homs ℤ_[p]) + 1 := by
  have prime : (EisensteinLadder.LinkLocus.raise 𝔴 l).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨b, c, hb, hc, e1⟩ := height_add U (I := 𝔴) Ideal.IsPrime.ne_top'
  obtain ⟨a, c', ha, hc', e2⟩ := height_add T prime.ne_top
  have : ringKrullDim (Iwasawa O T.LevelClassGroup ⧸ EisensteinLadder.LinkLocus.raise 𝔴 l) = ringKrullDim (Iwasawa O U.LevelClassGroup ⧸ 𝔴) :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap (I := EisensteinLadder.LinkLocus.raise 𝔴 l) 𝔴 (push O (Lev.lower l)).toRingHom le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (push_surjective (A := O) (lower_surjective l))⟩)
  rw [hc, hc', WithBot.coe_inj, Nat.cast_inj] at this
  exact ⟨a, b, c, ha, hb, hc, this ▸ e2, e1⟩

theorem deep_filter (hS : S.IsDeep) :
    (S.primes.filter fun v => v.place.IsDeep F.G).card = Gal.tamePrimeCount S.primes := by
  refine congrArg Finset.card (Finset.filter_congr fun v hv => ⟨fun h => h.1.not_mem_pPlaces, fun h => ?_⟩)
  exact (hS _ (S.mem_primes.1 hv)).resolve_left h

theorem full_right (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) (hf : S.Full) : U.Full := by
  refine ⟨hf.witness, hf.witnessBar, fun η hη h => h1 η (Lev.homs_mono _ le_sup_right hη) fun v hv hd g hg => ?_⟩
  obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 hv
  rcases (Lev.mem_primes _).1 h2 with k | k
  · exact absurd ((S.mem_primes).2 k) h3
  · exact h _ k hd g hg

theorem height_raise (hS : S.IsDeep) (hU : U.IsDeep) (hd : ∀ w ∈ S, w ∈ U → w ∈ pPlaces p)
    (h1 : Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes) (hf : S.Full) (𝔴 : Ideal (Iwasawa O U.LevelClassGroup)) [𝔴.IsPrime] :
    (EisensteinLadder.LinkLocus.raise 𝔴 (le_sup_right : U ≤ S ⊔ U)).height = 𝔴.height + Gal.tamePrimeCount S.primes := by
  have hT : (S ⊔ U).IsDeep := fun w h => h.elim (hS w) (hU w)
  have fT : (S ⊔ U).Full := full_mono hf (Lev.IsDeep.deepLE hT le_sup_left)
  have key : ((S ⊔ U).primes.filter fun v => v.place.IsDeep F.G).card =
      (U.primes.filter fun v => v.place.IsDeep F.G).card + Gal.tamePrimeCount S.primes := by
    rw [← deep_filter hS, ← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Lev.mem_primes]
      exact ⟨fun ⟨h, d⟩ => h.elim (fun h => .inr ⟨h, d⟩) (fun h => .inl ⟨h, d⟩),
        fun h => h.elim (fun h => ⟨.inr h.1, h.2⟩) (fun h => ⟨.inl h.1, h.2⟩)⟩
    · refine Finset.disjoint_left.2 fun v h h' => ?_
      simp only [Finset.mem_filter, Lev.mem_primes] at h h'
      exact h.2.1.not_mem_pPlaces (hd _ h'.1 h.1)
  obtain ⟨a, b, c, ha, hb, -, e1, e2⟩ := height_raise_add (T := S ⊔ U) le_sup_right 𝔴
  rw [finrank_homs fT, key] at e1
  rw [finrank_homs (full_right h1 hf)] at e2
  rw [ha, hb, ← Nat.cast_add, Nat.cast_inj]
  omega

theorem dim_le_one {𝔩 : Ideal (Iwasawa O U.LevelClassGroup)} [𝔩.IsPrime] (hp : (p : Iwasawa O U.LevelClassGroup) ∈ 𝔩)
    (h : ∀ g : F.G, F.ε g = 1 → of O (U.toCl g) - 1 ∈ 𝔩) : ringKrullDim (Iwasawa O U.LevelClassGroup ⧸ 𝔩) ≤ 1 := by
  obtain ⟨c, hc, surj, -, ker, -⟩ := F.exists_cyc
  obtain ⟨cadd, ccont, -⟩ := U.mem_homs_padic.1 (hc U)
  obtain ⟨g₀, hg₀⟩ := surj 1
  let x : Iwasawa O U.LevelClassGroup := of O (U.toCl g₀) - 1
  let s : Set U.LevelClassGroup := U.toCl '' {g | F.ε g = 1} ∪ {U.toCl g₀}
  let G₀ : Subgroup U.LevelClassGroup := (Subgroup.closure s).topologicalClosure
  have hs : s ⊆ G₀ := Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)
  let K : Subgroup F.G := G₀.comap U.toCl.toMonoidHom
  have Kc : IsClosed (K : Set F.G) := (Subgroup.isClosed_topologicalClosure _).preimage U.toCl.continuous
  have : CompactSpace F.G := inferInstance
  have top : ∀ g : F.G, U.toCl g ∈ G₀ := fun g => by
    have im : IsClosed (c '' (K : Set F.G)) := (Kc.isCompact.image ccont).isClosed
    have nat : ∀ k : ℕ, (k : ℤ_[p]) ∈ c '' (K : Set F.G) := fun k => by
      refine ⟨g₀ ^ k, pow_mem (hs (.inr rfl) : g₀ ∈ K) k, ?_⟩
      induction k with
      | zero => simpa using cadd 1 1
      | succ k ih => rw [pow_succ, cadd, ih, hg₀, Nat.cast_succ]
    obtain ⟨u, hu, e⟩ := closure_minimal (Set.range_subset_iff.2 nat) im (PadicInt.denseRange_natCast (c g))
    have : c (u⁻¹ * g) = 0 := by
      have a := cadd u (u⁻¹ * g)
      rw [mul_inv_cancel_left, e] at a
      exact left_eq_add.1 a
    have : u⁻¹ * g ∈ K := hs (.inl ⟨_, (ker _).1 this, rfl⟩)
    have := mul_mem (show u ∈ K from hu) this
    rwa [mul_inv_cancel_left] at this
  have univ : (G₀ : Set U.LevelClassGroup) = Set.univ := Set.eq_univ_of_forall fun y => by
    rw [← U.toCl_out y]; exact top _
  have le : maximalIdeal (Iwasawa O U.LevelClassGroup) ≤ 𝔩 ⊔ Ideal.span {x} := by
    rw [Iwasawa.maximalIdeal_eq, adicIdeal]
    refine sup_le ?_ ?_
    · rw [IsCoef.maximalIdeal_eq (O := O), Ideal.map_span, Set.image_singleton, map_natCast,
        Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_sup_left hp
    · rw [← univ, augIdeal_topologicalClosure]
      refine augIdeal_le.2 ?_
      rintro _ (⟨g, hg, rfl⟩ | rfl)
      · exact Ideal.mem_sup_left (h g hg)
      · exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)
  have : Nontrivial (Iwasawa O U.LevelClassGroup ⧸ 𝔩) := Ideal.Quotient.nontrivial_iff.2 Ideal.IsPrime.ne_top'
  have : IsLocalRing (Iwasawa O U.LevelClassGroup ⧸ 𝔩) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hm : maximalIdeal (Iwasawa O U.LevelClassGroup ⧸ 𝔩) = Ideal.span {Ideal.Quotient.mk 𝔩 x} := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    refine le_antisymm ((Ideal.map_mono le).trans_eq ?_) ?_
    · rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]
    · rw [Ideal.span_singleton_le_iff_mem]
      refine Ideal.mem_map_of_mem _ ?_
      rw [Iwasawa.maximalIdeal_eq]
      exact of_sub_one_mem_adicIdeal _ _
  refine (ringKrullDim_le_spanFinrank_maximalIdeal (R := Iwasawa O U.LevelClassGroup ⧸ 𝔩)).trans ?_
  rw [hm]
  exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)).trans (Set.ncard_singleton _).le

theorem isPlain_of_height {A : Set (Place p)} (hF : F.IsBase (n + 1) A) (hS : S.IsDeep) (hf : S.Full) (l : U ≤ S)
    {𝔩 : Ideal (Iwasawa O U.LevelClassGroup)} [𝔩.IsPrime] (hp : (p : Iwasawa O U.LevelClassGroup) ∈ 𝔩)
    (h : (EisensteinLadder.LinkLocus.raise 𝔩 l).height ≤ 3 + Gal.tamePrimeCount S.primes) : IsPlain U (EisensteinLadder.LinkLocus.zp 𝔩) := by
  refine ⟨Ideal.IsPrime.comap _, by simpa [EisensteinLadder.LinkLocus.zp] using hp, ?_⟩
  by_contra! z
  have := dim_le_one hp fun g hg => by simpa [EisensteinLadder.LinkLocus.zp] using z g hg
  obtain ⟨a, b, c, ha, -, hc, e1, -⟩ := height_raise_add l 𝔩
  rw [hc, ← WithBot.coe_one, WithBot.coe_le_coe, Nat.cast_le_one] at this
  rw [finrank_homs hf, deep_filter hS] at e1
  rw [ha] at h
  have h' : a ≤ 3 + Gal.tamePrimeCount S.primes := by exact_mod_cast h
  have hv := E.v_mem
  have h100 := (Nat.le_mul_of_pos_right 100 (pow_pos n.succ_pos 4)).trans (hF.deg_ge _ hv)
  have := hF.deg_le _ hv
  omega

end ArtinAllFieldsProofs.IwasawaPointHeight
