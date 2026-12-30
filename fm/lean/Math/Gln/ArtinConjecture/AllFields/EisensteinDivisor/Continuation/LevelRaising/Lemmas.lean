import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Existence
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.LevelRaising.Katz
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev Sheet.LevelChange₄
open Sheet (rat mem_ratios map_pt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R R' : Type} [CommRing R] [CommRing R']

def dual (q : R →+* R') (D : Derivation ℤ R R) : R →+* DualNumber R' where
  toFun r := .inl (q r) + .inr (q (D r))
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by ext <;> simp
  map_mul' a b := by ext <;> simp [mul_comm]

@[simp] theorem dual_fst (q : R →+* R') (D r) : (dual q D r).fst = q r := add_zero _
@[simp] theorem dual_snd (q : R →+* R') (D r) : (dual q D r).snd = q (D r) := zero_add _

theorem derivation_delta_eq_neg_kummer_mul (σ : Spot Th S j) {q : σ.Λ →+* R} (hp : (p : R) = 0) (a i h g) (e : S.art h = S.toCl g) :
    q (σ.eis.der a (dl (σ.δ.map σ.π) i h)) = -if j.succ ≤ i then (S.kummerClass a g).val * q (dl (σ.δ.map σ.π) i h) else 0 := by
  have := map_dvd q (σ.der_eq a i h g e)
  rw [map_natCast, hp, zero_dvd_iff, map_add, apply_ite q, map_mul q, map_natCast, map_zero] at this
  exact eq_neg_of_add_eq_zero_left this

variable {σ : Spot Th S j} {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed} (U : e.Up e')

theorem dn_X : dn S ((σ'.δ.map e'.φ).map U.onX) = σ.δ.map e.φ := by
  rw [dn_map, dn_map, dn, ← U.δ_eq]; exact RingHom.ext fun _ => U.onX_toB _
theorem dn_Λ : dn S ((σ'.δ.map σ'.π).map U.onΛ) = σ.δ.map σ.π := by
  rw [dn_map, dn_map, dn, ← U.δ_eq]; exact RingHom.ext fun _ => U.onΛ_toB _
theorem onΛ_onto : Function.Surjective U.onΛ := σ.onto.forall.2 fun b => ⟨_, U.onΛ_toB b⟩

theorem map_u (i) (a : S.U₀) : U.onX (e'.φ (σ'.u i (U.unit a))) = e.φ (σ.u i a) := by
  have := dl_eq_dl_dn_mapH U.unrX (U.unit_new a) i
  rw [dn_X, (U.unit_compatible a).1] at this
  simp only [Spot.u, map_sub, map_one, sub_left_inj]; exact congrArg Units.val this

variable (W : Two Th S T)
include W

theorem onto : Function.Surjective U.onX ∧ e'.𝔪.map U.onX = e.𝔪 ∧ e'.𝔢 ≤ e.𝔢.comap U.onΛ := by
  have := U.isLocalHom
  have := isSheet_noetherian W.one W.hS e.sheet
  have := isSheet_noetherian W.one W.hT e'.sheet
  have sp {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) : (Ideal.span {(p : A)}).map g = Ideal.span {(p : B)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have su : Function.Surjective U.onX := by
    have := e'.sheet.on.1.1
    have le : (S.eis O _).map (σ.δ.map e.φ) ≤ ((T.eis O _).map (σ'.δ.map e'.φ)).map U.onX := by
      rw [← map_pt, ← dn_X U, eis, Ideal.map_sup, sp, Ideal.map_iSup]
      refine sup_le ((Ideal.span_singleton_le_iff_mem _).2 (p_mem_map _)) (iSup_le fun i => Sheet.map_globalCharacterIdeal_le_iff.2 fun a ha => ?_)
      obtain ⟨b, hb, -, h⟩ := exists_unit W.uS W.uT W.le U.unrX ha
      rw [← delta_apply₂, ← h]; exact Sheet.map_globalCharacterIdeal_le_iff.1 (Ideal.map_mono (IU_le_eis_ideal i)) b hb
    have m := Ideal.map_le_iff_le_comap.2 e'.sheet.on.1.2.eis_le
    generalize (T.eis O _).map (σ'.δ.map e'.φ) = I at *
    have : IsHausdorff (I.map U.onX) e.X := .of_le_jacobson _ _ ((maximalIdeal_le_jacobson _).trans' (Ideal.map_le_iff_le_comap.2 fun _ h => map_nonunit U.onX _ (m h)))
    refine surjective_of_mk_map_comp_surjective (I := I) U.onX (Ideal.Quotient.mk_surjective.forall.2 fun x => ?_)
    obtain ⟨a, ha, b, h⟩ := isSheet_dense W.one W.hS e.sheet x 1
    rw [pow_one] at h
    obtain ⟨c, hc⟩ := (isUnit_of_map_unit U.onX _ ((U.onX_toB a).symm ▸ not_not.1 ha)).dvd (a := e'.φ (U.toB b))
    replace hc := congrArg U.onX hc
    rw [map_mul, U.onX_toB, U.onX_toB] at hc
    rw [hc, ← mul_sub, Ideal.unit_mul_mem_iff_mem _ (not_not.1 ha)] at h
    exact ⟨c, (Ideal.Quotient.eq.2 (le h)).symm⟩
  refine ⟨su, ?_, fun x h => ?_⟩
  · have m {S : F.Lev} {σ : Spot Th S j} (e : σ.Seed) : e.𝔪 = Ideal.span {(p : e.X)} ⊔ RingHom.ker e.ρ := by
      rw [Spot.Seed.𝔪, ← sp e.ρ, Ideal.comap_map_of_surjective _ e.onto]; rfl
    rw [m, m, Ideal.map_sup, sp, ← (RingHom.ker e.ρ).map_id]
    refine congrArg _ (eq_of_forall_ge_iff fun K => ?_)
    rw [ker_ρ_le, ker_ρ_le, W.map_IU_le_iff_dn (on_map W.theory_upTo e'.sheet.on (e'.sheet.on.1.map_finite (.of_surjective _ su))) U.unrX (by rw [dn_X]; exact e.sheet.on.1), dn_X]
    rfl
  · have := Ideal.mem_map_of_mem U.onD (Ideal.mem_comap.1 h)
    rwa [sp, U.onD_ψ] at this

theorem low_Λ : Low Th S j ((σ'.δ.map σ'.π).map U.onΛ) ∧ tors O _ ≤ RingHom.ker ((σ'.δ.map σ'.π).map U.onΛ) := by
  have := IsLocalHom.of_surjective _ σ.onto
  have := IsLocalHom.of_surjective (U.onΛ.comp σ'.π) ((onΛ_onto U).comp σ'.onto)
  obtain ⟨a, b, c, -⟩ := (ker_le_iff σ' W.one (U.onΛ.comp σ'.π)).1 fun _ h => (congrArg U.onΛ h).trans (map_zero _)
  exact ⟨⟨a, by rw [dn_Λ]; exact ((ker_le_iff σ W.one σ.π).1 le_rfl).1.1, U.unrΛ, c⟩, b⟩

theorem der_up (a : S.U₀) (x : σ'.Λ) : (p : σ.Λ) ∣ U.onΛ (σ'.eis.der (U.unit a) x) - σ.eis.der a (U.onΛ x) := by
  refine Ideal.mem_span_singleton.1 (AdicCompletionLimits.mem_of_forall_artinian_map_eq_zero₂ fun C _ _ _ q _ z => ?_)
  have hp : (p : C) = 0 := (map_natCast q p).symm.trans (z (Ideal.mem_span_singleton_self _))
  have : IsLocalRing (DualNumber C) := .of_isUnit_or_isUnit_one_sub_self fun a => by
    simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self a.fst
  have : Module.Finite C (DualNumber C) := inferInstanceAs (Module.Finite C (C × C))
  have : IsArtinianRing (DualNumber C) := .of_finite C _
  have m {d : DualNumber C} (h : d.fst = 0) : d ∈ maximalIdeal _ := by simp [TrivSqZeroExt.isUnit_iff_isUnit_fst, h]
  have l (D) : IsLocalHom (dual q D) := ⟨fun a h => by simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst] using h⟩
  have low := (low_Λ U W).1
  obtain ⟨b, rfl⟩ := σ'.onto x
  suffices h : (dual (q.comp U.onΛ) (σ'.eis.der (U.unit a))).comp σ'.π = (dual q (σ.eis.der a)).comp (U.onΛ.comp σ'.π) by
    simpa [sub_eq_zero] using congrArg TrivSqZeroExt.snd (RingHom.congr_fun h b)
  refine hom_eq σ' (m hp) (chr_ext fun i h => Units.ext (TrivSqZeroExt.ext ((dual_fst ..).trans (dual_fst q _ _).symm) ?_)) fun b => m (by simp)
  refine (dual_snd _ _ (dl (σ'.δ.map σ'.π) i h : σ'.Λ)).trans (.trans ?_ (dual_snd q _ (dl ((σ'.δ.map σ'.π).map U.onΛ) i h)).symm)
  obtain ⟨g, hg⟩ : ∃ g, T.art h = T.toCl g := ⟨_, (T.toCl_out _).symm⟩
  rw [derivation_delta_eq_neg_kummer_mul σ' hp _ _ _ g hg]
  obtain ⟨c, rfl⟩ | hi := low_or j i
  · have r := W.low low
    have r' (D) := r.map W.PS (g := dual q D) (.of_complete (by rw [dn_map, Pt.centre_map]; exact r.low.1.2))
    have lt (c : Fin (j + 1)) : ¬ j.succ ≤ c.castLE (val_succ_le_add_two j) := Nat.not_le.2 c.2
    have k := (r' 0).unique W.PS W.theory_upTo W.le (.of_complete (by rw [Pt.centre_map]; exact low.on.1.2)) (r' (σ.eis.der a)).unr (r' _).roots (by
      rw [dn_map, dn_map, dn_head, dn_Λ]
      refine Pt.ext_of_sub_mem (maximalIdeal _) (m hp) (fun μ => m (by simp only [Pt.map_apply, TrivSqZeroExt.fst_sub, dual_fst, sub_self]))
        (chr_ext fun i h => Units.ext ?_)
      simp only [delta_apply₂, Pt.coe_chr_map]
      rw [← delta_apply₂, dl_pull_eq_castLE (val_succ_le_add_two j)]
      exact TrivSqZeroExt.ext (by rw [dual_fst, dual_fst]) (by rw [dual_snd, dual_snd, derivation_delta_eq_neg_kummer_mul σ hp _ _ _ _ (S.toCl_out _).symm, if_neg (lt i)]; simp))
    replace k := congrArg TrivSqZeroExt.snd (RingHom.congr_fun k (of O (T.emb c h)))
    rw [Pt.map_apply, Pt.map_apply, dual_snd, dual_snd, ← Pt.coe_chr, ← delta_apply₂, dl_pull_eq_castLE (val_succ_le_add_two j)] at k
    rw [k, if_neg (lt c)]; simp
  · have k := dl_eq_dl_up_dn W.uS W.le low.unr (low.glob i hi) h
    rw [dn_Λ, delta_up, hg, Sd.lower_toCl] at k
    rw [k, derivation_delta_eq_neg_kummer_mul σ hp _ _ _ g (W.uS.artin_section _), ← k, (U.unit_compatible a).2]; rfl

theorem good_of_span (dv : U.onΛ σ'.eis.L ∣ σ.eis.L)
    (s : Ideal.span {U.onΛ σ'.eis.L, U.onΛ σ'.eis.L'} = Ideal.span {σ.eis.L, σ.eis.L'}) {𝔤 : Ideal σ.Λ} (h : σ.eis.Good 𝔤) :
    σ'.eis.Good (𝔤.comap U.onΛ) ∧ ∀ a, σ.eis.dL a ∉ 𝔤 → U.onΛ (σ'.eis.dL (U.unit a)) ∉ 𝔤 := by
  obtain ⟨pr, le, a, b, ind⟩ := h
  rw [Eis.J, Ideal.span_insert, ← s, sup_le_iff, Sh.pair_le, Ideal.span_singleton_le_iff_mem, σ.p_eq] at le
  have d (a x) := (Ideal.Quotient.eq.2 (Ideal.mem_of_dvd _ (der_up U W a x) le.1)).symm
  have lin {x} (m : x ∈ Ideal.span {U.onΛ σ'.eis.L, U.onΛ σ'.eis.L'}) : ∃ α β, ∀ a, Ideal.Quotient.mk 𝔤 (σ.eis.der a x) =
      α * Ideal.Quotient.mk 𝔤 (U.onΛ (σ'.eis.der (U.unit a) σ'.eis.L)) + β * Ideal.Quotient.mk 𝔤 (U.onΛ (σ'.eis.der (U.unit a) σ'.eis.L')) := by
    obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.1 m
    exact ⟨α, β, fun a => by simp [d, Ideal.Quotient.eq_zero_iff_mem.2 le.2.1, Ideal.Quotient.eq_zero_iff_mem.2 le.2.2]⟩
  obtain ⟨γ, δ, h2⟩ := lin (Sh.pair_le.1 s.ge).2
  obtain ⟨α, hα⟩ := dv
  have h1 (a) : Ideal.Quotient.mk 𝔤 (σ.eis.der a σ.eis.L) = α * Ideal.Quotient.mk 𝔤 (U.onΛ (σ'.eis.der (U.unit a) σ'.eis.L)) := by
    rw [hα]; simp [d, Ideal.Quotient.eq_zero_iff_mem.2 le.2.1]
  refine ⟨⟨inferInstance, ?_, U.unit a, U.unit b, fun m => ind ?_⟩, fun a => mt fun m => ?_⟩
  · rwa [Eis.J, Ideal.span_insert, sup_le_iff, Sh.pair_le, Ideal.span_singleton_le_iff_mem, σ'.p_eq, Ideal.mem_comap, map_natCast]
  · rw [Ideal.mem_comap] at m
    simp only [← Ideal.Quotient.eq_zero_iff_mem, Eis.dL, map_sub, map_mul, h1, h2] at m ⊢
    linear_combination α * δ * m
  · rw [← Ideal.Quotient.eq_zero_iff_mem, Eis.dL] at m ⊢
    rw [h1, m, mul_zero]

theorem span_L : U.onΛ σ'.eis.L ∣ σ.eis.L ∧ Ideal.span {U.onΛ σ'.eis.L, U.onΛ σ'.eis.L'} = Ideal.span {σ.eis.L, σ.eis.L'} := by
  have := IsLocalHom.of_surjective _ σ.onto
  have := IsLocalHom.of_surjective _ σ'.onto
  have := IsLocalHom.of_surjective _ (onΛ_onto U)
  obtain ⟨low, tor⟩ := low_Λ U W
  have := (near_low σ).pComplete
  have := (near_low σ').pComplete
  have := low.near.pComplete
  have le : j.1 + 1 + 1 ≤ n + 2 := by omega
  have h := W.span_L σ'.deep σ.katz σ'.katz (Sh.head_trunc _) (by rw [dn_head, dn_head, Sh.head_trunc]) low.on (W.low low)
    (by rw [dn_head, dn_Λ, Pt.map_pull, Pt.centre_map]) (by rw [Pt.map_pull, Pt.centre_map, Pt.map_pull, Pt.centre_map]) (unr_head le low.unr)
    (by rw [← Ideal.map_eq_bot_iff_le_ker, Sh.map_IU_pull_eq_castLE _ le, Ideal.map_eq_bot_iff_le_ker]; exact low.glob _ le_rfl) (BaseChange₃.UniversalTwistPairs.tors_pull tor _)
    (by rw [dn_head, dn_Λ]; exact ((separatesCharacters_of_injective_frob σ U.sep).map _).head le)
  rw [dn_head, dn_Λ, Pt.map_map, Sh.L_head _ (g := U.onΛ.comp σ'.π) (near_low σ') low.on.1 le_rfl,
    Sh.L_head _ (g := σ.π) (near_low σ) (dn_Λ U ▸ low.near) le_rfl, aug_mapCoeff, aug_mapCoeff, ← map_int _ isFn_dε, ← map_int _ isFn_dε] at h
  rw [σ.L_eq, σ.L'_eq, σ'.L_eq, σ'.L'_eq]; exact h

end ArtinAllFields.EisensteinContinuation₃.LevelRaising₂
