import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.GeneralLemmas.GoingDown
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {N : ℕ}
  {𝔰 : Ideal (S.𝔸 O N)}

theorem prodEquiv_push_inr {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]
    [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]
    (x : Iwasawa A H) : prodEquiv A G H (push A (ContinuousMonoidHom.inr G H) x) = mapCoeff H (algebraMap A (Iwasawa A G)) x := by
  refine DFunLike.congr_fun (ringHom_ext' (F := (prodEquiv A G H).toAlgHom.toRingHom.comp (push A (ContinuousMonoidHom.inr G H)).toRingHom)
    (F' := mapCoeff H (algebraMap A (Iwasawa A G))) (maximalIdeal (Iwasawa (Iwasawa A G) H)) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) (fun g => ?_)) x
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, push_of, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, prodEquiv_of]
    rw [maximalIdeal_eq, mem_adicIdeal]; simp
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes, mapCoeff_algebraMap, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, AlgEquiv.commutes]
    rfl
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe, push_of, AlgEquiv.toAlgHom_eq_coe, AlgHom.coe_coe, prodEquiv_of, mapCoeff_of]
    simp

theorem general_link (hS : S.HasSplitArtinAndInjectiveUnits) (h : Minimal S.IsSeedPt 𝔰) {i j : Fin N} (lt : i < j) (hz : S.zeta ∈ S.ratios 𝔰 i j) :
    Minimal S.IsLink (S.ratios 𝔰 i j) := by
  classical
  have seed := h.prop.seed
  have link : ∀ k l : Fin N, k < l → S.zeta ∈ S.ratios 𝔰 k l → S.IsLink (S.ratios 𝔰 k l) := fun k l kl kz => by
    obtain ⟨a, -, la, ua⟩ := seed l (Nat.zero_lt_of_lt kl)
    rwa [ua k kl kz]
  have uniq : ∀ k k' l : Fin N, k < l → k' < l → S.zeta ∈ S.ratios 𝔰 k l → S.zeta ∈ S.ratios 𝔰 k' l → k = k' := fun k k' l kl kl' kz kz' => by
    obtain ⟨a, -, la, ua⟩ := seed l (Nat.zero_lt_of_lt kl)
    exact (ua k kl kz).trans (ua k' kl' kz').symm
  refine ⟨link i j lt hz, fun 𝔮 h𝔮 le𝔮 => ?_⟩
  let E' : Fin N → Fin N → Prop := fun a b => a < b ∧ S.zeta ∈ S.ratios 𝔰 a b
  let D : Finset (Fin N) := Finset.univ.filter (Relation.ReflTransGen E' j)
  have memD : ∀ l, l ∈ D ↔ Relation.ReflTransGen E' j l := fun l => by simp [D]
  have Dge : ∀ l ∈ D, j ≤ l := fun l hl => by
    induction (memD l).1 hl with
    | refl => exact le_rfl
    | tail _ e ih => exact (ih ((memD _).2 (by assumption))).trans e.1.le
  have iD : i ∉ D := fun hi => (Dge i hi).not_gt lt
  have Diff : ∀ k l, E' k l → (k, l) ≠ (i, j) → (k ∈ D ↔ l ∈ D) := fun k l e ne => by
    refine ⟨fun hk => (memD l).2 (((memD k).1 hk).tail e), fun hl => ?_⟩
    rcases Relation.ReflTransGen.cases_tail ((memD l).1 hl) with e0 | ⟨c, hc, ec⟩
    · subst e0; exact (ne (Prod.ext (uniq k i _ e.1 lt e.2 hz) rfl)).elim
    · rw [uniq k c l e.1 ec.1 e.2 ec.2]; exact (memD c).2 hc
  let ev : Fin N → (S.Tor N →ₜ* S.LevelClassGroup) := fun k => S.art.comp ⟨Pi.evalMonoidHom (fun _ : Fin N => S.H) k, continuous_apply k⟩
  let θ : S.Tor N →ₜ* (({k : Fin N // k ≠ j} → S.LevelClassGroup) × S.LevelClassGroup) :=
    ContinuousMonoidHom.prod (⟨MonoidHom.pi fun k => (if k.1 = i then ev i * ev j else ev k.1).toMonoidHom, continuous_pi fun k => (if k.1 = i then ev i * ev j else ev k.1).continuous⟩ : S.Tor N →ₜ* ({k : Fin N // k ≠ j} → S.LevelClassGroup)) (∏ k ∈ D, ev k)⁻¹
  have evD : ∀ t, (∏ k ∈ D, ev k) t = ∏ k ∈ D, S.art (t k) := fun t =>
    map_prod ({ toFun := fun φ => φ t, map_one' := rfl, map_mul' := fun _ _ => rfl } : (S.Tor N →ₜ* S.LevelClassGroup) →* S.LevelClassGroup) _ _
  have θ1 : ∀ t k, (θ t).1 k = if k.1 = i then S.art (t i) * S.art (t j) else S.art (t k.1) := fun t k => by
    show (if k.1 = i then ev i * ev j else ev k.1) t = _
    split <;> rfl
  have θ2 : ∀ t, (θ t).2 = (∏ k ∈ D, S.art (t k))⁻¹ := fun t => congrArg _ (evD t)
  have jD : j ∈ D := (memD j).2 .refl
  have θ_surj : Function.Surjective θ := fun ⟨δ, c⟩ => by
    let aj : S.LevelClassGroup := c⁻¹ * (∏ k ∈ D.erase j, if hk : k = j then 1 else δ ⟨k, hk⟩)⁻¹
    let a : Fin N → S.LevelClassGroup := fun k => if hk : k = j then aj else if k = i then δ ⟨k, hk⟩ / aj else δ ⟨k, hk⟩
    refine ⟨fun k => S.sec (a k), Prod.ext (funext fun ⟨k, hk⟩ => ?_) ?_⟩
    · rw [θ1]
      by_cases e : k = i
      · subst e; simp [hS.artin_section, a, hk]
      · simp [hS.artin_section, a, hk, e]
    · rw [θ2]
      simp only [hS.artin_section]
      rw [← Finset.mul_prod_erase D a jD]
      have : ∀ k ∈ D.erase j, a k = if hk : k = j then 1 else δ ⟨k, hk⟩ := fun k hk => by
        have h1 := (Finset.mem_erase.1 hk).1
        have h2 : k ≠ i := fun e => iD (e ▸ (Finset.mem_erase.1 hk).2)
        simp [a, h1, h2]
      rw [Finset.prod_congr rfl this]
      simp [a, aj]
  have θ_ker : ∀ t, θ t = 1 → ∀ k, S.art (t k) = 1 := fun t ht => by
    have h1 : ∀ k, k ≠ j → (if k = i then S.art (t i) * S.art (t j) else S.art (t k)) = 1 := fun k hk => by
      rw [← θ1 t ⟨k, hk⟩, ht]; rfl
    have h2 : (∏ k ∈ D, S.art (t k))⁻¹ = 1 := by rw [← θ2, ht]; rfl
    rw [inv_eq_one, Finset.prod_eq_single j (fun k hk hkj => by
      simpa [show k ≠ i from fun e => iD (e ▸ hk)] using h1 k hkj) (fun n => absurd jD n)] at h2
    intro k
    by_cases hk : k = j
    · rw [hk, h2]
    · have := h1 k hk
      split at this
      · subst k; simpa [h2] using this
      · exact this
  have hp : (p : S.𝔸 O N) ∈ 𝔰 := h.prop.eis_le Lev.p_mem_eis
  have := h.prop.prime
  have kerθ : RingHom.ker (push O θ) ≤ 𝔰 := by
    rw [ker_push]
    refine augIdeal_le.2 fun t ht => ?_
    rw [← Lev.Sd.character_eq_one_iff_sub_one_mem, ch_eq_prod_chi hS h.prop.eis_le]
    exact Finset.prod_eq_one fun k _ => by rw [θ_ker t ht k, map_one]
  have glob_val : ∀ (k : Fin N) c l, S.art (S.glob k c l) = if l = k then c else 1 := fun k c l => by
    show S.art (Pi.mulSingle (M := fun _ : Fin N => S.H) k (S.sec c) l) = _
    by_cases e : l = k
    · subst e; rw [Pi.mulSingle_eq_same, if_pos rfl, hS.artin_section]
    · rw [Pi.mulSingle_eq_of_ne e, if_neg e, map_one]
  have div_val : ∀ (k l : Fin N) c m, S.art ((S.glob k / S.glob l) c m) = (if m = k then c else 1) / (if m = l then c else 1) := fun k l c m => by
    rw [Lev.Sd.glob_div, ← glob_val k, ← glob_val l, ← map_div]; rfl
  have θij : θ.comp (S.glob i / S.glob j) = ContinuousMonoidHom.inr _ _ := ContinuousMonoidHom.ext fun c => by
    refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) ?_
    · show (θ ((S.glob i / S.glob j) c)).1 _ = 1
      rw [θ1]; simp only [div_val]
      by_cases e : k = i <;> simp [e, hk, lt.ne, lt.ne']
    · show (θ ((S.glob i / S.glob j) c)).2 = c
      rw [θ2]; simp only [div_val]
      rw [Finset.prod_div_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq', if_neg iD, if_pos jD]
      simp
  have θkl : ∀ k l, E' k l → (k, l) ≠ (i, j) → ∀ c, (θ ((S.glob k / S.glob l) c)).2 = 1 := fun k l e ne c => by
    rw [θ2]; simp only [div_val]
    rw [Finset.prod_div_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    have := Diff k l e ne
    by_cases hk : k ∈ D <;> simp_all
  let A := Iwasawa O ({k : Fin N // k ≠ j} → S.LevelClassGroup)
  let Ψ : S.𝔸 O N →+* Iwasawa A S.LevelClassGroup :=
    (prodEquiv O ({k : Fin N // k ≠ j} → S.LevelClassGroup) S.LevelClassGroup).toRingEquiv.toRingHom.comp (push O θ).toRingHom
  have Ψ_surj : Function.Surjective Ψ := (prodEquiv O ({k : Fin N // k ≠ j} → S.LevelClassGroup) S.LevelClassGroup).surjective.comp (push_surjective θ_surj)
  have kerΨ : RingHom.ker Ψ ≤ 𝔰 := fun x hx => kerθ ((prodEquiv O ({k : Fin N // k ≠ j} → S.LevelClassGroup) S.LevelClassGroup).injective (hx.trans (map_zero _).symm))
  have Ψij : ∀ μ, Ψ (push O (S.glob i / S.glob j) (mapCoeff _ (padicIntHom p O) μ)) = mapCoeff _ ((algebraMap O A).comp (padicIntHom p O)) μ := fun μ => by
    show prodEquiv O _ _ (push O θ _) = _
    rw [push_push, θij, prodEquiv_push_inr, mapCoeff_mapCoeff]
  have Ψkl : ∀ k l, E' k l → (k, l) ≠ (i, j) → ∀ μ, ∃ a : A, Ψ (push O (S.glob k / S.glob l) (mapCoeff _ (padicIntHom p O) μ)) = algebraMap A _ a := fun k l e ne μ => by
    let d : S.LevelClassGroup →ₜ* ({k : Fin N // k ≠ j} → S.LevelClassGroup) := (ContinuousMonoidHom.fst _ _).comp (θ.comp (S.glob k / S.glob l))
    have hd : θ.comp (S.glob k / S.glob l) = (ContinuousMonoidHom.inl _ _).comp d := ContinuousMonoidHom.ext fun c => Prod.ext rfl (θkl k l e ne c)
    refine ⟨push O d (mapCoeff _ (padicIntHom p O) μ), ?_⟩
    show prodEquiv O _ _ (push O θ _) = _
    rw [push_push, hd, ← push_push, prodEquiv_push_inl]
  let 𝔖 := 𝔰.map Ψ
  have comap𝔖 : 𝔖.comap Ψ = 𝔰 := by
    rw [Ideal.comap_map_of_surjective Ψ Ψ_surj, ← RingHom.ker_eq_comap_bot]; exact sup_eq_left.2 kerΨ
  have h𝔖 : 𝔖.IsPrime := Ideal.map_isPrime_of_surjective Ψ_surj kerΨ
  let 𝔠 := 𝔖.comap (algebraMap A (Iwasawa A S.LevelClassGroup))
  have h𝔠 : 𝔠.IsPrime := Ideal.comap_isPrime _ _
  let R := A ⧸ 𝔠
  have pR : (p : R) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔠), Ideal.Quotient.eq_zero_iff_mem]
    show algebraMap A _ (p : A) ∈ 𝔖
    rw [map_natCast, ← map_natCast Ψ]; exact Ideal.mem_map_of_mem Ψ hp
  have : IsLocalRing R := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : PComplete p R := PComplete.of_isNilpotent (pR ▸ IsNilpotent.zero)
  let π : Iwasawa A S.LevelClassGroup →+* Iwasawa R S.LevelClassGroup := mapCoeff _ (Ideal.Quotient.mk 𝔠)
  have π_surj : Function.Surjective π := mapCoeff_surjective Ideal.Quotient.mk_surjective
  have kerπ : RingHom.ker π ≤ 𝔖 := by
    rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker]; exact Ideal.map_comap_le
  let 𝔯 := 𝔖.map π
  have comap𝔯 : 𝔯.comap π = 𝔖 := by
    rw [Ideal.comap_map_of_surjective π π_surj, ← RingHom.ker_eq_comap_bot]; exact sup_eq_left.2 kerπ
  have h𝔯 : 𝔯.IsPrime := Ideal.map_isPrime_of_surjective π_surj kerπ
  have πij : ∀ μ, π (Ψ (push O (S.glob i / S.glob j) (mapCoeff _ (padicIntHom p O) μ))) = mapCoeff _ ((Ideal.Quotient.mk 𝔠).comp ((algebraMap O A).comp (padicIntHom p O))) μ := fun μ => by
    rw [Ψij]; exact mapCoeff_mapCoeff _ _ _
  have hq := h𝔮.prime
  obtain ⟨P, Ple, hP, hPq⟩ := going_down pR ((Ideal.Quotient.mk 𝔠).comp ((algebraMap O A).comp (padicIntHom p O))) 𝔮 h𝔮.p_mem 𝔯 (fun μ hμ => by
    rw [Ideal.mem_comap, ← πij, ← Ideal.mem_comap, comap𝔯, ← Ideal.mem_comap, comap𝔖]
    exact Lev.Sd.mem_ratios.1 (le𝔮 hμ))
  let 𝔱 : Ideal (S.𝔸 O N) := P.comap (π.comp Ψ)
  have h𝔱 : 𝔱.IsPrime := Ideal.comap_isPrime _ _
  have le𝔱 : 𝔱 ≤ 𝔰 := (Ideal.comap_mono Ple).trans (by rw [← Ideal.comap_comap, comap𝔯, comap𝔖])
  have rij : S.ratios 𝔱 i j = 𝔮 := by
    rw [← hPq]; ext μ; rw [Lev.Sd.mem_ratios, Ideal.mem_comap, Ideal.mem_comap, RingHom.comp_apply, πij]
  have eis𝔱 : S.eis O N ≤ 𝔱 := by
    refine Lev.eis_le_iff.2 ⟨?_, fun k u hu => ?_⟩
    · rw [Ideal.mem_comap, map_natCast, ← map_natCast (mapCoeff S.LevelClassGroup ((Ideal.Quotient.mk 𝔠).comp ((algebraMap O A).comp (padicIntHom p O)))), ← Ideal.mem_comap, hPq]
      exact h𝔮.p_mem
    · have : θ (S.emb k u) = 1 := by
        have e : ∀ l, S.art (S.emb k u l) = 1 := fun l => by
          show S.art (Pi.mulSingle (M := fun _ : Fin N => S.H) k u l) = 1
          by_cases e : l = k
          · subst e; rw [Pi.mulSingle_eq_same]; exact S.mem_U.1 hu
          · rw [Pi.mulSingle_eq_of_ne e, map_one]
        refine Prod.ext (funext fun m => ?_) ?_
        · rw [θ1]; simp [e]
        · rw [θ2]; simp [e]
      have e0 : Ψ (of O (S.emb k u) - 1) = 0 := by
        show prodEquiv O _ _ (push O θ _) = 0
        rw [map_sub, push_of, this, map_one, map_one, sub_self, map_zero]
      rw [Ideal.mem_comap, RingHom.comp_apply, e0, map_zero]; exact zero_mem _
  have link𝔱 : ∀ k l, E' k l → S.zeta ∈ S.ratios 𝔱 k l ∧ S.zeta' ∈ S.ratios 𝔱 k l := fun k l e => by
    by_cases ne : (k, l) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ne
      rw [rij]; exact ⟨h𝔮.zeta_mem, h𝔮.zeta'_mem⟩
    have key : ∀ μ ∈ S.ratios 𝔰 k l, μ ∈ S.ratios 𝔱 k l := fun μ hμ => by
      rw [Lev.Sd.mem_ratios] at hμ ⊢
      obtain ⟨a, ha⟩ := Ψkl k l e ne μ
      have a𝔠 : a ∈ 𝔠 := by rw [Ideal.mem_comap, ← ha, ← Ideal.mem_comap, comap𝔖]; exact hμ
      rw [Ideal.mem_comap, RingHom.comp_apply, ha, mapCoeff_algebraMap, Ideal.Quotient.eq_zero_iff_mem.2 a𝔠, map_zero]
      exact zero_mem _
    exact ⟨key _ (link k l e.1 e.2).zeta_mem, key _ (link k l e.1 e.2).zeta'_mem⟩
  have seed𝔱 : S.IsSeedPt 𝔱 := (h.prop.iff_of_le le𝔱).2 (sup_le eis𝔱 (iSup_le fun k => iSup_le fun l => iSup_le fun kl => iSup_le fun kz => Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.insert_subset (link𝔱 k l ⟨kl, kz⟩).1 (Set.singleton_subset_iff.2 (link𝔱 k l ⟨kl, kz⟩).2)))))
  intro μ hμ
  rw [← rij]
  exact (Lev.Sd.mem_ratios).2 (h.2 seed𝔱 le𝔱 (Lev.Sd.mem_ratios.1 hμ))

end ArtinAllFieldsProofs.RatioQuotientCollision
