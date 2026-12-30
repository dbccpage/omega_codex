import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Mathlib.Topology.Algebra.ClopenNhdofOne
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterArcRegularity
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem eq_one_of_lower (h : S ≤ T) {M : Type} [CommGroup M] (η : T.LevelClassGroup →* M) (hc : IsClosed (η.ker : Set T.LevelClassGroup))
    (hi : ∀ w ∈ T, w ∉ S → ∀ g : F.G, ↑g ∈ w.I → η (T.toCl g) = 1) {t : T.LevelClassGroup} (ht : Lev.lower h t = 1) : η t = 1 := by
  by_contra hne
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ t
  have hg : g ∈ clKer F.G S.set := (QuotientGroup.eq_one_iff g).1 ((Lev.Sd.lower_toCl h g).symm.trans ht)
  let K : ClosedSubgroup T.LevelClassGroup := ⟨η.ker, hc⟩
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open K
  apply hne
  show T.toCl g ∈ (K : Subgroup T.LevelClassGroup)
  rw [e]
  refine Subgroup.mem_sInf.2 fun N hN => ?_
  refine clKer_le_comap_open (A := T.LevelClassGroup) T.toCl ⟨N, hN.1⟩ (IsFiniteZpModule.exists_pow_mem _) (fun w hw x hx => ?_) hg
  by_cases hwT : w ∈ T
  · exact hN.2 (hi w hwT hw x hx)
  · show T.toCl x ∈ N
    rw [show T.toCl x = 1 from toCl_inertia (S := T.set) hwT hx]; exact one_mem N

variable {N : ℕ} {O : Type} [CommRing O] [IsCoef p O] {𝔰 : Ideal (S.𝔸 O N)}

theorem regular_up (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (he : S.eis O N ≤ 𝔰) (hr : S.IsRegularPt 𝔰)
    (hs : ∀ 𝔭 ∈ quots S 𝔰, Spares S T 𝔭) : T.IsRegularPt (upSeed h 𝔰) := by
  classical
  intro I hI hle
  let f : T.H →ₜ* S.H := S.sec.comp ((Lev.lower h).comp T.art)
  let ψ : Fin N → S.LevelClassGroup →* (S.𝔸 O N ⧸ 𝔰)ˣ := fun i => (Lev.Sd.ch 𝔰).comp (S.glob i).toMonoidHom
  let Ψ : Finset (Fin N) → S.LevelClassGroup →* (S.𝔸 O N ⧸ 𝔰)ˣ := fun A => ∏ i ∈ A, ψ i
  have hsec : ∀ c, S.art (S.sec c) = c := Classical.epsilon_spec hS.split
  obtain ⟨sT, hsT⟩ := hT.split
  have hu : ∀ i a, Lev.Sd.ch 𝔰 (S.emb i a) = ψ i (S.art a) := fun i a => by
    have : a / S.sec (S.art a) ∈ S.U := (Lev.mem_U _).2 (by rw [map_div, hsec, div_self'])
    have := Lev.Sd.character_eq_one_iff_sub_one_mem.2 ((Lev.eis_le_iff.1 he).2 i _ this)
    rwa [map_div, map_div, div_eq_one] at this
  let Φ : T.H →* (S.𝔸 O N ⧸ 𝔰)ˣ := (Lev.Sd.ch 𝔰).comp ((torMap N f).toMonoidHom.comp (T.torusElementOfFamily I))
  have hΦU : ∀ a ∈ T.U, Φ a = 1 := fun a ha => Lev.Sd.character_eq_one_iff_sub_one_mem.2 <| by
    have := hle (Iwasawa.augIdeal_le.1 le_rfl (T.torusElementOfFamily I a) ⟨a, ha, rfl⟩)
    simpa [upSeed] using this
  have key : ∀ (v : T.primes) (x : v.1.H), Φ (T.incl v x) = Ψ (I v) (Lev.lower h (T.art (T.incl v x))) := by
    intro v x
    show Lev.Sd.ch 𝔰 (torMap N f (T.torusElementOfFamily I (T.incl v x))) = _
    have e : T.torusElementOfFamily I (T.incl v x) = ∏ i ∈ I v, T.emb i (T.incl v x) := by
      funext j
      rw [Finset.prod_apply]
      simp only [Lev.Sd.emb_apply, Finset.prod_ite_eq]
      show T.part {u | j ∈ I u} (T.incl v x) = _
      refine T.ext_proj fun u => ?_
      rw [Lev.proj_part]
      by_cases huv : u = v
      · subst huv; by_cases hj : j ∈ I u <;> simp [hj]
      · have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.2 huv
        have := T.proj_incl_of_ne hne x
        split_ifs <;> simp [this]
    rw [e, map_prod, map_prod, MonoidHom.finsetProd_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Lev.torMap_emb]
    rfl
  have toS : ∀ (v : T.primes) (x : v.1.H), ∃ g : F.G, ↑g ∈ v.1.place.D ∧ T.loc v.1.place g = T.incl v x ∧
      Lev.lower h (T.art (T.incl v x)) = S.toCl g ∧ ∀ hv : v.1 ∈ S.primes, S.art (S.incl v.1 x) = S.toCl g := by
    intro v x
    obtain ⟨a, rfl⟩ := toCl_surjective _ _ x
    have ha : (a : 𝔾 p) ∈ v.1.place.D ⊓ F.G := a.2
    have el : ∀ U : F.Lev, U.loc v.1.place a = U.incl v.1 (toCl _ _ a) := fun U => by rw [Lev.loc_place, cl_coe]
    refine ⟨⟨a, ha.2⟩, ha.1, el T, ?_, fun hv => ?_⟩
    · rw [← el T, T.artin_loc ((Lev.mem_primes _).1 v.2) ⟨(a : 𝔾 p), ha.2⟩ ha.1, Lev.Sd.lower_toCl]
    · rw [← el S, S.artin_loc ((Lev.mem_primes _).1 hv) ⟨(a : 𝔾 p), ha.2⟩ ha.1]
  let η : T.LevelClassGroup →* (S.𝔸 O N ⧸ 𝔰)ˣ := Φ.comp sT.toMonoidHom
  have hη : ∀ a, η (T.art a) = Φ a := fun a => by
    have := hΦU (sT (T.art a) / a) ((Lev.mem_U _).2 (by rw [map_div, hsT, div_self']))
    rwa [map_div, div_eq_one] at this
  have hclosed : IsClosed (η.ker : Set T.LevelClassGroup) := by
    refine (Lev.Sd.isClosed_ker 𝔰).preimage ((torMap N f).continuous.comp (Continuous.comp ?_ sT.continuous))
    exact continuous_pi fun i => (T.part _).continuous
  have hker : ∀ t, Lev.lower h t = 1 → η t = 1 := fun t ht => eq_one_of_lower h η hclosed (fun w hw hwS g hg => by
    have hd : (g : 𝔾 p) ∈ w.D := Place.I_le_D w hg
    rw [← T.artin_loc hw g hd, hη]
    show Φ (T.incl (F.prime w) _) = 1
    rw [key ⟨F.prime w, (Lev.prime_mem_primes _).2 hw⟩]
    show Ψ _ (Lev.lower h (T.art (T.loc w g))) = 1
    rw [T.artin_loc hw g hd, Lev.Sd.lower_toCl, show S.toCl g = 1 from toCl_inertia (S := S.set) hwS hg, map_one]) ht
  have hmem : ∀ u : S.primes, u.1 ∈ T.primes := fun u => (Lev.mem_primes _).2 (h ((Lev.mem_primes _).1 u.2))
  let J : S.primes → Finset (Fin N) := fun u => I ⟨u.1, hmem u⟩
  let e : S.H →* T.H := ∏ u : S.primes, ((T.incl u.1).comp (S.proj u)).toMonoidHom
  have harte : ∀ a, Lev.lower h (T.art (e a)) = S.art a := fun a => by
    conv_rhs => rw [← S.prod_incl_proj a]
    simp only [e, MonoidHom.finsetProd_apply, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    obtain ⟨g, -, -, h1, h2⟩ := toS ⟨u.1, hmem u⟩ (S.proj u a)
    exact h1.trans (h2 u.2).symm
  have hΦe : ∀ a, Φ (e a) = ∏ u : S.primes, Ψ (J u) (S.art (S.incl u.1 (S.proj u a))) := fun a => by
    simp only [e, MonoidHom.finsetProd_apply, map_prod]
    refine Finset.prod_congr rfl fun u _ => ?_
    obtain ⟨g, -, -, h1, h2⟩ := toS ⟨u.1, hmem u⟩ (S.proj u a)
    exact (key ⟨u.1, hmem u⟩ _).trans (congrArg _ (h1.trans (h2 u.2).symm))
  obtain ⟨r, hr0, hrN, hcard⟩ := hI
  have hJfam : S.IsFamily J := ⟨r, hr0, hrN, fun u => hcard _⟩
  have hJ : S.famIdeal O J ≤ 𝔰 := by
    refine Iwasawa.augIdeal_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Lev.Sd.character_eq_one_iff_sub_one_mem.1 ?_
    have e1 : Lev.Sd.ch 𝔰 (S.torusElementOfFamily J a) = Φ (e a) := by
      rw [hΦe]
      conv_lhs => rw [← S.prod_incl_proj a, map_prod, map_prod]
      refine Finset.prod_congr rfl fun u _ => ?_
      have : S.torusElementOfFamily J (S.incl u.1 (S.proj u a)) = ∏ i ∈ J u, S.emb i (S.incl u.1 (S.proj u a)) := by
        funext j
        rw [Finset.prod_apply]
        simp only [Lev.Sd.emb_apply, Finset.prod_ite_eq]
        show S.part {w | j ∈ J w} _ = _
        refine S.ext_proj fun w => ?_
        rw [Lev.proj_part]
        by_cases hwu : w = u
        · subst hwu; by_cases hj : j ∈ J w <;> simp [hj]
        · have := S.proj_incl_of_ne (Subtype.coe_ne_coe.2 hwu) (S.proj u a)
          split_ifs <;> simp [this]
      rw [this, map_prod, MonoidHom.finsetProd_apply]
      exact Finset.prod_congr rfl fun i _ => hu i _
    rw [e1, ← hη]
    exact hker _ ((harte a).trans ((Lev.mem_U _).1 ha))
  have hconst := hr J hJfam hJ
  have hT' : ∀ v : T.primes, ∀ u : S.primes, I v = J u := fun v u => by
    by_contra hne
    have hv : v.1 ∉ S.primes := fun hv => hne (hconst ⟨v.1, hv⟩ u)
    have hglob : ∀ t, η t = Ψ (J u) (Lev.lower h t) := fun t => by
      have h1 := hker (t / T.art (e (S.sec (Lev.lower h t)))) (by rw [map_div, harte, hsec, div_self'])
      rw [map_div, div_eq_one, hη, hΦe] at h1
      rw [h1, Finset.prod_congr rfl fun w _ => by rw [hconst w u], ← map_prod, ← map_prod, S.prod_incl_proj, hsec]
    refine hs _ ⟨I v, J u, hne, (hcard v).trans (hcard _).symm, rfl⟩ v.1.place ((Lev.mem_primes _).1 v.2) (mt (Lev.mem_primes _).2 hv) fun g hg => ?_
    have ha := T.artin_loc ((Lev.mem_primes _).1 v.2) g hg
    have hloc : T.loc v.1.place g = T.incl v (cl _ _ g) := Lev.loc_place _ _
    have h2 := key v (cl _ _ g)
    rw [← hloc, ← hη, hglob, ha, Lev.Sd.lower_toCl] at h2
    have h3 : Lev.Sd.ch 𝔰 (((∏ i ∈ I v, S.glob i) / ∏ i ∈ J u, S.glob i) (S.toCl g)) = 1 := by
      have hp : ∀ A : Finset (Fin N), Lev.Sd.ch 𝔰 ((∏ i ∈ A, S.glob i) (S.toCl g)) = Ψ A (S.toCl g) := fun A => by
        have e' : (∏ i ∈ A, S.glob i) (S.toCl g) = ∏ i ∈ A, S.glob i (S.toCl g) :=
          map_prod (MonoidHom.mk' (fun f : S.LevelClassGroup →ₜ* S.Tor N => f (S.toCl g)) fun _ _ => rfl) _ _
        rw [e', map_prod, MonoidHom.finsetProd_apply]; rfl
      rw [div_eq_mul_inv]
      show Lev.Sd.ch 𝔰 (_ * _⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact (hp _).trans (h2.symm.trans (hp _).symm)
    rw [Lev.Sd.character_eq_one_iff_sub_one_mem] at h3
    rw [Ideal.mem_comap, map_sub, map_one]
    refine (congrArg (· - 1 ∈ 𝔰) ?_).mpr h3
    exact Eq.trans (by rw [← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull]) (Pt.coe_chr (Pt.univ O (S.Tor N)) _)
  intro u v
  obtain ⟨w, hw⟩ := Selmer.pPlaces_nonempty (p := p)
  have hwS : F.prime w ∈ S.primes := (Lev.prime_mem_primes _).2 (S.isLevel.pPlaces_subset hw)
  exact (hT' u ⟨_, hwS⟩).trans (hT' v ⟨_, hwS⟩).symm

end ArtinAllFieldsProofs.CharacterArcRegularity
