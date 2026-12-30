import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas

noncomputable section
namespace ArtinAllFieldsProofs.UnitKernelRegularity
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Iwasawa Fld

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

section gen
variable {p : ℕ} {O Γ Δ Θ : Type} [CommRing O] [CommGroup Γ] [TopologicalSpace Γ]
  [CommGroup Δ] [TopologicalSpace Δ] [CommGroup Θ] [TopologicalSpace Θ]

def unitKer (𝔰 : Ideal (Iwasawa O Γ)) : Subgroup Γ :=
  ((Units.map (Ideal.Quotient.mk 𝔰).toMonoidHom).comp (univChar O Γ)).ker

theorem mem_unitKer {𝔰 : Ideal (Iwasawa O Γ)} {t : Γ} : t ∈ unitKer 𝔰 ↔ of O t - 1 ∈ 𝔰 := by
  rw [unitKer, MonoidHom.mem_ker, Units.ext_iff]
  exact Ideal.Quotient.eq (x := of O t) (y := 1)

theorem of_sub_of_mem {𝔰 : Ideal (Iwasawa O Γ)} {t t' : Γ} (h : t / t' ∈ unitKer 𝔰) : of O t - of O t' ∈ 𝔰 := by
  have e : of O t - of O t' = of O t' * (of O (t / t') - 1) := by rw [mul_sub, mul_one, ← map_mul, mul_div_cancel]
  rw [e]
  exact 𝔰.mul_mem_left _ (mem_unitKer.1 h)

variable [Fact p.Prime] [PComplete p O] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Δ] [IsFiniteZpModule p Θ]

theorem comap_comap_pull {𝔰 : Ideal (Iwasawa O Γ)} (Φ : Δ →ₜ* Γ) (φ : Θ →ₜ* Δ) :
    (𝔰.comap (push O Φ)).comap ((Pt.univ O Δ).pull φ).zp = 𝔰.comap ((Pt.univ O Γ).pull (Φ.comp φ)).zp := by
  rw [← Pt.pull_pull (Pt.univ O Γ) Φ φ]
  rfl

theorem comap_pull_push {𝔰 : Ideal (Iwasawa O Γ)} (φ : Δ →ₜ* Γ) (ρ : Θ →ₜ* Δ) :
    (𝔰.comap ((Pt.univ O Γ).pull φ).zp).comap (push ℤ_[p] ρ).toRingHom = 𝔰.comap ((Pt.univ O Γ).pull (φ.comp ρ)).zp := by
  rw [Pt.zp_pull_comm, Pt.zp_pull_comm, ← Pt.pull_pull]
  rfl

theorem comap_pull_congr {𝔰 : Ideal (Iwasawa O Γ)} {φ ψ : Δ →ₜ* Γ} (h : ∀ a, of O (φ a) - of O (ψ a) ∈ 𝔰) :
    𝔰.comap ((Pt.univ O Γ).pull φ).zp = 𝔰.comap ((Pt.univ O Γ).pull ψ).zp := by
  ext μ
  have k : ((Pt.univ O Γ).pull φ).zp μ - ((Pt.univ O Γ).pull ψ).zp μ ∈ 𝔰 := by
    rw [Pt.zp_pull_comm, Pt.zp_pull_comm]
    refine Pt.pull_sub_mem (p := p) _ (fun a => ?_) μ
    rw [Pt.character_padicIntPoint, Pt.coe_chr, Pt.coe_chr]
    exact h a
  rw [Ideal.mem_comap, Ideal.mem_comap]
  exact ⟨fun a => by simpa using 𝔰.sub_mem a k, fun a => by simpa using 𝔰.add_mem a k⟩

include p in
theorem comap_push_congr {𝔰 : Ideal (Iwasawa O Γ)} {φ ψ : Δ →ₜ* Γ} (h : ∀ a, of O (φ a) - of O (ψ a) ∈ 𝔰) :
    𝔰.comap (push O φ) = 𝔰.comap (push O ψ) := by
  ext μ
  have k : push O φ μ - push O ψ μ ∈ 𝔰 := Pt.pull_sub_mem (p := p) (Pt.univ O Γ) (J := 𝔰) h μ
  rw [Ideal.mem_comap, Ideal.mem_comap]
  exact ⟨fun a => by simpa using 𝔰.sub_mem a k, fun a => by simpa using 𝔰.add_mem a k⟩
end gen

section levels
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T V : F.Lev} {O : Type} [CommRing O] [IsCoef p O] {N : ℕ}
  {𝔰 : Ideal (S.𝔸 O N)}

theorem artinMap_section (hS : S.HasSplitArtinAndInjectiveUnits) (c : S.LevelClassGroup) : S.art (S.sec c) = c :=
  Classical.epsilon_spec (p := fun s : S.LevelClassGroup →ₜ* S.H => ∀ c, S.art (s c) = c) hS.split c

theorem lower_lower (h : S ≤ T) (h' : T ≤ V) (c : V.LevelClassGroup) : Lev.lower h (Lev.lower h' c) = Lev.lower (h.trans h') c := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  rw [Lev.Sd.lower_toCl, Lev.Sd.lower_toCl, Lev.Sd.lower_toCl]

theorem torMap_apply {A B : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (t : Fin N → A) (i : Fin N) : torMap N f t i = f (t i) := rfl

theorem torMap_mulSingle {A B : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →ₜ* B) (i : Fin N) (a : A) : torMap N f (Pi.mulSingle i a) = Pi.mulSingle i (f a) :=
  funext fun j => Pi.apply_mulSingle (fun _ => f) (fun _ => map_one f) i a j

theorem torMap_glob {B : Type} [CommGroup B] [TopologicalSpace B] (f : S.H →ₜ* B) (i : Fin N) (c : S.LevelClassGroup) :
    torMap N f (S.glob i c) = Pi.mulSingle i (f (S.sec c)) := torMap_mulSingle f i _

theorem mem_unitKer_of_art_eq_one (he : S.eis O N ≤ 𝔰) {t : S.Tor N} (h : ∀ i, S.art (t i) = 1) : t ∈ unitKer 𝔰 := by
  rw [← Finset.univ_prod_mulSingle t]
  refine prod_mem fun i _ => mem_unitKer.2 (he ?_)
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Ideal.subset_span ⟨_, ⟨t i, h i, rfl⟩, rfl⟩))

theorem div_mem_unitKer (he : S.eis O N ≤ 𝔰) {t t' : S.Tor N} (h : torMap N S.art t = torMap N S.art t') : t / t' ∈ unitKer 𝔰 :=
  mem_unitKer_of_art_eq_one he fun i => by
    rw [Pi.div_apply, map_div, ← torMap_apply S.art, ← torMap_apply S.art, h, div_self']

abbrev quo (I J : Finset (Fin N)) : S.LevelClassGroup →ₜ* S.Tor N := (∏ i ∈ I, S.glob i) / ∏ i ∈ J, S.glob i

theorem coe_prod {A B ι : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    (s : Finset ι) (f : ι → A →ₜ* B) (a : A) : (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a :=
  map_prod (MonoidHom.mk' (fun f : A →ₜ* B => f a) fun _ _ => rfl) _ _

theorem coe_div {A B : Type} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup B]
    (f g : A →ₜ* B) (a : A) : (f / g) a = f a / g a :=
  map_div (MonoidHom.mk' (fun f : A →ₜ* B => f a) fun _ _ => rfl) f g

theorem ratios_upSeed' (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) :
    T.ratios (upSeed h 𝔰) = (fun i j => (S.ratios 𝔰 i j).comap (down h)) ∧ quots T (upSeed h 𝔰) = Ideal.comap (down h) '' quots S 𝔰 := by
  have key : ∀ (i : Fin N) (c : T.LevelClassGroup),
      torMap N (S.sec.comp ((Lev.lower h).comp T.art)) (T.glob i c) = S.glob i (Lev.lower h c) := fun i c => by
    rw [torMap_glob]
    show (Pi.mulSingle i (S.sec (Lev.lower h (T.art (T.sec c)))) : S.Tor N) = _
    rw [artinMap_section hT]; rfl
  refine ⟨funext fun i => funext fun j => ?_, ?_⟩
  · refine (comap_comap_pull _ _).trans ((congrArg (fun φ => 𝔰.comap ((Pt.univ O (S.Tor N)).pull φ).zp) ?_).trans (comap_pull_push _ _).symm)
    refine ContinuousMonoidHom.ext fun c => ?_
    simp only [ContinuousMonoidHom.comp_toFun, coe_div, map_div, key]
  · have e : ∀ I J : Finset (Fin N), (upSeed h 𝔰).comap ((Pt.univ O (T.Tor N)).pull (quo I J)).zp =
        (𝔰.comap ((Pt.univ O (S.Tor N)).pull (quo I J)).zp).comap (down h) := fun I J => by
      refine (comap_comap_pull _ _).trans ((congrArg (fun φ => 𝔰.comap ((Pt.univ O (S.Tor N)).pull φ).zp) ?_).trans (comap_pull_push _ _).symm)
      refine ContinuousMonoidHom.ext fun c => ?_
      simp only [ContinuousMonoidHom.comp_toFun, coe_div, coe_prod, map_div, map_prod, key]
    ext 𝔭
    constructor
    · rintro ⟨I, J, ne, card, rfl⟩
      exact ⟨_, ⟨I, J, ne, card, rfl⟩, (e I J).symm⟩
    · rintro ⟨_, ⟨I, J, ne, card, rfl⟩, rfl⟩
      exact ⟨I, J, ne, card, (e I J).symm⟩

theorem upSeed_upSeed' (hT : T.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (h' : T ≤ V) : upSeed h' (upSeed h 𝔰) = upSeed (h.trans h') 𝔰 := by
  refine Ideal.ext fun μ => ?_
  simp only [Ideal.mem_comap]
  rw [push_push]
  refine Eq.to_iff (congrArg (fun φ => push O φ μ ∈ 𝔰) (ContinuousMonoidHom.ext fun t => funext fun i => ?_))
  show S.sec (Lev.lower h (T.art (T.sec (Lev.lower h' (V.art (t i)))))) = S.sec (Lev.lower (h.trans h') (V.art (t i)))
  rw [artinMap_section hT, lower_lower]

variable (le : F' ≤ F)

abbrev clNorm : (S.above le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map (K := F.G) (L := F'.G) le le_rfl

theorem clNorm_toCl (g : F'.G) : clNorm (S := S) le ((S.above le).toCl g) = S.toCl (Fld.res le g) :=
  ((congrArg (clNorm (S := S) le) (cl_coe g).symm).trans (Cl.map_cl _ _ g.2)).trans (cl_coe (Fld.res le g))

theorem art_mapH_eq_clNorm (a : (S.above le).H) : S.art ((S.above le).mapH S le a) = clNorm le ((S.above le).art a) :=
  Lev.art_mapH_eq_map_art (S.above le) S le rfl a

theorem ratios_quots_baseChangeSeed (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) :
    (S.above le).eis O N ≤ baseChangeSeed le 𝔰 ∧ (S.above le).ratios (baseChangeSeed le 𝔰) = (fun i j => (S.ratios 𝔰 i j).comap (norm S le)) ∧
      quots _ (baseChangeSeed le 𝔰) = Ideal.comap (norm S le) '' quots S 𝔰 := by
  refine ⟨sup_le (Ideal.span_le.2 ?_) (iSup_le fun i => Ideal.span_le.2 ?_), funext fun i => funext fun j => ?_, ?_⟩
  · rintro _ rfl
    rw [SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact he (Submodule.mem_sup_left (Ideal.subset_span rfl))
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, map_one, push_of]
    refine mem_unitKer.1 (mem_unitKer_of_art_eq_one he fun j => ?_)
    show S.art ((S.above le).mapH S le ((Pi.mulSingle i u : (S.above le).Tor N) j)) = 1
    rw [art_mapH_eq_clNorm]
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same, show (S.above le).art u = 1 from hu]
      exact map_one _
    · rw [Pi.mulSingle_eq_of_ne hj, map_one]
      exact map_one _
  · refine (comap_comap_pull _ _).trans ((comap_pull_congr fun c => of_sub_of_mem (div_mem_unitKer he ?_)).trans (comap_pull_push _ (clNorm le)).symm)
    refine funext fun k => ?_
    simp only [ContinuousMonoidHom.comp_toFun, coe_div, map_div, torMap_glob, Pi.div_apply, torMap_mulSingle, art_mapH_eq_clNorm, artinMap_section hS, artinMap_section hS']
  · have e : ∀ I J : Finset (Fin N), (baseChangeSeed le 𝔰).comap ((Pt.univ O ((S.above le).Tor N)).pull (quo I J)).zp =
        (𝔰.comap ((Pt.univ O (S.Tor N)).pull (quo I J)).zp).comap (norm S le) := fun I J => by
      refine (comap_comap_pull _ _).trans ((comap_pull_congr fun c => of_sub_of_mem (div_mem_unitKer he ?_)).trans (comap_pull_push _ (clNorm le)).symm)
      simp only [ContinuousMonoidHom.comp_toFun, coe_div, coe_prod, map_div, map_prod, torMap_glob, torMap_mulSingle, art_mapH_eq_clNorm, artinMap_section hS,
        artinMap_section hS']
    ext 𝔭
    constructor
    · rintro ⟨I, J, ne, card, rfl⟩
      exact ⟨_, ⟨I, J, ne, card, rfl⟩, (e I J).symm⟩
    · rintro ⟨_, ⟨I, J, ne, card, rfl⟩, rfl⟩
      exact ⟨I, J, ne, card, (e I J).symm⟩

theorem baseChangeSeed_upSeed' (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits) (h : S ≤ T) (he : S.eis O N ≤ 𝔰) :
    baseChangeSeed le (upSeed h 𝔰) = upSeed (S := S.above le) (T := T.above le) h (baseChangeSeed le 𝔰) := by
  refine (Ideal.ext fun μ => ?_ : _ = 𝔰.comap (push O _)).trans
    ((comap_push_congr (φ := (torMap N (S.sec.comp ((Lev.lower h).comp T.art))).comp ((T.above le).toTor T N le))
      (ψ := ((S.above le).toTor S N le).comp (torMap N ((S.above le).sec.comp ((Lev.lower (S := S.above le) (T := T.above le) h).comp (T.above le).art))))
      fun t => of_sub_of_mem (div_mem_unitKer he (funext fun i => ?_))).trans (Ideal.ext fun μ => ?_))
  · simp only [Ideal.mem_comap]; rw [push_push]
  · show S.art (S.sec (Lev.lower h (T.art ((T.above le).mapH T le (t i))))) =
      S.art ((S.above le).mapH S le ((S.above le).sec (Lev.lower (S := S.above le) (T := T.above le) h ((T.above le).art (t i)))))
    rw [artinMap_section hS, art_mapH_eq_clNorm, art_mapH_eq_clNorm, artinMap_section hS']
    obtain ⟨g, hg⟩ := toCl_surjective _ _ ((T.above le).art (t i))
    replace hg : (T.above le).toCl g = (T.above le).art (t i) := hg
    rw [← hg]
    exact (((congrArg (Lev.lower h) (clNorm_toCl le g)).trans (Lev.Sd.lower_toCl h _)).trans (clNorm_toCl le g).symm).trans
      (congrArg (clNorm le) (Lev.Sd.lower_toCl (S := S.above le) (T := T.above le) h g).symm)
  · simp only [Ideal.mem_comap]; rw [push_push]

abbrev Faithful (𝔰 : Ideal (S.𝔸 O N)) : Prop :=
  ∀ g : Fin N → S.LevelClassGroup, of O (∏ i, S.glob i (g i)) - 1 ∈ 𝔰 → ∀ i, IsOfFinOrder (g i)

theorem Faithful.isOfFinOrder (hf : Faithful 𝔰) (hS : S.HasSplitArtinAndInjectiveUnits) (he : S.eis O N ≤ 𝔰) {t : S.Tor N} (h : of O t - 1 ∈ 𝔰) (i : Fin N) :
    IsOfFinOrder (S.art (t i)) := by
  refine hf (fun i => S.art (t i)) ?_ i
  refine mem_unitKer.1 ?_
  have e := div_mem_unitKer he (t := ∏ i, S.glob i (S.art (t i))) (t' := t) (by
    simp only [map_prod, torMap_glob, artinMap_section hS]
    exact Finset.univ_prod_mulSingle _)
  exact div_mul_cancel (∏ i, S.glob i (S.art (t i))) t ▸ mul_mem e (mem_unitKer.2 h)

open Classical in
theorem general_spares' (hf : Faithful 𝔰) {w : Place p} (hw : ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (S.toCl g))
    {𝔭} (h𝔭 : 𝔭 ∈ quots S 𝔰) : ¬ S.Collides 𝔭 w := by
  obtain ⟨I, J, ne, -, rfl⟩ := h𝔭
  obtain ⟨g, gw, hg⟩ := hw
  intro hc
  have m := hc g gw
  rw [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, Pt.coe_chr] at m
  replace m : of O (quo I J (S.toCl g)) - 1 ∈ 𝔰 := m
  let x : Fin N → S.LevelClassGroup := fun i => (if i ∈ I then S.toCl g else 1) / if i ∈ J then S.toCl g else 1
  have e : ∏ i, S.glob i (x i) = quo I J (S.toCl g) := by
    simp only [x, map_div, Finset.prod_div_distrib, apply_ite (S.glob _), map_one, Finset.prod_ite_mem, Finset.univ_inter, coe_div, coe_prod]
  have fin := hf x (e.symm ▸ m)
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := not_forall.1 fun a => ne (Finset.ext a)
  refine hg ?_
  by_cases hI : i ∈ I
  · have := fin i
    simp only [x, if_pos hI, if_neg (fun hJ => hi (iff_of_true hI hJ)), div_one] at this
    exact this
  · have := fin i
    simp only [x, if_neg hI, if_pos (Classical.not_not.1 fun hJ => hi (iff_of_false hI hJ)), one_div] at this
    exact (inv_inv (S.toCl g)) ▸ this.inv

theorem zpow_ite {G : Type} [Group G] (P : Prop) [Decidable P] (x : G) : x ^ (if P then (1 : ℤ) else 0) = if P then x else 1 := by
  split <;> simp

open Classical in
theorem general_regular' (hS : S.Large) (he : S.eis O N ≤ 𝔰) (hf : Faithful 𝔰) : S.IsRegularPt 𝔰 := by
  intro I _ hle u v
  have hU := hypU_of_full hS.toFull
  refine Finset.ext fun i => ?_
  have hc := connected hS (fun u => if i ∈ I u then 1 else 0) (fun a ha => ?_) u v
  · by_cases hu : i ∈ I u <;> by_cases hv : i ∈ I v <;> simp [hu, hv] at hc ⊢
  · have := hf.isOfFinOrder hU he (t := S.torusElementOfFamily I a) (hle (Ideal.subset_span ⟨_, ⟨a, ha, rfl⟩, rfl⟩)) i
    convert this using 2
    refine S.ext_proj fun w => ?_
    show _ = S.proj w (S.part {v | i ∈ I v} a)
    rw [map_prod, S.proj_part, Fintype.prod_eq_single w fun z nz => by rw [map_zpow, S.proj_part, if_neg (fun hwz => nz (Set.mem_singleton_iff.1 hwz).symm), one_zpow]]
    rw [map_zpow, S.proj_part, if_pos (Set.mem_singleton w), zpow_ite]
    split_ifs <;> first | rfl | contradiction

variable {n : ℕ} {ψ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]}

open Classical in
theorem general_regular_above' (hS : S.Large) (he : S.eis O N ≤ 𝔰) (hf : Faithful 𝔰) (hψ : ψ ∈ S.homs ℤ_[p]) (h0 : bar ψ ≠ 0)
    (l : IsLayer ψ n ψ') (hS' : (S.above l.le).HasSplitArtinAndInjectiveUnits) : (S.above l.le).IsRegularPt (baseChangeSeed l.le 𝔰) := by
  have hU := hypU_of_full hS.toFull
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  let φ : F.G → ZMod (p ^ n) := fun g => PadicInt.toZModPow n (ψ g)
  have hφ : φ ∈ S.homs (ZMod (p ^ n)) :=
    ⟨fun a b => by simp only [φ, hψ.1, map_add], fun g hg => by simp only [φ, hψ.2 g hg, map_zero]⟩
  have hk : ∀ g : F.G, ↑g ∈ F'.G ↔ φ g = 0 := fun g => by
    rw [l.mem_iff, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  have φpow : ∀ (g : F.G) (m : ℕ), φ (g ^ m) = m • φ g := fun g m => by
    induction m with
    | zero => simpa using (hk 1).1 (one_mem _)
    | succ m ih => rw [pow_succ, hφ.1, ih, succ_nsmul]
  have φinv : ∀ g : F.G, φ g⁻¹ = -φ g := fun g => eq_neg_of_add_eq_zero_left (by
    rw [← hφ.1, inv_mul_cancel]; exact (hk 1).1 (one_mem _))
  have gen : ∀ g : F.G, bar ψ g ≠ 0 → ∀ k : ZMod (p ^ n), ∃ m : ℕ, φ (g ^ m) = k := fun g hg k => by
    have hu : IsUnit (ψ g) := IsLocalRing.notMem_maximalIdeal.1 (by rwa [← PadicInt.ker_toZMod, RingHom.mem_ker])
    obtain ⟨u, hu'⟩ := hu.map (PadicInt.toZModPow n)
    refine ⟨(k * u⁻¹.1).val, ?_⟩
    rw [φpow, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id, show φ g = u.1 from hu'.symm, mul_assoc, Units.inv_mul, mul_one]
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 h0
  choose m hm using gen g₀ hg₀
  let s : ZMod (p ^ n) → F.G := fun k => g₀ ^ m k
  have hs : ∀ k, φ (s k) = k := hm
  have conj_mem : ∀ (g : F.G), ∀ x ∈ F'.G, (g : 𝔾 p) * x * (g : 𝔾 p)⁻¹ ∈ F'.G := fun g x hx => by
    refine (hk (g * ⟨x, l.le hx⟩ * g⁻¹)).2 ?_
    rw [hφ.1, hφ.1, (hk ⟨x, l.le hx⟩).1 hx, φinv, add_zero, add_neg_cancel]
  intro I hI hle
  let S' := S.above l.le
  let W : Fin N → Set S'.primes := fun i => {u | i ∈ I u}
  let R : S.H → Place p → Fin N → ℕ := fun _ w i => ({k : ZMod (p ^ n) | ∀ hw : ((s k : F.G) : 𝔾 p) • w ∈ S,
    (⟨F'.prime (((s k : F.G) : 𝔾 p) • w), S'.prime_mem_primes.2 hw⟩ : S'.primes) ∈ W i} : Finset _).card
  let C : Place p → Fin N → ℕ := fun w i => R 1 w i
  have Csmul : ∀ (h : F.G) (w : Place p) (i), C ((h : 𝔾 p) • w) i = C w i := by
    intro h w i
    refine Finset.card_equiv (Equiv.addRight (φ h)) fun k => ?_
    have e : F'.prime (((s k : F.G) : 𝔾 p) • (h : 𝔾 p) • w) = F'.prime (((s (k + φ h) : F.G) : 𝔾 p) • w) := by
      refine F'.prime_eq_iff.2 ⟨((s k * h * (s (k + φ h))⁻¹ : F.G) : 𝔾 p), (hk _).2 ?_, ?_⟩
      · rw [hφ.1, hφ.1, φinv, hs, hs, add_neg_cancel]
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, S.smul_mem_iff (s k).2, S.smul_mem_iff h.2,
      S.smul_mem_iff (s (k + φ h)).2, e]
  have Cprime : ∀ (w : Place p) (i), C w i = C (F.prime w).place i := fun w i => by
    have := Csmul ⟨F.mover w, F.mover_mem w⟩ w i
    rw [← this]
    exact congrArg (C · i) (F.mover_smul w)
  let σ : ZMod (p ^ n) → S'.H →ₜ* S'.H := fun k => S'.levelConjugationHom S' (s k : 𝔾 p) (conj_mem (s k))
  have hσU : ∀ k, ∀ a ∈ S'.U, σ k a ∈ S'.U := fun k a ha => by
    rw [Lev.mem_U, Lev.art_conjH_eq_conj_art S' S' (conj_mem (s k)) (fun w => S.smul_mem_iff (s k).2), show S'.art a = 1 from ha, map_one]
  have calc_loc : ∀ (i : Fin N) (b : S'.H),
      S'.mapH S l.le (S'.part (W i) (∏ k, σ k b)) = ∏ v : S.primes, S.part {v} (S'.mapH S l.le b) ^ C v.1.place i := by
    intro i
    suffices hh : ((S'.mapH S l.le).comp (S'.part (W i))).toMonoidHom.comp (∏ k, (σ k).toMonoidHom) =
        ∏ v : S.primes, ((S.part {v}).comp (S'.mapH S l.le)).toMonoidHom ^ C v.1.place i by
      intro b
      have h := DFunLike.congr_fun hh b
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply] at h
      exact h
    refine S'.hom_ext fun w hw a ha => ?_
    · simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.finsetProd_apply, MonoidHom.pow_apply, map_prod]
      show ∏ k, S'.mapH S l.le (S'.part (W i) (σ k (S'.loc w a))) = ∏ v : S.primes, S.part {v} (S'.mapH S l.le (S'.loc w a)) ^ C v.1.place i
      rw [S'.levelNormHom_loc S l.le hw ha.2]
      have one : ∀ v : S.primes, S.part {v} (S.loc w a) = if v.1 = F.prime w then S.loc w a else 1 := fun v => by
        refine S.ext_proj fun z => ?_
        rw [S.proj_part]
        by_cases hz : z = v
        · subst hz
          rw [if_pos (Set.mem_singleton z)]
          split_ifs with e
          · rfl
          · rw [map_one]; exact S.proj_incl_of_ne e _
        · rw [if_neg (fun e => hz (Set.mem_singleton_iff.1 e))]
          split_ifs with e
          · exact (S.proj_incl_of_ne (fun e' => hz (Subtype.ext (e'.trans e.symm))) _).symm
          · rw [map_one]
      simp only [one, ite_pow, one_pow]
      rw [Fintype.prod_eq_single ⟨F.prime w, S.prime_mem_primes.2 hw⟩ fun v nv => if_neg fun e => nv (Subtype.ext e), if_pos rfl]
      dsimp only
      rw [← Cprime, show C w i = _ from rfl, ← Finset.prod_const, Finset.prod_filter]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hkw : ((s k : F.G) : 𝔾 p) • w ∈ S' := (S.smul_mem_iff (s k).2).2 hw
      show S'.mapH S l.le (S'.part (W i) (S'.levelConjugationHom S' _ _ (S'.loc w a))) = _
      rw [S'.levelConjugationHom_loc S' _ hw ha.2]
      have part_loc : S'.part (W i) (S'.loc (((s k : F.G) : 𝔾 p) • w) ((s k : F.G) * a * ((s k : F.G) : 𝔾 p)⁻¹)) =
          if (⟨F'.prime (((s k : F.G) : 𝔾 p) • w), S'.prime_mem_primes.2 hkw⟩ : S'.primes) ∈ W i
          then S'.loc (((s k : F.G) : 𝔾 p) • w) ((s k : F.G) * a * ((s k : F.G) : 𝔾 p)⁻¹) else 1 := by
        refine S'.ext_proj fun z => ?_
        rw [S'.proj_part]
        by_cases hz : z = ⟨F'.prime (((s k : F.G) : 𝔾 p) • w), S'.prime_mem_primes.2 hkw⟩
        · subst hz; split_ifs <;> simp
        · have : S'.proj z (S'.loc (((s k : F.G) : 𝔾 p) • w) ((s k : F.G) * a * ((s k : F.G) : 𝔾 p)⁻¹)) = 1 :=
            S'.proj_incl_of_ne (fun e => hz (Subtype.ext e)) _
          split_ifs <;> simp [this]
      rw [part_loc]
      by_cases hW : (⟨F'.prime (((s k : F.G) : 𝔾 p) • w), S'.prime_mem_primes.2 hkw⟩ : S'.primes) ∈ W i
      · rw [if_pos hW, if_pos fun _ => hW, S'.levelNormHom_loc S l.le hkw (conj_mem _ _ ha.2), S.loc_smul (s k).2]
      · rw [if_neg hW, if_neg fun f => hW (f hkw), map_one]
  have key : ∀ (i : Fin N) (u v : S.primes), C u.1.place i = C v.1.place i := fun i u v => by
    refine Int.ofNat_inj.1 (connected hS (fun v : S.primes => (C v.1.place i : ℤ)) (fun a ha => ?_) u v)
    obtain ⟨c, hc, hac⟩ := S.exists_prod_loc a
    have hc' : ∀ v : S.primes, c v ^ p ^ n ∈ F'.G := fun v => by
      refine (hk ⟨c v ^ p ^ n, pow_mem (hc v).2 _⟩).2 ?_
      rw [show (⟨c v ^ p ^ n, pow_mem (hc v).2 _⟩ : F.G) = ⟨c v, (hc v).2⟩ ^ p ^ n from rfl, φpow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hx : S'.mapH S l.le (∏ v : S.primes, S'.loc v.1.place (c v ^ p ^ n)) = a ^ p ^ n := by
      rw [hac, map_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [S'.levelNormHom_loc S l.le (S.mem_primes.1 v.2) (hc' v)]
      exact map_pow (S.locHom v.1.place) ⟨c v, hc v⟩ (p ^ n)
    obtain ⟨b, hb, hba⟩ := exists_unit_norm l.le hS' hφ hk (x := ∏ v : S.primes, S'.loc v.1.place (c v ^ p ^ n))
      (hx ▸ pow_mem ha _)
    have fin := hf.isOfFinOrder hU he (t := (S'.toTor S N l.le) (S'.torusElementOfFamily I (∏ k, σ k b))) ?_ i
    · change IsOfFinOrder (S.art (S'.mapH S l.le (S'.part (W i) (∏ k, σ k b)))) at fin
      rw [calc_loc, hba, hx] at fin
      simp only [map_pow, ← pow_mul, mul_comm (p ^ n)] at fin
      simp only [pow_mul, Finset.prod_pow, map_pow] at fin
      simpa only [zpow_natCast] using fin.of_pow (pow_ne_zero n (NeZero.ne p))
    · have := hle (Ideal.subset_span ⟨_, ⟨∏ k, σ k b, prod_mem fun k _ => hσU k b hb, rfl⟩, rfl⟩)
      rw [Ideal.mem_comap, map_sub, map_one, push_of] at this
      exact this
  obtain ⟨w₀, hw₀, g, gw, hg⟩ : ∃ w ∈ S, ∃ g : F.G, ↑g ∈ w.D ∧ bar ψ g ≠ 0 := by
    by_contra! hno
    refine h0 (eq_zero_of_van hU ⟨fun a b => ?_, fun a ha => ?_⟩ fun w hw g => hno w hw g)
    · simp only [bar, hψ.1, map_add]
    · simp only [bar, hψ.2 a ha, map_zero]
  have hone : ∀ k, F'.prime (((s k : F.G) : 𝔾 p) • w₀) = F'.prime w₀ := fun k => by
    obtain ⟨j, hj⟩ := gen g hg k
    refine F'.prime_eq_iff.2 ⟨((s k * (g ^ j)⁻¹ : F.G) : 𝔾 p), (hk _).2 ?_, ?_⟩
    · rw [hφ.1, φinv, hs, hj, add_neg_cancel]
    · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_smul]
      rw [Place.mem_D.1 (inv_mem (pow_mem gw j))]
  intro u v
  refine Finset.ext fun i => ?_
  let z₀ : S.primes := ⟨F.prime w₀, S.prime_mem_primes.2 hw₀⟩
  let u₀ : S'.primes := ⟨F'.prime w₀, S'.prime_mem_primes.2 hw₀⟩
  suffices H : ∀ u : S'.primes, i ∈ I u ↔ i ∈ I u₀ from (H u).trans (H v).symm
  intro u
  have hu : u.1.place ∈ S := S'.mem_primes.1 u.2
  have hCu : C u.1.place i = C w₀ i := by
    rw [Cprime u.1.place, Cprime w₀]
    exact key i ⟨F.prime u.1.place, S.prime_mem_primes.2 hu⟩ z₀
  have hs0 : F'.prime (((s 0 : F.G) : 𝔾 p) • u.1.place) = u.1 :=
    (F'.prime_smul ((hk _).2 (hs 0))).trans (F'.prime_place _)
  constructor
  · intro hi
    by_contra hn
    have z : C w₀ i = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun k _ f =>
      hn (by simpa only [W, Set.mem_ofPred_eq, hone k] using f ((S.smul_mem_iff (s k).2).2 hw₀)))
    have pos : 0 < C u.1.place i := Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => by
      simpa only [W, Set.mem_ofPred_eq, hs0] using hi⟩⟩
    omega
  · intro hi
    have full : C w₀ i = Fintype.card (ZMod (p ^ n)) := by
      rw [← Finset.card_univ]
      exact congrArg Finset.card (Finset.filter_true_of_mem fun k _ _ => by simpa only [W, Set.mem_ofPred_eq, hone k] using hi)
    have := (Finset.card_eq_iff_eq_univ _).1 (hCu.trans full)
    have h1 := (Finset.mem_filter.1 ((Finset.ext_iff.1 this 0).2 (Finset.mem_univ _))).2 ((S.smul_mem_iff (s 0).2).2 hu)
    simpa only [W, Set.mem_ofPred_eq, hs0] using h1

theorem hypU_of_large {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} (hS : S.Large) : S.HasSplitArtinAndInjectiveUnits := hypU_of_full hS.toFull

end levels
end ArtinAllFieldsProofs.UnitKernelRegularity
