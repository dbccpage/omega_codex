import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Sheet.LevelChange₄
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N n : ℕ} {O R R' : Type}
  [CommRing O] [IsCoef p O] [CommRing R] [CommRing R']

variable (S) in
def dn (x : Pt O (T.Tor N) R) : Pt O (S.Tor N) R := x.pull (S.toTor T N le_rfl)
def rho (le : S ≤ T) (N : ℕ) : T.Tor N →ₜ* S.Tor N := torMap N (S.sec.comp ((Fld.Lev.lower le).comp T.art))
def up (le : S ≤ T) (y : Pt O (S.Tor N) R) : Pt O (T.Tor N) R := y.pull (rho le N)
def dl (x : Pt O (T.Tor N) R) (i : Fin N) : T.H →* Rˣ := x.chr.comp (T.emb i).toMonoidHom

variable (hS : S.HasSplitArtinAndInjectiveUnits) (hT : T.HasSplitArtinAndInjectiveUnits) (le : S ≤ T) {x : Pt O (T.Tor N) R} {y : Pt O (S.Tor N) R} {J : Ideal R}

theorem delta_apply₂ (i a) : dl x i a = x.chr (T.emb i a) := rfl
theorem dl_dn_eq_dl_mapH (i a) : dl (dn S x) i a = dl x i (S.mapH T le_rfl a) := by simp [delta_apply₂, dn]
theorem delta_up (i a) : dl (up le y) i a = dl y i (S.sec (Fld.Lev.lower le (T.art a))) := by simp [delta_apply₂, up, rho]
theorem dn_map (g : R →+* R') : dn S (x.map g) = (dn S x).map g := rfl

theorem chr_eq (x : Pt O (T.Tor N) R) (t) : x.chr t = ∏ i, dl x i (t i) := by
  simp only [delta_apply₂, ← map_prod]
  exact congrArg _ (Finset.univ_prod_mulSingle t).symm

theorem sub_pull_mem_of_delta {φ : T.Tor N →ₜ* T.Tor N} (h : ∀ i a, (dl x i a : R) - dl (x.pull φ) i a ∈ J) (μ) : x μ - x.pull φ μ ∈ J := by
  have := Pt.pull_sub_mem x (φ := .id _) (ψ := φ) (J := J) (fun t => by
    rw [← Pt.chr_pull x φ, ← Ideal.Quotient.eq, chr_eq, chr_eq]
    simp only [Units.coe_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => Ideal.Quotient.eq.2 (h i _)) μ
  rwa [Pt.pull_id] at this

theorem dl_sub_dl_mem_of_mem_comap {i a b} (h : of O (T.emb i (a / b)) - 1 ∈ J.comap x) : (dl x i a : R) - dl x i b ∈ J := by
  rw [Ideal.mem_comap, map_sub, map_one, ← Pt.coe_chr, ← delta_apply₂] at h
  simpa [sub_mul, div_eq_mul_inv] using J.mul_mem_right (dl x i b : R) h

theorem unr_map (hu : T.Unr S x) (g : R →+* R') : T.Unr S (x.map g) := fun w hw a ha i => Units.ext (by simp [hu w hw a ha i])

theorem dl_up_loc_eq_chr_glob {w : Place p} (hw : w ∈ T) (g : F.G) (hg : ↑g ∈ w.D) (i) : dl (up le y) i (T.loc w g) = y.chr (S.glob i (S.toCl g)) := by
  rw [delta_up, T.artin_loc hw g hg, Sd.lower_toCl]; rfl

theorem unr_up (y : Pt O (S.Tor N) R) : T.Unr S (up le y) := fun w hw g hg i => by
  rw [← delta_apply₂]
  by_cases hT : w ∈ T
  swap; · rw [T.loc_of_not_mem hT, map_one]
  by_cases m : g ∈ w.D ⊓ F.G
  · rw [dl_up_loc_eq_chr_glob le hT ⟨g, m.2⟩ m.1, show S.toCl ⟨g, m.2⟩ = 1 from toCl_inertia hw hg, map_one, map_one]
  · rw [T.loc_of_not_mem_D m, map_one]

theorem IU_le_ker_up (y : Pt O (S.Tor N) R) (i) : T.GlobalCharacterIdeal O i ≤ RingHom.ker (up le y) :=
  IU_le_ker_iff.2 fun a ha => by rw [← delta_apply₂, delta_up, T.mem_U.1 ha]; simp

theorem centre_eq [IsLocalRing R] {x' : Pt O (T.Tor N) R} (h : ∀ μ, x μ - x' μ ∈ maximalIdeal R) : x.centre = x'.centre := by
  ext μ
  simp only [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem (I := maximalIdeal R), Ideal.Quotient.eq.2 (h μ)]

theorem down_zeta' {e} (h : BaseChange₃.down le T.zeta = e * S.zeta) : ∃ a b, BaseChange₃.down le T.zeta' = e * S.zeta' + a * S.zeta + b * p := by
  obtain ⟨k, hk, hq⟩ := F.q_spec
  obtain ⟨c, hc⟩ : p ∣ F.q := hq ▸ dvd_pow_self p hk.ne'
  let u := Pt.univ ℤ_[p] S.LevelClassGroup
  have h1 : BaseChange₃.down le T.zeta' = S.int (u.taylor (BaseChange₃.down le T.zeta)) F.dε := by
    refine (apply_zetaMul isFn_dε (u.pull (Fld.Lev.lower le))).trans ?_
    rw [← int_lower isFn_dε le]
    exact congrArg (S.int · F.dε) (RingHom.congr_fun (u.taylor_pull (Fld.Lev.lower le)) T.zeta).symm
  rw [h, mul_comm, u.taylor.map_mul, int_dε_mul, Pt.aug_taylor, Pt.aug_taylor, hc, Nat.cast_mul] at h1
  generalize S.int (u.taylor e) F.dε = d at h1
  refine ⟨d, c * S.zeta' * d, h1.trans ?_⟩
  change S.zeta' * e + (S.zeta + p * c * S.zeta') * d = _
  ring

include hT in
theorem rat_up (i j μ) : rat (up le y) i j μ = rat y i j (BaseChange₃.down le μ) := by
  suffices rat (up le y) i j = (rat y i j).pull (Fld.Lev.lower le) by rw [this]; rfl
  rw [rat, rat, ← Pt.zp_pull_comm, up, Pt.pull_pull, Pt.pull_pull]
  congr 2
  exact ContinuousMonoidHom.ext fun c => by
    simp only [ContinuousMonoidHom.comp_toFun, Sd.glob_div, map_div, rho, torMap_emb, hT.artin_section]

include hS
theorem up_dn (hu : T.Unr S x) (hJ : T.eis O N ≤ J.comap x) (μ) : x μ - up le (dn S x) μ ∈ J := by
  have h (i a) : (dl x i a : R) - dl (up le (dn S x)) i a ∈ J := by
    rw [delta_up, dl_dn_eq_dl_mapH]
    refine dl_sub_dl_mem_of_mem_comap (hu.sub_one_mem le hJ i ?_)
    rw [map_div, map_div, div_eq_one]
    exact ((S.map_art_mapH_eq_art le _).trans (hS.artin_section _)).symm
  rw [up, dn, Pt.pull_pull] at h ⊢
  exact sub_pull_mem_of_delta h μ

theorem dn_up (hJ : ∀ i, S.GlobalCharacterIdeal O i ≤ J.comap y) (μ) : y μ - dn S (up le y) μ ∈ J := by
  have h (i a) : (dl y i a : R) - dl (dn S (up le y)) i a ∈ J := by
    rw [dl_dn_eq_dl_mapH, delta_up]
    refine dl_sub_dl_mem_of_mem_comap (augIdeal_le.1 (hJ i) _ ⟨_, S.mem_U.2 ?_, rfl⟩)
    rw [map_div, div_eq_one, hS.artin_section]
    exact (S.map_art_mapH_eq_art le _).symm
  rw [up, dn, Pt.pull_pull] at h ⊢
  exact sub_pull_mem_of_delta h μ

include hT le
theorem exists_unit (hu : T.Unr S x) {a} (ha : a ∈ S.U) : ∃ b ∈ T.U, T.kummerClass b = S.kummerClass a ∧ ∀ i, dl x i b = dl (dn S x) i a := by
  obtain ⟨b, hb, rfl, hk, hI⟩ := BaseChange₃.exists_unit_level hS hT le ha
  refine ⟨b, hb, hk, fun i => ?_⟩
  rw [dl_dn_eq_dl_mapH, ← T.prod_incl_proj b]
  simp only [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨g, hg⟩ := toCl_surjective _ _ (T.proj v b)
  have e : T.incl v (T.proj v b) = T.loc v.1.place g := by rw [T.loc_place, cl_coe, hg]
  rw [e, T.levelNormHom_loc S _ (T.mem_primes.1 v.2) g.2.2]
  by_cases hv : v.1.place ∈ S
  · rw [S.levelNormHom_loc T _ hv g.2.2]
  obtain ⟨τ, hτ, h⟩ := hI v hv
  rw [Fld.Lev.part, T.lift_eq_prod, Fintype.prod_eq_single v (by intro u hu; simp [hu]), if_pos (Set.mem_singleton v)] at h
  rw [← e, h, S.loc_of_not_mem hv, map_one, map_one]
  exact hu _ hv τ hτ i

variable [IsLocalRing R] (hx : T.Near x) (hu : T.Unr S x)

omit hS hT le in
theorem link_of_zeta {ℓ : Fin N → Fin N → Ideal S.Λ} (h : S.IsSeed ℓ) {i j} (lt : i < j) (hz : S.zeta ∈ ℓ i j) : S.IsLink (ℓ i j) := by
  obtain ⟨k, -, l, u⟩ := h j (by omega)
  rwa [u i lt hz]

include hx hu
theorem ratios_eq (i j) : T.ratios x.centre i j = (S.ratios (dn S x).centre i j).comap (BaseChange₃.down le) :=
  congrFun₂ (hx.lower hS hT le hu).2.1 i j

theorem spares {i j} (lt : i < j) (hz : T.zeta ∈ T.ratios x.centre i j) : BaseChange₃.Spares S T (S.ratios (dn S x).centre i j) := fun w hw _ => by
  rw [← BaseChange₃.collides_down le, ← ratios_eq hS hT le hx hu]
  exact (link_of_zeta hx.seed.seed lt hz).free w hw

theorem exists_isT_up (h₀ : S.Near (dn S x)) {j a} (ha : S.IsChartUnit (dn S x).centre j a) : ∃ b, T.IsChartUnit x.centre j b ∧ dl x j b = dl (dn S x) j a := by
  obtain ⟨b, hb, hk, e⟩ := exists_unit hS hT le hu ha.1
  refine ⟨b, ⟨hb, fun i lt hz => ?_⟩, e j⟩
  have sp := spares hS hT le hx hu lt hz
  rw [ratios_eq hS hT le hx hu] at hz ⊢
  rw [BaseChange₃.zeta_mem_down le sp] at hz
  rw [hk, BaseChange₃.dzeta_mem_down (link_of_zeta h₀.seed.seed lt hz).toIsZero le sp (BaseChange₃.isKummer_kummerClass_of_hypU hS ha.1).1]
  exact ha.2 i lt hz

theorem linkIdeal_le (hJ : T.eis O N ≤ J.comap x) (h : (T.linkIdeal x.centre).map x ≤ J) : (S.linkIdeal (dn S x).centre).map (dn S x) ≤ J := by
  refine map_linkIdeal_le.2 fun i j lt hz => ?_
  obtain ⟨e, he, hs⟩ := BaseChange₃.exists_euler le
  obtain ⟨a, b, he'⟩ := down_zeta' le he
  have hz' : T.zeta ∈ T.ratios x.centre i j := by
    rw [ratios_eq hS hT le hx hu, Ideal.mem_comap, he]; exact Ideal.mul_mem_left _ _ hz
  have u : IsUnit (rat (dn S x) i j e) := not_not.1 ((hs _ inferInstance).2 (spares hS hT le hx hu lt hz'))
  have k (μ) (m : rat x i j μ ∈ J) : rat (dn S x) i j (BaseChange₃.down le μ) ∈ J := by
    rw [← rat_up hT]; exact (Submodule.sub_mem_iff_right J m).1 (up_dn hS le hu hJ _)
  obtain ⟨h1, h2⟩ := (map_linkIdeal_le.1 h i j lt hz').imp (k _) (k _)
  rw [he, map_mul, J.unit_mul_mem_iff_mem u] at h1
  simp only [he', map_add, map_mul, map_natCast] at h2
  rw [J.add_mem_iff_left (J.mul_mem_left _ (by simpa using hJ p_mem_eis)), J.add_mem_iff_left (J.mul_mem_left _ h1), J.unit_mul_mem_iff_mem u] at h2
  exact ⟨h1, h2⟩

end ArtinAllFields.Sheet.LevelChange₄
