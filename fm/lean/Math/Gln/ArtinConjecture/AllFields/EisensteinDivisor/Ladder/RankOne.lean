import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.LinkContinuity
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.Topology
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Chart
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.BaseChange.Artin.UniversalTwist
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.FlagAlgebra
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFields.RankOneLadder
open ArtinSoluble

theorem isCont_linearMap {A T X Y : Type} [CommRing A] [TopologicalSpace T] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] {f : T → X} (h : IsCont A f) (L : X →ₗ[A] Y) : IsCont A fun t => L (f t) := by
  obtain ⟨N, hN, hm, hc⟩ := h
  refine ⟨N.map L, hN.map L, fun t => Submodule.mem_map_of_mem (hm t), fun k t => ?_⟩
  filter_upwards [hc k t] with t' ht'
  rw [← map_sub, ← Submodule.map_smul'']
  exact Submodule.mem_map_of_mem ht'

theorem symbolIdeal_le_of_equiv {A G ι ι' R Ω : Type} [Group G] [TopologicalSpace G] [MulAction G Ω]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [CommRing A] [CommRing R] [Algebra A R]
    (ρ : MatRep G ι R) (ρ' : MatRep G ι' R) (e : ι' ≃ ι) (h : ∀ g i j, ρ' g i j = ρ g (e i) (e j))
    (J : Set G) (Z : Set Ω) : ρ'.symbolIdeal A J Z ≤ ρ.symbolIdeal A J Z := by
  refine le_sInf ?_
  rintro I ⟨M, _, _, _, _, b, hb, hspan, rfl⟩
  refine sInf_le ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, fun t i => b t (e i), ?_, ?_, rfl⟩
  · have hb' : IsSymbol A (ρ.tensor M) J Z b := hb
    show IsSymbol A (ρ'.tensor M) J Z _
    refine ⟨fun z z' hz => funext fun i => by simp [hb'.zero z z' hz],
      fun z hz z' hz' z'' hz'' => funext fun i => congrFun (hb'.add z hz z' hz' z'' hz'') (e i),
      fun g z z' => funext fun i => ?_, fun z hz g hg => funext fun i => by simp [hb'.unr z hz g hg], fun z hz => ?_⟩
    · rw [congrFun (hb'.equiv g z z') (e i)]
      show mvec (ρ g) _ _ = mvec (ρ' g) _ _
      simp only [mvec, h]
      exact (Equiv.sum_comp e fun j => ρ g (e i) j • b (z, z') j).symm
    · exact isCont_linearMap (hb'.cont z hz) (LinearMap.funLeft A M e)
  · rw [← hspan]
    congr 1
    ext m
    constructor
    · rintro ⟨t, i, rfl⟩; exact ⟨t, e i, rfl⟩
    · rintro ⟨t, i, rfl⟩; exact ⟨t, e.symm i, by simp⟩

theorem symbolIdeal_equiv {A G ι ι' R Ω : Type} [Group G] [TopologicalSpace G] [MulAction G Ω]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [CommRing A] [CommRing R] [Algebra A R]
    (ρ : MatRep G ι R) (ρ' : MatRep G ι' R) (e : ι' ≃ ι) (h : ∀ g i j, ρ' g i j = ρ g (e i) (e j))
    (J : Set G) (Z : Set Ω) : ρ'.symbolIdeal A J Z = ρ.symbolIdeal A J Z :=
  le_antisymm (symbolIdeal_le_of_equiv ρ ρ' e h J Z)
    (symbolIdeal_le_of_equiv ρ' ρ e.symm (fun g i j => by simp [h]) J Z)

end ArtinAllFields.RankOneLadder


namespace ArtinAllFields.RankOneLadder
open ArtinSoluble ArtinAllFields IsLocalRing Iwasawa
open ArtinAllFields.EisensteinLadder.FlagFilling.LinkContinuity
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O A R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [IsArtinianRing R] [iA : Algebra A R]

theorem local_pull {B Γ Δ : Type} [CommRing B] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]
    (u : Pt O Γ B) [h : IsLocalHom u] (φ : Δ →ₜ* Γ) : IsLocalHom (u.pull φ) := by
  refine ⟨fun μ k => ?_⟩
  have := (h.1 (push O φ μ) k).map (aug O Γ)
  rw [aug_push] at this
  exact (unit_iff _).1 this

theorem local_zp' {B Γ : Type} [CommRing B] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (u : Pt O Γ B) [IsLocalHom u] :
    IsLocalHom u.zp := by
  simpa only [Pt.pull_id] using isLocalHom_pull_zp u (.id Γ)

theorem isRep_char {T : F.Lev} (hp : (p : R) ∈ maximalIdeal R) (y : Pt O T.LevelClassGroup R) (y₀ : Pt O T.LevelClassGroup A)
    [hl : IsLocalHom y₀] (e : ∀ μ, ¬ IsUnit (y μ - algebraMap A R (y₀ μ))) (ρ : MatRep F.G Unit R)
    (hρ : ∀ g, ρ g () () = (y.chr (T.toCl g) : R)) : ρ.IsRep A T.set := by
  have pA : (p : A) ∈ maximalIdeal A := by simpa using map_nonunit y₀ _ (PComplete.mem_maximalIdeal p (Iwasawa O T.LevelClassGroup))
  let := y.toAlgebra
  have : IsLocalHom (Pt.univ O T.LevelClassGroup) := ⟨fun a h => h⟩
  have key : ρ.IsRep (Iwasawa O T.LevelClassGroup) T.set :=
    (C.selIdeal_eq (W := ℤ_[p]) (A := Iwasawa O T.LevelClassGroup) F.le T.isLevel (Pt.univ O T.LevelClassGroup).zp (local_zp' _) (ρ := ρ)
      fun g => by rw [hρ, ← Pt.character_padicIntPoint]; rfl).1
  exact ⟨pA, fun i j => ArtinAllFields.EisensteinLadder.FlagFilling.ScalarSelmerTopology.isCont_of_sub iA hp y y₀ e _ (key.cont i j), key.unr⟩

theorem selIdeal_char {T : F.Lev} (hp : (p : R) ∈ maximalIdeal R) (y : Pt O T.LevelClassGroup R) (y₀ : Pt O T.LevelClassGroup A)
    [hl : IsLocalHom y₀] (e : ∀ μ, ¬ IsUnit (y μ - algebraMap A R (y₀ μ))) (ρ : MatRep F.G Unit R)
    (hρ : ∀ g, ρ g () () = (y.chr (T.toCl g) : R)) :
    ρ.selmerDetIdeal A T.set (T.set \ E.P) = Ideal.span {y.zp T.zeta} := by
  have pA : (p : A) ∈ maximalIdeal A := by simpa using map_nonunit y₀ _ (PComplete.mem_maximalIdeal p (Iwasawa O T.LevelClassGroup))
  have : PComplete p A := .of_mem (maximalIdeal _) pA
  have hrep : ρ.IsRep A T.set := isRep_char hp y y₀ e ρ hρ
  have co : IsAdicComplete (maximalIdeal R) R := complete_of_nilpotent ((isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›)
  let η := y.chr / (y₀.map (algebraMap A R)).chr
  have one (a : T.LevelClassGroup) : (η a : R) - 1 ∈ maximalIdeal R := by
    rw [← Ideal.mul_unit_mem_iff_mem _ ((y₀.map (algebraMap A R)).chr a).isUnit, sub_mul, ← Units.val_mul, MonoidHom.div_apply, div_mul_cancel, one_mul]
    exact e (of O a)
  let alg := (Pt.ofChr (algebraMap A R) η).toAlgebra
  have : IsScalarTower A (Iwasawa A T.LevelClassGroup) R := .of_algebraMap_eq fun a => (Pt.ofChr_algebraMap _ a).symm
  have : IsLocalHom (algebraMap A (Iwasawa A T.LevelClassGroup)) := ⟨fun a u => by simpa using u.map (aug A T.LevelClassGroup)⟩
  have : CA.IsCNL (Iwasawa A T.LevelClassGroup) := {}
  have hy : IsLocalHom y₀.taylor := ⟨fun μ u => hl.1 μ (Pt.aug_taylor y₀ μ ▸ u.map (aug A T.LevelClassGroup))⟩
  have hz : y₀.taylor.map (algebraMap (Iwasawa A T.LevelClassGroup) R) = y := by
    have : y₀.taylor.map (algebraMap _ R) = (y₀.map (algebraMap A R)).twist η := RingHom.ext fun μ => by
      rw [Pt.twist_apply, Pt.taylor_map, Pt.map_apply, Pt.map_apply, Pt.ofChr_mapCoeff]; rfl
    rw [this]
    refine (Pt.ext_of_sub_mem (maximalIdeal R) hp (fun μ => ?_) (by rw [Pt.chr_twist _ ⟨_, co, hp, one⟩]; exact (mul_div_cancel _ _).symm)).symm
    rw [← sub_sub_sub_cancel_right _ _ (y₀.map (algebraMap A R) μ)]
    exact sub_mem (e μ) (Pt.twist_sub_mem _ one μ)
  have hsel := (C.selIdeal_eq (W := ℤ_[p]) (A := Iwasawa A T.LevelClassGroup) F.le T.isLevel y₀.taylor.zp (local_zp' _) (ρ := ρ)
    fun g => by rw [hρ, ← hz, ← Pt.character_padicIntPoint]; rfl).2
  rw [MatRep.IsRep.selmerDetIdeal_extend (Iwasawa A T.LevelClassGroup) hrep (IsBalanced.xi F.le T.isLevel)] at hsel
  rw [hsel]
  conv_rhs => rw [← hz]
  rfl

end ArtinAllFields.RankOneLadder


namespace ArtinAllFields.RankOneLadder
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] {S : F.Lev}

theorem artin_section₂ (hU : S.HasSplitArtinAndInjectiveUnits) (c : S.LevelClassGroup) : S.art (S.sec c) = c :=
  Classical.epsilon_spec (p := fun s : S.LevelClassGroup →ₜ* S.H => ∀ c, S.art (s c) = c) hU.split c

theorem chr_emb_eq (hU : S.HasSplitArtinAndInjectiveUnits) (x : Pt O (S.Tor 1) R) (h : (S.GlobalCharacterIdeal O 0).map x ≤ ⊥) {a : S.H} {c : S.LevelClassGroup}
    (e : S.art a = c) : x.chr (S.emb 0 a) = x.chr (S.glob 0 c) := by
  have m : a / S.sec c ∈ S.U := by
    show S.art (a / S.sec c) = 1
    rw [map_div, e, artin_section₂ hU, div_self']
  have k := Ideal.mem_bot.1 (ArtinAllFields.Sheet.map_globalCharacterIdeal_le_iff.1 h _ m)
  rw [sub_eq_zero, Units.val_eq_one, map_div, map_div, div_eq_one] at k
  exact k

theorem chr_loc_eq (hU : S.HasSplitArtinAndInjectiveUnits) (x : Pt O (S.Tor 1) R) (h : (S.GlobalCharacterIdeal O 0).map x ≤ ⊥) {w : Place p} (hw : w ∈ S)
    (g : F.G) (hg : (g : 𝔾 p) ∈ w.D) : x.chr (S.emb 0 (S.loc w g)) = x.chr (S.glob 0 (S.toCl g)) :=
  chr_emb_eq hU x h (S.artin_loc hw g hg)

theorem map_IU_zero_le_bot_of_on {Th : Theory E O} (P : Th.ComplexesTheorems) (hS : S.Large) [IsLocalRing R] {x : Pt O (S.Tor 1) R} (h : Th.IsPointOfSheet x) :
    (S.GlobalCharacterIdeal O 0).map x ≤ ⊥ := by
  rw [← h.eq_bot, (P.one hS x h.near).2.1]
  exact Ideal.map_mono le_sup_left

theorem p_mem_maximal [IsLocalRing R] {N : ℕ} {x : Pt O (S.Tor N) R} (h : S.Near x) : (p : R) ∈ maximalIdeal R := by
  have := h.complete
  have le : (S.eis O N).map x ≤ maximalIdeal R :=
    (IsAdicComplete.le_jacobson_bot _).trans (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  simpa using le (Ideal.mem_map_of_mem x (Fld.Lev.eis_le_iff.1 le_rfl).1)

theorem eq_one_of_mem_clKer {M : Type} [CommGroup M] (η : F.G →* M) (hc : IsClosed (η.ker : Set F.G))
    {m : ℕ} (hm : ∀ g, η g ^ p ^ m = 1) (hu : ∀ g ∈ inertiaOff F.G S.set, η g = 1) {g : F.G}
    (hg : g ∈ clKer F.G S.set) : η g = 1 := by
  by_contra hne
  have : IsClosed (F.G : Set (𝔾 p)) := F.K.isClosed
  have : CompactSpace F.G := isCompact_iff_compactSpace.1 this.isCompact
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F.G)
    (U := (fun w => g * w) ⁻¹' (η.ker : Set F.G)ᶜ) (hc.isOpen_compl.preimage (continuous_const_mul g))
    (by simpa [MonoidHom.mem_ker] using hne)
  have comm : commutator F.G ≤ η.ker := Abelianization.commutator_subset_ker η
  have mem : g ∈ η.ker ⊔ W.toSubgroup := by
    refine (Subgroup.mem_sInf.1 hg) _ ⟨Subgroup.isOpen_mono le_sup_right W.isOpen', comm.trans le_sup_left, ⟨m, fun x => ?_⟩, fun w hw x hx => ?_⟩
    · exact Subgroup.mem_sup_left (by rw [MonoidHom.mem_ker, map_pow, hm])
    · exact Subgroup.mem_sup_left (hu x ⟨w, hw, hx⟩)
  obtain ⟨a, ha, w, hw, e⟩ := Subgroup.mem_sup_of_normal_right.1 mem
  exact hW (inv_mem hw) (by show g * w⁻¹ ∈ η.ker; rwa [← e, mul_inv_cancel_right])

theorem eq_one_of_local {M : Type} [CommGroup M] (hU : S.HasSplitArtinAndInjectiveUnits) (η : F.G →* M) (hk : ∀ g ∈ clKer F.G S.set, η g = 1)
    (hl : ∀ v ∈ S.primes, ∀ g ∈ Dec v, η g = 1) (g : F.G) : η g = 1 := by
  let η' : S.LevelClassGroup →* M := QuotientGroup.lift (clKer F.G S.set) η hk
  have he (x : F.G) : η' (S.toCl x) = η x := rfl
  have key : η'.comp S.art.toMonoidHom = 1 := S.hom_ext fun w hw a ha => by
    show η' (S.art (S.loc w a)) = 1
    rw [show a = ((⟨a, ha.2⟩ : F.G) : 𝔾 p) from rfl, S.artin_loc hw ⟨a, ha.2⟩ ha.1, he]
    let u : F.G := ⟨F.mover w, F.mover_mem w⟩
    have hv : F.prime w ∈ S.primes := by
      rw [S.mem_primes, ← F.mover_smul]
      exact (S.isLevel.1.stable.smul_mem_iff (F.mover_mem w)).2 hw
    have hd : u * ⟨a, ha.2⟩ * u⁻¹ ∈ Dec (F.prime w) := by
      show F.mover w * a * (F.mover w)⁻¹ ∈ (F.prime w).place.D
      rw [← F.mover_smul]
      exact Place.conj_mem_D_smul.2 ha.1
    simpa [map_mul, map_inv, mul_comm (η u)] using hl _ hv _ hd
  rw [← he, ← artin_section₂ hU (S.toCl g)]
  exact DFunLike.congr_fun key _

theorem mat_zero (P : GPt F 0 R) (g : F.G) : P.mat g 0 0 = P.χ 0 g := by
  simp [GPt.mat, GPt.χ, Gal.toMat, Gal.wt]

theorem loc_zero (P : GPt F 0 R) {up : Bool} {k : Mat 0 R} (hk : IsUni up k) (g : F.G) :
    unipotentConj P.t k (P.x g) = P.x g := by
  have : k = 1 := by
    ext i j
    obtain rfl : i = j := Fin.ext (by omega)
    rw [hk.2, Matrix.one_apply_eq]
  rw [this, one_unipotentConj]

variable {A : Type} [CommRing A] [CA.IsCNL A] [IsLocalRing R] [IsArtinianRing R] [Algebra A R]

theorem χ_eq (hU : S.HasSplitArtinAndInjectiveUnits) (hp : (p : R) ∈ maximalIdeal R) {x : Pt O (S.Tor 1) R} (hx : (S.GlobalCharacterIdeal O 0).map x ≤ ⊥)
    (hc : IsCont A fun g => (x.chr (S.glob 0 (S.toCl g)) : R))
    {P : GPt F 0 R} (hP : IsFlagged S A P) (hab : P.Above x) (g : F.G) :
    P.χ 0 g = x.chr (S.glob 0 (S.toCl g)) := by
  have mul (a b : F.G) : P.χ 0 (a * b) = P.χ 0 a * P.χ 0 b := by
    rw [← mat_zero, ← mat_zero, ← mat_zero, GPt.mat, GPt.mat, GPt.mat, hP.mul, groupMul_y_eq_algebraMul, toMat_orderMul]
    simp [Matrix.mul_apply]
  have one : P.χ 0 1 = 1 := by simp [GPt.χ, hP.one]
  let c : F.G →* Rˣ := x.chr.comp ((S.glob 0).toMonoidHom.comp S.toCl.toMonoidHom)
  let χ : F.G →* Rˣ := MonoidHom.toHomUnits ⟨⟨P.χ 0, one⟩, mul⟩
  let η : F.G →* Rˣ := χ / c
  have eqv (a : F.G) : η a = 1 ↔ P.χ 0 a = x.chr (S.glob 0 (S.toCl a)) := by
    simp [η, χ, c, div_eq_one, Units.ext_iff]
  obtain ⟨m, hm⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have near (a : F.G) : 1 - (η a : R) ∈ maximalIdeal R := by
    rw [← Ideal.mul_unit_mem_iff_mem _ (c a).isUnit, sub_mul, one_mul, ← Units.val_mul,
      show η a * c a = χ a from div_mul_cancel _ _]
    rw [← neg_sub]
    exact neg_mem (hab.diag a 0)
  refine (eqv g).1 (eq_one_of_local hU η (fun a ha => eq_one_of_mem_clKer η ?_ (m := m) (fun b => ?_) (fun b hb => ?_) ha)
    (fun v hv b hb => (eqv b).2 ?_) g)
  · have : (η.ker : Set F.G) = {a | P.χ 0 a = x.chr (S.glob 0 (S.toCl a))} := Set.ext fun a => eqv a
    rw [this]
    exact (hP.cont_y 0 0).isClosed_eq hc
  · have := FlagFilling.pow_sub_one_mem hp (near b) m
    rw [hm, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at this
    exact Units.ext (by simpa using this.symm)
  · refine (eqv b).2 ?_
    have : S.toCl b = 1 := by
      obtain ⟨w, hw, hbw⟩ := hb
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w hw hbw)
    simp [GPt.χ, hP.unr b hb, this]
  · rw [← chr_loc_eq hU x hx (S.mem_primes.1 hv) b hb]
    by_cases wv : Wild v
    · rw [← hab.wild v wv b hb 0, GPt.δ, GPt.loc, loc_zero P (hP.uni v) b]; rfl
    · obtain ⟨k, hk, h⟩ := hab.tame v hv wv
      rw [← (h b hb).2 0, loc_zero P hk b]; rfl

theorem isCont_glob {T : F.Lev} (hp : (p : R) ∈ maximalIdeal R) {y : Pt O (S.Tor 1 × T.LevelClassGroup) R} (hy : y.ContOver A) :
    IsCont A fun g => (y.fst.chr (S.glob 0 (S.toCl g)) : R) := by
  obtain ⟨y₀, hy₀, e⟩ := hy
  let φ : S.LevelClassGroup →ₜ* S.Tor 1 × T.LevelClassGroup := (ContinuousMonoidHom.inl _ _).comp (S.glob 0)
  have := local_pull y₀ φ
  have h := (isRep_char (T := S) hp (y.pull φ) (y₀.pull φ) (fun μ => e _)
    (MatRep.ofChar ((y.pull φ).chr.comp S.toCl.toMonoidHom)) fun g => MatRep.ofChar_apply ..).cont () ()
  simpa [Pt.fst, MatRep.ofChar_apply, φ] using h

theorem selIdeal_eq_span_zp_zeta {T : F.Lev} (le : S ≤ T) (hU : S.HasSplitArtinAndInjectiveUnits) (y : Pt O (S.Tor 1 × T.LevelClassGroup) R)
    (hx : (S.GlobalCharacterIdeal O 0).map y.fst ≤ ⊥) (hp : (p : R) ∈ maximalIdeal R) (hy : y.ContOver A)
    {P : GPt F 0 R} (hP : IsFlagged S A P) (hab : P.Above y.fst)
    (ρ : MatRep F.G (Fin 1) R) (hρ : ∀ g, ρ g = (y.snd.chr (T.toCl g) : R) • P.mat g) :
    ρ.selmerDetIdeal A T.set (T.set \ E.P) = Ideal.span {(y.pull (mulTw le 0)).zp T.zeta} := by
  have hc : IsCont A fun g => (y.fst.chr (S.glob 0 (S.toCl g)) : R) := isCont_glob hp hy
  obtain ⟨y₀, hy₀, e⟩ := hy
  let ρ₁ : MatRep F.G Unit R := MatRep.ofChar ((y.pull (mulTw le 0)).chr.comp T.toCl.toMonoidHom)
  have h₁ (g) : ρ₁ g () () = ((y.pull (mulTw le 0)).chr (T.toCl g) : R) := MatRep.ofChar_apply ..
  have hρ' (g) (i j : Fin 1) : ρ g i j = ρ₁ g () () := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hρ, Matrix.smul_apply, mat_zero, χ_eq hU hp hx hc hP hab, h₁, Pt.chr_pull, smul_eq_mul]
    simp only [Pt.fst, Pt.chr_pull, ← Units.val_mul, ← map_mul]
    congr 2
    simp [mulTw]
    refine congrArg _ ?_
    show toCl F.G S.set g = Cl.map _ _ (toCl F.G T.set g)
    rw [← cl_coe, ← cl_coe]
    exact (Cl.map_cl _ _ g.2).symm
  rw [MatRep.selmerDetIdeal, symbolIdeal_equiv ρ₁ ρ (Equiv.ofUnique _ _) (fun g i j => hρ' g i j)]
  have := local_pull y₀ (mulTw le 0)
  exact selIdeal_char hp (y.pull (mulTw le 0)) (y₀.pull (mulTw le 0)) (fun μ => e _) ρ₁ h₁

end ArtinAllFields.RankOneLadder


namespace ArtinAllFields.RankOneLadder
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinLadder Iwasawa IsLocalRing Fld.Lev
open Polynomial (C X)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {S T : F.Lev}
  {Th : Theory E O}

theorem toCl_eq_one_of_mem_pKer {g : F.G} (hg : (g : 𝔾 p) ∈ EisensteinLadder.pKer S) : S.toCl g = 1 := by
  refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun U ⟨hO, hC, ⟨n, hn⟩, hu⟩ => ?_)
  have mem : (g : 𝔾 p) ∈ U.map F.G.subtype := by
    refine Subgroup.mem_sInf.1 hg _ ⟨⟨?_, ?_, ?_, n, ?_⟩, ?_⟩
    · rw [Subgroup.coe_map]
      exact (F.K.isOpen).isOpenMap_subtype_val _ hO
    · exact Subgroup.map_subtype_le U
    · rintro h hh _ ⟨u, hu', rfl⟩
      refine ⟨⟨h, hh⟩ * u * ⟨h, hh⟩⁻¹, ?_, rfl⟩
      have := U.mul_mem (hC (Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨h, hh⟩ : F.G)) (Subgroup.mem_top u))) hu'
      simpa [commutatorElement_def] using this
    · exact fun h hh => ⟨⟨h, hh⟩ ^ p ^ n, hn ⟨h, hh⟩, rfl⟩
    · intro w hw x hx
      exact ⟨⟨x, hx.2⟩, hu w hw hx.1, rfl⟩
  obtain ⟨u, hu', e⟩ := mem
  exact (Subtype.ext e : u = g) ▸ hu'

theorem galAt_zero (P : Th.ComplexesTheorems) {𝔰 : Ideal (S.𝔸 O (0 + 1))} (h : IsChainPt 𝔰) : GalAt Th 𝔰 := by
  obtain ⟨B, _, _, x₀, hc, rfl, -⟩ := h.seed.exists_chart
  have hpr := (P.isPrime h.large hc).1
  have := hc.noetherian
  have su := Ideal.Quotient.mk_surjective (I := Th.sheet x₀)
  have hloc : IsLocalRing (B ⧸ Th.sheet x₀) := .of_surjective' _ su
  have : IsLocalHom (Ideal.Quotient.mk (Th.sheet x₀)) := .of_surjective _ su
  let x : Pt O (S.Tor (0 + 1)) (B ⧸ Th.sheet x₀) := x₀.map (Ideal.Quotient.mk _)
  have hn : S.Near x := hc.near.map_finite (.of_surjective _ su)
  have on : Th.IsPointOfSheet x := (P.on_map_iff h.large hc.near hn).2 Ideal.mk_ker.ge
  have hU : S.HasSplitArtinAndInjectiveUnits := P.hypU h.large
  have hx : (S.GlobalCharacterIdeal O 0).map x ≤ ⊥ := map_IU_zero_le_bot_of_on P h.large on
  let ι := algebraMap (B ⧸ Th.sheet x₀) (FractionRing (B ⧸ Th.sheet x₀))
  let u : F.G → (B ⧸ Th.sheet x₀)ˣ := fun g => x.chr (S.glob 0 (S.toCl g))
  let ρ : F.G →* Gal.Mat 0 (FractionRing (B ⧸ Th.sheet x₀)) :=
    { toFun := fun g => Matrix.diagonal fun _ => ι (u g)
      map_one' := by simp [u, map_one]
      map_mul' := fun a b => by simp [u, map_mul] }
  have hρ (g) (i j : Fin (0 + 1)) : ρ g i j = ι (u g) := by
    obtain rfl : i = j := Fin.ext (by omega)
    exact Matrix.diagonal_apply_eq _ _
  have char (g) : (ρ g).charpolyRev = 1 - C (ι (u g)) * X := by
    rw [Matrix.charpolyRev, Matrix.det_fin_one]
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply, hρ, smul_eq_mul, Polynomial.X_mul]
  refine ⟨_, FractionRing (B ⧸ Th.sheet x₀), inferInstance, hloc, inferInstance, x, ι, ρ,
    ⟨B, inferInstance, inferInstance, x₀, Ideal.Quotient.mk _, hc, su, Ideal.mk_ker, rfl⟩, x₀.centre_map _,
    IsFractionRing.injective _ _, ?_, fun g hg => ?_, fun w hw φ hφ => ?_, fun w hw g hg => ?_, fun v hv => ?_⟩
  · refine eq_top_iff.2 fun M _ => ?_
    have : M = M 0 0 • ρ 1 := by
      ext i j
      obtain rfl : i = 0 := Fin.ext (by omega)
      obtain rfl : j = 0 := Fin.ext (by omega)
      rw [Matrix.smul_apply, map_one, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · have : u g = 1 := by simp [u, toCl_eq_one_of_mem_pKer hg]
    show Matrix.diagonal _ = _
    simp [this]
  · rw [char, (P.one h.large x hn).2.2 on w hw φ hφ]
    simp [u]
  · rw [char]
    simp [Fld.Lev.locPoly, u, chr_loc_eq hU x hx hw g hg]
  · intro g
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    ext i j
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Matrix.sub_apply,
      Matrix.zero_apply, hρ]
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    have side0 : EisensteinLadder.side (up v) (0 : Fin (0 + 1)) = 0 := Fin.ext (by omega)
    rw [Matrix.algebraMap_matrix_apply, if_pos rfl, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, side0]
    simp only [EisensteinLadder.locChr, u]
    rw [chr_loc_eq hU x hx (S.isLevel.pPlaces_subset hv) _ (g 0).2]

theorem katzXi_zero (P : Th.ComplexesTheorems) (hS : S.Large) (le : S.DeepLE T) : Th.KatzXi S 0 T := by
  intro 𝔰 θ hθ A _ _ R _ _ _ _ y Q hOn hle _ hA _ hQ hab ρ hρ
  have hU : S.HasSplitArtinAndInjectiveUnits := P.hypU hS
  have hx : (S.GlobalCharacterIdeal O 0).map y.fst ≤ ⊥ := map_IU_zero_le_bot_of_on P hS hOn
  obtain ⟨c, hc⟩ := hθ.reduce T le
  have e := hc y (hOn.near.over hle)
  have sup : (⨆ i : Fin (0 + 1), S.GlobalCharacterIdeal O i) = S.GlobalCharacterIdeal O 0 :=
    le_antisymm (iSup_le fun i => by rw [show i = 0 from Fin.ext (by omega)]) (le_iSup (fun i : Fin (0 + 1) => S.GlobalCharacterIdeal O i) 0)
  rw [sup] at e
  have e := Ideal.mem_bot.1 (hx e)
  rw [sub_eq_zero] at e
  rw [e, Fin.prod_univ_one, Ideal.span_singleton_mul_left_unit (c.isUnit.map y)]
  exact (selIdeal_eq_span_zp_zeta le.le hU y hx (p_mem_maximal hOn.near) hA hQ hab ρ hρ).symm

end ArtinAllFields.RankOneLadder

namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))}

theorem partA_zero (P : Th.ComplexesTheorems) : PartA Th 0 := fun h => RankOneLadder.galAt_zero P h

theorem katzXi_zero (P : Th.ComplexesTheorems) (hS : S.Large) (le : S.DeepLE T) : Th.KatzXi S 0 T := RankOneLadder.katzXi_zero P hS le

end ArtinAllFields.EisensteinLadder
