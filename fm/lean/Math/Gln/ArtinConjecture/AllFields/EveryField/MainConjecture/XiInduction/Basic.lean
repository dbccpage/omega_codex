import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Pushforward
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Model
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (t : Bool) {K F : Fld E} [B.Over K.G] {ι R G μ : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] (j : Blk.Unr p →+* R) {x : MatRep K.G ι R} {S : K.Lev} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup μ] [TopologicalSpace μ] [IsFiniteZpModule p μ]

variable (R S) in
def chr {T : F.Lev} (χ : T.LevelClassGroup →ₜ* μ) : F.G →* (𝕀 R (μ × S.LevelClassGroup))ˣ := (univChar _ _).comp ((MonoidHom.inl μ S.LevelClassGroup).comp (χ.comp T.toCl).toMonoidHom)
theorem chr_apply {T : F.Lev} (χ : T.LevelClassGroup →ₜ* μ) (g) : (chr R S χ g).1 = of _ (χ (T.toCl g), 1) := rfl

theorem chr_one {T : F.Lev} {χ : T.LevelClassGroup →ₜ* μ} {g} (h : χ (T.toCl g) = 1) : chr R S χ g = 1 := Units.ext (by rw [chr_apply, h]; exact map_one _)

variable (S x) in
abbrev big {T : F.Lev} (χ : T.LevelClassGroup →ₜ* μ) := kron (rep x (.inr μ S.LevelClassGroup)) (mon K.G (chr R S χ))

theorem big_map {T : F.Lev} (χ : T.LevelClassGroup →ₜ* μ) : (big x S (.id T.LevelClassGroup)).map (push _ (χ.prodMap (.id S.LevelClassGroup))).toRingHom = big x S χ := by
  rw [kron_map, rep_map, mon_map _ _ (η := chr R S χ) fun _ => push_of ..,
    show (χ.prodMap (.id S.LevelClassGroup)).comp (.inr _ _) = .inr _ _ from ContinuousMonoidHom.ext fun _ => Prod.ext (map_one χ) rfl]

theorem exists_open (T : F.Lev) {e} (pow : ∀ z : μ, z ^ p ^ e = 1) : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ χ : T.LevelClassGroup →ₜ* μ, ∀ g ∈ U, ∃ m, chr R S χ ⟨g, m⟩ = 1 := by
  obtain ⟨U, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (F.K.isOpen.isOpenMap_subtype_val _ ((IsFiniteZpModule.isOpen_range_pow T.LevelClassGroup e).preimage T.toCl.continuous)) ⟨(1 : F.G), ⟨1, (map_one _).trans (map_one T.toCl).symm⟩, rfl⟩
  refine ⟨U, fun χ g m => ?_⟩
  obtain ⟨⟨g, hg⟩, ⟨y, k⟩, rfl⟩ := h m
  exact ⟨hg, chr_one ((congrArg χ k.symm).trans ((map_pow χ y _).trans (pow _)))⟩

theorem isCycles_inc_utw_cnd (π : S.LevelClassGroup →ₜ* G) (h : Small S x) : IsCycles (inc R G) ((universalTwist K.ε S.toCl.toMonoidHom x).map (push _ π).toRingHom) (cnd B t j x π) :=
  fun v => (atEdge_and_isPos_cnd B t j π h v).2.cycle

theorem isCycles_comp {Λ Λ' A : Type} [CommRing Λ] [CommRing Λ'] [CommRing A] {φ : Λ →+* Λ'} {f : Λ' →+* A} {ρ : MatRep K.G ι Λ} {c : Conds B K ι A}
    (h : IsCycles f (ρ.map φ) c) : IsCycles (f.comp φ) ρ c := h

theorem xi_dvd (π : S.LevelClassGroup →ₜ* G) (h : Small S x) : xi (inc R G) (rep x π) S (cnd B t j x π) ∣ push _ π (Xi B t j x S) := by
  obtain ⟨w, hw⟩ := xi_map (B := B) h.isRep_universalTwist₂ h.tame (push _ π).toRingHom
  rw [rep, hw _ _ _ (isCycles_comp B (isCycles_inc_utw_cnd B t j π h)), (w.isUnit.map _).mul_left_dvd, xi_utw_cnd_eq_push_Xi]

theorem push_prod {A Γ : Type} [CommRing A] [CommGroup Γ] [TopologicalSpace Γ] (χ : Γ →ₜ* μ) (π : Γ →ₜ* G) :
    (push A (χ.prodMap (.id G))).toRingHom.comp (push A (.prod (.id Γ) π)).toRingHom = (push A (χ.prod π)).toRingHom := by
  rw [show χ.prod π = (χ.prodMap (.id G)).comp (.prod (.id Γ) π) from rfl]
  exact RingHom.ext fun _ => by simp [push_push]

section
variable (le : F ≤ K) (χ : (S.above le).LevelClassGroup →ₜ* μ)
variable (S) in
abbrev nrm : (S.above le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le subset_rfl

theorem nrm_toCl (g : F.G) : nrm S le (toCl F.G S.set g) = toCl K.G S.set (Fld.res le g) := by
  rw [← cl_coe, ← cl_coe]; exact Cl.map_cl _ _ g.2

theorem twist_chr : ((rep x (.inr μ S.LevelClassGroup)).res (L := F.G) le).twist (chr R S χ) = rep (x.pull (Fld.res le).toMonoidHom) (χ.prod (nrm S le)) := by
  refine MonoidHom.ext fun g => Matrix.ext fun i k => ?_
  change (chr R S χ g).1 * rep x (.inr μ S.LevelClassGroup) (Fld.res le g) i k = _
  rw [rep_apply, rep_apply, chr_apply, ← mul_assoc, ← map_mul]
  exact congrArg (of _ · * _) (Prod.ext (mul_one _) ((one_mul _).trans (nrm_toCl le g).symm))

variable (h : Small S x) (unr : UnramOutside K.G F.G S.set)
include h unr

theorem isRep_big : (big x S χ).IsRep (𝕀 R (μ × S.LevelClassGroup)) S.set := by
  have r := isRep_rep (.inr μ S.LevelClassGroup) h
  have c : IsCont (𝕀 R (μ × S.LevelClassGroup)) fun g => (univChar R⟦X⟧ (μ × S.LevelClassGroup) g).1 := isCont_char_iff.2 fun n =>
    (AdicCont.of_sub_one_mem (J := maximalIdeal _) (χ := univChar R⟦X⟧ (μ × S.LevelClassGroup)) r.p_mem (fun g u => by simpa using u.map (aug _ _)) n).elim
      fun U k => Filter.mem_of_superset U.mem_nhds_one k
  refine isRep_kron le S.isLevel.stable unr r (.ofChar r.p_mem (c.comp ((ContinuousMonoidHom.inl μ S.LevelClassGroup).comp (χ.comp (S.above le).toCl)).continuous)
    fun g ⟨w, hw, hg⟩ => Units.ext ?_)
  rw [chr_apply, show (S.above le).toCl g = 1 from (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hg), map_one]; exact map_one _

set_option maxHeartbeats 600000 in
theorem exists_unit {H} (N : NetModel B ι S H) (k : H ≤ MonoidHom.ker (big x S (.id (S.above le).LevelClassGroup))) : ∃ u, IsUnit u ∧
    ∀ {μ : Type} [CommGroup μ] [TopologicalSpace μ] [IsFiniteZpModule p μ] (χ : (S.above le).LevelClassGroup →ₜ* μ),
      N.det le (big x S χ) (inc R _) (cnd B t j (x.pull (Fld.res le).toMonoidHom) (χ.prod (nrm S le))) =
        inc R _ (push _ (χ.prodMap (.id S.LevelClassGroup)) u) * push _ (χ.prod (nrm S le)) (Xi B t j (x.pull (Fld.res le).toMonoidHom) (S.above le)) := by
  have r := isRep_big le (.id (S.above le).LevelClassGroup) h unr
  have e := twist_chr (x := x) le (.id (S.above le).LevelClassGroup)
  have hσ := (h.res le).isRep_universalTwist₂
  unfold rep at e
  obtain ⟨w, hw⟩ := N.det_eq (F := F) (ρ := rep x (.inr (S.above le).LevelClassGroup S.LevelClassGroup)) (χ := chr R S (.id (S.above le).LevelClassGroup)) le unr r k hσ
    (push R⟦X⟧ (.prod (.id (S.above le).LevelClassGroup) (nrm S le))).toRingHom e
  have : B.Over F.G := .mono ‹_› le
  refine ⟨w, w.isUnit, fun {μ} _ _ _ χ => ?_⟩
  have cyc : IsCycles (inc R (μ × S.LevelClassGroup)) _ _ := isCycles_inc_utw_cnd B t j (χ.prod (nrm S le)) (h.res le)
  have := hw (push R⟦X⟧ (χ.prodMap (.id S.LevelClassGroup))).toRingHom (inc R (μ × S.LevelClassGroup)) (push R⟦X⟧ (χ.prod (nrm S le))).toRingHom _ (push_prod χ (nrm S le)) cyc
  rw [big_map χ, xi_utw_cnd_eq_push_Xi] at this
  exact this
end

set_option maxHeartbeats 800000 in
theorem core {I : Type} [Fintype I] {F : I → Fld E} (ex : ∀ i, IsInGaloisPExtension K (F i)) (unr : ∀ i, UnramOutside K.G (F i).G S.set) (h : Small S x)
    (prim : IsPrimitive (Xi B t j x S)) : ∃ u : ∀ i, 𝕀 R ((S.above (ex i).le).LevelClassGroup × S.LevelClassGroup), (∀ i, IsUnit (u i)) ∧
    ∀ {μ : Type} [CommGroup μ] [TopologicalSpace μ] [IsFiniteZpModule p μ] {e}, (∀ z : μ, z ^ p ^ e = 1) →
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (M : Matrix n n (MonoidAlgebra (𝔸 R (μ × S.LevelClassGroup)) K.G)), ∀ i, ∃ l, ∀ χ : (S.above (ex i).le).LevelClassGroup →ₜ* μ,
      IsPrimitive (push _ (.snd μ S.LevelClassGroup) (dt M ((mon K.G (chr R S χ)).map (inc R _)))) ∧ ∃ b, ∀ η : (S.above (ex i).le).LevelClassGroup →ₜ* μ,
        (∀ w ∈ pPlaces p, ∀ g : (F i).G, g.1 ∈ w.D → η ((S.above _).toCl g) = χ ((S.above _).toCl g)) →
        dt M ((mon K.G (chr R S η)).map (inc R _)) = of (𝕆 R) (η l, (1 : S.LevelClassGroup)) * b * (inc R _ (push _ (η.prodMap (.id S.LevelClassGroup)) (u i)) *
          push _ (η.prod (nrm S (ex i).le)) (Xi B t j (x.pull (Fld.res (ex i).le).toMonoidHom) (S.above (ex i).le))) := by
  obtain ⟨H₀, k₀, ker, k₁⟩ := (isKernel h.isRep_universalTwist₂).exists_le (fun i => isKernel (isRep_big (ex i).le (.id _) h (unr i))) .univ
  obtain ⟨H, le, ⟨N⟩⟩ := ker.nonempty B ι h.tame
  replace k₁ := fun i => le.trans (k₁ i (Finset.mem_univ i))
  have km {κ Λ Λ' : Type} [Fintype κ] [DecidableEq κ] [CommRing Λ] [CommRing Λ'] {V : MatRep K.G κ Λ} (k : H ≤ MonoidHom.ker V) (φ : Λ →+* Λ') :
    H ≤ MonoidHom.ker (V.map φ) := fun g m => (congrArg φ.mapMatrix (k m)).trans (map_one _)
  choose u unit hu using fun i => exists_unit B t j (ex i).le h (unr i) N (k₁ i)
  refine ⟨u, unit, fun {μ} _ _ _ e pow => ?_⟩
  choose V triv using fun i => exists_open (R := R) (S := S) (S.above (ex i).le) pow
  obtain ⟨U, hU⟩ := DiscreteCohomology.exists_small Set.finite_univ V
  replace triv := fun i χ g m => triv i χ g (hU i trivial g m)
  obtain ⟨n, _, _, M, dvd, hM⟩ := N.exists_matrix U (isRep_rep (.inr μ S.LevelClassGroup) h) (km (le.trans k₀) _) (atEdge_and_isPos_cnd B t j _ h)
  refine ⟨n, ‹_›, ‹_›, M, fun i => ?_⟩
  obtain ⟨l, hl⟩ := hM (ex i).le
  refine ⟨(S.above _).toCl l, fun χ => ⟨?_, ?_⟩⟩
  · obtain ⟨P, hP, pm, E⟩ := exists_ideal (𝕆 R) S.LevelClassGroup
    replace dvd := dvd.trans (xi_dvd B t j _ h)
    refine (E _).2 fun m => (E _).1 prim ?_
    have := Ideal.mem_of_dvd _ dvd (det_augmentation_mem_of_groupRingDet_mem (p := p) (P := P.comap (push (𝕆 R) (.snd μ S.LevelClassGroup))) M (by rwa [Ideal.mem_comap, map_natCast]) (fun g =>
      (mon_pow (χ := chr R S χ) (e := e) (ex i) (fun g => by simp only [chr, MonoidHom.comp_apply]; rw [← map_pow, ← map_pow, pow, map_one, map_one]) g).imp
        fun e k => by rw [MatRep.map_apply, ← Matrix.map_pow, k]; exact Matrix.map_one _ (map_zero _) (map_one _)) m)
    rw [Ideal.mem_comap, push_push, show (ContinuousMonoidHom.snd μ S.LevelClassGroup).comp (.inr _ _) = .id _ from rfl, push_id] at this
    exact this
  have : B.Over (F i).G := .mono ‹_› (ex i).le
  obtain ⟨b, hb⟩ := hl _ _ _ (twist_chr (ex i).le χ) (triv i χ) (isRep_rep _ (h.res _)) (atEdge_and_isPos_cnd B t j _ (h.res _))
  refine ⟨b, fun η loc => ?_⟩
  rw [hb (chr R S η) (fun w hw g m => Units.ext (by rw [chr_apply, chr_apply, loc w hw g m])) (triv i η) (isRep_big _ η h (unr i))
    ((km (k₁ i) _).trans_eq (congrArg _ (big_map η))), ← hu,
    cnd_eq_of_eq_on_decomposition B t j _ (π := η.prod (nrm S (ex i).le)) (π' := χ.prod (nrm S (ex i).le)) fun w hw g m => Prod.ext (loc w hw g m) rfl, chr_apply, inc, mapCoeff_of]

end ArtinAllFields.EF.MC.XiInduction
