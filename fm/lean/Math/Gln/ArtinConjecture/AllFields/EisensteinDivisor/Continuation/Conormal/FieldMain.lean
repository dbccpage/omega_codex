import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.TransverseLine
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.SelmerDeterminantOrder
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.LevelRaising
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Family
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Pencil
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.Level
import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ : F.G → ZMod p} {T : F.Lev}
  {O K : Type} [CommRing O] [IsCoef p O] [Field K] {Th : Theory E O} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {σ : Spot Th S j}
  (fam : σ.Family b) (y : σ.Λ →+* K) {w : Place p}

section
variable {A A' : Type} [CommRing A] [CommRing A']
variable (T) in
def SelmerVanishingAbove (M : MatRep F.G (Fin m) A) (z : A →+* K) (le : F' ≤ F) : Prop :=
  letI := z.toAlgebra; IsVersal A (T.above le) ((M.map z).comp (Fld.res le).toMonoidHom) {g | ∃ v, Wild v ∧ g ∈ Dec v}

theorem SelmerVanishingAbove.self {M : MatRep F.G (Fin m) A} (z : Point A) (h : SelmerVanishingAbove T M z.f le_rfl) :
    IsVersal A T (M.base z.k) (∅ ∪ {g | ∃ v, Wild v ∧ g ∈ Dec v}) := by rwa [Set.empty_union]

theorem SelmerVanishingAbove.comap [IsCNL A] [IsCNL A'] [CharP K p] {M : MatRep F.G (Fin m) A} {z : A →+* K} {le : F' ≤ F} (h : SelmerVanishingAbove T M z le)
    (φ : A' →+* A) [hφ : IsLocalHom φ] {M' : MatRep F.G (Fin m) A'} (r : M'.IsRep A' T.set) (e : M'.map φ = M) (z' : A' →+* K)
    (hz : ∀ a, z' a = z (φ a)) : SelmerVanishingAbove T M' z' le := by
  obtain rfl : z' = z.comp φ := RingHom.ext hz
  subst e
  algebraize [φ, z, z.comp φ]
  have : IsLocalHom (algebraMap A' A) := hφ
  exact (isVersal_extend (S := T.above le) ((r.base K).res le) A).1 h
end

variable (σ w) in
def Apart : Prop := ∀ i l, i ≠ l → ¬ S.Collides (S.ratios σ.δ.centre i l) w

theorem mem_ratios {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (n + 1)) R) {i l g} (e : EisensteinLadder.Lo.residualChar x i g = EisensteinLadder.Lo.residualChar x l g) :
    of ℤ_[p] (S.toCl g) - 1 ∈ S.ratios x.centre i l := by
  rw [Ideal.mem_comap, Ideal.mem_comap, ← residue_eq_zero_iff]
  simp only [RingHom.map_sub, RingHom.map_one, EisensteinLadder.Lo.zp_of_eq_rat, sub_eq_zero]
  exact (mul_eq_right₀ (EisensteinLadder.Lo.residualChar_ne _ _ _)).1 ((EisensteinLadder.Lo.rat_residualChar x i l g).trans e)

theorem Apart.inj (h : Apart σ w) (hw : w ∉ S) (le : F' ≤ F) {φ : F'.G} (hφ : w.IsFrob F'.G φ) :
    Function.Injective fun i => σ.χ i (Fld.res le φ) := fun i l e => by_contra fun ne => h i l ne <|
  (BaseChange₃.collides_norm (by simpa using PlainPoints.p_mem σ) le).1 <| BaseChange₃.UniversalTwistPairs.collides_of_frob (S := S.above le) hw hφ <| by
    have : BaseChange₃.norm S le (of ℤ_[p] ((S.above le).toCl φ)) = of ℤ_[p] (S.toCl (Fld.res le φ)) :=
      (push_of _ _).trans (congrArg _ (congrArg S.toCl (Subtype.ext (show (1 * φ * 1⁻¹ : 𝔾 p) = φ by simp))))
    rw [Ideal.mem_comap, RingHom.map_sub, RingHom.map_one, this]
    exact mem_ratios σ.δ e

open PlainPoints in
theorem det_of_inj {g} (inj : Function.Injective fun i => σ.χ i g) : (fam.M.map (y.comp fam.f) g - 1).det ≠ 0 := by
  refine det_ne fam y (IsUnit.map _ ?_).ne_zero
  rw [← residue_ne_zero_iff_isUnit, ← Polynomial.eval_map_apply, charpoly_res, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
  have := IsLocalHom.of_surjective _ σ.onto
  exact ((ResidueField.map σ.π).injective.comp inj).ne (castLE_lt_succ i).ne'

theorem euler_ne {A : Type} [CommRing A] {M : MatRep F.G (Fin m) A} {z : A →+* K} {g} (h : (M.map z g - 1).det ≠ 0) : z (1 - M g).det ≠ 0 := by
  rw [RingHom.map_det, map_sub, map_one, ← neg_sub, Matrix.det_neg]
  exact mul_ne_zero (by simp) h

open PlainPoints in
theorem exists_det_pow (hp : (p : K) = 0) (v : S.primes) (free : ∀ i < j.succ, ¬ σ.coll v i ≤ RingHom.ker (y.comp σ.π)) :
    ∃ g ∈ Dec v.1, ∀ k, 0 < k → (fam.M.map (y.comp fam.f) (g ^ k) - 1).det ≠ 0 := by
  let φ (i : Fin (j + 1)) := (σ.δ.map (y.comp σ.π)).chr.comp
    (((S.emb (i.castLE lle)).toMonoidHom / (S.emb j.succ).toMonoidHom).comp (S.incl v).toMonoidHom)
  have e (i h) : φ i h = 1 ↔ y (σ.π (σ.δ.chr (S.emb (i.castLE lle) (S.incl v h)))) = y (σ.π (σ.δ.chr (S.emb j.succ (S.incl v h)))) := by
    simp only [φ, MonoidHom.comp_apply, MonoidHom.div_apply, map_div, div_eq_one]; exact Units.ext_iff
  obtain ⟨h, H⟩ := PlainPoints.exists_avoid φ fun i => by
    by_contra! h
    refine free _ (castLE_lt_succ i) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_))
    rw [Spot.u, Spot.u, sub_sub_sub_cancel_right]
    exact (RingHom.sub_mem_ker_iff _).2 ((e i a).1 (tf _ hp _ a (h a)))
  obtain ⟨g, hg, l⟩ := BaseChange₃.ZetaIdealMembership.exists_loc h
  have l (k : ℕ) : S.incl v (h ^ k) = S.loc v.1.place ↑(g ^ k) := by
    rw [map_pow, l]; exact (map_pow (S.locHom v.1.place) ⟨g, hg, g.2⟩ k).symm
  refine ⟨g, hg, fun k k0 => det_ne fam y ?_⟩
  have hg := (Dec v.1).pow_mem hg k
  rw [charpoly_loc fam v.2 hg, Polynomial.eval_prod, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← loc_top σ v.2 hg, low_emb, ← l, map_sub, sub_ne_zero]
  exact fun z => H i (isOfFinOrder_iff_pow_eq_one.2 ⟨k, k0, (map_pow _ _ _).symm.trans ((e i _).2 z.symm)⟩)

theorem exists_det_res {ρ : MatRep F.G (Fin m) K} (h : ∃ g ∈ Dec (F.prime w), ∀ k, 0 < k → (ρ (g ^ k) - 1).det ≠ 0) (le : F' ≤ F) :
    ∃ g : F'.G, ↑g ∈ w.D ∧ (ρ (Fld.res le g) - 1).det ≠ 0 := by
  obtain ⟨g, hg, h⟩ := h
  let u : F.G := ⟨_, F.mover_mem w⟩
  obtain ⟨g, rfl⟩ := (MulAut.conj u).surjective g
  obtain ⟨k, k0, -, hk⟩ := F'.G.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite g
  refine ⟨⟨_, hk⟩, pow_mem ((Place.conj_mem_D_smul (g := F.mover w)).1 (by rw [F.mover_smul]; exact hg)) k,
    fun (z : (ρ (g ^ k) - 1).det = 0) => h k k0 ?_⟩
  have : ρ (u * g ^ k * u⁻¹) - 1 = ρ u * (ρ (g ^ k) - 1) * ρ u⁻¹ := by
    simp only [mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one]
  rw [MulAut.conj_apply, conj_pow, this, Matrix.det_mul, Matrix.det_mul, z, mul_zero, zero_mul]

theorem eventually_selmerVanishingAbove [CharP K p] [Infinite K] (ht : ∀ i, y ((PlainPoints.pt fam).t i) ≠ 0) (free : ∀ v, ∀ i < j.succ, ¬ σ.coll v i ≤ RingHom.ker (y.comp σ.π))
    {𝒬} (h𝒬 : 𝒬 ∈ BaseChange₃.fresh F) (ap : ∀ w ∈ 𝒬, Apart σ w) (le : F' ≤ F) (f1 : F'.F1) :
    ∀ᶠ a : DeepPlaceLevel S 𝒬 in atTop, SelmerVanishingAbove a.T fam.M (y.comp fam.f) le := by
  have t := tendsto_big σ.deep h𝒬 le
  obtain ⟨a, l1⟩ := (t.eventually eventually_L1).exists
  have new (a : DeepPlaceLevel S 𝒬) (v) (h : v ∈ (a.T.above le).primes) (k : v.place ∉ S) :=
    det_of_inj fam y ((ap _ (a.new _ ((a.T.above le).mem_primes.1 h) k).1).inj k le (isFrob_frob v))
  let _ := (y.comp fam.f).toAlgebra
  have ev := Plain.eventually_versal (S := a.T.above le) ((fam.isRep.base K).res le |>.mono a.le) (PlainPoints.plain fam y ht le) f1 l1 fun v hv => by
    obtain ⟨g, hg, h⟩ : ∃ g ∈ Dec v, (fam.M.map (y.comp fam.f) (Fld.res le g) - 1).det ≠ 0 := by
      by_cases k : v.place ∈ S
      · exact exists_det_res (exists_det_pow fam y (CharP.cast_eq_zero K p) ⟨_, S.prime_mem_primes.2 k⟩ (free _)) le
      · exact ⟨_, frob_mem v, new a v hv k⟩
    refine ⟨PlainPoints.localInv_eq _ hg h, PlainPoints.localInv_eq _ (inv_mem hg) ?_⟩
    rwa [MatRep.dual_apply, inv_inv, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one]
  filter_upwards [t.eventually ev, eventually_ge_atTop a] with c h l
  obtain ⟨m, m', W, h1, h2, h3, h4, h5, h6⟩ := h l fun v hv =>
    new c v (Finset.mem_sdiff.1 hv).1 fun k => (Finset.mem_sdiff.1 hv).2 ((Fld.Lev.mem_primes _).2 (a.le k))
  exact ⟨m, m', W, h1, h2, h3, h4, fun ξ x g k => h5 ξ x g (k.imp fun v k => ⟨k.1.mem _, k.2⟩), h6⟩

theorem ratios_eq {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] {σ' : Spot Th T j} {e : σ.Seed} {e' : σ'.Seed}
    (U : e.Up e') {f : σ.B →+* R} {f' : σ'.B →+* R'} (g : R' →+* R) (hg : IsLocalHom g) (c : ∀ x, g (f' (U.toB x)) = f x)
    (u : T.Unr S ((σ'.δ.map f').map g)) (he : T.eis O _ ≤ (σ'.δ.map f').centre) (i k) :
    T.ratios (σ'.δ.map f').centre i k = (S.ratios (σ.δ.map f).centre i k).comap (BaseChange₃.down U.le) := by
  have hS := BaseChange₃.hypU_of_full σ.large.toFull
  have hT := BaseChange₃.hypU_of_full σ'.large.toFull
  have : ((σ'.δ.map f').map g).pull (S.toTor T _ le_rfl) = σ.δ.map f := by
    rw [Pt.map_pull, Pt.map_pull, ← U.δ_eq]; exact RingHom.ext fun _ => c _
  rw [← Pt.centre_map _ g] at he ⊢
  rw [BaseChange₃.centre_eq_upSeed hS hT U.le he u, this, (BaseChange₃.ratios_upSeed hS hT U.le).1]

theorem isoAt (H : Imports F Th n)
    (good : ∀ {T : F.Lev} {σ : Spot Th T j} (fam : σ.Family b) (e : σ.Seed) 𝔤, σ.eis.Good 𝔤 → e.𝔢 ≤ 𝔤 → fam.IsoAt e 𝔤)
    (core : ∀ {T : F.Lev} {σ : Spot Th T j} (fam : σ.Family b) e y {F' : Fld E} (le : F' ≤ F) ψ, fam.ContinuationStepSetting ψ e y le → fam.IsoAt e y.ker)
    {e : σ.Seed} {y : Point σ.Λ} [Infinite y.k] (node : fam.IsNode e y) : fam.IsoAt e y.ker := by
  by_contra no
  have hp := (fam.J_le.1 (le_sup_left.trans node.sing)).1
  have p0 : (p : y.k) = 0 := by simpa using hp
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  have full := σ.large.toFull
  obtain ⟨𝒬, h𝒬, ap⟩ : ∃ 𝒬 ∈ BaseChange₃.fresh F, ∀ w ∈ 𝒬, Apart σ w ∧ ∀ i l, i ≠ l → ¬ S.Collides (S.ratios (σ.δ.map e.φ).centre i l) w := by
    unfold Apart
    refine Eventually.exists_mem (.and ?_ ?_) <;> simp only [eventually_all]
    exacts [fun i l ne => (PlainPoints.isPlain fam ne).fresh, fun i l ne => (BaseChange₃.ratios_free full e.sheet.on.near.seed ne).1.fresh]
  obtain ⟨a, ψ₀, L⟩ := exists_line σ.f1 σ.deep full h𝒬 (Sum.elim (S.ratios σ.δ.centre).uncurry (S.ratios (σ.δ.map e.φ).centre).uncurry) (by
    have v := S.isLevel.pPlaces_subset E.v_mem
    rintro (⟨i, l⟩ | ⟨i, l⟩) f w hw
    exacts [(ap w hw).1 i l fun h => f _ v fun g _ => mem_ratios σ.δ (by rw [h]),
      (ap w hw).2 i l fun h => f _ v fun g _ => mem_ratios (σ.δ.map e.φ) (by rw [h])])
  have sep (a : DeepPlaceLevel S 𝒬) (v) (h : v ∈ a.T.primes \ S.primes) : Function.Injective fun i => σ.χ i (frob v) := by
    rw [Finset.mem_sdiff, a.T.mem_primes, S.mem_primes] at h
    exact (ap _ (a.new _ h.1 h.2).1).1.inj h.2 le_rfl (isFrob_frob v)
  have eu (a v h) := euler_ne (det_of_inj fam y.f (sep a v h))
  have vs {F'} := eventually_selmerVanishingAbove (F' := F') fam y.f node.t_notMem node.free h𝒬 fun w h => (ap w h).1
  obtain ⟨s, hs, ord⟩ := node.order
  obtain ⟨m₀, -, _, st₀, -⟩ := L 0 ψ₀ (by simp)
  refine ord (mem_of_deg (z := y.f) a.le fam.toPencil p0 (BaseChange₃.step_lift (BaseChange₃.full_mono full a.deepLE) st₀ m₀).1 (fun c => ?_) (eu a) hs).2.2
  have L := L c _ rfl
  generalize ψ₀ + c • F.σ = ψ at L ⊢
  obtain ⟨m, inert, F', st, ev⟩ := L
  obtain ⟨a₁, ev⟩ := eventually_atTop.1 ((eventually_ge_atTop a).and (ev.and ((vs le_rfl σ.f1).and (vs st.le st.f1.2))))
  obtain ⟨d, l, large, large'⟩ := a₁.exists_deepPlaceLevel_of_larger_level h𝒬 (BaseChange₃.exists_level_large_and_above_large st (a.T.homs_mono (T := a₁.T) (ev _ le_rfl).1 m))
  obtain ⟨(l : a.T ≤ d.T), links, v, v'⟩ := ev d l
  have m := a.T.homs_mono l m
  have deep := σ.deep.of_deepLE d.deepLE
  obtain ⟨σ', e', ⟨U⟩⟩ := e.exists_up H d.le deep large (sep d)
  obtain ⟨fam', h, _, hP, hf, up⟩ := fam.exists_up H U
  have hρ : fam'.ρ.map h = fam.ρ := MonoidHom.ext fun g => by rw [MatRep.map_apply, fam'.ρ_eq, fam.ρ_eq, ← hP, GPt.mat_map]
  have above : e'.𝔢 ≤ (y.comap U.onΛ).ker := (U.onto H).2.2.trans (Ideal.comap_mono node.above)
  have J : σ'.eis.J ≤ (y.comap U.onΛ).ker := by
    obtain ⟨g, hg, -⟩ := e'.flat H.one
    have : Ideal.span {σ'.eis.L, σ'.eis.L'} ≤ e'.𝔢 := fun x hx => by
      rw [Spot.Seed.𝔢, Ideal.mem_comap, ← hg, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]; exact zero_mem _
    exact fam'.J_le.2 ⟨(map_natCast _ p).trans p0, Set.pair_subset_iff.1 (Ideal.span_le.1 (this.trans above))⟩
  have nodal := fam'.nodal J ((up y hp).2 ∅ (v.self (y.comap fam.f))) ((up y hp).1.trans_le node.corank)
  have no := mt (Spot.Family.IsoAt.down H U hP hf node.above nodal) no
  have dL : ∀ u, σ'.eis.dL u ∈ (y.comap U.onΛ).ker := fun u => by_contra fun k => no (good _ _ _ (nodal.good_iff.2 ⟨u, k⟩) above)
  obtain ⟨u, hu⟩ : ∃ u : d.T.U₀, d.T.kummerClass u = ψ := by
    obtain ⟨η, h, e⟩ := (BaseChange₃.step_lift large.toFull st m).1
    exact (SelmerMatrixPencil.exists_unit fam'.hypU h).imp fun u k => (funext k).trans e
  rw [← hu]
  refine deg_of_up a.le fam.toPencil p0 l fam'.toPencil h hρ (y.f.comp U.onΛ) (fun μ => congrArg y.f (hf μ)) (eu d)
    ⟨(fam'.J_le.1 J).2.1, dL u, by_contra fun k => no (core _ _ _ st.le ψ ?_)⟩
  refine ⟨above, nodal, sup_le J (Ideal.span_le.2 (Set.range_subset_iff.2 dL)), ⟨st, rfl, m, deep, large, large'⟩, inert.not_van m, ?_,
    ⟨u, hu, k⟩, v'.comap (lo h d.le) fam'.isRep (by rw [M_uni, M_uni, uni_map, hρ]) ((y.f.comp U.onΛ).comp fam'.f) fun μ => congrArg y.f (hf μ)⟩
  rintro 𝔭 ⟨lk, i, k, r | r⟩
  · have := IsLocalHom.of_surjective _ σ.onto
    have := IsLocalHom.of_surjective _ σ'.onto
    have := ratios_eq U U.onΛ (.of_surjective _ (σ.onto.forall.2 fun x => ⟨_, U.onΛ_toB x⟩)) U.onΛ_toB U.unrΛ
    rw [Pt.centre_map, Pt.centre_map] at this
    obtain rfl := r.trans (this σ'.eis_le i k)
    exact links (.inl (i, k)) lk
  · obtain rfl := r.trans (ratios_eq U U.onX U.isLocalHom U.onX_toB U.unrX e'.sheet.on.near.seed.eis_le i k)
    exact links (.inr (i, k)) lk
end ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
