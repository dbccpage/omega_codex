import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Algebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Local.Characters
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.Expansion
import Gln.ArtinConjecture.AllFields.BaseChange.VanishingOrder.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.AllFields.GaloisPoints.Versality
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.PlainPoints
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} (σ : Spot Th S j)
open Polynomial (X)

theorem tf {Γ K G : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Field K] [Group G] (z : Pt O Γ K) (hp : (p : K) = 0) (φ : G →* Γ) :
    HasTorsionFreeImage (z.chr.comp φ) := fun g h =>
  let ⟨_, m, e⟩ := h.exists_pow_eq_one
  Units.ext (EisensteinLadder.Lo.eq_one_of_pow (p := p) z hp (a := of O (φ g)) (EisensteinLadder.Lo.of_sub_one _) m (congrArg Units.val e))

theorem chr_unit {A R R' : Type} [CommRing A] [IsCNL A] [CommRing R] [CommRing R'] {P : GPt F n A} (hP : IsLocPt b S P) (φ : A →+* R)
    {x : Pt O (S.Tor (n + 1)) R} (h : (P.map φ).Above x) (f : R →+* R') (ht : ∀ l, f (φ (P.t l)) = 0) {a} (ha : a ∈ S.U) (i) :
    f (x.chr (S.emb i a)) = 1 := by
  let Q := P.map φ
  have uni (v) : IsUni (!up v) (Q.k v) := EisensteinLadder.Lo.uni_map (hP.uni v) φ
  have mul (g h) : (Q.x (g * h)).y = triangularAlgebraMul Q.t (Q.x g).y (Q.x h).y := by simp only [Q, GPt.map_x, El.map_y, hP.mul, groupMul_y_eq_algebraMul, map_orderMul]; rfl
  have m (a b) : f (triangularAlgebraMul Q.t a b i i) = f (a i i) * f (b i i) := by
    simp [orderMul_apply, map_cst, show f ∘ Q.t = 0 from funext ht, cst_zero, ← le_antisymm_iff]
  have c {k : Gal.Mat n R} {s} (u : IsUni s k) (g) : f ((unipotentConj Q.t k g).y i i) = f (g.y i i) := by simp [unipotentConj, m, u.2 i, (u.uinv Q.t).1.2 i]
  let ω : F.G →* R' := ⟨⟨fun g => f ((Q.x g).y i i), by simp [Q, hP.one]⟩, fun _ _ => by simp only [mul, m]⟩
  let := (f.comp φ).toAlgebra
  have ker (g : F.G) : ↑g ∈ EisensteinLadder.pKer S → ω g = 1 := EisensteinLadder.eq_one_of_pKer hP.p_mem ω ((hP.cont_y i i).map (Algebra.linearMap A R'))
    (fun g h => by simp [ω, Q, hP.unr g h]) (fun _ : Unit => AlgHom.id A R') (by simp) fun _ g =>
      ⟨(P.x g).y i i - 1, by simpa [GPt.coord, Frame.o] using hP.mem (.y g i i), by rw [map_sub, map_one, add_sub_cancel]; rfl⟩
  refine (EisensteinLadder.Lo.eq_of_local ω ker (f.toMonoidHom.comp ((Units.coeHom R).comp (x.chr.comp (S.emb i).toMonoidHom)))
    (fun v hv g hg => ?_) (a := a) (g := 1) (Eq.trans ha (map_one _).symm)).symm.trans ω.map_one
  by_cases w : Wild v
  · exact (c (uni v) _).symm.trans (congrArg f (h.wild v w g hg i))
  · obtain ⟨k, u, h⟩ := h.tame v hv w
    exact (c u _).symm.trans (congrArg f ((h g hg).2 i))

scoped instance : IsLocalHom σ.π := .of_surjective _ σ.onto
theorem p_mem : (p : σ.B) ∈ maximalIdeal σ.B := by simpa using σ.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
theorem lle : j.1 + 1 ≤ n + 2 := by omega
theorem castLE_lt_succ (i : Fin (j + 1)) : i.castLE lle < j.succ := i.2
abbrev low : Pt O (S.Tor (j + 1)) σ.Λ := (σ.δ.pull (head S (j + 1) _)).map σ.π
theorem low_emb (i a) : ((low σ).chr (S.emb i a) : σ.Λ) = σ.π (σ.δ.chr (S.emb (i.castLE lle) a)) := by
  rw [Pt.coe_chr_map, Pt.chr_pull, Sh.head_emb lle]
def gl (i : Fin (n + 2)) : F.G →* σ.Λˣ := (σ.δ.map σ.π).chr.comp ((S.glob i).comp S.toCl).toMonoidHom
def ch (i : Fin (n + 2)) : F.G →* (ResidueField σ.Λ)ˣ := ((σ.δ.map σ.π).map (residue _)).chr.comp ((S.glob i).comp S.toCl).toMonoidHom
theorem ch_eq_residueField_map (i g) : (ch σ i g).1 = ResidueField.map σ.π (σ.χ i g) := rfl

theorem loc_top {v} (hv : v ∈ S.primes) {g} (hg : g ∈ Dec v) : σ.π (σ.δ.chr (S.emb j.succ (S.loc v.place g))) = gl σ j.succ g := by
  have le : S.GlobalCharacterIdeal O j.succ ≤ RingHom.ker (σ.δ.map σ.π) := fun a h => σ.ker.ge <| Ideal.mem_sup_left <| Ideal.mem_sup_right <|
    Ideal.mem_map_of_mem _ <| Ideal.mem_sup_right <| Ideal.mem_iSup_of_mem j.succ <| Ideal.mem_iSup_of_mem le_rfl h
  have := Fld.Lev.IU_le_ker_iff.1 le (S.loc v.place g.1 / S.sec (S.toCl g)) (by
    rw [Fld.Lev.mem_U, map_div, (BaseChange₃.hypU_of_full σ.large.toFull).artin_section, S.artin_loc (S.mem_primes.1 hv) _ hg, div_self'])
  rw [map_div, map_div, div_eq_one] at this
  exact congrArg Units.val this

variable {σ} (fam : σ.Family b)
abbrev pt : GPt F j σ.Λ := fam.P.map (fam.f.comp (algebraMap fam.A _))

theorem res_χ (i g) : residue _ ((pt fam).χ i g) = ch σ (i.castLE lle) g := (Ideal.Quotient.eq.2 (fam.above.diag g i)).trans
  (congrArg (residue _) (low_emb σ i _))

theorem coord (P : Th.ComplexesTheorems) : IsCoord (Matrix.vecCons (p : σ.Λ) (pt fam).t) := by
  have mem {a} (ha : a ∈ S.U) (i : Fin j) : ((low σ).chr (S.emb i.succ a) : σ.Λ) - 1 ∈ ideal (Matrix.vecCons (p : σ.Λ) (pt fam).t) :=
    Ideal.Quotient.eq.1 (chr_unit fam.pt _ fam.above (Ideal.Quotient.mk _)
      (fun l => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by exact ⟨l.succ, rfl⟩))) ha _)
  choose a _ ha using fun i : Fin j => (Sh.near_low σ.eis_le σ.sp1).seed.exists_isT σ.large i.succ
  have := (σ.coord P (fun i => a ⟨i.1, i.2⟩) fun i => (Sh.isT_head lle).1 (ha ⟨i.1, i.2⟩)).comp
    (f := Fin.cons (.inl 0) fun i : Fin j => .inr ⟨⟨i, by omega⟩, i.2⟩) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ h => by
      exact Fin.ext (congrArg (·.1.1) (Sum.inr_injective h))⟩)
  refine isCoord_of_mem this (Fin.cases (this.2.1 0) fam.above.t_mem) (Fin.cases (Ideal.subset_span ⟨0, rfl⟩) fun i => ?_)
  have := mem (ha i).1 i
  rwa [low_emb, ← σ.π.map_one, ← map_sub] at this

theorem charpoly_res (g) : ((pt fam).mat g).charpoly.map (residue _) = ∏ i : Fin (j + 1), (X - .C (ch σ (i.castLE lle) g).1) := by
  simp only [← res_χ fam]
  exact charpoly_zero _ (fun i => (residue_eq_zero_iff _).2 (fam.above.t_mem i)) _

theorem charpoly_loc {v} (hv : v ∈ S.primes) {g} (hg : g ∈ Dec v) :
    ((pt fam).mat g).charpoly = ∏ i, (X - .C ((low σ).chr (S.emb i (S.loc v.place g))).1) := by
  by_cases w : Wild v
  · rw [GPt.mat_map, Matrix.charpoly_map, GPt.mat, charpoly_conj (fam.pt.uni v) (fam.pt.tri v w g hg), Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← fam.above.wild v w g hg, GPt.δ_map, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
  · obtain ⟨k, u, h⟩ := fam.above.tame v hv w
    simp only [← (h g hg).2]
    exact charpoly_conj u (h g hg).1

include fam in
theorem exists_general : ∃ γ, F.ε γ = 1 ∧ ∀ s : Finset (Fin (n + 2)), s.Nonempty → ∀ k ∉ s, ¬ IsOfFinOrder (∏ i ∈ s, ch σ i γ / ch σ k γ) := by
  obtain ⟨γ, h⟩ := exists_avoid (fun a : {a : Finset (Fin (n + 2)) × Fin (n + 2) // a.1.Nonempty ∧ a.2 ∉ a.1} =>
    (∏ i ∈ a.1.1, ch σ i / ch σ a.1.2).comp F.ε.ker.subtype) (by
    rintro ⟨⟨s, k⟩, ne, hk⟩
    by_contra! h
    have e (g) (hg : F.ε g = 1) : ∏ i ∈ s, ch σ i g / ch σ k g = 1 := by
      have := tf ((σ.δ.map σ.π).map (residue _)) (by simpa using (residue_eq_zero_iff _).2 (map_nonunit σ.π _ (p_mem σ))) (.id _)
        (∏ i ∈ s, S.glob i (S.toCl g) / S.glob k (S.toCl g))
      simp only [map_prod, map_div] at this
      have h := h ⟨g, hg⟩
      rw [MonoidHom.comp_apply, MonoidHom.finset_prod_apply] at h
      exact this h
    have := congrFun (fam.indep (fun i => (if i ∈ s then 1 else 0) - if i = k then (s.card : ℤ) else 0) fun g hg => (ResidueField.map σ.π).injective (by
      simp only [map_prod, map_zpow₀, ← ch_eq_residueField_map, map_one, ← Units.val_zpow_eq_zpow_val, ← Units.coe_prod, Units.val_eq_one]
      rw [← e g hg]
      simp only [zpow_sub, Finset.prod_mul_distrib, div_eq_mul_inv]; simp)) k
    exact ne.ne_empty (by simpa [show k ∉ s from hk] using this))
  exact ⟨γ, γ.2, fun s ne k hk => by simpa using h ⟨(s, k), ne, hk⟩⟩

variable {K : Type} [Field K] (y : σ.Λ →+* K)

theorem M_eq (g) : (fam.M g).map (y.comp fam.f) = (y (gl σ j.succ g))⁻¹ • ((pt fam).mat g).map y := by
  have : fam.f (of _ (S.toCl g)) = (gl σ j.succ g)⁻¹.1 := by
    rw [← mapCoeff_of (f := fam.ι), ← RingHom.comp_apply, fam.twist, ← Pt.coe_chr, Pt.coe_chr_map, Pt.chr_pull, ← Pt.coe_chr_map]
    exact congrArg Units.val (map_inv _ _)
  rw [GPt.mat_map, fam.M_eq, fam.ρ_eq, ← map_units_inv, ← this]
  ext; simp

set_option maxHeartbeats 400000 in
theorem plain [Infinite K] (ht : ∀ i, y ((pt fam).t i) ≠ 0) {F' : Fld E} (le : F' ≤ F) :
    Plain (F := F') ((fam.M.map (y.comp fam.f)).comp (Fld.res le).toMonoidHom) := by
  have pw (g) (hg : F.ε g = 1) : ∃ m, 0 < m ∧ g ^ m ∈ F'.ε.ker.map (Fld.res le).toMonoidHom := by
    have := F'.G.quotient_finite_of_isOpen F'.K.isOpen
    obtain ⟨m, pos, -, h⟩ := F'.G.exists_pow_mem_of_index_ne_zero F'.G.index_ne_zero_of_finite g
    exact ⟨m, pos, ⟨_, h⟩, F.ε.ker.pow_mem hg m, rfl⟩
  obtain ⟨γ, hγ, gen⟩ := exists_general fam
  have sep (i l : Fin (j + 1)) (ne : i ≠ l) : ¬ IsOfFinOrder (ch σ (i.castLE lle) γ / ch σ (l.castLE lle) γ) := by
    simpa using gen {i.castLE lle} (by simp) (l.castLE lle) (by simpa using ne.symm)
  constructor
  · let r := (residue σ.Λ).comp (fam.f.comp (algebraMap fam.A _))
    let Y : F.G →* Ot (r ∘ fam.P.t) := ⟨⟨fun g => Ot.of _ ((fam.P.x g).y.map r), by simp [fam.pt.one]⟩, fun _ _ => by
      simp only [fam.pt.mul, groupMul_y_eq_algebraMul, map_orderMul, Ot.of_algebraMul]⟩
    have := span_le_of_pow Y (fun i : Fin (j + 1) => ch σ (i.castLE lle)) (fun g => by
      rw [← charpoly_res fam, ← Matrix.charpoly_map, GPt.mat, map_toMat]; exact Ot.aeval_charpoly _ _) F.ε.ker _ pw hγ sep
    refine eq_top_of_res (fun g => ((pt fam).x g).y) (F'.ε.ker.map (Fld.res le).toMonoidHom) (top_unique (fam.spans.ge.trans this)) y ht ?_
    rintro _ ⟨g, hg, rfl⟩
    exact (Submodule.smul_mem_iff _ (inv_ne_zero ((Units.isUnit _).map y).ne_zero)).1 (Submodule.subset_span ⟨g, hg, M_eq fam y _⟩)
  obtain ⟨m, pos, g, hg, e⟩ := pw γ hγ
  obtain ⟨a, ha, h⟩ := exists_roots (Matrix.charpoly_monic _) (fun i l h => by_contra fun ne => sep i l ne
    (isOfFinOrder_iff_pow_eq_one.2 ⟨m, pos, by rw [div_pow, div_eq_one, ← map_pow, ← map_pow]; exact Units.ext h⟩)) (charpoly_res fam (γ ^ m))
  refine ⟨g, fun i => y ((gl σ j.succ (γ ^ m))⁻¹.1 * a i), hg, ?_, fun s ne o => ?_⟩
  · rw [MonoidHom.comp_apply, e, MatRep.map_apply, M_eq]
    generalize gl σ j.succ (γ ^ m) = u
    generalize (pt fam).mat (γ ^ m) = M at h
    simp only [y.map_mul, map_units_inv]
    have := Matrix.charpoly_map M y
    simp only [h, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at this
    exact charpoly_smul (inv_ne_zero (u.isUnit.map y).ne_zero) this
  obtain ⟨k, k0, o⟩ := o.exists_pow_eq_one
  rw [← map_prod, ← map_pow, ← y.map_one, ← RingHom.sub_mem_ker_iff] at o
  replace o := (residue_eq_zero_iff _).2 (le_maximalIdeal (RingHom.ker_ne_top y) o)
  rw [map_sub, sub_eq_zero, map_pow, map_prod, map_one] at o
  refine gen (s.map (Fin.castLEEmb lle)) ne.map j.succ (by simpa using fun i _ => (castLE_lt_succ i).ne)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨m * k, by positivity, Units.ext (Eq.trans ?_ o)⟩)
  rw [pow_mul, Units.val_pow_eq_pow_val, Finset.prod_map, ← Finset.prod_pow s m, Units.coe_prod]
  refine congrArg (· ^ k) (Finset.prod_congr rfl fun i _ => ?_)
  rw [div_pow, ← map_pow, ← map_pow, map_mul, ha, div_eq_inv_mul]; rfl

theorem det_ne {g} (h : y (((pt fam).mat g).charpoly.eval (gl σ j.succ g).1) ≠ 0) : (fam.M.map (y.comp fam.f) g - 1).det ≠ 0 := by
  rw [MatRep.map_apply, M_eq]
  refine det_sub_one ((Units.isUnit _).map y).ne_zero ?_
  rwa [Matrix.charpoly_map, Polynomial.eval_map_apply]

theorem exists_det (hp : (p : K) = 0) (v : S.primes) (free : ∀ i < j.succ, ¬ σ.coll v i ≤ RingHom.ker (y.comp σ.π)) :
    ∃ g ∈ Dec v.1, (fam.M.map (y.comp fam.f) g - 1).det ≠ 0 := by
  let φ (i : Fin (j + 1)) := (σ.δ.map (y.comp σ.π)).chr.comp
    (((S.emb (i.castLE lle)).toMonoidHom / (S.emb j.succ).toMonoidHom).comp (S.incl v).toMonoidHom)
  have e (i h) : φ i h = 1 ↔ y (σ.π (σ.δ.chr (S.emb (i.castLE lle) (S.incl v h)))) = y (σ.π (σ.δ.chr (S.emb j.succ (S.incl v h)))) := by
    simp only [φ, MonoidHom.comp_apply, MonoidHom.div_apply, map_div, div_eq_one]; exact Units.ext_iff
  obtain ⟨h, H⟩ := exists_avoid φ fun i => by
    by_contra! h
    refine free _ (castLE_lt_succ i) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => ?_))
    rw [Spot.u, Spot.u, sub_sub_sub_cancel_right]
    exact (RingHom.sub_mem_ker_iff _).2 ((e i a).1 (tf _ hp _ a (h a)))
  obtain ⟨g, hg, l⟩ := BaseChange₃.ZetaIdealMembership.exists_loc h
  refine ⟨g, hg, det_ne fam y ?_⟩
  rw [charpoly_loc fam v.2 hg, Polynomial.eval_prod, map_prod, Finset.prod_ne_zero_iff]
  intro i _
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← loc_top σ v.2 hg, low_emb, ← l, map_sub, sub_ne_zero]
  exact fun z => H i ((e i h).2 z.symm ▸ .one)

theorem localInv_eq {m} (ρ : MatRep F.G (Fin m) K) {v : F.Prime} {g} (hg : g ∈ Dec v) (h : (ρ g - 1).det ≠ 0) : localInv ρ.lin v.place = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x k => Matrix.eq_zero_of_mulVec_eq_zero h (by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]; exact k g hg)

include fam in
theorem isPlain {i l} (ne : i ≠ l) : BaseChange₃.IsPlain S (S.ratios σ.δ.centre i l) := by
  obtain ⟨γ, hγ, gen⟩ := exists_general fam
  refine ⟨inferInstance, by simpa using p_mem σ, γ, hγ, fun h => gen {i} (by simp) l (by simpa using ne.symm) ?_⟩
  rw [Ideal.mem_comap, Ideal.mem_comap, ← residue_eq_zero_iff] at h
  simp only [RingHom.map_sub, RingHom.map_one, EisensteinLadder.Lo.zp_of_eq_rat, sub_eq_zero] at h
  have := EisensteinLadder.Lo.rat_residualChar σ.δ i l γ
  rw [h, one_mul] at this
  simp [show ch σ l γ = ch σ i γ from Units.ext (congrArg (ResidueField.map σ.π) this)]

theorem exists_larger_level_versalAt_plain {y : Point σ.Λ} [Infinite y.k] (hp : (p : σ.Λ) ∈ y.ker) (ht : ∀ i, (pt fam).t i ∉ y.ker)
    (free : ∀ v, ∀ i < j.succ, ¬ σ.coll v i ≤ y.ker.comap σ.π) : BaseChange₃.HoldsAtLargerLevel S fun T _ => T.IsDeep ∧ T.Large ∧
    (∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (frob w)) ∧ fam.VersalAt T y ∅ := by
  replace hp : (p : y.k) = 0 := by simpa using hp
  have : CharP (y.comap fam.f).k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have : IsCNL (Iwasawa fam.A S.LevelClassGroup) := {}
  have rep : fam.M.IsRep (Iwasawa fam.A S.LevelClassGroup) S.set := by
    convert (fam.rep.localHom (algebraMap _ (Iwasawa fam.A S.LevelClassGroup))).twist_cl (ArtinSoluble.R.Main.isCont_univChar (p := p)) using 1
    exact MonoidHom.ext fam.M_eq
  have ev := Plain.eventually_versal (ρ := fam.M.base (y.comap fam.f).k) (rep.base _) (plain fam y.f ht le_rfl) σ.f1 fam.l1 fun v hv => by
    obtain ⟨g, hg, h⟩ := exists_det fam y.f hp ⟨v, hv⟩ (free _)
    refine ⟨localInv_eq _ hg h, localInv_eq _ (inv_mem hg) ?_⟩
    rwa [MatRep.dual_apply, inv_inv, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one]
  have fr : ∀ᶠ w in BaseChange₃.fresh F, ∀ i l, i ≠ l → ¬ S.Collides (S.ratios σ.δ.centre i l) w := by
    simp only [Filter.eventually_all]; exact fun i l ne => (isPlain fam ne).fresh
  intro 𝒬 q
  replace q := Filter.inter_mem q (Filter.inter_mem BaseChange₃.fresh_deep fr)
  obtain ⟨V, l, a, -, h⟩ := later_of_eventually σ.deep ev _ q
  obtain ⟨T, l', a', L⟩ := BaseChange₃.exists_level_large V σ.large.witness σ.large.witnessBar _ q
  have new w (x : w ∈ T) (y : w ∉ S) := (em (w ∈ V)).elim (a w · y) (a' w x)
  have deep : T.IsDeep := fun w x => (em (w ∈ S)).elim (σ.deep w) fun y => .inr (new w x y).2.1.1
  have inj (w) (hw : w ∈ T.primes \ S.primes) : Function.Injective fun i => σ.χ i (frob w) := fun i l e => by_contra fun ne => by
    rw [Finset.mem_sdiff, T.mem_primes, S.mem_primes] at hw
    exact BaseChange₃.UniversalTwistPairs.chr_ne hw.2 (isFrob_frob w) ((new _ hw.1 hw.2).2.2 i l ne) e
  obtain ⟨m, m', W, h1, h2, h3, h4, h5, h6⟩ := h T l' deep (l.trans l') fun w hw => det_ne fam y.f (IsUnit.map _ (by
    rw [← residue_ne_zero_iff_isUnit, ← Polynomial.eval_map_apply, charpoly_res, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro i _
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
    exact ((ResidueField.map σ.π).injective.comp (inj w hw)).ne (castLE_lt_succ i).ne')).ne_zero
  exact ⟨T, l.trans l', fun w x y => (new w x y).1, deep, L, inj, m, m', W, h1, h2, h3, h4,
    fun ξ x g k => h5 ξ x g ((k.resolve_left id).imp fun v k => ⟨k.1.mem S, k.2⟩), h6⟩

end ArtinAllFields.EisensteinContinuation₃.PlainPoints
