import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.WeightTwistDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Stage
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Iwasawa
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} (S : F.Lev) {W : Type} [CommRing W] [IsCoef p W]

namespace WtAux

theorem apply_eq (t) : S.flagWt N t = ∏ i, (S.epsAt {v | v.1.place ∈ E.P} (t i) ^ i.1 * S.epsAt {v | v.1.place ∈ E.Pᶜ} (t i) ^ i.rev.1)⁻¹ := by
  rw [flagWt, MonoidHom.finsetProd_apply]; rfl

theorem exists_eq (t) : ∃ g, F.ε g = S.flagWt N t := by
  have this (V a) : S.epsAt V a ∈ F.ε.range := ⟨S.out (S.art (S.part V a)), by rw [← S.desc_toCl S.has_ε, toCl_out]; rfl⟩
  rw [apply_eq]
  exact F.ε.range.prod_mem fun i _ => inv_mem (mul_mem (pow_mem (this ..) _) (pow_mem (this ..) _))

open Classical in
theorem epsAt_loc (B : Set (Place p)) {w g} (hw : w ∈ S) (hg : g ∈ w.D ⊓ F.G) :
    S.epsAt {v | v.1.place ∈ B} (S.loc w g) = if (F.prime w).place ∈ B then eps p g else 1 := by
  have : S.part {v | v.1.place ∈ B} (S.loc w g) = if (F.prime w).place ∈ B then S.loc w g else 1 := S.ext_proj fun v => by
    rw [proj_part, apply_ite (S.proj v), map_one]
    by_cases e : v.1 = F.prime w
    · simp only [Set.mem_setOf_eq, ← e]
    · simp only [loc, S.proj_incl_of_ne e, ite_self]
  change S.desc F.ε (S.art (S.part _ _)) = _
  rw [this]
  split_ifs
  · rw [S.artin_loc hw ⟨g, hg.2⟩ hg.1, S.desc_toCl S.has_ε]; rfl
  · rw [map_one, map_one]

theorem place_mem (w) : (F.prime w).place ∈ E.P ↔ w ∈ E.P :=
  F.mover_smul w ▸ (E.isPrimeSet_P (K := F.G) F.le).stable.smul_mem_iff (F.mover_mem w)

theorem tendsto (V : ∀ m, Set (Cx.Pl (F.StageField m))) (B : Set (Place p)) (h : ∀ v : F.Prime, ∀ᶠ m in NatHyperfilter, v.st m ∈ V m ↔ v.place ∈ B) (x : F.IdeleSequence) :
    Filter.Tendsto (fun m => Cx.eps p (V m) ℤ_[p] (Cx.part (S.st m) (x m))) NatHyperfilter (nhds (S.epsAt {v | v.1.place ∈ B} (S.localArtinSymbol x))) := by
  obtain ⟨g, e, t⟩ := F.exists_artin fun m => Cx.part (V m) (Cx.part (S.st m) (x m))
  rw [← S.desc_toCl S.has_ε, ← e, S.isRecCl.unram _ (.of_forall fun m v n => by simp [Cx.Lc.valuation_part, n]), localArtinSymbol_part, localArtinSymbol_part,
    Set.eq_univ_of_forall (s := {v : S.primes | ∀ᶠ m in NatHyperfilter, v.1.st m ∈ S.st m}) fun v => (S.mem_st (v := v.1)).mono fun _ h => h.2 v.2, part_univ] at t
  simp only [Filter.eventually_congr (h _), Filter.eventually_const] at t
  exact t.congr fun m => by simp only [Cx.eps, MonoidHom.comp_apply, Cx.Lc.part_univ]

end WtAux
open WtAux

theorem continuous_flagWt : Continuous (S.flagWt N) := by
  have c : Continuous (S.desc F.ε) := (QuotientGroup.isQuotientMap_mk (clKer F.G S.set)).continuous_iff.2
    (((eps p).continuous.comp continuous_subtype_val).congr fun g => (S.desc_toCl S.has_ε g).symm)
  have c (V i) : Continuous fun t : S.Tor N => S.epsAt V (t i) := c.comp ((S.art.comp (S.part V)).continuous.comp (continuous_apply i))
  rw [funext (apply_eq S)]
  exact continuous_finsetProd _ fun i _ => (((c ..).pow _).mul ((c ..).pow _)).inv

theorem dvd_flagWt (t) : (p : ℤ_[p]) ∣ S.flagWt N t - 1 := (WtAux.exists_eq S t).elim fun g e => e ▸ F.mu g g.2

theorem flagWt_torsion {t} (h : IsOfFinOrder t) : S.flagWt N t = 1 := by
  obtain ⟨n, pos, k⟩ := ((S.flagWt N).isOfFinOrder h).exists_pow_eq_one
  obtain ⟨g, e⟩ := WtAux.exists_eq S t
  obtain ⟨c, hom, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 (hom S)
  rw [← e, ← map_pow, ← z, hf, map_pow, map_pow, toAdd_pow, ← hf] at k
  rw [← e, ← z]; simpa [pos.ne'] using k

theorem flagWt_deep {w : Place p} (h : w.IsDeep F.G) (i g) : S.flagWt N (S.emb i (S.loc w g)) = 1 := by
  by_cases hw : w ∈ S
  swap; · rw [S.loc_of_not_mem hw, map_one, map_one]
  by_cases hg : g ∈ w.D ⊓ F.G
  swap; · rw [S.loc_of_not_mem_D hg, map_one, map_one]
  refine (apply_eq S (Pi.mulSingle i (S.loc w g))).trans (Finset.prod_eq_one fun j _ => ?_)
  rw [Pi.mulSingle_apply]
  split_ifs <;> simp only [epsAt_loc S _ hw hg, show eps p g = 1 from h.2 hg, ite_self, map_one, one_pow, mul_one, inv_one]

theorem flagWt_toTor (h : F' ≤ F) (t) : S.flagWt N ((S.above h).toTor S N h t) = (S.above h).flagWt N t := by
  have (B : Set (Place p)) (hB : ∀ (F : Fld E) w, (F.prime w).place ∈ B ↔ w ∈ B) (i) :
      S.epsAt {v | v.1.place ∈ B} ((S.above h).toTor S N h t i) = (S.above h).epsAt {v | v.1.place ∈ B} (t i) :=
    DFunLike.congr_fun ((S.above h).hom_ext (f := (S.epsAt _).comp ((S.above h).mapH S h).toMonoidHom) fun w hw g hg => by
      change S.epsAt _ ((S.above h).mapH S h _) = _
      rw [levelNormHom_loc _ _ h hw hg.2, epsAt_loc S B hw ⟨hg.1, h hg.2⟩, epsAt_loc _ B hw hg, hB, hB]) (t i)
  simp only [apply_eq, this E.P fun _ => place_mem, this E.Pᶜ fun _ w => (place_mem w).not]

theorem flagWt_st (t : Fin N → F.IdeleSequence) (j : ℕ) :
    ∀ᶠ m in NatHyperfilter, (p : ℤ_[p]) ^ j ∣ ((F.side m).wt (R := ℤ_[p]) (S.st m) 1 (t · m)).1 - (S.flagWt N fun i => S.localArtinSymbol (t i)).1 := by
  have P (v : F.Prime) : ∀ᶠ m in NatHyperfilter, v.st m ∈ (F.side m).P ↔ v.place ∈ E.P := v.st_spec.mono fun _ h => h.2.1
  have : Filter.Tendsto (fun m => (F.side m).wt (R := ℤ_[p]) (S.st m) 1 (t · m)) NatHyperfilter (nhds (S.flagWt N fun i => S.localArtinSymbol (t i))) := by
    simp only [apply_eq, Cx.Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, Pi.one_apply,
      MonoidHom.one_apply, one_mul]
    exact tendsto_finsetProd _ fun i _ => (((tendsto S _ _ P (t i)).pow _).mul
      ((tendsto S (fun m => (F.side m).Pᶜ) E.Pᶜ (fun v => (P v).mono fun _ => Iff.not) (t i)).pow _)).inv
  filter_upwards [((Units.continuous_val.tendsto _).comp this)
    (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-j : ℤ)))] with m h
  exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 h))

theorem WtAux.sub_mem {R : Type} [CommRing R] (f : ℤ_[p] →+* R) (t) : f (S.flagWt N t) - 1 ∈ Ideal.span {(p : R)} := by
  simpa [Ideal.mem_span_singleton] using map_dvd f (S.dvd_flagWt t)

theorem onFlags_of (t) : S.onFlags W N (of W t) = padicIntHom p W (S.flagWt N t) • of W t := by
  rw [← Pt.coe_chr, onFlags, Pt.chr_twist _ ⟨_, PComplete.out (p := p), Ideal.mem_span_singleton_self _, WtAux.sub_mem S ((algebraMap W _).comp (padicIntHom p W))⟩,
    Algebra.smul_def, mul_comm _ (of W t)]; rfl

theorem onFlags_algebraMap (a : W) : S.onFlags W N (algebraMap W _ a) = algebraMap W _ a := Pt.twist_algebraMap ..

theorem dvd_onFlags (μ) : (p : Iwasawa W (S.Tor N)) ∣ S.onFlags W N μ - μ := by
  rw [onFlags]
  exact Ideal.mem_span_singleton.1 (Pt.twist_sub_mem (Pt.univ W (S.Tor N)) (J := .span {(p : Iwasawa W (S.Tor N))})
    (fun t => by rw [MonoidHom.comp_apply, Units.coe_map]; exact WtAux.sub_mem S _ t) μ)

theorem onFlags_bijective : Function.Bijective (S.onFlags W N) := by
  have : IsAdicComplete (Ideal.span {(p : Iwasawa W (S.Tor N))}) _ := PComplete.out
  have e : (Ideal.span {(p : Iwasawa W (S.Tor N))}).map (S.onFlags W N) = .span {↑p} := by simp [Ideal.map_span]
  have : IsHausdorff ((Ideal.span {(p : Iwasawa W (S.Tor N))}).map (S.onFlags W N)) (Iwasawa W (S.Tor N)) := by rw [e]; infer_instance
  refine ⟨(injective_iff_map_eq_zero _).2 fun μ h => PointAux.eq_zero (p := p) fun n => ?_,
    surjective_of_mk_map_comp_surjective (I := .span {(p : Iwasawa W (S.Tor N))}) _ (Ideal.Quotient.mk_surjective.forall.2 fun μ =>
      ⟨μ, Ideal.Quotient.eq.2 (e.ge (Ideal.mem_span_singleton.2 (S.dvd_onFlags μ)))⟩)⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ν, rfl⟩ := ih
    obtain ⟨c, k⟩ := S.dvd_onFlags ν
    rw [map_mul, map_pow, map_natCast] at h
    exact ⟨-c, by linear_combination h - p ^ n * k⟩

end ArtinAllFields.Fld.Lev
