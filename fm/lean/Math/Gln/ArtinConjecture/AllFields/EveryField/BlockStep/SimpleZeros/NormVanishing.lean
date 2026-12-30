import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.SimpleZeros.RootNumberings
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EndLemmas.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.StageComplex
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Correspondence
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci.FiniteSubalgebras
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Filter SerAux
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W B σ : Type} [CommRing W] [IsScal p W] [CommRing B] {D : Setting p} {n m : ℕ} {S : D.K.Lev} {C : Cut n} {𝔣 : RankInduction₂.Frame W n S}

variable (𝔣) in
def univ : LevelHeckeData S n (OO 𝔣.Λ) := LevelHeckeData.map ⟨fun v g i => (𝔣.y.δ i (S.loc v.1.place g.1)).1, 𝔣.y.η, fun v i => .X (NumberedRoots.ka 𝔣 (v, i))⟩ (Fr.const 𝔣.Λ)

theorem univ_map (g : 𝕋 (OO W) D.K n →+* B) (k : rel₀ _ n S ≤ RingHom.ker g) : (univ 𝔣).map (g.comp 𝔣.ι) = ld S ((uT _ _ n).map g) :=
  LevelHeckeData.ext (funext₃ fun v a i => (RingHom.sub_mem_ker_iff g).1 (k (𝔣.δ v a i))) (funext₂ fun v i => congrArg g (𝔣.η v i))
    (funext₂ fun v i => congrArg g ((𝔣.ι_X _).trans (congrArg _ (NumberedRoots.var_aIndex 𝔣 (v, i)))))

theorem cover (ν : NumberedSplittingAlgebra 𝔣) (dp : S.IsDeep) : Cover ν.oo (univ 𝔣) (mp (Fr.const _) ν.y.δ) := by
  refine ⟨dp, ν.finite_flat.1, ν.finite_flat.2.1, ν.finite_flat.2.2, fun u => ν.res.1 (.of_map (Fr.const _) _ (by simpa only [map_natCast] using u.map ν.oo)), ?_⟩
  rw [univ, LevelHeckeData.map_map, show ν.oo.comp (Fr.const _) = (Fr.const _).comp (algebraMap 𝔣.Λ ν.Λ) from RingHom.ext ν.oo_const_eq_const_algebraMap, ← LevelHeckeData.map_map]
  refine Nums.map ⟨ν.small.δ, fun v g i => ν.δ_wild (NumberedRoots.wildProjection_loc v _) i, fun v => ?_, fun v i => (ν.nb.τ v i).trans
    (congrArg (fun a : Fin (n + 1) → ν.Λ => 1 + (poly a).eval ((ν.y.δ i v.φ).1 - 1)) (funext (ν.η_eq v)))⟩ _
  refine NumberedRoots.eq_of_sP_eq_of_isMonicOfDegree (NumberedRoots.monic_qOf _) (NumberedRoots.isMonicOfDegree_rt _) ((NumberedRoots.y_s 𝔣 (algebraMap 𝔣.Λ ν.Λ) v).symm.trans ?_)
  rw [NumberedRoots.sP_rt_eq_esym, ← ν.nb.s, ν.same.s]

theorem exists_one (e : m = 0) (dp : S.IsDeep) [Nontrivial B] (f : 𝕋 W D.K m →+* B) (l : IsLocalHom f) (le : hecke (Cond.all W m {} S) ≤ RingHom.ker f) :
    ∃ χ s, (∀ a, ∃ x, f (inc W s x) = (χ : S.H →* Bˣ) a) ∧ EndLemmas.IsOne S ((uT W D.K m).map f) χ := by
  obtain ⟨L, _, _, _, d, χ, ld, eq, o, -⟩ := EndLemmas.one_univ e (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le)
  obtain ⟨s, h⟩ : ∃ s, ∀ a, ∃ x, d (inc W s x) = χ a := by
    choose z hz using EndLemmas.one_range dp d o
    obtain ⟨t, h⟩ := ParallelLoci.FiniteHeckeLoci.exists_gens (id : S.H → _) (EndLemmas.p_mem d.toRingHom ⟨ld.1⟩)
    obtain ⟨s, k⟩ := (t.eventually_all.2 fun a _ => inc_res (EndLemmas.lev W m S (z a))).exists
    have : IsLocalHom (d.comp (inc W s)).toRingHom := ⟨fun x u => not_not.1 fun n => Ser.inc_mem_max.2 n (ld.1 _ u)⟩
    exact ⟨s, h (d.comp (inc W s)).toRingHom ((Units.coeHom _).comp χ) o.small fun a m => ⟨_, (congrArg d (k a m)).trans (hz a)⟩⟩
  choose x hz using h
  let z a := inc W s (x a)
  replace hz a : d (z a) = χ a := hz a
  have k {a} (y) (h : (χ a).1 = d y) : f (z a) = f y := (RingHom.sub_mem_ker_iff f).1 (le (eq ((hz a).trans h)))
  have one {a} (h : χ a = 1) : f (z a) = 1 := (k 1 (by simp [h])).trans f.map_one
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun a => f (z a), one χ.map_one⟩, fun a b => (k (z a * z b) (by simp [hz])).trans (f.map_mul ..)⟩, s, fun a => ⟨x a, rfl⟩, fun a u => o.small a ?_,
    fun a h => Units.ext (one (o.glob a h)), fun v g => k _ (o.wild v g), fun v => (k (1 - (uT W D.K m).a v.1 0) (by simpa using o.φ v)).trans (by simp),
    fun v => (k (1 + (uT W D.K m).η v.1 0) (by simpa using o.τ v)).trans (by simp)⟩
  simpa [hz] using (l.1 (z a - 1) (by rw [map_sub, map_one]; exact u)).map d

theorem root_of_sum {P : Dat D.K n B} {P₁ P₂ χ} (h : EndLemmas.IsSum C P P₁ P₂) (e : C.k' = 0) (o : EndLemmas.IsOne S P₂ χ) : Root (ld S P) (sh C.c' (0 : Fin 1)) χ := by
  have φ (v : Sh.Tame S) : (χ v.φ).1 - 1 = -P₂.a ⟨v.1.1, v.2⟩ 0 := (congrArg (· - 1) (o.φ ⟨⟨v.1.1, v.2⟩, v.1.2⟩)).trans (sub_sub_cancel_left ..)
  refine ⟨o.small, fun v g => (o.wild v g).trans (sub_eq_zero.1 (h _ (.δ' v g 0))).symm, fun v => ?_, fun v => ?_⟩ <;> rw [φ]
  exacts [h.root e _, (o.τ ⟨⟨v.1.1, v.2⟩, v.1.2⟩).trans (congrArg _ (h.η e _).symm)]

include p in
theorem ev_fix {τ : Type} (Φ : Ser W σ →ₐ[W] Ser W τ) (t) : ∀ᶠ s in atTop, ∀ x, inc W s (SerAux.res W s (Φ (inc W t x))) = Φ (inc W t x) := by
  have := AnalyticLocalRing.sep (O := W) (B := Ser W τ)
  filter_upwards [eventually_all.2 fun i : t => inc_res (Φ (inc W t (.X i)))] with s h x
  exact (AlgHom.congr_fun (alg_ext (J := maximalIdeal _) (F := Φ.comp (inc W t)) (G := (inc W s).comp ((SerAux.res W s).comp (Φ.comp (inc W t))))
    (fun i u => Ser.X_mem (O := W) i.1 (inc_X (O := W) i ▸ IsUnit.of_map Φ _ u)) fun i => (h i).symm) x).symm

theorem mem_ends (e : C.k' = 0) (dp : S.IsDeep) {a t} (u : a ∈ S.U) (h : VanishesWhereTrivial (univ 𝔣) (sh C.c' (0 : Fin 1)) a t) :
    C.in₀ (OO W) D.K (𝔣.ι t) ∈ (ends₃ (OO W) C S).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro 𝔯 ⟨le, q⟩
  obtain ⟨B, _, _, π, l, -, rfl⟩ := exists_quot q
  obtain ⟨χ, r, ra, o⟩ := exists_one e dp _ (EndLemmas.local_comp π l _) (EndLemmas.ker₂ _ le)
  have ro := root_of_sum (EndLemmas.isSum π le) e o
  rw [← univ_map (𝔣 := 𝔣) (π.comp (C.in₀ _ _).toRingHom) fun x m => le (Ideal.mem_sup_right (Ideal.mem_map_of_mem (C.in₀ (OO W) D.K) m))] at ro
  obtain ⟨s, k, k'⟩ := ((ev_fix (C.in₂ (OO W) D.K) r).and (eventually_all.2 fun k => inc_res (C.in₀ (OO W) D.K (Ser.X _ (𝔣.var k))))).exists
  have := Sh.SolutionCorrespondence.local_ι 𝔣
  have := EndLemmas.local_comp π l (C.in₀ (OO W) D.K)
  exact h.of_range (π.comp (inc (OO W) s).toRingHom) ro (o.glob a u)
    (fun x => ⟨_, congrArg π (NumberedRoots.inc_ext 𝔣 (C.in₀ (OO W) D.K) ((inc _ s).comp ((SerAux.res _ s).comp (C.in₀ _ _)))
      (fun c u => Ser.X_mem c (.of_map (C.in₀ (OO W) D.K) _ u)) (fun i => (k' i).symm) x).symm⟩)
    fun a => (ra a).elim fun x e => ⟨_, (congrArg π (k x)).trans e⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.OpenConditions
