import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A} {𝒯 : Set (D.Ops (n + 1) S R × C)} {𝔭 𝔯 : Ideal C} {L : Type} [Field L]
open Sh.OperatorProjectors

variable (D y) in
def topHom (x : StageRingProduct R →+* L) : D.Ops (n + 1) S R →* Module.End L ((D.borelChartComplex ⊥ x y).homology (top (n + 1) D.K)) :=
  (hAlg _ _).toMonoidHom.comp ⟨⟨D.sop ⊥ x y, by rw [Num.sop, Num.op, patchOp_one (h := fun _ _ m _ _ => m)]; rfl⟩, fun _ _ => by simp only [Num.sop, Num.op, patchOp_mul]; rfl⟩

theorem commute_katz (ok : y.Ok) {x' : StageRingProduct R →+* L} (ae : FactorsThroughGerm x') {l : S.LevelClassGroup → A} {la} (ap : D.Approx x l la) (v k) :
    Commute (topHom D y x' (D.hecke _ S R v k)) (topHom D y x' (D.katz _ S (D.kr 𝒪) S la)) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  exact congrArg ModuleCat.Hom.hom ((patchOp_htpy _ _ x' _ _ _ _ ae (.of_forall fun i =>
    Oper.hecke_zeta (Side.isStdZ (D.isLev S _) (ok.ring _).nil (StageRingComparison.isKernel _ (ok.ring _).nil) (ap.cls i)) _ _) _).some.homologyMap_eq _)

theorem AtSeed.isLocalHom (h : AtSeed C x y δ) : IsLocalHom δ := ⟨fun a u => by_contra fun m => by
  have l : Pat.IsLim StageUltrafilter₃ (Pat.lim W (S.Tor (n + 1))) := Pat.isLim ..
  obtain ⟨a, rfl⟩ := l.surj a
  obtain ⟨ψ, -, k⟩ := h.under
  obtain ⟨G, g⟩ := l.exists_mem_pow
  obtain ⟨G', g'⟩ := h.lim.exists_mem_pow
  replace g := g 1
  replace g' := g' 1
  simp only [pow_one] at g g'
  obtain ⟨b, e⟩ := u.exists_right_inv
  obtain ⟨b, rfl⟩ := h.lim.surj b
  have e := (g' ((fun i => ψ i (a i)) * b - 1)).1 (by rw [x.map_sub, x.map_mul, ← k, e, x.map_one, sub_self]; exact zero_mem _)
  obtain ⟨i, m, e, o, o'⟩ := (((g a).1 m).and (e.and ((Ultrafilter.eventually_not.2 (mt (g 1).2 (by simp))).and (Ultrafilter.eventually_not.2 (mt (g' 1).2 (by simp)))))).exists
  obtain ⟨M, max, le⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 o')
  have := h.finite i.1
  have : IsLocalRing (Pat.StageRing W (S.Tor (n + 1)) i.1) := Pat.StageRing.isLocalRing ..
  have int : (ψ i).toRingHom.IsIntegral := .tower_top (algebraMap W _) _ (by rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral)
  have m : ψ i (a i) ∈ M := (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ int M)).ge (le_maximalIdeal ((Ideal.ne_top_iff_one _).2 o) m)
  exact (Ideal.ne_top_iff_one _).1 max.ne_top (by simpa using sub_mem (M.mul_mem_right (b i) m) (le e))⟩

theorem AtSeed.hecke_seed (h : AtSeed C x y δ) {v : F.Prime} (m : v ∉ S.primes) (k) : (𝒪.Th.hecke (δ.map (algebraMap A C)) v).coeff k -
    algebraMap A C ((∏ i, (1 - Polynomial.C (δ.chr (S.glob i (S.toCl (Gal.frob v)))).1 * .X)).coeff k) ∈ maximalIdeal C := by
  have P := 𝒪.real.partI
  have on := (P.on_map_iff h.large h.near (AdicCompletionLimits.near_map h.near (residue C))).2 ((le_maximalIdeal (P.sheet_ne_top h.large h.near)).trans ker_residue.ge)
  have fr : v.place.IsFrob F.G (Gal.frob v) := let ⟨φ, h⟩ := ArtinSoluble.Place.exists_isFrob F.K v.place
    Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ⟨⟨φ, h.mem⟩, h⟩
  have e := P.hecke_sums h.large on (fun i a m => (residue_eq_zero_iff _).2 (h.seed.eis_le (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i m)))) (mt S.mem_primes.2 m) fr
  rw [(P.atLevel h.large n).hecke_map _ _ h.near on _ (mt S.mem_primes.2 m), F.prime_place] at e
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, ← Polynomial.coeff_map, ← Polynomial.coeff_map, ← Polynomial.coeff_map, e]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]; rfl

variable (h : AtSeed C x y δ) {g : C →+* L} [𝔭.IsPrime] (ker : RingHom.ker g = 𝔭) (on : 𝒪.Th.sheet (δ.map (algebraMap A C)) ≤ 𝔭) (int : contributingFamilies δ 𝔭 = ∅)
  {φ : A →+* L} (hφ : g.comp (algebraMap A C) = φ) {P : F.Prime → Polynomial L} (hP : ∀ v ∉ S.primes, (𝒪.Th.hecke (δ.map (algebraMap A C)) v).map g = P v)
include h ker on int hφ hP

theorem AtSeed.exists_vec {z} (hz : IsWord C 𝒪 δ z) {la : _ → _} (ap : ∀ l ∈ z, D.Approx x (δ ∘ l) (la l)) :
    ∃ Q I v c, Cut g (topHom D y (φ.comp x)) (z.map fun l => D.katz (n + 1) S (D.kr 𝒪) S (la l)).prod Q I v c ∧ c ≠ 0 ∧
      c ∈ D.heckePart (fixedPrimes F) (D.sop ⊥ (φ.comp x) y) P (top (n + 1) D.K) ∧
      (∀ w ∉ S.primes, ∀ i, topHom D y (φ.comp x) (D.hecke _ S R w i) c = g ((𝒪.Th.hecke (δ.map (algebraMap A C)) w).coeff i) • c) ∧ ∀ w, act (algebraMap C 𝔭.ResidueField)
        (fun T => hm ((algebraMap C 𝔭.ResidueField).comp (algebraMap A C)) (top (n + 1) D.K) (D.patchedOperatorEnd x ⊥ T y)) w = 0 → v w ∈ 𝔭 := by
  subst hφ
  obtain ⟨t, df, k⟩ := h.isCutter hz ap fun _ => true
  obtain ⟨le, hk⟩ := k rfl
  have su := D.supp_isSupp (S.ends (fun _ => true) (n + 1))
  obtain ⟨⟨u, r, un, be⟩, e⟩ := h.interior (g := algebraMap C 𝔭.ResidueField) (by rwa [Ideal.ker_algebraMap_residueField]) su
  obtain ⟨v, V, a, mo, k⟩ := exists_cut (fun T => D.patchedOperatorEnd x _ T y) _ df be
  obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic mo
  obtain ⟨c₀, k₀⟩ := (e _).cut (k q d _ _ un)
  obtain ⟨c, k⟩ := Eqv.cut (a' := topHom D y ((g.comp (algebraMap A C)).comp x)) (D.equivalent_chart_complex_of_interior_point h.ok h.large.1 h.lim su h.nb (.inl rfl) (g.comp (algebraMap A C)) (.id L) (h.disc.map g)
    (fun J c => int.le (ker ▸ h.mem_fams_ker_of_contributes g c)) _) (k q d _ g (Ne.isUnit fun e => un.ne_zero (Ideal.algebraMap_residueField_eq_zero.2 (ker.le e))))
  have hk (w) (m : w ∉ S.primes) (i) : topHom D y _ (D.hecke _ S R w i) c = g ((𝒪.Th.hecke (δ.map (algebraMap A C)) w).coeff i) • c := by
    have := k.of_comm (w := .ι C (D.hecke _ S R w i)) (by
      rw [act_ι, map_list_prod]
      exact .list_prod_right _ _ (List.forall_mem_map.2 (List.forall_mem_map.2 fun l m => commute_katz h.ok ((factorsThroughGerm_of_isLim h.lim).comp _) (ap l m) _ _)))
    rwa [act_ι, a, (RingHom.sub_mem_ker_iff g).1 (ker.ge (on (hk w m i)))] at this
  refine ⟨_, _, v, c, k, fun e => ?_, Submodule.mem_iInf _ |>.2 fun b => Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 ?_), hk, fun w e => ?_⟩
  · exact one_ne_zero (((Ideal.map_eq_bot_iff_le_ker g).2 (le.trans (on.trans ker.ge))).le ((k.ann 1).1 (by rw [e, smul_zero])))
  · beta_reduce; rw [← hP _ b.1.2.2, Polynomial.coeff_map]; exact hk _ b.1.2.2 _
  · refine Ideal.algebraMap_residueField_eq_zero.1 (((Ideal.map_eq_bot_iff_le_ker _).2 (le.trans (on.trans 𝔭.ker_algebraMap_residueField.ge))).le ((k₀.ann _).1 ?_))
    rw [← k₀.val, e]; exact map_zero _

theorem AtSeed.exists_pairs {V} (hV : D.heckePart (fixedPrimes F) (D.sop ⊥ (φ.comp x) y) P (top (n + 1) D.K) = V) (one : Module.finrank L V = 1) :
    ∃ 𝒯 : Set (D.Ops (n + 1) S R × C), HeckeLike D δ 𝒯 ∧ KatzLike D 𝒪 x δ 𝒯 ∧ OccursModPrime (D.patchedOperatorEnd x ⊥ · y) (top (n + 1) D.K) 𝒯 𝔭 ∧
      ∀ T τ, ActsBy V (D.sop ⊥ (φ.comp x) y T) τ → ∃ t, (T, t) ∈ 𝒯 ∧ g t = τ := by
  obtain ⟨z, hz⟩ := h.exists_word 𝒪
  have := h.isLocalHom
  choose! la ap using fun (l : S.LevelClassGroup → S.𝔸 (OO W) (n + 1)) (k : CyclicPatchedModules.IsLetter l) => D.exists_approx h.lim (k.map δ)
  obtain ⟨Q, I, v, c, k, ne, mem, hk, occ⟩ := h.exists_vec ker on int hφ hP hz fun l m => ap l (hz.letter l m)
  let ρ := topHom D y (φ.comp x)
  obtain ⟨ζ, uζ, eζ⟩ := k.eigen
  have val {w τ} (e : act g ρ w c = τ • c) : g (v w) = τ := smul_left_injective L ne (by beta_reduce; rw [← k.val, e, map_smul, k.fix ζ c uζ eζ])
  have sp {s} (m : s ∈ V) : ∃ τ : L, τ • c = s :=
    ((finrank_eq_one_iff_of_nonzero' (⟨c, hV.le mem⟩ : V) (by simpa using ne)).1 one ⟨s, m⟩).imp fun _ => congrArg Subtype.val
  have ex {T τ} (e : ρ T c = τ • c) : ∃ t, ρ T c = g t • c ∧ g t = τ := have := val (w := .ι C T) (τ := τ) (by rwa [act_ι]); ⟨_, by rw [this, e], this⟩
  refine ⟨{a | ρ a.1 c = g a.2 • c}, fun w _ m i => ⟨_, hk w m i, h.hecke_seed m i⟩, fun l le nz => ?_, fun w e => ker.le ?_, fun T τ e => ex (e c (hV.le mem))⟩
  · obtain ⟨τ, e⟩ := sp (s := ρ (D.katz _ S (D.kr 𝒪) S (la l)) c) <| hV.le <| (Submodule.mem_iInf _).2 fun b =>
      Module.End.mapsTo_maxGenEigenspace_of_comm (commute_katz h.ok ((factorsThroughGerm_of_isLim h.lim).comp φ) (ap l le) b.1 b.2) _ ((Submodule.mem_iInf _).1 mem b)
    obtain ⟨t, e, -⟩ := ex e.symm
    have hz' : IsWord C 𝒪 δ (l :: z) := { hz with
      letter := List.forall_mem_cons.2 ⟨le, hz.letter⟩, unit := List.forall_mem_cons.2 ⟨nz, hz.unit⟩
      polar := fun i => (hz.polar i).imp fun _ m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩ }
    obtain ⟨_, _, _, c', k', ne', mem', -⟩ := h.exists_vec ker on int hφ hP hz' fun l m => ap l (hz'.letter l m)
    obtain ⟨ζ', u', e'⟩ := k'.eigen
    obtain ⟨r, rfl⟩ := sp (hV.le mem')
    have : g (ζ * t) = g ζ' := smul_left_injective L ne' <| by
      beta_reduce
      rw [← e', List.map_cons, List.prod_cons, map_mul (topHom _ _ _), Module.End.mul_apply, map_smul, eζ, map_smul, map_smul, e, map_mul]; module
    refine ⟨la l, t, ap l le, e, by_contra fun m => ?_⟩
    have := sub_mem ((maximalIdeal C).mul_mem_left ζ m) (le_maximalIdeal (RingHom.ker_ne_top g) ((RingHom.sub_mem_ker_iff g).2 this))
    rw [sub_sub_cancel] at this
    exact this u'
  · rw [RingHom.mem_ker, ← val (w := freeAlgebraRename (·.1.1) w) (τ := g (FreeAlgebra.lift C (·.1.2) w)) (by rw [act_rename₃]; exact act_eigen g (fun a => a.2) w)]
    exact ker.ge (occ _ (by rw [act_rename₃]; exact e _ le_rfl))

end ArtinAllFields.EF.MC.MainConjecturePropagation
