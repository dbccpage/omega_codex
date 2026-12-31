import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.TorusStalkExtension
import Gln.ArtinConjecture.AllFields.Lifts.IwasawaQuotients.TangentVectors
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Units.Basis
import Gln.ArtinConjecture.AllFields.Lifts.LinkedCharacters.WordSequenceTheorem
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev CyclicPatchedModules MovedPoints
open LinkedCharacters (red_le red_ge red_map red_sup red_ne)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [CommRing R'] {Pa : Patched E O}
  [IsCNL R] [IsCNL R'] [PComplete p R] [PComplete p R'] [PerfectField (ResidueField R)] [PerfectField (ResidueField R')] {y : (ℕ → Iwasawa O Γ) →+* R}
  {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R} {𝔯 : Ideal R} {x : ArtinAllFields.Pt O Γ R}

theorem Sheet.map {δ : S.Tor (n + 1) →ₜ* Γ} (h : Sheet δ x 𝔯) (et : PEtale p x) {g : R →+* R'} (eg : PEtale p g) (ne : 𝔯.map g ≠ ⊤) : Sheet δ (x.map g) (𝔯.map g) := by
  have := FFinite.of_completeNoetherianLocal p R; have := FFinite.of_completeNoetherianLocal p R'; have := LinkedCharacters.isCohenMacaulay_of_pEtale et; have := LinkedCharacters.isCohenMacaulay_of_pEtale (x := x.map g) (eg.comp et)
  refine ⟨LocalRingTheory.cyc_map h.cyc (eg.flat (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R'))) ne, ?_⟩
  rw [← red_map]; exact LinkedCharacters.regular_map eg h.smooth (by rw [red_map]; exact red_ne ne)

theorem sheet_one (hS : S.Ample) {δ : S.Tor 1 →ₜ* Γ} (par : IsPar δ) (et : PEtale p x) (le : S.GlobalCharacterIdeal O 0 ≤ (x.pull δ).centre) : Sheet δ x ((S.GlobalCharacterIdeal O 0).map (x.pull δ)) := by
  have := FFinite.of_completeNoetherianLocal p R; have := LinkedCharacters.isCohenMacaulay_of_pEtale et
  have e : (S.GlobalCharacterIdeal O 0).map (x.pull δ) = _ := LocalRingTheory.map_IU_last_eq_AI (N := 0) δ x
  refine ⟨isCyc_one hS ((CyclicPatchedModules.Sd.flat_par par).comp (LinkedCharacters.isStalk et).flat) le, ?_⟩
  have := LinkedCharacters.regular_global (n := 0) hS par et (e.ge.trans (Ideal.map_le_iff_le_comap.2 le)) (LinkedCharacters.regular_bot et) fun _ _ _ => bot_le
  rwa [bot_sup_eq, ← e] at this

open GaloisLifts.Cut in
theorem tan_le {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [IsCoef p (WittVector p κ)] {x : ArtinAllFields.Pt O Γ (Stalk p κ Γ)} {I}
    (h : IsRegularLocalRing (_ ⧸ red p x I)) (hx : ∀ t, IsOfFinOrder t → LocalRingTheory.ch x t = of _ t) :
    Module.finrank κ (tan I {t | IsOfFinOrder t}) ≤ (maximalIdeal (_ ⧸ red p x I)).spanFinrank := by
  obtain ⟨s, c, sp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal (_ ⧸ red p x I)))
  have loc := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := red p x I))
  obtain ⟨l, hl⟩ := (Ideal.Quotient.mk_surjective (I := red p x I)).hasRightInverse
  have gen : red p x I ⊔ Ideal.span (l '' s) = maximalIdeal _ := by
    rw [← Ideal.comap_map_quotientMk, Ideal.map_span, Function.LeftInverse.image_image hl, Ideal.span, sp, maximalIdeal_comap]
  have b := Module.finBasis κ (tan I {t | IsOfFinOrder t})
  choose d mul dI dW dg using fun i => (GaloisLifts.Cut.mem_tan.1 (b i).2).1
  suffices LinearIndependent κ fun i (a : s) => d i (l a) by simpa [c] using this.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun a z => Fintype.linearIndependent_iff.1 b.linearIndependent a (Subtype.ext (funext fun t => ?_))
  obtain ⟨K, hK⟩ : ∃ K : Ideal (Stalk p κ Γ), ∀ r, r ∈ K ↔ r ∈ maximalIdeal _ ∧ ∑ i, a i * d i r = 0 :=
    ⟨⟨⟨⟨{r | r ∈ maximalIdeal _ ∧ ∑ i, a i * d i r = 0}, fun u v => ⟨add_mem u.1 v.1, by simp [mul_add, Finset.sum_add_distrib, u.2, v.2]⟩⟩, zero_mem _, by simp⟩,
      fun c r u => ⟨Ideal.mul_mem_left _ _ u.1, by simp [mul, stalkResidue_eq_zero_iff.2 u.1, mul_left_comm (a _) (rs c), ← Finset.mul_sum, u.2]⟩⟩, fun _ => .rfl⟩
  have d1 (i) : d i 1 = 0 := by simpa using dW i 1
  have dp (i) : d i p = 0 := by simpa using dW i p
  obtain ⟨m, ms⟩ := sup_le_iff.1 gen.le
  rw [red_le] at m
  have le : maximalIdeal _ ≤ K := gen.ge.trans (sup_le (red_le.2 ⟨fun r k => (hK _).2 ⟨m.1 k, by simp [dI _ r k]⟩, (hK _).2 ⟨m.2.1, by simp [dp]⟩,
    fun t f => (hK _).2 ⟨m.2.2 t f, by simp [hx t f, dg, d1, fun i => (GaloisLifts.Cut.mem_tan.1 (b i).2).2 t f]⟩⟩)
    (Ideal.span_le.2 (Set.image_subset_iff.2 fun r k => (hK _).2 ⟨ms (Ideal.subset_span ⟨r, k, rfl⟩), by simpa using congrFun z ⟨r, k⟩⟩)))
  have ds (i) : d i (of (WittVector p κ) t - 1) = (b i).1 t := ((d i).map_sub _ _).trans (by rw [d1, dg, sub_zero])
  simpa [ds, dg, d1] using ((hK (of (WittVector p κ) t - 1)).1 (le (stalkResidue_eq_zero_iff.1 (by simp [rs])))).2

theorem Sheet.isSheet {κ : Type} [Field κ] [CharP κ p] [IsAlgClosed κ] [IsCoef p (WittVector p κ)] (hS : S.Ample) {x : ArtinAllFields.Pt O _ (Stalk p κ (S.Tor (n + 1)))} {I}
    (h : Sheet (.id (S.Tor (n + 1))) x I) {χ : _ →* κ} (hx : ∀ t, x (of O t) = algebraMap _ _ (WittVector.teichmuller p (χ t)) * of (WittVector p κ) t) :
    IrreducibleDeformations.IsSheet S I ((n + 1) * (F.d + {v ∈ (S.primes : Set F.Prime) | v.place.IsDeep F.G}.ncard)) := by
  classical
  have one (t) (f : IsOfFinOrder t) : LocalRingTheory.ch x t = of _ t := (hx t).trans <| by
    simp [show χ t = 1 by simpa [sub_eq_zero] using CyclicPatchedModules.Sd.tors_mem (p := p) (by simp) χ f]
  obtain ⟨r, u, -, -, hb⟩ := Pat.UnitBasis.exists_basis (S := S) hS
  have cb := Pat.UnitBasis.card_basis (S := S) hS hb
  generalize hD : F.d + Set.ncard (α := F.Prime) _ = D
  have rk : BaseChange₃.UnitsAndCharacters.rk S.H ℤ_[p] = r + 1 + D := by
    rw [show BaseChange₃.UnitsAndCharacters.rk S.H ℤ_[p] = _ from BaseChange₃.UnitsAndCharacters.rk_pi (p := p) fun v : S.primes => v.1.H]
    have := BaseChange₃.UnitsAndCharacters.rk_split hS.hypU ℤ_[p]; have := hS.rank_U; have k := hS.finrank_homs
    rw [← Set.ncard_coe_finset, Finset.coe_filter] at k; simp only [Finset.mem_coe] at hD; omega
  have top := LinkedCharacters.dim_iwasawa (WittVector p κ) (S.Tor (n + 1))
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (IsDiscreteValuationRing.not_isField (WittVector p κ)),
    show BaseChange₃.UnitsAndCharacters.rk (S.Tor (n + 1)) ℤ_[p] = _ from BaseChange₃.UnitsAndCharacters.rk_pi (p := p) fun _ => S.H, rk, Fin.sum_const, smul_eq_mul, mul_add] at top
  have dr := LinkedCharacters.dim_red x h.cyc.ne h.cyc.reg
  have sm := h.smooth
  have tn := tan_le sm one
  rw [← sm.spanFinrank_maximalIdeal] at dr
  generalize (maximalIdeal (_ ⧸ red p x I)).spanFinrank = d at dr tn
  have ht := h.cyc.height _ _ hb
  have sum := (IsCM.height_add_dim h.cyc.ne).trans top
  obtain ⟨k, e⟩ := ENat.ne_top_iff_exists.1 (Ideal.height_ne_top h.cyc.ne)
  rw [← e] at ht sum; rw [← dr] at sum
  obtain rfl : d = (n + 1) * D + 1 := by norm_cast at ht sum; omega
  exact ⟨h.cyc.flat.imp fun f k => ⟨k.1, fun t => (k.2 t).trans (by simp only [ArtinAllFields.Pt.chr_pull]; exact congrArg _ (one t t.2))⟩, by rw [← dr]; norm_cast, tn⟩

theorem Sheet.extended (H : Pa.Imports) (hS : S.Ample) {δ : S.Tor (n + 1) →ₜ* Γ} (par : IsPar δ) (et : PEtale p (base y)) (hw : ∀ m, AllLetters (w m)) {e}
    (res : Res Pa δ (S.ends e _) y (maximalIdeal R) w 𝔯 val) (h : Sheet δ (base y) 𝔯) {x₀ : ArtinAllFields.Pt O _ R'} (et₀ : PEtale p x₀) {ι : R' →+* R}
    (su : Function.Surjective ((residue R).comp ι)) (comm : x₀.map ι = (base y).pull δ) : ∃ I, Sheet (.id _) x₀ I ∧ 𝔯 = I.map ι :=
  have := FFinite.of_completeNoetherianLocal p R; have := FFinite.of_completeNoetherianLocal p R'
  have ⟨_, c, _⟩ := res
  LinkedCharacters.extended H hS par et hw c.df h et₀ su comm

theorem off {δ : S.Tor (n + 1) →ₜ* Γ} (cy : IsCyc S (x.pull δ) 𝔯) (et : PEtale p x) {C : Ideal R} {t g g' : R} {k : ℕ} (rC : IsRegularLocalRing (R ⧸ C))
    (JC : red p x 𝔯 ⊔ Ideal.span {t} = C) (z : t ^ k * g' ∈ red p x 𝔯) (eg : C ⊔ Ideal.span {g'} = C ⊔ Ideal.span {g}) (co : g ∉ C ⊔ maximalIdeal R ^ 2)
    {f : R →+* R'} (ef : PEtale p f) (top : C.map f = ⊤) (ne : 𝔯.map f ≠ ⊤) : Sheet δ (x.map f) (𝔯.map f) := by
  have := FFinite.of_completeNoetherianLocal p R; have := FFinite.of_completeNoetherianLocal p R'; have := LinkedCharacters.isCohenMacaulay_of_pEtale et; have := LinkedCharacters.isCohenMacaulay_of_pEtale (x := x.map f) (ef.comp et)
  refine ⟨LocalRingTheory.cyc_map cy (ef.flat (maximalIdeal_le_jacobson _ (PComplete.mem_maximalIdeal p R'))) ne, ?_⟩
  replace ne := red_ne (x := x.map f) ne
  rw [← red_map] at ne ⊢
  have le := Ideal.map_le_iff_le_comap.1 (le_maximalIdeal ne)
  have u : t ∉ (maximalIdeal R').comap f := fun m =>
    Ideal.map_le_iff_le_comap.2 (JC.ge.trans (sup_le le ((Ideal.span_singleton_le_iff_mem _).2 m))) (top.ge (Submodule.mem_top (x := 1))) isUnit_one
  obtain ⟨P, min, l⟩ := Ideal.exists_minimalPrimes_le le
  have pr : P.IsPrime := min.1.1
  have nC := (Common.isPrime_of_regular rC).ne_top
  have m : g ∈ maximalIdeal R := sup_le (le_maximalIdeal nC) ((Ideal.span_singleton_le_iff_mem _).2
    (le_maximalIdeal pr.ne_top ((pr.mem_or_mem (min.1.2 z)).resolve_left fun m => u (l (pr.mem_of_pow_mem k m))))) (eg.ge OneModule₂.self_mem)
  obtain ⟨e, r⟩ := LinkedCharacters.sheet (P := P) z (by rw [JC, eg]) (Common.regular_cut rC m co) min.1.2 (fun m => u (l m)) (by
    rw [red, LocalRingTheory.min_sup (LinkedCharacters.tors_le x OneModule₂.self_mem)] at min
    rw [LinkedCharacters.dim_cut nC (LinkedCharacters.reg_coord rC co) m, LinkedCharacters.dim_min (OneModule₂.cm_down cy.reg cy.cm) min]
    exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective ((le_sup_of_le_left le_sup_left).trans JC.le)))
  have eq : P.map f = (red p x 𝔯).map f := by
    rw [e, Ideal.map_sup, sup_eq_left, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
      ← Ideal.unit_mul_mem_iff_mem _ (IsUnit.pow k (not_not.1 u : IsUnit (f t))), ← map_pow, ← map_mul]
    exact Ideal.mem_map_of_mem f z
  rw [← eq] at ne ⊢; exact LinkedCharacters.regular_map ef r ne

set_option maxHeartbeats 600000 in
theorem rung (H : Pa.Imports) (tame : Tame Pa) (hS : S.Ample) {δ : S.Tor (n + 2) →ₜ* Γ} (par : IsPar δ) (et : PEtale p (base y)) (hw : ∀ m, AllLetters (w m))
    (po : ∀ m, ∃ l ∈ w m, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l) {U} (hU : U = (S.GlobalCharacterIdeal O (Fin.last _)).map ((base y).pull δ)) (gl : U ≤ maximalIdeal R)
    (res : Res Pa (δ.comp (S.trunc _)) (S.ends (fun _ => true) _) y (maximalIdeal R) (fun m => Pa.down δ (n + 1) (w m)) 𝔯 val) (h : Sheet (δ.comp (S.trunc _)) (base y) 𝔯) {ν}
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔯)
    (sat : LinkedCharacters.Sat (((base y).pull δ).map (residue R)).chr) (un : ∃ η ∈ S.homs ℤ_[p], IsUnit (S.int ν η)) {g}
    (sh : Links (fun t => base y (of O (δ t))) (𝔯 ⊔ U ⊔ Ideal.span {(p : R)}) (red p (base y) (𝔯 ⊔ U)) (S.int ν 1) (S.int ν F.dε) g)
    {w' : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (hw' : ∀ m, AllLetters (w' m)) (cg : ∀ m, List.Forall₂ (CongruentMod₂ (base y).centre) (w m) (w' m)) :
    ∃ 𝔞 val', Res Pa δ (S.ends (fun _ => true) _) y (maximalIdeal R) w' 𝔞 val' ∧
      ∀ f : R →+* R', PEtale p f → U.map f = ⊤ → 𝔞.map f ≠ ⊤ → Sheet δ ((base y).map f) (𝔞.map f) := by
  have hp := PComplete.mem_maximalIdeal p R
  have := FFinite.of_completeNoetherianLocal p R; have := MovedPoints.charP hp
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, su, e, -⟩ := lowStalk (S := S) hp (movedPointPullback y (δ.comp (S.trunc _)))
  have := FFinite.of_completeNoetherianLocal p R₀
  have hp₀ : (p : R₀) ∈ maximalIdeal R₀ := fun u => hp (map_natCast ι p ▸ u.map ι)
  have : PComplete p R₀ := .of_mem _ hp₀
  have comm : (base y₀).map ι = (base y).pull (δ.comp (S.trunc _)) := congrArg base e
  obtain ⟨I, s₀, rfl⟩ := h.extended H hS par.trunc et (fun m => allLetters_down (hw m)) res st₀.etale su comm
  have st := LinkedCharacters.isStalk et
  have o : IsOverStalk δ (base y) (base y₀) ι := ⟨hS, par, st, st₀, loc, comm, Ideal.map_le_iff_le_comap.1 (hU.ge.trans gl)⟩
  have cyc : IsCyc S (base y₀) I := ⟨s₀.cyc.1, s₀.cyc.2, s₀.cyc.3, by have := s₀.cyc.4; simp only [ArtinAllFields.Pt.chr_pull] at this; exact this, s₀.cyc.5⟩
  have eU := hU.trans (LocalRingTheory.map_IU_last_eq_AI δ (base y))
  have r₀ := LinkedCharacters.regular_global hS par et (eU.ge.trans gl) h.smooth fun s a b => Ideal.map_le_iff_le_comap.1 <| by
    rw [Ideal.map_map, patch_ext residue_surjective o.stalkOverLowerTorus_of_isOverStalk.tower.down (x := s.comp ι) (y := ι) (fun t => by rw [RingHom.comp_apply, o.stalkOverLowerTorus_of_isOverStalk.tower.comm]; exact a t) fun _ => b _]
  rw [← eU] at r₀
  have rC := Common.regular_cut r₀ sh.mem sh.coord
  have pr := Common.isPrime_of_regular rC
  have eC : I.map ι ⊔ U ⊔ Ideal.span {(p : R), S.int ν 1} ⊔ (tors O Γ).map (base y) = red p (base y) (I.map ι ⊔ U) ⊔ Ideal.span {S.int ν 1} := by
    rw [LocalRingTheory.sup_span_pair_eq_sup_sup, ← red_sup, red]
  have lo (J) : LinkedCharacters.locus (fun t => base y (of O (δ t))) J ⊔ (tors O Γ).map (base y) = J ⊔ (tors O Γ).map (base y) := by
    rw [LinkedCharacters.locus, sup_assoc, tors, ArtinAllFields.Pt.map_augIdeal]
    exact congrArg _ (sup_eq_right.2 (Ideal.span_mono (Set.image_subset_iff.2 fun t k => ⟨δ t, δ.toMonoidHom.isOfFinOrder k.1, rfl⟩)))
  obtain ⟨η, hη, un⟩ := un
  obtain ⟨a, ha, ka⟩ := BaseChange₃.kummerClass_surjective_of_hypU hS.hypU (η := PadicInt.toZMod ∘ η) ⟨fun a b => by simp [hη.1], fun g hg => by simp [hη.2 g hg]⟩
  obtain ⟨𝔞, _, -, ⟨v, cut, -⟩, cy, -, -, JC, k, g', z, eg⟩ := LinkedCharacters.step' H (tame hS δ par) o cyc hw po hp (hU.ge.trans gl) res hν rfl sat ha
    (by rw [ka]; exact not_not.1 fun m => (LocalRingTheory.mem_congr (Ideal.mem_of_dvd _ (der_toZMod ν hη) hp) _ le_rfl).1 m un) (congrArg _ hU) rfl rfl
    (LocalRingTheory.reg_of_radical (LinkedCharacters.cm_mod o cyc (congrArg _ eU)) (LinkedCharacters.tors_le (base y) OneModule₂.self_mem) (LinkedCharacters.reg_coord r₀ sh.coord))
    ((pr.radical_le_iff.2 (le_sup_left.trans eC.le)).antisymm (eC.ge.trans (sup_le Ideal.le_radical (LinkedCharacters.tors_le _ (LocalRingTheory.sup_span_pair_eq_sup_sup.ge OneModule₂.self_mem))))) pr
    (mt Ideal.mem_sup_left sh.coord') sh.mem' (sh.eq.imp (fun e => by rw [e]) fun k => by rwa [Ideal.span_insert, ← sup_assoc])
  obtain ⟨v', cut', -⟩ := cut.congr (w := Pa.onSeq δ (fun _ => true) w') Ideal.IsPrime.ne_top' (null_words (𝔟 := (base y).centre) 
    (x := (Ideal.Quotient.mk (maximalIdeal R)).comp y) (w := w) (w' := w') (fun _ m => (Ideal.Quotient.eq_zero_iff_mem (I := maximalIdeal R)).2 m)
    ((Pa.ch δ).Z _ S) fun m => List.forall₂_iff_zip.2 ⟨(cg m).length_eq, fun k => H.Z_sub_mem hS (isSupport_ends _) le_rfl
      (hw m _ (List.of_mem_zip k).1) (hw' m _ (List.of_mem_zip k).2) (List.forall₂_zip (cg m) k)⟩)
  exact ⟨𝔞, _, ⟨v', cut', fun _ => rfl⟩, fun f ef top => off cy et rC (by rw [← eC, ← lo, ← JC, sup_right_comm, lo, red]) ((lo _).le (Ideal.mem_sup_left z))
    (LinkedCharacters.sup_eq_of_le eg (le_sup_left.trans ((lo _).trans eC).le)) sh.coord' ef (top_unique (top.ge.trans (Ideal.map_mono (le_sup_of_le_left (le_sup_right.trans (red_ge _ _).1)))))⟩

end ArtinAllFields.GaloisLifts.DirectSummands
