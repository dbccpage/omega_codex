import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Summand
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing.FlatDescent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.PolydiscFlat
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Scal
open CategoryTheory ArtinSoluble ArtinSoluble.CA IsLocalRing _root_.ArtinAllFields.OperatorCalculus ScalarKoszulComplex RingTheory.Sequence
open _root_.ArtinAllFields.OperatorCalculus.Mod (ho htpy_iff)
open HomologicalComplex (homologyMap homologyMap_comp homologyMap_id)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O A B L ι : Type} {κ : Type*} [CommRing O] [IsCoef p O] [CommRing A] [CommRing B] [Field L]

attribute [local instance] HasDerivedCategory.standard in
theorem kos_end {l : List A} (reg : IsWeaklyRegular A l.reverse) {j P} (e : P = kosList j l) (f : P ⟶ P) : ∃ c : A, Htpy f (c • 𝟙 _) := by
  subst e
  have := kos_proj j l
  have k : DerivedCategory.Q.obj (kosList j l) ≅ (DerivedCategory.singleFunctor _ j).obj (.of A (A ⧸ Ideal.ofList l)) := (kos_res j l reg).some
  obtain ⟨g, hg⟩ := (DerivedCategory.singleFunctor _ j).map_surjective (k.inv ≫ DerivedCategory.Q.map f ≫ k.hom)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (g.hom 1)
  obtain rfl : g = c • 𝟙 _ := ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext_ring (hc.symm.trans (congrArg (Ideal.Quotient.mk _) (mul_one c).symm))))
  have q : DerivedCategory.Q.map f = DerivedCategory.Q.map (c • 𝟙 _) := by simpa using congrArg (k.hom ≫ · ≫ k.inv) hg.symm
  let i := DerivedCategory.quotientCompQhIso (ModuleCat.{0} A)
  exact ⟨c, htpy_iff.2 ((CochainComplex.IsKProjective.Qh_map_bijective (kosList j l) _).1 ((NatIso.naturality_2 i f).symm.trans (by rw [q]; exact NatIso.naturality_2 i (c • 𝟙 (kosList j l)))))⟩

theorem exists_completedLocalRing (p : ℕ) [Fact p.Prime] [IsNoetherianRing A] [FFinite p A] [IsCNL B] (x : A →+* B) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (_ : FFinite p C) (u : A →+* C) (g : C →+* B), PEtale p u ∧ IsLocalHom g ∧
      (∀ K, PatchedCrossing.Col x K ⊥ → PatchedCrossing.Col g (K.map u) ⊥) ∧ (∃ v : Localization.AtPrime ((maximalIdeal B).comap x) →+* C, v.Flat ∧ u = v.comp (algebraMap _ _)) ∧ x = g.comp u := by
  let 𝔰 := (maximalIdeal B).comap x
  have le : 𝔰.map x ≤ maximalIdeal B := Ideal.map_comap_le
  obtain ⟨C, _, ff, u, c, et, v⟩ : ∃ (C : Type) (_ : CommRing C) (_ : FFinite p C) (u : A →+* C), AdicCompletionLimits.IsLocalisedAdicCompletion 𝔰 𝔰.primeCompl u ∧ PEtale p u ∧
      ∃ v : Localization.AtPrime 𝔰 →+* C, v.Flat ∧ u = v.comp (algebraMap _ _) :=
    ⟨_, _, inferInstance, _, AdicCompletionLimits.isCpl (I := 𝔰) (M := 𝔰.primeCompl) (Localization.AtPrime 𝔰), (PEtale.adicCompletion _ _ _).comp (Stalk.etale_loc _), _,
      RingHom.flat_algebraMap_iff.2 inferInstance, rfl⟩
  obtain ⟨lo, m, -⟩ := c.isLocalRing le_rfl
  obtain ⟨g, e⟩ := c.lift (y := x) ⟨ArtinAllFields.complete_of_le (J := maximalIdeal B) inferInstance (IsNoetherian.noetherian _) (le.trans Ideal.le_radical), fun a ha => not_not.1 ha⟩
  replace le := (congrArg (Ideal.map · 𝔰) e).ge.trans le
  exact ⟨C, _, @IsCNL.mk C _ lo c.noetherian (m ▸ c.complete), ff, u, g, et, ⟨fun b hb => not_not.1 fun k => le (by rw [← Ideal.map_map, m]; exact Ideal.mem_map_of_mem g k) hb⟩,
    fun K k => .of_comp c (le.trans (maximalIdeal_le_jacobson _)) (e ▸ k), v, e⟩

theorem flat_of_col [IsNoetherianRing A] {g : A →+* B} {K} (tf : K ≤ RingHom.ker g) (h : PatchedCrossing.Col g K ⊥) : (Ideal.Quotient.lift K g tf).Flat :=
  AdicCompletionLimits.flat_of_colon _ fun J J' => Ideal.Quotient.mk_surjective.forall.2 fun a y c => by
    have e (J : Ideal (A ⧸ K)) : J.map (Ideal.Quotient.lift K g tf) = ⊥ ⊔ (J.comap (Ideal.Quotient.mk K)).map g := by
      conv_lhs => rw [← J.map_comap_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.map_map]
      exact (bot_sup_eq _).symm
    rw [e, e]; exact h (a := a) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) fun b => c (Ideal.Quotient.mk K b)

theorem p_mem [IsLocalRing B] {x : ArtinAllFields.Pt O (S.Tor (n + 1)) B} (seed : S.IsSeedPt x.centre) : (p : B) ∈ maximalIdeal B :=
  map_natCast x p ▸ (seed.eis_le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) : x p ∈ maximalIdeal B)

open Iwasawa in
theorem regular_sheet [IsCNL B] [IsCM B] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large) {x : ArtinAllFields.Pt O (S.Tor (n + 1)) B}
    (seed : S.IsSeedPt x.centre) (tf : tors O _ ≤ RingHom.ker x) (fl : PatchedCrossing.Col x (tors O _) ⊥) {l : List B} (len : l.length = codim (n + 1) S)
    (sp : Ideal.ofList l = Th.sheet x) : IsWeaklyRegular B l := by
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O).out 5 1).1 (show (maximalIdeal O).IsPrincipal from ⟨_, IsCoef.maximalIdeal_eq⟩)
  have : IsCM O := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _
  have := IsCM.iwasawa (A := O) (p := p) (S.Tor (n + 1))
  have := Sheet.isFFinite_coef (p := p) O
  obtain ⟨A, _, _, _, (y : ArtinAllFields.Pt O (S.Tor (n + 1)) A), h, et, _, col, -, (rfl : x = ArtinAllFields.Pt.map y h)⟩ := exists_completedLocalRing p x
  rw [ArtinAllFields.Pt.centre_map] at seed
  have m := p_mem seed
  have := et.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ m)
  have ch : S.IsChart y := ⟨⟨Top.ResolutionSupport.complete y seed.eis_le, seed⟩, inferInstance, et.flat (maximalIdeal_le_jacobson _ m), et, ‹_›⟩
  have : IsRegularLocalRing (A ⧸ (tors O _).map y) := by
    have := RankInduction₂.NumberedRoots.regular_tors O (S.Tor (n + 1))
    have : Nontrivial (A ⧸ (tors O _).map y) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.map_le_of_le_comap (Sheet.tors_le seed)))
    have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
    have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := (tors O _).map y))
    exact reg_of_etale (et.quotient _) (map_nonunit (Ideal.Quotient.mk _) _ m)
  obtain ⟨r, ind, e⟩ := exists_gens re hS ch
  have tf' : (tors O _).map y ≤ RingHom.ker h := Ideal.map_le_of_le_comap tf
  let _ := (Ideal.Quotient.lift _ h tf').toAlgebra
  have : Module.Flat (A ⧸ (tors O _).map y) B := flat_of_col tf' (col _ fl)
  have : IsLocalHom (algebraMap (A ⧸ (tors O _).map y) B) := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a u => (IsUnit.of_map h a u).map _⟩
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := A ⧸ (tors O _).map y) (B := B)
  have reg := ind.isRegular.of_faithfullyFlat (S := B)
  have eq : Ideal.ofList ((List.ofFn r).map (algebraMap _ B)) = Ideal.ofList l := by
    rw [← Ideal.map_ofList, show Ideal.ofList (List.ofFn r) = .span (.range r) from congrArg _ (Set.ext (List.mem_ofFn' r)), ← e, Ideal.map_map, sp, (sheet_hecke re hS ch h).1]; rfl
  refine (IsCM.isRegular (fun a k => le_maximalIdeal (J := .ofList l) (fun t => reg.top_ne_smul (by rw [eq, t, Submodule.top_smul])) (Ideal.subset_span k)) ?_).1
  have := IsCM.length_le_height reg.1
  rwa [eq, List.length_map, List.length_ofFn, ← codim, ← len] at this

variable {Y Y' : ArtinAllFields.OperatorCalculus.Cx L}

def Has (a : κ → (Y ⟶ Y)) (θ : κ → L) (h : ι → κ) (t : ι → L) (j : ℤ) (m : ℕ) : Prop := ∃ (V : ModuleCat.{0} L) (i : V ⟶ Y.homology j) (π : _ ⟶ V),
  m ≤ Module.rank L V ∧ i ≫ π = 𝟙 V ∧ (∀ k, i ≫ homologyMap (a (h k)) j = t k • i) ∧ ∀ k, i ≫ homologyMap (a k) j ≫ π = θ k • 𝟙 V

variable {a : κ → (Y ⟶ Y)} {b : κ → (Y' ⟶ Y')} {θ : κ → L} {h : ι → κ} {t : ι → L} {j : ℤ} {m : ℕ}

theorem Has.pull {q : Y' ⟶ Y} (he : IsHomotopyEquivalence q) (c : ∀ k, b k ≫ q = q ≫ a k) : Has a θ h t j m → Has b θ h t j m := fun ⟨V, i, π, r, e, x, y⟩ => by
  obtain ⟨q, rfl⟩ := he
  have this (k) : homologyMap (b k) j = homologyMap q.hom j ≫ homologyMap (a k) j ≫ inv (homologyMap q.hom j) := by
    rw [← Category.assoc, IsIso.eq_comp_inv, ← homologyMap_comp, c, homologyMap_comp]
  exact ⟨V, i ≫ inv (homologyMap q.hom j), homologyMap q.hom j ≫ π, r, by simpa, fun k => by simp [this, reassoc_of% x k], by simpa [this]⟩

theorem Has.acts (s : Has a θ h t j m) [Module.Finite L (Y.homology j)] (le : Module.finrank L (genEig Y (fun k => a (h k)) t j) ≤ m) {T}
    (c : ∀ k, Commute (homologyMap (a T) j).hom (homologyMap (a (h k)) j).hom) : ActsBy (genEig Y (fun k => a (h k)) t j) (a T) (θ T) := fun v mem => by
  obtain ⟨V, i, π, r, e, x, y⟩ := s
  have li : Function.LeftInverse π.hom i.hom := fun z => congrArg (·.hom z) e
  rw [← rank_range_of_injective _ li.injective, ← Module.finrank_eq_rank, Nat.cast_le] at r
  have eq : LinearMap.range i.hom = genEig Y (fun k => a (h k)) t j := Submodule.eq_of_le_of_finrank_le (le_iInf fun k => by
    rintro _ ⟨z, rfl⟩; exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 (congrArg (·.hom z) (x k)))) (le.trans r)
  obtain ⟨w, hw⟩ := eq.ge ((Submodule.mem_iInf _).2 fun k => Module.End.mapsTo_maxGenEigenspace_of_comm (c k).symm _ ((Submodule.mem_iInf _).1 mem k))
  obtain ⟨z, rfl⟩ := eq.ge mem
  rw [← hw, ← li w, hw, ← map_smul]; exact congrArg (fun f => i.hom (f.hom z)) (y T)

theorem has_kos {c : ℕ} {r : Fin c → A} (reg : IsWeaklyRegular A (Finset.univ.toList.map r).reverse) (g : A →+* L) (z : ∀ i, g (r i) = 0) {Z : ArtinAllFields.OperatorCalculus.Cx A}
    (a : κ → (Z ⟶ Z)) (h : ι → κ) {t : ι → A} {i : kosLine r j ⟶ Z} {π} (e : Htpy (i ≫ π) (𝟙 _)) (x : ∀ k, Htpy (i ≫ a (h k)) (t k • i)) :
    ∃ θ, ∀ d : ℕ, Has (fun k => (tens g).cx.map (a k)) θ h (fun k => g (t k)) (j - d) (c.choose d) := by
  choose θ hθ using fun k => kos_end reg (kosLine_eq j r) (i ≫ a k ≫ π)
  refine ⟨fun k => g (θ k), fun d => ?_⟩
  have H {P Q : ArtinAllFields.OperatorCalculus.Cx A} {u v : P ⟶ Q} (e : Htpy u v) : homologyMap ((tens g).cx.map u) (j - d) = homologyMap ((tens g).cx.map v) (j - d) :=
    ((tens g).F.mapHomotopy e.some).homologyMap_eq _
  have sm {P Q : ArtinAllFields.OperatorCalculus.Cx L} (s : L) (f : P ⟶ Q) (i) : homologyMap (s • f) i = s • homologyMap f i :=
    ShortComplex.homologyMap_smul (a := s) (φ := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) i).map f)
  refine ⟨_, homologyMap ((tens g).cx.map i) _, homologyMap ((tens g).cx.map π) _, ?_, ?_⟩
  · rw [← (HomologicalComplex.homologyMapIso (kosLine_map j (tens g) r).some (j - d)).toLinearEquiv.rank_eq, kosLine_eq, show g ∘ r = _ from funext z, List.map_const']
    exact le_trans (by simp) (choose_le_rank ..)
  · simpa only [Functor.map_comp, CategoryTheory.Functor.map_id, Coeff.coeffComplex_map_smul, sm, homologyMap_comp, homologyMap_id] using
      And.intro (H e) (And.intro (fun k => H (x k)) fun k => H (hθ k))

theorem exists_loc (g : A →+* L) : ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : Algebra A C) (_ : Module.Flat A C) (g' : C →+* L), IsLocalHom g' ∧
    g = g'.comp (algebraMap A C) := by
  have := RingHom.ker_isPrime g
  obtain ⟨f, e⟩ : ∃ f : (RingHom.ker g).ResidueField →+* L, ∀ c, f (algebraMap A _ c) = g c :=
    ⟨_, Ideal.ResidueField.lift_algebraMap (RingHom.ker g) g le_rfl fun _ n => Ne.isUnit n⟩
  exact ⟨Localization.AtPrime (RingHom.ker g), inferInstance, inferInstance, inferInstance, inferInstance, f.comp (residue _), inferInstance, RingHom.ext fun c => (e c).symm⟩

theorem _root_.ArtinAllFields.EF.MC.MainConjecturePropagation.AtSeed.has [Algebra ℤ_[p] O] [IsCNL A] [IsCM A] [FFinite p A] [IsCNL B] [Algebra A B] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
    [∀ j, Algebra O (R j)] {x : StageRingProduct R →+* A} {y : Datum (n + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) A} (h : MC.MainConjecturePropagation.AtSeed B x y δ) (D : Num F) (𝒪 : OrdTh E O)
    (g : B →+* L) (h0 : (p : L) ≠ 0) (on : 𝒪.Th.sheet (δ.map (algebraMap A B)) ≤ RingHom.ker g) (int : S.IsInterior ((δ.map (algebraMap A B)).map g).chr) (V : Set F.Prime) :
    ∃ θ, ∀ d : ℕ, Has (fun T => D.patchedOperatorEnd ((g.comp (algebraMap A B)).comp x) ⊥ T y) θ (fun a : (V \ S.primes : Set _) × ℕ => D.hecke _ S R a.1 a.2)
      (fun a => g ((𝒪.Th.hecke (δ.map (algebraMap A B)) a.1).coeff a.2)) (top (n + 1) D.K - d) ((codim (n + 1) S).choose d) := by
  have := h.finite
  obtain ⟨C, _, _, _, u, k, et, _, -, ⟨v, fl, ev⟩, e⟩ := exists_completedLocalRing p (algebraMap A B)
  have e' : δ.map (algebraMap A B) = (δ.map u).map k := congrArg δ.map e
  have seed := h.seed
  rw [e'] at seed on int ⊢
  rw [ArtinAllFields.Pt.centre_map] at seed
  have := et.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ (p_mem seed))
  have tf : tors (OO O) _ ≤ RingHom.ker (δ.map u) := fun a m => (congrArg u (h.tf m)).trans u.map_zero
  obtain ⟨r, sp, H⟩ := D.exists_summand 𝒪 h.large h.ok h.nb h.lim h.under seed tf
  have reg := regular_sheet 𝒪.real h.large seed tf (.of_lift tf (by convert! h.flat.comp fl using 1; exact Ideal.Quotient.ringHom_ext (congrArg (·.comp δ) ev)))
    (l := (Finset.univ.toList.map r).reverse) (by simp) ((congrArg Ideal.span (by ext; simp)).trans sp)
  obtain ⟨le, hk⟩ : 𝒪.Th.sheet (δ.map u) ≤ RingHom.ker (g.comp k) ∧ ∀ v ∉ S.primes, ∀ i, g ((𝒪.Th.hecke ((δ.map u).map k) v).coeff i) = g.comp k ((𝒪.Th.hecke (δ.map u) v).coeff i) := by
    obtain ⟨_, _, _, -, z, f, _, -, ch, e⟩ := ScalarKoszulComplex.exists_chart _ seed
    rw [e] at on ⊢
    have a := sheet_hecke 𝒪.real h.large ch f
    have b := sheet_hecke 𝒪.real h.large ch (k.comp f)
    have le : 𝒪.Th.sheet (z.map f) ≤ RingHom.ker (g.comp k) := a.1.le.trans (Ideal.map_le_of_le_comap fun _ m => on (b.1.ge (Ideal.mem_map_of_mem _ m)))
    refine ⟨le, fun v m i => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, F.prime w = v := ⟨_, F.prime_place v⟩
    have m := mt S.prime_mem_primes.2 m
    exact ((RingHom.sub_mem_ker_iff _).1 (on (b.2 w m i))).symm.trans ((RingHom.sub_mem_ker_iff (g.comp k)).1 (le (a.2 w m i)))
  obtain ⟨C', _, _, _, _, g', _, q⟩ := exists_loc (g.comp k)
  have q' : g.comp (algebraMap A B) = g'.comp ((algebraMap C C').comp u) := by rw [e]; exact congrArg (·.comp u) q
  obtain ⟨i, π, ret, hh⟩ := H C' (algebraMap C C') _ rfl (.of_map g' _ (by
      rw [map_mul, map_natCast]; exact h0.isUnit.mul ((congrArg IsUnit (RingHom.congr_fun q' (x y.disc))).mp (h.disc.map g))))
    (fun I c => int I ⟨c.1, fun a m => Units.ext ((RingHom.congr_fun q _).trans (by
      simpa only [Units.val_one, map_one] using! congrArg (fun z => ResidueField.lift g' z.1) (c.2 a m)))⟩) ⊥ (.inl rfl)
  replace reg := reg.of_flat (S := C')
  rw [List.map_reverse, List.map_map] at reg
  refine (has_kos reg g' (fun i => (RingHom.congr_fun q _).symm.trans (le (sp.le (Ideal.subset_span ⟨i, rfl⟩)))) (fun T => D.patchedOperatorEnd _ ⊥ T y)
    (fun a : (V \ S.primes : Set _) × ℕ => D.hecke _ S R a.1 a.2) ret fun a => (hh a.1 a.1.2.2 a.2).1).imp fun θ s d => ?_
  rw [funext fun a : (V \ S.primes : Set _) × ℕ => hk a.1 a.1.2.2 a.2, q, q']
  obtain ⟨i⟩ := nonempty_patF_comp_tens_iso (((algebraMap C C').comp u).comp x) g'
  exact (s d).pull ⟨.ofIso (i.symm.app _), rfl⟩ fun _ => i.inv.naturality _

end ArtinAllFields.EF.Sh.Scal
