import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.PlaceLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.GeneratorValues
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.EquationCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingSubstitution ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingExistenceDerivation Filter
open scoped ArtinAllFields.Gal.Pres

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]
  {B B₀ : Type} [CommRing B] [CommRing B₀]

def eraseLocalData (Z : WildPrime F → Set ℕ) (P : Loc F n B) : Loc F n B := { P with c := fun v g => ⟨er (Z v) (P.c v g).y, (P.c v g).e⟩ }

theorem eraseLocalData_map (Z : WildPrime F → Set ℕ) (P : Loc F n B) (f : B →+* B₀) : (eraseLocalData Z P).map f = eraseLocalData Z (P.map f) :=
  Loc.ext rfl rfl rfl (funext fun _ => funext fun _ => El.ext (erase_map₂ f).symm rfl)

omit [IsScal p O] in
theorem eraseLoc_eq (Z : WildPrime F → Set ℕ) : eraseLoc O n Z = eraseLocalData Z (uL O F n) := rfl

variable (O) in
def Holds [Algebra O B] (𝔠 : Cond F) (P : Loc F n B) : Prop := ∀ r, 𝔠.Eqn O P r → r = 0

theorem holds_iff [Algebra O B] {𝔠 : Cond F} (f : 𝕃 O F n →ₐ[O] B) :
    Holds O 𝔠 ((uL O F n).map f) ↔ 𝔠.ideal O (uL O F n) ≤ RingHom.ker f := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, Cond.ideal, Ideal.span_eq_bot]; rfl

theorem Holds.map [Algebra O B] [Algebra O B₀] {𝔠 : Cond F} {P : Loc F n B} (h : Holds O 𝔠 P) (f : B →ₐ[O] B₀) :
    Holds O 𝔠 (P.map f) := by
  have e : 𝔠.ideal O P = ⊥ := Ideal.span_eq_bot.2 h
  have := 𝔠.map_ideal P f
  rw [e, Ideal.map_bot] at this
  exact Ideal.span_eq_bot.1 this.symm

theorem Holds.pat [Algebra O B] {𝔠 : Cond F} {P : Loc F n B} (h : Holds O 𝔠 P) (o : ∀ v ∈ 𝔠.tie, Odd n) (v g) :
    IsAllowedMatrix (up v.1) (𝔠.cut v) (v ∈ 𝔠.tie) (P.c v g).y :=
  ⟨fun i k a => h _ (.tri v g i k a), fun i k a => h _ (.cut v g i k a), fun t i k a => h _ (.half v g i k t a),
    fun t => (swap_invariant_iff_halves_eq (o v t) fun i k a => h _ (.half v g i k t a)).2 fun i k => sub_eq_zero.1 (h _ (.tie v g i k t))⟩

omit [Fact p.Prime] in
theorem pres_hom [IsLocalRing B] (N : Pres.Nil p (maximalIdeal B)) {G : Type} [Group G] [TopologicalSpace G] {t : Fin n → B}
    {x : G → El n B} (h : ArtinAllFields.EF.RankInduction₂.IsHom t x) (r : ∀ g (a : ElementCoordinate n), a.val (x g) ∈ maximalIdeal B) :
    Pres.IsHom t (maximalIdeal B) x := by
  obtain ⟨k, e⟩ := N.pow
  refine ⟨h.one, h.mul, (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun g => sub_one_mem_el_of_coord_mem (r g)⟩
  have : ∀ᶠ g' in nhds g, ∀ a : ElementCoordinate n, a.val (x g') - a.val (x g) ∈ maximalIdeal B ^ k :=
    eventually_all.2 fun a => isCont_eventually (h.cont a) k g
  filter_upwards [this] with g' hg
  rw [← Rep.of_val (x g'), ← Rep.of_val (x g)]
  exact congrArg ElementCoordinate.of (funext fun a => sub_eq_zero.1 (by simpa [e] using hg a))

theorem det_tri {s : Bool} (t : Fin n → B) {y : Mat n B} (h : y ∈ tri n B s) : (toMat t y).det = ∏ i, y i i := by
  have e (i) : toMat t y i i = y i i := by simp [toMat_apply]
  simp only [← e]
  cases s
  · refine Matrix.det_of_isLowerTriangular _ fun i k l => ?_
    rw [toMat_apply, h i k (by simpa [Out] using l), mul_zero]
  · refine Matrix.det_of_isUpperTriangular fun i k l => ?_
    rw [toMat_apply, h i k (by simpa [Out] using l), mul_zero]

theorem lift_loc [IsLocalRing B] [IsLocalRing B₀] [Algebra O B] [Algebra O B₀] (L : ∀ v : WildPrime F, LocBasis v.1) {𝔠 : Cond F}
    (hv : 𝔠.Valid n) (sy : ArtinAllFieldsProofs.ErasingExistenceDerivation.Sym (n := n) 𝔠) {Z : WildPrime F → Set ℕ} (hZ : ∀ v ∈ 𝔠.tie, Z v ⊆ {n / 2} ∨ Z v = .univ)
    {π : B →+* B₀} (sm : Pres.Small p π (maximalIdeal B₀))
    {Q : Loc F n B} (Ql : IsLoc Q) (Qh : Holds O { 𝔠 with cut := 𝔠.cut ⊔ Z } Q) (Qm : ∀ a, Q.co a ∈ maximalIdeal B)
    {P : Loc F n B₀} (Pl : IsLoc P) (Ph : Holds O 𝔠 P) (Pm : ∀ a, P.co a ∈ maximalIdeal B₀) (PQ : eraseLocalData Z P = Q.map π)
    (γ : LCo F n → B) (hγ : ∀ a ∈ erasedVars (n := n) L 𝔠 Z, π (γ a) = P.co a) :
    ∃ o : {x : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z x.1 x.2.1 x.2.2} → B, (∀ x, π (o x) = 0) ∧
      ∀ (B' : Type) [CommRing B'] [IsLocalRing B'] [Algebra O B'] (f : B →ₐ[O] B') [IsLocalHom f], (∀ x, f (o x) = 0) →
        ∃ P' : Loc F n B', IsLoc P' ∧ Holds O 𝔠 P' ∧ (∀ a, P'.co a ∈ maximalIdeal B') ∧ eraseLocalData Z P' = Q.map f ∧
          ∀ a ∈ erasedVars (n := n) L 𝔠 Z, P'.co a = f (γ a) := by
  have lπ : IsLocalHom π := sm.surj.isLocalHom
  have hm : (maximalIdeal B₀).comap π = maximalIdeal B := maximalIdeal_comap π
  have N : Pres.Nil p (maximalIdeal B) := hm ▸ sm.comap
  have od (v) (t : v ∈ 𝔠.tie) : Odd n := (hv.tie v t).1
  have G (v) : Good n (𝔠.cut v) (v ∈ 𝔠.tie) (Z v) := ⟨od v, sy v, hZ v⟩
  have Qp (v g) : IsAllowedMatrix (up v.1) (𝔠.cut v) (v ∈ 𝔠.tie) (Q.c v g).y :=
    have := Qh.pat od v g
    ⟨this.tri, fun i k a => this.cut i k (across_mono Set.subset_union_left a), this.half, this.tie⟩
  have Qe (v g) : er (Z v) (Q.c v g).y = (Q.c v g).y := by
    ext i k
    rw [erase_apply₂]; split_ifs with a
    exacts [((Qh.pat od v g).cut i k (across_mono Set.subset_union_right a)).symm, rfl]
  have Pt : P.t = π ∘ Q.t := congrArg Loc.t PQ
  have Pc (v g) : (⟨er (Z v) (P.c v g).y, (P.c v g).e⟩ : El n B₀) = (Q.c v g).map π := congrArg (fun z : Loc F n B₀ => z.c v g) PQ
  have H (v) := lift_place (L v) (G v) sm (t := Q.t) (q := Q.c v) (hm ▸ pres_hom N (Ql.comp v) fun g a => Qm (.c v g a)) (Qp v) (Qe v)
    (x := P.c v) (Pt ▸ pres_hom sm.nil (Pl.comp v) fun g a => Pm (.c v g a)) (Ph.pat od v) (fun g => congrArg El.y (Pc v g))
    (fun g => congrArg El.e (Pc v g)) (fun g => .of fun i k => γ (.c v g (.y i k))) fun g hg i k fr => by
      rw [Matrix.of_apply, hγ _ ⟨v, g, i, k, rfl, fr, hg⟩]; simp [Loc.co, ElementCoordinate.val, Matrix.one_apply_ne fr.1]
  choose o o0 ho using H
  refine ⟨fun x => o x.1.1 x.1.2.1 x.1.2.2, fun x => o0 _ _ _, fun B' _ _ _ f _ hf => ?_⟩
  choose X lc hX gen X1 mul using fun v => ho v (RingHom.ker f) fun i k fr => hf ⟨(v, i, k), fr⟩
  have lf : IsLocalHom (f : B →+* B') := ⟨fun a h => IsUnit.of_map f a h⟩
  let P' : Loc F n B' := { Q.map f with c := fun v g => (X v g).map f }
  have Q'l : IsLoc (Q.map f) := Rep.loc_map (f : B →+* B') Ql
  have Q'h := Qh.map f
  have d (v g i) : (X v g).y i i = (Q.c v g).y i i := by rw [← (hX v g).2.1, erase_apply_diag]
  have P'p (v g) : IsAllowedMatrix (up v.1) (𝔠.cut v) (v ∈ 𝔠.tie) (P'.c v g).y := (hX v g).1.map (f : B →+* B')
  have Q'p (v g) : IsAllowedMatrix (up v.1) (𝔠.cut v) (v ∈ 𝔠.tie) ((Q.map f).c v g).y := (Qp v g).map (f : B →+* B')
  have d' (v g i) : (P'.c v g).y i i = ((Q.map f).c v g).y i i := congrArg f (d v g i)
  have e' (v g) : (P'.c v g).e = ((Q.map f).c v g).e := congrArg (f ∘ ·) (hX v g).2.2.1
  refine ⟨P', ⟨Q'l.chr, fun v => ⟨?_, fun g h => ?_, fun a => ?_⟩, fun v g m => ⟨?_, fun j => ?_⟩⟩, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · exact ((Pres.sub_ker (f : B →+* B')).1 (X1 v)).trans (El.map_one _)
  · exact ((Pres.sub_ker (f : B →+* B')).1 (mul v g h)).symm.trans (map_groupMul Q.t (f : B →+* B') _ _)
  · have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1 (v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
    exact .of_isLocallyConstant ((lc v).comp fun z => a.val (z.map f))
  · rw [det_tri _ (P'p v g).tri, ← (Q'l.tors v g m).1, det_tri _ (Q'p v g).tri]; simp only [d']
  · rw [← (Q'l.tors v g m).2 j, El.a, El.a, minor_tri _ (P'p v g).tri, minor_tri _ (Q'p v g).tri]; simp only [d', e']; rfl
  · cases hr with
    | w => exact Q'h _ .w
    | tri v g i k a => exact (P'p v g).tri i k a
    | chr v g i => rw [d']; exact Q'h _ (.chr v g i)
    | tors v g j a => rw [e']; exact Q'h _ (.tors v g j a)
    | wt v g i k a b => exact Q'h _ (.wt v g i k a b)
    | zero j a => exact Q'h _ (.zero j a)
    | cut v g i k a => exact (P'p v g).cut i k a
    | half v g i k a b => exact (P'p v g).half a i k b
    | tie v g i k a => exact sub_eq_zero.2 ((swap_invariant_iff_halves_eq (od v a) ((P'p v g).half a)).1 ((P'p v g).tie a) i k)
    | modp c a b => exact Q'h _ (.modp c a b)
  · have q (a) : (Q.map f).co a ∈ maximalIdeal B' := by rw [Rep.loc_co_map]; exact map_nonunit (f : B →+* B') _ (Qm a)
    rcases a with a | j | ⟨v, g, a⟩
    · exact q (.par a)
    · exact q (.t j)
    · show a.val ((X v g).map f) ∈ _
      rw [Rep.val_map]
      refine map_nonunit (f : B →+* B') _ ?_
      have r := (hX v g).2.2.2
      rw [hm] at r
      rcases a with ⟨i, k⟩ | j
      · exact r.1 i k
      · simpa [ElementCoordinate.val] using r.2 j
  · refine Loc.ext rfl rfl rfl (funext fun v => funext fun g => El.ext ?_ (e' v g))
    show er (Z v) ((X v g).y.map (f : B →+* B')) = (Q.c v g).y.map (f : B →+* B')
    rw [erase_map₂, (hX v g).2.1]
  · rintro _ ⟨v, g, i, k, rfl, fr, hg⟩
    have := gen v g hg i k fr
    simp [P', Loc.co, ElementCoordinate.val, Matrix.one_apply_ne fr.1, this]

end ArtinAllFieldsProofs.LocalCocycleObstruction
