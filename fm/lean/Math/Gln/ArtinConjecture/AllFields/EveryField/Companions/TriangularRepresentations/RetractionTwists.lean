import Gln.ArtinConjecture.AllFields.EveryField.Companions.TriangularRepresentations.GlobalZeros
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂.TriangularRepresentations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing MC
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Module (finrank)
open Iwasawa (mapCoeff mapCoeff_mapCoeff)
open scoped MC.Annihilation

theorem grRank_eq {Γ Λ k σ : Type} {N : ℕ} [Group Γ] [TopologicalSpace Γ] [CommRing Λ] [Field k] (f : Λ →+* k) (r : MatRep Γ (Fin N) Λ) (c : σ → _) (i) :
    grRank f r c i = finrank k (GradedPiece₂ (Z f r) c i) := by
  rw [← (LinearEquiv.piCongrRight fun _ : Γ => LinearEquiv.funUnique Unit k k).finrank_map_eq]
  refine congrArg (fun W : Submodule k (Γ → k) => finrank k W) (le_antisymm (Submodule.span_le.2 ?_) ?_)
  · rintro _ ⟨z, ⟨a, b, d⟩, rfl⟩; exact ⟨_, mem_Gr.2 ⟨z, a, funext b, d, rfl⟩, rfl⟩
  · rintro _ ⟨y, m, rfl⟩
    obtain ⟨z, a, b, d, rfl⟩ := mem_Gr.1 m
    exact Submodule.subset_span ⟨z, ⟨a, congrFun b, d⟩, rfl⟩

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u v : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R R' ν k : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Fintype ν] [DecidableEq ν] [Field k]
  {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R} {f : Iwasawa (𝕆 R) 𝒯.G →+* k} {y : MatRep F.G ν R}
attribute [local irreducible] MC.xi

theorem GenericDiagonalCharacters.map {f : R →+* k} {f' : R' →+* k} {r : MatRep u.K.fixingSubgroup ν R} (h : GenericDiagonalCharacters f r) {φ r'} (a : r' = r.map φ) (e : f'.comp φ = f) : GenericDiagonalCharacters f' r' := by
  subst a e; simpa [GenericDiagonalCharacters, show ∀ a, φ (padicIntHom p R a) = padicIntHom p R' a from RingHom.congr_fun (padicIntHom_unique (φ.comp _))] using h

theorem map_eq {Γ : Type} [Group Γ] {f : R →+* k} {f' : R' →+* k} {r : MatRep Γ ν R} {φ r'} (a : r' = r.map φ) (e : f'.comp φ = f) (g) : (r' g).map f' = (r g).map f := by
  subst a e; rfl

section
variable (f)
abbrev fI : 𝕀 R 𝒯.G →+* k := f.comp (inc R _)
abbrev restrictedCoefficientHom : 𝕆 R →+* k := f.comp (algebraMap _ _)
theorem comp_here : (fI f).comp (mapCoeff _ PowerSeries.C) = atU f := RingHom.ext fun a => by
  simp only [RingHom.comp_apply, inc, mapCoeff_mapCoeff, show (𝕆.of R).comp PowerSeries.C = algebraMap R _ from RingHom.ext BoundaryRing₂.ofC]
theorem comp_away : (fI f).comp (algebraMap R⟦X⟧ _) = (restrictedCoefficientHom f).comp (𝕆.of R) := RingHom.ext fun a => by simp only [RingHom.comp_apply, inc, Iwasawa.mapCoeff_algebraMap]
end

theorem rep_apply (r : Retr 𝒯 X T) (g a b) : r.rep y g a b =
    Iwasawa.of _ (r.φ (T.toCl g)) * algebraMap R⟦X⟧ (𝕀 R 𝒯.G) ((onePow R (unitLog₂ (F.ε g) / 𝒯.d (r.φ (T.toCl g)))).1 * .C (y g a b)) := rfl
theorem loc_apply (g a b) : locTw 𝒯.π (cpt y u) g a b = Iwasawa.of _ (𝒯.π g) * algebraMap R (Iwasawa R 𝒯.G) (y (B.loc F.K u.emb g) a b) := rfl
theorem inf_apply (g a b) : atInf y v g a b = (onePow R (unitLog₂ (fixingCyclotomicCharacter g))).1 * .C (y (B.loc F.K v.emb g) a b) := rfl
theorem cpt_apply (g) : cpt y v g = y (B.loc F.K v.emb g) := rfl
local macro "entries " h:ident : term => `(by
  have H := fun g => $h g
  intro _ _ _; simp +contextual only [cpt_apply, rep_apply, loc_apply, inf_apply, H, map_zero, mul_zero, implies_true])

variable (f j) in
include j in
theorem far (h : Small T y) (r : Retr 𝒯 X T) (ne : v ≠ u) : Nice (fI f) (cpt (r.rep y) v) ∧ Z (fI f) (cpt (r.rep y) v) = Z ((restrictedCoefficientHom f).comp (𝕆.of R)) (atInf y v) := by
  have e := (isPos_away (t := true) (j := j) h v).1
  have n : Nice (fI f) (cpt (r.rep y) v) := by rw [r.cpt_away ne]; exact nice_map e _ _ (comp_away f)
  exact ⟨n, ((nice_edge e _).same n (r.cpt_away ne) (comp_away f)).eq⟩

variable (f y) in
structure Tr : Prop where
  dg : GenericDiagonalCharacters (atU f) (locTw 𝒯.π (cpt y u))
  tri : ∃ (N : ℕ) (e : ν → Fin N), e.Injective ∧ ∀ g a b, e b < e a → y g a b = 0

theorem Tr.regular (w : Tr f y) : Regular (atU f) (locTw 𝒯.π (cpt y u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g) :=
  let ⟨_, _, inj, z⟩ := w.tri; w.dg.regular inj (entries z)

theorem nice_loc (h : Small T y) (r : Retr 𝒯 X T) (reg : Regular (atU f) (locTw 𝒯.π (cpt y u)) fun g => padicIntHom p _ (fixingCyclotomicCharacter g)) : Nice (atU f) (locTw 𝒯.π (cpt y u)) := by
  have e : locTw 𝒯.π (cpt y u) = cpt ((r.rep y).map (mapCoeff 𝒯.G PowerSeries.constantCoeff)) u := MonoidHom.ext fun g => Matrix.ext fun a b => by
    simp [-map_div, cpt_apply, rep_apply, loc_apply, r.here, Annihilation.const_onePow]
  rw [e] at reg ⊢; exact nice_cpt ((r.isRep h).localHom _) reg

variable (j) in
include j in
theorem Tr.nice (w : Tr f y) (h : Small T y) (r : Retr 𝒯 X T) (v : B.PrimesAboveP F.K) : Nice (fI f) (cpt (r.rep y) v) := by
  obtain rfl | ne := eq_or_ne v u
  · obtain ⟨_, _, inj, z⟩ := w.tri
    exact nice_cpt (r.isRep h) ((w.dg.map r.cpt_here (comp_here f)).regular inj (entries z))
  · exact (far j f h r ne).1

variable (j) in
include j in
theorem Tr.here (w : Tr f y) (h : Small T y) (r : Retr 𝒯 X T) : Z (fI f) (cpt (r.rep y) u) = Z (atU f) (locTw 𝒯.π (cpt y u)) :=
  ((nice_loc h r w.regular).same (w.nice j h r u) r.cpt_here (comp_here f)).eq

section
variable (a : Conds B F ν (𝕆 R)) (c : Half u × ν → Form u.K.fixingSubgroup ν k)
variable (f) in
def updatedConditions : Conds B F ν k := Function.update (a.map (restrictedCoefficientHom f)) u c
theorem updatedConditions_here : updatedConditions f a c u = c := Function.update_self ..
theorem updatedConditions_away (ne : v ≠ u) : updatedConditions f a c v = fun s => (a v s).map (restrictedCoefficientHom f) := Function.update_of_ne ne ..
theorem xi_def (r : Retr 𝒯 X T) : r.xi t j y f c = xi (fI f) (r.rep y) T (updatedConditions f (away t j y) c) := rfl

variable (t j f y) in
structure Ok : Prop where
  pos : ∀ v, AtEdge (𝕆.of R) (atInf y v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf y v) (a v)
  cyc : ∀ s v, (c s).val (fun g => (locTw 𝒯.π (cpt y u) g).map (atU f) *ᵥ v - v) = 0

theorem Ok.cycles {a c} (h : Ok t j f y a c) (r : Retr 𝒯 X T) : IsCycles (fI f) (r.rep y) (updatedConditions f a c) := fun v => by
  obtain rfl | ne := eq_or_ne v u
  · simp only [updatedConditions_here, map_eq (r.cpt_here (x := y)) (comp_here f)]; exact h.cyc
  · simp only [updatedConditions_away _ _ ne, map_eq (r.cpt_away (x := y) ne) (comp_away f)]; exact (cond_map (h.pos v).2.1 _).cycle
end

variable {x : MatRep F.G (Fin N) R} {a : Conds B F (Fin N) (𝕆 R)} {c : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) k}

section
variable (tri : Tri x) (dg : GenericDiagonalCharacters (atU f) (locTw 𝒯.π (cpt x u)))
include tri dg

theorem exists_piece (h : Small S x) (e : ν → Fin N) (inj : e.Injective) (cv : ∀ a b c, e a ≤ c → c ≤ e b → c ∈ Set.range e) : ∃ y, TriangularBlock x e y ∧ Small S y ∧ Tr f y := by
  obtain ⟨y, b⟩ := tri.exists_triangularBlock e inj cv
  refine ⟨y, b, ⟨⟨h.1.1, fun i l => (h.1.cont (e i) (e l)).congr fun _ => (b ..).symm, fun g m => ?_⟩, fun g i l => ?_, h.tame⟩,
    fun i => ?_, N, e, inj, fun g i l m => (b ..).trans (tri g _ _ m)⟩
  · ext; simp [b g, h.1.unr g m, Matrix.one_apply, inj.eq_iff]
  · simpa only [Matrix.sub_apply, b g, Matrix.one_apply, inj.eq_iff] using h.one g (e i) (e l)
  · simpa only [loc_apply, b _] using dg (e i)

variable (ok : Ok t j f x a c)
include ok

theorem exists_chr (h : Small S x) (i) : ∃ y : MatRep F.G Unit R, TriangularBlock x (fun _ => i) y ∧ Small S y ∧ Tr f y ∧
    ∀ v, GradedPiece₂ (Z ((restrictedCoefficientHom f).comp (𝕆.of R)) (atInf x v)) (fun s => (a v s).map (restrictedCoefficientHom f)) i ≤ (vals fun s => (away t j y v s).map (restrictedCoefficientHom f)).ker := by
  obtain ⟨y, b, s, w⟩ := exists_piece tri dg h (fun _ : Unit => i) (fun _ _ _ => rfl) fun _ _ _ a b => ⟨(), le_antisymm a b⟩
  obtain ⟨q, bq, sq, -⟩ := exists_piece tri dg h (Subtype.val (p := (i ≤ ·))) Subtype.val_injective fun a _ c l _ => ⟨⟨c, a.2.trans l⟩, rfl⟩
  exact ⟨y, b, s, w, fun v => Tri.gr_pos (entries tri) _ F.odd (entries b) (entries bq) (ok.pos v) (isPos_away s v) (isPos_away sq v)⟩

theorem most (h : Good X S x) (l : S ≤ T) (r : Retr 𝒯 X T) (gr : ∀ i, finrank k (GradedPiece₂ (Z (atU f) (locTw 𝒯.π (cpt x u))) c i) ≤ finrank ℚ_[p] u.K / 2 + 1)
    (mv : ∃ γ, 𝒯.d γ = 1 ∧ ∀ n > 0, IsUnit (f (Iwasawa.of _ γ) ^ n - 1)) : Most 𝒯 X S fun T r => xi (fI f) (r.rep x) T (updatedConditions f a c) ≠ 0 := by
  choose y b s w le using exists_chr tri dg ok h.toSmall
  have W : Tr f x := ⟨dg, N, id, fun _ _ => id, tri⟩
  have ex (i) : ∃ d : Half u × Unit → _, IsCond (atU f) (locTw 𝒯.π (cpt (y i) u)) d ∧ GradedPiece₂ (Z (atU f) (locTw 𝒯.π (cpt x u))) c i ≤ (vals d).ker := by
    have n := nice_loc (h.toSmall.mono l) r W.regular
    have n₁ := nice_loc ((s i).mono l) r (w i).regular
    have := n₁.fin
    specialize b i
    refine exists_cond _ (Tri.gr_le (entries tri) (entries b) n n₁ c) (Tri.bd_mem (entries tri) (entries b) n ok.cyc) ((Nat.add_le_add_right (gr i) _).trans ?_)
    rw [n₁.rank]; simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
  choose d cond ld using ex
  filter_upwards [eventually_deepLE_mods, eventually_all.2 fun i => often_xi (x := y i) t j { h with toSmall := s i } ⟨(w i).regular, cond i, mv⟩ (Field.toIsField k)
    (top_unique fun M _ => by
      rw [show M = M () () • 1 by ext; simp]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, map_one _⟩))] with T dp H
  filter_upwards [eventually_all.2 H] with r nz
  generalize r.1 = r at nz
  simp only [xi_def] at nz
  have sm := h.toSmall.mono dp.le
  refine Tri.xi_ne (entries tri) (r.isRep sm) sm.tame (ok.cycles r) (W.nice j sm r) (r := fun i => r.rep (y i)) (fun i => have b := b i; entries b)
    (fun i => r.isRep ((s i).mono dp.le)) (fun i => Ok.cycles (t := t) (j := j) ⟨isPos_away (s i), (cond i).cycle⟩ r) nz fun i v => ?_
  obtain e | ne := eq_or_ne v u
  · subst v; rw [updatedConditions_here, updatedConditions_here, W.here j sm]; exact ld i
  · rw [updatedConditions_away _ _ ne, updatedConditions_away _ _ ne, (far j f sm r ne).2]; exact le i v

theorem zero [NeZero N] (h : Small T x) (r : Retr 𝒯 X T) (gr : finrank k (GradedPiece₂ (Z (atU f) (locTw 𝒯.π (cpt x u))) c ⊤) ≤ finrank ℚ_[p] u.K / 2) :
    xi (fI f) (r.rep x) T (updatedConditions f a c) = 0 := by
  obtain ⟨y, b, s, -, le⟩ := exists_chr tri dg ok h ⊤
  obtain ⟨q, bq, sq, w⟩ := exists_piece tri dg h (Subtype.val (p := (· ≠ ⊤))) Subtype.val_injective fun _ b c _ l => ⟨⟨c, ne_top_of_le_ne_top b.2 l⟩, rfl⟩
  have W : Tr f x := ⟨dg, N, id, fun _ _ => id, tri⟩
  refine Tri.xi_eq (entries tri) (r.isRep h) h.tame (ok.cycles r) (W.nice j h r) (entries bq) (r.isRep sq) (w.nice j sq r) u
    (by rwa [updatedConditions_here, W.here j h]) fun v ne => ?_
  rw [updatedConditions_away _ _ ne, (far j f h r ne).2]
  obtain ⟨e, pos⟩ := isPos_away (t := t) (j := j) s v
  have n := nice_edge e (restrictedCoefficientHom f)
  have := n.fin
  refine (Submodule.finrank_mono (le_inf (Tri.gr_le (entries tri) (entries b) (nice_edge (ok.pos v).1 _) n _) (le v))).trans
    (Nat.le_of_add_le_add_left ((n.rank_ker (cond_map pos.1 _)).trans_le ?_))
  have := Det.two_half v
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; omega
end

theorem exists_factor (q : R →+* R') [IsLocalHom q] (su : Function.Surjective q) (z : ∀ a, q a = 0 → f (algebraMap R _ a) = 0) :
    ∃ f' : Iwasawa (𝕆 R') 𝒯.G →+* k, ∀ a, f' (mapCoeff _ (𝕆.map q) a) = f a := by
  have e : (maximalIdeal (𝕆 R)).map (𝕆.map q) = maximalIdeal _ := by
    rw [BoundaryRing₂.max_eq, BoundaryRing₂.max_eq, ← map_maximalIdeal_of_surjective q su, Ideal.map_map, Ideal.map_map]; exact congrArg (Ideal.map · _) (RingHom.ext (BoundaryRing₂.mapAlg q))
  have : IsHausdorff ((maximalIdeal (𝕆 R)).map (𝕆.map q)) (𝕆 R') := by rw [e]; infer_instance
  have onto : Function.Surjective (𝕆.map q) := surjective_of_mk_map_comp_surjective (I := maximalIdeal _) _ <| Ideal.Quotient.mk_surjective.forall.2 fun x => by
    obtain ⟨m, s, h⟩ := (BoundaryRing₂.dense 1 x).exists
    obtain ⟨s, rfl⟩ := PowerSeries.map_surjective q su s
    obtain ⟨y, hy⟩ := (BoundaryRing₂.isUnit_of_X.pow m).dvd (a := 𝕆.of R s)
    rw [← BoundaryRing₂.mapOf, hy, map_mul, map_pow, BoundaryRing₂.mapOf, PowerSeries.map_X, mul_comm x, ← mul_sub, Ideal.unit_mul_mem_iff_mem _ (BoundaryRing₂.isUnit_of_X.pow m), pow_one, ← BoundaryRing₂.max_eq, ← e] at h
    exact ⟨y, (Ideal.Quotient.eq.2 h).symm⟩
  refine ⟨_, (mapCoeff 𝒯.G (𝕆.map q)).liftOfSurjective_comp_apply (Iwasawa.mapCoeff_surjective onto) ⟨f, ?_⟩⟩
  rw [Iwasawa.ker_mapCoeff _ (Ideal.fg_of_isNoetherianRing _), Ideal.map_le_iff_le_comap]
  refine le_trans (b := (RingHom.ker q).map (algebraMap R _)) (fun a (m : _ = 0) => BoundaryRing₂.memMap.2 fun n => ?_) (Ideal.map_le_iff_le_comap.2 fun a m => ?_)
  · rw [RingHom.mem_ker, ← BoundaryRing₂.coeffMap, m, (BoundaryRing₂.lin n).map_zero]
  · exact (congrArg f (Iwasawa.algebraMap_apply a).symm).trans (z a m)

variable (t j) in
theorem reduce (h : Good X S x) (hc : IsHalf x f c) (tri : ∀ g a b, b < a → f (algebraMap R _ (x g a b)) = 0) (dg : GenericDiagonalCharacters (atU f) (locTw 𝒯.π (cpt x u)))
    (l : S ≤ T) (r : Retr 𝒯 X T) : ∃ (R' : Type) (_ : CommRing R') (_ : IsCNL R') (_ : PComplete p R') (x' : MatRep F.G (Fin N) R') (j' : CompletedUnramifiedIntegers p u.K →+* R')
    (f' : Iwasawa (𝕆 R') 𝒯.G →+* k) (a : _), Tri x' ∧ GenericDiagonalCharacters (atU f') (locTw 𝒯.π (cpt x' u)) ∧ Ok t j' f' x' a c ∧ Good X S x' ∧
      Z (atU f') (locTw 𝒯.π (cpt x' u)) = Z (atU f) (locTw 𝒯.π (cpt x u)) ∧ (∀ γ, f' (Iwasawa.of _ γ) = f (Iwasawa.of _ γ)) ∧
      ∀ T ≥ S, ∀ r : Retr 𝒯 X T, xi (fI f') (r.rep x') T (updatedConditions f' a c) = 0 ↔ r.xi t j x f c = 0 := by
  obtain ⟨R', _, _, q, su, ker⟩ : ∃ (R' : Type) (_ : CommRing R') (_ : Nontrivial R') (q : R →+* R'), Function.Surjective q ∧ ∀ a, q a = 0 ↔ f (algebraMap R _ a) = 0 :=
    ⟨_, inferInstance, inferInstance, _, (f.comp (algebraMap R _)).rangeRestrict_surjective, fun _ => Subtype.ext_iff⟩
  have := isCNL_of_surjective_of_nontrivial q su
  have := IsLocalHom.of_surjective q su
  have := BoundaryRing₂.localMap q
  have : PComplete p R' := .of_mem (maximalIdeal _) (by simpa using map_nonunit q _ (PComplete.mem_maximalIdeal p R))
  obtain ⟨f', hf⟩ := exists_factor q su fun a => (ker a).1
  have e₁ : locTw 𝒯.π (cpt (x.map q) u) = (locTw 𝒯.π (cpt x u)).map (mapCoeff _ q) := MonoidHom.ext fun g => Matrix.ext fun a b => by simp [loc_apply]
  have c₁ : (atU f').comp (mapCoeff _ q) = atU f := RingHom.ext fun a => by
    simp only [RingHom.comp_apply, ← hf, mapCoeff_mapCoeff, show (𝕆.map q).comp (algebraMap R _) = (algebraMap R' _).comp q from RingHom.ext (BoundaryRing₂.mapAlg q)]
  have sq : (𝕆.map q).comp (𝕆.of R) = (𝕆.of R').comp (PowerSeries.map q) := RingHom.ext (BoundaryRing₂.mapOf q)
  have c₂ : (fI f').comp (mapCoeff _ (PowerSeries.map q)) = fI f := RingHom.ext fun a => by simp only [RingHom.comp_apply, ← hf, inc, mapCoeff_mapCoeff, sq]
  have c₃ : (restrictedCoefficientHom f').comp (𝕆.map q) = restrictedCoefficientHom f := RingHom.ext fun a => by simp only [RingHom.comp_apply, ← hf, Iwasawa.mapCoeff_algebraMap]
  have tri : Tri (x.map q) := fun g a b l => (ker _).2 (tri g a b l)
  have W : Tr f' (x.map q) := ⟨dg.map e₁ c₁, N, id, fun _ _ => id, tri⟩
  have sm := h.toSmall.map q
  refine ⟨R', _, ‹_›, ‹_›, x.map q, q.comp j, f', (away t j x).map (𝕆.map q), tri, W.dg, ⟨fun v => ?_, by simp only [map_eq e₁ c₁]; exact hc.cond.cycle⟩, { h with toSmall := sm },
    ((nice_loc (h.toSmall.mono l) r hc.reg).same (nice_loc (sm.mono l) r W.regular) e₁ c₁).eq, fun γ => by rw [← hf, Iwasawa.mapCoeff_of], fun T l r => ?_⟩
  · obtain ⟨e, pos⟩ := isPos_away (t := t) (j := j) h.toSmall v
    have e' := (isPos_away (t := t) (j := q.comp j) sm v).1
    rw [show atInf (x.map q) v = (atInf x v).map (PowerSeries.map q) from MonoidHom.ext fun g => Matrix.ext fun a b => by simp [inf_apply, Det.map_onePow]] at e' ⊢
    rw [show PowerSeries.C.comp ((q.comp j).comp (CharacterCase.CharacterBoundary.unr u.K)) = (PowerSeries.map q).comp (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) from RingHom.ext (by simp)]
    exact ⟨e', pos.map F.odd e _ _ sq e'⟩
  obtain ⟨w, hw⟩ := xi_map (B := B) (r.isRep (h.toSmall.mono l)) (sm.mono l).tame (mapCoeff 𝒯.G (PowerSeries.map q))
  specialize hw k (fI f') (updatedConditions f (away t j x) c)
  rw [c₂] at hw
  rw [xi_def, ← (w.isUnit.map (fI f')).mul_right_eq_zero (b := xi (fI f) _ _ _), ← hw (Ok.cycles ⟨isPos_away h.toSmall, hc.cond.cycle⟩ r), updatedConditions, Annihilation.conds_map, c₃, updatedConditions,
    show r.rep (x.map q) = (r.rep x).map (mapCoeff 𝒯.G (PowerSeries.map q)) from MonoidHom.ext fun g => Matrix.ext fun a b => by simp [-map_div, rep_apply, Det.map_onePow]]

end ArtinAllFields.EF.Companions₂.TriangularRepresentations
