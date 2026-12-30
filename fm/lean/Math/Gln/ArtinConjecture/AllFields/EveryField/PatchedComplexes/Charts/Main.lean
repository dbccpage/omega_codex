import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.RegularPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Summand
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFlagComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartCharacters
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ Z R O : Type} [CommRing Λ] [CommRing Z] [CommRing R] [CommRing O]
open CategoryTheory
open EisensteinLadder.FlagFilling (ch)
variable {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [IsCNL Z] [IsCNL Λ] {P : GPt F n Λ} {j : Λ →+* Z} {ψ : Fin (n + 1) → S.H →* Z}

variable (P j ψ) in
def dat : Datum (n + 1) Z S := ⟨fun i => (ψ i).toHomUnits, fun v => j ∘ P.η v, fun v => esym (ψ · v.φ)⟩

theorem Chars.numbered (c : Chars P j ψ) (h : IsRep S P) : (dat P j ψ).Numbered := ⟨fun _ => rfl, fun v i =>
  (c.tame v _ (tau_mem v.2) _ (poly_tau h v) i).trans (by simp [Datum.poly, dat, eval_finset_sum, eval₂_finset_sum, eval₂_pow])⟩

theorem Chars.same (c : Chars P j ψ) {e : Eig (n + 1) S Λ} (he : e.BelongsTo₂ P) : (dat P j ψ).Same (e.map j).toDatum where
  δ i := EisensteinLadder.FlagFilling.hom_ext (f := (ψ i).toHomUnits.comp (S.part {v | Wild v.1}).toMonoidHom) (f' := ((e.map j).δ i).comp (S.part {v | Wild v.1}).toMonoidHom)
    fun v g m => Units.ext <| by
      change ψ i (S.part _ _) = j (e.δ i (S.part _ _))
      rw [part_loc]; split_ifs with w
      exacts [by rw [c.wild v w g m, he.δ v w g m], by simp]
  η := funext fun v => congrArg (j ∘ ·) (he.η v).symm
  s := funext₂ fun v k => by
    change esym _ k = j (e.s v k)
    rw [he.s, ← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, revAt_le k.2, map_mul, ← coeff_map, c.roots]
    simp only [sub_eq_add_neg, ← C_neg]
    rw [Finset.prod_X_add_C_coeff _ _ (by simp; omega), Finset.card_fin, Nat.sub_sub_self k.2]
    simp [esym, Finset.mul_sum]
    exact Finset.sum_congr rfl fun I m => by rw [Finset.prod_neg, (Finset.mem_powersetCard.1 m).2, ← mul_assoc, ← mul_pow]; simp

theorem exists_sub (hp : ¬ IsUnit (p : Z)) (ι : W →+* Z) [IsLocalHom ι] {δ : S.Tor N →* Zˣ} (sm : ∀ a, (δ a).1 - 1 ∈ maximalIdeal Z)
    {σ : Type} (η : σ → Z) (hη : ∀ i, η i ∈ maximalIdeal Z) (s : Finset σ) : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (f : C →+* Z), IsLocalHom f ∧
      (∀ c, ∃ w, residue Z (ι w) = residue Z (f c)) ∧ (∀ w, ι w ∈ f.range) ∧ (∀ a, (δ a).1 ∈ f.range) ∧ ∀ i ∈ s, η i ∈ f.range := by
  induction s using Finset.induction with
  | empty =>
    have s : ArtinAllFields.Pt.Small p δ := ⟨maximalIdeal Z, inferInstance, hp, sm⟩
    have e := ArtinAllFields.Pt.ofChr_eq (p := p) ((residue Z).comp ι) (η := (1 : S.Tor N →* _)) (y := (ArtinAllFields.Pt.ofChr ι δ).map (residue Z))
      ⟨⊥, inferInstance, (residue_eq_zero_iff _).2 hp, fun _ => sub_self _⟩ (by simp [ArtinAllFields.Pt.map_apply]) fun a => by rw [ArtinAllFields.Pt.map_apply, ArtinAllFields.Pt.ofChr_of ι s]; exact res_one.2 (sm a)
    exact ⟨_, _, {}, ArtinAllFields.Pt.ofChr ι δ, (Top.Gen.local_ofChr hp ι sm).1, fun c => ⟨_, ((RingHom.congr_fun e c).trans (ArtinAllFields.Pt.ofChr_one _ _)).symm⟩,
      fun w => ⟨_, ArtinAllFields.Pt.ofChr_algebraMap ι w⟩, fun a => ⟨_, ArtinAllFields.Pt.ofChr_of ι s a⟩, by simp⟩
  | insert i s _ ih =>
    obtain ⟨C, _, _, f, _, res, a, b, c⟩ := ih
    obtain ⟨g, hX, hC⟩ : ∃ g : PowerSeries C →+* Z, g .X = η i ∧ ∀ c, g (.C c) = f c :=
      let _ := f.toAlgebra
      let ⟨g, e⟩ := exists_eval (R := C) (maximalIdeal Z) (fun _ : Unit => η i) fun _ => hη i
      ⟨g, e (), g.commutes⟩
    have r (u) : residue Z (g u) = residue Z (f u.constantCoeff) := by
      conv_lhs => rw [u.eq_X_mul_shift_add_const]
      simp [hX, hC, (residue_eq_zero_iff _).2 (hη i)]
    have le : f.range ≤ g.range := fun _ ⟨c, e⟩ => ⟨_, (hC c).trans e⟩
    exact ⟨_, _, {}, g, ⟨fun u h => PowerSeries.isUnit_iff_constantCoeff.2 (.of_map f _ (.of_map (residue Z) _ (r u ▸ h.map _)))⟩, fun u => r u ▸ res _,
      fun w => le (a w), fun t => le (b t), (Finset.forall_mem_insert ..).2 ⟨⟨_, hX⟩, fun i m => le (c i m)⟩⟩

theorem numbered_map {y : Datum N R S} (h : y.Numbered) (f : R →+* O) : (y.map f).Numbered :=
  ⟨fun v => funext fun k => by simp [Datum.map, h.s, esym], fun v i => by simp [Datum.map, h.τ, Datum.poly, eval_finset_sum]⟩

theorem exists_stages (dp : S.IsDeep) (hp : ¬ IsUnit (p : Z)) (x : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) Z) {z : Datum (n + 1) Z S} (sm : z.Small) (nb : z.Numbered)
    (e : ∀ i a, ch x i a = z.δ i a) : ∃ (R : ℕ → Type) (_ : ∀ j, CommRing (R j)) (_ : ∀ j, Algebra ℤ_[p] (R j)) (_ : ∀ j, Algebra W (R j)) (_ : ∀ j, Module.Finite W (R j))
      (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (l : StageRingProduct R →+* A) (y : Datum (n + 1) (StageRingProduct R) S) (δ : _) (a : A →+* Z),
      IsLocalHom a ∧ y.Ok ∧ y.Numbered ∧ Pat.IsLim StageUltrafilter₃ l ∧ y.Under (W := W) l δ ∧ δ.map a = x ∧ y.map (a.comp l) = z := by
  obtain ⟨ι, hι⟩ : ∃ ι : W →+* Z, ∀ w, x.comp (algebraMap _ _) (Pat.ultraLimitHom W fun _ => w) = ι w :=
    ⟨((x.comp (algebraMap _ _)).comp (Pat.ultraLimitHom W)).comp (Pi.constRingHom _ _), fun _ => rfl⟩
  have : IsLocalHom ι := ((local_hom_TFAE ι).out 4 1).1 (by rw [IsCoef.maximalIdeal_eq (p := p)]; simpa using hp)
  have sx (i a) : ch x i a - 1 ∈ maximalIdeal Z := e i a ▸ sm.δ i a
  obtain ⟨B, _, _, f, u, y, _, rfl, rfl, ny, res⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (f : B →+* Z) (u : W →+* B) (y : Datum (n + 1) B S),
      IsLocalHom f ∧ f.comp u = ι ∧ y.map f = z ∧ y.Numbered ∧ ∀ c, ∃ w, residue Z (ι w) = residue Z (f c) := by
    obtain ⟨C, _, _, f, _, res, a, b, c⟩ := exists_sub hp ι (δ := x.chr) (fun t => by rw [chr_prod]; exact prod_small sx t)
      (fun a : _ × _ => z.η a.1 a.2) (fun _ => sm.η _ _) .univ
    let δ (i) := (((Units.coeHom Z).comp (z.δ i)).codRestrict f.range fun a => show (z.δ i a).1 ∈ _ from e i a ▸ b _).toHomUnits
    have vδ (i a) : ((δ i a).1 : Z) = z.δ i a := rfl
    have su := f.rangeRestrict_surjective
    exact ⟨f.range, _, isCNL_of_surjective_of_nontrivial _ su, f.range.subtype, ι.codRestrict _ a, ⟨δ, fun v i => ⟨z.η v i, c (v, i) (by simp)⟩, fun v => esym fun i => (δ i v.φ).1⟩,
      ⟨su.forall.2 fun c h => (IsUnit.of_map f c h).map _⟩, rfl, Datum.ext (by ext; rfl) rfl (by ext; simp [Datum.map, nb.s, esym, vδ]),
      ⟨fun _ => rfl, fun v i => Subtype.ext (by simp [vδ, nb.τ, Datum.poly, eval_finset_sum])⟩, su.forall.2 res⟩
  replace res : Function.Surjective ((residue B).comp u) := residue_surjective.forall.2 fun c => (res c).imp fun w e => (ResidueField.map f).injective e
  have := isLocalHom_of_comp u f
  obtain ⟨a, ⟨ha, hw⟩, -⟩ := existsUnique_point u res f _ hι
  let _ := u.toAlgebra
  let _ := (u.comp (algebraMap ℤ_[p] W)).toAlgebra
  have i1 : IsLocalRing (OO B) := inferInstanceAs (IsLocalRing (ArtinSoluble.UltraRing _))
  have i2 : IsNoetherianRing (OO B) := inferInstanceAs (IsNoetherianRing (ArtinSoluble.UltraRing _))
  have ok := Datum.Small.ok (y := y) ⟨fun i t h => sm.δ i t (by have := h.map f; rwa [map_sub, map_one] at this), fun v i h => sm.η v i (h.map f)⟩ dp
    fun h => hp (map_natCast f p ▸ h.map f)
  have l : Pat.IsLim StageUltrafilter₃ (Sh.lim B) := isLim_lim B
  have su (j) : Function.Surjective (algebraMap B (TruncatedStageRing B j)) := Ideal.Quotient.mk_surjective
  have i3 (j) : Nontrivial (TruncatedStageRing B j) := not_subsingleton_iff_nontrivial.1 fun _ => (FixedFieldPlaces.nil_iff (ok.ring j) 0).1 .zero (isUnit_of_subsingleton _)
  have i4 (j) := IsLocalRing.of_surjective' _ (su j)
  have i5 (j) := isNoetherianRing_of_surjective _ _ _ (su j)
  have nil (j) : nilradical (TruncatedStageRing B j) = maximalIdeal _ := Ideal.ext (FixedFieldPlaces.nil_iff (ok.ring j))
  obtain ⟨δ, un, -⟩ := ok.exists_under W l fun j => by rw [nil, ← map_maximalIdeal_of_surjective _ (su j), ← Ideal.map_pow]; exact Ideal.map_quotient_self _
  have k (b) : a (Sh.lim B (algebraMap B _ b)) = f b := (congrArg a (lim_red B fun _ => b)).trans (ha b)
  refine ⟨TruncatedStageRing B, _, inferInstance, inferInstance, fun j => ?_, OO B, _, i1, i2, Sh.lim B, y.st, δ, a, ((local_hom_TFAE a).out 4 1).1 ?_, ok, numbered_map ny _, l, un, ?_,
    congrArg y.map (RingHom.ext k : (a.comp (Sh.lim B)).comp (algebraMap B _) = f)⟩
  · have := IsLocalHom.of_surjective _ (su j)
    exact RingHom.finite_algebraMap.1 (finite_of_radical ⊥ _ (by rw [Ideal.map_bot]; exact nil j)
      ((residue_surjective.comp (su j)).forall.2 fun b => (res (residue B b)).imp fun w e => congrArg (ResidueField.map (algebraMap B (TruncatedStageRing B j))) e))
  · have : maximalIdeal (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing B)) = ((maximalIdeal B).map (algebraMap B (ArtinSoluble.UltraRing B))).map (algebraMap _ _) := by
      rw [ArtinSoluble.UltraRing.maximalIdeal_eq, ArtinSoluble.UltraRing.maximalIdeal_eq]
    exact this.trans_le (Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun b m => show a (Pat.ultraLimitHom B fun _ => b) ∈ maximalIdeal Z from ha b ▸ map_nonunit f b m))
  obtain ⟨φ, c, d⟩ := un
  refine pt_ext hp sx (RingHom.ext (Tot.ultralimit_surjective.forall.2 fun w => ?_)) fun i t => ?_
  · rw [← hw, RingHom.comp_apply, δ.map_apply, ← Pat.lim_algebraMap, d, ← lim_red]; simp only [AlgHom.commutes]; rfl
  · rw [e]
    change a (δ (ArtinSoluble.Iwasawa.of _ (S.emb i t))) = _
    rw [← Pat.lim_of tendsto_const_nhds, d]; simp only [c]; exact k _

variable (D : Num F) {T : ℕ → Type} [∀ j, CommRing (T j)] [∀ j, Algebra ℤ_[p] (T j)] {L : Type} [Field L]

theorem finrank_congr {Y Y' : ArtinAllFields.OperatorCalculus.Cx L} {f : Y ⟶ Y'} (h : IsHomotopyEquivalence f) {a : D.Ops N S T → End Y} {b : D.Ops N S T → End Y'} (c : Carries f a b) (V t k) :
    Module.finrank L (D.heckePart V a t k) = Module.finrank L (D.heckePart V b t k) := by
  obtain ⟨e, H⟩ : ∃ e : Y.homology k ≃ₗ[L] Y'.homology k, ∀ o, Function.Semiconj e (HomologicalComplex.homologyMap (a o) k).hom (HomologicalComplex.homologyMap (b o) k).hom := by
    obtain ⟨e, rfl⟩ := h
    refine ⟨(e.toHomologyIso k).toLinearEquiv, fun o x => ?_⟩
    have := congrArg (fun f : Y ⟶ Y' => (HomologicalComplex.homologyMap f k).hom x) (c o)
    simp only [HomologicalComplex.homologyMap_comp] at this; exact this
  have m {u : Module.End L _} {v : Module.End L _} (h : Function.Semiconj e u v) (μ x) : e x ∈ v.maxGenEigenspace μ ↔ x ∈ u.maxGenEigenspace μ := by
    have : Function.Semiconj e ⇑(u - μ • 1) ⇑(v - μ • 1) := fun x => by simp [h x]
    simp only [Module.End.mem_maxGenEigenspace, Module.End.pow_apply, ← this.iterate_right _ x, e.map_eq_zero_iff]
  refine ((LinearEquiv.ofEq _ _ (Submodule.ext fun x => ?_)).trans (e.ofSubmodule' _)).finrank_eq
  simp only [Num.heckePart, genEig, Submodule.mem_comap, Submodule.mem_iInf, LinearEquiv.coe_coe, m (H _)]

theorem supports (large : S.Large) {y : Datum N (StageRingProduct T) S} (ok : y.Ok) (nb : y.Numbered) {x : StageRingProduct T →+* L} (ae : FactorsThroughGerm x) (di : x y.disc ≠ 0)
    (int : ∀ I, S.IsFamily I → ∃ a ∈ S.U, ∏ i, x (y.δ i (S.torusElementOfFamily I a i)) ≠ 1) (V t k) :
    Module.finrank L (D.heckePart V (D.sop ⊥ x y) t k) = Module.finrank L (D.heckePart V (D.sop ⊤ x y) t k) := by
  have H (𝒜) (h : 𝒜 = ⊥ ∨ 𝒜 = ⊤) : Module.finrank L (D.heckePart V (D.sop 𝒜 x y) t k) = Module.finrank L (D.heckePart V (D.patchedOperatorEnd x 𝒜 · y) t k) := by
    obtain ⟨c, m, a, b⟩ := D.compare_ord ok ae h nb
    exact finrank_congr D (b.isHomotopyEquivalence_of_isog_of_isUnit (di.isUnit.pow m)) a V t k
  rw [H ⊥ (.inl rfl), H ⊤ (.inr rfl)]
  have su (m : ℕ) : D.X.IsSupp (D.lev S m) ((⊤ : ℕ → Set _) m) ∧ D.X.IsSupp (D.lev S m) ((⊥ : ℕ → Set _) m) := ⟨fun _ h _ _ => h, fun _ h _ _ => h⟩
  refine (finrank_congr D (D.isHomotopyEquivalence_ores_of_isUnit_sub_one bot_le su ok ae large.toFull (.of_forall fun m I _ h => ?_)) (D.carries_ores_operator bot_le su) V t k).symm
  simp only [isUnit_iff_ne_zero, sub_ne_zero, map_prod]
  refine int _ (h.imp fun r ⟨a, b, c⟩ => ⟨a, b, fun v => .trans ?_ (c (D.pl v m)).2⟩)
  rw [← Finset.card_attachFin _ fun i k => Finset.mem_range.1 ((c (D.pl v m)).1 k)]
  congr 1; ext; simp [Num.fam]

theorem rich_and_mult_bot_eq_mult_top [Algebra ℤ_[p] Λ] [FFinite p Λ] (𝒪 : OrdTh E W) (f1 : F.F1) (dp : S.IsDeep) (large : S.Large) (h : IsRep S P) {e : Eig (n + 1) S Λ} (he : e.BelongsTo₂ P)
    {𝔰 𝔭 : Ideal Λ} (seed : IsSeedAt S P 𝔰) [𝔭.IsPrime] (le : 𝔭 ≤ 𝔰) (h0 : (p : Λ) ∉ 𝔭)
    (ind : ∀ j, ∃ 𝔯 : Ideal Λ, 𝔯.IsPrime ∧ 𝔭 ≤ 𝔯 ∧ 𝔯 ≤ 𝔰 ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j) : D.MultiplicityLowerBound e 𝔭 ∧ ∀ V k, D.mult ⊥ V e 𝔭 k = D.mult ⊤ V e 𝔭 k := by
  obtain ⟨Z, R, _, _, _, _, _, j, g, x, _, fl, rfl, c, sm, w⟩ := exists_at (OO W) h dp large seed f1
  obtain ⟨Q, -, _, eQ⟩ := below fl _ 𝔭 le
  obtain ⟨L, _, u, rfl⟩ := exists_field Q
  obtain rfl : RingHom.ker ((u.comp g).comp j) = 𝔭 := eQ
  have int := w.interior h dp fl u ind
  obtain ⟨on, ma⟩ := Top.Gen.on_of_fills (A := Z) 𝒪.real.partI large (𝒪.partIII f1 dp large n).fills w.seed.seed w.seed.chain w.top w.mapIsFlagged w.above
  obtain ⟨T, _, _, _, _, A, _, _, _, l, y, δ, a, _, ok, nb, lim, un, rfl, ey⟩ := exists_stages dp (map_natCast j p ▸ map_nonunit j _ h.p_mem) x
    (z := dat P j (ch x)) ⟨sm, fun v i => map_nonunit j _ (h.η_mem _ _)⟩ (c.numbered h) fun _ _ => rfl
  have v (i t) : a (l (y.δ i t)) = ch (δ.map a) i t := congrArg (fun z : Datum _ _ S => (z.δ i t).1) ey
  have di : u (g (a (l y.disc))) ≠ 0 := by
    simp only [Datum.disc, Sh.disc, map_prod, map_sub, v, Finset.prod_ne_zero_iff, sub_ne_zero]
    exact fun v _ i m => (w.inj u v).ne (Finset.mem_offDiag.1 m).2.2
  have mu {𝒜} (s : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (V k) := D.mult_eq (V := V) (k := k) dp h.p_mem he.small s lim ok a j (ey ▸ c.same he) (u.comp g)
  refine ⟨fun 𝒜 s k => ?_, fun V k => ?_⟩
  · have : CharZero L := charZero_of_inj_zero fun m z => by_contra fun ne => h0 <| by
      have f : ℤ_[p] →+* L := ((u.comp g).comp j).comp (algebraMap _ _)
      rw [← map_natCast f, PadicInt.unitCoeff_spec (Nat.cast_ne_zero.2 ne), map_mul, ((Units.isUnit _).map _).mul_right_eq_zero, map_pow, map_natCast] at z
      simpa using eq_zero_of_pow_eq_zero z
    have cg {Y : ArtinAllFields.OperatorCalculus.Cx L} (o : D.Ops (n + 1) S T → End Y) : D.heckePart .univ o (e.map ((u.comp g).comp j)).hecke =
        D.heckePart .univ o fun v => (𝒪.Th.hecke ((δ.map a).map g) v).map u := by
      refine congrArg (genEig Y _) (funext fun ⟨⟨v, _, nv⟩, i⟩ => ?_)
      have := ma v.place (mt S.mem_primes.2 nv) _ (isFrob_frob v)
      rw [show F.prime v.place = v by simp, P.mat_map] at this
      simp only [this, Eig.map, he.hecke v nv, coeff_map, ← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim]
      rw [Matrix.charpoly_map, coeff_map]; rfl
    rw [← mu s, cg]
    exact D.choose_le 𝒪 large ok nb lim un (f := g.comp a) on u di int s k
  rw [← mu (.inl rfl), ← mu (.inr rfl)]
  refine supports D large ok nb (fun b z => by simp [factorsThroughGerm_of_isLim lim b z]) di (fun I fam => ?_) V _ k
  by_contra! H
  exact int I ⟨fam, fun t m => Units.ext ((chr_prod _ _).trans (by have := H t m; simp only [RingHom.comp_apply, v] at this; exact this))⟩

theorem exists_span {G : Type} (y : G → Mat n R) (f : R →+* L) (h : Submodule.span L (.range fun g => (y g).map f) = ⊤) :
    ∃ c, f c ≠ 0 ∧ ∀ m, c • m ∈ Submodule.span R (.range y) := by
  let s : Module.Basis (Fin (n + 1) × Fin (n + 1)) L (Mat n L) := .ofEquivFun (LinearEquiv.curry L L _ _).symm
  let b := Module.Basis.ofSpan h.ge
  choose g e using fun i => Module.Basis.ofSpan_subset h.ge ⟨(b.indexEquiv s).symm i, rfl⟩
  let A := Matrix.of fun (a : Fin (n + 1) × Fin (n + 1)) i => y (g i) a.1 a.2
  refine ⟨A.det, ?_, fun m => ?_⟩
  · rw [f.map_det]
    refine ne_of_eq_of_ne ?_ (s.isUnit_det (b.reindex (b.indexEquiv s))).ne_zero
    rw [s.det_apply]; congr 1; ext a i
    rw [s.toMatrix_apply, b.reindex_apply]; exact congrFun₂ (e i) a.1 a.2
  have : A.det • m = ∑ i, A.cramer (fun a => m a.1 a.2) i • y (g i) := Matrix.ext fun a c =>
    (congrFun (A.mulVec_cramer fun a => m a.1 a.2) (a, c)).symm.trans (by rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm ..)
  exact this ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem isRep {A} (dp : S.IsDeep) (h : IsLocPt (.std F A) S P) : IsRep S P :=
  ⟨h.toIsFlagged, fun v => by simpa using h.chart _ (Top.Gen.deep_of dp v.1.2 v.2), h.p_mem, fun g i k => h.mem (.y g i k),
    fun v i => by simpa [GPt.coord, Frame.o] using h.mem (.η v i)⟩

theorem seed_Y {b : Frame F} (sd : Seeded n b S) : IsSeedAt S (upt n b S) (I0 n b S) := by
  have pr := sd.isPrime_I0
  have ok := sd.toOk
  obtain ⟨L, _, f, k⟩ := exists_field (⊥ : Ideal (Y0 n b S))
  have inj := (RingHom.injective_iff_ker_eq_bot f).2 k
  let φ : Y n b S →+* Y0 n b S := Ideal.Quotient.mk _
  have : IsLocalHom φ := .of_surjective _ Ideal.Quotient.mk_surjective
  have hz := sd.seed ⟨f.comp φ⟩ ((RingHom.ker_comp_of_injective φ inj).trans Ideal.mk_ker)
  have t (j) : (upt n b S).t j ∈ I0 n b S := Ideal.subset_span (.inr ⟨j, rfl⟩)
  have pt := (isLocPt_universalPoint n b S).map φ
  obtain ⟨has, hx, io⟩ := pt.toTorus_sum ok.deep (padicIntHom p _) (funext fun j => Ideal.Quotient.eq_zero_iff_mem.2 (t j)) (Y0.chars n b S) fun _ _ => rfl
  have e : (ArtinAllFields.Pt.ofChr (padicIntHom p _) (S.sum (Y0.chars n b S))).chr = S.sum (Y0.chars n b S) := ArtinAllFields.Pt.chr_ofChr _ ⟨maximalIdeal _, inferInstance, pt.p_mem,
    Fld.Lev.sum_sub_one_mem has fun i g => by have := pt.mem (.y g i i); rwa [show (b.o n (Y0 n b S)).coord (.y g i i) = 1 from Matrix.one_apply_eq i] at this⟩
  generalize ArtinAllFields.Pt.ofChr (padicIntHom p _) (S.sum (Y0.chars n b S)) = x at hx e
  have ho : (((upt n b S).map φ).map f).InOrder S (x.map f).chr ⊥ := fun w m d i => sub_eq_zero.2 (by rw [x.coe_chr_map, e, sub_eq_zero.1 (io w m d i)]; rfl)
  have k := torus_ker φ (hx.map f) ho ok hz.le
  rw [show RingHom.ker (x.map f) = _ from RingHom.ker_comp_of_injective x inj] at k
  exact ⟨pr, t, (exists_span _ (f.comp φ) (top_unique ((Eq.ge (hz.spans ok).1).trans (Submodule.span_mono (Set.image_subset_range _ _))))).imp
    fun c a => ⟨fun m => a.1 (hz.le m), a.2⟩, x, fun g i => by
      rw [e, show S.glob i (S.toCl g) = S.emb i (S.sec (S.toCl g)) from rfl, Fld.Lev.sum_emb, (BaseChange₃.hypU_of_full ok.full).artin_section, S.desc_toCl (has i)]; rfl,
    ⟨RingHom.ker_isPrime _, k.1, k.2.1 ▸ hz.seed⟩, k.2.1 ▸ hz.chain, fun I a c => hz.regular I ((k.2.2 I).1 ⟨a, c⟩)⟩

end ArtinAllFields.EF.Sh.ChartCharacters
