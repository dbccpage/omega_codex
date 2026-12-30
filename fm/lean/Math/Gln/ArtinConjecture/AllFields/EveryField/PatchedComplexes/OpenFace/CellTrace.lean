import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.AffineAction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.FaceFunctions
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Levi
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.HomotopyEquivalence
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
  {tr : List (GeneralLinearOver K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R} {s : List (SubspaceFlagVertex K (n + n'))} {f : GA K (n + n') → W}
open AffineBundleTrace
open Cx.End (of_congr)

variable (R X S b) in
def toCell : (GA K (n + n') → W) →ₗ[R] LeviGroup n n' (Af K) × supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) → W := .pi fun z => cellWt R X S b z.1 • .proj (cell X b z.2.1 z.1)

theorem toCell_apply (z) : toCell R X S b f z = cellWt R X S b z.1 • f (cell X b z.2.1 z.1) := rfl

variable (X S b π σ) in
theorem isBundle : IsBundle (parSys X S b π).act (aff (X.cellPlaces S b) b) (lq n n' K b) (leviVertex b ∘ faceVertexRetraction b) (leviSys X S σ) (lcoef p S σ) where
  act_one := one_smul (GeneralLinearOver K _)
  act_mul γ δ := mul_smul γ.1 δ.1
  free γ _ e := Subtype.ext (mul_eq_right.1 (congrArg Vx.g e))
  one := aff_one _ b
  mul := aff_mul _ b
  cont := continuous_aff _ b
  eqv γ v := (congrArg (leviVertex b) (endVx_smul γ.2 v)).trans (leviVx_smul γ.2 _)
  base := valid_levi
  stable _ _ m := lcoef_left m _
  le _ := le_sup_left
  ge _ := le_rfl

variable (n n' R X S b) in
def parWt : par (endSub n n' K b) →* R := (cellWt R X S b).comp ((em X).comp (lq n n' K b))

variable (X S b π σ) in
abbrev cellSys := bundle (parSys X S b π).act (aff (X.cellPlaces S b) b) (parWt n n' R X S b) (lq n n' K b) (leviVertex b ∘ faceVertexRetraction b) (leviSys X S σ)
  (lcoef p S σ)

theorem cellSys_ρ (γ k z) : (cellSys X S b π σ).ρ γ k z = cellWt R X S b (em X (lq n n' K b γ)) • k ((em X (lq n n' K b γ))⁻¹ * z.1, aff _ b γ⁻¹ z.2) := rfl

theorem cellSys_null {k} : k ∈ (cellSys X S b π σ).null s ↔
    ∀ w (m : LeviGroup n n' (Af K)), Inner₂ ((s.map (faceVertexRetraction b)).map (leviVertex b)) → k (m, w) = 0 := by
  rw [List.map_map]; rfl

theorem site_cocycle {g} (k : (cellSite n n' R X S b).IsCocycle g tr) :
    (site (parSys X S b π).act (aff (X.cellPlaces S b) b) (parWt n n' R X S b)).IsCocycle g fun s => tr (s.map Vx.g) := by
  refine ⟨⟨k.nil, fun s => k.dist _, fun s => k.supp _, ?_⟩, fun s l => k.deg _ (by simpa using l), fun s U a t => ?_⟩
  · rintro _ ⟨γ, rfl⟩ s U a t
    rw [← k.sym _ ⟨γ, rfl⟩ (s.map Vx.g) U a t, List.map_map, List.map_map]; rfl
  · rw [← k.closed (s.map Vx.g) U a t, ArtinSoluble.Z.K.cob_map]

variable (h : IsStep X S π σ)
include h

theorem mem_alive_allow_iff_inner (hb : b ∈ E) (ne : s ≠ []) (sh : Shares s (endSub n n' K b)) {a} (st : IsStd S (X.pos (endSub n n' K b) a) (endType n n' b)) :
    a ∈ X.alive (X.allow S (types n n' E)) s ↔ Inner₂ (s.map (leviVertex b)) := by
  obtain ⟨v, hv⟩ := s.exists_mem_of_ne_nil ne
  rw [inner_iff ne sh]
  refine forall₂_congr fun F k => or_congr_right (or_congr_right ((mem_allow h.lev).trans ⟨fun ⟨c, t, _⟩ => ?_, ?_⟩))
  · exact (h.eq_of_std st t (v.chain.total (sh v hv) (k v hv))).2.symm
  · rintro rfl; exact ⟨b, EndAndLeviPositions.std_type st, fun _ => ⟨b, hb, rfl⟩⟩

theorem isSub : IsSub (parSys X S b π) (cellSys X S b π σ) (faceVertexRetraction b) (parCoef X S b π) (toCell R X S b) where
  left := (h.shapiro b).1
  right := (isBundle X S b π σ).valid
  act := rfl
  vx γ := endVx_smul γ.2
  sub s := parSys_sub (shares_endVx s)
  out s := (Classical.em (Shares s (endSub n n' K b))).imp (fun sh => (List.map_congr_left fun v m => endVx_eq (sh v m)).trans s.map_id') fun sh => if_neg sh
  eqv γ f m := funext fun z => by
    have := ((h.range_cell b _).1 ⟨f, m, rfl⟩).2.1
    simp only at this
    simp only [cellSys_ρ, toCell_apply, aff, val_toPl_eq_idem_smul, this]
    rw [smul_smul, ← map_mul, mul_inv_cancel_left, ← map_inv, ← map_inv, ← emb_cell, Subgroup.coe_inv, map_inv]; rfl
  mem _ f m := ((h.range_cell b _).1 ⟨f, m, rfl⟩).1
  null s ne f m := by
    have ac {a} := mem_alive_allow_iff_inner h (a := a) (Set.mem_singleton b) (by simpa) (shares_endVx s)
    rw [cellSys_null]
    simp only [toCell_apply, (isUnit_wt _).smul_eq_zero]
    refine ⟨fun k w m al => k _ ((ac (isStd_cell h.lev w.2 m)).2 al), fun k => mem_vanish.2 fun a al => ?_⟩
    obtain z | ⟨c, hc : c = b, st⟩ := h.allows_iff.1 (al _ (shares_endVx s))
    · exact m.2 a z
    rw [hc] at st
    obtain ⟨w, hw, y, w', u, hu, rfl⟩ := (isStd_iff_cell X h.lev b a).1 st
    have c := h.eq.le m.1
    rw [c.2.1 u hu, (ind_iff.1 c.1 _).1]
    exact k ⟨w, hw⟩ y ((ac st).1 al)

theorem isSch_cell (m : f ∈ parCoef X S b π) (y) : IsSch .univ fun w : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) => f (cell X b w.1 y) := by
  simpa only [toCell_apply, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] using
    (isSch_section_of_mem_tests ((isSub h).mem [] f m) y).const_smul (cellWt R X S b y⁻¹)

theorem endCap_eq {g} (k : (cellSite n n' R X S b).IsCocycle g tr) (t f) (m : f ∈ parCoef X S b π) :
    endCap X S b tr t f = fibInt (fun s => tr (s.map Vx.g)) t (toCell R X S b f) :=
  funext fun y => (integ_smul (k.dist _ trivial) (isSch_cell h m y) _).symm

theorem endCap_mem {g} (k : (cellSite n n' R X S b).IsCocycle g tr) (t) (m : f ∈ parCoef X S b π) : endCap X S b tr t f ∈ lcoef p S σ := by
  rw [endCap_eq h k t f m]; exact integ_section_mem_of_mem_tests (k.dist _ trivial) ((isSub h).mem [] f m) fun _ _ => trivial

theorem isCocycle {g} (k : (cellSite n n' R X S b).IsCocycle g tr) :
    (parSys X S b π).IsCocycle (leviSys X S σ) (lq n n' K b) (leviVertex b) g (endCap X S b tr) :=
  (isSub h).isCocycle ((isBundle X S b π σ).isCocycle (site_cocycle k)) (fun γ => leviVx_smul γ.2) (endCap_eq h k)

theorem isEquiv_cell (k : IsCellTrace X S b tr) : Ch.IsEquiv R (-(deg K * (n * n') : ℕ))
    ((cellSys X S b π σ).cap (leviSys X S σ) (leviVertex b ∘ faceVertexRetraction b) (deg K * (n * n')) (fibInt fun s => tr (s.map Vx.g))) := by
  obtain ⟨e, adic, -⟩ := exists_adic_cell n n' X b h.lev
  refine (isBundle X S b π σ).isEquiv adic h.nil (lq_surjective b) (fun j j' => j.1.fl ⊆ j'.1.fl ∧ j.2.fl ⊆ j'.2.fl) (fun j => ?_)
    (fun _ _ _ l => ⟨Set.image_mono l.1, Set.image_mono l.2⟩) (fun r l s => ?_)
    (site_cocycle k.cocycle) (isDense _ b) (fun γ => funext fun w => ?_) (fun γ => ?_) ?_
  · exact (exists_leviVx b j).imp fun v hv => by rw [Function.comp_apply, endVx_eq hv.1]; exact hv.2
  · have : (leviSys X S σ).null s ≤ (leviSys X S σ).null (s.map r ++ s) := fun f m a al => m a <| Inner₂.mono al <|
      List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun j m => ⟨j, m, l j⟩, fun j m => ⟨j, m, subset_rfl, subset_rfl⟩⟩
    exact ⟨sup_le_sup_left this _, this⟩
  · rw [aff_eq, γ.2, map_one, map_one, one_smul]; rfl
  · simp only [parWt, MonoidHom.comp_apply, MonoidHom.mem_ker.1 γ.2, map_one]
  · obtain ⟨t, U, hU, st, one⟩ := k.unit
    refine ⟨.plain 1, fun i => radKer b (.ofAdd (t i)), U, hU, fun j => by simp only [MulEquiv.symm_apply_apply]; exact st j, ?_⟩
    have (T : Finset _) : ((parSys X S b π).act (T.toList.map fun i => radKer b (.ofAdd (t i))).prod.1 (.plain 1)).g = rad b (∑ i ∈ T, t i) := by
      rw [← comp_def (radKer b), List.prod_map_hom, Finset.prod_map_toList, ← ofAdd_sum]; exact mul_one _
    convert isUnit_one (M := R)
    rw [← one]
    simp only [torus, Kron.kuhn, List.map_ofFn, comp_def, this]

theorem isEquiv_cap (k : IsCellTrace X S b tr) :
    Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) ((parSys X S b π).cap (leviSys X S σ) (leviVertex b) (deg K * (n * n')) (endCap X S b tr)) := by
  obtain ⟨e, adic, ker, -⟩ := exists_adic_cell n n' X b h.lev
  obtain ⟨L, hL⟩ : ∃ L : LeviGroup n n' (Af K) → AddSubgroup (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)), ∀ {y w}, w ∈ L y ↔ w.1 ∈ lat X S b y :=
    ⟨fun y => (lat X S b y).comap (Submodule.subtype _).toAddMonoidHom, Iff.rfl⟩
  have tame {y w} (m : w ∈ L y) : idem (wild p K) • w = 0 := Subtype.ext (lat_tame (hL.1 m) h.lev.wild)
  have inv {f} (m : f ∈ parCoef X S b π) (y w l) (hl : l ∈ L y) : toCell R X S b f (y, w + l) = toCell R X S b f (y, w) := by
    obtain ⟨u, hu, e⟩ := (mem_lat_cell w.1).1 (hL.1 hl)
    exact ((h.range_cell b _).1 ⟨f, m, rfl⟩).2.2 _ _ y u hu e
  refine (isSub h).isEquiv valid_levi ((isBundle X S b π σ).isCocycle (site_cocycle k.cocycle)).toIsCap (isCocycle h k.cocycle).toIsCap (isEquiv_cell h k)
    (meanZeros R W L) (fun γ x m => (mem_meanZeros L).2 fun y => ?_)
    (fun f m z => funext fun x => meanZero_eq ((mem_meanZeros L).1 z x.1) (inv m x.1) x.2) fun s x m => ?_
  · simp only [cellSys_ρ]
    refine meanZero_map ((mem_meanZeros L).1 m _) (DistribSMul.toAddMonoidHom W (_ : R)) (aff _ b γ⁻¹) fun l hl =>
      ⟨rationalToAdelicGLProd (ad b (lq n n' K b γ)) • l, hL.2 ?_, fun w => by simp only [aff_eq, smul_add, map_inv, inv_smul_smul, add_assoc]⟩
    have := lat_mul (lq n n' K b γ) (hL.1 hl)
    rwa [mul_inv_cancel_left] at this
  obtain ⟨x', m', iv, z⟩ := exists_means L adic h.nil (fun y w m => (ker w).2 (tame m)) (fun y => by
    obtain ⟨C, hC, le⟩ := lat_bdd (X := X) (S := S) (b := b) (m := y)
    exact ⟨_, hC.image continuous_toPl_supportedOnPlaces, fun w m => ⟨w.1, le (hL.1 m), toPl_val_eq_self w⟩⟩) (𝒮 := lcoef p S σ) 
    ((lcoef_split (X := X) (b := b)).trans (Submodule.span_mono fun f m => ⟨m.1, fun y y' u v => AddSubgroup.ext fun w => by
      rw [hL, hL, (m.2 y y' u v).antisymm (m.2 y' y v u)]⟩)) m
  obtain ⟨f, hf, eq⟩ := (h.range_cell b fun z => x' (z.2, toSupportedOnPlaces _ z.1)).2 ⟨by simp only [toPl_val_eq_self]; exact m',
    fun w y => by simp only [← val_toPl_eq_idem_smul, toPl_val_eq_self], fun w w' y u hu e => by
      obtain ⟨l, rfl⟩ := add_left_surjective w w'
      have hl := (mem_lat_cell w).2 ⟨u, hu, e⟩
      have le : (X.cellPlaces S b)ᶜ ⊆ S := by cases b <;> simp [Side.cellPlaces, X.nonempty.2.subset.trans h.lev.wild]
      have := lat_tame hl le
      rw [idem_compl, sub_smul, one_smul, sub_eq_zero] at this
      simp only [map_add]
      exact iv _ _ _ (hL.2 (by rwa [val_toPl_eq_idem_smul, ← this]))⟩
  obtain rfl : x' = toCell R X S b f := funext fun z => by simpa only [toPl_val_eq_self, toCell_apply] using congrFun eq (z.2.1, z.1)
  refine ⟨f, hf, z, fun nu => cellSys_null.2 fun w y al => meanZero_eq (R := R) (f := fun w => toCell R X S b f (y, w)) ?_ (inv hf y) w, fun t => ?_⟩
  · convert neg_mem ((mem_meanZeros L).1 z y) using 1
    ext w; simp only [Pi.neg_apply, Pi.sub_apply, cellSys_null.1 nu w y al, zero_sub, neg_neg]
  · rw [endCap_eq h k.cocycle _ f hf]
    ext y
    have D : Kron.IsDist .univ (tr (t.map Vx.g)) := k.cocycle.dist _ trivial
    rw [fibInt, List.map_map]
    exact (sub_eq_zero.1 ((integ_sub D (isSch_section_of_mem_tests m y) (isSch_section_of_mem_tests m' y)).symm.trans
      (meanZero_integ ((mem_meanZeros L).1 z y) (isSch_section_of_mem_tests (sub_mem m m') y) D fun l hl U t => k.tame _ U l t (tame hl)))).symm

theorem mem_parCoef (ne : s ≠ []) (sh : Shares s (endSub n n' K b)) (m : f ∈ (ends X S π E).sub s) (i : Inner₂ (s.map (leviVertex b))) : f ∈ parCoef X S b π :=
  ⟨m.1, fun a al => m.2 a fun F k => by
    obtain e | e | rfl := (inner_iff ne sh).1 i F k
    exacts [.inl e, .inr (.inl e), al]⟩

omit h in
theorem of_take (o : ¬ Inner₂ (s.map (leviVertex b))) (i k) : (leviSys X S σ).of ((s.take i).map (leviVertex b)) k = 0 :=
  of_outer (fun k => o (k.subset (List.map_subset _ (List.take_subset _ _)))) _

theorem exists_toLevi (b) : ∃ F : (ends X S π {b}).Ch →ₗ[R] (leviSys X S σ).Ch,
    F ∘ₗ (parSys X S b π).map _ id id = (parSys X S b π).cap _ (leviVertex b) (deg K * (n * n')) (endCap X S b (cellTr n n' R X S b)) ∧
    ∀ s, ∀ f ∈ (ends X S π {b}).sub s, endCo X S b (cellTr n n' R X S b) (leviSys X S σ).of s f =
      if ∃ γ : GeneralLinearOver K (n + n'), Shares (s.map (γ • ·)) (endSub n n' K b) then F (Sys.of _ s f) else 0 := by
  obtain ⟨-, im, bij⟩ := h.shapiro b
  obtain ⟨F, hF⟩ : ∃ F : (ends X S π {b}).Ch →ₗ[R] (leviSys X S σ).Ch,
      F ∘ₗ (parSys X S b π).map _ id id = (parSys X S b π).cap _ (leviVertex b) (deg K * (n * n')) (endCap X S b (cellTr n n' R X S b)) :=
    ⟨_, ((LinearEquiv.ofBijective _ bij).eq_comp_toLinearMap_symm _ _).1 rfl⟩
  refine ⟨F, hF, fun s f m => ?_⟩
  rw [endCo]
  split_ifs with ex
  swap; rfl
  have sh := ex.choose_spec
  generalize ex.choose = γ at sh ⊢
  obtain rfl | ne := eq_or_ne s []
  · simp [cup]
  replace ne : s.map (γ • ·) ≠ [] := by simpa
  have v : (ends X S π {b}).Valid := X.valid_rel
  have m' := v.sub_act γ s f m
  rw [← v.of_act γ m]
  by_cases i : Inner₂ ((s.map (γ • ·)).map (leviVertex b))
  · have k := mem_parCoef (E := {b}) h ne sh m' i
    rw [← parSys_sub sh] at k
    have := (LinearMap.congr_fun hF _).trans ((isCocycle h (isCellTrace h.lev).cocycle).cap_of valid_par valid_levi k)
    rw [LinearMap.comp_apply, im.map_of k, List.map_id] at this
    exact this.symm
  rw [cup, of_take i, Sys.of_null, map_zero]
  refine fun a al => m'.2 a (not_not.1 fun no => i ?_)
  obtain ⟨_, rfl, -, F, sF, st⟩ := h.exists_std al no
  obtain rfl := Cx.End.eq_of_shares ne sF sh ((h.finrank_of_std st).trans (finrank_end _).symm)
  exact (mem_alive_allow_iff_inner h (Set.mem_singleton _) ne sh st).1 al

theorem isCo_endCo (hb : b ∈ E) : (ends X S π E).IsCo (endCo X S b (cellTr n n' R X S b) (leviSys X S σ).of) := by
  suffices (ends X S π {b}).IsCo (endCo X S b (cellTr n n' R X S b) (leviSys X S σ).of) by
    simpa only [List.map_id, id] using (isMap_res (Set.singleton_subset_iff.2 hb)).isCo this
  obtain ⟨F, -, e⟩ := exists_toLevi h b
  have v : (ends X S π {b}).Valid := X.valid_rel
  refine .of_comb v (fun f => by simp [endCo, cup]) fun s _ γ r f g x c => ?_
  have : (∃ δ : GeneralLinearOver K (n + n'), Shares ((s.map ((ends X S π {b}).act γ)).map (δ • ·)) (endSub n n' K b)) ↔
      ∃ δ : GeneralLinearOver K (n + n'), Shares (s.map (δ • ·)) (endSub n n' K b) :=
    (Equiv.mulRight γ).exists_congr fun δ => by simp only [List.map_map, Equiv.coe_mulRight, mul_smul]; rfl
  rw [e _ _ (c.mem v), e _ _ c.left, e _ _ c.right, (Sys.isCo_of _).comb v c (.refl _)]
  simp only [this]
  split_ifs <;> simp only [map_add, map_smul, smul_zero, add_zero]

theorem toLevi_res (hb : b ∈ E) : toLevi X S b π σ E = toLevi X S b π σ {b} ∘ₗ (ends X S π E).map _ id id := Sys.hom_ext fun s _ f m => by
  rw [LinearMap.comp_apply, (isMap_res (Set.singleton_subset_iff.2 hb)).map_of m, List.map_id]
  exact ((isCo_endCo h hb).desc_of m).trans ((isCo_endCo h (Set.mem_singleton b)).desc_of m).symm

theorem toLevi_comp (b) : toLevi X S b π σ {b} ∘ₗ (parSys X S b π).map _ id id =
    (parSys X S b π).cap _ (leviVertex b) (deg K * (n * n')) (endCap X S b (cellTr n n' R X S b)) := by
  obtain ⟨F, hF, e⟩ := exists_toLevi h b
  have im := (h.shapiro b).2.1
  rw [← hF]
  refine Sys.hom_ext fun s ne f m => ?_
  obtain sh | rfl := (parSys_cases m).symm
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, im.map_of m, toLevi, (isCo_endCo h (Set.mem_singleton b)).desc_of (im.sub s ne f m),
      e _ _ (im.sub s ne f m), if_pos ⟨1, by simpa⟩]
  · simp only [Sys.of_zero, map_zero]

theorem isEquiv_toLevi (b) : Ch.IsEquiv R (-(deg K * (n * n') : ℕ)) (toLevi X S b π σ {b}) := by
  obtain ⟨v, im, bij⟩ := h.shapiro b
  refine Split.isEquiv_of_bijective v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (im.isHom v X.valid_rel) bij ?_
  rw [toLevi_comp h]; exact isEquiv_cap h (isCellTrace h.lev)

end ArtinAllFields.EF.Sh.Face
