import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.AffineGroup
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.AffineBundle
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Averages
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Vertices
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Functions
noncomputable section
open scoped Classical TensorProduct
open Matrix Function
namespace ArtinAllFields.Cx
open Ch Lc Blk End AffineBundleTrace
variable {p n : ℕ} [Fact p.Prime] {K R R' W W' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {X : Side p K} {S : Set (Pl K)} {b : Bool} {E : Set Bool}
  {π : Submodule R (GA K n → W)} {χ : (Af K)ˣ →* Rˣ} {𝓘 : Types} {tr : List (GeneralLinearOver K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R}
  {s : List (SubspaceFlagVertex K (n + 1))} {f : GA K (n + 1) → W}

namespace EndMap
variable (R X S b) in
def toCell : (GA K (n + 1) → W) →ₗ[R] LeviBlockGroup n (Af K) × supportedOnPlaces (Fin n) (X.cellPlaces S b) → W := .pi fun z => X.cellWt R S b z.1 • .proj (X.cell b z.2.1 z.1)

theorem toCell_apply (z) : toCell R X S b f z = X.cellWt R S b z.1 • f (X.cell b z.2.1 z.1) := rfl

theorem mem_parSub (sh : Shares s (endSub n K b)) : f ∈ (X.parSys S b π χ 𝓘).sub s ↔
    f ∈ coef S (cong p K _) (X.ind S π χ) ∧ ∀ a, X.Allows (X.allow S (step n 𝓘 ∅)) (endSub n K b) a → f a = 0 := by
  simp only [Side.parSys, if_pos sh]; rfl

theorem parSub_eq (sh : Shares s (endSub n K b)) : (X.parSys S b π χ 𝓘).sub s = (X.parSys S b π χ 𝓘).sub [] :=
  Submodule.ext fun _ => (mem_parSub sh).trans (mem_parSub (List.forall_mem_nil _)).symm

theorem parSub_cases (m : f ∈ (X.parSys S b π χ 𝓘).sub s) : Shares s (endSub n K b) ∨ f = 0 :=
  (Classical.em _).imp_right fun sh => by simpa only [Side.parSys, if_neg sh, Submodule.mem_bot] using m

theorem isBundle : IsBundle (X.parSys S b π χ 𝓘).act (aff (X.cellPlaces S b) b) (lq n K b) (leviVertex₂ b ∘ endVertex b) (X.leviSys S π χ 𝓘) (leviSpan X S π χ) where
  act_one := one_smul (GeneralLinearOver K _)
  act_mul γ δ := mul_smul γ.1 δ.1
  free γ _ e := Subtype.ext (mul_eq_right.1 (congrArg Vx.g e))
  one := aff_one _ b
  mul := aff_mul _ b
  cont := continuous_aff _ b
  eqv γ v := (congrArg (leviVertex₂ b) (endVx_smul γ.2 v)).trans (leviVx_smul γ.2 _)
  base := valid_levi
  stable γ := Submodule.span_le (p := (leviSpan X S π χ).comap (LinearMap.funLeft R W ((em X γ)⁻¹ * ·))).2 <| by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    exact Submodule.subset_span ⟨_, coef_translate hf (X.emb γ.1)⁻¹, _, coef_translate hg (X.emb γ.2)⁻¹, rfl⟩
  le _ := le_sup_left
  ge _ := le_rfl

variable (n R X S b) in
def parWt : par (endSub n K b) →* R := (wtHom R X S b).comp ((em X).comp (lq n K b))

variable (X S b π χ 𝓘) in
abbrev cellSys := bundle (X.parSys S b π χ 𝓘).act (aff (X.cellPlaces S b) b) (parWt n R X S b) (lq n K b) (leviVertex₂ b ∘ endVertex b) (X.leviSys S π χ 𝓘)
  (leviSpan X S π χ)

theorem cellSys_ρ (γ k z) : (cellSys X S b π χ 𝓘).ρ γ k z = wtHom R X S b (em X (lq n K b γ)) • k ((em X (lq n K b γ))⁻¹ * z.1, aff _ b γ⁻¹ z.2) := rfl

theorem cellSys_null {k} : k ∈ (cellSys X S b π χ 𝓘).null s ↔
    ∀ w (m : LeviBlockGroup n (Af K)), m.1 ∈ X.alive (X.allow S 𝓘) ((s.map (endVertex b)).map fun v => (leviVertex₂ b v).1) → k (m, w) = 0 := by
  rw [show (s.map (endVertex b)).map (fun v => (leviVertex₂ b v).1) = (s.map (leviVertex₂ b ∘ endVertex b)).map Prod.fst by simp]; rfl

theorem site_cocycle {g} (k : (X.cellSite n R S b).IsCocycle g tr) :
    (site (X.parSys S b π χ 𝓘).act (aff (X.cellPlaces S b) b) (parWt n R X S b)).IsCocycle g fun s => tr (s.map Vx.g) := by
  refine ⟨⟨k.nil, fun s => k.dist _, fun s => k.supp _, ?_⟩, fun s l => k.deg _ (by simpa using l), fun s U a t => ?_⟩
  · rintro _ ⟨γ, rfl⟩ s U a t
    rw [← k.sym _ ⟨γ, rfl⟩ (s.map Vx.g) U a t, List.map_map, List.map_map]; rfl
  · rw [← k.closed (s.map Vx.g) U a t, ArtinSoluble.Z.K.cob_map]

variable (h : X.IsStep S π χ 𝓘)
include h

theorem std_of_ne (m : f ∈ (X.parSys S b π χ 𝓘).sub []) (sh : Shares s (endSub n K b)) {a} (al : a ∈ X.alive (X.allow S (step n 𝓘 {b})) s)
    (ne : f a ≠ 0) : IsStd S (X.pos (endSub n K b) a) (endType n b) := by
  obtain ⟨_, rfl, st⟩ := (h.allows_iff.1 (al _ sh)).resolve_left fun k => ne (((mem_parSub (List.forall_mem_nil _)).1 m).2 a k)
  exact st

theorem isSub : IsSub (X.parSys S b π χ 𝓘) (cellSys X S b π χ 𝓘) (endVertex b) ((X.parSys S b π χ 𝓘).sub []) (toCell R X S b) where
  left := (h.shapiro b).1
  right := isBundle.valid
  act := rfl
  vx γ := endVx_smul γ.2
  sub s := parSub_eq (shares_endVx s)
  out s := (Classical.em (Shares s (endSub n K b))).imp (fun sh => (List.map_congr_left fun v m => endVx_eq (sh v m)).trans s.map_id') fun sh => if_neg sh
  eqv γ f m := funext fun z => by
    have := ((h.range_cell b _).1 ⟨f, m, rfl⟩).2.1
    simp only at this
    simp only [cellSys_ρ, toCell_apply, aff, val_toPl_eq_idem_smul, this]
    rw [smul_smul, ← wtHom_apply, ← wtHom_apply, ← map_mul, mul_inv_cancel_left, ← map_inv, ← map_inv, ← emb_cell, Subgroup.coe_inv, map_inv]; rfl
  mem _ f m := ((h.range_cell b _).1 ⟨f, m, rfl⟩).1
  null s ne f m := by
    have ac := X.end_flag_iff_mem_alive_leviVx h.lev h.proper (Set.mem_singleton b) (by simpa) (shares_endVx s)
    have z (m : LeviBlockGroup n (Af K)) (x : W) : X.cellWt R S b m • x = 0 ↔ x = 0 := (Units.isUnit _).smul_eq_zero
    rw [cellSys_null]
    simp only [toCell_apply, z]
    refine ⟨fun k w m al => k _ ((ac _ m).2 al), fun k => mem_vanish.2 fun a al => by_contra fun ne => ne ?_⟩
    obtain ⟨w, hw, y, w', u, hu, rfl⟩ := (X.isStd_iff_cell h.lev b a).1 (std_of_ne h m (shares_endVx s) al ne)
    have c := ((mem_parSub (List.forall_mem_nil _)).1 m).1
    have k₁ : Keeps X S 𝓘 (part S (rad true w')) := keeps_part (tri_succ (fun i j l => by simp [l.ne']) (by simp))
    have k₂ : Keeps X S 𝓘 (part Sᶜ u) := keeps_tri fun v hv => by simp [hv, blockTriangular_one]
    rw [c.2.1 u hu, (ind_iff.1 c.1 _).1]
    exact k ⟨w, hw⟩ y ((ac w y).1 fun F sh => (k₁ _ _ _).1 ((k₂ _ _ _).1 (al F sh)))

theorem isSch_cell (m : f ∈ (X.parSys S b π χ 𝓘).sub []) (y) : IsSch .univ fun w : supportedOnPlaces (Fin n) (X.cellPlaces S b) => f (X.cell b w.1 y) := by
  simpa only [toCell_apply, ← wtHom_apply, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] using
    (isSch_section_of_mem_tests ((isSub h).mem [] f m) y).const_smul (wtHom R X S b y⁻¹)

theorem endCap_eq {g} (k : (X.cellSite n R S b).IsCocycle g tr) (t f) (m : f ∈ (X.parSys S b π χ 𝓘).sub []) :
    X.endCap S b tr t f = fibInt (fun s => tr (s.map Vx.g)) t (toCell R X S b f) :=
  funext fun y => (integ_smul (k.dist _ trivial) (isSch_cell h m y) _).symm

theorem endCap_mem {g} (k : (X.cellSite n R S b).IsCocycle g tr) (t) (m : f ∈ (X.parSys S b π χ 𝓘).sub []) : X.endCap S b tr t f ∈ leviSpan X S π χ := by
  rw [endCap_eq h k t f m]; exact integ_section_mem_of_mem_tests (k.dist _ trivial) ((isSub h).mem [] f m) fun _ _ => trivial

theorem isCocycle {g} (k : (X.cellSite n R S b).IsCocycle g tr) :
    (X.parSys S b π χ 𝓘).IsCocycle (X.leviSys S π χ 𝓘) (lq n K b) (leviVertex₂ b) g (X.endCap S b tr) :=
  (isSub h).isCocycle (isBundle.isCocycle (site_cocycle k)) (fun γ => leviVx_smul γ.2) (endCap_eq h k)

theorem isEquiv_cell (k : X.IsCellTrace S b tr) : Ch.IsEquiv R (-(deg K * n : ℕ))
    ((cellSys X S b π χ 𝓘).cap (X.leviSys S π χ 𝓘) (leviVertex₂ b ∘ endVertex b) (deg K * n) (fibInt fun s => tr (s.map Vx.g))) := by
  obtain ⟨e, adic, -⟩ := exists_adic_cell n X b h.lev
  refine isBundle.isEquiv adic h.nil (lq_surjective b) (fun j j' => j.1.fl ⊆ j'.1.fl) (fun j => ?_) (fun _ _ _ l => Set.image_mono l) (fun r l s => ?_)
    (site_cocycle k.cocycle) (isDense _ b) (fun γ => funext fun w => ?_) (fun γ => ?_) ?_
  · exact (exists_leviVx b j.1).imp fun v hv => by rw [Function.comp_apply, endVx_eq hv.1]; exact hv.2
  · have : (X.leviSys S π χ 𝓘).null s ≤ (X.leviSys S π χ 𝓘).null (s.map r ++ s) := fun f m a al => m a fun F sh => al F <| by
      simp only [Shares, List.forall_mem_map, List.forall_mem_append] at sh ⊢
      exact ⟨fun j m => l j (sh j m), sh⟩
    exact ⟨sup_le_sup_left this _, this⟩
  · rw [aff_eq, γ.2, map_one, map_one, one_smul]; rfl
  · simp only [parWt, MonoidHom.comp_apply, MonoidHom.mem_ker.1 γ.2, map_one]
  · obtain ⟨t, U, hU, st, one⟩ := k.unit
    refine ⟨.plain 1, fun i => radKer b (.ofAdd (t i)), U, hU, fun j => by simp only [MulEquiv.symm_apply_apply]; exact st j, ?_⟩
    have (T : Finset _) : ((X.parSys S b π χ 𝓘).act (T.toList.map fun i => radKer b (.ofAdd (t i))).prod.1 (.plain 1)).g = rad b (∑ i ∈ T, t i) := by
      rw [← comp_def (radKer b), List.prod_map_hom, Finset.prod_map_toList, ← ofAdd_sum]; exact mul_one _
    convert isUnit_one (M := R)
    rw [← one]
    simp only [torus, Kron.kuhn, List.map_ofFn, comp_def, this]

theorem isEquiv_cap (k : X.IsCellTrace S b tr) :
    Ch.IsEquiv R (-(deg K * n : ℕ)) ((X.parSys S b π χ 𝓘).cap (X.leviSys S π χ 𝓘) (leviVertex₂ b) (deg K * n) (X.endCap S b tr)) := by
  obtain ⟨e, adic, ker, -⟩ := exists_adic_cell n X b h.lev
  obtain ⟨L, hL⟩ : ∃ L : LeviBlockGroup n (Af K) → AddSubgroup (supportedOnPlaces (Fin n) (X.cellPlaces S b)), ∀ {y w}, w ∈ L y ↔ w.1 ∈ lat X S b y :=
    ⟨fun y => (lat X S b y).comap (Submodule.subtype _).toAddMonoidHom, Iff.rfl⟩
  have tame {y w} (m : w ∈ L y) : idem (wild p K) • w = 0 := Subtype.ext (lat_tame (hL.1 m) h.lev.wild)
  have inv {f} (m : f ∈ (X.parSys S b π χ 𝓘).sub []) (y w l) (hl : l ∈ L y) : toCell R X S b f (y, w + l) = toCell R X S b f (y, w) := by
    obtain ⟨u, hu, e⟩ := (mem_lat_cell w.1).1 (hL.1 hl)
    exact ((h.range_cell b _).1 ⟨f, m, rfl⟩).2.2 _ _ y u hu e
  refine (isSub h).isEquiv valid_levi (isBundle.isCocycle (site_cocycle k.cocycle)).toIsCap (isCocycle h k.cocycle).toIsCap (isEquiv_cell h k)
    (meanZeros R W L) (fun γ x m => (mem_meanZeros L).2 fun y => ?_)
    (fun f m z => funext fun x => meanZero_eq ((mem_meanZeros L).1 z x.1) (inv m x.1) x.2) fun s x m => ?_
  · simp only [cellSys_ρ]
    refine meanZero_map ((mem_meanZeros L).1 m _) (DistribSMul.toAddMonoidHom W (_ : R)) (aff _ b γ⁻¹) fun l hl =>
      ⟨rat (ad b (lq n K b γ)) • l, hL.2 ?_, fun w => by simp only [aff_eq, smul_add, map_inv, inv_smul_smul, add_assoc]⟩
    have := lat_mul (lq n K b γ) (hL.1 hl)
    rwa [mul_inv_cancel_left] at this
  obtain ⟨x', m', iv, z⟩ := exists_means L adic h.nil (fun y w m => (ker w).2 (tame m)) (fun y => by
    obtain ⟨C, hC, le⟩ := lat_bdd (X := X) (S := S) (b := b) (m := y)
    exact ⟨_, hC.image continuous_toPl_supportedOnPlaces, fun w m => ⟨w.1, le (hL.1 m), toPl_val_eq_self w⟩⟩) (𝒮 := leviSpan X S π χ) (Submodule.span_le.2 (by
    rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨t, f, rfl, a⟩ := coef_split hf
    obtain ⟨t', g, rfl, a'⟩ := coef_split hg
    refine Set.mem_of_eq_of_mem (y := ∑ c ∈ t, ∑ c' ∈ t', fun y : LeviBlockGroup n (Af K) => g c' y.2 • f c y.1)
      (by ext; simp only [Finset.sum_apply]; rw [Finset.sum_smul_sum, Finset.sum_comm])
      (Submodule.sum_mem _ fun c _ => Submodule.sum_mem _ fun c' _ => Submodule.subset_span ⟨Submodule.subset_span ⟨_, (a c).1, _, (a' c').1, rfl⟩, ?_⟩)
    have (y y' : LeviBlockGroup n (Af K)) (u : g c' y.2 • f c y.1 ≠ 0) (v : g c' y'.2 • f c y'.1 ≠ 0) : L y ≤ L y' := fun w m => hL.2 <|
      lat_le (((a c).2 _ (right_ne_zero_of_smul u)).trans ((a c).2 _ (right_ne_zero_of_smul v)).symm)
        (((a' c').2 _ (left_ne_zero_of_smul u)).trans ((a' c').2 _ (left_ne_zero_of_smul v)).symm) (hL.1 m)
    exact fun y y' u v => (this y y' u v).antisymm (this y' y v u))) m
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
end EndMap

namespace EndMap

theorem map_padic (nil : IsNilpotent (p : R')) (φ : R →+* R') (x : ℤ_[p]) : φ (algebraMap _ R x) = algebraMap _ R' x := by
  obtain ⟨k, z⟩ := nil
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec k)
  rw [sub_eq_iff_eq_add.1 e]; simp [z]

variable (h : X.IsStep S π χ 𝓘)
include h

theorem exists_parSub (ne : s ≠ []) (sh : Shares s (endSub n K b)) (m : f ∈ (X.ends S π χ 𝓘 E).sub s) :
    ∃ f' ∈ (X.parSys S b π χ 𝓘).sub s, ∀ a ∈ X.alive (X.allow S (step n 𝓘 {b})) s, f' a = f a := by
  obtain ⟨f', c, z, e⟩ := h.exists_cut ∅ {b} (· = endSub n K b) (Shares s) m.1 fun a k al => m.2 a <| by_contra fun no => by
    obtain ⟨b', hb, -, F, sF, st⟩ := h.exists_std (E := {b}) al no
    obtain ⟨v, hv⟩ := s.exists_mem_of_ne_nil ne
    have e : Module.finrank K F = Module.finrank K (endSub n K b) := by
      rw [h.finrank_of_std st, h.finrank_of_std ((X.isStd_iff_cell h.lev b _).2 ⟨0, zero_mem _, 1, 0, 1, one_mem _, rfl⟩), hb]
    exact h.not_allows st (k F ((v.chain.total (sF v hv) (sh v hv)).elim (Submodule.eq_of_le_of_finrank_eq · e)
      fun l => (Submodule.eq_of_le_of_finrank_eq l e.symm).symm))
  exact ⟨f', (mem_parSub sh).2 ⟨c, fun a k => z a fun _ e => e ▸ k⟩, e⟩

theorem cup_eq_cap (ne : s ≠ []) (sh : Shares s (endSub n K b)) {f'} (m : f' ∈ (X.parSys S b π χ 𝓘).sub s)
    (e : ∀ a ∈ X.alive (X.allow S (step n 𝓘 {b})) s, f' a = f a) :
    cup (deg K * n) (fun t => (X.leviSys S π χ 𝓘).of (t.map (leviVertex₂ b))) (X.endCap S b (X.cellTr n R S b)) s f =
      (X.parSys S b π χ 𝓘).cap _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) (Sys.of _ s f') := by
  have k := (Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.lev).cocycle
  rw [(isCocycle h k).cap_of (h.shapiro b).1 valid_levi m, cup]
  have le := List.map_subset (leviVertex₂ b) (List.take_subset (s.length - deg K * n) s)
  generalize (s.take _).map (leviVertex₂ b) = r at le ⊢
  generalize s.drop _ = t
  obtain rfl | ne' := eq_or_ne r []
  · rw [Sys.of_nil, Sys.of_nil]
  rw [parSub_eq sh] at m
  have mem := endCap_mem h k t m
  have z : X.endCap S b (X.cellTr n R S b) t f - X.endCap S b (X.cellTr n R S b) t f' ∈ (X.leviSys S π χ 𝓘).null r := by
    refine valid_levi.null_anti ne' le (mem_vanish.2 fun y al => ?_)
    rw [List.map_map] at al
    simp only [Pi.sub_apply, Side.endCap, fun w => e _ ((X.end_flag_iff_mem_alive_leviVx h.lev h.proper (Set.mem_singleton b) ne sh w y).2 al), sub_self]
  exact of_congr (Submodule.mem_sup.2 ⟨_, mem, _, z, add_sub_cancel _ _⟩) (Submodule.mem_sup_left mem) z

theorem exists_toLevi (b) : ∃ F : (X.ends S π χ 𝓘 {b}).Ch →ₗ[R] (X.leviSys S π χ 𝓘).Ch,
    F ∘ₗ (X.parSys S b π χ 𝓘).map _ id id = (X.parSys S b π χ 𝓘).cap _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) ∧
    ∀ s, ∀ f ∈ (X.ends S π χ 𝓘 {b}).sub s, X.endCo S b (X.cellTr n R S b) (X.leviSys S π χ 𝓘).of s f =
      if ∃ γ : GeneralLinearOver K (n + 1), Shares (s.map (γ • ·)) (endSub n K b) then F (Sys.of _ s f) else 0 := by
  obtain ⟨-, im, bij⟩ := h.shapiro b
  obtain ⟨F, hF⟩ : ∃ F : (X.ends S π χ 𝓘 {b}).Ch →ₗ[R] (X.leviSys S π χ 𝓘).Ch,
      F ∘ₗ (X.parSys S b π χ 𝓘).map _ id id = (X.parSys S b π χ 𝓘).cap _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) :=
    ⟨_, ((LinearEquiv.ofBijective _ bij).eq_comp_toLinearMap_symm _ _).1 rfl⟩
  refine ⟨F, hF, fun s f m => ?_⟩
  rw [Side.endCo]
  split_ifs with ex
  swap; rfl
  have sh := ex.choose_spec
  generalize ex.choose = γ at sh ⊢
  obtain rfl | ne := eq_or_ne s []
  · simp [cup]
  replace ne : s.map (γ • ·) ≠ [] := by simpa
  have v : (X.ends S π χ 𝓘 {b}).Valid := X.valid_rel
  obtain ⟨f', m', e⟩ := exists_parSub (E := {b}) h ne sh (v.sub_act γ s f m)
  refine (cup_eq_cap h ne sh m' e).trans ?_
  have := im.sub _ ne f' m'
  rw [← hF, LinearMap.comp_apply, im.map_of m', ← v.of_act γ m]
  rw [List.map_id] at this ⊢
  exact congrArg F (of_congr this (v.sub_act γ s f m) (mem_vanish.2 fun a al => sub_eq_zero.2 (e a al)))

theorem isCo_endCo (hb : b ∈ E) : (X.ends S π χ 𝓘 E).IsCo (X.endCo S b (X.cellTr n R S b) (X.leviSys S π χ 𝓘).of) := by
  suffices (X.ends S π χ 𝓘 {b}).IsCo (X.endCo S b (X.cellTr n R S b) (X.leviSys S π χ 𝓘).of) by
    simpa only [List.map_id, id] using (isMap_res (Set.singleton_subset_iff.2 hb)).isCo this
  obtain ⟨F, -, e⟩ := exists_toLevi h b
  have v : (X.ends S π χ 𝓘 {b}).Valid := X.valid_rel
  refine .of_comb v (fun f => by simp [Side.endCo, cup]) fun s _ γ r f g x c => ?_
  have : (∃ δ : GeneralLinearOver K (n + 1), Shares ((s.map ((X.ends S π χ 𝓘 {b}).act γ)).map (δ • ·)) (endSub n K b)) ↔
      ∃ δ : GeneralLinearOver K (n + 1), Shares (s.map (δ • ·)) (endSub n K b) :=
    (Equiv.mulRight γ).exists_congr fun δ => by simp only [List.map_map, Equiv.coe_mulRight, mul_smul]; rfl
  rw [e _ _ (c.mem v), e _ _ c.left, e _ _ c.right, (Sys.isCo_of _).comb v c (.refl _)]
  simp only [this]
  split_ifs <;> simp only [map_add, map_smul, smul_zero, add_zero]

theorem toLevi_res (hb : b ∈ E) : X.toLevi S b π χ 𝓘 E = X.toLevi S b π χ 𝓘 {b} ∘ₗ (X.ends S π χ 𝓘 E).map _ id id := Sys.hom_ext fun s _ f m => by
  rw [LinearMap.comp_apply, (isMap_res (Set.singleton_subset_iff.2 hb)).map_of m, List.map_id]
  exact ((isCo_endCo h hb).desc_of m).trans ((isCo_endCo h (Set.mem_singleton b)).desc_of m).symm

theorem toLevi_comp (b) : X.toLevi S b π χ 𝓘 {b} ∘ₗ (X.parSys S b π χ 𝓘).map _ id id =
    (X.parSys S b π χ 𝓘).cap _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) := by
  obtain ⟨F, hF, e⟩ := exists_toLevi h b
  have im := (h.shapiro b).2.1
  rw [← hF]
  refine Sys.hom_ext fun s ne f m => ?_
  obtain sh | rfl := parSub_cases m
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, im.map_of m, Side.toLevi, (isCo_endCo h (Set.mem_singleton b)).desc_of (im.sub s ne f m),
      e _ _ (im.sub s ne f m), if_pos ⟨1, by simpa⟩]
  · simp only [Sys.of_zero, map_zero]

theorem isEquiv_toLevi (b) : Ch.IsEquiv R (-(deg K * n : ℕ)) (X.toLevi S b π χ 𝓘 {b}) := by
  obtain ⟨v, im, bij⟩ := h.shapiro b
  refine Split.isEquiv_of_bijective v.isDifferentialGraded₂ X.valid_rel.isDifferentialGraded₂ (im.isHom v X.valid_rel) bij ?_
  rw [toLevi_comp h]; exact isEquiv_cap h (Side.isCellTrace h.lev)

theorem isEquiv (b) : Ch.IsEquiv R (-(deg K * n : ℕ)) (X.endMap S b π χ 𝓘 {b}) := (h.kunneth.2.2.comp (isEquiv_toLevi h b)).cast (add_zero _)

theorem endMap_change {π' : Submodule R' (GA K n → W')} {χ'} (h' : X.IsStep S π' χ' 𝓘) (hb : b ∈ E) {φ : R →+* R'} (w : W →ₛₗ[φ] W')
    (hπ : ∀ f ∈ π, w ∘ f ∈ π') (hχ : ∀ x, χ' (part S x) = φ (χ (part S x))) (x) :
    X.endMap S b π' χ' 𝓘 E (change w _ _ x) = TensorProduct.map (change w _ _) (change φ.toSemilinearMap _ _) (X.endMap S b π χ 𝓘 E x) := by
  have he (T) (x : (Af K)ˣ) : φ (eps p T R x) = eps p T R' x := map_padic h'.nil φ _
  have van {Y : Type} {Z : Set Y} (f) (m : f ∈ vanish R W Z) : w ∘ f ∈ vanish R' W' Z := mem_vanish.2 fun y hy => by simp [mem_vanish.1 m y hy]
  have hi {f} (m : f ∈ coef S (cong p K _) (X.ind S π χ)) : w ∘ f ∈ coef S (cong p K _) (X.ind S π' χ') := by
    refine coef_pointwise m (fun _ => w) (by simp) (by simp) (by simp) fun _ g k a => ⟨fun u => congrArg w ((k a).1 u), fun t => ?_, ?_⟩
    · refine (congrArg w ((k a).2.1 t)).trans ((map_smulₛₗ w _ _).trans (congrArg (· • _) ?_))
      exact Units.inv_unique (u₁ := Units.map φ.toMonoidHom ((χ * eps p X.P R ^ n) _)) (u₂ := (χ' * eps p X.P R' ^ n) _) (by simp [he, hχ])
    · simpa only [comp_def, map_smulₛₗ, he] using hπ _ (k a).2.2
  have c : IsChange w (X.ends S π χ 𝓘 E) (X.ends S π' χ' 𝓘 E) := ⟨rfl, fun _ _ => rfl, fun _ _ m => ⟨hi m.1, van _ m.2⟩, fun _ => van⟩
  have c₁ : IsChange w (X.low S π 𝓘) (X.low S π' 𝓘) :=
    ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_pointwise m (fun _ => w) (by simp) (by simp) (by simp) fun _ => hπ, fun _ => van⟩
  have c₂ : IsChange φ.toSemilinearMap (X.one S χ) (X.one S χ') := by
    refine ⟨rfl, fun _ _ => rfl, fun _ _ m => coef_pointwise m (fun _ => φ) (by simp) (by simp) (by simp) fun _ g k u t tri a => ?_,
      fun _ f m => mem_vanish.2 fun y hy => (congrArg φ (mem_vanish.1 m y hy)).trans φ.map_zero⟩
    let _ := φ.toAlgebra
    rw [BorelIwasawa.wt_change X h.toIsChar (δ' := fun _ => χ') fun _ => hχ]
    exact (congrArg φ (k u t tri a)).trans (φ.map_mul _ _)
  have aw (r) {k} (m : k ∈ leviSpan X S π χ) : w ∘ k ∈ leviSpan X S π' χ' ∧ X.leviAlexanderWhitney₂ S π' χ' 𝓘 (Sys.of _ r (w ∘ k)) =
      TensorProduct.map (change w _ _) (change φ.toSemilinearMap _ _) (X.leviAlexanderWhitney₂ S π χ 𝓘 (Sys.of _ r k)) := by
    have l := (X.leviSys S π χ 𝓘).isCo_of.lin r
    have l' := (X.leviSys S π' χ' 𝓘).isCo_of.lin r
    induction m using Submodule.span_induction with
    | mem k m =>
      obtain ⟨f, hf, g, hg, rfl⟩ := m
      rw [show (w ∘ fun a : LeviBlockGroup n (Af K) => g a.2 • f a.1) = fun a => (φ.toSemilinearMap ∘ g) a.2 • (w ∘ f) a.1 from funext fun _ => map_smulₛₗ w _ _,
        h.kunneth.2.1 r f hf g hg, h'.kunneth.2.1 r _ (c₁.sub [] f hf) _ (c₂.sub [] g hg), map_sum]
      exact ⟨Submodule.subset_span ⟨_, c₁.sub [] f hf, _, c₂.sub [] g hg, rfl⟩, Finset.sum_congr rfl fun i _ => by
        rw [TensorProduct.map_tmul, c₁.of hf, c₂.of hg]⟩
    | zero => rw [map_comp_zero]; simp only [Sys.of_zero, map_zero, zero_mem, and_self]
    | add k k' m m' a a' =>
      rw [map_comp_add, l.add _ (Submodule.mem_sup_left m) _ (Submodule.mem_sup_left m'), l'.add _ (Submodule.mem_sup_left a.1) _ (Submodule.mem_sup_left a'.1)]
      exact ⟨add_mem a.1 a'.1, by simp only [map_add, a.2, a'.2]⟩
    | smul u k m a =>
      rw [show w ∘ (u • k) = φ u • (w ∘ k) from funext fun _ => map_smulₛₗ w _ _, l.smul _ _ (Submodule.mem_sup_left m), l'.smul _ _ (Submodule.mem_sup_left a.1)]
      exact ⟨Submodule.smul_mem _ _ a.1, by simp only [LinearMap.map_smulₛₗ, a.2, RingHom.id_apply]⟩
  induction x using Sys.Ch.ind' with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | of s ne f m =>
    simp only [Side.endMap, LinearMap.comp_apply, Side.toLevi]
    rw [c.of m, (isCo_endCo h hb).desc_of m, (isCo_endCo h' hb).desc_of (c.sub s f m), Side.endCo, Side.endCo]
    split_ifs with ex
    swap; simp only [map_zero]
    have sh := ex.choose_spec
    generalize ex.choose = γ at sh ⊢
    replace ne : s.map (γ • ·) ≠ [] := by simpa
    obtain ⟨f', m', e⟩ := exists_parSub (f := fun a => f ((X.emb γ)⁻¹ * a)) (E := E) h ne sh (X.valid_rel.sub_act γ s f m)
    have mw : w ∘ f' ∈ (X.parSys S b π' χ' 𝓘).sub (s.map (γ • ·)) :=
      (mem_parSub sh).2 ⟨hi ((mem_parSub sh).1 m').1, fun a k => by simp [((mem_parSub sh).1 m').2 a k]⟩
    have k := (Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.lev).cocycle
    rw [cup_eq_cap h ne sh m' e, cup_eq_cap (f := fun a => (w ∘ f) ((X.emb γ)⁻¹ * a)) h' ne sh mw fun a al => congrArg w (e a al),
      ← cup_eq_cap h ne sh m' fun _ _ => rfl, ← cup_eq_cap h' ne sh mw fun _ _ => rfl]
    rw [parSub_eq sh] at m'
    have this (t) : X.endCap S b (X.cellTr n R' S b) t (w ∘ f') = w ∘ X.endCap S b (X.cellTr n R S b) t f' := funext fun y => by
      simp only [Side.endCap, Function.comp_apply, map_smulₛₗ, Side.cellWt, he]
      rw [← integ_mapₛₗ (k.dist _ trivial) (isSch_cell h m' y) w]
      simp only [Side.cellTr, map_padic h'.nil]; rfl
    rw [cup, cup, this]
    exact (aw _ (endCap_mem h k _ m')).2
end EndMap
end ArtinAllFields.Cx
