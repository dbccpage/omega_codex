import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTorus.NeatLevel
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.RankOneTorus.Koszul
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Basic
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
open Ch ArtinAllFields.Cx Lc
open scoped RankOneChains.LatticeCoefficients
variable {p : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ) (O : Subgroup (GA K 1))

variable (R) in
abbrev RankOneFibre := (one X S O).fibre R O
variable (R) in
abbrev sc : Submodule R (GA K 1 → R) := schwartzOnQuotient O ⊤
def onCoset (a : GA K 1) (f : GA K 1 → R) (y : GA K 1) : R := if a⁻¹ * y ∈ O then f y else 0
def av (φ : GA K 1 → R) (a : GA K 1) : R := avg X S χ O fun t => φ (a * t)
def unitsOn : Subgroup (GA K 1) := (cong 1 K 1).comap (part S)

variable {X S χ O} {f : GA K 1 → R} {s : List (SubspaceFlagVertex K 1)}

theorem fibre_sub_eq_sc : (RankOneFibre R X S O).sub s = sc R O := if_pos trivial

theorem of_sub (h : f ∈ (RankOneFibre R X S O).sub s) : f ∈ sc R O := by rwa [fibre_sub_eq_sc] at h
theorem to_sub (h : f ∈ sc R O) : f ∈ (RankOneFibre R X S O).sub s := by rwa [fibre_sub_eq_sc]
theorem mv_mul (g γ y) : (one X S O).mv γ y * g = (one X S O).mv γ (y * g) := mul_assoc (X.emb γ) y g

theorem eq_zero_of_mem_fibre_null (h : f ∈ (RankOneFibre R X S O).null s) : f = 0 := by_contra fun ne => by
  obtain ⟨F, a, b, -⟩ := Fn.mem_null.1 h ne
  exact ((is_simple_module_of_finrank_eq_one (K := K) (A := K) (V := Fin 1 → K) (by simp)).2 F).elim a b

theorem rankOneFibre_valid : (RankOneFibre R X S O).Valid := CorrespondenceFibre₃.Valid.fibre ⟨Cut.valid_tits, fun _ _ _ => .all _ _⟩

theorem of_lin (s) : LinOn (sc R O) ((RankOneFibre R X S O).of s) := fibre_sub_eq_sc (R := R) (X := X) (S := S) (O := O) (s := s) ▸ (Sys.isCo_of _).lin s

theorem sc_shift (g) (h : f ∈ sc R O) : (fun y => f (y * g)) ∈ sc R O := by simpa using translate_mem_schwartzOnQuotient h 1 (h := g) (V' := O) fun _ m => ⟨m, .all _ _⟩

theorem isMap_shift (g) : (RankOneFibre R X S O).IsMap (RankOneFibre R X S O) id id fun h y => h (y * g) :=
  isMap_pre (R := R) (mv := (one X S O).mv) (mv' := (one X S O).mv) (S := sc R O) (S' := sc R O) (fun y : GA K 1 => y * g) (mv_mul g)
    (fun _ => sc_shift g) (one X S O).𝔉

theorem fibre_chains_hom_ext {M : Type} [AddCommGroup M] [Module R M] {a b : (RankOneFibre R X S O).Ch →ₗ[R] M}
    (h : ∀ s, ∀ f ∈ sc R O, a (Sys.of _ s f) = b (Sys.of _ s f)) : a = b := Sys.hom_ext fun s _ f m => h s f (of_sub m)

variable (R X S O) in
def shift : Representation R (GA K 1) (RankOneFibre R X S O).Ch where
  toFun g := Sys.map _ _ id fun h y => h (y * g)
  map_one' := fibre_chains_hom_ext fun s f m => by rw [(isMap_shift 1).map_of (to_sub m)]; simp only [List.map_id, mul_one]; rfl
  map_mul' a b := fibre_chains_hom_ext fun s f m => by
    rw [Module.End.mul_apply, (isMap_shift _).map_of (to_sub m), (isMap_shift _).map_of (to_sub m),
      (isMap_shift _).map_of (to_sub (sc_shift b m))]
    simp only [List.map_id, mul_assoc]

theorem shift_of (m : f ∈ sc R O) (g) : shift R X S O g (Sys.of _ s f) = Sys.of _ s fun y => f (y * g) :=
  ((isMap_shift g).map_of (to_sub m)).trans (by rw [List.map_id])

theorem isHom_shift (g) : IsHom 0 (shift R X S O g) := (isMap_shift g).isHom rankOneFibre_valid rankOneFibre_valid

theorem of_move (m : f ∈ sc R O) (γ : GeneralLinearOver K 1) : (RankOneFibre R X S O).of (s.map (γ • ·)) (fun y => f ((X.emb γ)⁻¹ * y)) = Sys.of _ s f :=
  rankOneFibre_valid.of_act γ (to_sub m)

variable (sm : IsLastVectorLevel X S χ O)
include sm

theorem le_unitsOn : O ≤ unitsOn S := fun _ h => part_mem_cong S (sm.le h)

theorem mem_sc (inv : ∀ u ∈ O, ∀ y, f (y * u) = f y) {C} (c : IsCompact C) (z : ∀ y, f y ≠ 0 → y ∈ C) : f ∈ sc R O :=
  ⟨⟨(IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, sm.isOpen.preimage (Homeomorph.mulLeft y⁻¹).continuous, by simp,
    fun _ h => by simpa using inv _ h y⟩, .intro c fun y => not_imp_comm.1 (z y), Set.subset_univ _⟩, fun _ => trivial, inv⟩

theorem coset_mem (a) : onCoset O a 1 ∈ sc R O :=
  mem_sc sm (fun u h y => by simp [onCoset, ← mul_assoc, mul_mem_cancel_right h]) ((Homeomorph.mulLeft a⁻¹).isCompact_preimage.2 isCompact_cong)
    fun _ h => sm.le (ite_ne_right_iff.1 h).1

theorem sc_ind {P : (GA K 1 → R) → Prop} (of : ∀ (r : R) a, P (r • onCoset O a 1))
    (add : ∀ f ∈ sc R O, ∀ g ∈ sc R O, P f → P g → P (f + g)) : ∀ f ∈ sc R O, P f := fun f m => by
  have := QuotientGroup.discreteTopology sm.isOpen
  have fin := (m.1.compact.image (QuotientGroup.continuous_mk (N := O))).finite_of_discrete
  convert (fin.toFinset.sum_induction (fun x => f x.out • onCoset O x.out 1) (fun f => f ∈ sc R O ∧ P f)
    (fun _ _ a b => ⟨add_mem a.1 b.1, add _ a.1 _ b.1 a.2 b.2⟩) ⟨zero_mem _, by simpa using of 0 1⟩
    fun _ _ => ⟨Submodule.smul_mem _ _ (coset_mem sm _), of _ _⟩).2
  funext y
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul O y
  simp only [Finset.sum_apply, Pi.smul_apply, onCoset, ← QuotientGroup.eq, QuotientGroup.out_eq', smul_ite_zero, Finset.sum_ite_eq', e, m.2.2 _ u.2]
  split_ifs with h
  · simp
  · exact image_eq_zero_of_notMem_tsupport fun k => h (fin.mem_toFinset.2 ⟨y, k, rfl⟩)

theorem exists_cuts {v} (hv : v ∈ S) : ∃ P : ℤ → Module.End R (RankOneFibre R X S O).Ch,
    (∀ m g x, P m (shift R X S O g x) = shift R X S O g (P (m + nu v g) x)) ∧ ∀ x, (∀ᶠ m in .atTop, P m x = 0) ∧ ∀ᶠ m in .atBot, P m x = x := by
  obtain ⟨fr, hfr⟩ : ∃ fr : List (SubspaceFlagVertex K 1) → GeneralLinearOver K 1, ∀ γ s, s ≠ [] → fr (s.map ((RankOneFibre R X S O).act γ)) = γ * fr s :=
    let ⟨fr, h⟩ := (rankOneFibre_valid (R := R) (X := X) (S := S) (O := O)).exists_frame
    ⟨fun s => (fr s)⁻¹, fun γ s ne => by simp only [h γ s ne, mul_inv_rev, inv_inv]⟩
  have z {u} (h : u ∈ O) := part_mem_iff.1 (le_unitsOn sm h) v hv
  obtain ⟨c, hc⟩ : ∃ c : ℤ → Module.End R (GA K 1 → R), ∀ m f y, c m f y = if m ≤ nu v y then f y else 0 :=
    ⟨fun m => LinearMap.mulLeft R fun y => if m ≤ nu v y then 1 else 0, by simp⟩
  have mem (m) {f} (h : f ∈ sc R O) : c m f ∈ sc R O := mem_sc sm (fun u k y => by simp [hc, z k, h.2.2 u k]) h.1.compact
    fun y ne => subset_tsupport _ (ite_ne_right_iff.1 (hc m f y ▸ ne)).2
  have co (m : ℤ) : (RankOneFibre R X S O).IsCo fun s f => (RankOneFibre R X S O).of s (c (m + nu v (X.emb (fr s))) f) := by
    refine ⟨fun _ => Sys.of_nil, fun s => .of_comb fun r a ha b hb => ?_, fun s f _ n => by rw [eq_zero_of_mem_fibre_null n, map_zero, Sys.of_zero], fun γ s f h _ => ?_⟩
    · rw [map_add, map_smul, (of_lin s).comb r (mem _ (of_sub ha)) (mem _ (of_sub hb))]
    obtain rfl | ne := eq_or_ne s []
    · rw [List.map_nil, Sys.of_nil, Sys.of_nil]
    refine .trans (congrArg _ (funext fun y => ?_)) (of_move (mem _ (of_sub h)) γ)
    rw [hc, hc, hfr γ s ne]
    exact if_congr (by simp only [map_mul, nu_mul, nu_inv]; omega) rfl rfl
  obtain ⟨P, hP⟩ : ∃ P : ℤ → Module.End R (RankOneFibre R X S O).Ch, ∀ m s, ∀ f ∈ sc R O, P m (Sys.of _ s f) = Sys.of _ s (c (m + nu v (X.emb (fr s))) f) :=
    ⟨_, fun m s f h => (co m).desc_of (to_sub h)⟩
  refine ⟨P, fun m g => LinearMap.congr_fun (f := P m ∘ₗ shift R X S O g) (g := shift R X S O g ∘ₗ P _) (fibre_chains_hom_ext fun s f h => ?_), ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, shift_of h, hP _ _ _ h, hP _ _ _ (sc_shift g h), shift_of (mem _ h)]
    refine congrArg _ (funext fun y => ?_)
    rw [hc, hc]
    exact if_congr (by rw [nu_mul]; omega) rfl rfl
  let G (x) := (∀ᶠ m in .atTop, P m x = 0) ∧ ∀ᶠ m in .atBot, P m x = x
  have add (x y) (a : G x) (b : G y) : G (x + y) :=
    ⟨(a.1.and b.1).mono fun _ e => by rw [map_add, e.1, e.2, add_zero], (a.2.and b.2).mono fun _ e => by rw [map_add, e.1, e.2]⟩
  refine Sys.Ch.ind (P := G) (fun s f h => sc_ind sm (P := fun f => G (Sys.of _ s f)) (fun r a => ?_)
    (fun f a g b => by rw [(of_lin s).add f a g b]; exact add _ _) f (of_sub h)) add
  have e (m) : c m (onCoset O a 1) = if m ≤ nu v a then onCoset O a 1 else 0 := funext fun y => by
    by_cases h : a⁻¹ * y ∈ O
    · simp [hc, ite_apply, show nu v a = nu v y by simpa [neg_add_eq_zero] using z h]
    · simp [hc, ite_apply, onCoset, h]
  simp only [G, hP _ _ _ (Submodule.smul_mem _ r (coset_mem sm a)), map_smul, e]
  exact ⟨(Filter.eventually_gt_atTop (nu v a - nu v (X.emb (fr s)))).mono fun m h => by rw [if_neg (by omega), smul_zero, Sys.of_zero],
    (Filter.eventually_le_atBot (nu v a - nu v (X.emb (fr s)))).mono fun m h => by rw [if_pos (by omega)]⟩

theorem reg {π : Pl K → GA K 1} (hπ : ∀ v w, nu w (π v) = if w = v then 1 else 0) {l : List (Pl K)} (nd : l.Nodup) (le : ∀ v ∈ l, v ∈ S) :
    Reg ((shift R X S O).comp (part S)) (l.map π) := by
  induction nd with
  | nil => trivial
  | @cons v l ne _ ih =>
    obtain ⟨hv, le⟩ := List.forall_mem_cons.1 le
    obtain ⟨P, c, lim⟩ := exists_cuts sm hv
    refine ⟨ih le, fun x h => ?_⟩
    obtain ⟨b, hb⟩ := (lim x).1.exists
    obtain ⟨a, ha, ab⟩ := ((lim x).2.and (Filter.eventually_le_atBot b)).exists
    rw [← ha]; clear ha
    induction a, ab using Int.le_induction_down with
    | base => rw [hb]; exact zero_mem _
    | pred m _ k =>
      have := sub_mem (map_rel (shift R X S O (part S (π v))) (fun g _ => rep_comm (shift R X S O) _ (part S g)) k)
        (map_rel (P (m - 1)) (List.forall_mem_map.2 fun w hw x => by rw [MonoidHom.comp_apply, c, nu_part, if_pos hv, hπ, if_neg (ne w hw), add_zero]) h)
      rwa [map_sub, MonoidHom.comp_apply, c, nu_part, if_pos hv, hπ, if_pos rfl, sub_add_cancel, sub_sub_cancel] at this

variable [Fact p.Prime] [Algebra ℤ_[p] R] (ok : RankOneChains.Ok p S χ)
include ok

theorem coset_out (a y : GA K 1) (x : GA K 1 ⧸ O.comap (part S)) :
    onCoset O a (1 : GA K 1 → R) (y * part S x.out) = if x = ↑(a⁻¹ * y)⁻¹ ∧ a⁻¹ * y ∈ latOne p S then 1 else 0 := by
  have mem (u) : u ∈ O ↔ part S u ∈ O ∧ part Sᶜ u ∈ cong p K 1 := by
    have k (h : part Sᶜ u ∈ cong p K 1) : u ∈ O ↔ part S u ∈ O := by
      simpa [part_part, part_mul_compl] using O.mul_mem_cancel_right (y := part S u) (sm.off ⟨_, h, rfl⟩)
    exact ⟨fun h => have c := part_mem_cong_of_tame (T := Sᶜ) (fun v a b => a (ok.lev.wild b)) (sm.le h); ⟨(k c).1 h, c⟩, fun h => (k h.2).2 h.1⟩
  refine if_congr ?_ rfl rfl
  conv_rhs => rw [← QuotientGroup.out_eq' x, eq_comm, QuotientGroup.eq]
  rw [mem]; simp [latOne, part_part, mul_assoc]

theorem linOn_av_sc : LinOn (sc R O) (av X S χ O) := by
  have fin (y) := sc_ind sm (P := fun f => (Function.support fun x : GA K 1 ⧸ O.comap (part S) => chr X S χ x.out • f (y * part S x.out)).Finite)
    (fun r a => (Set.finite_singleton (QuotientGroup.mk (a⁻¹ * y)⁻¹)).subset fun x h =>
      (ite_ne_right_iff.1 (coset_out sm ok a y x ▸ right_ne_zero_of_mul (right_ne_zero_of_mul h))).1.1)
    fun f _ g _ a b => by simp only [Pi.add_apply, smul_add]; exact (a.union b).subset (Function.support_add _ _)
  exact ⟨fun f a g b => funext fun y => (finsum_congr fun _ => smul_add ..).trans (finsum_add_distrib (fin y f a) (fin y g b)),
    fun r f a => funext fun y => .trans (finsum_congr fun _ => mul_left_comm ..) (smul_finsum' r (fin y f a)).symm⟩

theorem av_mem_ps : ∀ f ∈ sc R O, av X S χ O f ∈ X.ps R S fun _ => χ := by
  refine sc_ind sm (fun r a => ?_) fun f a g b => by rw [(linOn_av_sc sm ok).add f a g b]; exact add_mem
  have : av X S χ O (onCoset O a 1) = chr X S χ a • RankOneChains.delta X S χ a := funext fun y => by
    simp only [av, avg, coset_out sm ok]
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (O.comap (part S)) (a⁻¹ * y)⁻¹
    rw [finsum_eq_single _ (QuotientGroup.mk (a⁻¹ * y)⁻¹) fun x ne => by rw [if_neg fun h => ne h.1, smul_zero], e, map_mul,
      show chr X S χ u = 1 by simpa [chr, cls_part, part_part] using sm.triv _ u.2]
    simp [RankOneChains.delta, chr, mul_comm]
  rw [(linOn_av_sc sm ok).smul r _ (coset_mem sm a), this]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (RankOneChains.LatticeCoefficients.delta_mem X ok a))

theorem isMap_average : (RankOneFibre R X S O).IsMap (X.one S χ) id id (av X S χ O) :=
  ⟨fun _ _ => rfl, fun s _ => by rw [fibre_sub_eq_sc]; exact linOn_av_sc sm ok,
    fun γ _ _ f _ => funext fun a => congrArg (avg X S χ O) (funext fun t => congrArg f (mul_assoc (X.emb γ)⁻¹ a t).symm),
    fun _ _ f h => av_mem_ps sm ok f (of_sub h), fun _ _ f _ n => by rw [eq_zero_of_mem_fibre_null n, (linOn_av_sc sm ok).zero]; exact zero_mem _⟩

omit sm ok in
theorem ps_right (h : f ∈ X.ps R S fun _ => χ) (y g) : chr X S χ g * f (y * part S g) = f y := by
  have := RankOneChains.LatticeCoefficients.ps_eq X h (ℓ := y * part S g) (a := y) (by simp)
  rwa [map_mul, RankOneChains.LatticeCoefficients.w_part, Units.val_mul, mul_assoc, Units.mul_right_inj] at this

omit ok in
theorem domain_mem (h : f ∈ X.ps R S fun _ => χ) (lv : IsLev p S) (a) : onCoset (unitsOn S) a f ∈ sc R O := by
  obtain ⟨C, c, z⟩ := h.2.2.2
  refine mem_sc sm (fun u m y => if_congr (by rw [← mul_assoc, mul_mem_cancel_right (le_unitsOn sm m)]) ?_ rfl)
    (((Homeomorph.mulLeft (part S a⁻¹)).isCompact_preimage.2 (isCompact_cong (p := 1))).mul c) fun y ne => ?_
  · rw [← ps_right h y u, sm.triv u m, one_mul, ← h.2.1 _ (part_mem_cong_of_tame (T := Sᶜ) (fun v a b => a (lv.wild b)) (sm.le m)) (y * part S u),
      part_part, Set.inter_self, mul_assoc, part_mul_compl]
  · obtain ⟨m, ne⟩ := ite_ne_right_iff.1 ne
    exact ⟨_, by simpa [unitsOn] using m, _, not_imp_comm.1 (z y) ne, part_mul_compl S y⟩

theorem exists_back {M : Type} [AddCommGroup M] [Module R M] (mk : (RankOneFibre R X S O).Ch →ₗ[R] M)
    (H : ∀ a, ∃ z, chr X S χ z = 1 ∧ a⁻¹ * part S z ∈ unitsOn S ∧ ∀ x, mk (shift R X S O (part S z) x) = mk x)
    {Q : Finset (GA K 1 ⧸ O.comap (part S))} (hQ : ∀ x, x ∈ Q ↔ x.out ∈ unitsOn S) :
    ∃ σ : (X.one S χ).Ch →ₗ[R] M, (∀ x, ∃ y, σ x = mk y ∧ σ (d x) = mk (d y)) ∧
      σ ∘ₗ Sys.map _ _ id (av X S χ O) = mk ∘ₗ ∑ u ∈ Q, chr X S χ u.out • shift R X S O (part S u.out) := by
  have mem {f} (h : f ∈ X.ps R S fun _ => χ) := domain_mem sm h ok.lev
  have any {f} (h : f ∈ X.ps R S fun _ => χ) (s a) : mk (Sys.of _ s (onCoset (unitsOn S) a f)) = mk (Sys.of _ s (onCoset (unitsOn S) 1 f)) := by
    obtain ⟨z, c, m, e⟩ := H a
    rw [← e, shift_of (mem h a)]
    refine congrArg mk (congrArg _ (funext fun y => if_congr ?_ (by rw [← ps_right h y z, c, one_mul]) rfl))
    rw [mul_left_comm, mul_mem_cancel_right m, inv_one, one_mul]
  have co : (X.one S χ).IsCo fun s f => mk (Sys.of _ s (onCoset (unitsOn S) 1 f)) := by
    refine ⟨fun _ => by rw [Sys.of_nil, map_zero], fun s => .of_comb fun r a ha b hb => ?_, fun s f _ n => ?_, fun γ s f h k => ?_⟩
    · rw [← map_smul, ← map_add, ← (of_lin s).comb r (mem ha 1) (mem hb 1)]
      exact congrArg mk (congrArg _ (funext fun y => by simp [onCoset, ite_add_ite]))
    · rw [(RankOneChains.LatticeCoefficients.mem_null X).1 n, show onCoset (unitsOn S) 1 (0 : GA K 1 → R) = 0 from funext fun _ => ite_self _, Sys.of_zero, map_zero]
    · rw [← any k _ (X.emb γ), ← of_move (mem h 1) γ]
      exact congrArg mk (congrArg _ (funext fun y => if_congr (by rw [inv_one, one_mul]) rfl rfl))
  refine ⟨Sys.desc _ fun s f => mk (Sys.of _ s (onCoset (unitsOn S) 1 f)), fun x => ?_, fibre_chains_hom_ext fun s => sc_ind sm (fun r a => ?_)
    fun f a g b e e' => by rw [(of_lin s).add f a g b, map_add, map_add, e, e']⟩
  · induction x using Sys.Ch.ind with
    | of s f h => exact ⟨_, co.desc_of h, by rw [co.desc_d (BorelIwasawa.valid_sys X) h, rankOneFibre_valid.d_of (to_sub (mem h 1)), ArtinSoluble.Z.K.map_cob mk]⟩
    | add x y a b => obtain ⟨⟨a, e⟩, b, e'⟩ := And.intro a b; exact ⟨a + b, by simp only [map_add, e.1, e.2, e'.1, e'.2, and_self]⟩
  have m := coset_mem sm a
  rw [(of_lin s).smul r _ m, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, (isMap_average sm ok).map_of (to_sub m),
    co.desc_of (av_mem_ps sm ok _ m), ← any (av_mem_ps sm ok _ m) _ a, List.map_id]
  refine congrArg (r • mk ·) (.trans (b := (of_lin s).lm (∑ u ∈ Q, chr X S χ u.out • ⟨_, sc_shift (part S u.out) m⟩)) (congrArg _ (funext fun y => ?_))
    (by simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, shift_of m]; rfl))
  have k (x : GA K 1 ⧸ O.comap (part S)) (ne : chr X S χ x.out • onCoset O a (1 : GA K 1 → R) (y * part S x.out) ≠ 0) : a⁻¹ * y ∈ unitsOn S ↔ x ∈ Q := by
    have : a⁻¹ * y * x.out ∈ unitsOn S := by
      simpa [unitsOn, part_part, mul_assoc] using le_unitsOn sm (ite_ne_right_iff.1 (right_ne_zero_of_mul ne)).1
    rw [hQ]; exact ⟨fun h => (mul_mem_cancel_left h).1 this, fun h => (mul_mem_cancel_right h).1 this⟩
  rw [Submodule.coe_sum, Finset.sum_apply, onCoset]
  split_ifs with h
  · exact finsum_eq_sum_of_support_subset _ fun x ne => (k x ne).1 h
  · exact (Finset.sum_eq_zero fun x m => by_contra fun ne => h ((k x ne).2 m)).symm

end ArtinAllFields.Zeta.ZetaThetaLift.RankOneTorus
