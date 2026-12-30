import Gln.ArtinConjecture.AllFields.Complexes.Boundary.TwoFrames.LocalTrace
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.CoefficientSystems
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.CellTrace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Functions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Shapiro
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Bd.Two
open Ch ArtinAllFields.Cx Lc Md
open Kron (IsTest IsDist)
open Zeta (lat Hyp)
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S S' : Set (Pl K)} {b : Bool} {T : List (GA K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → ℤ_[p]}
  {μ : Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R} {a : GA K (n + 1)} {l : List (GA K (n + 1))}

variable (S' μ) in
def middleCapLocal (f : GA K (n + 1) → W) (a : GA K (n + 1)) : W :=
  infl X S' b (fun m => (tw R X b m)⁻¹.val • X.cellWt R S b m • integ μ fun w => onLat p S' a f (X.cell b w.1 m)) a a

variable (R T) in
def red (l : List (GA K (n + 1))) (U : Set (supportedOnPlaces (Fin n) (X.cellPlaces S b))) : R := algebraMap ℤ_[p] R (T l U)

theorem red_dist (hT : X.IsParTrace S b T) (l) : IsDist .univ (red R T l) := (hT.dist l).map (algebraMap ℤ_[p] R).toAddMonoidHom

theorem coords (h : a ∈ adelicParabolic₂ n X b) : ∃ w m, a = X.nat (rad b w * levi m) := by
  obtain ⟨w, m, rfl⟩ := h
  exact ⟨w, m.map X.nat X.nat, by rw [← Md.nat_cell, X.nat_nat]⟩

theorem red_smooth (hT : X.IsParTrace S b T) (nil : IsNilpotent (p : R)) {I Z : Type} [TopologicalSpace Z] (v : Z → I → GA K (n + 1))
    (c : ∀ i, Continuous (v · i)) (mem : ∀ z i, v z i ∈ adelicParabolic₂ n X b) (s : List I) (U) (t : IsTest .univ U) :
    IsLocallyConstant fun z => red R T (s.map (v z)) U := by
  refine (smooth_alg nil).comp_continuous (f := fun z => T (s.map (v z)) U) ?_
  obtain ⟨k, s, rfl⟩ : ∃ (k : ℕ) (f : Fin k → I), .ofFn f = s := ⟨_, _, s.ofFn_get⟩
  rcases ne_or_eq k (deg K * n + 1) with ne | rfl
  · exact continuous_const.congr fun z => (hT.len _ _ (by simpa using ne)).symm
  choose w m e using fun i z => coords (mem z i)
  have k (i) := continuous_coord (b := b) (w := w i) (m := m i) (((continuous_nat X).comp' (c i)).congr fun z => by rw [e, X.nat_nat])
  simpa only [List.map_ofFn, Function.comp_def, ← e] using (hT.cont U t).comp' (continuous_pi fun i => (k (s i)).1.prodMk (k (s i)).2)

open End Blk in
variable (X S b) in
theorem exists_aff (w) (m : LA n K) : ∃ A : supportedOnPlaces (Fin n) (X.cellPlaces S b) ≃ₜ supportedOnPlaces (Fin n) (X.cellPlaces S b),
    ∀ z, ∃ w', X.cell b w m * X.cell b z.1 1 = X.cell b w' m ∧ A z = toSupportedOnPlaces _ w' :=
  ⟨(Homeomorph.smul (ad b (m.map X.nat X.nat))).trans (.addLeft (toSupportedOnPlaces _ w)), fun z =>
    ⟨w + (ad b (m.map X.nat X.nat)).val.mulVec z.1, by rw [Blk.cell_mul, mul_one], by rw [map_add, toSupportedOnPlaces_mulVec, Blk.toPl_val_eq_self]; rfl⟩⟩

theorem wt_eq (m : LA n K) : (tw R X b m)⁻¹.val * X.cellWt R S b m =
    eps p (X.cellPlaces S b) R (if b then (X.cls m.2 ^ n / X.cls m.1)⁻¹ else X.cls m.2 ^ n / X.cls m.1)⁻¹ := by
  unfold tw Side.cellWt Side.cellPlaces
  generalize X.cls m.2 ^ n / X.cls m.1 = x
  have : eps p .univ R x = eps p X.P R x * eps p X.Pᶜ R x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  cases b <;> simp [this]

theorem red_sym (hT : X.IsParTrace S b T) (hl : ∀ v ∈ l, v ∈ adelicParabolic₂ n X b) {w m} {A : supportedOnPlaces (Fin n) (X.cellPlaces S b) → supportedOnPlaces (Fin n) (X.cellPlaces S b)}
    (hA : ∀ z, ∃ w', X.cell b w m * X.cell b z.1 1 = X.cell b w' m ∧ A z = toSupportedOnPlaces _ w') {U} (t : IsTest .univ U) (lev : IsLev p S') :
    red R T (l.map (part S')) U = (tw R X b m)⁻¹.val * X.cellWt R S b m * red R T (l.map (X.cell b w m * ·)) (A '' U) := by
  rw [red, hT.atWild _ (List.forall_mem_map.2 fun v m => coords (part_mem_adelicParabolic₂ S' (hl v m)))]
  simp only [List.map_map, Function.comp_def, part_part, Set.inter_eq_left.2 lev.wild]
  have c (v m) := coords (hl v m)
  rw [← hT.atWild l c, hT.sym l c w (m.map X.nat X.nat) U t, map_mul, ← Md.nat_cell, X.nat_nat, wt_eq, ← EpsilonCharacter.val_eps, red, Set.image_congr' (g := A)]
  · simp only [Prod.map_fst, Prod.map_snd, Side.cls, MonoidHom.comp_apply]
  intro z
  obtain ⟨w', e, k⟩ := hA z
  rw [show rad b z.1 = X.nat (X.cell b z.1 1) by rw [Side.cell, map_one, mul_one, X.nat_nat], ← map_mul, e, Md.nat_cell, split_eq, k]

variable [NeZero n] {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {f : GA K (n + 1) → H.W}

theorem mem_end {s} (sh : Shares s (endSub n K b) := by simp [Shares]) : f ∈ (EndSystem b H χ).sub s ↔ f ∈ coef S (cong p K _) (X.ind S H.π χ) ∧
    ∀ a, X.Allows (X.allow S (step n H.𝓘 ∅)) (endSub n K b) a → f a = 0 := by simp [Side.parSys, sh]

variable (h : Ok H χ S') (hf : f ∈ (EndSystem b H χ).sub [])
include h hf

theorem cut_mem (a) : onLat p S' a f ∈ (EndSystem b H χ).sub [] := by
  rw [mem_end] at hf ⊢
  exact ⟨onLat_mem_coef h.le hf.1 a, fun x k => by rw [onLat_apply, hf.2 x k, ite_self]⟩

theorem inv_off : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a := fun u m a => by
  rw [mem_end] at hf
  rw [← hf.1.2.1 _ (part_mem_cong S'ᶜ m) a, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 h.le)]

theorem fin_lat : ∃ F : Finset (GA K (n + 1) ⧸ lat p _ S'), ∀ a : GA K _, ↑a ∉ F → f a = 0 := by
  rw [mem_end] at hf; exact coef_lattices h.le hf.1

theorem isSchwartz_comp_cell (m : LA n K) : IsSch .univ fun w : supportedOnPlaces (Fin n) (X.cellPlaces S b) => f (X.cell b w.1 m) := by
  obtain ⟨u, e⟩ := IsUnit.exists_left_inv (a := X.cellWt R S b m) (Units.isUnit _)
  simpa only [smul_smul, e, one_smul] using (isSch_section_of_mem_tests ((h.step.range_cell b _).1 ⟨f, hf, rfl⟩).1 m).const_smul u

theorem middleCapLocal_eq_smul_integ_of_over {m} (o : Over X S' b a m) :
    middleCapLocal S' μ f a = ((tw R X b m)⁻¹.val * X.cellWt R S b m) • integ μ fun w => onLat p S' a f (X.cell b w.1 m) := by
  rw [middleCapLocal, infl_eq _ o, if_pos (by simp), mul_smul]
  intro u hu m
  have e (w) : X.cell b w (m * Blk.pm S'ᶜ u) = X.cell b w m * part S'ᶜ (levi u) := by rw [Blk.part_levi_eq_levi_partPair, Side.cell, Side.cell, map_mul, mul_assoc]
  simp only [e, inv_off h (cut_mem h hf a) _ (Md.levi_mem_cong hu)]
  simp only [tw, Side.cellWt, Blk.partPair_apply, Prod.fst_mul, Prod.snd_mul, map_mul, map_div, map_pow, cls_part, mul_one,
    eps_unit _ _ h.lev.wild (isSUnit_cls X S' hu.1), eps_unit _ _ h.lev.wild (isSUnit_cls X S' hu.2)]

theorem slice_eq {w m u} (hu : u ∈ cong p K _) {A : supportedOnPlaces (Fin n) (X.cellPlaces S b) → supportedOnPlaces (Fin n) (X.cellPlaces S b)}
    (hA : ∀ z, ∃ w', X.cell b w m * X.cell b z.1 1 = X.cell b w' m ∧ A z = toSupportedOnPlaces _ w') :
    slice X S S' b f (X.cell b w m * part S'ᶜ u) = fun z => onLat p S' (X.cell b w m) f (X.cell b (A z).1 m) := funext fun z => by
  obtain ⟨w', e, k⟩ := hA z
  have := ((h.step.range_cell b _).1 ⟨_, cut_mem h hf (X.cell b w m), rfl⟩).2.1 w' m
  simp only [Side.cellWt, (Units.isUnit _).smul_left_cancel] at this
  rw [k, Blk.val_toPl_eq_idem_smul, this, ← e, onLat_apply, inv_mul_cancel_left, slice]
  generalize X.cell b z.1 1 = x
  refine ite_congr rfl (fun k => ?_) fun _ => rfl
  rw [(part_commute S'ᶜ S' disjoint_compl_left _ _).right_comm, inv_off h hf u hu, ← inv_off h hf _ (Md.mem_lat.1 k), part_part, Set.inter_self,
    mul_assoc, part_mul_compl]

theorem isSchwartz_slice_of_mem_parabolic (a) (k : part S' a ∈ adelicParabolic₂ n X b) : IsSch .univ (slice X S S' b f a) := by
  obtain ⟨m, w, u, hu, rfl⟩ := (exists_over h.lev).2 k
  obtain ⟨A, hA⟩ := exists_aff X S b w m
  rw [slice_eq h hf hu hA]
  exact (isSchwartz_comp_cell h (cut_mem h hf _) m).precomp A.isClosedEmbedding

theorem middleCapLocal_eq_localTrace (hT : X.IsParTrace S b T) (hl : ∀ v ∈ l, v ∈ adelicParabolic₂ n X b) : middleCapLocal S' (red R T l) f = twoFrameLocalTrace S' (red R T) l f := funext fun a => by
  by_cases k : part S' a ∈ adelicParabolic₂ n X b
  swap; · rw [twoFrameLocalTrace, if_neg k, middleCapLocal, infl_of_not (mt (exists_over h.lev).1 k)]
  obtain ⟨m, o⟩ := (exists_over h.lev).2 k
  rw [twoFrameLocalTrace, if_pos k, middleCapLocal_eq_smul_integ_of_over h hf o]
  have s := isSchwartz_slice_of_mem_parabolic h hf a k
  obtain ⟨w, u, hu, rfl⟩ := o
  obtain ⟨A, hA⟩ := exists_aff X S b w m
  rw [← onLat_congr (x := X.cell b w m) (by rw [inv_mul_cancel_left]; exact cong_le_lat (part_mem_cong _ hu)), ← integ_image A.surjective,
    ← slice_eq h hf hu hA, ← integ_mul_left (by rw [Set.image_empty, (red_dist hT l).empty]) s]
  refine integ_congr s fun U t _ => ?_
  have := red_sym (R := R) hT (l := l.map ((X.cell b w m)⁻¹ * ·)) (List.forall_mem_map.2 fun v k => mul_mem (inv_mem cell_mem) (hl v k)) hA t h.lev
  simpa only [List.map_map, Function.comp_def, mul_inv_cancel_left, List.map_id', map_mul, map_inv, part_part, Set.inter_compl_self, part_empty,
    mul_one] using this.symm

theorem exists_middleCapLocal_eq_sum : ∃ (ι : Type) (F : Finset ι) (U : ι → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b))) (k : ι → GA K (n + 1) → H.W),
    (∀ i ∈ F, IsTest .univ (U i) ∧ k i ∈ midCoef X S' b (middleCoefficients b H χ)) ∧ ∀ μ : _ → R, IsDist .univ μ → middleCapLocal S' μ f = ∑ i ∈ F, μ (U i) • k i := by
  obtain ⟨F, hF⟩ := fin_lat h hf
  obtain ⟨G, e, hG⟩ : ∃ G : GA K (n + 1) → supportedOnPlaces (Fin n) (X.cellPlaces S b) → LA n K → H.W,
      (∀ x w m, G x w m = X.cellWt R S b m • onLat p S' x f (X.cell b w.1 m)) ∧ ∀ x, IsSch .univ (G x) ∧ ∀ w, G x w ∈ lcoef H χ :=
    ⟨_, fun _ _ _ => rfl, fun x => mem_schwartzTensor.1 ((h.step.range_cell b _).1 ⟨_, cut_mem h hf x, rfl⟩).1⟩
  refine ⟨_, F.sigma fun L => (hG L.out).1.finite.toFinset.erase 0, fun i => G i.1.out ⁻¹' {i.2},
    fun i => infl X S' b (fun m => (tw R X b m)⁻¹.val • i.2 m) i.1.out, fun ⟨L, k⟩ m => ?_, fun μ d => funext fun a => ?_⟩
  · simp only [Finset.mem_sigma, Finset.mem_erase, Set.Finite.mem_toFinset] at m
    obtain ⟨-, ne, w, rfl⟩ := m
    refine ⟨(hG _).1.fibre ne, Submodule.subset_span ⟨_, ?_, _, rfl⟩⟩
    simpa only [mem_mcoef, smul_smul, Units.mul_inv, one_smul] using (hG L.out).2 w
  simp only [middleCapLocal, Finset.sum_apply, Pi.smul_apply, infl, ← QuotientGroup.eq, QuotientGroup.out_eq', if_true]
  by_cases o : ∃ m, Over X S' b a m
  swap; · simp only [dif_neg o, smul_zero, Finset.sum_const_zero]
  simp only [dif_pos o, Finset.sum_sigma, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  generalize o.choose = m
  rw [← onLat_congr (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := lat p (n + 1) S') a)))]
  generalize QuotientGroup.mk (s := lat p (n + 1) S') a = L
  split_ifs with k
  · have := integ_map d (hG L.out).1 (LinearMap.proj (R := R) m)
    simp only [LinearMap.proj_apply, e] at this
    rw [← integ_smul d (isSchwartz_comp_cell h (cut_mem h hf _) m), this, (hG _).1.integ_eq d.empty, Finset.sum_erase _ (by simp), Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · have z (x) : onLat p S' L.out f x = 0 := by rw [onLat_out]; exact ite_eq_right_iff.2 fun e => hF x (e ▸ k)
    simp only [z, integ_zero d.empty, smul_zero]

omit hf

theorem linOn_middleCapLocal (d : IsDist .univ μ) : LinOn ((EndSystem b H χ).sub []) (middleCapLocal S' μ) := by
  refine ⟨fun f hf g hg => funext fun a => ?_, fun r f hf => funext fun a => ?_⟩ <;> rcases em (∃ m, Over X S' b a m) with ⟨m, o⟩ | o
  · rw [Pi.add_apply, middleCapLocal_eq_smul_integ_of_over h hf o, middleCapLocal_eq_smul_integ_of_over h hg o, middleCapLocal_eq_smul_integ_of_over h (add_mem hf hg) o, ← smul_add,
      ← integ_add d (isSchwartz_comp_cell h (cut_mem h hf a) m) (isSchwartz_comp_cell h (cut_mem h hg a) m)]
    simp only [onLat_apply, Pi.add_apply, ite_add_zero]
  · simp only [Pi.add_apply, middleCapLocal, infl_of_not o, add_zero]
  · rw [Pi.smul_apply, middleCapLocal_eq_smul_integ_of_over h hf o, middleCapLocal_eq_smul_integ_of_over h (Submodule.smul_mem _ r hf) o, smul_comm, ← integ_smul d (isSchwartz_comp_cell h (cut_mem h hf a) m)]
    simp only [onLat_apply, Pi.smul_apply, smul_ite, smul_zero]
  · simp only [Pi.smul_apply, middleCapLocal, infl_of_not o, smul_zero]

theorem middleCapLocal_mem_null (d : IsDist .univ μ) {t} (ne : t ≠ []) (hf : f ∈ (EndSystem b H χ).sub t) (z : f ∈ (EndSystem b H χ).null t) : middleCapLocal S' μ f ∈ (MiddleSystem₂ b H χ S').null t := by
  refine mem_vanish.2 fun a ⟨m, o, al⟩ => ?_
  obtain ⟨hf, z⟩ : f ∈ (EndSystem b H χ).sub [] ∧ ∀ w, f (X.cell b w m) = 0 := by
    by_cases sh : Shares t (endSub n K b)
    · exact ⟨by rw [mem_end]; exact (mem_end sh).1 hf, fun w => z _ ((X.end_flag_iff_mem_alive_leviVx h.step.lev h.step.proper (Set.mem_singleton b) ne sh w m).2 al)⟩
    · obtain rfl : f = 0 := by simpa [Side.parSys, sh] using hf
      exact ⟨zero_mem _, fun _ => rfl⟩
  simp only [middleCapLocal_eq_smul_integ_of_over h hf o, onLat_apply, z, ite_self, integ_zero d.empty, smul_zero]

include hf

theorem middleCapLocal_mem_sub (d : IsDist .univ μ) {s} (sh : Shares s (endSub n K b)) : middleCapLocal S' μ f ∈ (MiddleSystem₂ b H χ S').sub s := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_middleCapLocal_eq_sum h hf
  rw [mid_sub, if_pos sh, e μ d]
  exact sum_mem fun i hi => Submodule.smul_mem _ _ (m i hi).2

theorem coboundary_middleCapLocal_eq_zero (hT : X.IsParTrace S b T) {I : Type} (v : I → GA K (n + 1)) (s : List I) : cob (fun s => middleCapLocal S' (red R T (s.map v)) f) s = 0 := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_middleCapLocal_eq_sum h hf
  obtain ⟨L, hL⟩ : ∃ L : (ι → ℤ_[p]) →+ GA K (n + 1) → H.W, ∀ x, L x = ∑ i ∈ F, algebraMap _ R (x i) • k i :=
    ⟨.mk' (fun x => ∑ i ∈ F, algebraMap _ R (x i) • k i) (by simp [add_smul, Finset.sum_add_distrib]), fun _ => rfl⟩
  simp only [e _ (red_dist hT _), red, ← hL]
  rw [← ArtinSoluble.Z.K.map_cob, hL]
  refine Finset.sum_eq_zero fun i hi => ?_
  have c := hT.closed (s.map v) _ (m i hi).1
  rw [ArtinSoluble.Z.K.cob_map] at c
  have : cob (fun s i => T (s.map v) (U i)) s i = 0 := (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i) _ _).trans c
  rw [this, map_zero, zero_smul]

theorem isLocallyConstant_middleCapLocal {Z : Type} [TopologicalSpace Z] {μ : Z → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R} (d : ∀ z, IsDist .univ (μ z))
    (s : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U)) : IsLocallyConstant fun z => middleCapLocal S' (μ z) f := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_middleCapLocal_eq_sum h hf
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => (F.eventually_all.2 fun i hi => (s _ (m i hi).1).eventually_eq z).mono fun y hy => ?_
  rw [e _ (d y), e _ (d z)]
  exact Finset.sum_congr rfl fun i hi => by rw [hy i hi]

theorem act_mem (γ) : (EndSystem b H χ).ρ γ f ∈ (EndSystem b H χ).sub [] := (h.step.shapiro b).1.sub_act γ [] f hf

theorem middleCapLocal_equivariant (hT : X.IsParTrace S b T) (γ : par (endSub n K b)) {I : Type} {v v' : I → GA K (n + 1)} (m : ∀ i, v i ∈ adelicParabolic₂ n X b)
    (m' : ∀ i, v' i ∈ adelicParabolic₂ n X b) {σ : I → I} (e : ∀ i, part S' (v' (σ i)) = part S' (X.emb γ.1 * v i)) (s : List I) :
    middleCapLocal S' (red R T ((s.map σ).map v')) ((EndSystem b H χ).ρ γ f) = (MiddleSystem₂ b H χ S').ρ γ (middleCapLocal S' (red R T (s.map v)) f) := by
  rw [middleCapLocal_eq_localTrace h (act_mem h hf γ) hT (List.forall_mem_map.2 fun i _ => m' i), middleCapLocal_eq_localTrace h hf hT (List.forall_mem_map.2 fun i _ => m i)]
  exact funext (localTrace_mul_left (Md.emb_mem γ) (by simp only [List.map_map, Function.comp_def, e]))

omit h hf

theorem fr_mem (g : GeneralLinearOver K (n + 1)) : X.cellFr b g ∈ adelicParabolic₂ n X b := Md.emb_mem ⟨_, mul_mem (toPar_mem (endSub n K b) g) (inv_mem (toPar_mem _ 1))⟩

theorem fr_mul (γ : par (endSub n K b)) (g) : X.cellFr b (γ.1 * g) = X.emb γ.1 * X.cellFr b g := by
  simp only [Side.cellFr, toPar_mul γ.2, map_mul, mul_assoc]

include h in
theorem isCocycle (hT : X.IsParTrace S b T) :
    (EndSystem b H χ).IsCocycle (MiddleSystem₂ b H χ S') id id (deg K * n) fun s => middleCapLocal S' (red R T ((s.map Vx.g).map (X.cellFr b))) := by
  have z {s f} (hf : f ∈ (EndSystem b H χ).sub s) : Shares s (endSub n K b) ∨ f = 0 := (em _).imp_right fun sh => by simpa [Side.parSys, sh] using hf
  have le {s f} (hf : f ∈ (EndSystem b H χ).sub s) : f ∈ (EndSystem b H χ).sub [] := by
    obtain sh | rfl := z hf
    exacts [by rw [mem_end]; exact (mem_end sh).1 hf, zero_mem _]
  have lin (l) := linOn_middleCapLocal h (red_dist hT l)
  refine ⟨⟨fun _ _ => rfl, fun t _ => ⟨fun f a g b => (lin _).1 f (le a) g (le b), fun r f a => (lin _).2 r f (le a)⟩, fun γ t _ f hf => ?_,
    fun s t _ _ f hf => ?_, fun s t ts l f hf z => ?_⟩, fun s t _ _ f hf => ?_⟩
  · rw [show (t.map ((EndSystem b H χ).act γ)).map Vx.g = (t.map Vx.g).map (γ.1 * ·) by rw [List.map_map, List.map_map]; rfl]
    exact middleCapLocal_equivariant h (le hf) hT γ fr_mem fr_mem (fun i => by rw [fr_mul]) _
  · obtain sh | rfl := z hf
    · exact middleCapLocal_mem_sub h (le hf) (red_dist hT _) (by rwa [List.map_id])
    · rw [← zero_smul R (0 : GA K (n + 1) → H.W), (lin _).2 0 0 (zero_mem _), zero_smul]; exact zero_mem _
  · rw [List.map_id]; exact middleCapLocal_mem_null h (red_dist hT _) (by rintro rfl; simp [List.subset_nil.1 ts] at l) hf z
  · simp only [List.map_map]; rw [coboundary_middleCapLocal_eq_zero h (le hf) hT]; exact zero_mem _

variable (b) in
include h in
theorem midCap_eq : ∃ T, X.IsParTrace (n := n) S b T ∧ midCap (W := H.W) R X S S' b = fun s => middleCapLocal S' (red R T ((s.map Vx.g).map (X.cellFr b))) := by
  obtain ⟨T, hT, e⟩ := (Side.isCellTrace (X := X) (n := n) (R := R) (b := b) h.step.lev).smooth
  have e (s) : X.cellTr n R S b s = red R T (s.map (X.cellFr b)) := funext (e s)
  exact ⟨T, hT, by funext s f a; simp only [midCap, middleCapLocal, Side.endCap, e, onLat]⟩

variable (b) in
include h in
theorem isCocycle_midCap : (EndSystem b H χ).IsCocycle (MiddleSystem₂ b H χ S') id id (deg K * n) (midCap R X S S' b) := by
  obtain ⟨T, hT, e⟩ := midCap_eq b h
  rw [e]; exact isCocycle h hT

end ArtinAllFields.Bd.Two
