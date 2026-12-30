import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LocalTrace.TraceOperator
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.FaceSystem
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.AffineAction
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.Bd.Two
open Ch ArtinAllFields.Cx Lc Md
open Kron (IsTest IsDist)
open Zeta (lat)
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S S' : Set (Pl K)} {b : Bool} {T : List (GA K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → ℤ_[p]}
  {μ : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R} {a : GA K (n + n')} {l : List (GA K (n + n'))}

variable (S' μ) in
def distributionMidCap (f : GA K (n + n') → W) (a : GA K (n + n')) : W :=
  infl X S' b (fun m => (tw R X b m)⁻¹.val • cellWt R X S b m • integ μ fun w => onLat p S' a f (cell X b w.1 m)) a a

variable (R T) in
def red (l : List (GA K (n + n'))) (U : Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))) : R := algebraMap ℤ_[p] R (T l U)

theorem red_dist (hT : IsParTrace X S b T) (l) : IsDist .univ (red R T l) := (hT.dist l).map (algebraMap ℤ_[p] R).toAddMonoidHom

theorem coords (h : a ∈ adelicParabolic n n' X b) : ∃ w m, a = X.nat (rad b w * levi m) := by
  obtain ⟨w, m, rfl⟩ := h
  exact ⟨w, m.map X.nat X.nat, by rw [← Md.nat_cell, X.nat_nat]⟩

theorem red_smooth (hT : IsParTrace X S b T) (nil : IsNilpotent (p : R)) {I Z : Type} [TopologicalSpace Z] (v : Z → I → GA K (n + n'))
    (c : ∀ i, Continuous (v · i)) (mem : ∀ z i, v z i ∈ adelicParabolic n n' X b) (s : List I) (U) (t : IsTest .univ U) :
    IsLocallyConstant fun z => red R T (s.map (v z)) U := by
  refine (smooth_alg nil).comp_continuous (f := fun z => T (s.map (v z)) U) ?_
  obtain ⟨k, s, rfl⟩ : ∃ (k : ℕ) (f : Fin k → I), .ofFn f = s := ⟨_, _, s.ofFn_get⟩
  rcases ne_or_eq k (deg K * (n * n') + 1) with ne | rfl
  · exact continuous_const.congr fun z => (hT.len _ _ (by simpa using ne)).symm
  choose w m e using fun i z => coords (mem z i)
  have k (i) := continuous_coord (b := b) (w := w i) (m := m i) (((continuous_nat X).comp' (c i)).congr fun z => by rw [e, X.nat_nat])
  simpa only [List.map_ofFn, Function.comp_def, ← e] using (hT.cont U t).comp' (continuous_pi fun i => (k (s i)).1.prodMk (k (s i)).2)

open Sh.Face in
variable (X S b) in
theorem exists_aff (w) (m : LA n n' K) : ∃ A : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) ≃ₜ supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b),
    ∀ z, ∃ w', cell X b w m * cell X b z.1 1 = cell X b w' m ∧ A z = toSupportedOnPlaces _ w' :=
  ⟨(Homeomorph.smul (ad b (m.map X.nat X.nat))).trans (.addLeft (toSupportedOnPlaces _ w)), fun z =>
    ⟨w + (ad b (m.map X.nat X.nat)).val.mulVec z.1, by rw [Sh.Face.cell_mul, mul_one], by rw [map_add, toPlaces_mulVec, Sh.Face.toPl_val_eq_self]; rfl⟩⟩

theorem wt_eq (m : LA n n' K) : (tw R X b m)⁻¹.val * cellWt R X S b m =
    eps p (X.cellPlaces S b) R (if b then (X.cls m.2 ^ n / X.cls m.1 ^ n')⁻¹ else X.cls m.2 ^ n / X.cls m.1 ^ n')⁻¹ := by
  rw [cellWt_eq]
  unfold tw Side.cellPlaces
  generalize X.cls m.2 ^ n / X.cls m.1 ^ n' = x
  have : eps p .univ R x = eps p X.P R x * eps p X.Pᶜ R x := by simp only [eps, MonoidHom.comp_apply, ← map_mul, part_mul_compl, part_univ]
  cases b <;> simp [this]

theorem red_sym (hT : IsParTrace X S b T) (hl : ∀ v ∈ l, v ∈ adelicParabolic n n' X b) {w m} {A : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)}
    (hA : ∀ z, ∃ w', cell X b w m * cell X b z.1 1 = cell X b w' m ∧ A z = toSupportedOnPlaces _ w') {U} (t : IsTest .univ U) (lev : IsLev p S') :
    red R T (l.map (part S')) U = (tw R X b m)⁻¹.val * cellWt R X S b m * red R T (l.map (cell X b w m * ·)) (A '' U) := by
  rw [red, hT.atWild _ (List.forall_mem_map.2 fun v m => coords (part_mem_adelicParabolic S' (hl v m)))]
  simp only [List.map_map, Function.comp_def, part_part, Set.inter_eq_left.2 lev.wild]
  have c (v m) := coords (hl v m)
  rw [← hT.atWild l c, hT.sym l c w (m.map X.nat X.nat) U t, map_mul, ← Md.nat_cell, X.nat_nat, wt_eq, ← EpsilonCharacter.val_eps, red, Set.image_congr' (g := A)]
  · simp only [Prod.map_fst, Prod.map_snd, Side.cls, MonoidHom.comp_apply]
  intro z
  obtain ⟨w', e, k⟩ := hA z
  rw [show rad b z.1 = X.nat (cell X b z.1 1) by rw [cell, map_one, mul_one, X.nat_nat], ← map_mul, e, Md.nat_cell, split_eq, k]

variable [NeZero n] [NeZero n'] {H : Hyp n n' R X S b} {χ : Kˣ →* R} {f : GA K (n + n') → H.W}

variable (h : H.Ok S') (hf : f ∈ (FaceEndSystem H).sub [])
include h hf

theorem cut_mem (a) : onLat p S' a f ∈ (FaceEndSystem H).sub [] := by
  rw [mem_end] at hf ⊢
  exact ⟨onLat_mem_coef h.le hf.1 a, fun x k => by rw [onLat_apply, hf.2 x k, ite_self]⟩

theorem inv_off : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a := fun u m a => by
  rw [mem_end] at hf
  rw [← hf.1.2.1 _ (part_mem_cong S'ᶜ m) a, part_part, Set.inter_eq_right.2 (Set.compl_subset_compl.2 h.le)]

theorem fin_lat : ∃ F : Finset (GA K (n + n') ⧸ lat p _ S'), ∀ a : GA K _, ↑a ∉ F → f a = 0 := by
  rw [mem_end] at hf; exact coef_lattices h.le hf.1

theorem isSchwartz_cell (m : LA n n' K) : IsSch .univ fun w : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) => f (cell X b w.1 m) := by
  obtain ⟨u, e⟩ := IsUnit.exists_left_inv (a := cellWt R X S b m) (Units.isUnit _)
  simpa only [smul_smul, e, one_smul] using (isSch_section_of_mem_tests (h.onCell f hf) m).const_smul u

theorem distributionMidCap_eq_integ_of_over {m} (o : Over X S' b a m) :
    distributionMidCap S' μ f a = ((tw R X b m)⁻¹.val * cellWt R X S b m) • integ μ fun w => onLat p S' a f (cell X b w.1 m) := by
  rw [distributionMidCap, infl_eq _ o, if_pos (by simp), mul_smul]
  intro u hu m
  have e (w) : cell X b w (m * Sh.Face.pm S'ᶜ u) = cell X b w m * part S'ᶜ (levi u) := by rw [Sh.Face.part_levi_eq_levi_leviPart, cell, cell, map_mul, mul_assoc]
  simp only [e, inv_off h (cut_mem h hf a) _ (Md.levi_mem_cong hu)]
  simp only [tw, cellWt_eq, Sh.Face.leviPart_apply, Prod.fst_mul, Prod.snd_mul, map_mul, map_div, map_pow, cls_part, mul_one, one_pow, div_one, Units.val_one,
    eps_unit _ _ h.lev.wild (isSUnit_cls X S' hu.1), eps_unit _ _ h.lev.wild (isSUnit_cls X S' hu.2)]

theorem slice_eq {w m u} (hu : u ∈ cong p K _) {A : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)}
    (hA : ∀ z, ∃ w', cell X b w m * cell X b z.1 1 = cell X b w' m ∧ A z = toSupportedOnPlaces _ w') :
    slice X S S' b f (cell X b w m * part S'ᶜ u) = fun z => onLat p S' (cell X b w m) f (cell X b (A z).1 m) := funext fun z => by
  obtain ⟨w', e, k⟩ := hA z
  have := h.flat _ (cut_mem h hf (cell X b w m)) w' m
  rw [k, Sh.Face.val_toPl_eq_idem_smul, this, ← e, onLat_apply, inv_mul_cancel_left, slice]
  generalize cell X b z.1 1 = x
  refine ite_congr rfl (fun k => ?_) fun _ => rfl
  rw [(part_commute S'ᶜ S' disjoint_compl_left _ _).right_comm, inv_off h hf u hu, ← inv_off h hf _ (Md.mem_lat.1 k), part_part, Set.inter_self,
    mul_assoc, part_mul_compl]

theorem isSchwartz_slice (a) (k : part S' a ∈ adelicParabolic n n' X b) : IsSch .univ (slice X S S' b f a) := by
  obtain ⟨m, w, u, hu, rfl⟩ := (exists_over h.lev).2 k
  obtain ⟨A, hA⟩ := exists_aff X S b w m
  rw [slice_eq h hf hu hA]
  exact (isSchwartz_cell h (cut_mem h hf _) m).precomp A.isClosedEmbedding

theorem distributionMidCap_eq_localTrace (hT : IsParTrace X S b T) (hl : ∀ v ∈ l, v ∈ adelicParabolic n n' X b) : distributionMidCap S' (red R T l) f = blockLocalTrace S' (red R T) l f := funext fun a => by
  by_cases k : part S' a ∈ adelicParabolic n n' X b
  swap; · rw [blockLocalTrace, if_neg k, distributionMidCap, infl_of_not (mt (exists_over h.lev).1 k)]
  obtain ⟨m, o⟩ := (exists_over h.lev).2 k
  rw [blockLocalTrace, if_pos k, distributionMidCap_eq_integ_of_over h hf o]
  have s := isSchwartz_slice h hf a k
  obtain ⟨w, u, hu, rfl⟩ := o
  obtain ⟨A, hA⟩ := exists_aff X S b w m
  rw [← onLat_congr (x := cell X b w m) (by rw [inv_mul_cancel_left]; exact cong_le_lat (part_mem_cong _ hu)), ← integ_image A.surjective,
    ← slice_eq h hf hu hA, ← integ_mul_left (by rw [Set.image_empty, (red_dist hT l).empty]) s]
  refine integ_congr s fun U t _ => ?_
  have := red_sym (R := R) hT (l := l.map ((cell X b w m)⁻¹ * ·)) (List.forall_mem_map.2 fun v k => mul_mem (inv_mem cell_mem) (hl v k)) hA t h.lev
  simpa only [List.map_map, Function.comp_def, mul_inv_cancel_left, List.map_id', map_mul, map_inv, part_part, Set.inter_compl_self, part_empty,
    mul_one] using this.symm

theorem exists_distributionMidCap_eq_sum : ∃ (ι : Type) (F : Finset ι) (U : ι → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b))) (k : ι → GA K (n + n') → H.W),
    (∀ i ∈ F, IsTest .univ (U i) ∧ k i ∈ midCoef X S' b (twistedMidCoeffModule X b (lcoef p S H.σ))) ∧ ∀ μ : _ → R, IsDist .univ μ → distributionMidCap S' μ f = ∑ i ∈ F, μ (U i) • k i := by
  obtain ⟨F, hF⟩ := fin_lat h hf
  obtain ⟨G, e, hG⟩ : ∃ G : GA K (n + n') → supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b) → LA n n' K → H.W,
      (∀ x w m, G x w m = cellWt R X S b m • onLat p S' x f (cell X b w.1 m)) ∧ ∀ x, IsSch .univ (G x) ∧ ∀ w, G x w ∈ lcoef p S H.σ :=
    ⟨_, fun _ _ _ => rfl, fun x => mem_schwartzTensor.1 (h.onCell _ (cut_mem h hf x))⟩
  refine ⟨_, F.sigma fun L => (hG L.out).1.finite.toFinset.erase 0, fun i => G i.1.out ⁻¹' {i.2},
    fun i => infl X S' b (fun m => (tw R X b m)⁻¹.val • i.2 m) i.1.out, fun ⟨L, k⟩ m => ?_, fun μ d => funext fun a => ?_⟩
  · simp only [Finset.mem_sigma, Finset.mem_erase, Set.Finite.mem_toFinset] at m
    obtain ⟨-, ne, w, rfl⟩ := m
    refine ⟨(hG _).1.fibre ne, Submodule.subset_span ⟨_, ?_, _, rfl⟩⟩
    simpa only [mem_mcoef, smul_smul, Units.mul_inv, one_smul] using (hG L.out).2 w
  simp only [distributionMidCap, Finset.sum_apply, Pi.smul_apply, infl, ← QuotientGroup.eq, QuotientGroup.out_eq', if_true]
  by_cases o : ∃ m, Over X S' b a m
  swap; · simp only [dif_neg o, smul_zero, Finset.sum_const_zero]
  simp only [dif_pos o, Finset.sum_sigma, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
  generalize o.choose = m
  rw [← onLat_congr (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := lat p (n + n') S') a)))]
  generalize QuotientGroup.mk (s := lat p (n + n') S') a = L
  split_ifs with k
  · have := integ_map d (hG L.out).1 (LinearMap.proj (R := R) m)
    simp only [LinearMap.proj_apply, e] at this
    rw [← integ_smul d (isSchwartz_cell h (cut_mem h hf _) m), this, (hG _).1.integ_eq d.empty, Finset.sum_erase _ (by simp), Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  · have z (x) : onLat p S' L.out f x = 0 := by rw [onLat_out]; exact ite_eq_right_iff.2 fun e => hF x (e ▸ k)
    simp only [z, integ_zero d.empty, smul_zero]

omit hf

theorem linOn_distributionMidCap (d : IsDist .univ μ) : LinOn ((FaceEndSystem H).sub []) (distributionMidCap S' μ) := by
  refine ⟨fun f hf g hg => funext fun a => ?_, fun r f hf => funext fun a => ?_⟩ <;> rcases em (∃ m, Over X S' b a m) with ⟨m, o⟩ | o
  · rw [Pi.add_apply, distributionMidCap_eq_integ_of_over h hf o, distributionMidCap_eq_integ_of_over h hg o, distributionMidCap_eq_integ_of_over h (add_mem hf hg) o, ← smul_add,
      ← integ_add d (isSchwartz_cell h (cut_mem h hf a) m) (isSchwartz_cell h (cut_mem h hg a) m)]
    simp only [onLat_apply, Pi.add_apply, ite_add_zero]
  · simp only [Pi.add_apply, distributionMidCap, infl_of_not o, add_zero]
  · rw [Pi.smul_apply, distributionMidCap_eq_integ_of_over h hf o, distributionMidCap_eq_integ_of_over h (Submodule.smul_mem _ r hf) o, smul_comm, ← integ_smul d (isSchwartz_cell h (cut_mem h hf a) m)]
    simp only [onLat_apply, Pi.smul_apply, smul_ite, smul_zero]
  · simp only [Pi.smul_apply, distributionMidCap, infl_of_not o, smul_zero]

theorem distributionMidCap_mem_null (d : IsDist .univ μ) {t} (ne : t ≠ []) (hf : f ∈ (FaceEndSystem H).sub t) (z : f ∈ (FaceEndSystem H).null t) : distributionMidCap S' μ f ∈ (H.FaceMiddleSystem S').null t := by
  refine mem_vanish.2 fun a ⟨m, o, al⟩ => ?_
  obtain ⟨hf, z⟩ : f ∈ (FaceEndSystem H).sub [] ∧ ∀ w, f (cell X b w m) = 0 := by
    by_cases sh : Shares t (endSub n n' K b)
    · exact ⟨by rw [mem_end]; exact (mem_end sh).1 hf, fun w => z _ ((h.fibres ne sh w m).2 al)⟩
    · obtain rfl : f = 0 := by simpa [FaceEndSystem, endSys, sh] using hf
      exact ⟨zero_mem _, fun _ => rfl⟩
  simp only [distributionMidCap_eq_integ_of_over h hf o, onLat_apply, z, ite_self, integ_zero d.empty, smul_zero]

include hf

theorem distributionMidCap_mem_sub (d : IsDist .univ μ) {s} (sh : Shares s (endSub n n' K b)) : distributionMidCap S' μ f ∈ (H.FaceMiddleSystem S').sub s := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_distributionMidCap_eq_sum h hf
  rw [mid_sub, if_pos sh, e μ d]
  exact sum_mem fun i hi => Submodule.smul_mem _ _ (m i hi).2

theorem cob_distributionMidCap_eq_zero (hT : IsParTrace X S b T) {I : Type} (v : I → GA K (n + n')) (s : List I) : cob (fun s => distributionMidCap S' (red R T (s.map v)) f) s = 0 := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_distributionMidCap_eq_sum h hf
  obtain ⟨L, hL⟩ : ∃ L : (ι → ℤ_[p]) →+ GA K (n + n') → H.W, ∀ x, L x = ∑ i ∈ F, algebraMap _ R (x i) • k i :=
    ⟨.mk' (fun x => ∑ i ∈ F, algebraMap _ R (x i) • k i) (by simp [add_smul, Finset.sum_add_distrib]), fun _ => rfl⟩
  simp only [e _ (red_dist hT _), red, ← hL]
  rw [← ArtinSoluble.Z.K.map_cob, hL]
  refine Finset.sum_eq_zero fun i hi => ?_
  have c := hT.closed (s.map v) _ (m i hi).1
  rw [ArtinSoluble.Z.K.cob_map] at c
  have : cob (fun s i => T (s.map v) (U i)) s i = 0 := (ArtinSoluble.Z.K.map_cob (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i) _ _).trans c
  rw [this, map_zero, zero_smul]

theorem isLocallyConstant_distributionMidCap {Z : Type} [TopologicalSpace Z] {μ : Z → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R} (d : ∀ z, IsDist .univ (μ z))
    (s : ∀ U, IsTest .univ U → IsLocallyConstant (μ · U)) : IsLocallyConstant fun z => distributionMidCap S' (μ z) f := by
  obtain ⟨ι, F, U, k, m, e⟩ := exists_distributionMidCap_eq_sum h hf
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => (F.eventually_all.2 fun i hi => (s _ (m i hi).1).eventually_eq z).mono fun y hy => ?_
  rw [e _ (d y), e _ (d z)]
  exact Finset.sum_congr rfl fun i hi => by rw [hy i hi]

theorem act_mem (γ) : (FaceEndSystem H).ρ γ f ∈ (FaceEndSystem H).sub [] := h.shapiro.1.sub_act γ [] f hf

theorem distributionMidCap_equivariant (hT : IsParTrace X S b T) (γ : par (endSub n n' K b)) {I : Type} {v v' : I → GA K (n + n')} (m : ∀ i, v i ∈ adelicParabolic n n' X b)
    (m' : ∀ i, v' i ∈ adelicParabolic n n' X b) {σ : I → I} (e : ∀ i, part S' (v' (σ i)) = part S' (X.emb γ.1 * v i)) (s : List I) :
    distributionMidCap S' (red R T ((s.map σ).map v')) ((FaceEndSystem H).ρ γ f) = (H.FaceMiddleSystem S').ρ γ (distributionMidCap S' (red R T (s.map v)) f) := by
  rw [distributionMidCap_eq_localTrace h (act_mem h hf γ) hT (List.forall_mem_map.2 fun i _ => m' i), distributionMidCap_eq_localTrace h hf hT (List.forall_mem_map.2 fun i _ => m i)]
  exact funext (localTrace_left_translate (Md.emb_mem γ) (by simp only [List.map_map, Function.comp_def, e]))

omit h hf

theorem fr_mem (g : GeneralLinearOver K (n + n')) : cellFr X b g ∈ adelicParabolic n n' X b := Md.emb_mem ⟨_, mul_mem (toPar_mem (endSub n n' K b) g) (inv_mem (toPar_mem _ 1))⟩

theorem fr_mul (γ : par (endSub n n' K b)) (g) : cellFr X b (γ.1 * g) = X.emb γ.1 * cellFr X b g := by
  simp only [cellFr, toPar_mul γ.2, map_mul, mul_assoc]

include h in
theorem isCocycle (hT : IsParTrace X S b T) :
    (FaceEndSystem H).IsCocycle (H.FaceMiddleSystem S') id id (deg K * (n * n')) fun s => distributionMidCap S' (red R T ((s.map Vx.g).map (cellFr X b))) := by
  have z {s f} (hf : f ∈ (FaceEndSystem H).sub s) : Shares s (endSub n n' K b) ∨ f = 0 := (em _).imp_right fun sh => by simpa [FaceEndSystem, endSys, sh] using hf
  have le {s f} (hf : f ∈ (FaceEndSystem H).sub s) : f ∈ (FaceEndSystem H).sub [] := by
    obtain sh | rfl := z hf
    exacts [by rw [mem_end]; exact (mem_end sh).1 hf, zero_mem _]
  have lin (l) := linOn_distributionMidCap h (red_dist hT l)
  refine ⟨⟨fun _ _ => rfl, fun t _ => ⟨fun f a g b => (lin _).1 f (le a) g (le b), fun r f a => (lin _).2 r f (le a)⟩, fun γ t _ f hf => ?_,
    fun s t _ _ f hf => ?_, fun s t ts l f hf z => ?_⟩, fun s t _ _ f hf => ?_⟩
  · rw [show (t.map ((FaceEndSystem H).act γ)).map Vx.g = (t.map Vx.g).map (γ.1 * ·) by rw [List.map_map, List.map_map]; rfl]
    exact distributionMidCap_equivariant h (le hf) hT γ fr_mem fr_mem (fun i => by rw [fr_mul]) _
  · obtain sh | rfl := z hf
    · exact distributionMidCap_mem_sub h (le hf) (red_dist hT _) (by rwa [List.map_id])
    · rw [← zero_smul R (0 : GA K (n + n') → H.W), (lin _).2 0 0 (zero_mem _), zero_smul]; exact zero_mem _
  · rw [List.map_id]; exact distributionMidCap_mem_null h (red_dist hT _) (by rintro rfl; simp [List.subset_nil.1 ts] at l) hf z
  · simp only [List.map_map]; rw [cob_distributionMidCap_eq_zero h (le hf) hT]; exact zero_mem _

variable (μ) in
def endCapSingle (f : GA K (n + n') → W) (m : LA n n' K) : W := cellWt R X S b m • integ μ fun w => f (cell X b w.1 m)

include h hf

theorem endCapSingle_mem (d : IsDist .univ μ) : endCapSingle μ f ∈ lcoef p S H.σ := by
  obtain ⟨s, k⟩ := mem_schwartzTensor.1 (h.onCell f hf)
  refine Set.mem_of_eq_of_mem (funext fun m => ?_) (integ_mem d.empty s k)
  exact (integ_smul d (isSchwartz_cell h hf m) _).symm.trans (integ_map d s (LinearMap.proj (R := R) m))

theorem count_mcap_eq_endCapSingle (d : IsDist .univ μ) : count R X S' b (distributionMidCap S' μ f) = endCapSingle μ f := by
  obtain ⟨T, z⟩ := fin_lat h hf
  have mem (x) : (fun m => (tw R X b m)⁻¹.val • endCapSingle μ (onLat p S' x f) m) ∈ twistedMidCoeffModule X b (lcoef p S H.σ) := by
    simp only [mem_mcoef, smul_smul, Units.mul_inv, one_smul]; exact endCapSingle_mem h (cut_mem h hf x) d
  have e : distributionMidCap S' μ f = ∑ L ∈ T, infl X S' b (fun m => (tw R X b m)⁻¹.val • endCapSingle μ (onLat p S' L.out f) m) L.out := by
    ext a
    rw [Finset.sum_apply, Finset.sum_eq_single (a : GA K (n + n') ⧸ lat p _ S') (fun L _ ne => infl_off (by rwa [← QuotientGroup.eq, QuotientGroup.out_eq']))]
    · have l := QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : GA K (n + n') ⧸ lat p _ S'))
      rw [infl_congr l, onLat_congr l]; rfl
    · intro k
      rw [show onLat p S' (a : GA K (n + n') ⧸ lat p _ S').out f = 0 from funext fun x => (onLat_out ..).trans (ite_eq_right_iff.2 fun e => z x (e ▸ k))]
      simp [infl, endCapSingle, integ_zero d.empty]
  funext m
  conv_rhs => rw [← sum_onLat z, endCapSingle]
  rw [e, Pl.lin_sum count_lin fun L _ => infl_mem (mem _) _]
  simp only [Finset.sum_apply]
  rw [integ_sum d fun L _ => isSchwartz_cell h (cut_mem h hf _) m, Finset.smul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [count_infl (h.unr b (mem _)), smul_smul, Units.mul_inv, one_smul, endCapSingle, ite_eq_left_iff, not_exists]
  exact fun e => by simp [onLat_apply, e, integ_zero d.empty]

end ArtinAllFields.EF.Op.Bd.Two
