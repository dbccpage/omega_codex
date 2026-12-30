import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocalRules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernelDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CentralCorrespondence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
noncomputable section
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model ext0)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.Z.K.Ad (ev_idem)
open Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  {S : Set (Pl K)} {y y' : Mat K N N} {Y : Set (Mat K N N)} {u : Pl K} {R : Type} [CommRing R]

theorem wild_iff : u ∈ wild p K ↔ ∃ v, 𝔰.X.pl v = u := not_not.symm.trans (Set.ext_iff.1 𝔰.X.range_place u).symm
theorem place_mem_wild₂ (v) : 𝔰.X.pl v ∈ wild p K := (wild_iff 𝔰).2 ⟨v, rfl⟩
theorem π_ev (v x) : 𝔰.X.π v x = 𝔰.X.iso v (ev (𝔰.X.pl v) x) := 𝔰.X.π_eq v x

theorem ad_ext {x y : Af K} (a : ∀ u ∉ wild p K, ev u x = ev u y) (b : ∀ v, 𝔰.X.π v x = 𝔰.X.π v y) : x = y := ArtinSoluble.Z.K.Ad.ev_ext fun u => by
  by_cases m : u ∈ wild p K
  · obtain ⟨v, rfl⟩ := (wild_iff 𝔰).1 m
    exact (𝔰.X.iso v).injective (by rw [← π_ev, ← π_ev, b])
  · exact a u m

theorem mat_eq (a : ∀ u ∉ wild p K, y.map (ev u) = y'.map (ev u)) (b : ∀ v, y.map (𝔰.X.π v) = y'.map (𝔰.X.π v)) : y = y' :=
  Matrix.ext fun i j => ad_ext 𝔰 (fun u n => congrFun₂ (a u n) i j) fun v => congrFun₂ (b v) i j

theorem map_π (v) : y.map (𝔰.X.π v) = (y.map (ev (𝔰.X.pl v))).map (𝔰.X.iso v) := Matrix.ext fun _ _ => π_ev 𝔰 _ _

variable (p y) in
def sl : Mat K N N := idem (wild p K)ᶜ • (y - 1) + 1

theorem continuous_sl : Continuous (sl (K := K) (N := N) p) := by unfold sl; fun_prop

theorem ev_sl : (sl p y).map (ev u) = if u ∈ wild p K then 1 else y.map (ev u) := by
  rw [sl, Matrix.map_add _ (map_add _), map_idem_smul, Matrix.map_sub _ (map_sub _)]
  by_cases m : u ∈ wild p K <;> simp [m]

theorem π_sl (v) : (sl p y).map (𝔰.X.π v) = 1 := by rw [map_π, ev_sl, if_pos (place_mem_wild₂ 𝔰 v)]; simp

def up (g : ∀ v, GL (Fin N) (𝒦 v)) : GA K N := part (wild p K) ((ArtinSoluble.L.Op.ZetaEigenvalues.exists_lift (X := 𝔰.X) (N := N)).choose g)

variable (g : ∀ v, GL (Fin N) (𝒦 v))

theorem π_up (v) : (up 𝔰 g).val.map (𝔰.X.π v) = (g v).val := by
  rw [map_π, up, map_part, if_pos (place_mem_wild₂ 𝔰 v), ← map_π]
  exact congrArg Units.val (((ArtinSoluble.L.Op.ZetaEigenvalues.exists_lift (X := 𝔰.X) (N := N)).choose_spec.2 g).2 v)

theorem ev_up (n : u ∉ wild p K) : (up 𝔰 g).val.map (ev u) = 1 := by rw [up, map_part, if_neg n]

variable (y) in
def mk : Mat K N N := (up 𝔰 g).val * sl p y

theorem π_mk (v) : (mk 𝔰 y g).map (𝔰.X.π v) = (g v).val := by rw [mk, Matrix.map_mul, π_up, π_sl, mul_one]
theorem ev_mk (n : u ∉ wild p K) : (mk 𝔰 y g).map (ev u) = y.map (ev u) := by rw [mk, Matrix.map_mul, ev_up 𝔰 g n, ev_sl, if_neg n, one_mul]
theorem sl_mk : sl p (mk 𝔰 y g) = sl p y := mat_eq 𝔰 (fun u n => by rw [ev_sl, ev_sl, ev_mk 𝔰 g n]) fun v => by rw [π_sl, π_sl]
theorem mk_one : mk 𝔰 y 1 = sl p y := mat_eq 𝔰 (fun u n => by rw [ev_sl, if_neg n, ev_mk 𝔰 _ n]) fun v => by rw [π_sl, π_mk]; rfl
theorem mk_sl : mk 𝔰 (sl p y) g = mk 𝔰 y g := by rw [← mk_one 𝔰, mk, sl_mk, mk]

variable {g} in
theorem mk_self (h : ∀ v, y.map (𝔰.X.π v) = (g v).val) : mk 𝔰 y g = y := mat_eq 𝔰 (fun _ => ev_mk 𝔰 g) fun v => by rw [π_mk, h]

theorem continuous_mk : Continuous fun x : Mat K N N × _ => mk 𝔰 x.1 x.2 :=
  (Units.continuous_val.comp ((continuous_part _).comp (ArtinSoluble.L.Op.ZetaEigenvalues.exists_lift (X := 𝔰.X) (N := N)).choose_spec.1)).snd'.matrix_mul continuous_sl.fst'

variable (y) in
theorem mk_or : (∃ x g, mk 𝔰 x g = y) ∨ ∃ v, ¬ IsUnit (y.map (𝔰.X.π v)) :=
  (forall_or_exists_not _).imp (fun h => ⟨y, fun v => (h v).unit, mk_self 𝔰 fun _ => rfl⟩) id

theorem hom_det (f : Af K →+* R) : f y.det = (y.map f).det := f.map_det y

theorem isUnit_π (v) : IsUnit (y.map (𝔰.X.π v)) ↔ ev (𝔰.X.pl v) y.det ≠ 0 := by
  rw [isUnit_iff_isUnit_det, ← hom_det, π_ev, isUnit_iff_ne_zero, map_ne_zero]

theorem det_mk (h : ev u y.det ≠ 0) : ev u (mk 𝔰 y g).det ≠ 0 := by
  by_cases m : u ∈ wild p K
  · obtain ⟨v, rfl⟩ := (wild_iff 𝔰).1 m
    rw [← isUnit_π, π_mk]; exact Units.isUnit _
  · rwa [hom_det, ev_mk 𝔰 g m, ← hom_det]

theorem mk_dom (h : y ∈ dom p 𝔰.j K N) : mk 𝔰 y g ∈ dom p 𝔰.j K N := ⟨fun v m => det_mk 𝔰 g (h.1 v m), h.2.imp fun _ => .imp id (det_mk 𝔰 g)⟩

theorem pur_mk_eq_ite_prod (f : ∀ v, GL (Fin N) (𝒦 v) → R) : sliceTimesWildFunctions 𝔰 Y f (mk 𝔰 y g) = if sl p y ∈ Y then ∏ v, f v (g v) else 0 := by
  rw [sliceTimesWildFunctions, Set.indicator_apply, ← sl_mk 𝔰 g]
  exact if_congr .rfl (Finset.prod_congr rfl fun v _ => by rw [π_mk]; exact Units.val_injective.extend_apply ..) rfl

theorem pur_eq_zero_of_not_isUnit {v} (n : ¬ IsUnit (y.map (𝔰.X.π v))) (f : ∀ v, GL (Fin N) (𝒦 v) → R) : sliceTimesWildFunctions 𝔰 Y f y = 0 :=
  Set.indicator_apply_eq_zero.2 fun _ => Finset.prod_eq_zero (Finset.mem_univ v) (extend_apply' _ _ _ n)

variable {U : ∀ v, Set (GL (Fin N) (𝒦 v))}

theorem mk_box : mk 𝔰 y g ∈ 𝔰.box Y U ↔ sl p y ∈ Y ∧ ∀ v, g v ∈ U v := by
  change sl p _ ∈ Y ∧ _ ↔ _
  simp only [sl_mk, π_mk, Units.val_inj, exists_eq_right']

theorem box_not {v} (n : ¬ IsUnit (y.map (𝔰.X.π v))) : y ∉ 𝔰.box Y U := fun h => n ((h.2 v).imp fun _ h => h.2.symm)

theorem box_eq : 𝔰.box Y U = (fun x => mk 𝔰 x.1 x.2) '' (Y ∩ sl p ⁻¹' Y) ×ˢ Set.univ.pi U := by
  refine subset_antisymm (fun y h => ?_) (Set.image_subset_iff.2 fun x h => (mk_box 𝔰 _).2 ⟨h.1.2, fun v => h.2 v trivial⟩)
  choose g m e using h.2
  exact ⟨(sl p y, g), ⟨⟨h.1, by rw [Set.mem_preimage, ← mk_one 𝔰 (y := y), sl_mk]; exact h.1⟩, fun v _ => m v⟩, (mk_sl 𝔰 g).trans (mk_self 𝔰 e)⟩

theorem isTest_box (t : IsTest (dom p 𝔰.j K N) Y) (h : ∀ v, IsTest .univ (U v)) : IsTest (dom p 𝔰.j K N) (𝔰.box Y U) := by
  refine ⟨?_, isOpen_iff_eventually.2 fun y m => .and ((t.2.preimage continuous_sl).eventually_mem m.1) (eventually_all.2 fun v => ?_), ?_⟩
  · rw [box_eq]
    exact ((t.1.inter_right (t.1.isClosed.preimage continuous_sl)).prod (isCompact_univ_pi fun v => (h v).1)).image (continuous_mk 𝔰)
  · have o : IsOpen (Units.val '' U v) := by
      have := FiniteDimensional.complete ℚ_[p] (𝒦 v)
      let _ : NormedRing (Matrix (Fin N) (Fin N) (𝒦 v)) := Matrix.linftyOpNormedRing
      have : HasSummableGeomSeries (Matrix (Fin N) (Fin N) (𝒦 v)) :=
        @instHasSummableGeomSeriesOfCompleteSpace _ _ (inferInstance : CompleteSpace (Fin N → Fin N → 𝒦 v))
      exact Units.isOpenMap_val _ (h v).2
    exact ((o.preimage (continuous_id.matrix_map (𝔰.X.cont v))).eventually_mem (x := y) ((m.2 v).imp fun _ => .imp id Eq.symm)).mono
      fun _ => Exists.imp fun _ => .imp id Eq.symm
  · rw [box_eq]; exact Set.image_subset_iff.2 fun x h => mk_dom 𝔰 _ (t.3 h.1.1)

theorem ext_box {m m' : Set (Mat K N N) → R} (d : IsDist (dom p 𝔰.j K N) m) (d' : IsDist (dom p 𝔰.j K N) m') (t : IsTest (dom p 𝔰.j K N) Y)
    (h : ∀ Y U, IsTest (dom p 𝔰.j K N) Y → (∀ v, IsTest .univ (U v)) → m (𝔰.box Y U) = m' (𝔰.box Y U)) : m Y = m' Y := by
  refine sub_eq_zero.1 ((d.sub d').mem_of_cover t (Q := ⊥)
    (𝓑 := {B | ∃ Y U, 𝔰.box Y U = B ∧ IsTest (dom p 𝔰.j K N) Y ∧ ∀ v, IsTest .univ (U v)}) ?_ ?_ fun y i => ?_)
  · rintro _ ⟨Y, U, rfl, a, b⟩ _ ⟨Y', U', rfl, a', b'⟩
    refine ⟨_, _, Set.ext fun y => ?_, a.inter a'.isClopen, fun v => (b v).inter (b' v).isClopen⟩
    obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
    · simp only [Set.mem_inter_iff, mk_box, forall_and]; exact and_and_and_comm
    · simp [box_not 𝔰 n]
  · rintro _ ⟨Y, U, rfl, a, b⟩
    exact ⟨isTest_box 𝔰 a b, sub_eq_zero.2 (h Y U a b)⟩
  obtain ⟨y, g, rfl⟩ := (mk_or 𝔰 y).resolve_right fun ⟨v, n⟩ => n ((isUnit_π 𝔰 v).2 ((t.3 i).1 _ (MayerVietoris₅.wild_mul.ge (.inl (place_mem_wild₂ 𝔰 v)))))
  have := NeZero.mk 𝔰.prime.ne_zero
  obtain ⟨A, B, a, b, ma, mb, le⟩ := isOpen_prod_iff.1 (t.2.preimage (continuous_mk 𝔰)) (sl p y) g (by rwa [← mk_sl] at i)
  obtain ⟨V, o, le'⟩ := isOpen_pi_iff'.1 b g mb
  obtain ⟨Z, z, mz⟩ := Kron.exists_test ((a.inter (MayerVietoris₅.isOpen_dom (p := p) (j := 𝔰.j))).mem_nhds ⟨ma, by simpa only [mk_one, sl_mk] using mk_dom 𝔰 1 (t.3 i)⟩)
  have (v : P) : ∃ U, IsTest (V v) U ∧ g v ∈ U := by
    have := FiniteDimensional.proper ℚ_[p] (𝒦 v)
    exact Kron.exists_test ((o v).1.mem_nhds (o v).2)
  choose U u mu using this
  refine ⟨_, ⟨Z, U, rfl, z.mono Set.inter_subset_right, fun v => (u v).univ⟩, (mk_box 𝔰 g).2 ⟨mz, mu⟩, ?_⟩
  rw [box_eq]
  exact Set.image_subset_iff.2 fun x h => le ⟨(z.3 h.1.1).1, le' fun v m => (u v).3 (h.2 v m)⟩

variable (z : ∀ v, (𝒦 v)ˣ)

def wildComponentIdele : (Af K)ˣ := ∏ v, 𝔰.X.inc v (z v)

theorem proj_wildComponentIdele (v) : 𝔰.X.π v (wildComponentIdele 𝔰 z) = z v := congrArg Units.val (ArtinSoluble.L.Op.BoundaryVectorOperator.map_ideleOfLocalUnits 𝔰.X z v)

theorem ev_idl_eq_one_of_not_mem_wild (n : u ∉ wild p K) : ev u (wildComponentIdele 𝔰 z).val = 1 := by
  rw [wildComponentIdele, Units.coe_prod, map_prod]
  exact Finset.prod_eq_one fun v _ => by rw [𝔰.X.inc_eq]; exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne (fun e => n ((wild_iff 𝔰).2 ⟨v, e.symm⟩)) _

theorem part_wildComponentIdele (le : wild p K ⊆ S) : part S (wildComponentIdele 𝔰 z) = wildComponentIdele 𝔰 z := Units.ext <| ArtinSoluble.Z.K.Ad.ev_ext fun u => by
  rw [ev_part]; exact ite_eq_left_iff.2 fun n => (ev_idl_eq_one_of_not_mem_wild 𝔰 z fun m => n (le m)).symm

theorem wildComponentIdele_smul_mk : (wildComponentIdele 𝔰 z).val • mk 𝔰 y g = mk 𝔰 y fun v => GeneralLinearGroup.scalar (Fin N) (z v) * g v :=
  mat_eq 𝔰 (fun u n => by rw [Matrix.map_smul' _ _ _ (map_mul _), ev_idl_eq_one_of_not_mem_wild 𝔰 z n, one_smul, ev_mk 𝔰 _ n, ev_mk 𝔰 _ n]) fun v => by
    rw [Matrix.map_smul' _ _ _ (map_mul _), proj_wildComponentIdele, π_mk, π_mk]; exact Algebra.smul_def (z v).val (g v).val

theorem smul_not {v} (n : ¬ IsUnit (y.map (𝔰.X.π v))) (a : Af K) : ¬ IsUnit ((a • y).map (𝔰.X.π v)) := by
  rw [isUnit_π, not_not] at n ⊢
  rw [det_smul, map_mul, n, mul_zero]

variable {𝔰} in
theorem lev_of (h : 𝔰.IsModulus S) : IsLev p S := ⟨h.1, fun _ m => h.2.1 (MayerVietoris₅.wild_mul.ge (.inl m))⟩

variable {𝔰} in
theorem le_dom (h : 𝔰.IsModulus S) : invOn N S ⊆ dom p 𝔰.j K N := fun _ m =>
  ⟨fun v i => m v (h.2.1 i), (Set.exists_of_ssubset h.2).imp fun v i => ⟨i.2, m v i.1⟩⟩

theorem cl_mk (lev : IsLev p S) (m : sl p y ∈ invOn N S) (x) : cl S x (mk 𝔰 y g) = cl S x (sl p y) / wildComponentIdele 𝔰 fun v => (g v).det := by
  have : (up 𝔰 g).det = wildComponentIdele 𝔰 fun v => (g v).det := Units.ext <| ad_ext 𝔰
    (fun u n => by rw [ev_idl_eq_one_of_not_mem_wild 𝔰 _ n, GeneralLinearGroup.val_det_apply, hom_det, ev_up 𝔰 g n, det_one])
    fun v => by rw [GeneralLinearGroup.val_det_apply, hom_det, π_up, proj_wildComponentIdele]; rfl
  simpa only [Units.val_one, mul_one, map_one, this, part_wildComponentIdele 𝔰 _ lev.2, mk] using cl_translate lev.1 m x (up 𝔰 g) 1

theorem tame_cl_mk (lev : IsLev p S) (m : sl p y ∈ invOn N S) (x) : part (wild p K)ᶜ (cl S x (mk 𝔰 y g)) = cl S x (sl p y) := by
  rw [cl_mk 𝔰 g lev m, map_div, ← part_wildComponentIdele 𝔰 _ subset_rfl, part_part, Set.compl_inter_self, part_empty, div_one, cl, map_div, part_part,
    Set.inter_eq_right.2 (Set.compl_subset_compl.2 lev.2), div_right_inj]
  refine Units.ext (ArtinSoluble.Z.K.Ad.ev_ext fun u => ?_)
  rw [ev_part]
  split_ifs with n
  · rfl
  unfold detOn
  split_ifs
  · rw [IsUnit.unit_spec, map_add, map_mul, map_sub, hom_det, ev_sl, if_pos (not_not.1 n)]; simp
  · simp

include 𝔰 in
theorem eps_tame : IsLocallyConstant fun x : (Af K)ˣ => eps p .univ ℤ_[p] (part (wild p K)ᶜ x) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  have := 𝔰.X.totallyComplex
  filter_upwards [(EpsilonCharacter.isLocallyConstant_absv.comp_continuous (continuous_part (wild p K)ᶜ)).eventually_eq x] with y e
  have t (x : (Af K)ˣ) := EpsilonCharacter.nm_eq_one_of_part_wild_eq_one (p := p) (x := part (wild p K)ᶜ x) (by rw [part_part, Set.inter_compl_self, part_empty])
  refine Units.ext (PadicInt.ext ?_)
  simp only [comp_def] at e
  rw [EpsilonCharacter.eps_eq, EpsilonCharacter.eps_eq, part_univ, part_univ, t, t, e]

theorem eps_inc (v) (u : (𝒦 v)ˣ) (h : ‖u.val‖ = 1) : ((eps p .univ ℤ_[p] (𝔰.X.inc v u)).val : ℚ_[p]) = Algebra.norm ℚ_[p] u.val := by
  have := 𝔰.X.totallyComplex
  have nm : ∀ x, ∏ v, Algebra.norm ℚ_[p] (𝔰.X.π v x) = EpsilonCharacter.nm p x := by
    refine EpsilonCharacter.eq_adelicPadicNorm (continuous_finsetProd _ fun v _ => ?_) fun a => (algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_
    · simp only [Algebra.norm_eq_matrix_det (Module.finBasis ℚ_[p] (𝒦 v))]
      exact ((Algebra.leftMulMatrix (Module.finBasis ℚ_[p] (𝒦 v))).toLinearMap.continuous_of_finiteDimensional.comp (𝔰.X.cont v)).matrix_det
    have e {K : Type} [Field K] [NumberField K] (a : K) : ((Algebra.norm ℚ a : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ a :=
      (Algebra.norm_eq_prod_embeddings ℚ ℂ a).trans (Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl).symm
    rw [map_ratCast, ← map_ratCast Q.j, e, map_prod, map_prod, ← 𝔰.X.emb.prod_comp, Fintype.prod_sigma]
    exact Finset.prod_congr rfl fun v _ => by simp only [Algebra.norm_eq_prod_embeddings, 𝔰.X.j_emb]
  have one : EpsilonCharacter.ideleAbsoluteValue (𝔰.X.inc v u) = 1 := by
    have := FiniteDimensional.proper ℚ_[p] (𝒦 v)
    have c : IsCompact (Units.val ⁻¹' Metric.sphere (0 : 𝒦 v) 1) :=
      Units.isEmbedding_val₀.isCompact_preimage' (isCompact_sphere _ _) fun x m => ⟨.mk0 x (Metric.ne_of_mem_sphere m one_ne_zero), rfl⟩
    have := isCompact_iff_compactSpace.1 c
    have f := (EpsilonCharacter.isLocallyConstant_absv.comp_continuous ((𝔰.X.inc v).continuous.comp
      (continuous_subtype_val (p := (· ∈ Units.val ⁻¹' Metric.sphere (0 : 𝒦 v) 1))))).range_finite
    refine IsOfFinOrder.eq_one ((Rat.cast_nonneg (K := ℝ)).1 (by rw [EpsilonCharacter.cast_absv_real_eq_finprod_norm]; exact finprod_nonneg fun _ => norm_nonneg _))
      ((Units.coeHom ℚ).isOfFinOrder (x := EpsilonCharacter.ideleAbsoluteValue.toHomUnits (𝔰.X.inc v u)) (finite_powers.1 ((f.preimage Units.val_injective.injOn).subset ?_)))
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨u ^ n, by rw [Set.mem_preimage, mem_sphere_zero_iff_norm, Units.val_pow_eq_pow_val, norm_pow, h, one_pow]⟩, by simp⟩
  have e : wildComponentIdele 𝔰 (Pi.mulSingle v u) = 𝔰.X.inc v u := by rw [wildComponentIdele, Fintype.prod_eq_single v] <;> simp +contextual
  rw [EpsilonCharacter.eps_eq, part_univ, one, ← nm, ← e, Fintype.prod_eq_single v] <;> simp +contextual [proj_wildComponentIdele]

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
