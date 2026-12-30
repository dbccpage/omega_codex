import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.RadicalTrace
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.CentralAverage
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SupportLifting
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AbsoluteClass.Basic
noncomputable section
open scoped Classical
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K (prism prism_mem cob_map)
variable {K A k Z : Type} {p j a b n : ℕ} [Fact p.Prime] [Fact j.Prime] [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] (X : Side p K) [Field k] [Algebra k K]
  {S : Set (Pl K)} {χ : Kˣ →* A} {tr : List (Rad K a b × GA K a × GA K b) → Set (Rad K a b) → A} {c₁ : List (MatrixSiteVertex k K a) → Set (Mat K a a) → A}
  {c₂ : List (MatrixSiteVertex k K b) → Set (Mat K b b) → A}

def parabolicVertex (v : Kx (a + b) (a + b) K) : Kx (a + b) (a + b) K := ⟨toParabolicPair v.g, v.fl, v.3⟩
theorem parabolicVertex_act {γ} (h : γ ∈ PP K a b) (v) : parabolicVertex (Tr.movePairVertex γ v) = Tr.movePairVertex γ (parabolicVertex v) := Vx.ext (toPP_mul_eq_mul_toPP h) rfl

theorem exact_parabolicVertex {c} (h : (zetaSite (a + b) X S χ).IsCocycle n c) : (parSite a b X S χ).IsExact fun s U => c (s.map parabolicVertex) U - c s U := by
  have ap (s U) : prism id parabolicVertex c s U = prism id parabolicVertex (c · U) s := ArtinSoluble.Z.K.map_prism (Pi.evalAddMonoidHom _ U) ..
  have z {f : List (Kx (a + b) (a + b) K) → A} {s} := prism_mem (c := f) (S := (⊥ : AddSubgroup A)) (f := id) (g := parabolicVertex) (s := s)
  refine ⟨prism id parabolicVertex c, ⟨rfl, fun s _ => prism_mem (S := Kron.dists A _) fun t _ _ => h.dist t trivial, fun s U _ t d => (ap ..).trans (z fun u e _ => ?_), ?_⟩, fun s U _ t => ?_⟩
  · refine h.supp u U trivial t (Set.disjoint_left.2 fun y a m => d.notMem_of_mem_left a fun F sh => m F fun v hv => ?_)
    obtain ⟨x, m, e | e⟩ := e v hv <;> rw [e] <;> exact sh x m
  · rintro _ ⟨γ, m, rfl⟩ s U _ t
    rw [ap, ap]
    refine (congrArg _ (Ab.prism_nat (f' := id) (g' := parabolicVertex) (Tr.movePairVertex γ) (Tr.movePairVertex γ) _ fun v _ => ⟨rfl, parabolicVertex_act m v⟩)).trans ?_
    exact (ArtinSoluble.Z.K.map_prism (AddMonoidHom.mulLeft (_ : A)) ..).trans (congrArg (prism _ _ · s) (funext fun u => h.sym _ ⟨γ, rfl⟩ u U trivial t))
  · simp only [ap]
    rw [ArtinSoluble.Z.K.cob_prism, AddSubgroup.mem_bot.1 (z fun u _ _ => h.closed u U trivial t), List.map_id, sub_zero]

variable (tr c₁ c₂) in
def model (m : Set Z → A) (ι : Z → (Af K)ˣ × (Af K)ˣ) : List (MatrixSiteVertex k K (a + b)) → Set (Mat K (a + b) (a + b)) → A :=
  cupIntegral (2 * (deg K * a * b)) leviVertexPair (fun s => avg m ι 1 (cupIntegral (dimX K b) Prod.fst c₁ (KernelFaces.slices c₂) s)) fun s => radicalTraceFamily X tr (s.map Prod.fst)

variable (K a b) in
def faceSgn : ℤˣ := sgn (Equiv.sumComm (Fin (dimX K a) ⊕ Fin (dimX K b)) (Dir K a b)) * sgn (Equiv.refl (Fin (dimX K a) ⊕ Fin (dimX K b)))

theorem cycle_sub {L : Type} [Fintype L] (c c' : List (MatrixSiteVertex k K (a + b)) → A) (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : cycle (fun s => c s - c' s) n e = cycle c n e - cycle c' n e := by
  simp only [cycle, cube, Kron.kuhn_sub]

variable (nil : IsNilpotent (p : A))
include nil

theorem exact_nat (lt : wild (p * j) K ⊂ S) {c} (h : (faceSite p j k a b χ).IsExact c) :
    (parSite a b X S χ).IsExact fun s U => integ (c (s.map (filteredMapsVertex k ∘ parabolicVertex))) (toKerIntegrand A X U) := by
  have I : IsFam (parSite a b X S χ) (faceSite p j k a b χ) (filteredMapsVertex k ∘ parabolicVertex) fun _ => toKerIntegrand A X := by
    refine ⟨fun sh le => ⟨fun v m => sh v (le m), List.forall_mem_map.2 fun v m => ⟨mem_parabolicPair_iff.1 (toPP_mem_PP _), _, _, splits_iff.1 (splits_toMV_leviKx (sh v (le m)))⟩⟩,
      (isFam_nat (k := k) (χ := χ) X nil lt).ker, fun s _ _ t le _ _ U _ d y m h => ?_, ?_⟩
    · exact dif_neg fun e => d.notMem_of_mem_left e.2 fun F sh => stable_nat X m h (List.forall_mem_map.2 fun v hv => nilrad_subset_toMV_subset_parab (sh v (le hv)))
    rintro _ ⟨γ, m, rfl⟩
    exact ⟨_, ⟨γ, mem_parabolicPair_iff.1 m, rfl⟩, (moveHomeo _ γ).surjective, (Group.isUnit _).map χ, _, ori_mul_mul_rho_inv_pow_cancel X γ _, fun s _ =>
      ⟨fun v _ => (congrArg (filteredMapsVertex k) (parabolicVertex_act m v)).trans (toMV_movePairVertex_eq_act ..), fun U y t => toKerIntegrand_move X (t.3.trans (invOn_le lt)) γ y⟩⟩
  obtain ⟨h, k, e⟩ := h
  refine ⟨_, I.cochain (g := 0) k, fun s U o t => ?_⟩
  simp only [cupIntegral, cup, Nat.sub_zero, List.take_length]
  rw [← Lc.integ_cob (fun _ le => k.dist _ (I.face o le).2) ((I.ker s).sch U t)]
  exact Lc.integ_congr ((I.ker s).sch U t) fun W w _ => (e _ W (I.face o fun _ => id).2 w).trans (cob_map ..)

theorem IsTr.isFam (h : IsTr p tr) :
    IsFam (faceSite p j k a b χ) (both (site p j k a χ (wild p K)) (site p j k b χ (wild p K))) leviVertexPair fun s => radicalTraceFamily X tr (s.map Prod.fst) := by
  have sp {s} (o : (faceSite p j k a b χ).allowed s) (v) (m : v ∈ s) : Splits v.2 (leviVertexPair v).1.2 (leviVertexPair v).2.2 := by
    obtain ⟨U, U', e⟩ := (o v m).2
    rw [← splits_iff] at e; rwa [e.levi]
  refine ⟨fun o le => ⟨fun v m => o v (le m), trivial⟩, fun s => h.isKer_fam X nil _, fun s o ne t le _ _ U te d l m e => h.fam_zero X nil te (fun w => ?_) _, ?_⟩
  · have le := List.map_subset leviVertexPair le
    exact d.notMem_of_mem_right (tri_supp ne (sp o) m (isFull_site.supp (List.map_subset _ le) e.1) (isFull_site.supp (List.map_subset _ le) e.2))
  rintro _ ⟨γ, m, rfl⟩
  rw [← mem_parabolicPair_iff] at m
  refine ⟨_, ⟨_, ⟨lv₁ γ, rfl⟩, _, ⟨lv₂ γ, rfl⟩, rfl⟩, (moveHomeo _ _).surjective.prodMap (moveHomeo _ _).surjective, ((Group.isUnit _).map χ).mul ((Group.isUnit _).map χ), 1, ?_,
    fun s o => ⟨fun v e => (sp o v e).act m (mem_parabolicPair_iff.2 (o v e).1), fun U l t => ?_⟩⟩
  · simp only [symOf, ← map_mul, det_parts m.1, det_parts m.2, lv₁, lv₂, mul_div_mul_comm, mul_one]
  · rw [one_mul, ← h.fam_move X nil t m (List.forall_mem_map.2 fun v e => mem_parabolicPair_iff.2 (o v e).1), List.map_map, List.map_map]; rfl

variable [NeZero a] [NeZero b] (h₁ : (site p j k a χ (wild p K)).IsCocycle (dimX K a) c₁) (h₂ : (site p j k b χ (wild p K)).IsCocycle (dimX K b) c₂) (ne : ¬ p ∣ j)
include h₁ h₂ ne

theorem IsTr.cycle_model (h : IsTr p tr) [TopologicalSpace Z] [CompactSpace Z] {m : Set Z → A} {ι : Z → (Af K)ˣ × (Af K)ˣ} (c : Continuous ι) (hm : IsDist .univ m)
    (w : ∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) {Y}
    (f : Fits p j k (e₁.prod e₂) Y) : ∀ᶠ n in big p, cycle (model X tr c₁ c₂ m ι · Y) n (e₁.prod e₂) =
      (faceSgn K a b : ℤ) * integ m fun z => integ (apt c₁ e₁) fun x => integ (apt c₂ e₂) fun y => fullTerm p A n Y (sc (ι z) (x, y)) := by
  have := X.totallyComplex
  filter_upwards [h.fam_torus X nil f.test f.inv] with n hn
  have sp (T) : Splits (above k (e₁.prod e₂ '' T)) (.span k (e₁ '' {d | .inl d ∈ T})) (.span k (e₂ '' {d | .inr d ∈ T})) := splits_iff.2 <| by
    ext; simp only [mem_above, Submodule.span_eq, Submodule.mem_prod, Module.Basis.mem_span_image, Set.subset_def, Sum.forall]; simp
  let v (T : Set (Fin (dimX K a))) (T' : Set (Fin (dimX K b))) : MatrixSiteVertex k K a × MatrixSiteVertex k K b := ((1, .span k (e₁ '' T)), (1, .span k (e₂ '' T')))
  have lv (x T) : leviVertexPair ((1, Op.rad x), above k (e₁.prod e₂ '' T)) = v {d | .inl d ∈ T} {d | .inr d ∈ T} := by
    rw [Splits.levi (sp T)]; simp only [lv₁, lv₂, parts_rad, parts_one]; rfl
  have zero (i s) (l : LeviMatrix₄ K a b) (k₁ : Has p j (.span k (e₁ '' {d | .inl d ≠ i})) l.1) (k₂ : Has p j (.span k (e₂ '' {d | Sum.inr d ≠ i})) l.2) : radicalTraceFamily X tr s Y l = 0 := by
    have ex (N : ℕ) [NeZero N] : Fin (dimX K N) := ⟨0, by have := NeZero.pos N; unfold dimX; positivity⟩
    have : Nontrivial (Fin (dimX K a) ⊕ Fin (dimX K b)) := ⟨.inl (ex a), .inr (ex b), nofun⟩
    exact h.fam_zero X nil f.test (fun w m => (f.good _ ⟨{i}ᶜ, by simp, by simp, rfl⟩ _ m).1 (near_tri k₁ k₂ fun x a y b w => ((sp _).mem ..).2 ⟨a, b⟩)) s
  have has {N V} {π : V → MatrixSiteVertex k K N} {s y U} (m : y ∈ supp p j (wild p K) (List.map π s)) (le : ∀ x ∈ s, (π x).2 ≤ U) : Has p j U y :=
    near_mono m.1 fun _ m => sup_map_le m le
  have P := cocycle_both isFull_site isFull_site h₁ h₂
  have sch (s) := (h.isKer_fam X nil s).sch Y f.test
  have big := cube_cupIntegral (π := leviVertexPair) (T := fun s => radicalTraceFamily X tr (s.map Prod.fst)) (U := Y) (Equiv.sumComm _ (Dir K a b)) card_dir (fun _ => trivial) (cocycle_avg c hm ne w P).1
    (fun _ => sch _) (fun T I => ((1, Op.rad (∑ d with d ∈ I, n • dir d)), above k (e₁.prod e₂ '' T))) fun i s t e l m => by
      refine zero i _ l (has m.1 (List.forall_mem_map.2 fun x m => ?_)) (has m.2 (List.forall_mem_map.2 fun x m => ?_)) <;> obtain ⟨T, I, n, rfl⟩ := e x m <;> rw [lv] <;>
        exact Submodule.span_mono (Set.image_mono fun d (m : _ ∈ T) => ne_of_mem_of_not_mem m n)
  refine big.trans ?_
  have F := isSch_cube sch fun I : Set (Dir K a b) => (1, Op.rad (∑ d with d ∈ I, n • dir d))
  conv_lhs => enter [2, 2, l]; rw [cube_map Prod.fst (radicalTraceFamily X tr · Y l)]
  simp only [hn, lv] at F ⊢
  rw [faceSgn, Units.val_mul, Int.cast_mul, mul_assoc]
  let u : Aˣ := Units.map (Int.castRingHom A) (sgn (Equiv.refl (Fin (dimX K a) ⊕ Fin (dimX K b))))
  refine congrArg _ (.trans ?_ (integ_unit u ..))
  rw [← integ_avg c hm (d := fun _ => u.val) (μ := apt c₁ e₁) (ν := apt c₂ e₂) (.const _) (isDist_cube (h₁.dist · trivial) _) (isDist_cube (h₂.dist · trivial) _) F]
  refine Lc.integ_congr F fun U t le => (cube_apply ..).trans <| (cube_integ hm (fun s => (isKer_avg c .one (P.dist s trivial)).sch U t) _).trans (congrArg _ (funext fun z => ?_))
  simp only [Pi.one_apply, one_mul]
  refine (cube_cupIntegral (π := Prod.fst) (.refl _) (Fintype.card_fin _) (fun _ => trivial) h₁.1
    (fun s => ((isFam_slices (S := site p j k a χ (wild p K)) isFull_site isFull_site h₂.1).ker s).sch _ (sc_test t (ι z))) v fun i s r e x m => ?_).trans ?_
  · refine (congrArg (c₂ _) (Set.eq_empty_of_forall_notMem (s := {y | sc (ι z) (x, y) ∈ U}) fun y k => le k ?_)).trans (h₂.dist _ trivial).empty
    refine (hn _).symm.trans (Kron.kuhn_eq_zero fun s _ _ => zero (.inl i) s _ ((has_smul (w z).1).2 (has m fun x m => ?_)) (near_mono near_univ (by simp)))
    obtain ⟨T, T', n, rfl⟩ := e x m
    exact Submodule.span_mono (Set.image_mono fun d m => Sum.inl_injective.ne (ne_of_mem_of_not_mem m n))
  · exact congrArg _ (congrArg _ (funext fun x => (cube_map Prod.snd (c₂ · _) _).trans (cube_apply ..).symm))

theorem isFace_of_onCycles [NumberField k] (hk : Module.finrank ℚ k = 2) (lt : wild (p * j) K ⊂ S) {c} (h : (site p j k (a + b) χ (wild p K)).IsCocycle (dimX K (a + b)) c)
    {κ : _ → A} (cen : IsCen p κ) (cy : OnCycles p j (fun U => (faceSgn K a b : ℤ) * κ U) c c₁ c₂) : IsFace X S χ κ (toKer X c) (toKer X c₁) (toKer X c₂) := by
  have := X.totallyComplex
  obtain ⟨tr, T⟩ := exists_tr a b X nil
  refine ⟨cen, _, T.isRadTrace X, ?_⟩
  obtain ⟨Z, _, _, _, ι, m, cι, w, hm, rfl⟩ := cen
  have L := cocycle_avg cι hm ne w (cocycle_both isFull_site isFull_site h₁ h₂)
  have R : (faceSite p j k a b χ).IsCocycle (dimX K (a + b)) (model X tr c₁ c₂ m ι) := by
    rw [show dimX K (a + b) = dimX K a + dimX K b + 2 * (deg K * a * b) by unfold dimX deg; ring]
    refine (T.isFam X nil).cocycle (fun s U l _ t => (cob_map Prod.fst (radicalTraceFamily X tr · U l) s).symm.trans ?_) L
    exact (ArtinSoluble.Z.K.cob_mul _).trans (mul_eq_zero_of_right _ (T.closedP X _ _ (slice_test (isClosedEmbedding_blockMat X) ((isInv_dom X).test t) _)))
  have C : (faceSite p j k a b χ).IsCocycle (dimX K (a + b)) c := ⟨⟨h.nil, fun s _ => h.dist s trivial, fun s U _ => h.supp s U trivial,
    fun g m s U _ => h.sym g (Set.image_subset_range _ _ m) s U trivial⟩, h.deg, fun s U _ => h.closed s U trivial⟩
  have E := face_unique hk Fact.out ne nil (cocycle_sub C R) fun e₁ e₂ Y f => by
    filter_upwards [cy e₁ e₂ Y f, T.cycle_model X nil h₁ h₂ ne cι hm w e₁ e₂ f] with n x y
    simp only [Pi.sub_apply]
    rw [cycle_sub, x, y, sub_eq_zero]
    have k (u : ℤˣ) (f : Z → A) : integ (fun U => (u : ℤ) * m U) f = (u : ℤ) * integ m f := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp [integ, finsum_neg_distrib]
    rw [← k]; rfl
  refine exact_sub (exact_nat X nil lt E) (exact_parabolicVertex X (toKer_cocycle X nil lt h)) fun s U o t => ?_
  replace t := t.mono (invOn_le lt)
  have sch := (isKer_nat X nil).sch U t
  have d (s) : IsDist (dom p j K _) (model X tr c₁ c₂ m ι s) := (T.isKer_fam X nil _).bind (L.dist _ trivial)
  have e (s) : integ ((c - model X tr c₁ c₂ m ι) s) (toKerIntegrand A X U) = _ := Lc.integ_sub_left (h.dist s trivial).empty (d s).empty sch
  rw [e, show toKer X c (s.map parabolicVertex) U = integ (c (s.map (filteredMapsVertex k ∘ parabolicVertex))) (toKerIntegrand A X U) by rw [← List.map_map]; rfl, sub_sub_sub_cancel_left]
  refine congrArg (_ - ·) (.trans ?_ ((T.isKer_fam X nil _).integ (L.dist _ trivial) sch).symm)
  simp only [T.fam_nat X nil t, List.length_map, ← List.map_take, ← List.map_drop]
  rw [inflKer, cup]
  have le := s.take_subset (s.length - 2 * (deg K * a * b))
  generalize s.take _ = u at le; generalize s.drop _ = r
  rw [show (u.map (filteredMapsVertex k ∘ parabolicVertex)).map leviVertexPair = (u.map faceLeviKernelPair).map (Prod.map (filteredMapsVertex k) (filteredMapsVertex k)) by
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun v m => Splits.levi (v := filteredMapsVertex k (parabolicVertex v)) (splits_toMV_leviKx (o v (le m)))]
  generalize u.map faceLeviKernelPair = u
  refine (avg_nat cι hm X nil (h₁.dist (((u.take (u.length - dimX K b)).map Prod.fst).map (filteredMapsVertex k)) trivial)
    (h₂.dist (((u.drop (u.length - (dimX K b + 1))).map Prod.snd).map (filteredMapsVertex k)) trivial) ((T.isKer_along X ((r.map Vx.g).map toParabolicPair)).sch U t)).trans ?_
  unfold cupIntegral cup KernelFaces.slices
  simp only [List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl

end ArtinAllFields.EF.Op.KernelFaces
