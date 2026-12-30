import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Basic
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Flags
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.AffineGroup
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Chains.Fibration
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift.Tr
open Matrix Ch ArtinAllFields.Cx
open Lc Blk ThetaLiftFlags Function Topology
open EndMap (lq em radKer)
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  {W I J : Type} [AddCommGroup W] [Module R W] {b : Bool} {tr : List (GeneralLinearOver K (n + 1)) → Set (Fin n → Af K) → R} {𝒮 : Submodule R W}
  {V : Subgroup (LeviBlockGroup n (Af K))}

theorem mem_tests_sch_iff {Y Q : Type} [Group Y] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q] [T2Space Q] {V : Subgroup Y} {k : Y × Q → W} :
    k ∈ schwartzTensor Q (schwartzOnQuotient V 𝒮) ↔ IsSch .univ k ∧ (∀ z, k z ∈ 𝒮) ∧ ∀ w, ∀ u ∈ V, ∀ y, k (y * u, w) = k (y, w) := by
  refine ⟨fun m => ⟨?_, fun z => ((mem_schwartzTensor.1 m).2 z.2).2.1 z.1, fun w => ((mem_schwartzTensor.1 m).2 w).2.2⟩, fun ⟨a, m, e⟩ => ?_⟩
  · refine Submodule.span_induction ?_ .zero (fun _ _ _ _ => .add) (fun r _ _ a => a.const_smul r) m
    rintro _ ⟨f, a, U, t, rfl⟩
    refine ⟨?_, .intro (IsCompact.prod a.1.compact t.compact) fun z n => ite_eq_right_iff.2 fun u => image_eq_zero_of_notMem_tsupport (n ⟨·, u⟩), by simp⟩
    simpa using ((IsSch.ite t (1 : ℤ)).smooth.comp_continuous continuous_snd).comp₂ (a.1.smooth.comp_continuous continuous_fst) (· • ·)
  have c := IsCompact.image a.compact continuous_fst
  have z (w : Q) (y) (n : y ∉ Prod.fst '' tsupport k) : k (y, w) = 0 := image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, rfl⟩
  refine mem_schwartzTensor.2 ⟨⟨(IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_, .intro (IsCompact.image a.compact continuous_snd) fun w n =>
    funext fun y => image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, rfl⟩, by simp⟩,
    fun w => ⟨⟨a.smooth.comp_continuous (.prodMk_left w), .intro c (z w), by simp⟩, fun _ => m _, e w⟩⟩
  filter_upwards [c.eventually_forall_of_forall_eventually (x₀ := w) (P := fun w' y => k (y, w') = k (y, w)) fun y _ =>
    (((a.smooth.comp_continuous continuous_swap).eventually_eq (w, y)).and
      ((a.smooth.comp_continuous (f := fun x : Q × Y => (x.2, w)) (by fun_prop)).eventually_eq (w, y))).mono fun _ e => e.1.trans e.2.symm] with w' e
  exact funext fun y => by_cases (e y) fun n => (z _ _ n).trans (z _ _ n).symm

variable (n K) in
abbrev AdelicParabolicPoint : Type := LeviBlockGroup n (Af K) × (Fin n → Af K)

variable (X b) in
abbrev cl (z : AdelicParabolicPoint n K) : GA K (n + 1) := X.cell b z.2 z.1

theorem nat_cl (z : AdelicParabolicPoint n K) : X.nat (cl X b z) = rad b z.2 * levi (X.nat z.1.1, X.nat z.1.2) := by rw [cl, Side.cell, map_mul, X.nat_nat, nat_levi]

theorem continuous_cl : Continuous (cl (n := n) X b) := by unfold cl Side.cell; fun_prop

theorem cl_mul (m u : LeviBlockGroup n (Af K)) (w) : cl X b (m * u, w) = cl X b (m, w) * levi u := by simp only [cl, Side.cell, map_mul, mul_assoc]

theorem levi_mem {u} (m : u ∈ (lev n X S O).V) : levi u ∈ (big n X S O).V := by
  obtain ⟨a, t⟩ := u
  obtain ⟨⟨a, k, rfl⟩, m⟩ := m
  convert! Subgroup.mul_mem_sup (S := O.map (levi.comp (.inr _ _))) (T := congruenceAwayFromPlaces p (n + 1) S) ⟨t, m, rfl⟩ ⟨_, EndMap.levi_mem (m := (a, 1)) k (one_mem _), rfl⟩ using 1
  simp [part_levi, ← map_mul]

variable (b) in
theorem cl_mem {φ} (m : φ ∈ schwartzOnQuotient (big n X S O).V 𝒮) : (fun z => φ (cl X b z)) ∈ schwartzTensor _ (schwartzOnQuotient (lev n X S O).V 𝒮) := by
  obtain ⟨C₁, C₂, c₁, c₂, k⟩ := par_proper b (IsCompact.image m.1.compact (continuous_nat X))
  refine mem_tests_sch_iff.2 ⟨⟨m.1.smooth.comp_continuous continuous_cl, .of_support_subset_isCompact
    ((c₂.image ((continuous_nat X).prodMap (continuous_nat X))).prod c₁) fun z n => ?_, by simp⟩, fun _ => m.2.1 _, fun w u k y => by rw [cl_mul, m.2.2 _ (levi_mem k)]⟩
  have := k _ _ ⟨cl X b z, subset_tsupport φ n, nat_cl z⟩
  exact ⟨⟨_, this.2, by simp [X.nat_nat]⟩, this.1⟩

def af (γ : par (endSub n K b)) (w : Fin n → Af K) : Fin n → Af K := (split b (rat γ.1 * rad b w)).1

theorem af_one_apply (w) : af (1 : par (endSub n K b)) w = w := by simp [af]

theorem af_mul_apply₂ (γ δ : par (endSub n K b)) (w) : af (γ * δ) w = af γ (af δ w) := by
  have k (γ : par (endSub n K b)) (w : Fin n → Af K) : ∃ m, rat γ.1 * rad b w = rad b (af γ w) * levi m := by
    obtain ⟨u, m, e⟩ := (mem_par_end b).1 γ.2
    rw [af, e, map_mul, rat_rad, rat_levi, mul_assoc, levi_rad, ← mul_assoc, ← rad_add, split_eq]; exact ⟨_, rfl⟩
  obtain ⟨m, e⟩ := k δ w
  obtain ⟨m', e'⟩ := k γ (af δ w)
  rw [af, Subgroup.coe_mul, map_mul, mul_assoc, e, ← mul_assoc, e', mul_assoc, ← map_mul, split_eq]

theorem continuous_parabolicMap (γ : par (endSub n K b)) : Continuous (af γ) := by
  obtain ⟨u, m, e⟩ := (mem_par_end b).1 γ.2
  unfold af; simp only [e, split_rat]; fun_prop

def afH (γ : par (endSub n K b)) : (Fin n → Af K) ≃ₜ (Fin n → Af K) :=
  ⟨⟨af γ, af γ⁻¹, fun _ => by simp [← af_mul_apply₂, af_one_apply], fun _ => by simp [← af_mul_apply₂, af_one_apply]⟩, continuous_parabolicMap _, continuous_parabolicMap _⟩

variable (X b) in
def mvP : par (endSub n K b) →* Equiv.Perm (AdelicParabolicPoint n K) := .mk' (fun γ => ((Homeomorph.mulLeft (em X (lq n K b γ))).prodCongr (afH γ)).toEquiv)
  fun γ δ => Equiv.ext fun z => Prod.ext (by simp [mul_assoc]) (af_mul_apply₂ γ δ z.2)

theorem mvP_apply (γ) (z : AdelicParabolicPoint n K) : mvP X b γ z = (em X (lq n K b γ) * z.1, af γ z.2) := rfl

theorem cl_mvP (γ) (z : AdelicParabolicPoint n K) : cl X b (mvP X b γ z) = X.emb γ.1 * cl X b z := (EndMap.emb_cell ..).symm

variable (R V) in
abbrev ParabolicTestSpace : Submodule R (AdelicParabolicPoint n K → R) := schwartzTensor _ (schwartzOnQuotient V ⊤)

theorem stable (γ) (h) (m : h ∈ ParabolicTestSpace R V) : permutationRep R (mvP X b) γ h ∈ ParabolicTestSpace R V := by
  obtain ⟨a, -, e⟩ := mem_tests_sch_iff.1 m
  exact mem_tests_sch_iff.2 ⟨a.precomp ((Homeomorph.mulLeft (em X (lq n K b γ))).prodCongr (afH γ)).symm.isClosedEmbedding, by simp,
    fun w u k y => by simp only [prep_apply_eq_mv_inv, mvP_apply, ← mul_assoc, e _ u k]⟩

def shift (γ : (lq n K b).ker) : Fin n → Af K := algebraMap K _ ∘ ((radKer b).symm γ).toAdd

theorem af_eq_shift_add_of_mem_ker (γ : (lq n K b).ker) (w) : af γ.1 w = shift γ + w := by
  obtain ⟨u, rfl⟩ := (radKer b).surjective γ
  show (split b (rat (rad b u.toAdd) * _)).1 = _
  simp [rat_rad, ← rad_add, shift]

theorem mvP_of_mem_ker (γ : (lq n K b).ker) (z) : mvP X b γ.1 z = (z.1, shift γ + z.2) := by rw [mvP_apply, af_eq_shift_add_of_mem_ker, γ.2, map_one, one_mul]

theorem isDense : IsDense p (shift (n := n) (K := K) (b := b)) :=
  ⟨(EndMap.isDense ∅ b).div, fun _ _ => funext fun _ => by simp [shift], Dense.mono (by rintro _ ⟨w, rfl⟩; exact ⟨radKer b (.ofAdd w), by simp [shift]; rfl⟩)
    (DenseRange.piMap fun _ => ArtinSoluble.Z.K.Ad.denseRange_algebraMap)⟩

theorem adic (X : Side p K) (n : ℕ) : ∃ e : (Fin n → Af K) →+ Fin (2 * (deg K * n)) → ℚ_[p], IsAdic p e := by
  have f {T : Set (Pl K)} (e : ∑ᶠ v ∈ T, locDeg p v = deg K) : (T ∩ support (locDeg p)).Finite :=
    by_contra fun k => Fintype.card_ne_zero (e.symm.trans (finsum_mem_eq_zero_of_infinite k))
  obtain ⟨a, c⟩ := X.sum_locDeg
  obtain ⟨e, h, -⟩ := exists_adic (p := p) (g := 2 * (deg K * n)) (fun _ : Fin n => X.P ∪ X.Pᶜ) ⊤ (by simp [idem_univ])
    (by rw [finsum_mem_union' disjoint_compl_right (f a) (f c), a, c]; simp; ring)
  have t := (Submodule.topContEquiv (R := Af K) (M := Fin n → Af K)).symm
  have := h.group; have := h.countable
  refine ⟨e.comp t, .nonarchimedean_of_emb t.symm.toAddMonoidHom t.symm.toHomeomorph.isOpenEmbedding, inferInstance, inferInstance,
    t.toHomeomorph.secondCountableTopology, ?_, h.quot.comp t.toHomeomorph.isOpenQuotientMap, fun L x z => ?_⟩
  · simpa [comp_def, -nsmul_eq_mul] using t.symm.toHomeomorph.isHomeomorph.comp (h.homeo.comp t.toHomeomorph.isHomeomorph)
  · simpa [-nsmul_eq_mul] using h.tame (L.comap t.symm.toAddMonoidHom t.symm.continuous) (t x) z

section
variable {G Γ₁ Γ₂ Γ₃ I₁ I₂ I₃ A₁ A₂ A₃ : Type} [Group G] [Group Γ₁] [Group Γ₂] [Group Γ₃] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup A₃] [Module R A₃] {Φ : Sys R G I W} {Φ₁ : Sys R Γ₁ I₁ A₁} {Φ₂ : Sys R Γ₂ I₂ A₂} {Φ₃ : Sys R Γ₃ I₃ A₃}

theorem cap_map {q₁ q₂ q₃ q₄ g π π' c c' σ σ' f f'} (h : Φ.IsCocycle Φ₁ q₁ π g c) (h' : Φ₂.IsCocycle Φ₃ q₂ π' g c') (m : Φ.IsMap Φ₂ q₃ σ f)
    (m' : Φ₁.IsMap Φ₃ q₄ σ' f') (v : Φ.Valid) (v₁ : Φ₁.Valid) (v₂ : Φ₂.Valid) (v₃ : Φ₃.Valid) (e : ∀ i, σ' (π i) = π' (σ i))
    (k : ∀ s, ∀ a ∈ Φ.sub s, ∀ t, f' (c t a) = c' (t.map σ) (f a)) : ∀ x, Φ₁.map Φ₃ σ' f' (Φ.cap Φ₁ π g c x) = Φ₂.cap Φ₃ π' g c' (Φ.map Φ₂ σ f x) := by
  refine Sys.Ch.ind' (by simp) (fun s ne a ha => ?_) (by simp +contextual)
  rw [h.cap_of v v₁ ha, m.map_of ha, h'.cap_of v₂ v₃ (m.sub s ne a ha), List.length_map, ← List.map_take, ← List.map_drop]
  obtain z | ⟨z, l⟩ := CapAux.faces g s
  · simp [z]
  · rw [m'.map_of (h.mem_take v₁ ha z (List.Subset.refl _) l), k s a ha]; simp only [List.map_map, comp_def, e]

variable {𝔉 : Fib G I} {𝔊 : Fib G J} {ρ : Representation R G W}

theorem sys_le {s t} (ok : 𝔉.ok s → 𝔊.ok t ∧ (𝔉.bd s → 𝔊.bd t)) (a) (m : a ∈ (𝔉.sys (fun γ => ρ γ) 𝒮).sub s) :
    a ∈ (𝔊.sys (fun γ => ρ γ) 𝒮).sub t ∧ (a ∈ (𝔉.sys (fun γ => ρ γ) 𝒮).null s → a ∈ (𝔊.sys (fun γ => ρ γ) 𝒮).null t) := by
  simp only [Fn.mem_sub, Fn.mem_null] at m ⊢; grind

variable (ρ 𝒮) in
theorem isMap_of_vertexMap (π : I → J) (act : ∀ γ i, π (𝔉.act γ i) = 𝔊.act γ (π i)) (ok : ∀ s, s ≠ [] → 𝔉.ok s → 𝔊.ok (s.map π) ∧ (𝔉.bd s → 𝔊.bd (s.map π))) :
    (𝔉.sys (fun γ => ρ γ) 𝒮).IsMap (𝔊.sys (fun γ => ρ γ) 𝒮) id π id :=
  ⟨act, fun _ _ => .of_comb (by intros; rfl), by intros; rfl, fun s ne a m => (sys_le (ok s ne) a m).1, fun s ne a m => (sys_le (ok s ne) a m).2⟩

end

variable (R X V) in
abbrev ParabolicFibreSystem (𝔉 : Fib (par (endSub n K b)) I) := 𝔉.sys (fun γ => permutationRep R (mvP X b) γ) (ParabolicTestSpace R V)

variable (tr) in
def fI (fr : I → GeneralLinearOver K (n + 1)) (s : List I) (h : AdelicParabolicPoint n K → R) (m : LeviBlockGroup n (Af K)) : R := integ (tr (s.map fr)) fun w => h (m, w)

variable (X S O b tr V) in
abbrev trF := (ParabolicFibreSystem R X V (faceFib n K b)).cap ((lev n X S O).fibre R V) (toLev b) (2 * (deg K * n)) (fI tr Vx.g)

theorem valid_parabolicFibreSystem : (ParabolicFibreSystem R X V (faceFib n K b)).Valid := Fn.valid_sys Cut.valid_cut stable

variable (n K b) in
@[simps] def mid : Fib (par (endSub n K b)) (GeneralLinearOver K (n + 1) × FibreVertex₂ K n × SubspaceFlagVertex K 1) :=
  ⟨fun γ => Prod.map (γ.1 * ·) ((leviFibre n K).act (lq n K b γ)), fun s => (leviFibre n K).ok (s.map Prod.snd), fun s => (leviFibre n K).bd (s.map Prod.snd)⟩

theorem valid_mid : (mid n K b).Valid :=
  have v : (leviFibre n K).Valid := valid_prod Cut.valid_fib Cut.valid_tits
  ⟨by simp [fib, tits], by simp [fib, tits, mul_assoc, mul_smul], fun _ _ e => Subtype.ext (mul_eq_right.1 (congrArg Prod.fst e)), fun _ _ l => v.admissibleAnti₂ (List.map_subset _ l),
    fun _ _ l => v.bd_anti (List.map_subset _ l), fun γ _ k => by simpa [comp_def] using v.admissibleAct (lq n K b γ) _ k,
    fun γ _ k => by simpa [comp_def] using v.bd_act (lq n K b γ) _ k⟩

variable (T : IsRadTr b tr)
include T

theorem dist (s) : Kron.IsDist .univ (tr s) := T.cocycle.dist s trivial

theorem int_zero (s) : (integ (tr s) fun _ => (0 : W)) = 0 := by simpa using integ_smul (dist T s) (IsSch.zero (W := W)) 0

theorem integ_tr_comp_af_inv (γ : par (endSub n K b)) (s : List (GeneralLinearOver K (n + 1))) {f : _ → W} (m : IsSch .univ f) :
    (integ (tr (s.map (γ.1 * ·))) fun w => f (af γ⁻¹ w)) = integ (tr s) f := by
  rw [← integ_image (e := af γ) (afH γ).surjective]
  simp only [← af_mul_apply₂, inv_mul_cancel, af_one_apply]
  exact integ_congr m fun U t _ => (one_mul _).symm.trans (T.cocycle.sym _ ⟨γ, rfl⟩ s U trivial t)

theorem int_cob {Y : Type} (fr : I → GeneralLinearOver K (n + 1)) (s : List I) {f : Y → _ → W} (m : ∀ y, IsSch .univ (f y)) :
    cob (fun t y => integ (tr (t.map fr)) (f y)) s = 0 := funext fun y => (map_cob (Pi.evalAddMonoidHom (fun _ => W) y) _ s).trans <|
  (integ_cob (fun t _ => dist T (t.map fr)) (m y)).symm.trans <| integ_eq_zero (m y) fun U t _ => by
    simpa only [cob_map] using T.cocycle.closed (s.map fr) U trivial t

theorem trCap_eqv {Ψ : Sys R (GeneralLinearOver K n × GA K 1) J W} (w : Ψ.Valid) (γ) (t : List (FibreVertex₂ K (n + 1) × J)) {φ : GA K (n + 1) → W}
    (sc : ∀ m, IsSch .univ fun u => φ (X.cell b u m)) (m) : trCap X b tr (t.map (((face n X S O b).tot Ψ).act γ)) (((face n X S O b).tot Ψ).ρ γ φ) m =
      ((lev n X S O).tot Ψ).ρ (Prod.map (lq n K b) id γ) (trCap X b tr t φ) m := by
  have k (u : Fin n → Af K) : ((face n X S O b).l γ.1)⁻¹ * X.cell b u m * (face n X S O b).r γ.2 =
      X.cell b (af γ.1⁻¹ u) (((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2) := by
    have := EndMap.emb_cell X b γ.1⁻¹ u m
    rw [← af, Subgroup.coe_inv, map_inv, map_inv, map_inv, EndMap.em] at this
    simp only [big_l, big_r, lev_l, lev_r, MonoidHom.comp_apply, Subgroup.subtype_apply, this]
    simp only [Side.cell, map_mul, mul_assoc]
  have e : (t.map (((face n X S O b).tot Ψ).act γ)).map (·.1.g) = (t.map (·.1.g)).map (γ.1.1 * ·) := by rw [List.map_map, List.map_map]; rfl
  simp only [trCap, e, CorrespondenceFibre₃.tot_ρ, Prod.map_fst, Prod.map_snd, id] at k ⊢
  simp only [k]
  generalize ((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2 = m
  rw [integ_tr_comp_af_inv T γ.1 _ ((sc m).comp _ (w.lin γ.2).map_zero)]
  exact integ_map (dist T _) (sc m) (w.lin γ.2).mk'

set_option maxHeartbeats 500000 in
theorem _root_.ArtinAllFields.Zeta.ZetaThetaLift.isCocycle_trCap (n0 : n ≠ 0) {Ψ : Sys R (GeneralLinearOver K n × GA K 1) J W} (w : Ψ.Valid) :
    ((face n X S O b).tot Ψ).IsCocycle ((lev n X S O).tot Ψ) (Prod.map (lq n K b) id) (Prod.map (toLev b) id) (2 * (deg K * n)) (trCap X b tr) := by
  have mem {s φ} (m : φ ∈ ((face n X S O b).tot Ψ).sub s) := cl_mem (X := X) b (CorrespondenceFibre₃.mem_sub.1 m).1
  have z (t : List (FibreVertex₂ K (n + 1) × J)) : trCap X b tr t (0 : GA K (n + 1) → W) = 0 := funext fun _ => int_zero T _
  have e (s : List (FibreVertex₂ K (n + 1) × J)) : (s.map (Prod.map (toLev b) id)).map Prod.fst = (s.map Prod.fst).map (toLev b) := by simp
  refine ⟨⟨fun γ i => Prod.ext (toLev_smul γ.1.2 _) rfl, fun t _ => ⟨fun _ a _ c => funext fun m =>
    integ_add (dist T _) (isSch_section_of_mem_tests (mem a) m) (isSch_section_of_mem_tests (mem c) m), fun r _ a => funext fun m => integ_smul (dist T _) (isSch_section_of_mem_tests (mem a) m) r⟩,
    fun γ t _ φ a => funext fun m => ?_, fun s t _ _ φ a => ?_, fun s t _ _ φ a k => ?_⟩,
    fun s t _ _ φ a => Set.mem_of_eq_of_mem (int_cob T (fun v : FibreVertex₂ K (n + 1) × J => v.1.g) t (isSch_section_of_mem_tests (mem a))) (Submodule.zero_mem _)⟩
  · exact trCap_eqv T w γ t (isSch_section_of_mem_tests (mem a)) m
  all_goals obtain o | rfl := (CorrespondenceFibre₃.mem_sub.1 a).2; swap; (rw [z]; exact zero_mem _)
  · refine CorrespondenceFibre₃.mem_sub.2 ⟨?_, .inl (e s ▸ (face_admissible_iff_levi o.2).1 o)⟩
    rw [List.map_map]; exact integ_section_mem_of_mem_tests (dist T _) (mem a) (by simp)
  · refine CorrespondenceFibre₃.mem_null.2 ((CorrespondenceFibre₃.mem_null.1 k).imp (fun k => e s ▸ (bd_iff n0 o.2 (by rintro e; simp_all)).1 k) fun k m => ?_)
    rw [List.map_map]; exact integ_mem (dist T _).empty (isSch_section_of_mem_tests (mem a) m) fun _ => k _

theorem cocycle {𝔉 : Fib (par (endSub n K b)) I} (fr : I → GeneralLinearOver K (n + 1)) (π : I → FibreVertex₂ K n × SubspaceFlagVertex K 1) (hf : ∀ γ i, fr (𝔉.act γ i) = γ.1 * fr i)
    (act : ∀ γ i, π (𝔉.act γ i) = (leviFibre n K).act (lq n K b γ) (π i)) (ok : ∀ s, s ≠ [] → 𝔉.ok s → (leviFibre n K).ok (s.map π) ∧ (𝔉.bd s → (leviFibre n K).bd (s.map π))) :
    (ParabolicFibreSystem R X V 𝔉).IsCocycle ((lev n X S O).fibre R V) (lq n K b) π (2 * (deg K * n)) (fI tr fr) := by
  have sc {s h} (m : h ∈ (ParabolicFibreSystem R X V 𝔉).sub s) := isSch_section_of_mem_tests (Fn.mem_sub.1 m).1
  have z {t h} (k : fI tr fr t h ≠ 0) : h ≠ 0 := by rintro rfl; exact k (funext fun _ => int_zero T _)
  have ne {s t : List I} {g} (l : t ⊆ s) (e : t.length = g + 1) : s ≠ [] := by rintro rfl; simp [List.subset_nil.1 l] at e
  refine ⟨⟨act, fun t _ => ⟨fun _ a _ c => funext fun m => integ_add (dist T _) (sc a m) (sc c m), fun r _ a => funext fun m => integ_smul (dist T _) (sc a m) r⟩,
    fun γ t _ h a => funext fun m => .trans ?_ (integ_tr_comp_af_inv T γ (t.map fr) (sc a ((em X (lq n K b γ))⁻¹ * m))),
    fun s t l e h a => Fn.mem_sub.2 ⟨integ_section_mem_of_mem_tests (dist T _) (Fn.mem_sub.1 a).1 (by simp), fun k => (ok s (ne l e) ((Fn.mem_sub.1 a).2 (z k))).1⟩,
    fun s t l e h a m => Fn.mem_null.2 fun k => (ok s (ne l e) ((Fn.mem_sub.1 a).2 (z k))).2 (Fn.mem_null.1 m (z k))⟩,
    fun s t _ _ h a => Set.mem_of_eq_of_mem (int_cob T fr t (sc a)) (Submodule.zero_mem _)⟩
  simp only [fI, List.map_map, comp_def, Fib.sys_act, hf]; rfl

theorem cocycle_face (n0 : n ≠ 0) : (ParabolicFibreSystem R X V (faceFib n K b)).IsCocycle ((lev n X S O).fibre R V) (lq n K b) (toLev b) (2 * (deg K * n)) (fI tr Vx.g) :=
  cocycle T _ _ (fun _ _ => rfl) (fun γ => toLev_smul γ.2) fun _ ne o => ⟨(face_admissible_iff_levi o.2).1 o, (bd_iff n0 o.2 ne).1⟩

variable (nil : IsNilpotent (p : R))
include nil

theorem isTrace {𝒮 N' : Submodule R (LeviBlockGroup n (Af K) → R)} {A N} (Z) (hA : A = schwartzTensor _ 𝒮) (hN' : N' = vanish R R Z) (hN : N = vanish R R {z : AdelicParabolicPoint n K | z.1 ∈ Z}) :
    (((ParabolicFibreSystem R X V (mid n K b)).res (lq n K b).ker.subtype).const A N).IsTrace (2 * (deg K * n))
      (fun t a => if t.length = 2 * (deg K * n) + 1 then N'.mkQ (fI tr Prod.fst t a) else 0) (𝒮.map N'.mkQ) := by
  obtain ⟨e, ad⟩ := adic X n
  have v := (Fn.valid_sys valid_mid (stable (R := R) (X := X) (V := V))).res (lq n K b).ker.subtype Subtype.val_injective
  set Φ := ((ParabolicFibreSystem R X V (mid n K b)).res (lq n K b).ker.subtype).const A N
  have ρ γ h : Φ.ρ γ h = fun z => h (z.1, z.2 - shift γ) := funext fun z => congrArg h ((Equiv.symm_apply_eq _).2 (by simp [mvP_of_mem_ker]))
  have aff : IsAffSys p Φ 𝒮 Z (fun _ => ()) fun γ _ => shift γ := by
    subst hA hN
    refine ⟨nil, ⟨v.act_one, v.act_mul, v.free, v.lin, v.ρ_one, v.ρ_mul, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun γ _ h m => ?_,
      fun γ _ h m z k => by rw [ρ]; exact m _ k⟩, fun γ h => congrFun (ρ γ h), fun _ => rfl, fun _ => rfl, isTopologicalBasis_isClopen, fun f m U _ => ?_,
      fun _ _ => ⟨.univ, isCompact_univ, by simp⟩, fun _ => continuous_const, fun _ => isDense⟩
    · rw [ρ]; exact mem_schwartzTensor.2 ⟨(mem_schwartzTensor.1 m).1.precomp (Homeomorph.subRight (shift γ)).isClosedEmbedding, fun w => (mem_schwartzTensor.1 m).2 (w - shift γ)⟩
    · rw [Set.preimage_const]; split_ifs <;> simp [m, ← Pi.zero_def]
  have k := T.cocycle
  subst hN'
  convert aff.isTrace ad (fun _ s => tr (s.map Prod.fst)) (fun _ => ⟨⟨k.nil, fun _ => k.dist _, fun _ => k.supp _, ?_⟩, fun s l => k.deg _ (by simpa using l),
    fun s U _ t => by simpa only [cob_map] using k.closed (s.map Prod.fst) U trivial t⟩) (fun _ _ _ => .const _) (fun _ => ?_) using 1
  · exact funext₂ fun t a => ite_eq_left_iff.2 fun l => by simp +unfoldPartialApp [fI, k.deg, l, integ]; rfl
  · rintro _ ⟨γ, rfl⟩ s U _ t
    refine .trans ?_ (k.sym _ ⟨γ.1, rfl⟩ _ U trivial t)
    simp only [List.map_map, ← af_eq_shift_add_of_mem_ker]; rfl
  obtain ⟨t, U, a, c, u⟩ := T.unit
  refine ⟨(1, default), fun i => radKer b (.ofAdd (t i)), U, a, by simpa only [shift, MulEquiv.symm_apply_apply, toAdd_ofAdd], ?_⟩
  have e (T : Finset _) : (T.toList.map fun i => radKer b (.ofAdd (t i))).prod = radKer b (.ofAdd (∑ i ∈ T, t i)) := by
    rw [ofAdd_sum, ← Finset.prod_map_toList, map_list_prod, List.map_map]; rfl
  have e' (w) : (Φ.act (radKer b (.ofAdd w)) (1, default)).1 = rad b w := mul_one _
  simpa only [torus, Kron.kuhn, List.map_ofFn, comp_def, e, e'] using u

theorem qis (n0 : n ≠ 0) : IsQuasiIsomorphism (trF X S O b tr V) := by
  have vm := valid_mid (n := n) (K := K) (b := b)
  have v : (ParabolicFibreSystem R X V (mid n K b)).Valid := Fn.valid_sys vm stable
  have c := cocycle (X := X) (S := S) (O := O) (V := V) T (𝔉 := mid n K b) Prod.fst Prod.snd (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ o => ⟨o, id⟩
  have Q := c.qis v valid_lev.fibre (EndMap.lq_surjective b) Prod.snd_surjective (fun s t e => by simp only [Fib.sys, mid, e, and_self]) fun s _ => by
    refine isTrace T nil {_m | ¬ (mid n K b).bd s} ?_ ?_ ?_
    · by_cases o : (leviFibre n K).ok (s.map Prod.snd) <;> simp only [Fib.sys, mid, lev, o, if_true, if_false]
      exact (bot_unique fun h m => funext fun z => congrFun ((mem_schwartzTensor.1 m).2 z.2) z.1).symm
    all_goals ext h; by_cases o : (leviFibre n K).bd (s.map Prod.snd) <;> simp [-Fib.prod_bd, o, funext_iff]
  obtain ⟨σ, hσ, eqv⟩ := Fn.eqv_choice (mid n K b).act (faceFib n K b).act vm.act_one vm.act_mul Cut.valid_cut.act_mul
    (fun x v => lab n K b ∈ v.fl ∧ ∀ E, ∀ j ≤ n, (E, j) ∈ x.2.1.fl → (E, j) ∈ (toLev b v).1.fl)
    (fun γ x v k => ⟨Cut.mem_smul.2 (by rw [Cut.mem_par.1 γ.2]; exact k.1), fun E j l m => by
      erw [toLev_smul γ.2]; exact Cut.mem_smul.2 (k.2 _ j l (Cut.mem_smul.1 m))⟩)
    fun x => (exists_up b x.2.1).imp fun v k => ⟨k, fun γ e => by rw [vm.free γ x e, Cut.valid_cut.act_one]⟩
  have key {s : List (FibreVertex₂ K n × SubspaceFlagVertex K 1)} {t : List (FibreVertex₂ K (n + 1))} (ne : t ≠ []) (k : ∀ v ∈ t, lab n K b ∈ v.fl ∧ ∃ u ∈ s, ∀ E, ∀ j ≤ n, (E, j) ∈ u.1.fl → (E, j) ∈ (toLev b v).1.fl) (o : (leviFibre n K).ok s) :
      (faceFib n K b).ok t ∧ ((leviFibre n K).bd s → (faceFib n K b).bd t) := by
    rw [face_admissible_iff_levi fun v m => (k v m).1, bd_iff n0 (fun v m => (k v m).1) ne]
    exact (carry (List.forall_mem_map.2 fun v m => (k v m).2)).imp_left (· o)
  have m := isMap_of_vertexMap (𝔉 := faceFib n K b) (𝔊 := mid n K b) (ParabolicTestSpace R V) (permutationRep R (mvP X b)) (fun v => (v.g, toLev b v)) (fun γ v => Prod.ext rfl (toLev_smul γ.2 v))
    fun s ne o => by simp only [mid, List.map_map]; exact ⟨(face_admissible_iff_levi o.2).1 o, (bd_iff n0 o.2 ne).1⟩
  have E := m.isEquiv_of_inverse (isMap_of_vertexMap _ _ σ eqv fun s ne => key (by simpa) (List.forall_mem_map.2 fun x m => ⟨(hσ x).1, _, List.mem_map_of_mem m, (hσ x).2⟩))
    valid_parabolicFibreSystem v (fun _ => rfl) (fun _ => rfl)
    (fun s ne a m => ⟨rfl, sys_le (𝔉 := faceFib n K b) (𝔊 := faceFib n K b) (ρ := permutationRep R (mvP X b))
      (fun o => (key (s := s.map (toLev b)) (by simpa) (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ⟨(hσ _).1, _, List.mem_map_of_mem m, (hσ (x.g, toLev b x)).2⟩,
      fun x m => ⟨o.2 x m, _, List.mem_map_of_mem m, fun _ _ _ => id⟩⟩) ((face_admissible_iff_levi o.2).1 o)).imp_right (· ∘ (bd_iff n0 o.2 ne).1)) a m⟩)
    fun s ne a m => ⟨rfl, sys_le (𝔉 := mid n K b) (𝔊 := mid n K b) (ρ := permutationRep R (mvP X b))
      (fun o => And.imp_left (fun f : (mid n K b).ok s → _ => f o) (carry (s := s.map Prod.snd) (List.forall_mem_map.2 (List.forall_mem_append.2
      ⟨List.forall_mem_map.2 fun x m => ⟨_, List.mem_map_of_mem m, (hσ x).2⟩, fun x m => ⟨_, List.mem_map_of_mem m, fun _ _ _ => id⟩⟩)))) a m⟩
  convert Q.comp E.qis (c.isHom v valid_lev.fibre) E.toIsHom using 2
  refine Sys.hom_ext fun s ne a ha => ?_
  rw [LinearMap.comp_apply, m.map_of ha, c.cap_of v valid_lev.fibre (m.sub s ne a ha), (cocycle_face T n0).cap_of valid_parabolicFibreSystem valid_lev.fibre ha]
  simp +unfoldPartialApp only [fI, List.length_map, List.map_take, List.map_drop, List.map_map, comp_def, id]

end ArtinAllFields.Zeta.ZetaThetaLift.Tr
