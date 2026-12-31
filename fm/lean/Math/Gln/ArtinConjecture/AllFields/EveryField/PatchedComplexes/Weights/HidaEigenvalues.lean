import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.ContractingConjugates
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Weights.FiniteHomology
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ResidualFiniteness
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Sh.WeightEigenvalues
open CategoryTheory Function Filter Topology Ch _root_.ArtinAllFields.Cx Lc BorelIwasawa
variable {p N m : ℕ} [Fact p.Prime] [NeZero m] {K k R R' : Type} [Field K] [NumberField K] [Field k] [Finite k] [CommRing R] [CommRing R'] (X : Side p K) {A : Set (Pos K)}

theorem isLev_wild : IsLev p (wild p K) := ⟨finite_wild p K, le_rfl⟩

theorem exists_few_of_iso_of_finite_homology {M : Type} [AddCommGroup M] [Module k M] [DifferentialGrading M] (h : IsDifferentialGraded k M) {Y : ArtinAllFields.OperatorCalculus.Cx k} (fin : ∀ i, Module.Finite k (Y.homology i)) (e : Y ≅ h.cx) (n) :
    ∃ b, HomologyCardLt M n b := by
  have : Finite (Y.homology (-n)) := Module.finite_of_finite k
  have := Finite.of_equiv _ (HomologicalComplex.homologyMapIso e (-n)).toLinearEquiv.toEquiv
  simpa using homologyCardLt_of_finite h (-n)

theorem exists_few_coef_indSub_of_finite_homology (hA : A = ∅ ∨ A = .univ) {H : Type} [Group H] {S : Set (Pl K)} {𝔅 : Set (GA K N × H × k)} (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (V)
    (fin : ∀ i, Module.Finite k (((chains X S (idRel N k S) A).obj ((ind 𝔅).obj V)).homology i)) (n) : ∃ b, HomologyCardLt (X.sys (coef S (cong p K N) (indSub 𝔅 V)) A).Ch n b :=
  exists_few_of_iso_of_finite_homology X.valid_sys.isDifferentialGraded₂ fin (ExactFreeChains.same_ind X off hA V).iso n

variable (N m k) in
theorem exists_perm (hA : A = ∅ ∨ A = .univ) (cpt : IsCompact (lv p N m K : Set (GA K N))) (op : IsOpen (lv p N m K : Set (GA K N))) :
    ∃ 𝒯 : Submodule k (GA K N → k), (X.sys 𝒯 A).Valid ∧ (∀ n, ∃ b, HomologyCardLt (X.sys 𝒯 A).Ch n b) ∧ ∀ f, f ∈ 𝒯 ↔ ∃ g : GA K N ⧸ lv p N m K →₀ k, (fun a : GA K N => g a) = f := by
  let J := (cong m K N).map (part (wild p K))
  have hJ (g) : part (wild p K) g ∈ J ↔ part (wild p K) g ∈ cong m K N := ⟨fun ⟨_, m, e⟩ => e ▸ part_mem_cong _ m, fun m => ⟨_, m, by simp [part_part]⟩⟩
  have co : IsCompactOpenSubgroupAt (wild p K) J := ⟨isCompact_cong.image (continuous_part _),
    by convert (isOpen_cong (p := m) (N := N)).preimage (continuous_part (wild p K)) using 1; exact Set.ext hJ, by rintro _ ⟨g, -, rfl⟩; simp [part_part]⟩
  let 𝔅 : Set (GA K N × J × k) := {b | part (wild p K) b.1 = b.2.1 ∧ b.2.2 = 1}
  have off (b) : (part (wild p K)ᶜ b, 1, 1) ∈ 𝔅 := by simp [𝔅, part_part]
  have mem {b} (h : b ∈ 𝔅) : part (wild p K) b.1 ∈ lv p N m K := by simpa [mem_level_iff_part_mem_congruence, part_part] using (hJ b.1).1 (h.1 ▸ b.2.1.2)
  have := QuotientGroup.discreteTopology op
  refine ⟨coef (wild p K) (cong p K N) (indSub 𝔅 (.trivial k J k)), X.valid_sys, fun n => ?_, fun f => ⟨?_, ?_⟩⟩
  · exact exists_few_coef_indSub_of_finite_homology X hA off _ (finite_homology_compactInduction X hA isLev_wild co (W := .trivial k J k) fun _ => .of_forall fun _ => rfl) n
  · rintro ⟨ty, b, -, C, c, z⟩
    obtain ⟨C', c', z'⟩ : ∃ C', IsCompact C' ∧ ∀ a, f a ≠ 0 → ∃ x ∈ C', x⁻¹ * a ∈ lv p N m K := by
      have := QuotientGroup.discreteTopology (Tr.isOpen_off (S := wild p K) (isLv_congruence_group (p := p) (N := N)))
      choose D d e using fun x => (ty (part (wild p K)ᶜ x)).2.2
      refine ⟨_, (c.image (QuotientGroup.continuous_mk (N := Tr.off (wild p K) (cong p K N)))).finite_of_discrete.isCompact_biUnion fun q _ =>
        (d q.out).image ((continuous_part (wild p K)).const_mul (part (wild p K)ᶜ q.out)), fun a ne => ?_⟩
      obtain ⟨⟨u, hu⟩, q⟩ := QuotientGroup.mk_out_eq_mul (Tr.off (wild p K) (cong p K N)) (part (wild p K)ᶜ a)
      obtain ⟨j, hj, mj⟩ : ∃ j ∈ 𝔅, a * j.1 ∈ D (part (wild p K)ᶜ a * u) := by
        by_contra! n
        exact ne ((b _ (Tr.mem_off.1 hu) a).symm.trans (.trans (congrArg f (by rw [Tr.eq_iff (wild p K)]; simp [part_part])) (e _ a n)))
      refine ⟨_, Set.mem_biUnion ⟨_, not_not.1 (mt (z a) ne), rfl⟩ ⟨a * j.1, q ▸ mj, rfl⟩, ?_⟩
      simpa [q, mem_level_iff_part_mem_congruence, part_part, mul_assoc, Tr.mem_off.1 hu] using mem hj
    have inv (a) (u : lv p N m K) : f (a * u) = f a := by
      rw [← part_mul_compl (wild p K) u.1, ← mul_assoc]
      trans f (a * part (wild p K) u.1)
      · simpa [part_part] using b _ (mem_level_iff_part_mem_congruence.1 u.2).2 (a * part (wild p K) u.1)
      · simpa using (ty a).1 (u.1, ⟨_, (hJ _).2 (mem_level_iff_part_mem_congruence.1 u.2).1⟩, 1) ⟨rfl, rfl⟩ 1
    refine ⟨.ofSupportFinite (fun q => f q.out) ((c'.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q ne =>
      (z' _ ne).imp fun x h => ⟨h.1, (QuotientGroup.eq.2 h.2).trans q.out_eq'⟩), funext fun a => ?_⟩
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lv p N m K) a
    exact (congrArg f e).trans (inv a u)
  rintro ⟨g, rfl⟩
  obtain ⟨C, c, z⟩ : ∃ C, IsCompact C ∧ ∀ a : GA K N, g a ≠ 0 → a ∈ C := ⟨_, g.support.isCompact_biUnion fun q _ => cpt.smul q.out, fun a ne =>
    Set.mem_iUnion₂.2 ⟨_, Finsupp.mem_support_iff.2 ne, (mem_leftCoset_iff _).2 (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))⟩⟩
  have i : Ind.IsInd (1 : lv p N m K →* kˣ) fun a : GA K N => g a := ⟨fun a u => by simp, (IsLocallyConstant.of_discrete g).comp_continuous QuotientGroup.continuous_mk,
    C, c, fun a ne => ⟨1, by simpa using z a ne⟩⟩
  have r : (fun a : GA K N => g a) ∈ coef (wild p K) (cong p K N) (⊤ : Submodule k _) := ⟨fun _ => trivial, fun u h a =>
    congrArg g (QuotientGroup.mk_mul_of_mem _ (by simp [mem_level_iff_part_mem_congruence, part_part, part_mem_cong _ h])), i.smooth, _, c.image (continuous_part (wild p K)ᶜ),
    fun a => not_imp_comm.1 fun ne => ⟨a, z a ne, rfl⟩⟩
  refine ⟨fun x => ⟨fun b h a => by simp [h.2, ← mul_assoc, mem h], ?_, _, c.smul x⁻¹, fun a n => not_not.1 fun ne => n _ (off a⁻¹) ⟨_, z _ ne, ?_⟩⟩, r.2⟩
  · filter_upwards [((continuous_part (wild p K)).tendsto' 1 1 (map_one _)).eventually (coef_left r x).2.2.1] with y e a
    rw [map_mul]; exact e _
  · rw [Tr.eq_iff (wild p K)]; simp [part_part]

variable [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']

theorem exists_few_ord_wild [Algebra k R] (hA : A = ∅ ∨ A = .univ) (dv : p ∣ m) {δ : Fin N → (Af K)ˣ →* Rˣ} {w : R →ₗ[k] k} (u : IsUniv (chi X (wild p K) δ) w)
    (ker : ∀ b, chi X (wild p K) δ b = 1 ↔ ∀ v ∈ wild p K, ∀ i, dst v b.1 i i ≤ ‖(m : v.adicCompletion K)‖) (n) : ∃ b, HomologyCardLt (X.ord (wild p K) δ A R).Ch n b := by
  obtain ⟨t, ht, c⟩ := exists_contr dv (H := (chi X (wild p K) δ).ker.map (Subgroup.subtype _)) fun g =>
    ⟨fun ⟨b, m, e⟩ => e ▸ ⟨b.2, (ker b).1 m⟩, fun h => ⟨⟨g, h.1⟩, (ker _).2 h.2, rfl⟩⟩
  obtain ⟨𝒯, v, few, mem⟩ := exists_perm N m k X hA c.isCompact c.isOpen
  choose e ind left val using fun n => u.exists_gen c (fun b h => (ker b).2 fun v hv i => (mem_cong_wild dv).1 (mem_level_iff_part_mem_congruence.1 h).1 v hv i i) n (ht n)
  have sch (f) (h : f ∈ X.ps R (wild p K) δ) := u.isInd ((mem_ps X).1 h)
  choose! g lifts using fun f h => c.exists_lifts (sch f h)
  obtain ⟨D, hD⟩ : ∃ D : (GA K N → k) →ₗ[k] GA K N ⧸ lv p N m K →₀ k, ∀ g : _ →₀ k, D (fun a => g (a : GA K N ⧸ lv p N m K)) = g :=
    ((LinearMap.funLeft k k QuotientGroup.mk ∘ₗ Finsupp.lcoeFun).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
      (QuotientGroup.mk_surjective.injective_comp_right.comp DFunLike.coe_injective))).imp fun _ => LinearMap.congr_fun
  have ps (n g) : Finsupp.linearCombination k (e n) g ∈ X.ps R (wild p K) δ := sum_mem fun q _ => Submodule.smul_of_tower_mem _ _ ((mem_ps X).2 (ind n q))
  refine (few n).imp fun b => Almost.homologyCardLt_of_retract (𝓕 := atTop) (l := fun n f a => g f n a) (π := fun n f => Finsupp.linearCombination k (e n) (D f))
    ⟨fun _ _ _ => (mem _).2 ⟨_, rfl⟩, fun f h f' h' => ?_, fun f h x => ?_⟩ hA X.valid_sys v ⟨fun _ _ _ => ps _ _, by simp, fun f h x => .of_forall fun n => ?_⟩ fun f h => ?_
  · have := lifts _ (add_mem h h')
    rw [map_comp_add] at this
    exact (this.unique ((lifts f h).op (lifts f' h') (· + ·) (by simp))).mono fun _ e => funext fun _ => e _
  · exact ((lifts _ (coef_left h x⁻¹)).unique ((lifts f h).left x)).mono fun _ e => funext fun _ => e _
  · obtain ⟨g, rfl⟩ := (mem f).1 h
    rw [hD, show D (fun a => g ↑(x⁻¹ * a)) = _ from hD (g.equivMapDomain (MulAction.toPerm x))]
    ext a
    simp only [Finsupp.linearCombination_apply, Finsupp.sum_equivMapDomain]
    simp [Finsupp.sum, left]
  · refine (c.sum_lifts (sch f h) (lifts f h)).mono fun n q => funext fun a => u.inj _ _ fun b => ?_
    rw [hD, ← ((mem_ps X).1 h).eqv, ← ((mem_ps X).1 (ps n _)).eqv]
    refine .trans ?_ (q _)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, map_sum, Pi.smul_apply, map_smul, val, smul_eq_mul, mul_ite, mul_one, mul_zero]

variable (N m) in
def small : Subgroup (Fin N → (Af K)ˣ) := (cong m K N).comap ((part (wild p K)).comp (X.nat.comp Cx.diag))

theorem mem_small {t} : t ∈ small N m X ↔ part (wild p K) (X.nat (Cx.diag t)) ∈ cong m K N := Iff.rfl

theorem exists_stb_eq_part_diag_and_isTri (t : Fin N → (Af K)ˣ) : ∃ b : standardFlagStabilizer p N (wild p K), b.1 = part (wild p K) (X.nat (Cx.diag t)) ∧ X.IsTri (part (wild p K) b.1) fun i => part (wild p K) (t i) :=
  have k : X.IsTri (X.nat (Cx.diag t)) t := fun _ _ _ => rfl
  ⟨⟨_, part_mem_stb_of_mem_borel ((isTri_iff X).1 k).1⟩, rfl, by simpa [part_part] using isTri_part X k (wild p K)⟩

theorem small_iff (dv : p ∣ m) {b : GA K N} {t} (h : X.IsTri (part (wild p K) b) t) :
    t ∈ small N m X ↔ ∀ v ∈ wild p K, ∀ i, dst v b i i ≤ ‖(m : v.adicCompletion K)‖ := by
  rw [mem_small, mem_cong_wild dv]
  refine forall₃_congr fun v hv i => ?_
  have d (g : GA K N) (j) : dst v g i j = ‖ev v (g.val i j) - (1 : Matrix _ _ _) i j‖ := rfl
  rw [show dst v b = dst v (part (wild p K) b) by unfold dst; rw [evalGL_part, if_pos hv], d, h i i le_rfl]
  refine ⟨(· i), fun h j => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  exacts [h, by simp [d, nat_diag, val_diag, ne]]

theorem map_eps (nil : IsNilpotent (p : R)) (φ : R →+* R') (T : Set (Pl K)) (x) : Units.map φ.toMonoidHom (eps p T R x) = eps p T R' x := by
  suffices ∀ x : ℤ_[p], φ (algebraMap _ _ x) = algebraMap _ _ x from Units.ext (this _)
  intro x
  obtain ⟨n, z⟩ := nil
  have z' : (p : R') ^ n = 0 := by simpa using congrArg φ z
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (x.appr_spec n)
  rw [eq_add_of_sub_eq e]; simp [z, z']

variable (p) in
theorem exists_groupRing {T : Type} [CommGroup T] (U : Subgroup T) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra (ZMod p) R) (θ : T →* Rˣ) (w : R →ₗ[ZMod p] ZMod p),
    (∀ t, θ t = 1 ↔ t ∈ U) ∧ (∀ t, w (θ t) = if t ∈ U then 1 else 0) ∧ (∀ r s, (∀ t, w (θ t • r) = w (θ t • s)) → r = s) ∧
    (∀ r, ∃ F : Finset T, ∀ t, w (θ t • r) ≠ 0 → ∃ c ∈ F, θ c = θ t) ∧
    ∀ (R' : Type) [CommRing R'] [CharP R' p] (χ : T →* R'ˣ), U ≤ χ.ker → ∃ φ : R →+* R', ∀ t, Units.map φ.toMonoidHom (θ t) = χ t := by
  let θ := ((MonoidAlgebra.of (ZMod p) (T ⧸ U)).comp (QuotientGroup.mk' U)).toHomUnits
  have v (t) : (θ t).val = .single (t : T ⧸ U) 1 := rfl
  have e (t) (r : MonoidAlgebra (ZMod p) (T ⧸ U)) : (θ t • r).coeff 1 = r.coeff (t : T ⧸ U)⁻¹ := by simp [Units.smul_def, v]
  refine ⟨MonoidAlgebra (ZMod p) (T ⧸ U), inferInstance, inferInstance, θ, ⟨⟨(·.coeff 1), by simp⟩, by simp⟩, fun t => ?_, fun t => show (θ t).val.coeff 1 = _ by simp [v, Finsupp.single_apply],
    fun r s h => ?_, fun r => ⟨r.coeff.support.image (·⁻¹.out), fun t ne => ⟨_, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 (e t r ▸ ne)), Units.ext (by simp [v])⟩⟩,
    fun R' _ _ χ le => ?_⟩
  · rw [← Units.val_eq_one, ← QuotientGroup.eq_one_iff]; exact map_eq_one_iff (MonoidAlgebra.of (ZMod p) (T ⧸ U)) MonoidAlgebra.of_injective
  · ext q; simpa using (e _ r).symm.trans ((h q⁻¹.out).trans (e _ s))
  let _ := ZMod.algebra R' p
  exact ⟨(MonoidAlgebra.lift (ZMod p) _ _ ((Units.coeHom R').comp (QuotientGroup.lift U χ le))).toRingHom, fun t => Units.ext (by simp [v])⟩

variable (N) in
theorem exists_univ (hA : A = ∅ ∨ A = .univ) (dv : p ∣ m) : ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (δ : Fin N → (Af K)ˣ →* Rˣ),
    IsChar p (wild p K) δ ∧ (∀ n, ∃ b, HomologyCardLt (X.ord (wild p K) δ A R).Ch n b) ∧ ∀ (R' : Type) [CommRing R'] [CharP R' p] [Algebra ℤ_[p] R'] (δ' : Fin N → (Af K)ˣ →* R'ˣ),
      small N m X ≤ (X.wt (wild p K) δ').ker → ∃ φ : R →+* R', ∀ i x, δ' i (part (wild p K) x) = φ (δ i (part (wild p K) x)) := by
  obtain ⟨R, _, _, θ, w, ker, one, inj, fin, un⟩ := exists_groupRing p (small N m X)
  let _ : Algebra ℤ_[p] R := ((algebraMap (ZMod p) R).comp PadicInt.toZMod).toAlgebra
  have nil : IsNilpotent (p : R) := by rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]; exact .zero
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin N → (Af K)ˣ →* Rˣ, ∀ i x, δ i x = (θ (Pi.mulSingle i x))⁻¹ / eps p X.Pᶜ R x ^ i.rev.1 / eps p X.P R x ^ i.1 :=
    ⟨fun i => (θ.comp (MonoidHom.mulSingle (fun _ => (Af K)ˣ) i))⁻¹ / eps p X.Pᶜ R ^ i.rev.1 / eps p X.P R ^ i.1, fun _ _ => rfl⟩
  have wt (t) : X.wt (wild p K) δ t = θ t := by
    simp only [wt_apply, hδ, div_mul_cancel, inv_inv, ← map_prod, Finset.univ_prod_mulSingle fun i => part (wild p K) (t i)]
    rw [← div_eq_one, ← map_div, ker]; simp [mem_small, ← part_diag, X.nat_part, part_part]
  have lc : IsLocallyConstant θ := (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
    have : IsOpen (small N m X : Set (Fin N → (Af K)ˣ)) := isOpen_cong.preimage (f := fun t => part (wild p K) (X.nat (Cx.diag t))) (by fun_prop)
    filter_upwards [(this.preimage (continuous_mul_const t⁻¹)).mem_nhds (x := t) (by simp)] with s h
    simpa [mul_inv_eq_one] using (ker _).2 h
  have tri (b : standardFlagStabilizer p N (wild p K)) : ∃ t, X.IsTri (part (wild p K) b.1) t := ⟨_, isTri_tor X ⟨_, (mem_stb_iff_part_mem.1 b.2).1⟩⟩
  choose τ hτ using tri
  have ch (b) : chi X (wild p K) δ b = θ (τ b) := (chi_eq X (hτ b)).trans (wt _)
  choose σ _ hσ using exists_stb_eq_part_diag_and_isTri (N := N) X
  have ch' (t) : chi X (wild p K) δ (σ t) = θ t := by rw [chi_eq X (hσ t), wt_part, wt]
  refine ⟨R, _, inferInstance, δ, ⟨isLev_wild, nil, fun i => .comp_continuous ?_ (continuous_part _)⟩,
    exists_few_ord_wild X hA dv (w := w) ⟨fun b => by simp only [ch, one, ker], fun r s h => inj r s fun t => ch' t ▸ h _, fun r => ?_⟩
      fun b => by rw [ch, ker, small_iff X dv (hτ b)], fun R' _ _ _ δ' le => (un R' _ le).imp fun φ e i x => ?_⟩
  · rw [show ⇑(δ i) = _ from funext (hδ i)]
    exact ((lc.comp_continuous (continuous_mulSingle i)).inv.div ((eps_smooth _ nil).comp (· ^ _))).div ((eps_smooth _ nil).comp (· ^ _))
  · obtain ⟨F, h⟩ := fin r
    exact ⟨F.image σ, fun b ne => let ⟨c, m, e⟩ := h _ (ch b ▸ ne); ⟨_, Finset.mem_image_of_mem _ m, by rw [ch', ch, e]⟩⟩
  suffices δ' i (part (wild p K) x) = Units.map φ.toMonoidHom (δ i (part (wild p K) x)) from congrArg Units.val this
  simp only [hδ, map_div, map_inv, map_pow, e, map_eps nil, wt_apply]
  rw [Fintype.prod_eq_single i (by simp +contextual)]
  simp [part_part]

variable (N) in
theorem hida (hA : A = ∅ ∨ A = .univ) {V : Set (Af K)ˣ} (hV : V ∈ 𝓝 1) (n : ℤ) : ∃ l : List ℕ, ∀ (R : Type) [CommRing R] [CharP R p] [Algebra ℤ_[p] R]
    (δ : Fin N → (Af K)ˣ →* Rˣ), (∀ i, ∀ x ∈ V, δ i (part (wild p K) x) = 1) → ∀ i x,
      ArtinAllFields.OperatorCalculus.RankAt (.id R) ((l.map fun b => (δ i (part (wild p K) x) : R) ^ b.factorial - 1).prod • 𝟙 (functionChainComplex X (wild p K) (X.principalSeriesAt R (wild p K) δ) A)) n 0 := by
  let _ : Algebra ℤ_[p] (ZMod p) := PadicInt.toZMod.toAlgebra
  have nil : IsNilpotent (p : ZMod p) := by simp
  have ε (T : Set (Pl K)) : ∀ᶠ x in 𝓝 1, eps p T (ZMod p) x = 1 := by simpa using (eps_smooth T nil).eventually_eq 1
  have near := eventually_all.2 fun i : Fin N => (((continuous_apply i).comp (continuous_tor X)).tendsto' 1 1 (by simp)).eventually (((ε X.P).and (ε X.Pᶜ)).and hV)
  rw [nhds_subtype] at near
  obtain ⟨q, ne, near⟩ := (hasBasis_cong.comap _).eventually_iff.1 near
  have : NeZero q := ⟨ne⟩
  obtain ⟨R₀, _, _, δ₀, ch, few, un⟩ := exists_univ N X hA (dvd_mul_right p q)
  have v : (X.ord (wild p K) δ₀ A R₀).Valid := X.valid_sys
  have := v.projective fun s _ => have := (X.free_stalk ch (ExactFreeChains.isSupp_of X hA) (ExactFreeChains.isSupp_of X hA) s).1; inferInstance
  refine (exists_nullAt v.isDifferentialGraded₂ few (-n)).imp fun l z R _ _ _ δ triv i x => ?_
  obtain ⟨φ, e⟩ := un R δ fun t h => by
    obtain ⟨b, e⟩ := (isTri_iff_tor X).1 (isTri_part X (b := X.nat (Cx.diag t)) (t := t) (fun _ _ _ => rfl) (wild p K))
    have := @near ⟨_, b⟩ (cong_anti (dvd_mul_left q p) ((mem_small X).1 h))
    simp only [Function.comp_apply, e] at this
    rw [MonoidHom.mem_ker, wt_apply]
    exact Finset.prod_eq_one fun i _ => by simpa [← map_eps nil (ZMod.castHom dvd_rfl R), (this i).1, part_part] using triv i _ (this i).2
  let _ := φ.toAlgebra
  obtain ⟨E, hE⟩ := X.exists_baseChange ch (ExactFreeChains.isSupp_of X hA) (δ' := δ) e
  have k : IsChange (algebraMap R₀ R).toSemilinearMap (X.ord (wild p K) δ₀ A R₀) (X.ord (wild p K) δ A R) := ⟨rfl, fun _ _ => rfl,
    fun _ f m => (ps_change X ch (δ' := δ) e).2 (by convert smul_mem_ps X m (1 : R) using 2; exact Algebra.algebraMap_eq_smul_one _),
    fun _ f z a m => (congrArg φ (z a m)).trans φ.map_zero⟩
  obtain ⟨a, b, q⟩ := ((z (δ₀ i (part (wild p K) x))).baseChange X.valid_sys.isDifferentialGraded₂ E (k.isHom v X.valid_sys) fun y => by
    induction y using Sys.Ch.ind with
    | of s f m => exact (hE s f m).trans (k.of m).symm
    | add _ _ a b => simp only [TensorProduct.tmul_add, map_add, a, b]).cx
  simp only [map_list_prod, List.map_map, comp_def, map_sub, map_pow, map_one, RingHom.algebraMap_toAlgebra, ← e] at q
  exact ⟨1, isUnit_one, a, b, 0, 0, by rw [one_smul, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, q]; simp⟩
end ArtinAllFields.EF.Sh.WeightEigenvalues
