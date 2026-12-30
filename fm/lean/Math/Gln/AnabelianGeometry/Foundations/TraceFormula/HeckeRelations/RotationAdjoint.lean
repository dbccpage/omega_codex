import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.DegreeClassesLemmas
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.Eigenvalues
noncomputable section
open Classical Matrix MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
section
variable {Γ Y Z Om : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ Z] [Field Om] [CharZero Om]
theorem groupoidSum_eq_groupoidSum_fiber (hG : OrbitSumFubini) (p : Z → Y) (hp : ∀ (g : Γ) z, p (g • z) = g • p z) (i : Y → Y → Z) (hi : ∀ x, Injective (i x)) (pi : ∀ x z, p z = x ↔ z ∈ Set.range (i x))
    (f : Z → Om) (hf : IsInvariantFiniteStabilizers Γ f) (hs : ∀ z, f z ≠ 0 → Finite (stabilizer Γ (p z))) : gs Γ f = gs Γ fun x => ∑ᶠ y, f (i x y) := by
  obtain ⟨h4, h5, -⟩ := hG Γ _ Y Om p f hp hf
  refine h5.trans (finsum_congr fun o => ?_)
  generalize o.out = x
  have e : ∀ y, p (i x y) = x := fun y => (pi _ _).2 ⟨y, rfl⟩
  by_cases h : ∃ y, f (i x y) ≠ 0
  · obtain ⟨y, hy⟩ := h
    rw [(hG _ _ Z Om id _ (fun _ _ => rfl) (h4 x)).2.2 (e y ▸ hs _ hy), ← finsum_comp_injective_of_support (i x) (hi x) ({z | p z = x}.indicator f) fun q hq => (pi _ _).1 (Set.mem_of_indicator_ne_zero hq :)]
    simp [e]
  · push Not at h
    have : {z | p z = x}.indicator f = fun _ => 0 := funext fun z => Set.indicator_apply_eq_zero.2 fun e => by
      obtain ⟨y, rfl⟩ := (pi _ _).1 e
      exact h _
    simp [this, h, gs]
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om] {X : Ce ka K} {N : B.HDiv X.kb X.L} {W : P X.kb X.L} {j d : ℤ}

@[reducible] def RationalPointsCosetAction : MulAction (G X k) (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) := MulAction.compHom _ (Pi.constMonoidHom (P X.kb X.L) (G X k))
attribute [local instance] RationalPointsCosetAction

theorem mem_stabilizer_levelCoset_iff (g : ExtendedMatrixFamily X k) (γ) : γ ∈ stabilizer (G X k) (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) ↔ IsInPrincipalCongruenceLevel N (g⁻¹ * cst γ * g) := by
  rw [← mem_jn_iff_kn, mul_assoc, ← QuotientGroup.eq, eq_comm]; rfl

theorem itg_eq_gs_of_invariant (f : ExtendedMatrixFamily X k → Om) (F : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N → Om) (hv : ∀ (γ : G X k) c, F (γ • c) = F c)
    (hF : ∀ g : ExtendedMatrixFamily X k, F g = if IsAdelicFamily g ∧ IsDeg g d then f g else 0) : DegreeClassIntegral N d f = gs (G X k) F := by
  let j : Cls N k → orbitRel.Quotient (G X k) (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) := Quot.lift (fun g => Quotient.mk _ (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N)) fun g g' ⟨γ, h, hh, e⟩ =>
    (Quotient.sound (s := orbitRel _ _) ⟨γ, by rw [e, QuotientGroup.mk_mul_of_mem _ (mem_jn_iff_kn.2 hh)]; rfl⟩).symm
  have hj : Function.Injective j := by
    rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨γ, e⟩ := Quotient.exact h
    exact (Quot.sound ⟨γ, _, mem_jn_iff_kn.1 (QuotientGroup.eq.1 e), (mul_inv_cancel_left (cst γ * b) a).symm⟩).symm
  have jo : ∀ c, ∃ γ : G X k, γ • ((Quot.out c : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) = (j c).out := fun c => by
    conv => enter [1, γ, 2]; rw [← Quot.out_eq c]
    exact exists_smul_eq_orbit_out _
  rw [gs, ← finsum_comp_injective_of_support j hj _ fun o _ => ⟨Quot.mk _ o.out.out, by
    show Quotient.mk _ _ = _
    rw [QuotientGroup.out_eq', Quotient.out_eq]⟩]
  refine finsum_congr fun c => ?_
  obtain ⟨γ, e⟩ := jo c
  rw [← e, Nat.card_congr (nonempty_stabilizer_equiv γ _).some, hv, hF, Nat.card_congr (Equiv.subtypeEquivRight (mem_stabilizer_levelCoset_iff _)), finsum_eq_if, ite_div, zero_div]

theorem degreeClassIntegral_add_of_central (hX : X.IsValidConstantExtension) (f : ExtendedMatrixFamily X k → Om) (hf : ∀ γ g h, IsAdelicFamily g → IsInPrincipalCongruenceLevel N h → f (cst γ * g * h) = f g) {a : ExtendedMatrixFamily X k} {e} (ca : a ∈ Subgroup.center _) (ha : IsAdelicFamily a) (da : IsDeg a e)
    (fa : ∀ g, f (a * g) = f g) : DegreeClassIntegral N (d + e) f = DegreeClassIntegral N d f := by
  let F : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N → Om := fun c => if IsAdelicFamily c.out ∧ IsDeg c.out (d + e) then f c.out else 0
  have h1 : ∀ (γ : G X k) (g : ExtendedMatrixFamily X k), F (γ • (g : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N)) = if IsAdelicFamily g ∧ IsDeg g (d + e) then f g else 0 := fun γ g => by
    obtain ⟨h, q⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N) (cst γ * g)
    have hh := mem_jn_iff_kn.1 h.2
    exact (congrArg (fun u => if IsAdelicFamily u ∧ IsDeg u (d + e) then f u else 0) q).trans (if_ctx_congr (isAdelicFamily_and_isDeg_const_mul_mul_iff hX hh γ g _) (fun b => hf _ _ _ b.1 hh) fun _ => rfl)
  have h2 := fun g => (congrArg F (one_smul (G X k) _)).symm.trans (h1 1 g)
  have h3 : ∀ (γ : G X k) c, F (γ • c) = F c := fun γ c => by rw [← c.out_eq']; exact (h1 _ _).trans (h2 _).symm
  have h4 : ∀ (γ : G X k) (c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N), a • γ • c = γ • a • c := fun γ c => by
    show a • (cst γ : ExtendedMatrixFamily X k) • c = (cst γ : ExtendedMatrixFamily X k) • a • c
    rw [← mul_smul, ← mul_smul, Subgroup.mem_center_iff.1 ca]
  rw [itg_eq_gs_of_invariant f F h3 h2, itg_eq_gs_of_invariant f (F ∘ (a • ·)) (fun γ c => by simp only [Function.comp, h4, h3]) fun g => (h2 (a * g)).trans (if_congr (and_congr (ad_mul_iff' ha)
    ⟨fun b => by simpa using isDeg_mul (deg_inv da) b, fun b => add_comm e d ▸ isDeg_mul da b⟩) (fa g) rfl)]
  exact (orbital_sum_transfer (MonoidHom.id _) injective_id _ (MulAction.injective a) h4 (fun g _ _ _ => ⟨g, rfl⟩) F h3 fun y _ => ⟨1, a⁻¹ • y, by simp⟩).1.symm

variable (N W j) in
def HeckeWeightOnFamilies (u : ExtendedMatrixFamily X k) : Om := if IsInPrincipalCongruenceLevel N (update u W 1) then fj W j (u W) else 0

theorem kn_update_one_iff {u : ExtendedMatrixFamily X k} : IsInPrincipalCongruenceLevel N (update u W 1) ↔ ∀ U ≠ W, u U ∈ LocalCongruenceSubgroup k U (N U) :=
  (forall_update_iff u (fun U g => Cong U (N U) g)).trans (and_iff_right (cong_one _ _))

theorem heckeWeightOnFamilies_biinvariant {u h h' : ExtendedMatrixFamily X k} (a : IsInPrincipalCongruenceLevel N h) (b : IsInPrincipalCongruenceLevel N h') : (HeckeWeightOnFamilies N W j (h * u * h') : Om) = HeckeWeightOnFamilies N W j u := by
  refine if_congr ?_ (fj_biinvariant (a W).1 (b W).1) rfl
  simp only [kn_update_one_iff]
  exact forall₂_congr fun U _ => (mul_mem_cancel_right (cong_iff_mem_localCongruenceSubgroup.1 (b U))).trans (mul_mem_cancel_left (cong_iff_mem_localCongruenceSubgroup.1 (a U)))

theorem heckeWeightOnFamilies_neg_inv (hj : j ≠ 0) (u : ExtendedMatrixFamily X k) : (HeckeWeightOnFamilies N W (-j) u⁻¹ : Om) = HeckeWeightOnFamilies N W j u := by
  refine if_congr ?_ (fj_neg_inv hj) rfl
  simp only [kn_update_one_iff]
  exact forall₂_congr fun U _ => inv_mem_iff

theorem support_heckeWeightOnFamilies (hW : N W = 0) {u : ExtendedMatrixFamily X k} (h : (HeckeWeightOnFamilies N W j u : Om) ≠ 0) : (∃ c : G X k ⧸ Kx k W, (fj W j c.out : Om) ≠ 0 ∧
    ∃ h, IsInPrincipalCongruenceLevel N h ∧ u = Pi.mulSingle W c.out * h) ∧ IsAdelicFamily u ∧ IsDeg u (W.deg * j) := by
  obtain ⟨a, b⟩ := ite_ne_right_iff.1 h
  obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (Kx k W) (u W)
  have q : u = Pi.mulSingle W (u W) * update u W 1 := funext fun U => by
    rw [Pi.mul_apply]
    by_cases z : U = W
    · subst z; simp
    · simp [z]
  refine ⟨⟨u W, by rwa [e, (localHeckeFunction_biinvariant _ _ _ _ c.2).2], _, mem_jn_iff_kn.1 (mul_mem (inv_mem (mem_jn_iff_kn.2 (kn_mulSingle hW c.2))) (mem_jn_iff_kn.2 a)), ?_⟩, ?_⟩
  · rwa [e, Pi.mulSingle_mul, mul_assoc, mul_inv_cancel_left]
  · rw [q]; exact ⟨ad_mul (ad_single _ _) (isAdelicFamily_of_mem_level a), by simpa using isDeg_mul (isDeg_mulSingle_of_fj_ne_zero b) (ad_and_isDeg_zero_of_kn a).2⟩

theorem finsum_heckeWeightOnFamilies_eq_local (hW : N W = 0) (F : ExtendedMatrixFamily X k → Om) (hF : ∀ u h, IsAdelicFamily u → IsInPrincipalCongruenceLevel N h → F (u * h) = F u) {a} (ha : IsAdelicFamily a) :
    ∑ᶠ y : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N, HeckeWeightOnFamilies N W j (a⁻¹ * y.out) * F y.out = ∑ᶠ c : G X k ⧸ Kx k W, fj W j c.out * F (a * Pi.mulSingle W c.out) := by
  have k1 : IsInPrincipalCongruenceLevel N (1 : ExtendedMatrixFamily X k) := fun _ => cong_one _ _
  rw [← finsum_comp_injective_of_support (fun c : G X k ⧸ Kx k W => ((a * Pi.mulSingle W c.out : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N)) (fun c c' e => ?_) _ fun y hy => ?_]
  · refine finsum_congr fun c => ?_
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N) (a * Pi.mulSingle W c.out)
    have := heckeWeightOnFamilies_biinvariant (Om := Om) (W := W) (j := j) (u := Pi.mulSingle W c.out) k1 (mem_jn_iff_kn.1 h.2)
    rw [one_mul] at this
    rw [e, hF _ _ (ad_mul ha (ad_single _ _)) (mem_jn_iff_kn.1 h.2), mul_assoc, inv_mul_cancel_left, this, HeckeWeightOnFamilies, Pi.mulSingle_eq_same,
      if_pos (kn_update_one_iff.2 fun U z => by rw [Pi.mulSingle_eq_of_ne z]; exact one_mem _)]
  · have := (mem_jn_iff_kn.1 (QuotientGroup.eq.1 e) W).1
    rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same] at this
    rw [← c.out_eq', ← c'.out_eq']; exact QuotientGroup.eq.2 this
  · obtain ⟨⟨c, -, h, p, q⟩, -⟩ := support_heckeWeightOnFamilies hW (left_ne_zero_of_mul hy)
    refine ⟨c, (QuotientGroup.eq.2 ?_).trans y.out_eq'⟩
    rw [_root_.mul_inv_rev, mul_assoc, q, inv_mul_cancel_left]; exact mem_jn_iff_kn.2 p

theorem degreeClassIntegral_hecke_adjoint [CharZero Om] (hG : OrbitSumFubini) (h0 : E0) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (hW : N W = 0) (hj : j ≠ 0)
    (hf : {c : G X k ⧸ Kx k W | (fj W j c.out : Om) ≠ 0}.Finite) (κ : ExtendedMatrixFamily X k → ExtendedMatrixFamily X k → Om)
    (hκ : ∀ γ a b h h', IsAdelicFamily a → IsAdelicFamily b → IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → κ (cst γ * a * h) (cst γ * b * h') = κ a b)
    (fin : {c : Cls N k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ a, (fj W j a : Om) ≠ 0 ∧ κ (Quot.out c) (Quot.out c * Pi.mulSingle W a) ≠ 0}.Finite) :
    DegreeClassIntegral N d (fun g => ∑ᶠ c : G X k ⧸ Kx k W, fj W j c.out * κ g (g * Pi.mulSingle W c.out)) =
      DegreeClassIntegral N (d + W.deg * j) fun g => ∑ᶠ c : G X k ⧸ Kx k W, fj W (-j) c.out * κ (g * Pi.mulSingle W c.out) g := by
  have k1 : IsInPrincipalCongruenceLevel N (1 : ExtendedMatrixFamily X k) := fun _ => cong_one _ _
  have κ1 : ∀ a b h h', IsAdelicFamily a → IsAdelicFamily b → IsInPrincipalCongruenceLevel N h → IsInPrincipalCongruenceLevel N h' → κ (a * h) (b * h') = κ a b := fun a b h h' => by
    simpa only [show cst 1 = (1 : ExtendedMatrixFamily X k) from rfl, one_mul] using hκ 1 a b h h'
  let f0 : ExtendedMatrixFamily X k → ExtendedMatrixFamily X k → Om := fun a b => if IsAdelicFamily a ∧ IsDeg a d then HeckeWeightOnFamilies N W j (a⁻¹ * b) * κ a b else 0
  have e0 : ∀ a b, f0 a b = if IsAdelicFamily b ∧ IsDeg b (d + W.deg * j) then HeckeWeightOnFamilies N W (-j) (b⁻¹ * a) * κ a b else 0 := fun a b => by
    rw [← inv_inv a, ← _root_.mul_inv_rev, heckeWeightOnFamilies_neg_inv hj, inv_inv]
    by_cases z : (HeckeWeightOnFamilies N W j (a⁻¹ * b) : Om) = 0
    · simp [f0, z]
    obtain ⟨-, p, q⟩ := support_heckeWeightOnFamilies hW z
    refine if_congr ⟨fun c => ?_, fun c => ?_⟩ rfl rfl
    · simpa only [mul_inv_cancel_left] using And.intro (ad_mul c.1 p) (isDeg_mul c.2 q)
    · simpa only [_root_.mul_inv_rev, inv_inv, mul_inv_cancel_left, add_neg_cancel_right] using And.intro (ad_mul c.1 (isAdelicFamily_inv₂ p)) (isDeg_mul c.2 (deg_inv q))
  let f : (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) × (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N) → Om := fun z => f0 z.1.out z.2.out
  have h1 : ∀ (γ : G X k) (a b : ExtendedMatrixFamily X k), f (γ • ((a : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N), (b : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N))) = f0 a b := fun γ a b => by
    obtain ⟨h, q⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N) (cst γ * a)
    obtain ⟨h', q'⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N) (cst γ * b)
    have hh := mem_jn_iff_kn.1 h.2
    have hh' := mem_jn_iff_kn.1 h'.2
    refine (congrArg₂ f0 q q').trans (if_ctx_congr (isAdelicFamily_and_isDeg_const_mul_mul_iff hX hh γ a _) (fun c => ?_) fun _ => rfl)
    rw [show (cst γ * a * h.1)⁻¹ * (cst γ * b * h'.1) = h.1⁻¹ * (a⁻¹ * b) * h'.1 by group, heckeWeightOnFamilies_biinvariant (kn_inv hh) hh']
    by_cases z : (HeckeWeightOnFamilies N W j (a⁻¹ * b) : Om) = 0
    · simp [z]
    rw [hκ _ _ _ _ _ c.1 (by simpa only [mul_inv_cancel_left] using ad_mul c.1 (support_heckeWeightOnFamilies hW z).2.1) hh hh']
  have h2 : ∀ a b : ExtendedMatrixFamily X k, f (a, b) = f0 a b := fun a b => (congrArg f (one_smul (G X k) _)).symm.trans (h1 1 a b)
  have h3 : ∀ (γ : G X k) z, f (γ • z) = f z := fun γ z => by
    have := h1 γ z.1.out z.2.out
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  have st : ∀ c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N, IsAdelicFamily c.out → Finite (stabilizer (G X k) c) := fun c a => by
    have := finite_rational_stabilizer₂ h0 hF hX hk (N' := N) a
    rw [← c.out_eq']
    exact .of_equiv _ (Equiv.subtypeEquivRight (mem_stabilizer_levelCoset_iff _)).symm
  have s1 : ∀ z, f z ≠ 0 → Finite (stabilizer (G X k) z.1) := fun z a => st _ (ite_ne_right_iff.1 a).1.1
  have fs : IsInvariantFiniteStabilizers (G X k) f := by
    refine ⟨⟨h3, Finset.image₂ (fun o c => (((Quot.out o : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N), ((Quot.out o * Pi.mulSingle W c.out : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N)))
      fin.toFinset hf.toFinset, fun z hz => ?_⟩, fun z a => ?_⟩
    · obtain ⟨γ, h, p, q⟩ := Cls_mk_eq_mk_iff_exists_doubleCoset.1 (Quot.out_eq (Quot.mk _ z.1.out : Cls N k)).symm
      generalize (Quot.mk _ z.1.out : Cls N k) = o at q
      have e : γ • z = (((Quot.out o : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N), (((γ • z).2.out : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N)) := Prod.ext (by
        rw [q, QuotientGroup.mk_mul_of_mem _ (mem_jn_iff_kn.2 p)]
        exact congrArg (fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N => γ • c) (QuotientGroup.out_eq' z.1).symm) (QuotientGroup.out_eq' _).symm
      rw [← h3 γ, e, h2] at hz
      obtain ⟨a, b⟩ := ite_ne_right_iff.1 hz
      obtain ⟨⟨c, r, h, p, q⟩, -⟩ := support_heckeWeightOnFamilies hW (left_ne_zero_of_mul b)
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc] at q
      refine ⟨γ, Finset.mem_image₂.2 ⟨o, fin.mem_toFinset.2 ⟨a.1, a.2, _, r, ?_⟩, c, hf.mem_toFinset.2 r, ?_⟩⟩
      · rw [← κ1 _ _ _ _ a.1 (ad_mul a.1 (ad_single _ _)) k1 p, mul_one, ← q]; exact right_ne_zero_of_mul b
      · rw [e, q, QuotientGroup.mk_mul_of_mem _ (mem_jn_iff_kn.2 p)]
    · have := s1 z a
      exact .of_injective _ (Subgroup.inclusion_injective (show stabilizer (G X k) z ≤ stabilizer (G X k) z.1 from fun g e => congrArg Prod.fst e))
  rw [itg_eq_gs_of_invariant _ (fun x => ∑ᶠ y, f (x, y)) (fun γ c => ?_) fun g => ?_, itg_eq_gs_of_invariant _ (fun y => ∑ᶠ x, f (x, y)) (fun γ c => ?_) fun g => ?_]
  · exact (groupoidSum_eq_groupoidSum_fiber hG Prod.fst (fun _ _ => rfl) Prod.mk (fun _ _ _ e => congrArg Prod.snd e) (fun x z => ⟨fun e => ⟨z.2, e ▸ rfl⟩, fun ⟨_, e⟩ => e ▸ rfl⟩) f fs s1).symm.trans
      (groupoidSum_eq_groupoidSum_fiber hG Prod.snd (fun _ _ => rfl) (fun y x => (x, y)) (fun _ _ _ e => congrArg Prod.fst e) (fun x z => ⟨fun e => ⟨z.1, e ▸ rfl⟩, fun ⟨_, e⟩ => e ▸ rfl⟩) f fs
        fun z a => st _ (ite_ne_right_iff.1 ((e0 _ _).symm.trans_ne a)).1.1)
  · exact (finsum_comp_equiv (MulAction.toPerm γ)).symm.trans (finsum_congr fun y => h3 γ (y, c))
  · have : ∀ y, f (y, g) = f0 y.out g := fun y => by rw [← h2, QuotientGroup.out_eq']
    simp only [this, e0]
    split_ifs with a
    · exact finsum_heckeWeightOnFamilies_eq_local hW (κ · g) (fun u h b c => by simpa only [mul_one] using κ1 u g h 1 b a.1 c k1) a.1
    · exact finsum_zero
  · exact (finsum_comp_equiv (MulAction.toPerm γ)).symm.trans (finsum_congr fun y => h3 γ (c, y))
  · have : ∀ y, f (g, y) = f0 g y.out := fun y => by rw [← h2, QuotientGroup.out_eq']
    simp only [this, f0]
    split_ifs with a
    · exact finsum_heckeWeightOnFamilies_eq_local hW (κ g) (fun u h b c => by simpa only [mul_one] using κ1 g u 1 h a.1 b k1 c) a.1
    · exact finsum_zero
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
