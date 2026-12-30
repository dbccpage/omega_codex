import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
variable {p : ℕ} [hp : Fact p.Prime]
open GoodReductionTowerFrames (HomClassModule CupProductVanishes IsSaturatedIsotropic IsClassesKilling)
open B (ProPQuotientKernel)
open ProPGrothendieck.CurveTowers.X.E
section
variable {Q : Type} [Group Q] [TopologicalSpace Q]
theorem mem_hm_iff_continuous_additive {E : Q → ℤ_[p]} : E ∈ HomClassModule p ↔ Continuous E ∧ ∀ a b, E (a * b) = E a + E b := ⟨fun h => Submodule.span_induction (fun _ => id) ⟨continuous_const, by simp⟩
  (fun _ _ _ _ u v => ⟨u.1.add v.1, fun a b => by simp only [Pi.add_apply, u.2, v.2]; ring⟩) (fun r _ _ u => ⟨u.1.const_smul r, fun a b => by simp only [Pi.smul_apply, u.2, smul_add]⟩) h, fun h => Submodule.subset_span h⟩
def classMonoidHom (E : HomClassModule (P := Q) p) : Q →* Multiplicative ℤ_[p] := .mk' (fun d => .ofAdd (E.1 d)) (mem_hm_iff_continuous_additive.1 E.2).2
theorem finite_hm_of_existsUnique {h} {a b : Fin h → Q} (l : 0 < h) (u : ∀ α β, ∃! E, E ∈ HomClassModule p ∧ E ∘ a = α ∧ E ∘ b = β) : Module.Finite ℤ_[p] (HomClassModule (P := Q) p) ∧ Module.Free ℤ_[p] (HomClassModule (P := Q) p) ∧ ∃ ω : HomClassModule (P := Q) p →ₗ[ℤ_[p]] HomClassModule (P := Q) p →ₗ[ℤ_[p]] ℤ_[p],
    (∀ x y, ω x y = ∑ i, (x.1 (a i) * y.1 (b i) - x.1 (b i) * y.1 (a i))) ∧ Function.Surjective ω.flip ∧ ∃ x y, ω x y = 1 := by
  let ε : HomClassModule (P := Q) p ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p]) × (Fin h → ℤ_[p]) := .ofBijective (((LinearMap.funLeft _ _ a).prod (LinearMap.funLeft _ _ b)) ∘ₗ Submodule.subtype _)
    ⟨fun x y e => Subtype.ext ((u _ _).unique ⟨x.2, Prod.mk.inj e⟩ ⟨y.2, rfl, rfl⟩), fun z => let ⟨E, e, _⟩ := u z.1 z.2; ⟨⟨E, e.1⟩, Prod.ext e.2.1 e.2.2⟩⟩
  let ω : HomClassModule (P := Q) p →ₗ[ℤ_[p]] HomClassModule (P := Q) p →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.mk₂ _ (fun x y => ∑ i, ((ε x).1 i * (ε y).2 i - (ε x).2 i * (ε y).1 i)) (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ => by simp [Finset.mul_sum, mul_sub, mul_assoc]) (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib]; ring) fun r _ _ => by simp [Finset.mul_sum, mul_sub, mul_left_comm r]
  refine ⟨.equiv ε.symm, .of_equiv ε.symm, ω, fun _ _ => rfl, fun φ => ⟨ε.symm (fun i => -φ (ε.symm (0, Pi.single i 1)), fun i => φ (ε.symm (Pi.single i 1, 0))), LinearMap.ext (ε.symm.surjective.forall.2 fun ⟨x, y⟩ => ?_)⟩,
    ε.symm (Pi.single ⟨0, l⟩ 1, 0), ε.symm (0, Pi.single ⟨0, l⟩ 1), by simp [ω, Pi.single_apply]⟩
  have e : (x, y) = ∑ i, (x i • (Pi.single i 1, 0) + y i • (0, Pi.single i 1)) := by ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_sum, map_add, map_smul]
  simp [ω, Finset.sum_add_distrib]
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem hm_class_auxiliary (E : HomClassModule (P := Q) p) {d} (h : d ∈ ProPQuotientKernel p ⊤) : classMonoidHom E d = 1 := by
  obtain ⟨d, m, rfl⟩ := h
  exact B.padicInt_eq_zero_of_forall_pow_dvd₆ fun j => mem_level_iff_pow_dvd.1 (show d.1 ∈ LevelSubgroupAt (classMonoidHom E) j from Subgroup.mem_sInf.1 m ((LevelSubgroupAt (classMonoidHom E) j).subgroupOf ⊤) (B.isOpenNormalOfPrimePowerIndex_subgroupOf (isOpen_level_of_continuous (mem_hm_iff_continuous_additive.1 E.2).1) fun u _ => ⟨j, mem_level_iff_pow_dvd.2 (by simp)⟩))
theorem exists_stable_lattice_congr_mod_prime_pow (om : GoodReductionTowerFrames.ClassesAndPairing) [TotallyDisconnectedSpace Q] {h} {a b : Fin h → Q} (o : p ≠ 2) (sf : IsProPSurfaceGroup p a b) (G : Set (MulAut Q)) (A : Subgroup (MulAut Q)) (hA : A = .closure G) (c : ∀ e ∈ A, Continuous e)
    (ix : ∀ B : Subgroup A, (∀ e : A, (∃ u, ∀ y, e.1 y * (u * y * u⁻¹)⁻¹ ∈ ProPQuotientKernel p ⊤) → e ∈ B) → ¬ p ∣ B.index) (Λ : Submodule ℤ_[p] (Q → ℤ_[p])) (le : Λ ≤ HomClassModule p) {t} (ht : t ∈ Λ)
    (s : ∀ E ∈ Λ, (∀ d, (p : ℤ_[p]) ∣ E d) → ∃ E' ∈ Λ, E = p • E') (st : ∀ e ∈ G, (∀ E ∈ Λ, E ∘ e ∈ Λ) ∧ ∀ E ∈ ℤ_[p] ∙ t, E ∘ e ∈ ℤ_[p] ∙ t) {m : ℕ} (m0 : m ≠ 0)
    (d : ∀ E ∈ Λ, ∀ G ∈ Λ, (p : ℤ_[p]) ^ m ∣ ∑ i, (E (a i) * G (b i) - E (b i) * G (a i))) :
    ∃ Λ', IsSaturatedIsotropic Λ' ∧ (∀ e ∈ A, ∀ E ∈ Λ', E ∘ e ∈ Λ') ∧ t ∈ Λ' ∧ (∀ E ∈ Λ, ∃ E' ∈ Λ', ∀ d, (p : ℤ_[p]) ^ m ∣ E' d - E d) ∧ ∀ E' ∈ Λ', ∃ E ∈ Λ, ∀ d, (p : ℤ_[p]) ^ m ∣ E' d - E d := by
  obtain ⟨u, pp⟩ := om p Q h a b o sf
  obtain ⟨_, _, ω, hω, su, x₀, y₀, one⟩ := finite_hm_of_existsUnique (two_pos.trans_le sf.1) u
  replace pp (x y : HomClassModule (P := Q) p) : CupProductVanishes x.1 y.1 ↔ ω x y = 0 := hω x y ▸ pp _ x.2 _ y.2
  have hc (e : A) (x : HomClassModule (P := Q) p) : x.1 ∘ e.1 ∈ HomClassModule p := mem_hm_iff_continuous_additive.2 ⟨(mem_hm_iff_continuous_additive.1 x.2).1.comp (c _ e.2), fun a b => by simp [(mem_hm_iff_continuous_additive.1 x.2).2]⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A →* (HomClassModule (P := Q) p ≃ₗ[ℤ_[p]] HomClassModule (P := Q) p), ∀ e x, (ρ e⁻¹ x).1 = x.1 ∘ e.1 := ⟨.mk' (fun e => ⟨⟨⟨fun x => ⟨_, hc e⁻¹ x⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun x => ⟨_, hc e x⟩, fun x => Subtype.ext (funext fun y => congrArg x.1 (e.1.symm_apply_apply y)),
    fun x => Subtype.ext (funext fun y => congrArg x.1 (e.1.apply_symm_apply y))⟩) fun _ _ => rfl, fun _ _ => rfl⟩
  have i := ix ρ.ker fun e ⟨u, k⟩ => inv_mem_iff.1 (LinearEquiv.ext fun x => Subtype.ext ((hρ e x).trans (funext fun y => show classMonoidHom x (e.1 y) = classMonoidHom x y by simpa [mul_inv_eq_one] using hm_class_auxiliary x (k y))))
  have sb (M : Submodule ℤ_[p] (Q → ℤ_[p])) (k : ∀ e ∈ G, ∀ E ∈ M, E ∘ e ∈ M) (e : A) : ∀ x, x.1 ∈ M → (ρ e x).1 ∈ M := by
    let W : Submonoid A := ⟨⟨{e | ∀ x, x.1 ∈ M → (ρ e x).1 ∈ M}, fun u v x w => map_mul ρ _ _ ▸ u _ (v x w)⟩, fun x w => map_one ρ ▸ w⟩
    have j (e) (u : e ∈ W) : e⁻¹ ∈ W := by
      obtain ⟨n, z⟩ := Nat.exists_eq_succ_of_ne_zero fun n : ρ.ker.index = 0 => i (n ▸ dvd_zero p)
      have := ρ.ker.pow_index_mem e
      rw [z, pow_succ, MonoidHom.mem_ker, map_mul, mul_eq_one_iff_eq_inv, ← map_inv] at this
      exact fun x w => this ▸ pow_mem u n x w
    subst hA
    exact Subgroup.closure_induction (p := fun x u => ⟨x, u⟩ ∈ W) (fun x u => inv_inv (⟨x, Subgroup.subset_closure u⟩ : Subgroup.closure G) ▸ j _ fun y w => (hρ _ y).symm ▸ k x u y.1 w) W.one_mem (fun _ _ _ _ => W.mul_mem) (fun _ _ => j _) e.2
  have si : ∀ (γ : ρ.range) x y, ω (γ.1 x) (γ.1 y) = ω (γ.1 x₀) (γ.1 y₀) * ω x y := by
    rintro ⟨_, e, rfl⟩
    refine bilin_eq_mul_of_zero_imp_zero ω (ω.compl₁₂ (ρ e).toLinearMap (ρ e).toLinearMap) one fun x y k => ?_
    obtain ⟨f, k1, k2⟩ := (pp x y).2 k
    exact (pp (ρ e x) (ρ e y)).1 ⟨f ∘ e⁻¹.1, k1.comp (c _ e⁻¹.2), fun a b => by rw [← inv_inv e, hρ, hρ]; exact (congrArg f (map_mul ..)).trans (k2 ..)⟩
  have sl : ∀ γ : ρ.range, γ.1 ⟨t, le ht⟩ ∈ (ℤ_[p] ∙ ⟨t, le ht⟩ : Submodule _ (HomClassModule p)) ∧ ∀ x ∈ Λ.comap (Submodule.subtype _), γ.1 x ∈ Λ.comap (Submodule.subtype _) := by
    rintro ⟨_, e, rfl⟩
    obtain ⟨r, k⟩ := Submodule.mem_span_singleton.1 (sb _ (fun e k => (st e k).2) e ⟨t, le ht⟩ (Submodule.mem_span_singleton_self t))
    exact ⟨Submodule.mem_span_singleton.2 ⟨r, Subtype.ext k⟩, sb _ (fun e k => (st e k).1) e⟩
  obtain ⟨F, f0, f1, f2⟩ := exists_equivariant_isotropic_lift ρ.range ω _ _ _ o (Subgroup.index_ker ρ ▸ i) (fun x => by simp [hω, mul_comm]) su si sl
    (fun x k => let ⟨E, k1, k2⟩ := s _ k fun _ => ⟨_, rfl⟩; show x.1 ∈ Λ from (smul_right_injective _ (NeZero.ne (p : ℤ_[p])) (k2.trans (Nat.cast_smul_eq_nsmul ..).symm) : x.1 = E) ▸ k1)
    (have k (y) : Continuous fun x : HomClassModule (P := Q) p => x.1 y := (continuous_apply y).comp continuous_subtype_val; (continuous_finsetSum _ fun i _ => ((k _).fst'.mul (k _).snd').sub ((k _).fst'.mul (k _).snd')).congr fun z => (hω z.1 z.2).symm) m0 fun x k y l => hω x y ▸ d _ k _ l
  let g := Submodule.subtype _ ∘ₗ (.id + (p : ℤ_[p]) ^ m • F)
  have g1 (x y) : (p : ℤ_[p]) ^ m ∣ g x y - x.1 y := ⟨(F x).1 y, by simp [g]⟩
  refine ⟨(Λ.comap (Submodule.subtype _)).map g, ⟨?_, fun E => ⟨?_, ?_⟩⟩, ?_, ⟨⟨t, le ht⟩, ht, by simp [g, f0]⟩, fun E k => ⟨_, ⟨⟨E, le k⟩, k, rfl⟩, g1 _⟩, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact (x + (p : ℤ_[p]) ^ m • F x).2
  · rintro ⟨x, k, e⟩
    obtain ⟨y, k1, k2⟩ := s _ k fun y => (dvd_sub_right ⟨E y, congrFun e y⟩).1 ((dvd_pow_self _ m0).trans (g1 x y))
    refine ⟨⟨y, le k1⟩, k1, smul_right_injective _ (NeZero.ne (p : ℤ_[p])) (((map_smul ..).symm.trans (congrArg g (Subtype.ext ?_))).trans e)⟩
    exact (Nat.cast_smul_eq_nsmul ..).trans k2.symm
  · rintro ⟨x, k, rfl⟩ _ ⟨y, l, rfl⟩
    exact (pp _ _).2 (f2 x k y l)
  · rintro e k _ ⟨x, l, rfl⟩
    exact ⟨ρ ⟨e, k⟩⁻¹ x, sb _ (fun e k => (st e k).1) _ x l, .trans (by rw [map_add, map_smul, ← f1 ⟨_, ⟨e, k⟩⁻¹, rfl⟩]; rfl) (hρ ⟨e, k⟩ (x + (p : ℤ_[p]) ^ m • F x))⟩
  rintro _ ⟨x, k, rfl⟩
  exact ⟨_, k, g1 x⟩
end
omit hp in
theorem inv_apply_mem_openSubgroup_of_pq {P : Type} [Group P] [TopologicalSpace P] {c : MulAut P} (h : HasOrderPrimeToP p c) (U : OpenSubgroup P) (k : ∀ d ∈ U, c d ∈ U) (d) (m : d ∈ U) : c⁻¹ d ∈ U := by
  obtain ⟨_ | n, a, b⟩ := h.2 U
  · simp at a
  have (n : ℕ) : (c ^ n) d ∈ U := n.rec m fun n i => pow_succ' c n ▸ k _ i
  simpa [pow_succ] using mul_mem (inv_mem (b (c⁻¹ d))) (this n)
theorem isotropicLatticesFromFreeQuotients_of (_ : B.ST) (om : GoodReductionTowerFrames.ClassesAndPairing) (gg : GoodReductionTowerFrames.GG) (ff : GoodReductionTowerFrames.NormsInFreeQuotient) : IsotropicLatticesFromFreeQuotients := by
  rintro p _ X c S O ⟨pq, cs, co, le, ix⟩ Λ h a b m t ht sf l1 ij - l2 m0 d
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨κ, hκ⟩ : ∃ κ : MulAut O.toSubgroup, ∀ y, (κ y).1 = c y := ⟨⟨⟨fun y => ⟨c y, (co _ y.2).1⟩, fun y => ⟨c⁻¹ y, inv_apply_mem_openSubgroup_of_pq pq O (fun d o => (co d o).1) _ y.2⟩, fun y => Subtype.ext (c.symm_apply_apply y), fun y => Subtype.ext (c.apply_symm_apply y)⟩,
    fun x y => Subtype.ext (map_mul c x.1 y.1)⟩, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : S.toSubgroup →* MulAut O.toSubgroup, ∀ s y, (f s y).1 = s * y * s.1⁻¹ := ⟨O.toSubgroup.normalizerMonoidHom.comp (Subgroup.inclusion fun s o y => ⟨fun u => (co y u).2 s o, fun u => by simpa [mul_assoc] using (co _ u).2 _ (inv_mem o)⟩), fun _ _ => rfl⟩
  have kp (n : ℕ) : ∀ y, ((κ ^ n) y).1 = (c ^ n) y := n.rec (fun _ => rfl) fun n i y => by rw [pow_succ, pow_succ, MulAut.mul_apply, i, hκ]; rfl
  have ck : Continuous κ := continuous_induced_rng.2 ((pq.1.comp continuous_subtype_val).congr fun y => (hκ y).symm)
  obtain ⟨n, n0, hn⟩ := exists_coprime_pow_trivial_on_pGroup_quotients sf κ ck fun W => (pq.2 ⟨W.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ W.isOpen⟩).imp fun n o => ⟨o.1, fun y =>
    (Subgroup.mem_map_iff_mem O.toSubgroup.subtype_injective).1 (show ((κ ^ n) y).1 * y.1⁻¹ ∈ W.toSubgroup.map O.toSubgroup.subtype from kp n y ▸ o.2 y)⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Subgroup.closure (f.range ∪ {κ} : Set _) := ⟨_, rfl⟩
  have hB := hA
  rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure] at hB
  have fa : f.range ≤ A := hB ▸ le_sup_left
  have ka : κ ∈ A := hA ▸ Subgroup.subset_closure (.inr rfl)
  have ca : ∀ e ∈ A, Continuous e := fun e o => Subgroup.closure_induction (k := f.range ∪ {κ}) (p := fun e _ => Continuous e) (by
    rintro _ (⟨s, rfl⟩ | rfl)
    exacts [continuous_induced_rng.2 (((continuous_subtype_val.const_mul s.1).mul_const s.1⁻¹).congr fun y => (hf s y).symm), ck]) continuous_id (fun _ _ _ _ => .comp) (fun e _ u => Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) u) (hA ▸ o)
  have : (f.range.subgroupOf A).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer fa).2 (hB ▸ sup_le Subgroup.le_normalizer ((Subgroup.zpowers_le ..).2 fun e => by
    have k (s s' : S.toSubgroup) (u : s'.1 = c s) : f s' = κ * f s * κ⁻¹ := eq_mul_inv_of_mul_eq (MulEquiv.ext fun y => Subtype.ext (by simp [hf, hκ, u]))
    exact ⟨fun ⟨s, u⟩ => ⟨_, u ▸ k s ⟨_, (cs _ s.2).1⟩ rfl⟩, fun ⟨s, u⟩ => ⟨_, by simpa using (k ⟨_, inv_apply_mem_openSubgroup_of_pq pq S (fun d o => (cs d o).1) _ s.2⟩ s (by simp)).symm.trans u⟩⟩))
  have i (B : Subgroup A) (k : ∀ e : A, (∃ u, ∀ y, e.1 y * (u * y * u⁻¹)⁻¹ ∈ ProPQuotientKernel p ⊤) → e ∈ B) : ¬ p ∣ B.index := by
    refine not_dvd_index_of_sup_zpowers_eq_top (f.range.subgroupOf A) B ⟨κ, ka⟩ (Subgroup.map_injective A.subtype_injective ?_) (k _ ⟨1, fun y => ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun U ⟨u, v, j, w⟩ => ?_, rfl⟩⟩) n0 fun o => ix (o.trans ?_)
    · rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le fa, MonoidHom.map_zpowers, ← MonoidHom.range_eq_map, A.range_subtype]; exact hB.symm
    · have := Nat.finite_of_card_ne_zero (w.trans_ne (pow_ne_zero j (NeZero.ne p)))
      have := QuotientGroup.discreteTopology u
      let r := (QuotientGroup.mk' U).comp Subgroup.topEquiv.symm.toMonoidHom
      exact (QuotientGroup.eq_one_iff _).1 (show r ((κ ^ n) y * (1 * y * 1⁻¹)⁻¹) = 1 by simp [hn _ (.of_card w) r ((IsLocallyConstant.iff_continuous r).2 (QuotientGroup.continuous_mk.comp (continuous_id.subtype_mk _)))])
    have : f.range.subgroupOf A = (f.codRestrict A fun s => fa ⟨s, rfl⟩).range := Subgroup.ext fun e => exists_congr fun s => by rw [Subtype.ext_iff]; rfl
    rw [this, ← Subgroup.index_comap]
    exact Subgroup.index_dvd_of_le fun s o => k _ ⟨⟨s, o⟩, fun y => (congrArg (· ∈ ProPQuotientKernel p ⊤) (mul_inv_eq_one.2 (Subtype.ext (hf s y) : f s y = ⟨s, o⟩ * y * ⟨s, o⟩⁻¹))).mpr (one_mem _)⟩
  obtain ⟨L, a1, a2, a3, a4, a5⟩ := exists_stable_lattice_congr_mod_prime_pow om X.odd sf _ A hA ca i Λ (fun E o => mem_hm_iff_continuous_additive.2 ⟨(l1 E o).1, (l1 E o).2.1⟩) ht (fun E o u => ij E o fun d _ => u d) (fun e o =>
    have := o.symm.imp (fun (u : e = κ) => u ▸ hκ) fun ⟨s, u⟩ => (⟨s, s.2, u ▸ hf s⟩ : ∃ s ∈ S.toSubgroup, ∀ y, (e y).1 = s * y * s⁻¹)
    ⟨fun E u => (l1 E u).2.2 e this, fun E u => (l2 E u).2.2 e this⟩) m0 d
  obtain ⟨N, -, b1, b2, b3⟩ := gg p _ h a b X.odd sf A ⟨ca, fun B k => i B fun e => (k e).2⟩ ⊤ ⊥ L ⟨inferInstance, isClosed_univ, le_top, 0, default, fun G _ _ _ α =>
    ⟨1, ⟨.const 1, fun _ _ => rfl, Subsingleton.elim ..⟩, fun t o => MonoidHom.ext fun y => o.2.1 (Subgroup.mem_top y)⟩⟩ (fun E => ⟨fun (o : E = 0) => o ▸ ⟨zero_mem _, fun _ _ => rfl⟩, fun o => funext fun y => o.2 y trivial⟩) bot_le a1
    fun e o => ⟨fun _ _ => trivial, a2 e o⟩
  have k {d : O.toSubgroup} : d.1 ∈ N.map O.toSubgroup.subtype ↔ d ∈ N := Subgroup.mem_map_iff_mem O.toSubgroup.subtype_injective
  refine ⟨N.map O.toSubgroup.subtype, M.freeProPQuotient_of_subgroupOf ff (Subgroup.map_subtype_le N) ((Subgroup.ext fun _ => k.symm : N = (N.map O.toSubgroup.subtype).subgroupOf O) ▸ b1), ?_, fun d o => ((b2 t).1 a3).2 d (k.1 o), fun E o => ?_, fun e o => ?_⟩
  · rintro _ ⟨d, o, rfl⟩
    exact ⟨⟨_, b3 κ ka d o, hκ d⟩, fun s u => ⟨_, b3 _ (fa ⟨⟨s, u⟩, rfl⟩) d o, hf _ d⟩⟩
  · obtain ⟨G, u, v⟩ := a4 E o
    exact ⟨classMonoidHom ⟨G, a1.1 u⟩, ⟨Subgroup.map_subtype_le N, (mem_hm_iff_continuous_additive.1 (a1.1 u)).1, fun d o => ((b2 G).1 u).2 d (k.1 o)⟩, v⟩
  exact (a5 _ ((b2 fun d => (e d).toAdd).2 ⟨mem_hm_iff_continuous_additive.2 ⟨o.2.1, map_mul e⟩, fun d u => o.2.2 d (k.2 u)⟩)).imp fun E u => ⟨u.1, fun d => (dvd_pow_self _ m0).trans (u.2 d)⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
