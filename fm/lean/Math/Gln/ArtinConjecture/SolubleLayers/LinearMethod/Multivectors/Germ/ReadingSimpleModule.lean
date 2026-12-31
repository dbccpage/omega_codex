import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses.NeatLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTests.Commutation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.EulerLFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EulerProduct.CosetSeries
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Multivectors.GermScalars.ZetaKernelSchur
open Op Op.AdelicRules
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
variable {H : Type} [AddCommGroup H] [Module ℂ H] {e : Module.End ℂ H} {x : H}

theorem exists_factor {V : Type} [AddCommGroup V] [Module ℂ V] (M : Submodule ℂ V) (f g : V →ₗ[ℂ] H) (h : ∀ x ∈ M, f x = 0 → g x = 0) :
    ∃ T : Module.End ℂ H, ∀ x ∈ M, T (f x) = g x := by
  obtain ⟨s, hs⟩ := (Submodule.liftQ _ (f.domRestrict M) le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let q := (f.domRestrict M).ker.liftQ (g.domRestrict M) fun x => h x x.2
  exact ⟨q ∘ₗ s, fun x m => congr_arg q (LinearMap.congr_fun hs (Submodule.Quotient.mk ⟨x, m⟩))⟩

section
variable {G : Type} [Group G] (ρ : Representation ℂ G H) (U : Subgroup G)

variable (e) in
structure IsMean : Prop where
  sum : ∀ x, ∃ (I : Type) (_ : Fintype I) (c : ℂ) (u : I → U), ∑ _ : I, c = 1 ∧ e x = ∑ i, c • ρ (u i) x
  left : ∀ x, ∀ u ∈ U, ρ u (e x) = e x
  right : ∀ x, ∀ u ∈ U, e (ρ u x) = e x

variable {ρ U}
theorem exists_isMean (sm : ∀ x, ∃ V : Subgroup U, V.FiniteIndex ∧ ∀ u ∈ V, ρ u x = x) : ∃ e, IsMean e ρ U := by
  let J := {V : Subgroup U // V.Normal ∧ V.FiniteIndex}
  have i₁ (V : J) := V.2.1
  have i₂ (V : J) := V.2.2
  have i₃ (V : J) := Fintype.ofFinite (U ⧸ V.1)
  obtain ⟨c, hc⟩ : ∃ c : J → ℂ, ∀ V : J, ∑ _ : U ⧸ V.1, c V = 1 := ⟨fun V => (Fintype.card (U ⧸ V.1) : ℂ)⁻¹, by simp⟩
  obtain ⟨m, hm⟩ : ∃ m : J → Module.End ℂ H, ∀ V x, m V x = ∑ q : U ⧸ V.1, c V • ρ q.out x := ⟨fun V => ∑ q : U ⧸ V.1, c V • ρ q.out, by simp⟩
  have inv {V : J} {x} (h : ∀ u ∈ V.1, ρ u x = x) (a b : U) : ρ a (m V (ρ b x)) = m V x := by
    simp only [hm, map_sum, map_smul]
    refine Fintype.sum_equiv ((Equiv.mulLeft (a : U ⧸ V.1)).trans (.mulRight (b : U ⧸ V.1))) _ _ fun q => ?_
    obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul V.1 (a * q.out * b)
    simp only [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at e
    simp [e, h _ v.2]
  have ex (x) : ∃ V : J, ∀ u ∈ V.1, ρ u x = x :=
    let ⟨V, _, h⟩ := sm x; ⟨⟨V.normalCore, inferInstance, inferInstance⟩, fun u k => h u (V.normalCore_le k)⟩
  choose V hV using ex
  have l (x) (a : U) : ρ a (m (V x) x) = m (V x) x := by simpa using inv (hV x) a 1
  have r {V : J} {x} (h : ∀ u ∈ V.1, ρ u x = x) (b : U) : m V (ρ b x) = m V x := by simpa using inv h 1 b
  have eq (W : J) (x) (h : ∀ u ∈ W.1, ρ u x = x) : m (V x) x = m W x := by
    trans m W (m (V x) x)
    · simp only [hm W, l, ← Finset.sum_smul, hc, one_smul]
    · simp only [hm (V x), map_sum, map_smul, r h, ← Finset.sum_smul, hc, one_smul]
  refine ⟨⟨⟨fun x => m (V x) x, fun x y => ?_⟩, fun c x => (eq (V x) _ fun u h => by rw [map_smul, hV x u h]).trans (map_smul ..)⟩,
    fun x => ⟨_, _, _, _, hc _, hm _ x⟩, fun x u h => l x ⟨u, h⟩, fun x u h => (eq (V x) (ρ u x) fun v k => by
      simpa using congr_arg (ρ u) (hV x _ ((i₁ _).conj_mem' v k ⟨u, h⟩))).trans (r (hV x) ⟨u, h⟩)⟩
  have eq := eq ⟨(V x).1 ⊓ (V y).1, inferInstance, inferInstance⟩
  rw [eq x fun u h => hV x u h.1, eq y fun u h => hV y u h.2, eq _ fun u h => by rw [map_add, hV x u h.1, hV y u h.2], map_add]

theorem IsMean.map (h : IsMean e ρ U) (l : Module.End ℂ H) (k : ∀ u : U, l (ρ u x) = l x) : l (e x) = l x := by
  obtain ⟨I, _, c, u, one, eq⟩ := h.sum x
  simp only [eq, map_sum, map_smul, k, ← Finset.sum_smul, one, one_smul]

theorem IsMean.fix (h : IsMean e ρ U) (k : ∀ u ∈ U, ρ u x = x) : e x = x := h.map 1 fun u => k u u.2

theorem ap (ρ : Representation ℂ G H) (a b x) : ρ (a * b) x = ρ a (ρ b x) := by simp

theorem IsMean.orbit (h : IsMean e ρ U) (k : ∀ u ∈ U, ρ u x = x) {g : G} {s : Finset (G ⧸ U)} (hs : ↑s = MulAction.orbit U (g : G ⧸ U)) :
    ∑ q ∈ s, ρ q.out x = s.card • e (ρ g x) := by
  have out (a : G) : ρ (a : G ⧸ U).out x = ρ a x := (QuotientGroup.mk_out_eq_mul U a).elim fun u e => by rw [e, ap, k u u.2]
  refine (h.fix fun u hu => ?_).symm.trans ((map_sum ..).trans (Finset.sum_eq_card_nsmul fun q hq => ?_))
  · refine (map_sum ..).trans (Finset.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U)) (fun q => ?_) fun q _ => QuotientGroup.induction_on q fun a => ?_)
    · simp only [← Finset.mem_coe, hs, ← MulAction.orbit_eq_iff, MulAction.toPerm_apply, MulAction.orbit_smul]
    · rw [out, ← ap, ← out (u * a)]; rfl
  · obtain ⟨u, rfl⟩ := hs.le hq
    rw [← h.right (ρ g x) u u.2, ← ap, ← out (u * g)]; rfl

theorem gelfand {φ : G → H} {Ψ : G → G → H} (t : G → G) (mul : ∀ a b, t (a * b) = t b * t a) (tt : ∀ a, t (t a) = a) (mem : ∀ u : U, t u ∈ U)
    (hφ : ∀ a, φ (t a) = φ a) (hΨ : ∀ a b, Ψ (t a) (t b) = Ψ a b) (inv : ∀ a b, ∀ u ∈ U, Ψ (a * u) b = Ψ a b)
    (sum : ∀ b, ∃ (I : Type) (_ : Fintype I) (c : ℂ) (u : I → U), ∑ _ : I, c = 1 ∧ ∀ a, Ψ a b = ∑ i, c • φ (a * u i * b)) (a b) : Ψ a b = Ψ b a := by
  obtain ⟨I, _, c, u, hc, hu⟩ := sum b
  obtain ⟨J, _, d, v, hd, hv⟩ := sum (t a)
  have : ∑ j, d • Ψ (a * t (v j)) b = ∑ i, c • Ψ (t b * t (u i)) (t a) := by
    simp only [hu, hv, Finset.smul_sum]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_comm, ← hφ]; simp only [mul, tt, mul_assoc]
  simpa only [inv _ _ _ (mem _), ← Finset.sum_smul, hc, hd, one_smul, hΨ] using this

end

variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {w : RamanujanSelberg.Pl K} {ρ : Representation ℂ (FiniteAdelicGeneralLinear₂ K N) H} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)}
  (prod : ∀ T : Set (RamanujanSelberg.Pl K), ∀ u ∈ U, part T u ∈ U) (le : ∀ u ∈ U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N)
include prod

theorem IsMean.mul (h : IsMean e ρ U) (a) {b} (hb : cpt w b = 1) (x) : e (ρ (finitePlaceInclusion₂ w a) (e (ρ b (e x)))) = e (ρ (finitePlaceInclusion₂ w a * b) (e x)) := by
  rw [ap]
  refine h.map (e ∘ₗ ρ (finitePlaceInclusion₂ w a)) fun u => ?_
  rw [LinearMap.comp_apply, ← part_mul_compl {w}ᶜ u.1, compl_compl, ap, ← Cl.apply_comm ρ (Cl.commute_localEmbedding₃ (a := part {w}ᶜ u.1) (by simp) a),
    h.right _ _ (prod _ _ u.2), ← localEmbedding_cpt_eq_part, ← Cl.apply_comm ρ (Cl.commute_localEmbedding₃ hb _), localEmbedding_cpt_eq_part, h.left _ _ (prod _ _ u.2)]; rfl

include le
theorem IsMean.comm (h : IsMean e ρ U) (max : ∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ U) (a v b x) :
    e (ρ (finitePlaceInclusion₂ w a) (e (ρ (finitePlaceInclusion₂ v b) (e x)))) = e (ρ (finitePlaceInclusion₂ v b) (e (ρ (finitePlaceInclusion₂ w a) (e x)))) := by
  obtain n | rfl := ne_or_eq w v
  · rw [h.mul prod _ (cpt_jF_of_ne n _), h.mul prod _ (cpt_jF_of_ne n.symm _), (Cl.commute_localEmbedding₃ (cpt_jF_of_ne n b) a).eq]
  have tr (a x) : e (ρ (finitePlaceInclusion₂ w (StandardTests.it a⁻¹)) (e x)) = e (ρ (finitePlaceInclusion₂ w a) (e x)) := by
    obtain ⟨u, hu, v, hv, eq⟩ := StandardTests.memDoubleCoset_inverseTranspose_inv a⁻¹
    rw [eq, inv_inv, localEmbedding_mul₅, localEmbedding_mul₅, ap, ap, h.right _ _ (max u hu), h.left _ _ (max v hv)]
  refine gelfand (U := RamanujanSelberg.KO w N) (φ := fun a => e (ρ (finitePlaceInclusion₂ w a) (e x))) (Ψ := fun a b => e (ρ (finitePlaceInclusion₂ w a) (e (ρ (finitePlaceInclusion₂ w b) (e x))))) (StandardTests.it ·⁻¹)
    (fun _ _ => by rw [mul_inv_rev, map_mul]) (fun _ => rfl) (fun u => StandardTests.inverseTranspose_mem_maximalCompact u⁻¹.2) (tr · x) (fun _ _ => by simp only [tr])
    (fun a b u hu => by simp only [localEmbedding_mul₅, ap, h.left _ _ (max u hu)]) (fun b => ?_) a b
  obtain ⟨I, _, c, u, one, eq⟩ := h.sum (ρ (finitePlaceInclusion₂ w b) (e x))
  refine ⟨I, ‹_›, c, fun i => ⟨_, le _ (u i).2 w⟩, one, fun a => ?_⟩
  simp only [eq, map_sum, map_smul, localEmbedding_mul₅, localEmbedding_cpt_eq_part, ap]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← part_mul_compl {w}ᶜ (u i).1, compl_compl, ap, ← Cl.apply_comm ρ (Cl.commute_localEmbedding₃ (a := part {w}ᶜ (u i).1) (by simp) a),
    h.right _ _ (prod _ _ (u i).2)]

variable (hU : IsNeat U)

omit prod le in
theorem exists_orb (hU : IsNeat U) (g : FiniteAdelicGeneralLinear₂ K N) : ∃ s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U), ↑s = MulAction.orbit U (g : FiniteAdelicGeneralLinear₂ K N ⧸ U) :=
  (ZetaEulerProduct.finite_orbit hU.isOpen hU.compact g).exists_finset_coe

include hU in
theorem scalar (irr : ρ.IsIrreducible) (sm : ∀ x, IsOpen (Cl.stab ρ x : Set (FiniteAdelicGeneralLinear₂ K N))) (adm : FiniteDimensional ℂ (Representation.invariants (ρ.comp U.subtype)))
    {S T : Set (RamanujanSelberg.Pl K)} (fin : Tᶜ.Finite) (full : ∀ a : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w a ∈ RamanujanSelberg.KO w N) → part T a ∈ U)
    (max : ∀ w ∉ S, ∀ g ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w g ∈ U) (Z : Module.End ℂ H) (st : ∀ x, (∀ u ∈ U, ρ u x = x) → ∀ u ∈ U, ρ u (Z x) = Z x)
    (comm : ∀ w ∈ S, ∀ g (s : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)), ↑s = MulAction.orbit U ((finitePlaceInclusion₂ w g : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ U) → ∀ x, (∀ u ∈ U, ρ u x = x) →
      U ≤ Cl.stab ρ (∑ q ∈ s, ρ q.out x) → Z (∑ q ∈ s, ρ q.out x) = ∑ q ∈ s, ρ q.out (Z x)) : ∃ c : ℂ, ∀ x, (∀ u ∈ U, ρ u x = x) → Z x = c • x := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.compact
  obtain ⟨e, h⟩ := exists_isMean (ρ := ρ) (U := U) fun x =>
    have := ((Cl.stab ρ x).subgroupOf U).quotient_finite_of_isOpen ((sm x).preimage continuous_subtype_val)
    ⟨(Cl.stab ρ x).subgroupOf U, Subgroup.finiteIndex_of_finite_quotient, fun _ => id⟩
  have schur (Z : Module.End ℂ H) (comm : ∀ w g x, e (Z (e (ρ (finitePlaceInclusion₂ w g) (e x)))) = e (ρ (finitePlaceInclusion₂ w g) (e (Z (e x))))) : ∃ c : ℂ, ∀ x, e (Z (e x)) = c • e x := by
    have mem (x) : e x ∈ Representation.invariants (ρ.comp U.subtype) := fun u => h.left x u u.2
    obtain k | _ := subsingleton_or_nontrivial (Representation.invariants (ρ.comp U.subtype))
    · exact ⟨0, fun x => by simp [show e x = 0 from congr_arg Subtype.val (k.elim ⟨_, mem x⟩ 0)]⟩
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((e ∘ₗ Z).restrict fun x _ => mem (Z x))
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    have ex : e x = x := h.fix fun u k => x.2 ⟨u, k⟩
    obtain ⟨E, hE⟩ : ∃ E : Submodule ℂ H, ∀ y, y ∈ E ↔ ∀ g, e (Z (e (ρ g y))) = c • e (ρ g y) :=
      ⟨⨅ g, (LinearMap.eqLocus (e ∘ₗ Z ∘ₗ e) (c • e)).comap (ρ g), fun _ => Submodule.mem_iInf _⟩
    suffices x.1 ∈ E from ⟨c, fun y => by
      simpa using (hE y).1 (Cl.mem_of_irr irr E (by simp +contextual only [hE, ← ap, implies_true]) this (by simpa using hx.2) y) 1⟩
    refine (hE _).2 fun g => ?_
    obtain ⟨R, fin, m⟩ : ∃ R : Set (RamanujanSelberg.Pl K), R.Finite ∧ part Rᶜ g ∈ U := ⟨_, fin.union (ZetaEigenvalues.eventually_cpt g), by
      rw [Set.compl_union, compl_compl, compl_compl, ← part_part]
      exact full _ fun w => by rw [cpt_part]; split_ifs with k; exacts [k, one_mem _]⟩
    rw [← ex, ← part_mul_compl R g, ap, h.left _ _ m]
    clear m
    induction R, fin using Set.Finite.induction_on with
    | empty => simpa [ex] using congr_arg Subtype.val hx.apply_eq_smul
    | insert n _ ih => rw [Set.insert_eq, part_union (by simpa), ← localEmbedding_cpt_eq_part, ← h.mul prod _ (by simp [n]), comm, ih, map_smul, map_smul]
  refine (schur Z fun w g x => ?_).imp fun c k x hx => by simpa only [h.fix hx, h.fix (st x hx)] using k x
  by_cases hw : w ∈ S
  · obtain ⟨s, hs⟩ := exists_orb hU (finitePlaceInclusion₂ w g)
    have := comm w hw g s hs _ (h.left x) fun u k => show ρ u _ = _ by rw [h.orbit (h.left x) hs, map_nsmul, h.left _ u k]
    rw [h.orbit (h.left x) hs, h.orbit (st _ (h.left x)) hs, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at this
    simp only [h.fix (st _ (h.left _))]
    exact smul_right_injective H (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hs.ge (MulAction.mem_orbit_self _)))) this
  · obtain ⟨c, hc⟩ := schur (ρ (finitePlaceInclusion₂ w g)) (h.comm prod le (max w hw) g)
    simp only [hc, map_smul]

end ArtinSoluble.L.Multivectors.GermScalars.ZetaKernelSchur
