import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part10
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionLimitTower Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [hp : Fact p.Prime] {K κ Q E : Type} [Field K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group Q] [TopologicalSpace Q] [Pf Q] [Group E]
variable (p) in
def IsCurveAtPlace (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ)) : Prop := ∃ (L κ' : Type) (_ : Field L) (_ : Algebra ℚ_[p] L) (_ : Field κ') (_ : Algebra L κ') (ι : κ →+* κ'), FiniteDimensional ℚ_[p] L ∧ IsAlgClosure L κ' ∧
  (∀ a : K, ι (algebraMap K κ a) ∈ (algebraMap L κ').range) ∧ IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ' ≃ₐ[L] κ') c => ∃ e, (∀ y, ι (π e y) = σ (ι y)) ∧ ∀ x, j (c x) = e * j x * e⁻¹
theorem exists_local_model_at_place (p2 : p ≠ 2) {𝓘} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (ps : Function.Surjective π) (pk : π.ker = j.range) (v : IsCurveAtPlace p 𝓘 j π) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (PadicAlgCl p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (PadicAlgCl p) Ω) (C : _) (h : Ge M →* Q) (ι : κ →+* PadicAlgCl p), IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ Lo ι h j π := by
  classical
  obtain ⟨L, A, _, _, _, _, ι₀, fd, ac, hK, W, _, _, _, M, C, θ, h, mc, cm⟩ := v
  have := IsAlgClosure.isAlgClosed L (K := A)
  let _ : Algebra A W := θ.toRingHom.toAlgebra
  have : IsScalarTower L A W := .of_algebraMap_eq fun x => (θ.commutes x).symm
  let l : L →ₐ[ℚ_[p]] PadicAlgCl p := IsAlgClosed.lift
  let _ : Algebra L (PadicAlgCl p) := l.toRingHom.toAlgebra
  let ι : A →ₐ[L] PadicAlgCl p := IsAlgClosed.lift
  obtain ⟨t, ht⟩ := mc.1.1
  have : CharZero L := l.toRingHom.charZero
  obtain ⟨C₁, ρ, mc₁, hρ⟩ := AbsoluteGenusZero.change_of_constants_adjoin (k' := A) mc ht
  obtain ⟨F, _, _, _, J, hJ, cv, -⟩ := AbsoluteGenusZero.exists_constant_extension_trdeg_one (K := W) ι.toRingHom
  have e₁ := (AbsoluteGenusZero.adjoin_image_adjoin ι.toRingHom J hJ (t : Set W)).symm
  have cv₁ : Cv (adjoin (PadicAlgCl p) (J '' t)) ∅ := e₁ ▸ cv _ ⟨mc₁.1.1, mc₁.1.2.1, mc₁.1.2.2.1, mc₁.1.2.2.2.1, Set.finite_empty⟩
  have : CharZero A := ι.toRingHom.charZero
  obtain ⟨n, C', hn, mc'⟩ := AbsoluteGenusZero.markedGroupConstantExtension_holds p A W F Q ι.toRingHom J _ _ C₁ _ _ p2 hJ mc₁ cv₁ e₁
  obtain ⟨β, hβ⟩ := fg_top ℚ_[p] L
  have := mc.1.2.2.2.1
  have : IsAlgClosure M W := ⟨‹_›, ‹_›⟩
  refine ⟨F, _, _, ‹_›, _, C', _, ι.toRingHom.comp ι₀, mc', (t ∪ β.image (algebraMap L W)).image J, fun γ f c => ?_⟩
  obtain ⟨σ, hσ⟩ := AbsoluteGenusZero.f0_res (K := ℚ_[p]) (algebraMap (PadicAlgCl p) F) γ c
  have f1 : ∀ z ∈ t, γ (J z) = J z := fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hz))
  have jc : ∀ c : ℚ_[p], J (algebraMap L W (algebraMap _ _ c)) = algebraMap _ F (algebraMap _ (PadicAlgCl p) c) := fun c =>
    (congrArg J (θ.commutes _).symm).trans ((hJ _).trans (congrArg _ ((ι.commutes _).trans (l.commutes c))))
  obtain ⟨s, hs⟩ := AbsoluteGenusZero.f0_res (K := M) J γ fun x => em_eq (k := L) (γ.toRingHom.comp J) J (fun d =>
    em_eq (k := ℚ_[p]) ((γ.toRingHom.comp J).comp (algebraMap L W)) (J.comp (algebraMap L W)) (fun a => (congrArg γ (jc a)).trans ((c a).trans (jc a).symm))
      (fun z hz => f _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))) (hβ.ge trivial : d ∈ _)) f1 (ht.ge x.2)
  obtain ⟨τ, hτ⟩ := AbsoluteGenusZero.f0_res (K := L) θ.toRingHom s.toRingEquiv fun x => (congrArg s (θ.commutes x)).trans ((s.commutes (algebraMap L M x)).trans (θ.commutes x).symm)
  obtain ⟨g, hg⟩ := AbsoluteGenusZero.f0_res (K := K) ι₀ τ.toRingEquiv fun x => by obtain ⟨y, o⟩ := hK x; exact o ▸ τ.commutes y
  obtain ⟨e, rfl⟩ := ps g
  choose r hr using fun x => pk.le (π.normal_ker.conj_mem _ (pk.ge ⟨x, rfl⟩) e)
  obtain ⟨q, hq⟩ := cm s τ r hτ ⟨e, hg, hr⟩
  refine ⟨j q * e, ⟨σ.toRingEquiv, fun c => (hσ c).symm, fun y => (algebraMap _ F).injective ?_⟩, fun u => ?_⟩
  · rw [map_mul, show π (j q) = 1 from pk.ge ⟨q, rfl⟩, one_mul]
    exact (hJ _).symm.trans ((congrArg J ((congrArg θ (hg y)).trans (hτ _))).trans ((hs _).trans ((congrArg γ (hJ _)).trans (hσ _).symm)))
  obtain ⟨v, w⟩ := exists_galois_conj_adjoin γ σ.toRingEquiv (fun c => (hσ c).symm) (Set.forall_mem_image.2 f1) u
  refine ⟨v, w, ?_⟩
  show j (h _) = _ * j (h _) * _
  rw [hq (ρ (n u)) _ (eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z => J.injective ?_)), map_mul, map_mul, map_inv, hr]
  · group
  simp only [AlgEquiv.mul_apply, hρ, hn, hs]
  exact w _
omit [Pf Q] in
theorem padicLine_mem_closed_of_generator_mem (c : Multiplicative ℤ_[p] →ₜ* Q) (H : Subgroup Q) (o : IsClosed (H : Set Q)) (m : c (ofAdd 1) ∈ H) (t) : c t ∈ H :=
  PadicInt.denseRange_intCast.induction_on (p := fun a => c (ofAdd a) ∈ H) t.toAdd (o.preimage (c.continuous.comp continuous_ofAdd)) fun k => by
    rw [← zsmul_one, ofAdd_zsmul, map_zpow]; exact zpow_mem m k
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem genus_one_of_curve_model {n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 n Q) {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] [IsAlgClosed Ω] {M : IntermediateField (PadicAlgCl p) Ω} {C} {h : Ge M →* Q}
    (b : IsHyperbolicCurveProGroup p {p} (insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}) M C h) : A.G1 M := by
  have := b.1.2.2.2.1
  have := compactSpace_Ge M
  rw [A.G1, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.1]
  refine ⟨fun o => ?_, Subgroup.commutator_le.2 fun u _ w _ => Subgroup.mem_sInf.2 fun N hN => ?_⟩
  · obtain ⟨t, ⟨t0, t1, -, t2⟩, -⟩ := S.univ (Multiplicative (ZMod p)) (.of_card (n := 1) (by rw [pow_one]; exact Nat.card_zmod p)) (fun _ => ofAdd 1) (fun _ => 1) (fun _ => 1) (by simp [CuspidalExtension.rel])
    obtain ⟨s, e⟩ := b.2.2.1 (S.a 0)
    refine one_ne_zero (ofAdd_eq_one.1 ((t1 0).symm.trans (e ▸ Subgroup.mem_sInf.1 (o.ge trivial : s ∈ _) (t.comp h).ker ⟨inferInstance, (t0 {1}).preimage b.2.1, fun q c d => ?_, fun V v _ u i => ?_⟩)))
    · rw [Subgroup.index_ker] at d
      exact (Nat.prime_dvd_prime_iff_eq c hp.1).1 (d.trans ((Subgroup.card_subgroup_dvd_card _).trans (Nat.card_zmod p).dvd))
    obtain e | ⟨k, q, e⟩ := b.2.2.2.2.2.ge ⟨V, v, rfl⟩
    · exact (congrArg t (e.le ⟨u, i, rfl⟩)).trans t.map_one
    obtain ⟨a, e⟩ := e.le ⟨u, i, rfl⟩
    exact show h u ∈ t.ker from e ▸ t.normal_ker.conj_mem _ (padicLine_mem_closed_of_generator_mem _ _ (t0.isClosed_fiber 1) (t2 k) a) q
  have := hN.1
  have : DiscreteTopology (Ge M ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨t, ht, o⟩ := as_lift h (QuotientGroup.mk' N) b.2.1 b.2.2.1 QuotientGroup.continuous_mk fun δ e =>
    (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (b.2.2.2.1.le e) N ⟨hN.1, hN.2.1, hN.2.2.1, fun V v _ => hN.2.2.2 V v id⟩)
  have c1 : ∀ i, t (S.c i (ofAdd 1)) = 1 := fun i => by
    obtain ⟨V, v, e⟩ := b.2.2.2.2.2.le (.inr ⟨i, 1, rfl⟩)
    obtain ⟨u, i, e⟩ := e.le ⟨ofAdd 1, rfl⟩
    simpa using (congrArg t e).symm.trans ((o u).trans ((QuotientGroup.eq_one_iff _).2 (hN.2.2.2 V v id u i)))
  have c2 : Commute (t (S.a 0)) (t (S.b 0)) := show _ * _ = _ * _ by
    have := congrArg t S.one
    simpa [CuspidalExtension.rel, map_list_prod, Function.comp_def, c1, mul_inv_eq_iff_eq_mul] using this
  have c3 : ∀ y, Commute y (t (S.a 0)) → Commute y (t (S.b 0)) → ∀ x, Commute y (t x) := fun y a b x => Subgroup.mem_centralizer_iff.1 (CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ S ((Subgroup.centralizer {y}).comap t) ((isClosed_discrete (Subgroup.centralizer {y} : Set (Ge M ⧸ N))).preimage ht)
    (fun i => Subsingleton.elim 0 i ▸ by rintro _ rfl; exact a) (fun i => Subsingleton.elim 0 i ▸ by rintro _ rfl; exact b) (fun i => Subgroup.mem_comap.2 (c1 i ▸ one_mem _)) x) y rfl
  refine (QuotientGroup.eq_one_iff _).1 ((o _).symm.trans ?_)
  rw [map_commutatorElement, map_commutatorElement]
  exact (c3 _ (c3 _ (.refl _) c2 _).symm (c3 _ c2.symm (.refl _) _).symm _).commutator_eq
variable [TopologicalSpace E] [Pf E] {χ : (κ ≃ₐ[K] κ) →* ℤ_[p]ˣ} {g n : ℕ} {𝓘 : Set (Set Q)}
omit [IsAlgClosure K κ] in
theorem cusp_union_conj_stable (M : CuspidalExtension.Mx χ g n Q E) (h : 𝓘 = insert {1} {H | ∃ i q, H = Set.range fun t => q * M.S.c i t * q⁻¹}) (e : E) : ∀ y ∈ ⋃₀ 𝓘, ∃ z ∈ ⋃₀ 𝓘, M.j z = e * M.j y * e⁻¹ := by
  choose r hr using fun x => (M.ex (e * M.j x * e⁻¹)).1 (by simp [(M.ex _).2 ⟨x, rfl⟩])
  subst h
  rintro _ ⟨_, rfl | ⟨i, q, rfl⟩, m⟩
  · exact ⟨1, ⟨_, .inl rfl, rfl⟩, by simp [Set.mem_singleton_iff.1 m]⟩
  obtain ⟨t, rfl⟩ := m
  obtain ⟨k, a⟩ := (M.mark e r hr).1 i
  obtain ⟨w, a⟩ := isConj_iff.1 a
  obtain ⟨s, b⟩ := padicLine_mem_closed_of_generator_mem (M.S.c i) ((M.j.toMonoidHom.comp ((MulAut.conj w).toMonoidHom.comp (M.S.c k).toMonoidHom)).range.comap ((MulAut.conj e).toMonoidHom.comp M.j.toMonoidHom))
    ((isCompact_range (show Continuous fun s => M.j (w * M.S.c k s * w⁻¹) by fun_prop)).isClosed.preimage (show Continuous fun x => e * M.j x * e⁻¹ by fun_prop)) ⟨_, (congrArg M.j a).trans (hr _)⟩ t
  refine ⟨_, ⟨_, .inr ⟨k, r q * w, rfl⟩, s, rfl⟩, ?_⟩
  replace b : M.j (w * M.S.c k s * w⁻¹) = e * M.j (M.S.c i t) * e⁻¹ := b
  simp only [map_mul, map_inv, hr] at b ⊢
  rw [mul_inv_rev, mul_assoc _ (M.j w), ← mul_assoc, mul_assoc _ _ (M.j w)⁻¹, b]
  group
theorem geometric_iff_motivic_genus_one (gt : T.GenusOneTheorem) [NumberField K] (p2 : p ≠ 2) (M : CuspidalExtension.Mx χ 1 (n + 1) Q E) (h : 𝓘 = insert {1} {H | ∃ i q, H = Set.range fun t => q * M.S.c i t * q⁻¹}) (v : IsCurveAtPlace p 𝓘 M.j.toMonoidHom M.π.toMonoidHom) :
    IsHyperbolicCurveArithmeticGroup p {p} 𝓘 M.j.toMonoidHom M.π.toMonoidHom ↔ A.CompletedCyclicLayersMotivic p 𝓘 M.j.toMonoidHom M.π.toMonoidHom := by
  obtain ⟨Ω, _, _, _, N, C, f, ι, mc, lo⟩ := exists_local_model_at_place p2 M.surj (Subgroup.ext M.ex) v
  exact gt p Ω Q N C n _ f 𝓘 p2 (A.P.isFreeProPOn_of_surfaceGroup_with_cusp M.S (Fintype.equivOfCardEq (by simp))) mc K κ E ι _ _ M.j.continuous M.inj M.π.continuous M.surj (Subgroup.ext M.ex) (cusp_union_conj_stable M h) lo ‹_› (genus_one_of_curve_model M.S (h ▸ mc))
end ProPGrothendieck.MotivicMarkedExtensions
