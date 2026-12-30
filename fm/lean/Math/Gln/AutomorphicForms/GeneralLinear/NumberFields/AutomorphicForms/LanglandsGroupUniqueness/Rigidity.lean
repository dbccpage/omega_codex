import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ClosureOfPowers

open Filter Topology Matrix MeasureTheory Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.RigidP

theorem central (h1 : St_char) (K : Cpt) [ConnectedSpace K] (z : K) (h : ∀ x y, Commute (z * x * z⁻¹ * x⁻¹) y) (x : K) : z * x * z⁻¹ * x⁻¹ = 1 := by
  refine isConj_one_left.1 ((h1 K).2.2.1 _ _ fun f hf => ?_)
  induction ((h1 K).1 f).1 hf using AddSubmonoid.closure_induction with
  | zero => rfl
  | add f f' m m' e e' => rw [Pi.add_apply, Pi.add_apply, e (((h1 K).1 f).2 m), e' (((h1 K).1 f').2 m')]
  | mem f m =>
    obtain ⟨d, ρ, i, rfl⟩ := m
    have := isPreconnected_univ.constant_of_mapsTo (f := fun x => tr ρ (z * x * z⁻¹ * x⁻¹)) (Polynomial.nthRoots d ((d : ℂ) ^ d)).toFinset.finite_toSet.isDiscrete
      (hf.continuous.comp (by fun_prop)).continuousOn (fun x _ => by
        obtain ⟨c, e⟩ := i.2 (mats ρ (z * x * z⁻¹ * x⁻¹)) fun y _ => (h x y).map (mats ρ)
        have : (detMonoidHom.comp (mats ρ)).toHomUnits (z * x * z⁻¹ * x⁻¹) = 1 := by simp only [map_mul, map_inv]; simp
        have : (mats ρ (z * x * z⁻¹ * x⁻¹)).det = 1 := congrArg Units.val this
        rw [e, det_smul, det_one, Fintype.card_fin, mul_one] at this
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots i.1]
        simp only [tr, ← mats_apply, e]
        simp [mul_pow, this]) (Set.mem_univ x) (Set.mem_univ 1)
    simpa using this

theorem isLie_quot (K : Cpt) {d} (ρ : Rep K d) : IsLie (K ⧸ componentMapKernel ρ) :=
  .of_injective (desc _ ρ le_rfl).toMonoidHom (desc _ ρ le_rfl).continuous (QuotientGroup.kerLift_injective ρ.toMonoidHom)

theorem inner (h24 : St_inner) (K : Cpt) [ConnectedSpace K] (b : K →ₜ* K) (h : ∀ g, IsConj g (b g)) : ∃ y, ∀ g, b g = y * g * y⁻¹ := by
  obtain ⟨O, hO⟩ := (𝓝 (1 : K)).exists_antitone_basis
  have (n : ℕ) : ∃ y, ∀ g, (b g)⁻¹ * (y * g * y⁻¹) ∈ O n := by
    obtain ⟨d, ρ, l⟩ := exists_small K (hO.mem n)
    have := isLie_quot K ρ
    obtain ⟨y, hy⟩ := h24.2 (K.quot (componentMapKernel ρ) (isClosed_continuousHomKer ρ)) (desc _ ((proj (componentMapKernel ρ)).comp b) fun g m => by
      obtain ⟨y, e⟩ := isConj_iff.1 (h g)
      exact (QuotientGroup.eq_one_iff _).2 (e ▸ Subgroup.Normal.conj_mem inferInstance g m y)) fun g => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      exact (QuotientGroup.mk' _).map_isConj (h g)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨y, fun g => l (QuotientGroup.eq.1 (hy g))⟩
  choose y hy using this
  obtain ⟨z, φ, m, t⟩ := CompactSpace.tendsto_subseq y
  refine ⟨z, fun g => inv_mul_eq_one.1 (tendsto_nhds_unique ?_ ((hO.tendsto fun n => hy n g).comp m.tendsto_atTop))⟩
  exact ((t.mul_const g).mul t.inv).const_mul _

end RigidP
open RigidP
theorem s_rigid (h1 : St_char) (h24 : St_inner) : St_rigid := by
  intro G Γ γ gen o
  have : ConnectedSpace (componentMapKernel γ) := isConnected_iff_connectedSpace.1 o.2
  refine ⟨fun z zk h => ⟨zk, fun x xk => ?_⟩, fun a h => ?_⟩
  · have := congrArg Subtype.val (central h1 (G.sub _ (isClosed_continuousHomKer γ)) ⟨z, zk⟩ (fun x y => Subtype.ext ((h x x.2).2 y y.2).symm) ⟨x, xk⟩)
    exact (commutatorElement_eq_one_iff_mul_comm.1 this).symm
  have one g : ∃ y ∈ componentMapKernel γ, a g = y * g * y⁻¹ := by
    have d := gen.dense.preimage (γ.toMonoidHom.isOpenMap_of_sigmaCompact o.1 γ.continuous)
    have : closure (γ ⁻¹' ProcyclicCentralizerElements Γ) ⊆ Prod.fst '' {p : G × G | γ p.2 = 1 ∧ a p.1 = p.2 * p.1 * p.2⁻¹} := closure_minimal (fun x k => by
      obtain ⟨y, e⟩ := isConj_iff.1 (h x).2
      have := (h x).1
      rw [← e, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at this
      obtain ⟨z, zk, c, cc, rfl⟩ := StrongP.split (k 1 (γ y) one_pos (by rwa [pow_one]))
      exact ⟨(x, z), ⟨zk, by rw [← e, mul_assoc z, cc.eq]; group⟩, rfl⟩)
      (((isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) (by fun_prop))).isCompact.image continuous_fst).isClosed
    obtain ⟨p, e, rfl⟩ := this (d g)
    exact ⟨p.2, e⟩
  obtain ⟨y, hy⟩ := inner h24 (G.sub _ (isClosed_continuousHomKer γ)) ⟨((a : G →* G).comp (componentMapKernel γ).subtype).codRestrict _ fun x => (h x).1.trans x.2,
    (a.continuous.comp continuous_subtype_val).subtype_mk _⟩ fun x => by
      obtain ⟨y, k, e⟩ := one x
      exact isConj_iff.2 ⟨⟨y, k⟩, Subtype.ext e.symm⟩
  obtain ⟨y, yk⟩ := y
  have hy g (k : g ∈ componentMapKernel γ) : a g = y * g * y⁻¹ := congrArg Subtype.val (hy ⟨g, k⟩)
  refine ⟨one, y, yk, fun g => ⟨hy g, by simp [(h g).1, mem_continuousHomKer_iff.1 yk], fun t k => ?_⟩⟩
  have n : (componentMapKernel γ).Normal := inferInstance
  have k1 := n.conj_mem' t k y
  have e := hy _ (n.conj_mem' _ k1 g)
  rw [map_mul, map_mul a g⁻¹, map_inv, hy _ k1] at e
  calc _ = a g * ((a g)⁻¹ * (y * (y⁻¹ * t * y) * y⁻¹) * a g) * (y * g * y⁻¹)⁻¹ := by group
    _ = _ := by rw [e]; group
end GeneralLinearForms.Unique
