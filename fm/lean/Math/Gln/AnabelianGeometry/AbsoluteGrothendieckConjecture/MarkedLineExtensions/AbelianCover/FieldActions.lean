import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
open scoped IntermediateField
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}
  {κ : E →* MulAut F1} {Mf : Type} [Field Mf] [Algebra (Qb p) Mf] {b : Fin n' → Place (Qb p) Mf}
  {am : Gam pr p ι →* RingAut Mf}

def StabilisesValuationSubring {KK : Type} [Field KK] (a1 : F1 →* RingAut KK) (O : ValuationSubring KK) (d : F1) : Prop :=
  ∀ z : KK, z ∈ O ↔ a1 d z ∈ O

structure Fd {KK : Type} [Field KK] [Algebra Mf KK] [Algebra (Qb p) KK] (q : Uab pr M →* F1) (κ : E →* MulAut F1)
    (y1 : Fin n' → F1) (b : Fin n' → Place (Qb p) Mf) (ac : Gam pr p ι →* RingAut KK) (a1 : F1 →* RingAut KK)
    (am : Gam pr p ι →* RingAut Mf) : Prop where
  one : ∀ (g : Gam pr p ι) (u : Uab pr M), (g : E × padicAbsGaloisGroup p).2 = 1 → (g : E × padicAbsGaloisGroup p).1 = u → ac g = a1 (q u)
  cj : ∀ (g : Gam pr p ι) (d : F1) (z : KK), ac g (a1 d z) = a1 (κ (g : E × padicAbsGaloisGroup p).1 d) (ac g z)
  res : ∀ (g : Gam pr p ι) (z : Mf), ac g (algebraMap Mf KK z) = algebraMap Mf KK (am g z)
  semi : ∀ g : Gam pr p ι, Semi p (prG pr p ι g) (am g : Mf ≃+* Mf)
  inj : Function.Injective a1
  fix : ∀ z : KK, (∀ d : F1, a1 d z = z) ↔ ∃ w : Mf, algebraMap Mf KK w = z
  ex : ∀ V : Place (Qb p) Mf, ∃ O : Place (Qb p) KK, O.1.comap (algebraMap Mf KK) = V.1
  tr : ∀ O O' : Place (Qb p) KK, O.1.comap (algebraMap Mf KK) = O'.1.comap (algebraMap Mf KK) →
    ∃ d : F1, ∀ z : KK, z ∈ O.1 ↔ a1 d z ∈ O'.1
  st : ∀ O : Place (Qb p) KK, ∃ V : Place (Qb p) Mf, O.1.comap (algebraMap Mf KK) = V.1 ∧
    ((∀ c : Fin n', b c ≠ V) → ∀ d : F1, StabilisesValuationSubring a1 O.1 d → d = 1) ∧
    ∀ c : Fin n', V = b c → ∃ t : F1, ∀ d : F1, StabilisesValuationSubring a1 O.1 d ↔ d ∈ Cyc (t * y1 c * t⁻¹)

variable {π1 : ClassGroupPTorsion.GaM Mf →* F1} {κ' : Gam pr p ι →* MulAut F1} {ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)}
  {a1 : F1 →* RingAut (KernelFixedField₃ π1)}

theorem fd_kap (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Kap pr p ι M q κ') (g : Gam pr p ι) :
    κ' g = κ (g : E × padicAbsGaloisGroup p).1 := by
  ext d
  obtain ⟨u, rfl⟩ := hC.onto d
  rw [hκ]
  exact (h g u _ rfl).symm

theorem fd_one (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (h : Kap pr p ι M q κ')
    (hD : IsInducingFieldAction p pr ι ρ1 π1 κ' ac) (hπ : Function.Surjective π1) (ha : Acts π1 a1) (g : Gam pr p ι) (u : Uab pr M)
    (h2 : (g : E × padicAbsGaloisGroup p).2 = 1) (h1 : (g : E × padicAbsGaloisGroup p).1 = u) : ac g = a1 (q u) := by
  obtain ⟨γ, hγ⟩ := hπ (q u)
  refine RingEquiv.ext fun z => Subtype.ext ?_
  rw [← hγ, ha γ z]
  refine hD.2.1 g (RingEquiv.refl Mf) γ.toRingEquiv (fun c => ?_) ⟨fun w => γ.commutes w, fun δ δ' hδ => ?_⟩ z
  · rw [show prG pr p ι g = 1 from h2]
    rfl
  · have h3 : δ' * γ = γ * δ := AlgEquiv.ext hδ
    rw [fd_kap hC hκ h, h1, conjugationAction_coe_eq_conj hC hκ, ← hγ, ← map_mul, ← h3, map_mul, mul_inv_cancel_right]

theorem fieldAction_conj_compatible (hD : IsInducingFieldAction p pr ι ρ1 π1 κ' ac) (hπ : Function.Surjective π1) (ha : Acts π1 a1) (g : Gam pr p ι)
    (d : F1) (z : KernelFixedField₃ π1) : ac g (a1 d z) = a1 (κ' g d) (ac g z) := by
  obtain ⟨ψ, Ψ, h1, h2⟩ := hD.1 g
  have h3 := hD.2.1 g ψ Ψ h1 h2
  obtain ⟨γ, rfl⟩ := hπ d
  let γ' : ClassGroupPTorsion.GaM Mf := AlgEquiv.ofRingEquiv (f := (Ψ.symm.trans γ.toRingEquiv).trans Ψ) fun w => by
    obtain ⟨v, rfl⟩ := ψ.surjective w
    show Ψ (γ (Ψ.symm _)) = _
    rw [← h2.1, Ψ.symm_apply_apply, γ.commutes]
  have h4 : ∀ w, γ' (Ψ w) = Ψ (γ w) := fun w => by
    show Ψ (γ (Ψ.symm _)) = _
    rw [Ψ.symm_apply_apply]
  refine Subtype.ext ?_
  rw [← h2.2 γ γ' h4, ha γ', h3, h3, ha γ, h4]

theorem fd_am (hD : IsInducingFieldAction p pr ι ρ1 π1 κ' ac) : ∃ am : Gam pr p ι →* RingAut Mf,
    (∀ (g : Gam pr p ι) (z : Mf), ac g (algebraMap Mf (KernelFixedField₃ π1) z) = algebraMap Mf (KernelFixedField₃ π1) (am g z)) ∧
    ∀ g : Gam pr p ι, Semi p (prG pr p ι g) (am g : Mf ≃+* Mf) := by
  choose ψ Ψ h1 h2 using hD.1
  have h3 : ∀ (g : Gam pr p ι) (z : Mf), ac g (algebraMap Mf (KernelFixedField₃ π1) z) = algebraMap Mf (KernelFixedField₃ π1) (ψ g z) :=
    fun g z => Subtype.ext ((hD.2.1 g _ _ (h1 g) (h2 g) _).trans ((h2 g).1 z))
  refine ⟨MonoidHom.mk' ψ fun g g' => RingEquiv.ext fun z => (algebraMap Mf (KernelFixedField₃ π1)).injective ?_, h3, h1⟩
  rw [← h3, map_mul]
  show ac g (ac g' _) = algebraMap Mf (KernelFixedField₃ π1) (ψ g (ψ g' z))
  rw [h3, h3]

theorem fd_cont [CompactSpace E] [TotallyDisconnectedSpace E] (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb)
    (hκ : IsConjugationAction q κ) (h : Kap pr p ι M q κ') (hD : IsInducingFieldAction p pr ι ρ1 π1 κ' ac) (z : KernelFixedField₃ π1) :
    IsOpen {g : Gam pr p ι | ac g z = z} := by
  obtain ⟨N, U, hN, hU, h1⟩ := hD.2.2 z
  obtain ⟨N1, W, -, hN1, hW, h2, h3, h4⟩ := exists_open_neighbourhoods_local_restriction hm hC hN N.one_mem
  refine Subgroup.isOpen_mono (H₁ := (N1.prod (U ⊓ W)).subgroupOf (Gam pr p ι))
    (H₂ := (MulAction.stabilizer (RingAut (KernelFixedField₃ π1)) z).comap ac) (fun e he => ?_)
    ((hN1.prod (hU.inter hW)).preimage continuous_subtype_val)
  let τ : G1 := ⟨_, h3 he.2.2⟩
  obtain ⟨h5, h6⟩ := h2 _ (gm_ker (e * (⟨_, hC.so τ⟩ : Gam pr p ι)⁻¹) (mul_inv_cancel _))
    (mul_mem he.1 (inv_mem (h4 τ he.2.2)))
  refine h1 e τ _ h6 he.2.1 rfl fun y => ?_
  rw [← conjugationAction_coe_eq_conj hC hκ, ← conjugationAction_section_eq hC hκ, fd_kap hC hκ h]
  simp

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
