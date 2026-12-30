import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.PartitionExistence
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.FormOfCochain
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.ExteriorDerivative
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.LocallyFiniteSums
import Gln.ArtinConjecture.GaloisFields.Topology.ComponentFans.LocallyFiniteFan
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.CompactTruncation
import Gln.ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CapSurjectivity
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGaloisProofs.WhitneyFormSplit (WhF LocallyFiniteFormSums)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

structure Dat (ε t : ℝ) where
  φ : PartitionOfUnityIndex K N → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ
  p : PartitionOfUnityIndex K N → FiniteAdelicGeneralLinear₂ K N → X.H
  P : Part X ε t φ p
  Wh : (PartitionOfUnityIndex K N → X.H → ℝ) → ∀ n : ℕ, (Fin (n + 1) → PartitionOfUnityIndex K N) → X.H → X.H [⋀^Fin n]→L[ℝ] ℝ
  smooth : ∀ a n i, ContDiffOn ℝ ∞ (Wh (fun j x => φ j x a) n i) X.cone
  supp : ∀ a n i, ∀ x ∈ X.cone, Wh (fun j x => φ j x a) n i x ≠ 0 → ∀ k, ∀ V ∈ 𝓝 x, ∃ y ∈ V, φ (i k) y a ≠ 0
  deg0 : ∀ a i, ∀ x ∈ X.cone, ∀ v, Wh (fun j x => φ j x a) 0 i x v = φ (i 0) x a
  d : ∀ a n i, ∀ x ∈ X.cone, ∀ v, extDeriv (Wh (fun j x => φ j x a) n i) x v =
    ∑ᶠ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * Wh (fun j x => φ j x a) (n + 1) (Fin.insertNth k g i) x v
  basic : ∀ a n i, ∀ x ∈ X.cone, ∀ v k, v k = x → Wh (fun j x => φ j x a) n i x v = 0
  nat : ∀ a a' (A : X.H →L[ℝ] X.H) (π : PartitionOfUnityIndex K N → PartitionOfUnityIndex K N), (∀ x ∈ X.cone, A x ∈ X.cone) →
    (∀ g, ∀ x ∈ X.cone, φ (π g) (A x) a' = φ g x a) → ∀ n i, ∀ x ∈ X.cone, ∀ v,
      Wh (fun j x => φ j x a') n (π ∘ i) (A x) (fun k => A (v k)) = Wh (fun j x => φ j x a) n i x v

theorem dat_ex (hS : X.Std) {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 3) (ht : 0 ≤ t) : Nonempty (Dat X ε t) := by
  obtain ⟨φ, p, P⟩ := part_ex X hS hε hε1 ht
  obtain ⟨Wh, h1, h2⟩ := ArtinGaloisProofs.WhitneyFormSplit.whitneyFormProperties_holds X.H (PartitionOfUnityIndex K N)
  have hg : ∀ a, ArtinGaloisProofs.WhitneyFormSplit.Good X.cone (fun j x => φ j x a) := fun a =>
    ⟨fun i => P.smooth i a, fun x hx => P.locfin x hx a, fun x hx => P.sum x hx a⟩
  have ho := ArtinGaloisProofs.StabilizerFiniteness.cone_open X
  exact ⟨⟨φ, p, P, Wh, fun a => (h1 _ ho _ (hg a)).1, fun a => (h1 _ ho _ (hg a)).2.1,
    fun a => (h1 _ ho _ (hg a)).2.2.1, fun a => (h1 _ ho _ (hg a)).2.2.2.1,
    fun a => (h1 _ ho _ (hg a)).2.2.2.2 fun g x hx =>
      ArtinGaloisProofs.WhitneyFormSplit.euler (P.smooth g a) (fun r hr y hy => P.scale g a r hr y hy) hx,
    fun a a' A π hA hπ => h2 _ ho _ _ (hg a) (hg a') A π hA hπ⟩⟩

variable {X} {ε t : ℝ} (D : Dat X ε t)

def Dat.W (a : FiniteAdelicGeneralLinear₂ K N) (n : ℕ) (i : Fin (n + 1) → PartitionOfUnityIndex K N) : X.H → X.H [⋀^Fin n]→L[ℝ] ℝ :=
  D.Wh (fun j x => D.φ j x a) n i

def Dat.eta {n : ℕ} (F : X.VertexCochain n) : X.ValuedDifferentialForm n := fun x a =>
  ∑ᶠ i : Fin (n + 1) → PartitionOfUnityIndex K N, (D.W a n i x).smulRight (F a fun k => D.p (i k) a)

theorem Dat.deep (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} {i : Fin (n + 1) → PartitionOfUnityIndex K N} {x : X.H} (hx : x ∈ X.cone)
    (h : D.W a n i x ≠ 0) (k : Fin (n + 1)) : LoewnerBetweenMultiples X (1 - ε) ((1 + ε) * (1 + t)) x (D.p (i k) a) ∧
      ∀ v, Setup.InLat a v → X.scaleFreeLength (x, QuotientGroup.mk a) v < 1 / 2 → D.p (i k) a ∈ Sh X ε t x v :=
  D.P.deep _ a x hx (D.supp a n i x hx h k)

theorem Dat.loc (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) :
    ∃ U ∈ 𝓝 x, ∃ S : Finset (PartitionOfUnityIndex K N), ∀ n i, ∀ y ∈ U, D.W a n i y ≠ 0 → ∀ k, i k ∈ S :=
  ArtinGaloisProofs.WhitneyFormSplit.loc_fin (D.supp a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (fun y hy => D.P.locfin y hy a) hx

theorem Dat.fin (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (n : ℕ) :
    {i : Fin (n + 1) → PartitionOfUnityIndex K N | D.W a n i x ≠ 0}.Finite := by
  obtain ⟨U, hU, S, hS⟩ := D.loc a hx
  exact (Set.Finite.pi (t := fun _ => (S : Set (PartitionOfUnityIndex K N))) fun _ => S.finite_toSet).subset
    fun i hi => Set.mem_univ_pi.2 fun k => hS n i x (mem_of_mem_nhds hU) hi k

theorem Dat.eta_apply {n : ℕ} (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H} (hx : x ∈ X.cone) (v : Fin n → X.H) :
    D.eta F x a v = ∑ᶠ i, D.W a n i x v • F a fun k => D.p (i k) a := by
  unfold Dat.eta
  rw [ArtinGaloisProofs.WhitneyFormSplit.fs_apply _ ((D.fin a hx n).subset fun i hi h => hi (by rw [h]; ext; simp))]
  simp only [ContinuousAlternatingMap.smulRight_apply]

def shiftTuple (γ : GL (Fin N) K) (n : ℕ) : (Fin (n + 1) → PartitionOfUnityIndex K N) ≃ (Fin (n + 1) → PartitionOfUnityIndex K N) :=
  Equiv.piCongrRight fun _ => sh γ

theorem Dat.W_act (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) {n : ℕ} (i : Fin (n + 1) → PartitionOfUnityIndex K N)
    {x : X.H} (hx : x ∈ X.cone) (v : Fin n → X.H) :
    D.W (iK K N γ * a * u) n (shiftTuple γ n i) (X.act γ x) (fun k => X.act γ (v k)) = D.W a n i x v :=
  D.nat a _ (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X γ) (sh γ) (fun y hy => ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hy)
    (fun g y _ => D.P.eqv γ a u hu g y) n i x hx v

theorem coefficientRep_one (dual : Bool) : X.ρ dual 1 = 1 := by
  have := ArtinGaloisProofs.CapProductCycle.tensorRep_one X
  unfold Setup.ρ
  cases dual <;> simp_all

theorem Dat.eta_eqv {n : ℕ} {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N)
    {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) {x : X.H} (hx : x ∈ X.cone) (v : Fin n → X.H) :
    D.eta F (X.act γ x) (iK K N γ * a * u) (fun k => X.act γ (v k)) = X.ρ true γ *ᵥ D.eta F x a v := by
  rw [D.eta_apply F _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ hx), D.eta_apply F a hx, ← finsum_comp_equiv (shiftTuple γ n)]
  have hc : ∀ i : Fin (n + 1) → PartitionOfUnityIndex K N, (F (iK K N γ * a * u) fun k => D.p (shiftTuple γ n i k) (iK K N γ * a * u)) =
      X.ρ true γ *ᵥ F a fun k => D.p (i k) a := fun i => by
    rw [← hF.eqv γ a u hu _ fun k => D.P.pcone (i k) a]
    congr 1
    funext k
    exact D.P.center_equivariant γ a u hu (i k)
  simp only [hc, D.W_act γ a hu _ hx, ← Matrix.mulVec_smul]
  refine (((X.ρ true γ).mulVecLin.toAddMonoidHom).map_finsum ?_).symm
  exact (D.fin a hx n).subset fun i hi h => hi (by show D.W a n i x v • _ = 0; rw [h]; simp)

theorem Dat.smooth_d {n : ℕ} (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) :
    ContDiffOn ℝ ∞ (D.eta F · a) X.cone ∧ ∀ x ∈ X.cone, ∀ v, extDeriv (D.eta F · a) x v =
      ∑ᶠ i, extDeriv (D.W a n i) x v • F a fun k => D.p (i k) a :=
  ArtinGaloisProofs.WhitneyFormSplit.locallyFiniteFormSums_holds X.H (X.δ → ℂ) (Fin (n + 1) → PartitionOfUnityIndex K N) X.cone n (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (fun i => D.W a n i)
    (fun i => F a fun k => D.p (i k) a) (fun i => D.smooth a n i) fun x hx => by
      obtain ⟨U, hU, S, hS⟩ := D.loc a hx
      exact ⟨U, hU, (Set.Finite.pi (t := fun _ => (S : Set (PartitionOfUnityIndex K N))) fun _ => S.finite_toSet).subset
        fun i ⟨y, hy, h⟩ => Set.mem_univ_pi.2 fun k => hS _ i y hy h k⟩

theorem neg_one_smul {M : Type} [AddCommGroup M] [Module ℝ M] [Module ℂ M] (k : ℕ) (m : M) :
    (-1 : ℝ) ^ k • m = (-1 : ℂ) ^ k • m := by
  rcases neg_one_pow_eq_or ℝ k with h | h
  · rw [h, one_smul, show (-1 : ℂ) ^ k = ((((-1 : ℝ) ^ k : ℝ)) : ℂ) by push_cast; rfl, h, Complex.ofReal_one, one_smul]
  · rw [h, neg_smul, one_smul, show (-1 : ℂ) ^ k = ((((-1 : ℝ) ^ k : ℝ)) : ℂ) by push_cast; rfl, h,
      Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]

theorem Dat.eta_closed {n : ℕ} {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (a : FiniteAdelicGeneralLinear₂ K N) {x : X.H}
    (hx : x ∈ X.cone) : extDeriv (D.eta F · a) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = (0 : X.δ → ℂ)
  rw [(D.smooth_d F a).2 x hx v]
  obtain ⟨U, hU, S, hS⟩ := D.loc a hx
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hd : ∀ i : Fin (n + 1) → PartitionOfUnityIndex K N, extDeriv (D.W a n i) x v =
      ∑ᶠ g, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * D.W a (n + 1) (Fin.insertNth k g i) x v := fun i => D.d a n i x hx v
  simp only [hd]
  have inner : ∀ i : Fin (n + 1) → PartitionOfUnityIndex K N, (∑ᶠ g, ∑ k : Fin (n + 2),
      (-1 : ℝ) ^ k.val * D.W a (n + 1) (Fin.insertNth k g i) x v) =
      ∑ g : S, ∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val * D.W a (n + 1) (Fin.insertNth k (g : PartitionOfUnityIndex K N) i) x v :=
    fun i => ArtinGaloisProofs.WhitneyFormSplit.fs_one S _ fun g hg => by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have h := hS _ (Fin.insertNth k g i) x hxU (fun h0 => hk (by simp [h0])) k
      simpa using h
  simp only [inner]
  rw [ArtinGaloisProofs.WhitneyFormSplit.fs_pi S]
  · simp only [← ArtinGaloisProofs.WhitneyFormSplit.coe_insertNth]
    rw [ArtinGaloisProofs.WhitneyFormSplit.alg (fun i' : Fin (n + 2) → S => D.W a (n + 1) (fun j => (i' j : PartitionOfUnityIndex K N)) x v)
      (fun i : Fin (n + 1) → S => F a fun j => D.p (i j : PartitionOfUnityIndex K N) a)]
    apply Finset.sum_eq_zero
    intro i' _
    have h0 := hF.relativeCocycle a (fun j => D.p (i' j : PartitionOfUnityIndex K N) a) fun j => D.P.pcone _ a
    rw [show (∑ k : Fin (n + 2), (-1 : ℝ) ^ k.val • F a fun j => D.p (i' (k.succAbove j) : PartitionOfUnityIndex K N) a) = 0 by
      rw [← h0]; exact Finset.sum_congr rfl fun k _ => neg_one_smul k.val _, smul_zero]
  · intro i hi k'
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_smul hi)
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have h := hS _ (Fin.insertNth k (g : PartitionOfUnityIndex K N) i) x hxU (fun h0 => hk (by simp [h0])) (k.succAbove k')
    simpa using h

theorem inLat_mk (hS : X.Std) {a : FiniteAdelicGeneralLinear₂ K N} {v : Fin N → K}
    (h : Setup.InLat (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out v) : Setup.InLat a v := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
  rw [hu] at h
  simpa [mul_assoc] using ArtinGaloisProofs.z4trunc.inLat_mul hS (X.U.inv_mem u.2) h

theorem Dat.eta_short (hS : X.Std) (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t)
    (hc : (1 + ε) * (1 + t * ((N - 1) / N)) ≤ (1 - ε) * (1 + t)) {n : ℕ} {c : ℝ} (hc2 : c < 1 / 2) {F : X.VertexCochain n}
    (hF : ArtinGalois.Z4CPO.RelCo X c F) {x : X.H} (hx : x ∈ X.cone) (a : FiniteAdelicGeneralLinear₂ K N)
    (hsh : X.Short c (x, QuotientGroup.mk a)) : D.eta F x a = 0 := by
  obtain ⟨v, hv0, hlat, hlen⟩ := hsh
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [D.eta_apply F a hx]
  refine (finsum_eq_zero_of_forall_eq_zero fun i => ?_).trans (by rfl)
  by_cases h : D.W a n i x = 0
  · simp [h]
  rw [hF.rel a _ (fun k => D.P.pcone _ a) fun y hy => ?_, smul_zero]
  have hy' : y ∈ Sh X ε t x v := convexHull_min (Set.range_subset_iff.2 fun k =>
    (D.deep a hx h k).2 v (inLat_mk hS hlat) (hlen.trans hc2)) (sh_convex X ε t x v) hy
  refine ⟨v, hv0, hlat, lt_of_le_of_lt ((deeperPointsInDirection_scaleFreeLength X hε hε1 ht hx hy' _).trans ?_) hlen⟩
  have h1 : 0 < (1 - ε) * (1 + t) := mul_pos (by linarith) (by linarith)
  exact mul_le_of_le_one_left (ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := (x, QuotientGroup.mk a)) hx v) ((div_le_one h1).2 hc)

theorem Dat.eta_is (hS : X.Std) (hε : 0 < ε) (hε1 : ε < 1) (ht : 0 ≤ t)
    (hc : (1 + ε) * (1 + t * ((N - 1) / N)) ≤ (1 - ε) * (1 + t)) {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc2 : c < 1 / 2)
    {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) : X.Closed true (D.eta F) where
  smooth a := (D.smooth_d F a).1
  eqv g x hx a v := by simpa using D.eta_eqv hF g a X.U.one_mem hx v
  lev u hu x hx a := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    have := D.eta_eqv hF 1 a hu hx v
    simpa [ArtinGaloisProofs.StabilizerFiniteness.act_one, coefficientRep_one] using this
  scale r hr x hx a v := by
    have hx' : r • x ∈ X.cone := ArtinGaloisProofs.WhitneyFormSplit.smul_cone hr hx
    rw [D.eta_apply F a hx', D.eta_apply F a hx]
    congr 1
    funext i
    congr 1
    exact D.nat a a (r • ContinuousLinearMap.id ℝ X.H) id (fun y hy => ArtinGaloisProofs.WhitneyFormSplit.smul_cone hr hy)
      (fun g y hy => D.P.scale g a r hr y hy) n i x hx v
  basic x hx a v k hk := by
    rw [D.eta_apply F a hx]
    simp [Dat.W, D.basic a n _ x hx v k hk]
  closed a x hx := D.eta_closed hF a hx
  cpt := by
    obtain ⟨C, A, hC, hCc, hT⟩ := ArtinGalois.FundamentalChainSplit.truncCpt_holds K N X hS c hc0
    refine ⟨C, A, hC, hCc, fun x hx a hne => ?_⟩
    obtain ⟨r, hr0, hm1⟩ := ArtinGaloisProofs.OrderedFanOfComponentFan.exists_pos_smul_normalised_eq_one X hx (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)
    have hns : ¬ X.Short c (x, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) := fun h =>
      hne (D.eta_short hS hε hε1 ht hc hc2 hF hx a h)
    obtain ⟨g, x₀, hx₀, a₀, ha₀, he⟩ := hT (r • x, QuotientGroup.mk a) (ArtinGaloisProofs.WhitneyFormSplit.smul_cone hr0 hx) hm1.ge
      (hm1.le.trans (Real.one_le_exp zero_le_one)) (fun h => hns ((ArtinGaloisProofs.OrderedFanOfComponentFan.short_smul_iff X hx _ hr0 c).1 h))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    simp only [Setup.vertexAction₂] at e1 e2
    obtain ⟨u, hu, e3⟩ : ∃ u ∈ X.U, iK K N g * a = a₀ * u := by
      have e2' : (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = QuotientGroup.mk (iK K N g * a) := e2.symm
      exact ⟨_, QuotientGroup.eq.1 e2', (mul_inv_cancel_left _ _).symm⟩
    refine ⟨g⁻¹, r⁻¹, inv_pos.2 hr0, x₀, hx₀, a₀, ha₀, u, hu, ?_, ?_⟩
    · rw [← e1, ← ArtinGaloisProofs.StabilizerFiniteness.act_mul, inv_mul_cancel, ArtinGaloisProofs.StabilizerFiniteness.act_one, inv_smul_smul₀ hr0.ne']
    · rw [mul_assoc, ← e3, map_inv, inv_mul_cancel_left]

end ArtinGaloisProofs.RelativeWhitneyForms
