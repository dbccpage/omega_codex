import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedArtinianLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionDuality.Dual
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.FiniteModuleAnnihilator.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual Filter IsLocalRing TensorProduct

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem glue_core {R₀ : Type} [CommRing R₀] [IsCNL R₀] [Algebra ℤ_[p] R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀)
    (hspan : ∀ Y : Mat n R₀, ∃ b ∈ Submodule.span R₀ (Set.range fun g : D.K.ε.ker => X g), b.y = l₀ • Y)
    (hcont : ∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)))
    (S₀ : A.Level) (S : D.K.Lev) (hge : S₀.1 ≤ S) (hlev : D.IsLevel A.set S) (hdeep : S.IsDeep)
    (hk₀ : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → X x = 1)
    (hdet : ∀ (E : Type) [AddCommGroup E] [Module R₀ E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] R₀ E] [Finite E]
      (y : D.K.G → MatrixVectorAlgebra n R₀ →ₗ[R₀] E), (∀ g h a, y (g * h) a = y g a + (D.K.ε g : ℤ_[p]) • y h (adX X g⁻¹ a)) →
      (∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → y (g * u) = y g) →
      (∀ w ∉ S₀.1.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → y g = 0) →
      (∀ w ∈ S.primes \ S₀.1.primes, frob w ∈ (Set.univ : Set D.K.G) → ∀ a ∈ AuxiliaryPrimeCondition₃ X (frob w), y (frob w) a = 0) →
      ∀ g ∈ (Set.univ : Set D.K.G), D.K.ε g = 1 → ∀ a ∈ AuxiliaryPrimeCondition₃ X g, y g a = 0)
    (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] [Finite N₀] (e : ℕ) (he₀ : ∀ m : N₀, p ^ e • m = 0)
    (σ : Type) [Fintype σ] (v : σ → Place p) (hv : IsReps D.K.K S.set v) (hvp : ∀ i, (D.K.prime (v i)).place = v i)
    (c : D.K.G → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀)) (t : σ → D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀))
    (hc : c ∈ DiscreteCohomology.Z2 (obstructionRep X N₀) ⊤) (hlc : ∀ w ∉ S.set, Unram2 ⊤ w c) (hs : ∀ i, SmoothOn (v i).D (t i))
    (ht : ∀ i (a b : D.K.G), ↑a ∈ (v i).D → ↑b ∈ (v i).D → c a b = obstructionRep X N₀ a (t i b) - t i (a * b) + t i a)
    (M₁ : Type) [AddCommGroup M₁] [Finite M₁] (π : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ M₁) (u₁ : D.K.G → M₁)
    (he₁ : ∀ m : M₁, p ^ e • m = 0) (hπ : ∀ g m, π (obstructionRep X N₀ g m) = π m) (hsu₁ : SmoothOn ⊤ u₁)
    (hunr₁ : ∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a)
    (hcu₁ : ∀ a b, π (c a b) = u₁ b - u₁ (a * b) + u₁ a)
    (hwild : ∀ i, Wild (D.K.prime (v i)) → ∃ χ : D.K.G → M₁, (∀ a b : Dec (D.K.prime (v i)), χ (a * b) = χ a + χ b) ∧
      SmoothOn (v i).D χ ∧ (∀ a : Dec (D.K.prime (v i)), ↑a ∈ Tors (D.K.prime (v i)) → χ a = 0) ∧
      ∀ a : D.K.G, ↑a ∈ (v i).D → π (t i a) - u₁ a = χ a)
    (hext : ∀ (ē : N₀ →+ ZMod (p ^ e)) (j : Fin (n + 1)), ∃ ê : M₁ →+ ZMod (p ^ e), ∀ (x : MatrixVectorAlgebra n R₀) (z : N₀),
      ê (π (x ⊗ₜ[R₀] z)) = ē ((∑ i : Fin (n + 1) with j.1 ≤ i.1, x.y i i) • z)) :
    ∃ u : D.K.G → (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀), SmoothOn ⊤ u ∧ (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) ∧
      (∀ a b, l₀ ^ 6 • c a b = obstructionRep X N₀ a (u b) - u (a * b) + u a) ∧
      ∀ i, (fun a => l₀ ^ 6 • t i a) - u ∈ locCond X N₀ S₀.1 (v i) := by
  classical
  have hMe : ∀ m : MatrixVectorAlgebra n R₀ ⊗[R₀] N₀, p ^ e • m = 0 := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => rw [← TensorProduct.tmul_smul, he₀, TensorProduct.tmul_zero]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  have hMfin : Finite (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) := by
    obtain ⟨k₀, f, hf⟩ := Module.Finite.exists_fin' R₀ (MatrixVectorAlgebra n R₀)
    let F : (Fin k₀ → N₀) →+ (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) :=
      { toFun := fun z => ∑ b : Fin k₀, f (fun j => if b = j then 1 else 0) ⊗ₜ[R₀] z b
        map_zero' := by simp
        map_add' := fun z z' => by simp [TensorProduct.tmul_add, Finset.sum_add_distrib] }
    refine Finite.of_surjective F fun m => ?_
    induction m using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero F⟩
    | tmul x z =>
      obtain ⟨r, rfl⟩ := hf x
      refine ⟨fun b => r b • z, ?_⟩
      show ∑ b : Fin k₀, f (fun j => if b = j then 1 else 0) ⊗ₜ[R₀] (r b • z) = f r ⊗ₜ[R₀] z
      rw [LinearMap.pi_apply_eq_sum_univ f r, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add F a b⟩
  have hsm : Smooth (obstructionRep X N₀) := by
    obtain ⟨k, hk⟩ := ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower.exists_pow_kill (R := R₀) (N := N₀)
    obtain ⟨U, hU⟩ := hcont k
    intro m
    refine ⟨U, fun g hg => ?_⟩
    have h1 : X g - 1 ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by simpa using hU 1 g hg
    have h2 : X g⁻¹ - 1 ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) := by
      simpa using hU 1 g⁻¹ (by have := U.toSubgroup.inv_mem hg; exact this)
    induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul x z =>
      rw [obstructionRep, Representation.tprod_apply, TensorProduct.map_tmul]
      show (X g * x * X g⁻¹) ⊗ₜ[R₀] z = x ⊗ₜ[R₀] z
      have e1 : X g * x * X g⁻¹ = x + ((X g - 1) * x * X g⁻¹ + 1 * x * (X g⁻¹ - 1)) := by noncomm_ring
      have hm : (X g - 1) * x * X g⁻¹ + 1 * x * (X g⁻¹ - 1) ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀)) :=
        add_mem (by simpa [mul_assoc] using ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower.mul_mem_smul_top _ h1 1 (x * X g⁻¹))
          (by simpa [mul_assoc] using ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower.mul_mem_smul_top _ h2 x 1)
      rw [e1, TensorProduct.add_tmul, ArtinAllFieldsProofs.FiniteModuleMaximalIdealPower.tmul_eq_zero_of_mem _ z (fun r hr => hk r hr z) hm, add_zero]
    | add x y hx hy => rw [map_add, hx, hy]
  have hρ : IsFin p (obstructionRep X N₀) := ⟨hMfin, hsm, ⟨e, hMe⟩⟩
  obtain ⟨ρ', hB⟩ := ArtinSoluble.Dual.exists_dual (K := D.K.K) hρ hMe
  let ρ₁ : Representation ℤ D.K.G M₁ := Representation.trivial ℤ D.K.G M₁
  obtain ⟨U₀, -⟩ := hcont 0
  have hρ₁ : IsFin p ρ₁ := ⟨inferInstance, fun m => ⟨U₀, fun g _ => rfl⟩, ⟨e, he₁⟩⟩
  obtain ⟨ρ₁', hB₁⟩ := ArtinSoluble.Dual.exists_dual (K := D.K.K) hρ₁ he₁
  have hK : TotallyComplex D.K.K.toSubgroup := BaseChange₃.UnitsAndCharacters.complex D.K
  have hS : IsLevel D.K.K.toSubgroup S.set := S.isLevel
  have hu : ∀ w ∉ S.set, TrivialOn (obstructionRep X N₀) w.I := fun w hw g hg m => by
    have hw₀ : w ∉ S₀.1.set := fun h => hw (hge h)
    have hpk : (g : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 := Subgroup.mem_sInf.2 fun U hU => hU.2 w hw₀ ⟨hg, g.2⟩
    show (obstructionRep X N₀ g) m = m
    rw [obstructionRep, Representation.tprod_apply, adjointAction_eq_one_of_mem_kernel X S₀.1 hk₀ g hpk]
    rw [show (1 : Module.End R₀ (MatrixVectorAlgebra n R₀)) = LinearMap.id from rfl,
      show Representation.trivial R₀ D.K.G N₀ g = LinearMap.id from rfl, TensorProduct.map_id]; rfl
  have hu₁ : ∀ w ∉ S.set, TrivialOn ρ₁ w.I := fun _ _ _ _ _ => rfl
  have hL : ∀ i, DiscreteCohomology.B1 (obstructionRep X N₀) (v i).D ≤ locCond X N₀ S₀.1 (v i) ∧
      locCond X N₀ S₀.1 (v i) ≤ DiscreteCohomology.Z1 (obstructionRep X N₀) (v i).D := fun i => by
    refine ⟨?_, ?_⟩
    · unfold locCond; split_ifs
      · exact le_rfl
      · exact le_sup_left
    · unfold locCond; split_ifs
      · exact B1_le_Z1 hsm
      · exact sup_le (B1_le_Z1 hsm) inf_le_left
  let L₁ : σ → Submodule ℤ (D.K.G → M₁) := fun i => ArtinAllFieldsProofs.KummerOrthogonality.torsCond (D := D) M₁ (v i)
  have hDec : ∀ i (a : Dec (D.K.prime (v i))), ((a : D.K.G) : 𝔾 p) ∈ (v i).D := fun i a => by
    have := Subgroup.mem_subgroupOf.1 a.2
    rwa [hvp i] at this
  have hL₁ : ∀ i, DiscreteCohomology.B1 ρ₁ (v i).D ≤ L₁ i ∧ L₁ i ≤ DiscreteCohomology.Z1 ρ₁ (v i).D := fun i => by
    have hB1 : DiscreteCohomology.B1 ρ₁ (v i).D ≤ DiscreteCohomology.Z1 ρ₁ (v i).D := B1_le_Z1 hρ₁.smooth
    refine ⟨?_, ?_⟩
    · simp only [L₁, ArtinAllFieldsProofs.KummerOrthogonality.torsCond]; split_ifs with hw
      · intro x hx
        refine ⟨hB1 hx, ?_⟩
        obtain ⟨m, hm⟩ := hx
        intro a _
        have := hm a (hDec i a)
        simpa [ρ₁] using this
      · exact hB1
    · simp only [L₁, ArtinAllFieldsProofs.KummerOrthogonality.torsCond]; split_ifs
      · exact inf_le_left
      · exact le_rfl
  let k : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) := DistribSMul.toAddMonoidHom _ (l₀ ^ 6)
  let k' : ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e)) →+ ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e)) :=
    AddMonoidHom.compHom' k
  let ι' : (M₁ →+ ZMod (p ^ e)) →+ ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e)) := AddMonoidHom.compHom' π
  have hk : ∀ g m, k (obstructionRep X N₀ g m) = obstructionRep X N₀ g (k m) := fun g m => (map_smul _ _ _).symm
  have hρ' : ∀ g f x, ρ' g f x = pmul (eps p (g : 𝔾 p) : ℤ_[p]) (f (obstructionRep X N₀ g⁻¹ x)) := by
    intro g f x
    have h1 := hB.equiv g (obstructionRep X N₀ g⁻¹ x) f
    rw [Representation.self_inv_apply] at h1
    simpa using h1
  have hk' : ∀ g m, k' (ρ' g m) = ρ' g (k' m) := fun g f => AddMonoidHom.ext fun x => by
    show ρ' g f (k x) = ρ' g (f.comp k) x
    rw [hρ', hρ', ← hk]; rfl
  have hkB : ∀ m m', (AddMonoidHom.eval : _ →+ ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e)) →+ ZMod (p ^ e)) (k m) m' =
      AddMonoidHom.eval m (k' m') := fun _ _ => rfl
  have hπ' : ∀ g m, π (obstructionRep X N₀ g m) = ρ₁ g (π m) := fun g m => hπ g m
  have hι : ∀ m m₁, (AddMonoidHom.eval : _ →+ ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e)) →+ ZMod (p ^ e)) m (ι' m₁) =
      AddMonoidHom.eval (π m) m₁ := fun _ _ => rfl
  have hdual : ∀ y ∈ Dual.Z1S ρ' S.set, (∀ i, ∀ x ∈ locCond X N₀ S₀.1 (v i), pair (v i) AddMonoidHom.eval x y = 0) →
      ∃ y₁ ∈ Dual.Z1S ρ₁' S.set, (∀ i, ∀ x ∈ L₁ i, pair (v i) AddMonoidHom.eval x y₁ = 0) ∧
        (fun a => k' (y a) - ι' (y₁ a)) ∈ DiscreteCohomology.B1 ρ' ⊤ := by
    intro y hy horth
    letI iR : Module R₀ (N₀ →+ ZMod (p ^ e)) :=
      { smul := fun r f => f.comp (DistribSMul.toAddMonoidHom N₀ r)
        one_smul := fun f => AddMonoidHom.ext fun z => by
          show f ((1 : R₀) • z) = f z
          rw [one_smul]
        mul_smul := fun r s f => AddMonoidHom.ext fun z => by
          show f ((r * s) • z) = f (s • r • z)
          rw [smul_smul, mul_comm]
        smul_zero := fun r => rfl
        smul_add := fun r f f' => rfl
        add_smul := fun r s f => AddMonoidHom.ext fun z => by
          show f ((r + s) • z) = f (r • z) + f (s • z)
          rw [add_smul, map_add]
        zero_smul := fun f => AddMonoidHom.ext fun z => by
          show f ((0 : R₀) • z) = 0
          rw [zero_smul, map_zero] }
    letI iZ : Module ℤ_[p] (N₀ →+ ZMod (p ^ e)) := Module.compHom _ (algebraMap ℤ_[p] R₀)
    haveI : IsScalarTower ℤ_[p] R₀ (N₀ →+ ZMod (p ^ e)) :=
      ⟨fun c r f => AddMonoidHom.ext fun z => by
        show f ((c • r) • z) = f (r • algebraMap ℤ_[p] R₀ c • z)
        congr 1
        rw [Algebra.smul_def, smul_smul, mul_comm]⟩
    haveI : Finite (N₀ →+ ZMod (p ^ e)) := DFunLike.finite _
    let yh : D.K.G → MatrixVectorAlgebra n R₀ →ₗ[R₀] (N₀ →+ ZMod (p ^ e)) := fun g =>
      { toFun := fun a => (y g).comp (TensorProduct.mk R₀ (MatrixVectorAlgebra n R₀) N₀ a).toAddMonoidHom
        map_add' := fun a b => AddMonoidHom.ext fun z => by simp [TensorProduct.add_tmul]
        map_smul' := fun r a => AddMonoidHom.ext fun z => by
          show y g ((r • a) ⊗ₜ[R₀] z) = y g (a ⊗ₜ[R₀] (r • z))
          rw [TensorProduct.smul_tmul] }
    have hyh : ∀ g a z, yh g a z = y g (a ⊗ₜ[R₀] z) := fun _ _ _ => rfl
    have hyc : ∀ g h a, yh (g * h) a = yh g a + (D.K.ε g : ℤ_[p]) • yh h (adX X g⁻¹ a) := fun g h a =>
      AddMonoidHom.ext fun z => by
        letI : Module ℤ_[p] N₀ := Module.compHom N₀ (algebraMap ℤ_[p] R₀)
        have hN : IsTorsionKilledByPow p N₀ := ⟨e, he₀⟩
        have hZ : IsTorsionKilledByPow p (ZMod (p ^ e)) := IsTorsionKilledByPow.zmod e
        show y (g * h) (a ⊗ₜ[R₀] z) = y g (a ⊗ₜ[R₀] z) + y h ((adX X g⁻¹ a) ⊗ₜ[R₀] ((D.K.ε g : ℤ_[p]) • z))
        rw [hy.1.2 g h trivial trivial, AddMonoidHom.add_apply, hρ', ← pmul_eq_smul hN]
        congr 1
        have e2 := map_pmul hN hZ ((y h).comp (TensorProduct.mk R₀ (MatrixVectorAlgebra n R₀) N₀ (adX X g⁻¹ a)).toAddMonoidHom)
          (D.K.ε g : ℤ_[p]) z
        exact e2.symm
    have hys : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U → yh (g * u) = yh g := by
      obtain ⟨U, hU⟩ := hy.1.1
      exact ⟨U, fun g u hu => LinearMap.ext fun a => AddMonoidHom.ext fun z => by
        rw [hyh, hyh, hU g u trivial trivial hu]⟩
    have horth' := ArtinAllFieldsProofs.KummerOrthogonality.new_prime_orth X hcont S₀ S hge hlev hdeep hk₀ N₀ e he₀ σ v hv hvp ρ' hB y hy horth
    have hyS := ArtinAllFields.Gal.Framed.mem_cocycles_of_tau_eq_zero (ArtinAllFieldsProofs.KummerOrthogonality.dual_trivOn X hcont S₀.1 hk₀ N₀ e he₀ ρ' hB) hy
      (fun w hw => ⟨(horth' w hw).1, (horth' w hw).2.1⟩)
    have hyu : ∀ w ∉ S₀.1.set, ∀ g : D.K.G, (g : 𝔾 p) ∈ w.I → yh g = 0 := fun w hw g hg =>
      LinearMap.ext fun a => AddMonoidHom.ext fun z => by
        rw [hyh, hyS.2 w hw g hg]; rfl
    have hyf : ∀ w ∈ S.primes \ S₀.1.primes, frob w ∈ (Set.univ : Set D.K.G) → ∀ a ∈ AuxiliaryPrimeCondition₃ X (frob w), yh (frob w) a = 0 :=
      fun w hw _ a ha => AddMonoidHom.ext fun z => (horth' w hw).2.2 a ha z
    have hW := hdet (N₀ →+ ZMod (p ^ e)) yh hyc hys hyu hyf
    have hadX : ∀ g a, adX X g a = X g * a * X g⁻¹ := fun _ _ => rfl
    obtain ⟨φ₀, ee, hφ⟩ := lemma52 X l₀ hspan yh (fun g h a => by rw [hyc, hadX, inv_inv]) hys
      (fun g hg j => hW g trivial hg _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)))
      (fun g hg => hW g trivial hg _ (Submodule.mem_sup_right (by
        have := add_mem (Submodule.subset_span (R := R₀) ⟨1, rfl⟩ : (X g - 1) ^ 1 ∈ Submodule.span R₀
          (Set.range fun a : ℕ => (X g - 1) ^ a)) (Submodule.subset_span (R := R₀) ⟨0, rfl⟩)
        simpa using this)))
    choose ê hê using fun j => hext (ee j) j
    let y₁ : D.K.G → (M₁ →+ ZMod (p ^ e)) := fun g => pmul (D.K.dε g) (∑ j, ê j)
    have hy₁ : y₁ ∈ Dual.Z1S ρ₁' S.set := ArtinAllFieldsProofs.KummerOrthogonality.kummer_mem_oneCocycles M₁ e he₁ ρ₁' hB₁ S _
    have hy₁o : ∀ i, ∀ x ∈ L₁ i, pair (v i) AddMonoidHom.eval x y₁ = 0 := fun i x hx =>
      ArtinAllFieldsProofs.KummerOrthogonality.kummer_orth M₁ e he₁ ρ₁' hB₁ S hlev (v i) (hv.mem i) (hvp i) _ x hx
    have hB1 : (fun a => k' (y a) - ι' (y₁ a)) ∈ DiscreteCohomology.B1 ρ' ⊤ := by
      have hcz : ∀ (c : ℤ_[p]) (f : N₀ →+ ZMod (p ^ e)) (z : N₀), (c • f) z = pmul c (f z) := fun c f z => by
        letI : Module ℤ_[p] N₀ := Module.compHom N₀ (algebraMap ℤ_[p] R₀)
        have hN : IsTorsionKilledByPow p N₀ := ⟨e, he₀⟩
        show f (c • z) = _
        rw [← pmul_eq_smul hN]; exact map_pmul hN (IsTorsionKilledByPow.zmod e) f c z
      let m : (MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e) :=
        TensorProduct.liftAddHom φ₀.toAddMonoidHom (fun r a z => by
          show φ₀ (r • a) z = φ₀ a (r • z)
          rw [map_smul]; rfl)
      refine ⟨m, fun g _ => AddMonoidHom.ext fun x => ?_⟩
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => rw [map_add, map_add, hx, hx']
      | tmul a z =>
        have e1 := congrArg (fun f : N₀ →+ ZMod (p ^ e) => f z) (hφ g a)
        simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hcz, AddMonoidHom.finset_sum_apply] at e1
        have e2 : ∀ j, ê j (π (a ⊗ₜ[R₀] z)) = ee j ((∑ i : Fin (n + 1) with j.1 ≤ i.1, a.y i i) • z) := fun j => hê j a z
        have hpe : (pmul (D.K.dε g) (∑ j, ê j)) (π (a ⊗ₜ[R₀] z)) = pmul (D.K.dε g) ((∑ j, ê j) (π (a ⊗ₜ[R₀] z))) :=
          map_pmul hB₁.right.torsion (IsTorsionKilledByPow.zmod e) (AddMonoidHom.eval (π (a ⊗ₜ[R₀] z))) _ _
        show y g (l₀ ^ 6 • a ⊗ₜ[R₀] z) - (pmul (D.K.dε g) (∑ j, ê j)) (π (a ⊗ₜ[R₀] z)) =
          ρ' g m (a ⊗ₜ[R₀] z) - m (a ⊗ₜ[R₀] z)
        rw [hpe, hρ', TensorProduct.smul_tmul', AddMonoidHom.finset_sum_apply]
        simp only [e2]
        have hr : ∀ (r : R₀) (f : N₀ →+ ZMod (p ^ e)) (z : N₀), (r • f) z = f (r • z) := fun _ _ _ => rfl
        simp only [hr] at e1
        have e3 : y g ((l₀ ^ 6 • a) ⊗ₜ[R₀] z) = yh g a (l₀ ^ 6 • z) := by
          rw [hyh, TensorProduct.smul_tmul]
        have e4 : m (((obstructionRep X N₀) g⁻¹) (a ⊗ₜ[R₀] z)) = φ₀ (X g⁻¹ * a * X g) z := by
          rw [obstructionRep, Representation.tprod_apply, TensorProduct.map_tmul]
          show φ₀ (X g⁻¹ * a * X g⁻¹⁻¹) z = _
          rw [inv_inv]
        have e5 : m (a ⊗ₜ[R₀] z) = φ₀ a z := rfl
        rw [e3, e1, e4, e5]
        show _ = pmul (D.K.ε g : ℤ_[p]) _ - _
        abel
    exact ⟨y₁, hy₁, hy₁o, hB1⟩
  have hkill : ∃ u₁ : D.K.G → M₁, SmoothOn ⊤ u₁ ∧ (∀ w ∉ S.set, ∀ a j : D.K.G, (j : 𝔾 p) ∈ w.I → u₁ (a * j) = u₁ a) ∧
      (∀ a b, π (c a b) = ρ₁ a (u₁ b) - u₁ (a * b) + u₁ a) ∧ ∀ i, (fun a => π (t i a)) - u₁ ∈ L₁ i :=
    ⟨u₁, hsu₁, hunr₁, fun a b => hcu₁ a b, fun i => by
      have hZ : (fun a => π (t i a)) - u₁ ∈ DiscreteCohomology.Z1 ρ₁ (v i).D := by
        refine ⟨?_, fun a b ha hb => ?_⟩
        · obtain ⟨U, hU⟩ := hs i
          obtain ⟨U', hU'⟩ := hsu₁
          refine ⟨U ⊓ U', fun a u ha hu huU => ?_⟩
          simp only [Pi.sub_apply]
          rw [hU a u ha hu huU.1, hU' a u trivial trivial huU.2]
        · have h1 := congrArg π (ht i a b ha hb)
          rw [hcu₁, map_add, map_sub, hπ] at h1
          show π (t i (a * b)) - u₁ (a * b) = (π (t i a) - u₁ a) + (π (t i b) - u₁ b)
          rw [← sub_eq_zero] at h1 ⊢
          rw [← h1]; abel
      simp only [L₁, ArtinAllFieldsProofs.KummerOrthogonality.torsCond]; split_ifs with hw
      · obtain ⟨χ, -, -, hχt, hχ⟩ := hwild i hw
        refine ⟨hZ, fun a ha => ?_⟩
        show π (t i a) - u₁ a = 0
        rw [hχ a (hDec i a), hχt a ha]
      · exact hZ⟩
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := smul_obstruction_push (K := D.K.K) (S := S.set) hK hS hv hB hu hB₁ hu₁
    (fun i => locCond X N₀ S₀.1 (v i)) hL L₁ hL₁ k k' hk hk' hkB π hπ' ι' hι hdual hc hlc t hs ht hkill
  exact ⟨u, hu1, hu2, hu3, hu4⟩

theorem twisted_artinian_glue (h : IsBase A 𝔶) : ∀ᶠ S in far A, ∃ lam ∉ 𝔶,
    ∀ (C : Type) [CommRing C] [Algebra O C] [IsCNL C] [IsArtinianRing C] (N : Ideal C) (g : 𝒰 O D.K n →ₐ[O] C)
      [IsLocalHom g], N * N = ⊥ → (∀ y ∈ 𝔶, ∀ z ∈ N, g y * z = 0) → (∀ r ∈ sols O n S, g r ∈ N) →
      (∀ c ∈ locs O D.K n, g (toLoc O D.K n c) = 0) →
      ∃ P : Sol D.K n (TwistedSquareZeroRing N (g lam)), IsSol S P ∧ (∀ a, P.co (.loc a) = ιT N (g lam) (g (Ser.X O (SCo.loc a)))) ∧
        ∀ a, P.co a - ιT N (g lam) (g (Ser.X O a)) ∈ twKer N (g lam) := by
  obtain ⟨R₀, _, _, _, _, φ, X, l₀, lam₀, -, hloc, hlam, hφl, hX, hspan, hker, hcont⟩ := exists_base h
  haveI := hloc
  obtain ⟨S₀, h₀⟩ := h.level
  have hk₀ := hker S₀ h₀
  have hdet₀ := eventually_detect_unif (A := A) S₀ (adX X) (adjointAction_eq_one_of_mem_kernel X S₀.1 hk₀) (adjointAction_sub_mem_maximalIdeal_pow_smul X hcont) Set.univ isOpen_univ
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial) (AuxiliaryPrimeCondition₃ X) (adX_eq_self_of_mem_Wc X) (Wc_conj_eq_map X) (Wc_mul_sup_eq_of_mem X hcont) (Wc_mul_eq_of_mem_pKer X S₀.1 hk₀)
  filter_upwards [hdet₀, far_ge S₀.2, far_isLevel] with S hdet hge hlev
  refine ⟨lam₀ ^ 6, fun hm => hlam (h.prime.mem_of_pow_mem 6 hm), ?_⟩
  intro C _ _ _ _ N g _ hN h𝔶 hI hl
  letI := idealModuleViaPreimage φ g N h𝔶
  obtain ⟨N₀, hN₀f, σ, hσ, v, c, t, hv, hvp, hc, hlc, hs, ht, hlift, M₁, _, hM₁f, π, u₁, e, he₁, he₀, hπ, hsu₁, hunr₁, hcu₁,
    hwild, hext⟩ := lift_of_killed φ X l₀ lam₀ hφl hX S₀.1 S h₀ hge hlev.1 hlev.2 C N g hN h𝔶 hI hl
      (fun r u z hr => act_eq φ g N h𝔶 r u hr z z.2)
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := glue_core X l₀ hspan hcont S₀ S hge hlev.1 hlev.2 hk₀ hdet N₀ e he₀ σ v hv hvp c t hc hlc hs ht
    M₁ π u₁ he₁ hπ hsu₁ hunr₁ hcu₁ hwild hext
  exact hlift u hu1 hu2 hu3 hu4

end ArtinAllFieldsProofs.BasePointObstruction
