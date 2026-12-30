import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.InvariantCutoffs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
variable (Λ Γ) in
def trans (q : ℕ) (γ : Γ) : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q where
  toFun f σ x := f (γ⁻¹ • σ) fun i => γ⁻¹ • x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def Stab {q : ℕ} (P : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) : Prop := ∀ (γ : Γ), ∀ f ∈ P, trans Λ Γ q γ f ∈ P
variable (S D Λ) in
def compactCochains (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) := ⨆ C ∈ {C : Set (S × D) | Cpc C}, van Λ Cᶜ q
variable (S D Λ) in
def compactCocycles (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) := compactCochains S D Λ q ⊓ (van Λ (Set.univ : Set (S × D)) (q + 1)).comap (dif q)
def transP {q : ℕ} (P : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (hP : Stab (Γ := Γ) P) (γ : Γ) : P →ₗ[Λ] P :=
  ((trans Λ Γ q γ).comp P.subtype).codRestrict P fun f => hP γ f f.2
variable (Γ) in
def qRep {q : ℕ} (P Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q) : Rep Λ Γ :=
  Rep.of (X := P ⧸ Q.comap P.subtype)
  { toFun := fun γ => Submodule.mapQ _ _ (transP P hP γ) fun f hf => Submodule.mem_comap.2 (hQ γ f.1 hf)
    map_one' := by
      apply Submodule.linearMap_qext; ext f : 1
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.one_apply]
      congr 1; apply Subtype.ext; funext σ y; simp [transP, trans]
    map_mul' := fun a b => by
      apply Submodule.linearMap_qext; ext f : 1
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Module.End.mul_apply]
      congr 1; apply Subtype.ext; funext σ y; simp [transP, trans, mul_smul] }
variable (Λ Γ) in
abbrev CompactSupportCohomology₂ (O : Set (S × D)) (q : ℕ) : Type := cyc (cpt Λ Γ O) q ⧸ (coboundaryFamily₂ (cpt Λ Γ O) q).comap (cyc (cpt Λ Γ O) q).subtype
abbrev CompactSupportCohomology₂.mk (O : Set (S × D)) (q : ℕ) : cyc (cpt Λ Γ O) q →ₗ[Λ] CompactSupportCohomology₂ Λ Γ O q := Submodule.mkQ _
def NoDiv (R : Type) [CommRing R] : Prop := ∀ u : Rˣ, (∀ m : ℕ, 0 < m → ∃ v : Rˣ, u = v ^ m) → u = 1
def fibreIntegral₂ {n : ℕ} (I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ) (c : AlexanderSpanierCochain₂ S D Λ n) (σ : S) : Λ :=
  open Classical in if h : (fun _ : Unit => c σ) ∈ cyc (compactSupportCochains Λ (Set.univ : Set D)) n then I₀ ⟨_, h⟩ else 0
def Fib : Prop := ∀ (S D Λ : Type) [CommRing Λ] [TopologicalSpace D] (n : ℕ) (e : D ≃ₜ (Fin n → ℝ))
  (I₀ : cyc (compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ), IsOrientation e I₀ →
  (∀ q, q ≠ n → cyc (compactCochains S D Λ) q ≤ coboundaryFamily₂ (compactCochains S D Λ) q) ∧
  (∀ c ∈ cyc (compactCochains S D Λ) n, (∀ σ, fibreIntegral₂ I₀ c σ = 0) → c ∈ coboundaryFamily₂ (compactCochains S D Λ) n) ∧
  (∀ σ, ∃ c ∈ cyc (compactCochains S D Λ) n, fibreIntegral₂ I₀ c σ = 1 ∧ ∀ σ', σ' ≠ σ → c σ' = 0) ∧
  ∀ c ∈ cyc (compactCochains S D Λ) n, {σ | fibreIntegral₂ I₀ c σ ≠ 0}.Finite
def HcTop : Prop := ∀ (S D Λ : Type) [CommRing Λ] [TopologicalSpace D] (n : ℕ), Nonempty (D ≃ₜ (Fin n → ℝ)) →
  ∀ U : Set (S × D), IsFibrewiseOpen U → ∀ q, n < q →
    cyc (fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ Cᶜ q) q ≤
      coboundaryFamily₂ (fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, van Λ Cᶜ q) q
def Ind : Prop := ∀ (S D Λ Γ : Type) [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  (n : ℕ), Nice S D Γ n → ∃ av : ∀ q, AlexanderSpanierCochain₂ S D Λ q → AlexanderSpanierCochain₂ S D Λ q, ∀ q,
  ∃ (hP : Stab (Γ := Γ) (compactCochains S D Λ q)) (hQ : Stab (Γ := Γ) (van Λ (Set.univ : Set (S × D)) q))
    (hZ : Stab (Γ := Γ) (compactCocycles S D Λ q)),
    (∀ i, 0 < i → Subsingleton (groupHomology (qRep Γ _ _ hP hQ) i)) ∧
    (n ≤ q → ∀ i, 0 < i → Subsingleton (groupHomology (qRep Γ _ _ hZ hQ) i)) ∧
    (∀ c ∈ compactCochains S D Λ q, ∀ c' ∈ compactCochains S D Λ q, av q (c + c') - av q c - av q c' ∈ neg Λ Γ Set.univ q) ∧
    (∀ (x : Λ), ∀ c ∈ compactCochains S D Λ q, av q (x • c) - x • av q c ∈ neg Λ Γ Set.univ q) ∧
    (∀ c ∈ compactCochains S D Λ q, av q c ∈ cpt Λ Γ Set.univ q) ∧
    (∀ c ∈ compactCochains S D Λ q, ∀ γ, av q (trans Λ Γ q γ c) - av q c ∈ neg Λ Γ Set.univ q) ∧
    (∀ c ∈ compactCochains S D Λ q, av q c ∈ neg Λ Γ Set.univ q ↔
      c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactCochains S D Λ q, f = trans Λ Γ q γ c' - c'}) ⊔ van Λ Set.univ q) ∧
    (∀ f ∈ cpt Λ Γ Set.univ q, ∃ c ∈ compactCochains S D Λ q, av q c - f ∈ neg Λ Γ Set.univ q) ∧
    (∀ c ∈ compactCochains S D Λ q, av (q + 1) (dif q c) - dif q (av q c) ∈ neg Λ Γ Set.univ (q + 1)) ∧
    (∀ φ : S → S → Λ, IsKer Γ φ → ∀ c ∈ compactCochains S D Λ q, av q (kernelOperator₂ φ c) - kernelOperator₂ φ (av q c) ∈ neg Λ Γ Set.univ q)
def PoincareDualityHomology₂ : Prop := ∀ (S D Λ Γ : Type) [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  (n : ℕ), Nice S D Γ n → NoDiv Λ → ∀ r,
  (n < r → Subsingleton (groupHomology (Rep.ofMulAction Λ Γ S) r)) ∧
  (r ≤ n → ∃ e : groupHomology (Rep.ofMulAction Λ Γ S) r ≃ₗ[Λ] CompactSupportCohomology₂ Λ Γ (Set.univ : Set (S × D)) (n - r),
    ∀ (φ : S → S → Λ) (F : Rep.ofMulAction Λ Γ S ⟶ Rep.ofMulAction Λ Γ S), IsKer Γ φ →
      (∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = φ σ τ) →
      ∀ x c c' (hc : c ∈ cyc (cpt Λ Γ Set.univ) (n - r)) (hc' : c' ∈ cyc (cpt Λ Γ Set.univ) (n - r)),
        c' = kernelOperator₂ φ c → e x = CompactSupportCohomology₂.mk (Λ := Λ) (Γ := Γ) Set.univ (n - r) ⟨c, hc⟩ →
        e (groupHomology.map (MonoidHom.id Γ) F r x) = CompactSupportCohomology₂.mk (Λ := Λ) (Γ := Γ) Set.univ (n - r) ⟨c', hc'⟩)
def Wild : Prop := ∀ (S D Λ Γ : Type) [CommRing Λ] [IsNoetherianRing Λ] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (n : ℕ), Nice S D Γ n → ∀ (C C' W : Set (S × D)), Cpc C → Cpc C' → IsFibrewiseOpen W →
  sat Γ C ⊆ W → W ⊆ sat Γ C' → ∀ q, ∃ F : Finset (AlexanderSpanierCochain₂ S D Λ q), ∀ c ∈ cyc (neg Λ Γ (sat Γ C)ᶜ) q,
    c ∈ Submodule.span Λ (F : Set (AlexanderSpanierCochain₂ S D Λ q)) ⊔ coboundaryFamily₂ (neg Λ Γ (sat Γ C')ᶜ) q
def EpsSurj : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ : Type) [CommRing Λ] (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ q, ∀ c ∈ cyc (neg Λ Γ (thinPart X ε)) q,
    ∃ c₁ ∈ cyc (neg Λ Γ (thinPart X 1)) q, c - c₁ ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) q
def GeometricDatumNice : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n),
  Nice (Cos ι K) X.D Γ n ∧ (∀ ε, IsInvariantOpen Γ (thinPart X ε)) ∧
  (∀ C : Set (Cos ι K × X.D), Cpc C → ∃ ε, 0 < ε ∧ sat Γ C ∩ thinPart X ε = ∅) ∧
  ∀ ε, 0 < ε → ∃ C : Set (Cos ι K × X.D), Cpc C ∧ (thinPart X ε)ᶜ ⊆ sat Γ C
end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}
def rep (σ : Cos ι K) : 𝒢 := Quotient.out (s := QuotientGroup.leftRel K) σ
def hk {Λ T : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (a : (Level.triv Λ K).Act T) (t : T)
    (σ τ : Cos ι K) : Λ := cosetCoef K (a.op t) ((rep σ)⁻¹ * rep τ)
variable (X : Geom ι K n)
def snd' {Y : Type} (p : Y × Cos ι K) : Cos ι K := p.2
def flL (p : X.Flag × Cos ι K) : X.Lin × Cos ι K := (p.1.1.1, p.2)
def flagToPlane (p : X.Flag × Cos ι K) : X.Pln × Cos ι K := (p.1.1.2, p.2)
def MayerVietorisThinPart : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ : Type) [CommRing Λ] (ε : ℝ), 0 < ε → ε ≤ 1 →
  IsExactFamily₂ (neg Λ Γ (Set.univ : Set (Cos ι K × X.D))) ∧ IsExactFamily₂ (neg Λ Γ (thinPartLines X ε)) ∧ IsExactFamily₂ (neg Λ Γ (thinPartPlanes X ε)) ∧
  IsExactFamily₂ (neg Λ Γ (thinPartFlags X ε)) ∧
  (∀ q, ∀ f ∈ invt Λ Γ (S := Cos ι K) (D := X.D) q, f ∈ van Λ (thinPart X ε) q ↔
    pull (snd' (Y := X.Lin)) q f ∈ van Λ (thinPartLines X ε) q) ∧
  (∀ q, ∀ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) q, ∀ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) q,
    pull (flL X) q a - pull (flagToPlane X) q b ∈ van Λ (thinPartFlags X ε) q →
    ∃ f ∈ invt Λ Γ (S := Cos ι K) (D := X.D) q, a - pull snd' q f ∈ van Λ (thinPartLines X ε) q ∧
      b - pull snd' q f ∈ van Λ (thinPartPlanes X ε) q) ∧
  (∀ q, ∀ e ∈ invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D) q, ∃ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) q,
    ∃ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) q, pull (flL X) q a - pull (flagToPlane X) q b - e ∈ van Λ (thinPartFlags X ε) q)
def HeckeKernelProperties : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ T : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] (a a' : (Level.triv Λ K).Act T), Transp a a' → ∀ t,
  IsKer Γ (hk (ι := ι) a t) ∧ ∃ c : ℝ, 1 ≤ c ∧ ∀ ε, 0 < ε → ∀ q,
    (∀ f ∈ neg Λ Γ (thinPart X ε) q, kernelOperator₂ (hk a t) f ∈ neg Λ Γ (thinPart X (ε / c)) q) ∧
    (∀ f ∈ neg Λ Γ (thinPartLines X ε) q, kernelOperator₂ (diagonalProductKernel X.Lin (hk a t)) f ∈ neg Λ Γ (thinPartLines X (ε / c)) q) ∧
    (∀ f ∈ neg Λ Γ (thinPartPlanes X ε) q, kernelOperator₂ (diagonalProductKernel X.Pln (hk a t)) f ∈ neg Λ Γ (thinPartPlanes X (ε / c)) q) ∧
    (∀ f ∈ neg Λ Γ (thinPartFlags X ε) q, kernelOperator₂ (diagonalProductKernel X.Flag (hk a t)) f ∈ neg Λ Γ (thinPartFlags X (ε / c)) q)
abbrev InvariantCochainCohomologyOfStrata (Λ : Type) [CommRing Λ] (Y : Type) [MulAction Γ Y] (X : Geom ι K n) (q : ℕ) : Type :=
  cyc (invt Λ Γ (S := Y × Cos ι K) (D := X.D)) q ⧸ (coboundaryFamily₂ (invt Λ Γ) q).comap (cyc (invt Λ Γ) q).subtype
def GroupCohomologyComparison : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ T : Type) [CommRing Λ] [CommRing T] [Algebra Λ T] (a : (Level.triv Λ K).Act T) (Y : Type) [MulAction Γ Y]
  (j : ℕ), ∃ (e₀ : coh a Λ ι j ≃+ InvariantCochainCohomologyOfStrata Λ Unit X j) (e : groupCohomology (funRep Y (coef a Λ ι)) j ≃+ InvariantCochainCohomologyOfStrata Λ Y X j),
    (∀ t x c (hc : c ∈ cyc (invt Λ Γ (S := Unit × Cos ι K) (D := X.D)) j) c' (hc' : c' ∈ cyc (invt Λ Γ) j),
      c' = kernelOperator₂ (diagonalProductKernel Unit (hk a t)) c → e₀ x = Submodule.mkQ _ ⟨c, hc⟩ → e₀ (t • x) = Submodule.mkQ _ ⟨c', hc'⟩) ∧
    (∀ t x c (hc : c ∈ cyc (invt Λ Γ (S := Y × Cos ι K) (D := X.D)) j) c' (hc' : c' ∈ cyc (invt Λ Γ) j),
      c' = kernelOperator₂ (diagonalProductKernel Y (hk a t)) c → e x = Submodule.mkQ _ ⟨c, hc⟩ → e (t • x) = Submodule.mkQ _ ⟨c', hc'⟩) ∧
    ∀ x c (hc : c ∈ cyc (invt Λ Γ (S := Unit × Cos ι K) (D := X.D)) j) c' (hc' : c' ∈ cyc (invt Λ Γ) j),
      c' = pull (fun p : Y × Cos ι K => ((), p.2)) j c → e₀ x = Submodule.mkQ _ ⟨c, hc⟩ →
      e (toStr Y (coef a Λ ι) j x) = Submodule.mkQ _ ⟨c', hc'⟩
def CompactCohomologyFinite : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] (q : ℕ), Module.Finite Λ (CompactSupportCohomology₂ Λ Γ (Set.univ : Set (Cos ι K × X.D)) q)
def AlgDual : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (Λ T : Type) [Field Λ]
  [CommRing T] [Algebra Λ T] (a a' : (Level.triv Λ K).Act T) (r : ℕ) (t : T), Transp a a' →
  (∀ x : coh a' Λ ι r, t • x = 0) → ∀ F : Rep.ofMulAction Λ Γ (Cos ι K) ⟶ Rep.ofMulAction Λ Γ (Cos ι K),
  (∀ τ σ, (F.hom (MonoidAlgebra.single τ (1 : Λ))).coeff σ = hk (ι := ι) a t σ τ) →
  ∀ y : groupHomology (Rep.ofMulAction Λ Γ (Cos ι K)) r, groupHomology.map (MonoidHom.id Γ) (B := Rep.ofMulAction Λ Γ (Cos ι K)) F r y = 0
def BoundaryAnnihilatorChase : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ : Type) [CommRing Λ] (φ₁ φ₂ φ₃ : Cos ι K → Cos ι K → Λ) (q : ℕ), IsKer Γ φ₁ → IsKer Γ φ₂ → IsKer Γ φ₃ →
  (∀ φ ∈ ({φ₁, φ₂, φ₃} : Set (Cos ι K → Cos ι K → Λ)), ∃ c : ℝ, 1 ≤ c ∧ ∀ ε, 0 < ε → ∀ j,
    (∀ f ∈ neg Λ Γ (thinPart X ε) j, kernelOperator₂ φ f ∈ neg Λ Γ (thinPart X (ε / c)) j) ∧
    (∀ f ∈ neg Λ Γ (thinPartLines X ε) j, kernelOperator₂ (diagonalProductKernel X.Lin φ) f ∈ neg Λ Γ (thinPartLines X (ε / c)) j) ∧
    (∀ f ∈ neg Λ Γ (thinPartPlanes X ε) j, kernelOperator₂ (diagonalProductKernel X.Pln φ) f ∈ neg Λ Γ (thinPartPlanes X (ε / c)) j) ∧
    (∀ f ∈ neg Λ Γ (thinPartFlags X ε) j, kernelOperator₂ (diagonalProductKernel X.Flag φ) f ∈ neg Λ Γ (thinPartFlags X (ε / c)) j)) →
  (∀ c ∈ cyc (cpt Λ Γ (Set.univ : Set (Cos ι K × X.D))) (q + 1), kernelOperator₂ φ₁ c ∈ coboundaryFamily₂ (cpt Λ Γ Set.univ) (q + 1)) →
  (∀ c ∈ cyc (invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D)) (q + 1), kernelOperator₂ (diagonalProductKernel X.Lin φ₂) c ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1)) →
  (∀ c ∈ cyc (invt Λ Γ (S := X.Flag × Cos ι K) (D := X.D)) q, kernelOperator₂ (diagonalProductKernel X.Flag φ₃) c ∈ coboundaryFamily₂ (invt Λ Γ) q) →
  (∀ b ∈ cyc (invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D)) q, ∃ f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) q,
    kernelOperator₂ (diagonalProductKernel X.Pln φ₁) (kernelOperator₂ (diagonalProductKernel X.Pln φ₃) b) - pull snd' q f ∈ coboundaryFamily₂ (invt Λ Γ) q) ∧
  ∀ f ∈ cyc (invt Λ Γ (S := Cos ι K) (D := X.D)) (q + 1), pull (snd' (Y := X.Pln)) (q + 1) f ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1) →
    kernelOperator₂ φ₁ (kernelOperator₂ φ₃ (kernelOperator₂ φ₂ f)) ∈ coboundaryFamily₂ (invt Λ Γ) (q + 1)
def TopFinH : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (_ : Geom ι K n)
  (R : Type) [CommRing R] [IsNoetherianRing R], NoDiv R → ∀ r,
  Module.Finite R (groupHomology (Rep.ofMulAction R Γ (Cos ι K)) r) ∧
  (n < r → Subsingleton (groupHomology (Rep.ofMulAction R Γ (Cos ι K)) r))
end ArithmeticGroupCohomology.Top
end
end
section
open CategoryTheory groupHomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

def h0e (A : Rep Λ Γ) : groupHomology A 0 ≃ₗ[Λ] A.ρ.Coinvariants := (H0Iso A).toLinearEquiv

theorem h0e_naturality {A B : Rep Λ Γ} (f : A ⟶ B) (x : groupHomology A 0) :
    h0e B ((map (MonoidHom.id Γ) f 0).hom x) =
      Representation.Coinvariants.map A.ρ B.ρ f.hom (h0e A x) := by
  have := congr($(map_id_comp_H0Iso_hom f).hom x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem h0e_symm_naturality {A B : Rep Λ Γ} (f : A ⟶ B) (y : A.ρ.Coinvariants) :
    (map (MonoidHom.id Γ) f 0).hom ((h0e A).symm y) =
      (h0e B).symm (Representation.Coinvariants.map A.ρ B.ρ f.hom y) := by
  apply (h0e B).injective
  rw [h0e_naturality]; simp


section les
variable {X : ShortComplex (Rep Λ Γ)} (hX : X.ShortExact)
include hX

theorem delta_one_zero_injective (h1 : Subsingleton (groupHomology X.X₂ 1)) : Function.Injective (δ hX 1 0 rfl).hom := by
  have := mono_δ_of_isZero hX 0 (ModuleCat.isZero_of_subsingleton _)
  exact (ModuleCat.mono_iff_injective _).1 this

theorem exists_delta_one_zero_eq (y : groupHomology X.X₁ 0) (hy : (map (MonoidHom.id Γ) X.f 0).hom y = 0) :
    ∃ x, (δ hX 1 0 rfl).hom x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₁_exact hX (i := 1) (j := 0) rfl) y hy

theorem map_delta_one_zero (x : groupHomology X.X₃ 1) : (map (MonoidHom.id Γ) X.f 0).hom ((δ hX 1 0 rfl).hom x) = 0 :=
  congr($((mapShortComplex₁ hX (i := 1) (j := 0) rfl).zero).hom x)

theorem delta_bijective_of_subsingleton (i : ℕ) (h : Subsingleton (groupHomology X.X₂ (i + 1))) (h' : Subsingleton (groupHomology X.X₂ i)) :
    Function.Bijective (δ hX (i + 1) i rfl).hom := by
  have := isIso_δ_of_isZero hX i (ModuleCat.isZero_of_subsingleton _) (ModuleCat.isZero_of_subsingleton _)
  exact ConcreteCategory.bijective_of_isIso (δ hX (i + 1) i rfl)

theorem subsingleton_groupHomology_succ_of_shortExact (i : ℕ) (h : Subsingleton (groupHomology X.X₂ (i + 1))) (h' : Subsingleton (groupHomology X.X₁ i)) :
    Subsingleton (groupHomology X.X₃ (i + 1)) := by
  constructor; intro a b
  have hi : Function.Injective (δ hX (i + 1) i rfl).hom := by
    have := mono_δ_of_isZero hX i (ModuleCat.isZero_of_subsingleton _)
    exact (ModuleCat.mono_iff_injective _).1 this
  exact hi (Subsingleton.elim _ _)

theorem h0_exact (y : groupHomology X.X₂ 0) (hy : (map (MonoidHom.id Γ) X.g 0).hom y = 0) :
    ∃ x, (map (MonoidHom.id Γ) X.f 0).hom x = y :=
  (ShortComplex.moduleCat_exact_iff _).1 (mapShortComplex₂_exact hX 0) y hy

theorem h0_inj (h : Subsingleton (groupHomology X.X₃ 1)) : Function.Injective (map (MonoidHom.id Γ) X.f 0).hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro y hy
  obtain ⟨x, hx⟩ := exists_delta_one_zero_eq hX y hy
  rw [← hx, Subsingleton.elim x 0, map_zero]; exact Submodule.zero_mem _

end les

theorem d_nat {X Y : ShortComplex (Rep Λ Γ)} (hX : X.ShortExact) (hY : Y.ShortExact) (φ : X ⟶ Y) (i j : ℕ)
    (hij : j + 1 = i) (x : groupHomology X.X₃ i) :
    (δ hY i j hij).hom ((map (MonoidHom.id Γ) φ.τ₃ i).hom x) =
      (map (MonoidHom.id Γ) φ.τ₁ j).hom ((δ hX i j hij).hom x) := by
  have := HomologicalComplex.HomologySequence.δ_naturality ((chainsFunctor Λ Γ).mapShortComplex.map φ)
    (map_chainsFunctor_shortExact hX) (map_chainsFunctor_shortExact hY) i j (by simp [← hij])
  exact (congr($(this).hom x)).symm

end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.CochainClassMaps
open ArithmeticGroupCohomology.Top
variable {S D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]

section gen
variable {q : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} {hP : Stab (Γ := Γ) P} {hQ : Stab (Γ := Γ) Q}

abbrev qq (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q) (c : AlexanderSpanierCochain₂ S D Λ q) (hc : c ∈ P) :
    (qRep Γ P Q hP hQ).V :=
  Submodule.Quotient.mk (p := Q.comap P.subtype) ⟨c, hc⟩

theorem qq_surjective₃ (x : (qRep Γ P Q hP hQ).V) : ∃ c, ∃ hc : c ∈ P, qq hP hQ c hc = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ c => exact ⟨c.1, c.2, rfl⟩

theorem subquotientMk_eq_iff {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) (hc' : c' ∈ P) :
    qq hP hQ c hc = qq hP hQ c' hc' ↔ c - c' ∈ Q :=
  Submodule.Quotient.eq _

theorem qq_eq_zero_iff {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) : qq hP hQ c hc = 0 ↔ c ∈ Q :=
  Submodule.Quotient.mk_eq_zero _

theorem subquotientMk_add {c c' : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) (hc' : c' ∈ P) :
    qq hP hQ (c + c') (P.add_mem hc hc') = qq hP hQ c hc + qq hP hQ c' hc' := rfl

theorem subquotientMk_smul (a : Λ) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) :
    qq hP hQ (a • c) (P.smul_mem a hc) = a • qq hP hQ c hc := rfl

theorem qRep_rho_qq (γ : Γ) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) :
    (qRep Γ P Q hP hQ).ρ γ (qq hP hQ c hc) = qq hP hQ (trans Λ Γ q γ c) (hP γ c hc) := rfl

def rel (P : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)) : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q) :=
  Submodule.span Λ {f | ∃ γ : Γ, ∃ c' ∈ P, f = trans Λ Γ q γ c' - c'}

theorem rel_le (hP : Stab (Γ := Γ) P) : rel (Γ := Γ) P ≤ P := by
  rw [rel, Submodule.span_le]
  rintro f ⟨γ, c', hc', rfl⟩
  exact P.sub_mem (hP γ c' hc') hc'

theorem coinvariants_mk_qq_eq_zero_of_mem_rel {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) (h : c ∈ rel (Γ := Γ) P ⊔ Q) :
    Representation.Coinvariants.mk (qRep Γ P Q hP hQ).ρ (qq hP hQ c hc) = 0 := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  have hyP : y ∈ P := rel_le hP hy
  have hzP : z ∈ P := by simpa using P.sub_mem hc hyP
  rw [subquotientMk_add hyP hzP, (qq_eq_zero_iff hzP).2 hz, add_zero]
  clear hc hz hzP h
  induction hy using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, c', hc', rfl⟩ := hf
    rw [Representation.Coinvariants.mk_eq_zero]
    have : qq hP hQ (trans Λ Γ q γ c' - c') hyP = (qRep Γ P Q hP hQ).ρ γ (qq hP hQ c' hc') - qq hP hQ c' hc' := rfl
    rw [this]; exact Representation.Coinvariants.sub_mem_ker _ _
  | zero => exact map_zero (Representation.Coinvariants.mk (qRep Γ P Q hP hQ).ρ)
  | add a b ha hb iha ihb =>
    have haP := rel_le hP ha
    have hbP := rel_le hP hb
    rw [show qq hP hQ (a + b) hyP = qq hP hQ a haP + qq hP hQ b hbP from rfl, map_add, iha, ihb, add_zero]
  | smul t a ha iha =>
    have haP := rel_le hP ha
    rw [show qq hP hQ (t • a) hyP = t • qq hP hQ a haP from rfl, map_smul, iha, smul_zero]

theorem coinvariants_mk_qq_eq_zero_iff {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) :
    Representation.Coinvariants.mk (qRep Γ P Q hP hQ).ρ (qq hP hQ c hc) = 0 ↔ c ∈ rel (Γ := Γ) P ⊔ Q := by
  refine ⟨fun h => ?_, coinvariants_mk_qq_eq_zero_of_mem_rel hc⟩
  rw [Representation.Coinvariants.mk_eq_zero] at h
  suffices H : ∀ k ∈ Representation.Coinvariants.ker (qRep Γ P Q hP hQ).ρ, ∀ c (hc : c ∈ P),
      qq hP hQ c hc = k → c ∈ rel (Γ := Γ) P ⊔ Q from H _ h c hc rfl
  intro k hk
  induction hk using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨γ, v⟩, rfl⟩ := hf
    obtain ⟨c', hc', rfl⟩ := qq_surjective₃ v
    intro c hc he
    have he' : qq hP hQ c hc = qq hP hQ (trans Λ Γ q γ c' - c') (P.sub_mem (hP γ c' hc') hc') := he
    rw [subquotientMk_eq_iff] at he'
    have : c = (c - (trans Λ Γ q γ c' - c')) + (trans Λ Γ q γ c' - c') := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right he')
      (Submodule.mem_sup_left (Submodule.subset_span ⟨γ, c', hc', rfl⟩))
  | zero =>
    intro c hc he
    exact Submodule.mem_sup_right ((qq_eq_zero_iff hc).1 he)
  | add a b _ _ iha ihb =>
    intro c hc he
    obtain ⟨ca, hca, rfl⟩ := qq_surjective₃ a
    obtain ⟨cb, hcb, rfl⟩ := qq_surjective₃ b
    have e1 := iha ca hca rfl
    have e2 := ihb cb hcb rfl
    rw [← subquotientMk_add hca hcb, subquotientMk_eq_iff] at he
    have : c = (c - (ca + cb)) + ca + cb := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_right he) e1) e2
  | smul t a _ iha =>
    intro c hc he
    obtain ⟨ca, hca, rfl⟩ := qq_surjective₃ a
    have e1 := iha ca hca rfl
    rw [← subquotientMk_smul t hca, subquotientMk_eq_iff] at he
    have : c = (c - t • ca) + t • ca := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right he) (Submodule.smul_mem _ t e1)

end gen

section hom
variable {q q' : ℕ} {P Q : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q)} {hP : Stab (Γ := Γ) P} {hQ : Stab (Γ := Γ) Q}
  {P' Q' : Submodule Λ (AlexanderSpanierCochain₂ S D Λ q')} {hP' : Stab (Γ := Γ) P'} {hQ' : Stab (Γ := Γ) Q'}

def qHom (hP : Stab (Γ := Γ) P) (hQ : Stab (Γ := Γ) Q) (hP' : Stab (Γ := Γ) P') (hQ' : Stab (Γ := Γ) Q')
    (f : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q') (hfP : ∀ c ∈ P, f c ∈ P') (hfQ : ∀ c ∈ P, c ∈ Q → f c ∈ Q')
    (hf : ∀ γ c, f (trans Λ Γ q γ c) = trans Λ Γ q' γ (f c)) : qRep Γ P Q hP hQ ⟶ qRep Γ P' Q' hP' hQ' :=
  Rep.ofHom
    { toLinearMap := Submodule.mapQ _ _ (f.restrict hfP) (fun c hc => hfQ c.1 c.2 hc)
      isIntertwining' := fun γ => by
        apply Submodule.linearMap_qext; ext c
        exact congrArg (Submodule.Quotient.mk (p := Q'.comap P'.subtype)) (Subtype.ext (hf γ c.1)) }

theorem subquotientHom_mk (f : AlexanderSpanierCochain₂ S D Λ q →ₗ[Λ] AlexanderSpanierCochain₂ S D Λ q') (hfP : ∀ c ∈ P, f c ∈ P') (hfQ : ∀ c ∈ P, c ∈ Q → f c ∈ Q')
    (hf : ∀ γ c, f (trans Λ Γ q γ c) = trans Λ Γ q' γ (f c)) {c : AlexanderSpanierCochain₂ S D Λ q} (hc : c ∈ P) :
    (qHom hP hQ hP' hQ' f hfP hfQ hf).hom (qq hP hQ c hc) = qq hP' hQ' (f c) (hfP c hc) := rfl

end hom
end ArithmeticGroupCohomology.CochainClassMaps
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.ThinPartSurjectivity
open ArithmeticGroupCohomology.Top
section gen
variable {S S' D Λ Γ : Type} [CommRing Λ] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ S']
  [MulAction Γ D]

theorem invt_dif {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ invt Λ Γ q) : dif q f ∈ invt Λ Γ (q + 1) := by
  intro γ σ x
  show ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) * f σ (fun j => x (i.succAbove j))
  exact Finset.sum_congr rfl fun i _ => congrArg _ (hf γ σ fun j => x (i.succAbove j))

theorem invt_pull (π : S' → S) (hπ : ∀ (γ : Γ) s, π (γ • s) = γ • π s) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q}
    (hf : f ∈ invt Λ Γ q) : pull π q f ∈ invt Λ Γ q := by
  intro γ σ x
  show f (π (γ • σ)) (fun i => γ • x i) = f (π σ) x
  rw [hπ]; exact hf γ (π σ) x

theorem van_pull (π : S' → S) {U : Set (S × D)} {U' : Set (S' × D)} (h : ∀ p ∈ U', (π p.1, p.2) ∈ U) {q : ℕ}
    {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ U q) : pull π q f ∈ van Λ U' q := fun p hp => hf _ (h p hp)

theorem van_anti {U U' : Set (S × D)} (h : U ⊆ U') {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ q} (hf : f ∈ van Λ U' q) :
    f ∈ van Λ U q := fun p hp => hf p (h hp)

theorem dif_pull (π : S' → S) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif q (pull π q f) = pull π (q + 1) (dif q f) :=
  (alg S S' D D Λ).2.2.1 π q f

theorem dif_dif' (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) : dif (q + 1) (dif q f) = 0 := (alg S S D D Λ).1 q f

theorem exists_dif_eq_of_isExactFamily {P : Fam S D Λ} (hE : IsExactFamily₂ P) {q : ℕ} {f : AlexanderSpanierCochain₂ S D Λ (q + 1)} (hf : f ∈ P (q + 1))
    (hd : dif (q + 1) f = 0) : ∃ g ∈ P q, dif q g = f := by
  have h := hE (q + 1) (Submodule.mem_inf.2 ⟨hf, LinearMap.mem_ker.2 hd⟩)
  exact Submodule.mem_map.1 h

theorem eq_zero_of_isExactFamily_of_dif_eq_zero {P : Fam S D Λ} (hE : IsExactFamily₂ P) {f : AlexanderSpanierCochain₂ S D Λ 0} (hf : f ∈ P 0) (hd : dif 0 f = 0) : f = 0 := by
  have h := hE 0 (Submodule.mem_inf.2 ⟨hf, LinearMap.mem_ker.2 hd⟩)
  exact (Submodule.mem_bot Λ).1 h

end gen
section geom
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)

theorem thinPartLines_subset_one {ε : ℝ} (h : ε ≤ 1) : thinPartLines X ε ⊆ thinPartLines X 1 := fun _ hp => lt_of_lt_of_le hp h

theorem thinPartPlanes_subset_one {ε : ℝ} (h : ε ≤ 1) : thinPartPlanes X ε ⊆ thinPartPlanes X 1 := by
  rintro p ⟨l, l', hne, h1, h2, h3, h4⟩
  exact ⟨l, l', hne, h1, h2, lt_of_lt_of_le h3 h, lt_of_lt_of_le h4 h⟩

theorem thinPartFlags_subset_one {ε : ℝ} (h : ε ≤ 1) : thinPartFlags X ε ⊆ thinPartFlags X 1 := fun p hp =>
  ⟨thinPartLines_subset_one X h hp.1, thinPartPlanes_subset_one X h hp.2⟩

theorem mem_thinPart_of_mem_thinPartPlanes (ε : ℝ) : ∀ p ∈ thinPartPlanes X ε, (snd' p.1, p.2) ∈ thinPart X ε := by
  rintro p ⟨l, _, _, _, _, h3, _⟩
  exact ⟨l, h3⟩

theorem mem_thinPartLines_of_mem_thinPartFlags (ε : ℝ) : ∀ p ∈ thinPartFlags X ε, (flL X p.1, p.2) ∈ thinPartLines X ε := fun _ hp => hp.1

theorem mem_thinPartPlanes_of_mem_thinPartFlags (ε : ℝ) : ∀ p ∈ thinPartFlags X ε, (flagToPlane X p.1, p.2) ∈ thinPartPlanes X ε := fun _ hp => hp.2

theorem snd_eqv {Y : Type} [MulAction Γ Y] (γ : Γ) (p : Y × Cos ι K) : snd' (γ • p) = γ • snd' p := rfl

theorem flL_smul (γ : Γ) (p : X.Flag × Cos ι K) : flL X (γ • p) = γ • flL X p := rfl

theorem flagToPlane_smul (γ : Γ) (p : X.Flag × Cos ι K) : flagToPlane X (γ • p) = γ • flagToPlane X p := rfl

end geom
end ArithmeticGroupCohomology.Top.ThinPartSurjectivity
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.Top.ThinPartSurjectivity
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)
  {Λ : Type} [CommRing Λ]

theorem step0 (hM : MayerVietorisThinPart) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (c : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ 0)
    (hc : c ∈ cyc (neg Λ Γ (thinPart X ε)) 0) :
    ∃ c₁ ∈ cyc (neg Λ Γ (thinPart X 1)) 0, c - c₁ ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) 0 := by
  obtain ⟨⟨hci, hcv⟩, hcd⟩ := hc
  have hcd' : dif 0 c = 0 := LinearMap.mem_ker.1 hcd
  obtain ⟨-, eL, -, -, m1, -, -⟩ := hM Γ 𝒢 ι K n X Λ ε h0 h1
  obtain ⟨-, -, -, -, m1', -, -⟩ := hM Γ 𝒢 ι K n X Λ 1 one_pos le_rfl
  have hL : pull (snd' (Y := X.Lin)) 0 c = 0 :=
    eq_zero_of_isExactFamily_of_dif_eq_zero eL ⟨invt_pull _ (snd_eqv (K := K)) hci, (m1 0 c hci).1 hcv⟩ (by rw [dif_pull, hcd', map_zero])
  refine ⟨c, ⟨⟨hci, (m1' 0 c hci).2 (by rw [hL]; exact zero_mem _)⟩, hcd⟩, ?_⟩
  rw [sub_self]; exact zero_mem _

theorem step1 (hM : MayerVietorisThinPart) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (c : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ 1)
    (hc : c ∈ cyc (neg Λ Γ (thinPart X ε)) 1) :
    ∃ c₁ ∈ cyc (neg Λ Γ (thinPart X 1)) 1, c - c₁ ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) 1 := by
  obtain ⟨⟨hci, hcv⟩, hcd⟩ := hc
  have hcd' : dif 1 c = 0 := LinearMap.mem_ker.1 hcd
  obtain ⟨-, eL, eP, eF, m1, -, -⟩ := hM Γ 𝒢 ι K n X Λ ε h0 h1
  obtain ⟨-, -, -, -, m1', m2', -⟩ := hM Γ 𝒢 ι K n X Λ 1 one_pos le_rfl
  obtain ⟨la, hla, hlaE⟩ := exists_dif_eq_of_isExactFamily eL (f := pull (snd' (Y := X.Lin)) 1 c)
    ⟨invt_pull _ (snd_eqv (K := K)) hci, (m1 1 c hci).1 hcv⟩ (by rw [dif_pull, hcd', map_zero])
  obtain ⟨pa, hpa, hpaE⟩ := exists_dif_eq_of_isExactFamily eP (f := pull (snd' (Y := X.Pln)) 1 c)
    ⟨invt_pull _ (snd_eqv (K := K)) hci, van_pull _ (mem_thinPart_of_mem_thinPartPlanes X ε) hcv⟩ (by rw [dif_pull, hcd', map_zero])
  have he : pull (flL X) 0 la - pull (flagToPlane X) 0 pa = 0 := by
    refine eq_zero_of_isExactFamily_of_dif_eq_zero eF ⟨sub_mem (invt_pull _ (flL_smul X) hla.1) (invt_pull _ (flagToPlane_smul X) hpa.1),
      sub_mem (van_pull _ (mem_thinPartLines_of_mem_thinPartFlags X ε) hla.2) (van_pull _ (mem_thinPartPlanes_of_mem_thinPartFlags X ε) hpa.2)⟩ ?_
    rw [map_sub, dif_pull, dif_pull, hlaE, hpaE]
    exact sub_self _
  obtain ⟨φ, hφ, hφL, -⟩ := m2' 0 la hla.1 pa hpa.1 (by rw [he]; exact zero_mem _)
  have hdφ : dif 0 φ ∈ invt Λ Γ 1 := invt_dif hφ
  refine ⟨c - dif 0 φ, ⟨⟨sub_mem hci hdφ, (m1' 1 _ (sub_mem hci hdφ)).2 ?_⟩, ?_⟩, ?_⟩
  · have : pull (snd' (Y := X.Lin)) 1 (c - dif 0 φ) = dif 0 (la - pull snd' 0 φ) := by
      rw [map_sub, map_sub, hlaE, dif_pull]
    rw [this]; exact ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hφL
  · exact LinearMap.mem_ker.2 (by rw [map_sub, hcd', dif_dif', sub_zero])
  · rw [sub_sub_cancel]
    refine Submodule.mem_map.2 ⟨φ, ⟨hφ, (m1 0 φ hφ).2 ?_⟩, rfl⟩
    have : pull (snd' (Y := X.Lin)) 0 φ = la - (la - pull snd' 0 φ) := by abel
    rw [this]
    exact sub_mem hla.2 (van_anti (thinPartLines_subset_one X h1) hφL)

theorem step2 (hM : MayerVietorisThinPart) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (k : ℕ) (c : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ (k + 2))
    (hc : c ∈ cyc (neg Λ Γ (thinPart X ε)) (k + 2)) :
    ∃ c₁ ∈ cyc (neg Λ Γ (thinPart X 1)) (k + 2), c - c₁ ∈ coboundaryFamily₂ (neg Λ Γ (thinPart X ε)) (k + 2) := by
  obtain ⟨⟨hci, hcv⟩, hcd⟩ := hc
  have hcd' : dif (k + 2) c = 0 := LinearMap.mem_ker.1 hcd
  obtain ⟨-, eL, eP, eF, m1, m2, -⟩ := hM Γ 𝒢 ι K n X Λ ε h0 h1
  obtain ⟨-, -, -, -, m1', m2', m3'⟩ := hM Γ 𝒢 ι K n X Λ 1 one_pos le_rfl
  obtain ⟨la, hla, hlaE⟩ := exists_dif_eq_of_isExactFamily eL (f := pull (snd' (Y := X.Lin)) (k + 2) c)
    ⟨invt_pull _ (snd_eqv (K := K)) hci, (m1 _ c hci).1 hcv⟩ (by rw [dif_pull, hcd', map_zero])
  obtain ⟨pa, hpa, hpaE⟩ := exists_dif_eq_of_isExactFamily eP (f := pull (snd' (Y := X.Pln)) (k + 2) c)
    ⟨invt_pull _ (snd_eqv (K := K)) hci, van_pull _ (mem_thinPart_of_mem_thinPartPlanes X ε) hcv⟩ (by rw [dif_pull, hcd', map_zero])
  obtain ⟨m, hm, hmE⟩ := exists_dif_eq_of_isExactFamily eF (f := pull (flL X) (k + 1) la - pull (flagToPlane X) (k + 1) pa)
    ⟨sub_mem (invt_pull _ (flL_smul X) hla.1) (invt_pull _ (flagToPlane_smul X) hpa.1),
      sub_mem (van_pull _ (mem_thinPartLines_of_mem_thinPartFlags X ε) hla.2) (van_pull _ (mem_thinPartPlanes_of_mem_thinPartFlags X ε) hpa.2)⟩
    (by rw [map_sub, dif_pull, dif_pull, hlaE, hpaE]; exact sub_self _)
  obtain ⟨α, hα, β, hβ, hμ⟩ := m3' k m hm.1
  have key : pull (flL X) (k + 1) (la - dif k α) - pull (flagToPlane X) (k + 1) (pa - dif k β) ∈ van Λ (thinPartFlags X 1) (k + 1) := by
    have : pull (flL X) (k + 1) (la - dif k α) - pull (flagToPlane X) (k + 1) (pa - dif k β) =
        -(dif k (pull (flL X) k α - pull (flagToPlane X) k β - m)) := by
      rw [map_sub (dif k), map_sub (dif k), hmE, dif_pull, dif_pull]; simp only [map_sub]; abel
    rw [this]; exact neg_mem (ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hμ)
  obtain ⟨φ, hφ, hφL, -⟩ := m2' (k + 1) (la - dif k α) (sub_mem hla.1 (invt_dif hα))
    (pa - dif k β) (sub_mem hpa.1 (invt_dif hβ)) key
  have hab : pull (flL X) k α - pull (flagToPlane X) k β ∈ van Λ (thinPartFlags X ε) k := by
    have : pull (flL X) k α - pull (flagToPlane X) k β = (pull (flL X) k α - pull (flagToPlane X) k β - m) + m := by abel
    rw [this]; exact add_mem (van_anti (thinPartFlags_subset_one X h1) hμ) hm.2
  obtain ⟨Φ, hΦ, hΦL, -⟩ := m2 k α hα β hβ hab
  have hdφ : dif (k + 1) φ ∈ invt Λ Γ (k + 2) := invt_dif hφ
  refine ⟨c - dif (k + 1) φ, ⟨⟨sub_mem hci hdφ, (m1' _ _ (sub_mem hci hdφ)).2 ?_⟩, ?_⟩, ?_⟩
  · have : pull (snd' (Y := X.Lin)) (k + 2) (c - dif (k + 1) φ) =
        dif (k + 1) ((la - dif k α) - pull snd' (k + 1) φ) := by
      rw [map_sub, map_sub, map_sub, dif_dif', hlaE, dif_pull, sub_zero]
    rw [this]; exact ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hφL
  · exact LinearMap.mem_ker.2 (by rw [map_sub, hcd', dif_dif', sub_zero])
  · rw [sub_sub_cancel]
    have hn : φ + dif k Φ ∈ invt Λ Γ (k + 1) := add_mem hφ (invt_dif hΦ)
    refine Submodule.mem_map.2 ⟨φ + dif k Φ, ⟨hn, (m1 _ _ hn).2 ?_⟩, by rw [map_add, dif_dif', add_zero]⟩
    have : pull (snd' (Y := X.Lin)) (k + 1) (φ + dif k Φ) =
        la - ((la - dif k α) - pull snd' (k + 1) φ) - dif k (α - pull snd' k Φ) := by
      simp only [map_add, map_sub, dif_pull]; abel
    rw [this]
    exact sub_mem (sub_mem hla.2 (van_anti (thinPartLines_subset_one X h1) hφL)) (ArithmeticGroupCohomology.CoboundaryZigzag.dif_van hΦL)

theorem epsSurj_of (hM : MayerVietorisThinPart) : EpsSurj := by
  intro Γ 𝒢 _ _ ι K n X Λ _ ε h0 h1 q c hc
  match q, c, hc with
  | 0, c, hc => exact step0 X hM h0 h1 c hc
  | 1, c, hc => exact step1 X hM h0 h1 c hc
  | k + 2, c, hc => exact step2 X hM h0 h1 k c hc

end ArithmeticGroupCohomology.Top.ThinPartSurjectivity
end
end
section
noncomputable section
namespace ArithmeticGroupCohomology.Top

theorem geometricDatumNice₂ : GeometricDatumNice := fun _ _ _ _ _ _ _ X =>
  ⟨ThickPartCocompact.nice_geom X, ThickPartCocompact.isInvariantOpen_setB X, ThickPartCocompact.exists_sat_inter_thinPart_eq_empty X, ThickPartCocompact.exists_cpc_compl_thinPart_subset_sat X⟩

end ArithmeticGroupCohomology.Top
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

lemma out_smul (γ : Γ) (σ : Cos ι K) : ∃ k ∈ K, rep (γ • σ) = ι γ * rep σ * k := by
  have h1 : (QuotientGroup.mk (rep (γ • σ)) : 𝒢 ⧸ K) = QuotientGroup.mk (ι γ * rep σ) := by
    have e1 : @Eq (Cos ι K) (QuotientGroup.mk (rep (γ • σ))) (γ • σ) := Quotient.out_eq _
    have e2 : @Eq (Cos ι K) (QuotientGroup.mk (rep σ)) σ := Quotient.out_eq _
    have key : ∀ τ : 𝒢 ⧸ K, @Eq (Cos ι K) (γ • (show Cos ι K from τ)) (ι γ • τ : 𝒢 ⧸ K) := fun _ => rfl
    have e3 := key (QuotientGroup.mk (rep σ))
    rw [MulAction.Quotient.smul_mk] at e3
    refine e1.trans (Eq.trans ?_ e3)
    rw [e2]
  refine ⟨(ι γ * rep σ)⁻¹ * rep (γ • σ), QuotientGroup.eq.mp h1.symm, ?_⟩
  group

def lineHeight (X : Geom ι K n) (ℓ : X.Lin) (σ : Cos ι K) (x : X.D) : ℝ := X.ht ℓ (rep σ) x

lemma lineHeight_smul (X : Geom ι K n) (γ : Γ) (ℓ : X.Lin) (σ : Cos ι K) (x : X.D) :
    lineHeight X (γ • ℓ) (γ • σ) (γ • x) = lineHeight X ℓ σ x := by
  obtain ⟨k, hk, e⟩ := out_smul γ σ
  simp only [lineHeight, e, X.invK _ _ _ _ hk, X.inv]

lemma short_iff (X : Geom ι K n) (ε : ℝ) (ℓ : X.Lin) (σ : Cos ι K) (x : X.D) :
    Short X ε ℓ σ x ↔ lineHeight X ℓ σ x < ε := Iff.rfl

lemma lineHeight_cont (X : Geom ι K n) (ℓ : X.Lin) (σ : Cos ι K) : Continuous (lineHeight X ℓ σ) := X.cont _ _

lemma isSec_pull {Y S D : Type} [TopologicalSpace D] [MulAction Γ Y] [MulAction Γ S] [MulAction Γ D]
    (s : S × D → Γ) (hs : IsSec Γ s) (π : Y → S) (hπ : ∀ (γ : Γ) y, π (γ • y) = γ • π y) :
    IsSec Γ (fun p : Y × D => s (π p.1, p.2)) := by
  refine ⟨fun γ p => ?_, fun σ x => hs.2 (π σ) x⟩
  have := hs.1 γ (π p.1, p.2)
  simpa [hπ] using this

lemma cellTop {D : Type} [TopologicalSpace D] (e : D ≃ₜ (Fin n → ℝ)) :
    T2Space D ∧ LocallyCompactSpace D ∧ SecondCountableTopology D :=
  ⟨e.isEmbedding.t2Space, e.isOpenEmbedding.locallyCompactSpace, e.secondCountableTopology⟩

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ : Type} [Group Γ]

def eqChoice {P L : Type} [MulAction Γ P] [MulAction Γ L] (s : P → Γ) (A : P → Set L) (p : P) : Option L :=
  if h : (A ((s p)⁻¹ • p)).Nonempty then some (s p • h.some) else none

lemma eqChoice_smul {P L : Type} [MulAction Γ P] [MulAction Γ L] (s : P → Γ) (A : P → Set L)
    (hs : ∀ (γ : Γ) p, s (γ • p) = γ * s p) (γ : Γ) (p : P) :
    eqChoice s A (γ • p) = (eqChoice s A p).map (γ • ·) := by
  have e : (s (γ • p))⁻¹ • (γ • p) = (s p)⁻¹ • p := by
    rw [hs, mul_inv_rev, mul_smul, inv_smul_smul]
  simp only [eqChoice, e]
  split_ifs with h
  · simp [hs, mul_smul]
  · rfl

lemma eqChoice_mem {P L : Type} [MulAction Γ P] [MulAction Γ L] (s : P → Γ) (A : P → Set L)
    (hA : ∀ (γ : Γ) p ℓ, ℓ ∈ A p → γ • ℓ ∈ A (γ • p)) {p : P} {ℓ : L} (h : eqChoice s A p = some ℓ) : ℓ ∈ A p := by
  unfold eqChoice at h
  split_ifs at h with h'
  cases h
  have := hA (s p) _ _ h'.some_mem
  rwa [smul_inv_smul] at this

lemma eqChoice_some {P L : Type} [MulAction Γ P] [MulAction Γ L] (s : P → Γ) (A : P → Set L)
    (hA : ∀ (γ : Γ) p ℓ, ℓ ∈ A p → γ • ℓ ∈ A (γ • p)) {p : P} (hp : (A p).Nonempty) : ∃ ℓ, eqChoice s A p = some ℓ := by
  have : (A ((s p)⁻¹ • p)).Nonempty := ⟨_, hA (s p)⁻¹ _ _ hp.some_mem⟩
  exact ⟨s p • this.some, by simp only [eqChoice, dif_pos this]⟩

lemma starLem {D : Type} [TopologicalSpace D] {r : ℕ} (φ : D → Fin r → ℝ) (hφ : IsEmbedding φ)
    (U C : Set D) (hC : IsCompact C) (x0 : D) (hx0 : x0 ∈ U)
    (hseg : ∀ c ∈ C, segment ℝ (φ x0) (φ c) ⊆ φ '' U) : StarHull U C := by
  set F : ℝ × D → (Fin r → ℝ) := fun p => (1 - p.1) • φ x0 + p.1 • φ p.2 with hF
  set T : Set (Fin r → ℝ) := insert (φ x0) (F '' (Set.Icc 0 1 ×ˢ C)) with hT
  have memT : ∀ w, w ∈ F '' (Set.Icc 0 1 ×ˢ C) ↔ ∃ c ∈ C, w ∈ segment ℝ (φ x0) (φ c) := by
    intro w; constructor
    · rintro ⟨⟨θ, c⟩, ⟨hθ, hc⟩, rfl⟩
      exact ⟨c, hc, by rw [segment_eq_image]; exact ⟨θ, hθ, rfl⟩⟩
    · rintro ⟨c, hc, hw⟩
      rw [segment_eq_image] at hw
      obtain ⟨θ, hθ, rfl⟩ := hw
      exact ⟨(θ, c), ⟨hθ, hc⟩, rfl⟩
  have TU : T ⊆ φ '' U := by
    rintro w (rfl | hw)
    · exact ⟨x0, hx0, rfl⟩
    · obtain ⟨c, hc, hw⟩ := (memT w).1 hw; exact hseg c hc hw
  have Tc : IsCompact T := by
    refine IsCompact.insert ?_ _
    refine (isCompact_Icc.prod hC).image ?_
    have := hφ.continuous
    fun_prop
  refine ⟨φ ⁻¹' T, (hφ.isInducing.isCompact_preimage_iff (TU.trans (Set.image_subset_range _ _))).2 Tc,
    ?_, ?_, r, φ, hφ, x0, ?_, ?_⟩
  · intro c hc
    exact Or.inr ((memT _).2 ⟨c, hc, right_mem_segment _ _ _⟩)
  · intro y hy
    obtain ⟨u, hu, e⟩ := TU hy
    rwa [← hφ.injective e]
  · exact Or.inl rfl
  · intro y hy
    have sub : segment ℝ (φ x0) (φ y) ⊆ T := by
      rcases hy with h | h
      · rw [h, segment_same]; exact Set.singleton_subset_iff.2 (Or.inl rfl)
      · obtain ⟨c, hc, hw⟩ := (memT _).1 h
        intro w hw'
        exact Or.inr ((memT w).2 ⟨c, hc, (convex_segment _ _).segment_subset (left_mem_segment _ _ _) hw hw'⟩)
    intro w hw
    obtain ⟨u, -, e⟩ := TU (sub hw)
    exact ⟨u, by show φ u ∈ T; rw [e]; exact sub hw, e⟩

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

def inPlane (X : Geom ι K n) (ε : ℝ) (W : X.Pln) (σ : Cos ι K) (x : X.D) : Prop :=
  ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ X.inc ℓ W ∧ X.inc ℓ' W ∧ lineHeight X ℓ σ x < ε ∧ lineHeight X ℓ' σ x < ε

lemma inPlane_smul (X : Geom ι K n) (ε : ℝ) (γ : Γ) {W σ x} (h : inPlane X ε W σ x) :
    inPlane X ε (γ • W) (γ • σ) (γ • x) := by
  obtain ⟨ℓ, ℓ', hne, h1, h2, h3, h4⟩ := h
  exact ⟨γ • ℓ, γ • ℓ', (MulAction.injective γ).ne hne, X.inc_smul _ _ _ h1, X.inc_smul _ _ _ h2,
    by rwa [lineHeight_smul], by rwa [lineHeight_smul]⟩

lemma inPlane_open (X : Geom ι K n) (ε : ℝ) (W σ) : IsOpen {x | inPlane X ε W σ x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨ℓ, ℓ', hne, h1, h2, h3, h4⟩ => ?_
  filter_upwards [(isOpen_lt (lineHeight_cont X ℓ σ) continuous_const).mem_nhds h3,
    (isOpen_lt (lineHeight_cont X ℓ' σ) continuous_const).mem_nhds h4] with y hy hy'
  exact ⟨ℓ, ℓ', hne, h1, h2, hy, hy'⟩

lemma invariantOpen_lines (X : Geom ι K n) (ε : ℝ) : IsInvariantOpen Γ (thinPartLines X ε) := by
  refine ⟨fun p => isOpen_lt (lineHeight_cont X p.1 p.2) continuous_const, fun γ p hp => ?_⟩
  obtain ⟨⟨ℓ, σ⟩, x⟩ := p
  show lineHeight X (γ • ℓ) (γ • σ) (γ • x) < ε
  rw [lineHeight_smul]; exact hp

lemma invariantOpen_planes (X : Geom ι K n) (ε : ℝ) : IsInvariantOpen Γ (thinPartPlanes X ε) := by
  refine ⟨fun p => inPlane_open X ε p.1 p.2, fun γ p hp => ?_⟩
  obtain ⟨⟨W, σ⟩, x⟩ := p
  exact inPlane_smul X ε γ hp

lemma invariantOpen_flags (X : Geom ι K n) (ε : ℝ) : IsInvariantOpen Γ (thinPartFlags X ε) := by
  refine ⟨fun p => (isOpen_lt (lineHeight_cont X p.1.1.1 p.2) continuous_const).inter (inPlane_open X ε p.1.1.2 p.2),
    fun γ p hp => ?_⟩
  obtain ⟨⟨f, σ⟩, x⟩ := p
  refine ⟨?_, inPlane_smul X ε γ hp.2⟩
  show lineHeight X (γ • f.1.1) (γ • σ) (γ • x) < ε
  rw [lineHeight_smul]; exact hp.1

lemma planeHull (X : Geom ι K n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (W : X.Pln) (σ : Cos ι K) (C : Set X.D)
    (hC : IsCompact C) (ℓ₀ : X.Lin) (h₀ : X.inc ℓ₀ W) :
    ∃ (r : ℕ) (φ : X.D → Fin r → ℝ), IsEmbedding φ ∧ (∀ ℓ, X.inc ℓ W → Convex ℝ (φ '' {x | lineHeight X ℓ σ x < ε})) ∧
    ∃ x0, lineHeight X ℓ₀ σ x0 < ε ∧ inPlane X ε W σ x0 ∧
      ∀ ℓ, X.inc ℓ W → (∃ c ∈ C, lineHeight X ℓ σ c < ε) → lineHeight X ℓ σ x0 < ε := by
  have hfin := X.heightLocallyFinite (rep σ) C hC
  obtain ⟨a, b, hab, ha, hb⟩ := X.two W
  obtain ⟨ℓ', hne, h'⟩ : ∃ ℓ', ℓ' ≠ ℓ₀ ∧ X.inc ℓ' W := by
    by_cases e : a = ℓ₀
    · exact ⟨b, fun h => hab (e.trans h.symm), hb⟩
    · exact ⟨a, e, ha⟩
  obtain ⟨r, φ, hφ, hcv, hcom⟩ := X.conv₂ W (rep σ) ε hε
  set s : Finset X.Lin := hfin.toFinset.filter (fun ℓ => X.inc ℓ W) ∪ {ℓ₀, ℓ'} with hs
  obtain ⟨x0, hx0⟩ := hcom s (by
    intro ℓ hℓ
    simp only [hs, Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with ⟨-, h⟩ | rfl | rfl
    · exact h
    · exact h₀
    · exact h')
  refine ⟨r, φ, hφ, hcv, x0, hx0 ℓ₀ (by simp [hs]),
    ⟨ℓ₀, ℓ', hne.symm, h₀, h', hx0 ℓ₀ (by simp [hs]), hx0 ℓ' (by simp [hs])⟩, ?_⟩
  rintro ℓ hℓ ⟨c, hc, hlt⟩
  exact hx0 ℓ (by
    simp only [hs, Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact Or.inl ⟨⟨c, hc, lt_of_lt_of_le hlt hε1⟩, hℓ⟩)

lemma convInter {D : Type} {r : ℕ} (φ : D → Fin r → ℝ) (hφ : Function.Injective φ) (A B : Set D)
    (hA : Convex ℝ (φ '' A)) (hB : Convex ℝ (φ '' B)) : Convex ℝ (φ '' (A ∩ B)) := by
  rw [Set.image_inter hφ]; exact hA.inter hB

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

lemma exact_neg_of_starHull (X : Geom ι K n) (Λ : Type) [CommRing Λ] (hAc : Acyc) {S : Type} [MulAction Γ S]
    (π : S → Cos ι K) (hπ : ∀ (γ : Γ) y, π (γ • y) = γ • π y) (U : Set (S × X.D)) (hU : IsInvariantOpen Γ U)
    (hst : ∀ σ (C : Set X.D), IsCompact C → C ⊆ {x | (σ, x) ∈ U} →
      ∃ x0, (σ, x0) ∈ U ∧ StarHull {x | (σ, x) ∈ U} C) :
    IsExactFamily₂ (neg Λ Γ U) := by
  obtain ⟨s, hs⟩ := secEx (Cos ι K) X.D Γ n (geometricDatumNice₂ Γ 𝒢 ι K n X).1
  obtain ⟨e⟩ := X.cell
  obtain ⟨h1, h2, h3⟩ := cellTop e
  refine eqv S X.D Λ Γ _ U (isSec_pull s hs π hπ) hU (hAc S X.D Λ U hU.1 (fun σ => ?_) fun σ C hC hCU => ?_)
  · obtain ⟨x0, hx, -⟩ := hst σ ∅ isCompact_empty (Set.empty_subset _)
    exact ⟨x0, hx⟩
  · obtain ⟨-, -, h⟩ := hst σ C hC hCU
    exact h

lemma exact_neg_univ (X : Geom ι K n) (Λ : Type) [CommRing Λ] (hAc : Acyc) :
    IsExactFamily₂ (neg Λ Γ (Set.univ : Set (Cos ι K × X.D))) := by
  obtain ⟨e⟩ := X.cell
  refine exact_neg_of_starHull X Λ hAc id (fun _ _ => rfl) _ ⟨fun _ => isOpen_univ, fun _ _ _ => trivial⟩ fun σ C hC _ => ?_
  exact ⟨e.symm 0, trivial, starLem e e.isEmbedding _ C hC (e.symm 0) trivial
    fun _ _ w _ => ⟨e.symm w, trivial, e.apply_symm_apply w⟩⟩

lemma exact_neg_lines (X : Geom ι K n) (Λ : Type) [CommRing Λ] (hAc : Acyc) {ε : ℝ} (hε : 0 < ε) :
    IsExactFamily₂ (neg Λ Γ (thinPartLines X ε)) := by
  refine exact_neg_of_starHull X Λ hAc Prod.snd (fun _ _ => rfl) _ (invariantOpen_lines X ε) fun σ C hC hCU => ?_
  obtain ⟨r, φ, hφ, hcv, x0, hx0⟩ := X.conv₁ σ.1 (rep σ.2) ε hε
  exact ⟨x0, hx0, starLem φ hφ _ C hC x0 hx0 fun c hc =>
    hcv.segment_subset (Set.mem_image_of_mem φ hx0) (Set.mem_image_of_mem φ (hCU hc))⟩

lemma exact_neg_planes (X : Geom ι K n) (Λ : Type) [CommRing Λ] (hAc : Acyc) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsExactFamily₂ (neg Λ Γ (thinPartPlanes X ε)) := by
  refine exact_neg_of_starHull X Λ hAc Prod.snd (fun _ _ => rfl) _ (invariantOpen_planes X ε) fun σ C hC hCU => ?_
  obtain ⟨W, τ⟩ := σ
  obtain ⟨a, b, hab, ha, hb⟩ := X.two W
  obtain ⟨r, φ, hφ, hcv, x0, -, hx0, hall⟩ := planeHull X hε hε1 W τ C hC a ha
  refine ⟨x0, hx0, starLem φ hφ _ C hC x0 hx0 fun c hc => ?_⟩
  obtain ⟨m, m', hne, hm, hm', h1, h2⟩ := hCU hc
  have hcv' := convInter φ hφ.injective _ _ (hcv m hm) (hcv m' hm')
  refine (hcv'.segment_subset (Set.mem_image_of_mem φ ⟨hall m hm ⟨c, hc, h1⟩, hall m' hm' ⟨c, hc, h2⟩⟩)
    (Set.mem_image_of_mem φ ⟨h1, h2⟩)).trans (Set.image_mono ?_)
  exact fun y hy => ⟨m, m', hne, hm, hm', hy.1, hy.2⟩

lemma exact_neg_flags (X : Geom ι K n) (Λ : Type) [CommRing Λ] (hAc : Acyc) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsExactFamily₂ (neg Λ Γ (thinPartFlags X ε)) := by
  refine exact_neg_of_starHull X Λ hAc Prod.snd (fun _ _ => rfl) _ (invariantOpen_flags X ε) fun σ C hC hCU => ?_
  obtain ⟨⟨⟨ℓ, W⟩, hinc⟩, τ⟩ := σ
  obtain ⟨r, φ, hφ, hcv, x0, hℓ0, hx0, hall⟩ := planeHull X hε hε1 W τ C hC ℓ hinc
  refine ⟨x0, ⟨hℓ0, hx0⟩, starLem φ hφ _ C hC x0 ⟨hℓ0, hx0⟩ fun c hc => ?_⟩
  obtain ⟨hℓc, m, m', hne, hm, hm', h1, h2⟩ := hCU hc
  have hcv' := convInter φ hφ.injective _ _ (hcv ℓ hinc)
    (convInter φ hφ.injective _ _ (hcv m hm) (hcv m' hm'))
  refine (hcv'.segment_subset (Set.mem_image_of_mem φ ⟨hℓ0, hall m hm ⟨c, hc, h1⟩, hall m' hm' ⟨c, hc, h2⟩⟩)
    (Set.mem_image_of_mem φ ⟨hℓc, h1, h2⟩)).trans (Set.image_mono ?_)
  exact fun y hy => ⟨hy.1, m, m', hne, hm, hm', hy.2.1, hy.2.2⟩

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

lemma mem_van {S D Λ : Type} [CommRing Λ] [TopologicalSpace D] (U : Set (S × D)) (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) :
    f ∈ van Λ U q ↔ ∀ p ∈ U, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0 := Iff.rfl

lemma mem_invt {S D Λ : Type} [CommRing Λ] [MulAction Γ S] [MulAction Γ D] (q : ℕ) (f : AlexanderSpanierCochain₂ S D Λ q) :
    f ∈ invt Λ Γ q ↔ ∀ (γ : Γ) σ x, f (γ • σ) (fun i => γ • x i) = f σ x := Iff.rfl

lemma mvOne (X : Geom ι K n) (Λ : Type) [CommRing Λ] (ε : ℝ) (q : ℕ) (f : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q) :
    f ∈ van Λ (thinPart X ε) q ↔ pull (snd' (Y := X.Lin)) q f ∈ van Λ (thinPartLines X ε) q := by
  rw [mem_van, mem_van]
  constructor
  · rintro hf ⟨⟨ℓ, σ⟩, x⟩ hp
    exact hf (σ, x) ⟨ℓ, hp⟩
  · rintro hf ⟨σ, x⟩ ⟨ℓ, hp⟩
    exact hf ((ℓ, σ), x) hp

lemma plane_uniq (X : Geom ι K n) {W W' : X.Pln} {σ : Cos ι K} {y : X.D} (h : inPlane X 1 W σ y)
    (h' : inPlane X 1 W' σ y) : W = W' := by
  obtain ⟨a, b, hab, ha, hb, ha1, hb1⟩ := h
  obtain ⟨c, d, hcd, hc, hd, hc1, hd1⟩ := h'
  obtain ⟨W0, hW0⟩ := X.span (rep σ) y a b hab ha1 hb1
  exact (X.uniq a b W W0 hab ha hb (hW0 a ha1) (hW0 b hb1)).trans
    (X.uniq c d W' W0 hcd hc hd (hW0 c hc1) (hW0 d hd1)).symm

lemma inPlane_mono (X : Geom ι K n) {ε ε' : ℝ} (h : ε ≤ ε') {W σ y} (hp : inPlane X ε W σ y) : inPlane X ε' W σ y := by
  obtain ⟨a, b, hab, ha, hb, ha1, hb1⟩ := hp
  exact ⟨a, b, hab, ha, hb, ha1.trans_le h, hb1.trans_le h⟩

lemma inPlane_near (X : Geom ι K n) {ε : ℝ} {W σ x} (hp : inPlane X ε W σ x) : ∀ᶠ y in 𝓝 x, inPlane X ε W σ y :=
  (inPlane_open X ε W σ).mem_nhds hp

def aFun (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q) :
    AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q := fun p z =>
  if h : ∃ W, inPlane X 1 W p.2 (z 0) ∧ X.inc p.1 W then e (⟨(p.1, h.choose), h.choose_spec.2⟩, p.2) z else 0

lemma aFun_eq (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q)
    {ℓ W σ z} (h : inPlane X 1 W σ (z 0)) (hi : X.inc ℓ W) : aFun X Λ e (ℓ, σ) z = e (⟨(ℓ, W), hi⟩, σ) z := by
  have hex : ∃ W, inPlane X 1 W σ (z 0) ∧ X.inc ℓ W := ⟨W, h, hi⟩
  have hW : hex.choose = W := plane_uniq X hex.choose_spec.1 h
  simp only [aFun, dif_pos hex]
  have hf : (⟨(ℓ, hex.choose), hex.choose_spec.2⟩ : X.Flag) = ⟨(ℓ, W), hi⟩ := Subtype.ext (Prod.ext rfl hW)
  exact congrArg (fun f => e (f, σ) z) hf

lemma aFun_zero (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q)
    {ℓ σ z} (h : ¬ ∃ W, inPlane X 1 W σ (z 0) ∧ X.inc ℓ W) : aFun X Λ e (ℓ, σ) z = 0 := by
  simp only [aFun, dif_neg h]

lemma aFun_invt (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q)
    (he : e ∈ invt Λ Γ q) : aFun X Λ e ∈ invt Λ Γ q := by
  rw [mem_invt] at he ⊢
  rintro γ ⟨ℓ, σ⟩ z
  by_cases h : ∃ W, inPlane X 1 W σ (z 0) ∧ X.inc ℓ W
  · obtain ⟨W, hW, hi⟩ := h
    rw [show γ • (ℓ, σ) = (γ • ℓ, γ • σ) from rfl,
      aFun_eq X Λ e (W := γ • W) (inPlane_smul X 1 γ hW) (X.inc_smul γ _ _ hi), aFun_eq X Λ e hW hi]
    exact he γ (⟨(ℓ, W), hi⟩, σ) z
  · rw [show γ • (ℓ, σ) = (γ • ℓ, γ • σ) from rfl, aFun_zero X Λ e h, aFun_zero X Λ e]
    rintro ⟨W, hW, hi⟩
    apply h
    refine ⟨γ⁻¹ • W, ?_, ?_⟩
    · simpa using inPlane_smul X 1 γ⁻¹ hW
    · simpa using X.inc_smul γ⁻¹ _ _ hi

lemma mvThree (X : Geom ι K n) (Λ : Type) [CommRing Λ] {ε : ℝ} (hε1 : ε ≤ 1) (q : ℕ)
    (e : AlexanderSpanierCochain₂ (X.Flag × Cos ι K) X.D Λ q) (he : e ∈ invt Λ Γ q) :
    ∃ a ∈ invt Λ Γ (S := X.Lin × Cos ι K) (D := X.D) q,
    ∃ b ∈ invt Λ Γ (S := X.Pln × Cos ι K) (D := X.D) q,
      pull (flL X) q a - pull (flagToPlane X) q b - e ∈ van Λ (thinPartFlags X ε) q := by
  refine ⟨aFun X Λ e, aFun_invt X Λ e he, 0, Submodule.zero_mem _, ?_⟩
  rw [mem_van]
  rintro ⟨⟨⟨⟨ℓ, W⟩, hi⟩, σ⟩, x⟩ ⟨-, hp⟩
  have hz : Tendsto (fun z : Fin (q + 1) → X.D => z 0) (𝓝 fun _ => x) (𝓝 x) := (continuous_apply 0).tendsto _
  filter_upwards [hz.eventually (inPlane_near X hp)] with z hz'
  have h1 : inPlane X 1 W σ (z 0) := inPlane_mono X hε1 hz'
  show aFun X Λ e (ℓ, σ) z - (0 : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q) (W, σ) z - e (⟨(ℓ, W), hi⟩, σ) z = 0
  rw [aFun_eq X Λ e h1 hi]
  simp

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
section
open Topology Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.MinimalHeightLines
open ArithmeticGroupCohomology.Top
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ}

def minimalHeightLines₂ (X : Geom ι K n) (p : Cos ι K × X.D) : Set X.Lin := {ℓ | ∀ ℓ', lineHeight X ℓ p.1 p.2 ≤ lineHeight X ℓ' p.1 p.2}

lemma minimalHeightLines₂_smul (X : Geom ι K n) (γ : Γ) (p : Cos ι K × X.D) (ℓ : X.Lin) (h : ℓ ∈ minimalHeightLines₂ X p) :
    γ • ℓ ∈ minimalHeightLines₂ X (γ • p) := by
  intro ℓ'
  obtain ⟨σ, x⟩ := p
  have h' : lineHeight X ℓ σ x ≤ lineHeight X (γ⁻¹ • ℓ') σ x := h (γ⁻¹ • ℓ')
  show lineHeight X (γ • ℓ) (γ • σ) (γ • x) ≤ lineHeight X ℓ' (γ • σ) (γ • x)
  have e := lineHeight_smul X γ (γ⁻¹ • ℓ') σ x
  rw [smul_inv_smul] at e
  rw [lineHeight_smul, e]; exact h'

lemma minimalHeightLines₂_ne (X : Geom ι K n) {σ : Cos ι K} {x : X.D} {ℓ : X.Lin} (h : lineHeight X ℓ σ x < 1) :
    (minimalHeightLines₂ X (σ, x)).Nonempty := by
  have hfin := X.heightLocallyFinite (rep σ) {x} isCompact_singleton
  have hne : {ℓ | ∃ y ∈ ({x} : Set X.D), X.ht ℓ (rep σ) y < 1}.Nonempty := ⟨ℓ, x, rfl, h⟩
  obtain ⟨m, ⟨y, hy, hm⟩, hmin⟩ := Set.exists_min_image _ (fun ℓ => lineHeight X ℓ σ x) hfin hne
  rw [Set.mem_singleton_iff] at hy
  subst hy
  refine ⟨m, fun ℓ' => ?_⟩
  by_cases h' : lineHeight X ℓ' σ y < 1
  · exact hmin ℓ' ⟨y, rfl, h'⟩
  · exact (le_of_lt hm).trans (not_lt.1 h')

lemma minimalHeightLines₂_fin (X : Geom ι K n) {σ : Cos ι K} {x : X.D} {ℓ : X.Lin} (h : lineHeight X ℓ σ x < 1) :
    (minimalHeightLines₂ X (σ, x)).Finite :=
  (X.heightLocallyFinite (rep σ) {x} isCompact_singleton).subset fun m hm => ⟨x, rfl, (hm ℓ).trans_lt h⟩

lemma minimalHeightLines₂_near (X : Geom ι K n) {σ : Cos ι K} {x : X.D} {ℓ : X.Lin} (h : lineHeight X ℓ σ x < 1) :
    ∀ᶠ y in 𝓝 x, minimalHeightLines₂ X (σ, y) ⊆ minimalHeightLines₂ X (σ, x) := by
  obtain ⟨e⟩ := X.cell
  obtain ⟨-, h2, -⟩ := cellTop e
  obtain ⟨C, hC, hCx⟩ := exists_compact_mem_nhds x
  have hfin := X.heightLocallyFinite (rep σ) C hC
  obtain ⟨m₀, hm₀⟩ := minimalHeightLines₂_ne X h
  have hm1 : lineHeight X m₀ σ x < 1 := (hm₀ ℓ).trans_lt h
  have hE : ∀ᶠ y in 𝓝 x, ∀ m ∈ {ℓ | ∃ y ∈ C, X.ht ℓ (rep σ) y < 1} \ minimalHeightLines₂ X (σ, x),
      lineHeight X m₀ σ y < lineHeight X m σ y := by
    refine (eventually_all_finite (hfin.subset Set.sdiff_subset)).2 fun m hm => ?_
    have hlt : lineHeight X m₀ σ x < lineHeight X m σ x := by
      by_contra hc
      exact hm.2 fun ℓ' => (not_lt.1 hc).trans (hm₀ ℓ')
    exact (lineHeight_cont X m₀ σ).continuousAt.eventually_lt (lineHeight_cont X m σ).continuousAt hlt
  filter_upwards [hE, hCx, (isOpen_lt (lineHeight_cont X m₀ σ) continuous_const).mem_nhds hm1] with y hy hyC hy1 m hm
  by_contra hc
  have hle : lineHeight X m σ y ≤ lineHeight X m₀ σ y := hm m₀
  exact absurd (hy m ⟨⟨y, hyC, hle.trans_lt hy1⟩, hc⟩) (not_lt.2 hle)

def fFun (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (c : Cos ι K × X.D → Option X.Lin)
    (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q) : AlexanderSpanierCochain₂ (Cos ι K) X.D Λ q :=
  fun σ z => (c (σ, z 0)).elim 0 fun ℓ => a (ℓ, σ) z

lemma fFun_invt (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (c : Cos ι K × X.D → Option X.Lin)
    (hc : ∀ (γ : Γ) p, c (γ • p) = (c p).map (γ • ·)) (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q)
    (ha : a ∈ invt Λ Γ q) : fFun X Λ c a ∈ invt Λ Γ q := by
  intro γ σ z
  show ((c (γ • σ, γ • z 0)).elim 0 fun ℓ => a (ℓ, γ • σ) fun i => γ • z i) = (c (σ, z 0)).elim 0 fun ℓ => a (ℓ, σ) z
  rw [show (γ • σ, γ • z 0) = γ • (σ, z 0) from rfl, hc]
  cases c (σ, z 0) with
  | none => rfl
  | some ℓ => exact ha γ (ℓ, σ) z

lemma flagVan (X : Geom ι K n) (Λ : Type) [CommRing Λ] {ε : ℝ} {q : ℕ} {a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q}
    {b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q} (hab : pull (flL X) q a - pull (flagToPlane X) q b ∈ van Λ (thinPartFlags X ε) q)
    {m W σ x} (hi : X.inc m W) (hm : lineHeight X m σ x < ε) (hW : inPlane X ε W σ x) :
    ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), a (m, σ) z = b (W, σ) z := by
  filter_upwards [(mem_van _ _ _).1 hab ((⟨(m, W), hi⟩, σ), x) ⟨hm, hW⟩] with z hz
  have hz' : a (m, σ) z - b (W, σ) z = 0 := hz
  exact sub_eq_zero.1 hz'

lemma planeOf (X : Geom ι K n) {ε : ℝ} (hε1 : ε ≤ 1) {m ℓ : X.Lin} {σ x} (hne : m ≠ ℓ)
    (hm : lineHeight X m σ x < ε) (hℓ : lineHeight X ℓ σ x < ε) : ∃ W, X.inc m W ∧ X.inc ℓ W ∧ inPlane X ε W σ x := by
  obtain ⟨W, hW⟩ := X.span (rep σ) x m ℓ hne (hm.trans_le hε1) (hℓ.trans_le hε1)
  have h1 := hW m (hm.trans_le hε1)
  have h2 := hW ℓ (hℓ.trans_le hε1)
  exact ⟨W, h1, h2, m, ℓ, hne, h1, h2, hm, hℓ⟩

lemma inc_of_inPlane (X : Geom ι K n) {ε : ℝ} (hε1 : ε ≤ 1) {m : X.Lin} {W σ x} (hW : inPlane X ε W σ x)
    (hm : lineHeight X m σ x < 1) : X.inc m W := by
  obtain ⟨a, b, hab, ha, hb, h1, h2⟩ := hW
  obtain ⟨W0, h0⟩ := X.span (rep σ) x a b hab (h1.trans_le hε1) (h2.trans_le hε1)
  rw [X.uniq a b W W0 hab ha hb (h0 a (h1.trans_le hε1)) (h0 b (h2.trans_le hε1))]
  exact h0 m hm

lemma fFun_near (X : Geom ι K n) (Λ : Type) [CommRing Λ] {q : ℕ} (c : Cos ι K × X.D → Option X.Lin)
    (hcm : ∀ p ℓ, c p = some ℓ → ℓ ∈ minimalHeightLines₂ X p) (hcs : ∀ p, (minimalHeightLines₂ X p).Nonempty → ∃ ℓ, c p = some ℓ)
    (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q) {σ : Cos ι K} {x : X.D} {ℓ₁ : X.Lin} (h1 : lineHeight X ℓ₁ σ x < 1)
    (t : (Fin (q + 1) → X.D) → Λ)
    (ht : ∀ m ∈ minimalHeightLines₂ X (σ, x), ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), a (m, σ) z = t z) :
    ∀ᶠ z in 𝓝 (fun _ : Fin (q + 1) => x), t z - fFun X Λ c a σ z = 0 := by
  have hz : Tendsto (fun z : Fin (q + 1) → X.D => z 0) (𝓝 fun _ => x) (𝓝 x) := (continuous_apply 0).tendsto _
  filter_upwards [(eventually_all_finite (minimalHeightLines₂_fin X h1)).2 ht, hz.eventually (minimalHeightLines₂_near X h1),
    hz.eventually ((isOpen_lt (lineHeight_cont X ℓ₁ σ) continuous_const).mem_nhds h1)] with z e1 e2 e3
  obtain ⟨m, hm⟩ := hcs (σ, z 0) (minimalHeightLines₂_ne X e3)
  have hf : fFun X Λ c a σ z = a (m, σ) z := by simp [fFun, hm]
  rw [hf, ← e1 m (e2 (hcm _ _ hm))]
  exact sub_self _

lemma mvTwo (X : Geom ι K n) (Λ : Type) [CommRing Λ] {ε : ℝ} (hε1 : ε ≤ 1) (q : ℕ)
    (a : AlexanderSpanierCochain₂ (X.Lin × Cos ι K) X.D Λ q) (ha : a ∈ invt Λ Γ q) (b : AlexanderSpanierCochain₂ (X.Pln × Cos ι K) X.D Λ q)
    (hab : pull (flL X) q a - pull (flagToPlane X) q b ∈ van Λ (thinPartFlags X ε) q) :
    ∃ f ∈ invt Λ Γ (S := Cos ι K) (D := X.D) q, a - pull snd' q f ∈ van Λ (thinPartLines X ε) q ∧
      b - pull snd' q f ∈ van Λ (thinPartPlanes X ε) q := by
  obtain ⟨s, hs⟩ := secEx (Cos ι K) X.D Γ n (geometricDatumNice₂ Γ 𝒢 ι K n X).1
  have hcm : ∀ p ℓ, eqChoice s (minimalHeightLines₂ X) p = some ℓ → ℓ ∈ minimalHeightLines₂ X p :=
    fun p ℓ h => eqChoice_mem s _ (minimalHeightLines₂_smul X) h
  have hcs : ∀ p, (minimalHeightLines₂ X p).Nonempty → ∃ ℓ, eqChoice s (minimalHeightLines₂ X) p = some ℓ :=
    fun p h => eqChoice_some s _ (minimalHeightLines₂_smul X) h
  refine ⟨fFun X Λ (eqChoice s (minimalHeightLines₂ X)) a, fFun_invt X Λ _ (eqChoice_smul s _ hs.1) a ha, ?_, ?_⟩
  · rw [mem_van]
    rintro ⟨⟨ℓ, σ⟩, x⟩ hp
    have hp' : lineHeight X ℓ σ x < ε := hp
    refine fFun_near X Λ _ hcm hcs a (hp'.trans_le hε1) (a (ℓ, σ)) fun m hm => ?_
    have hm' : lineHeight X m σ x < ε := (hm ℓ).trans_lt hp'
    by_cases e : m = ℓ
    · rw [e]; exact Eventually.of_forall fun _ => rfl
    obtain ⟨W, i1, i2, hW⟩ := planeOf X hε1 e hm' hp'
    filter_upwards [flagVan X Λ hab i1 hm' hW, flagVan X Λ hab i2 hp' hW] with z z1 z2
    rw [z1, z2]
  · rw [mem_van]
    rintro ⟨⟨W, σ⟩, x⟩ hp
    have hW : inPlane X ε W σ x := hp
    obtain ⟨ℓ₁, -, -, -, -, h1, -⟩ := id hW
    refine fFun_near X Λ _ hcm hcs a (h1.trans_le hε1) (b (W, σ)) fun m hm => ?_
    have hm' : lineHeight X m σ x < ε := (hm ℓ₁).trans_lt h1
    exact flagVan X Λ hab (inc_of_inPlane X hε1 hW (hm'.trans_le hε1)) hm' hW

end ArithmeticGroupCohomology.MinimalHeightLines
end
end
