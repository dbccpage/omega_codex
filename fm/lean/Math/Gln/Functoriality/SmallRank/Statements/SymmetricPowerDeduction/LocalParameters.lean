import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Statement
open NumberField IsDedekindDomain Filter
namespace SymmetricPowerDeduction

structure Loc where
  Irr : Type
  dim : Irr → ℕ
  one : Irr
  dual : Irr → Irr
  ten : Irr → Irr → Multiset Irr
  cu : Irr → Irr
  len : Irr → ℕ
  unr : Irr → Prop
  ev : Irr → ℂ
  q : ℝ
  Linv : Irr → ℂ → ℂ
  eps : Irr → ℂ → ℂ

namespace Loc
variable {l : Loc}
abbrev Par (l : Loc) : Type := Multiset (l.Irr × ℝ)
def tenP (φ ψ : l.Par) : l.Par :=
  φ.bind fun a => ψ.bind fun b => (l.ten a.1 b.1).map fun c => (c, a.2 + b.2)
def dualP (φ : l.Par) : l.Par := φ.map fun a => (l.dual a.1, -a.2)
def parameterDim (φ : l.Par) : ℕ := (φ.map fun a => l.dim a.1).sum
def shift (x : ℝ) (φ : l.Par) : l.Par := φ.map fun a => (a.1, a.2 + x)
noncomputable def sup (φ : l.Par) : l.Par := φ.bind fun a =>
  (Multiset.range (l.len a.1)).map fun j : ℕ => (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j))
noncomputable def ParameterLFactorInv (φ : l.Par) (s : ℂ) : ℂ := (φ.map fun a => l.Linv a.1 (s + a.2)).prod
noncomputable def parameterEpsilon (φ : l.Par) (s : ℂ) : ℂ := (φ.map fun a => l.eps a.1 (s + a.2)).prod
def Unr (φ : l.Par) : Prop := ∀ a ∈ φ, l.unr a.1
noncomputable def sat (φ : l.Par) : Multiset ℂ :=
  φ.map fun a => l.ev a.1 * (l.q : ℂ) ^ (-(a.2 : ℂ))
def IsTemperedParameter₂ (φ : l.Par) : Prop := ∀ a ∈ φ, a.2 = 0
def Small (φ : l.Par) : Prop := ∀ a ∈ φ, |a.2| < 1 / 2
def ZelevinskySegmentPrecedes (a b : l.Irr × ℝ) : Prop := l.cu a.1 = l.cu b.1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ l.len a.1 ∧
  b.2 - ((l.len b.1 : ℝ) - 1) / 2 = a.2 - ((l.len a.1 : ℝ) - 1) / 2 + k ∧ l.len a.1 < k + l.len b.1
def Unlinked (φ : l.Par) : Prop := ∀ a ∈ φ, ∀ b ∈ φ, ¬ ZelevinskySegmentPrecedes a b

structure Laws (l : Loc) : Prop where
  tensorComm₂ : ∀ φ ψ : l.Par, tenP φ ψ = tenP ψ φ
  tensorAssoc₂ : ∀ φ ψ χ : l.Par, tenP (tenP φ ψ) χ = tenP φ (tenP ψ χ)
  oneTensor : ∀ a, l.ten l.one a = {a}
  dimTensor : ∀ a b, ((l.ten a b).map l.dim).sum = l.dim a * l.dim b
  dim_one : l.dim l.one = 1
  dual_one : l.dual l.one = l.one
  dual_dual : ∀ a, l.dual (l.dual a) = a
  dim_dual : ∀ a, l.dim (l.dual a) = l.dim a
  dual_tensor₂ : ∀ a b, (l.ten a b).map l.dual = l.ten (l.dual a) (l.dual b)
  frob : ∀ a b c, c ∈ l.ten a b → b ∈ l.ten (l.dual a) c
  len_pos : ∀ a, 1 ≤ l.len a
  len_le : ∀ a, l.len a ≤ l.dim a
  length_cuspidalPart : ∀ a, l.len (l.cu a) = 1
  cuspidalPart_eq_self : ∀ a, l.len a = 1 → l.cu a = a
  supTensor : ∀ φ ψ : l.Par, sup (tenP φ ψ) = tenP (sup φ) (sup ψ)
  sup_dual : ∀ φ : l.Par, sup (dualP φ) = dualP (sup φ)
  L_diff : ∀ a, Differentiable ℂ (l.Linv a) ∧ ∃ s, l.Linv a s ≠ 0
  eps_diff : ∀ a, Differentiable ℂ (l.eps a) ∧ ∀ s, l.eps a s ≠ 0
  gam : ∀ (φ : l.Par) s, parameterEpsilon φ s * ParameterLFactorInv φ s * ParameterLFactorInv (dualP (sup φ)) (1 - s)
    = parameterEpsilon (sup φ) s * ParameterLFactorInv (sup φ) s * ParameterLFactorInv (dualP φ) (1 - s)
  unr_dim : ∀ a, l.unr a → l.dim a = 1 ∧ ‖l.ev a‖ = 1
  unramifiedTensor₂ : ∀ a b, l.unr a → l.unr b → ∃ c, l.ten a b = {c} ∧ l.unr c ∧ l.ev c = l.ev a * l.ev b
  unr_dual : ∀ a, l.unr a → l.unr (l.dual a) ∧ l.ev (l.dual a) = (l.ev a)⁻¹
end Loc

abbrev RI : Type := (Bool × ℝ) ⊕ (ℕ+ × ℝ)
def RI.D (k : ℕ) (t : ℝ) : Multiset RI :=
  if h : 0 < k then {.inr (⟨k, h⟩, t)} else {.inl (false, t), .inl (true, t)}
def RI.realWeilTensorDecomposition : RI → RI → Multiset RI
  | .inl a, .inl b => {.inl (xor a.1 b.1, a.2 + b.2)}
  | .inl a, .inr b => {.inr (b.1, a.2 + b.2)}
  | .inr a, .inl b => {.inr (a.1, a.2 + b.2)}
  | .inr a, .inr b => RI.D (a.1 + b.1) (a.2 + b.2) + RI.D (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs (a.2 + b.2)
def RI.dual : RI → RI := Sum.map (fun a => (a.1, -a.2)) (fun a => (a.1, -a.2))
def RI.dim : RI → ℕ := Sum.elim (fun _ => 1) (fun _ => 2)
noncomputable def RI.RealWeilLFactorInv : RI → ℂ → ℂ
  | .inl a, s => (Complex.Gammaℝ (s + a.2 * Complex.I + a.1.toNat))⁻¹
  | .inr a, s => (Complex.Gammaℂ (s + a.2 * Complex.I + ((a.1 : ℕ) : ℂ) / 2))⁻¹
noncomputable def toRealWeilRep (φ : Multiset (RI × ℝ)) : DirichletSeriesPositivity.RealWeilSemisimpleRep :=
  (φ.filterMap fun a => a.1.getLeft?.map fun c => (c.1, (a.2 : ℂ) + c.2 * Complex.I),
   φ.filterMap fun a => a.1.getRight?.map fun c => (c.1, (a.2 : ℂ) + c.2 * Complex.I))
def detSign (φ : Multiset (RI × ℝ)) : ZMod 2 :=
  (φ.map fun a => Sum.elim (fun c => (c.1.toNat : ZMod 2)) (fun c => ((c.1 : ℕ) : ZMod 2) + 1) a.1).sum

abbrev Om : Type := AlgebraicClosure ℚ
structure TotallyRealSubfield where
  K : IntermediateField ℚ Om
  fd : FiniteDimensional ℚ K
  tr : IsTotallyReal K
instance (F : TotallyRealSubfield) : NumberField F.K := { to_finiteDimensional := F.fd }
noncomputable instance : Preorder TotallyRealSubfield := Preorder.lift TotallyRealSubfield.K
abbrev TotallyRealFieldFinitePlace (F : TotallyRealSubfield) : Type := HeightOneSpectrum (𝓞 F.K)
abbrev TotallyRealFieldInfinitePlace (F : TotallyRealSubfield) : Type := InfinitePlace F.K
abbrev Pl (F : TotallyRealSubfield) : Type := TotallyRealFieldFinitePlace F ⊕ TotallyRealFieldInfinitePlace F
noncomputable def incl {F K : TotallyRealSubfield} (h : F ≤ K) : F.K →+* K.K :=
  (IntermediateField.inclusion (show F.K ≤ K.K from h)).toRingHom
noncomputable def finitePlaceBelow {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : TotallyRealFieldFinitePlace F :=
  letI := (incl h).toAlgebra
  w.under (𝓞 F.K)
noncomputable def below {F K : TotallyRealSubfield} (h : F ≤ K) : Pl K → Pl F :=
  Sum.map (finitePlaceBelow h) fun w => w.comap (incl h)
theorem below_finite {F K : TotallyRealSubfield} (h : F ≤ K) (v : Pl F) : {w | below h w = v}.Finite := by
  let _ := (incl h).toAlgebra
  rcases v with v | v
  · have := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K.K)
    refine ((this.preimage (f := HeightOneSpectrum.asIdeal)
      (fun _ _ _ _ e => HeightOneSpectrum.ext e)).image Sum.inl).subset ?_
    rintro (w | w) hw
    · refine ⟨w, ⟨w.isPrime, ⟨?_⟩⟩, rfl⟩
      have : finitePlaceBelow h w = v := Sum.inl.inj hw
      rw [← this]; rfl
    · cases hw
  · refine (Set.finite_range (Sum.inr : TotallyRealFieldInfinitePlace K → Pl K)).subset ?_
    rintro (w | w) hw
    · cases hw
    · exact ⟨w, rfl⟩
noncomputable def above {F K : TotallyRealSubfield} (h : F ≤ K) (v : Pl F) : Finset (Pl K) :=
  (below_finite h v).toFinset
noncomputable def qv {F : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace F) : ℕ := Ideal.absNorm v.asIdeal
noncomputable def placeRamificationIdx {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : ℕ :=
  sSup {n | (finitePlaceBelow h w).asIdeal.map (RingOfIntegers.mapRingHom (incl h)) ≤ w.asIdeal ^ n}
noncomputable def placeResidueDeg {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) : ℕ := Nat.log (qv (finitePlaceBelow h w)) (qv w)
noncomputable def deg {F K : TotallyRealSubfield} (h : F ≤ K) : Pl K → ℕ :=
  Sum.elim (fun w => placeRamificationIdx h w * placeResidueDeg h w) fun _ => 1
noncomputable def rk (F K : TotallyRealSubfield) : ℕ := Module.finrank ℚ K.K / Module.finrank ℚ F.K
def Dv {F : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace F) (p : ℕ) : Prop := (p : 𝓞 F.K) ∈ v.asIdeal

noncomputable abbrev GG (F : TotallyRealSubfield) : Subgroup (Om ≃ₐ[ℚ] Om) := F.K.fixingSubgroup
theorem GG_antitone {F K : TotallyRealSubfield} (h : F ≤ K) : GG K ≤ GG F := IntermediateField.fixingSubgroup_le h
def Gal (F K : TotallyRealSubfield) : Prop := F ≤ K ∧ ∀ g ∈ GG F, ∀ n ∈ GG K, g * n * g⁻¹ ∈ GG K
def Sol (F K : TotallyRealSubfield) : Prop := ∃ n, derivedSeries (GG F) n ≤ (GG K).subgroupOf (GG F)
structure PrimeWithPadicComplexIso where
  l : ℕ
  pr : Fact l.Prime
  e : @PadicAlgCl l pr ≃+* ℂ
instance (ι : PrimeWithPadicComplexIso) : Fact ι.l.Prime := ι.pr
abbrev PrimeWithPadicComplexIso.k (ι : PrimeWithPadicComplexIso) : Type := PadicAlgCl ι.l
structure MatrixGaloisRep (ι : PrimeWithPadicComplexIso) (F : TotallyRealSubfield) where
  n : ℕ
  ρ : GG F →* Matrix (Fin n) (Fin n) ι.k
namespace MatrixGaloisRep
variable {ι : PrimeWithPadicComplexIso} {F K : TotallyRealSubfield}
def IsContinuousRep (r : MatrixGaloisRep ι F) : Prop := Continuous r.ρ
noncomputable def res (h : F ≤ K) (r : MatrixGaloisRep ι F) : MatrixGaloisRep ι K := ⟨r.n, r.ρ.comp (Subgroup.inclusion (GG_antitone h))⟩
def Irred (r : MatrixGaloisRep ι F) : Prop := 0 < r.n ∧ ∀ W : Submodule ι.k (Fin r.n → ι.k),
  (∀ g, ∀ w ∈ W, (r.ρ g).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤
def Iso (r r' : MatrixGaloisRep ι F) : Prop := ∃ (A : Matrix (Fin r.n) (Fin r'.n) ι.k)
  (B : Matrix (Fin r'.n) (Fin r.n) ι.k), A * B = 1 ∧ B * A = 1 ∧ ∀ g, r.ρ g * A = A * r'.ρ g
def Orth (r : MatrixGaloisRep ι F) : Prop := ∃ J : Matrix (Fin r.n) (Fin r.n) ι.k,
  J.IsSymm ∧ J.det ≠ 0 ∧ ∀ g, (r.ρ g).transpose * J * r.ρ g = J
noncomputable def kroneckerTensorProduct (r r' : MatrixGaloisRep ι F) : MatrixGaloisRep ι F := ⟨r.n * r'.n,
  { toFun := fun g => Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (r.ρ g) (r'.ρ g))
    map_one' := by simp
    map_mul' := fun g g' => by
      simp only [map_mul, Matrix.mul_kronecker_mul, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv] }⟩
noncomputable def twist (r : MatrixGaloisRep ι F) (χ : GG F →* ℂˣ) : MatrixGaloisRep ι F := ⟨r.n,
  { toFun := fun g => ι.e.symm (χ g) • r.ρ g
    map_one' := by simp
    map_mul' := fun g g' => by simp [smul_smul, mul_comm] }⟩
end MatrixGaloisRep
def TrivOn {E : TotallyRealSubfield} (χ : GG E →* ℂˣ) (L : TotallyRealSubfield) : Prop := ∀ g : GG E, g.1 ∈ GG L → χ g = 1
open Classical in
noncomputable def indChar {G : Type} [Group G] (H : Subgroup G) (χ : H →* ℂˣ) (g : G) : ℂ :=
  ∑ᶠ x : G ⧸ H, if h : x.out⁻¹ * g * x.out ∈ H then (χ ⟨_, h⟩ : ℂ) else 0
noncomputable def chiOf {F E : TotallyRealSubfield} (h : F ≤ E) (χ : GG E →* ℂˣ) :
    (GG E).subgroupOf (GG F) →* ℂˣ := χ.comp (Subgroup.subgroupOfEquivOfLe (GG_antitone h)).toMonoidHom

end SymmetricPowerDeduction
