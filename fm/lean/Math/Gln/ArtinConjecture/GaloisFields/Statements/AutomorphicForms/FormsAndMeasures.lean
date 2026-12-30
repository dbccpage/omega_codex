import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutZ
open LocalCorrespondence (lf)

section ideles
variable (K : Type) [Field K] [NumberField K]
abbrev FiniteAdeles₇ := FiniteAdeleRing (𝓞 K) K
abbrev InfiniteAdeles₂ := InfiniteAdeleRing K
abbrev Emb := K →+* ℂ
variable {K}
def bar (σ : Emb K) : Emb K := (starRingEnd ℂ).comp σ
def locId (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) : (RamanujanSelberg.Ad K)ˣ :=
  Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) w (RamanujanSelberg.blockScalarDiagonal 1 y))
def finPart (z : (RamanujanSelberg.Ad K)ˣ) : (FiniteAdeles₇ K)ˣ := Units.map (MonoidHom.snd (InfiniteAdeles₂ K) (FiniteAdeles₇ K)) z
def finId (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) : (FiniteAdeles₇ K)ˣ := finPart (locId w y)
def ofFin (y : (FiniteAdeles₇ K)ˣ) : (RamanujanSelberg.Ad K)ˣ := Units.map (MonoidHom.inr (InfiniteAdeles₂ K) (FiniteAdeles₇ K)) y
def ofInf (y : (InfiniteAdeles₂ K)ˣ) : (RamanujanSelberg.Ad K)ˣ := Units.map (MonoidHom.inl (InfiniteAdeles₂ K) (FiniteAdeles₇ K)) y
def InfExt (e : Emb K → InfiniteAdeles₂ K →+* ℂ) : Prop := ∀ σ, Continuous (e σ) ∧ ∀ x : K, e σ (algebraMap K (InfiniteAdeles₂ K) x) = σ x
def IsFiniteAdeleExtension {K₁ : Type} [Field K₁] [NumberField K₁] (a : K →+* K₁) (i : FiniteAdeles₇ K →+* FiniteAdeles₇ K₁) : Prop :=
  Continuous i ∧ ∀ x : K, i (algebraMap K (FiniteAdeles₇ K) x) = algebraMap K₁ (FiniteAdeles₇ K₁) (a x)
def AdExt (c : K ≃+* K) (i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K) : Prop :=
  Continuous i ∧ ∀ x : K, i (algebraMap K (RamanujanSelberg.Ad K) x) = algebraMap K (RamanujanSelberg.Ad K) (c x)
def finiteAdeleNorm {K₁ : Type} [Field K₁] [NumberField K₁] (i : FiniteAdeles₇ K →+* FiniteAdeles₇ K₁) (y : FiniteAdeles₇ K₁) : FiniteAdeles₇ K :=
  letI := i.toAlgebra; Algebra.norm (FiniteAdeles₇ K) y
def Carries {K₁ : Type} [Field K₁] [NumberField K₁] (a : K →+* K₁) (w : RamanujanSelberg.Pl K) (w₁ : RamanujanSelberg.Pl K₁) : Prop :=
  ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ RingOfIntegers.mapRingHom a x ∈ w₁.asIdeal

variable (K) in
structure HeckeCharacter₂ where
  χ : (RamanujanSelberg.Ad K)ˣ →* ℂˣ
  cont : Continuous χ
  triv : ∀ x : Kˣ, χ (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom x) = 1
instance : One (HeckeCharacter₂ K) := ⟨⟨1, continuous_const, fun _ => rfl⟩⟩
instance : Mul (HeckeCharacter₂ K) := ⟨fun a b => ⟨a.χ * b.χ, a.cont.mul b.cont, fun x => by rw [MonoidHom.mul_apply, a.triv, b.triv, one_mul]⟩⟩
instance : Inv (HeckeCharacter₂ K) := ⟨fun a => ⟨a.χ⁻¹, a.cont.inv, fun x => by rw [MonoidHom.inv_apply, a.triv, inv_one]⟩⟩
instance : Nonempty (HeckeCharacter₂ K) := ⟨1⟩
def HeckeCharacter₂.Alg (χ : HeckeCharacter₂ K) (wt : Emb K → ℤ) : Prop :=
  ∀ e, InfExt e → ∀ u : (InfiniteAdeles₂ K)ˣ, (χ.χ (ofInf u) : ℂ) = ∏ σ, e σ u ^ wt σ
def IsNu (ν : HeckeCharacter₂ K) : Prop := ν.Alg (fun _ => 1) ∧ ∀ w y, (ν.χ (locId w y) : ℂ) = (‖(y : w.adicCompletion K)‖ : ℝ)
variable (K) in
def nu : HeckeCharacter₂ K := Classical.epsilon IsNu
def IsPsi (ψ : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle) : Prop := ∃ Ψ : AddChar (RamanujanSelberg.Ad K) Circle, Continuous Ψ ∧
  (∀ x : K, Ψ (algebraMap K _ x) = 1) ∧
  (∀ e, InfExt e → ∀ x : InfiniteAdeles₂ K, (Ψ ((x, 0) : InfiniteAdeles₂ K × FiniteAdeles₇ K) : ℂ) = cexp (2 * Real.pi * I * ∑ σ, e σ x)) ∧
  ∀ w y, ψ w y = Ψ ((0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w y) : InfiniteAdeles₂ K × FiniteAdeles₇ K)
variable (K) in
def psi : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle := Classical.epsilon IsPsi

def rayRel (S : Finset (RamanujanSelberg.Pl K)) : Subgroup (FiniteAdeles₇ K)ˣ :=
  ((Units.map (algebraMap K (FiniteAdeles₇ K)).toMonoidHom).range ⊔
    Subgroup.closure {z | ∃ w ∉ S, ∃ y : (w.adicCompletion K)ˣ, Valued.v y.val = 1 ∧ z = finId w y}).topologicalClosure
abbrev Ray (S : Finset (RamanujanSelberg.Pl K)) : Type := (FiniteAdeles₇ K)ˣ ⧸ rayRel S
def cls (S : Finset (RamanujanSelberg.Pl K)) (y : (FiniteAdeles₇ K)ˣ) : Ray S := QuotientGroup.mk y
end ideles

section forms
variable (K : Type) [Field K] [NumberField K]
structure Form where
  f : RamanujanSelberg.Form K
  x : ℝ
  k : Emb K → Fin f.n → ℤ
  anti : ∀ σ, StrictAnti (k σ)
  inf : ∀ σ, RamanujanSelberg.HasInfinitesimalCharacter σ f.φ (Finset.univ.val.map fun i => (k σ i : ℂ) - x)
  unr : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a
variable {K}
structure LL where
  a : LocalCorrespondence.ArtinMapFamily
  ε : LocalCorrespondence.EpsilonFactorFunction
  r : LocalCorrespondence.Rec
  h : LocalCorrespondence.IsLocalLanglandsData a ε r
instance instNonemptyWD (x : LocalCorrespondence.LF) (n : ℕ) : Nonempty (LocalCorrespondence.WD x n) :=
  ⟨⟨1, 0, by simp, IsNilpotent.zero, by simp, fun w => by simp⟩⟩
def Form.Sat (π : Form K) (w : RamanujanSelberg.Pl K) (a : Multiset ℂ) : Prop :=
  ∃ b, RamanujanSelberg.Sat w π.f.φ b ∧ a = b.map fun z : ℂ => z * ((RamanujanSelberg.q w ^ (-π.x) : ℝ) : ℂ)
def Form.Unr (π : Form K) (w : RamanujanSelberg.Pl K) : Prop :=
  ∃ σ, ArtinGalois.Aut.Loc w π.f.φ σ ∧ ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ RamanujanSelberg.KO w π.f.n, σ.π k y = y
def IsPar (L : LL) (π : Form K) (χ : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf w) π.f.n) : Prop :=
  ∃ U, ArtinGalois.Aut.HasFiniteLocalParameter L.r w π.f.φ U ∧ V.N = U.N ∧
    ∀ g, V.ρ g = (LocalCorrespondence.LF.nrm (π.x : ℂ) g * (χ.χ (locId w (L.a (lf w) g)) : ℂ)) • U.ρ g
def par (L : LL) (π : Form K) (χ : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : LocalCorrespondence.WD (lf w) π.f.n := Classical.epsilon (IsPar L π χ w)
def frob (x : LocalCorrespondence.LF) : x.W := Classical.epsilon fun Φ => LocalCorrespondence.LF.deg Φ = -1
def dualWeilDeligne₂ {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : LocalCorrespondence.WD x n := Classical.epsilon V.IsDual
variable (L : LL) (π : Form K) (χ : HeckeCharacter₂ K)
def InverseTwistedLFactor (w : RamanujanSelberg.Pl K) (s : ℂ) : ℂ := (par L π χ w).WeilDeligneLFactorInv (frob _) s
def eps (w : RamanujanSelberg.Pl K) (s : ℂ) : ℂ := (par L π χ w).eps L.ε (frob _) (psi K w) s
def gamInv (w : RamanujanSelberg.Pl K) (s : ℂ) : ℂ := (dualWeilDeligne₂ (par L π χ w)).WeilDeligneLFactorInv (frob _) (1 - s) / (eps L π χ w s * InverseTwistedLFactor L π χ w s)
def euler (w : RamanujanSelberg.Pl K) : Polynomial ℂ :=
  Classical.epsilon fun H => ∀ s : ℂ, H.eval ((RamanujanSelberg.q w : ℂ) ^ (-s)) = InverseTwistedLFactor L π χ w s
def IsBracket (S T : Finset (RamanujanSelberg.Pl K)) (B : ℂ → ℂ) : Prop := Differentiable ℂ B ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  ∃ l, HasProd (fun w : {w : RamanujanSelberg.Pl K // w ∉ S} => (InverseTwistedLFactor L π χ w.1 s)⁻¹) l ∧ B s = l * ∏ w ∈ T, gamInv L π χ w s
def br0 (S T : Finset (RamanujanSelberg.Pl K)) : ℂ := Classical.epsilon (IsBracket L π χ S T) 0
variable {L π χ}
def Form.IsCC (π : Form K) (ω : HeckeCharacter₂ K) : Prop := ∀ z g,
  π.f.φ (RamanujanSelberg.blockScalarDiagonal π.f.n z * g) * (‖((nu K).χ z : ℂ)‖ ^ (π.f.n * π.x) : ℝ) = ω.χ z * π.f.φ g
def Form.IsDual (π π' : Form K) : Prop := π'.f.n = π.f.n ∧ ∀ᶠ w in cofinite, ∀ a, π.Sat w a → π'.Sat w (a.map (·⁻¹))
def Form.IsTw (π : Form K) (χ : HeckeCharacter₂ K) (π' : Form K) : Prop := π'.f.n = π.f.n ∧ ∀ᶠ w in cofinite,
  ∀ a ϖ, RamanujanSelberg.Unif w ϖ → π.Sat w a → π'.Sat w (a.map (· * (χ.χ (locId w ϖ) : ℂ)))
def Form.IsConj {K₁ : Type} [Field K₁] [NumberField K₁] (a : K ≃+* K₁) (π : Form K) (π' : Form K₁) : Prop :=
  π'.f.n = π.f.n ∧ ∀ᶠ w in cofinite, ∀ w₁ b, Carries a.toRingHom w w₁ → π.Sat w b → π'.Sat w₁ b
def Form.IsBC {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁] (π : Form K) (π₁ : Form K₁) : Prop :=
  π₁.f.n = π.f.n ∧ ∀ᶠ w in cofinite, ∀ a, π.Sat (w.under (𝓞 K)) a → π₁.Sat w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)))
def Form.IsInd {K₁ : Type} [Field K₁] [NumberField K₁] [Algebra K K₁] (π₁ : Form K₁) (π : Form K) : Prop :=
  π.f.n = π₁.f.n * Module.finrank K K₁ ∧
  (∀ σ : Emb K, Finset.univ.val.map (π.k σ) =
    ∑ σ₁ : Emb K₁ with σ₁.comp (algebraMap K K₁) = σ, Finset.univ.val.map (π₁.k σ₁)) ∧
  ∀ᶠ v in cofinite, ∀ b : RamanujanSelberg.Pl K₁ → Multiset ℂ, (∀ w, w.under (𝓞 K) = v → π₁.Sat w (b w)) →
    π.Sat v (∑ᶠ w ∈ {w : RamanujanSelberg.Pl K₁ | w.under (𝓞 K) = v}, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K))))
def Form.Pol (c : K ≃+* K) (π : Form K) : Prop := (∃ π', π.IsConj c π' ∧ π.IsDual π') ∧
  (∀ w, Carries c.toRingHom w w → π.Unr w) ∧ ∀ ω, π.IsCC ω → ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, i z = z → ω.χ z = 1
def Form.IsAdmissiblePolarisedForm (c : K ≃+* K) (π : Form K) : Prop := π.Pol c ∧ ((∃ σ : Emb K, σ.comp c.toRingHom = bar σ) →
  ∃ σ : Emb K, σ.comp c.toRingHom = bar σ ∧ ∀ i i', i < i' → π.k σ i' + 2 ≤ π.k σ i)
def Crit (Φ : Set (Emb K)) (π : Form K) (wt : Emb K → ℤ) : Prop :=
  ∀ σ i, (σ ∈ Φ → 1 ≤ π.k σ i + wt σ) ∧ (σ ∉ Φ → π.k σ i + wt σ ≤ 0)
def SumChar (L : LL) (π : Form K) (w : RamanujanSelberg.Pl K) (γ : Fin π.f.n → (lf w).Kˣ →* ℂˣ) : Prop :=
  ∀ g, ((par L π 1 w).ρ g).charpoly = ∏ i, (Polynomial.X - Polynomial.C (γ i (L.a (lf w) g) : ℂ))
end forms

section padic
variable {p : ℕ} [Fact p.Prime] (j : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K]
def Induces (σ : Emb K) (w : RamanujanSelberg.Pl K) : Prop := ∀ x : 𝓞 K, x ∈ w.asIdeal ↔ ‖j (σ x)‖ < 1
def ovr {k : Type} [Field k] [Algebra k K] (τ : k →+* ℂ) : Set (Emb K) := {σ | σ.comp (algebraMap k K) = τ}
def flip {E k : Type} [Field E] [Field k] [Algebra E K] [Algebra k K] (iE : E →+* ℂ) (τ : k →+* ℂ) : Set (Emb K) :=
  (ovr iE \ ovr τ) ∪ ovr ((starRingEnd ℂ).comp τ)
def placesInducedBy (Φ : Set (Emb K)) : Set (RamanujanSelberg.Pl K) := {w | ∃ σ ∈ Φ, Induces j σ w}
def Modulus (Sg : Set (Emb K)) (S T : Finset (RamanujanSelberg.Pl K)) : Prop :=
  placesInducedBy j Sg ⊆ T ∧ T ⊆ S ∧ ∀ w ∈ placesInducedBy j Sgᶜ, w ∈ S ∧ w ∉ T
def Split {E : Type} [Field E] [NumberField E] (iE : E →+* ℂ) : Prop :=
  Module.finrank ℚ E = 2 ∧ bar iE ≠ iE ∧ ∃ x : 𝓞 E, ‖j (iE x)‖ < 1 ∧ ‖j (bar iE x)‖ = 1
def per (Φ : Set (Emb K)) (Ω : Emb K → ℂ_[p]) (π : Form K) (wt : Emb K → ℤ) : ℂ_[p] :=
  ∏ σ with σ ∈ Φ, ∏ i, (((π.k σ i + wt σ - 1).toNat.factorial : ℂ_[p]) * Ω σ ^ (-(π.k σ i + wt σ)) *
    (j (2 * Real.pi * I) / Ω σ) ^ (-(π.k (bar σ) i + wt (bar σ))))
def val (L : LL) (Φ : Set (Emb K)) (Ω : Emb K → ℂ_[p]) (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K) (χ : HeckeCharacter₂ K)
    (wt : Emb K → ℤ) : ℂ_[p] := per j Φ Ω π wt * j (br0 L π χ S T)
def IsPadicAdelicExtension (e : Emb K → FiniteAdeles₇ K →+* ℂ_[p]) : Prop := ∀ σ, Continuous (e σ) ∧ ∀ x : K, e σ (algebraMap K (FiniteAdeles₇ K) x) = j (σ x)
def IsPadicAvatarOfHeckeCharacter {S : Finset (RamanujanSelberg.Pl K)} (χ : HeckeCharacter₂ K) (wt : Emb K → ℤ) (f : C(Ray S, ℂ_[p])) : Prop := χ.Alg wt ∧
  ∀ e, IsPadicAdelicExtension j e → ∀ y : (FiniteAdeles₇ K)ˣ, f (cls S y) = j (χ.χ (ofFin y)) * ∏ σ, e σ y ^ wt σ
def IsChar {G : Type} [Group G] [TopologicalSpace G] (f : C(G, ℂ_[p])) : Prop := f 1 = 1 ∧ ∀ x y, f (x * y) = f x * f y
def IsMeas {G : Type} [TopologicalSpace G] (μ : C(G, ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  ∀ f, (∀ g, ‖f g‖ ≤ 1) → ‖μ f‖ ≤ 1
def IsTheta (L : LL) (Φ : Set (Emb K)) (Ω : ℂ_[p]) (S T : Finset (RamanujanSelberg.Pl K)) (π : Form K)
    (μ : C(Ray S, ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  IsMeas μ ∧ ∀ χ wt f, IsPadicAvatarOfHeckeCharacter j χ wt f → Crit Φ π wt → μ f = val j L Φ (fun _ => Ω) S T π χ wt
def IsKatzPeriod {E : Type} [Field E] [NumberField E] (iE : E →+* ℂ) (Ω : ℂ_[p]) : Prop :=
  ∃ (Λ : PeriodPair) (lam : ℂ) (c : ℕ → ℂ_[p]), Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 1 ∧
    (∀ z, z ∈ Λ.lattice ↔ ∃ x : 𝓞 E, z = lam * iE x) ∧ (∀ n, ‖c n‖ ≤ 1) ∧ c 0 = 1 ∧ Ω = c 1 * j lam ∧
    ∀ (a : E) (u : 𝓞 E) (m h : ℕ) (r : ℤ), ‖j (bar iE u)‖ = 1 → (u : E) * a ∈ (algebraMap (𝓞 E) E).range →
      Algebra.norm ℚ (u : E) = (p : ℚ) ^ h → a ∉ (algebraMap (𝓞 E) E).range → ‖j (iE (a - r / (p : E) ^ m))‖ ≤ 1 →
      HasSum (fun n => c n * j (-2 * Λ.weierstrassP (lam * iE a) / Λ.derivWeierstrassP (lam * iE a)) ^ n)
        (j (cexp (2 * Real.pi * I * (r / (p : ℂ) ^ m))))
end padic

section chars
variable {p : ℕ} [Fact p.Prime] (j : ℂ →+* ℂ_[p]) {K : Type} [Field K] [NumberField K]
def IsOne (π : Form K) : Prop := π.f.n = 1 ∧ π.x = 0 ∧ ∀ g, π.f.φ g = 1
def gamStarL (L : LL) {x : LocalCorrespondence.LF} (ψ : AddChar x.K Circle) (V : LocalCorrespondence.WD x 1) (kp km : Multiset ℤ) : ℂ :=
  (dualWeilDeligne₂ V).WeilDeligneLFactorInv (frob x) 1 / (V.eps L.ε (frob x) ψ 0 * V.WeilDeligneLFactorInv (frob x) 0) *
    (kp.map fun k => ((k - 1).toNat.factorial : ℂ)).prod / (km.map fun k => ((-k).toNat.factorial : ℂ)).prod
def gamStar (L : LL) (one : Form K) (Φ : Set (Emb K)) (χ : HeckeCharacter₂ K) (k : Emb K → ℤ) (v : RamanujanSelberg.Pl K) : ℂ :=
  gamInv L one χ v 0 * (∏ σ with σ ∈ Φ ∧ Induces j σ v, ((k σ - 1).toNat.factorial : ℂ)) /
    ∏ σ with σ ∉ Φ ∧ Induces j σ v, ((-k σ).toNat.factorial : ℂ)
def PartialLValue (L : LL) (one : Form K) (Ω : Emb K → ℂ_[p]) (S : Finset (RamanujanSelberg.Pl K)) (χ : HeckeCharacter₂ K) (k : Emb K → ℤ) : ℂ_[p] :=
  (∏ σ, Ω σ ^ (-k σ)) * j (br0 L one χ S ∅)
def padicNormalisedLValue (L : LL) (one : Form K) (Φ : Set (Emb K)) (Ω : Emb K → ℂ_[p]) (S P : Finset (RamanujanSelberg.Pl K)) (χ : HeckeCharacter₂ K)
    (k : Emb K → ℤ) : ℂ_[p] :=
  (∏ σ with σ ∈ Φ, ((k σ - 1).toNat.factorial : ℂ_[p])) * (∏ v ∈ P, j (gamInv L one χ v 0)) * PartialLValue j L one Ω S χ k
def HeckeCharacter₂.IsAnticyclotomic₃ (c : K ≃+* K) (χ : HeckeCharacter₂ K) : Prop := ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, i z = z → χ.χ z = 1
def HeckeCharacter₂.Anti (c : K ≃+* K) (χ : HeckeCharacter₂ K) : Prop := ∀ i, AdExt c i → ∀ z, χ.χ (Units.map i.toRingHom.toMonoidHom z) = (χ.χ z)⁻¹
def IsCriticalCharacter (c : K ≃+* K) (Φ : Set (Emb K)) (π : Form K) (α : HeckeCharacter₂ K) (wt : Emb K → ℤ) : Prop := α.Alg wt ∧ Crit Φ π wt ∧
  (∀ σ ∈ Φ, Finset.univ.val.map (fun i => π.k (bar σ) i + wt (bar σ)) = Finset.univ.val.map fun i => 1 - (π.k σ i + wt σ)) ∧
  ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, i z = z →
    (α.χ z : ℂ) = (if ∃ (y : (RamanujanSelberg.Ad K)ˣ) (x : K), c x = x ∧ (z : RamanujanSelberg.Ad K) = y * i y * algebraMap K _ x then 1 else -1) *
      (√‖((nu K).χ z : ℂ)‖ : ℝ)
end chars

def ChoicesNonempty : Prop := Nonempty LL ∧ ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K],
  IsNu (nu K) ∧ IsPsi (psi K) ∧ (∃ e : Emb K → InfiniteAdeles₂ K →+* ℂ, InfExt e) ∧ (∀ c : K ≃+* K, ∃! i, AdExt c i) ∧
  (∃ one : Form K, IsOne one) ∧
  (∀ (K₁ : Type) [Field K₁] [NumberField K₁] (a : K →+* K₁), ∃! i, IsFiniteAdeleExtension a i) ∧
  (∀ (p : ℕ) [Fact p.Prime] (j : ℂ →+* ℂ_[p]), ∃! e : Emb K → FiniteAdeles₇ K →+* ℂ_[p], IsPadicAdelicExtension j e) ∧
  (∀ S : Finset (RamanujanSelberg.Pl K), CompactSpace (Ray S) ∧ T2Space (Ray S) ∧ TotallyDisconnectedSpace (Ray S)) ∧
  ∀ (L : LL) (π : Form K), (∃! ω, π.IsCC ω) ∧ (∃ π', π.IsDual π') ∧
    (∀ (χ : HeckeCharacter₂ K) (S T : Finset (RamanujanSelberg.Pl K)), T ⊆ S → (π.f.n = 1 → ¬ ∃ s : ℂ, ∀ z : (RamanujanSelberg.Ad K)ˣ,
      π.f.φ (RamanujanSelberg.blockScalarDiagonal π.f.n z) * χ.χ z = π.f.φ 1 * (‖((nu K).χ z : ℂ)‖ : ℂ) ^ s) → ∃ B, IsBracket L π χ S T B) ∧ ∀ χ w, IsPar L π χ w (par L π χ w) ∧
    (par L π χ w).IsDual (dualWeilDeligne₂ (par L π χ w)) ∧ LocalCorrespondence.LF.deg (frob (lf w)) = -1 ∧
    ∀ s : ℂ, (euler L π χ w).eval ((RamanujanSelberg.q w : ℂ) ^ (-s)) = InverseTwistedLFactor L π χ w s
def KatzPer : Prop := ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (j : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E]
  (iE : E →+* ℂ), Split j iE → (∃! Ω, IsKatzPeriod j iE Ω) ∧ ∀ Ω, IsKatzPeriod j iE Ω → Ω ≠ 0
end ArtinGalois.AutZ
