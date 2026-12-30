import Mathlib
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]
variable (S 𝒢) in
structure Level where
  K : Subgroup 𝒢
  χ : K →* Sˣ
def Level.triv (S : Type) [CommRing S] (K : Subgroup 𝒢) : Level S 𝒢 := ⟨K, 1⟩
variable (N : Type) [AddCommGroup N] [Module S N]
def transl : MonoidAlgebra S 𝒢 →ₐ[S] Module.End S (𝒢 → N) := MonoidAlgebra.lift S _ 𝒢
  { toFun := fun h => LinearMap.funLeft S N (· * h)
    map_one' := by ext f g; simp
    map_mul' := fun a b => by ext f g; simp [LinearMap.funLeft, mul_assoc] }
variable {N} in
theorem transl_single (h : 𝒢) (c : S) (f : 𝒢 → N) (g : 𝒢) :
    transl N (MonoidAlgebra.single h c) f g = c • f (g * h) := by
  simp [transl, LinearMap.funLeft]
variable (L : Level S 𝒢)
def Level.ideal : Ideal (MonoidAlgebra S 𝒢) :=
  Ideal.span (Set.range fun k : L.K => MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 (L.χ k).val)
def Level.hecke : Subalgebra S (MonoidAlgebra S 𝒢) where
  carrier := {t | ∀ x ∈ L.ideal, x * t ∈ L.ideal}
  mul_mem' ha hb x hx := by rw [← mul_assoc]; exact hb _ (ha x hx)
  add_mem' ha hb x hx := by rw [mul_add]; exact add_mem (ha x hx) (hb x hx)
  algebraMap_mem' s x hx := by rw [← Algebra.commutes]; exact L.ideal.mul_mem_left _ hx
def Level.sub : Submodule S (𝒢 → N) where
  carrier := {f | ∀ (k : L.K) g, f (g * k) = (L.χ k).val • f g}
  add_mem' ha hb k g := by simp [ha k g, hb k g]
  zero_mem' k g := by simp
  smul_mem' c f hf k g := by simp only [Pi.smul_apply, hf k g]; exact smul_comm _ _ _
variable {N}
theorem Level.mem_sub {f : 𝒢 → N} : f ∈ L.sub N ↔ ∀ x ∈ L.ideal, transl N x f = 0 := by
  refine ⟨fun hf x hx => ?_, fun h k g => ?_⟩
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      funext g
      simp [map_sub, transl_single, hf k g]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  · have := congrFun (h _ (Ideal.subset_span ⟨k, rfl⟩)) g
    simpa [map_sub, transl_single, sub_eq_zero] using this
theorem Level.transl_mem {t} (ht : t ∈ L.hecke) {f : 𝒢 → N} (hf : f ∈ L.sub N) : transl N t f ∈ L.sub N :=
  L.mem_sub.2 fun x hx => by rw [← Module.End.mul_apply, ← map_mul]; exact L.mem_sub.1 hf _ (ht x hx)
variable (T : Type) [CommRing T] [Algebra S T]
structure Level.Act where
  op : T → MonoidAlgebra S 𝒢
  mem : ∀ t, op t ∈ L.hecke
  add : ∀ s t, op (s + t) - (op s + op t) ∈ L.ideal
  mul : ∀ s t, op (s * t) - op s * op t ∈ L.ideal
  alg : ∀ s : S, op (algebraMap S T s) - algebraMap S _ s ∈ L.ideal
def Level.scalarHeckeAction : L.Act S := ⟨algebraMap S _, fun s => L.hecke.algebraMap_mem s, by simp, by simp, by simp⟩
variable {L T} (a : L.Act T) (N)
def Fn (_a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] : Type := L.sub N
instance : AddCommGroup (Fn a N) := inferInstanceAs (AddCommGroup (L.sub N))
instance : Module S (Fn a N) := inferInstanceAs (Module S (L.sub N))
variable {a N} in
def Fn.val (f : Fn a N) : 𝒢 → N := Subtype.val f
variable {a N} in
@[ext] theorem Fn.ext {f f' : Fn a N} (h : ∀ g, f.val g = f'.val g) : f = f' := Subtype.ext (funext h)
theorem Level.Act.congr {x y : MonoidAlgebra S 𝒢} (h : x - y ∈ L.ideal) {f : 𝒢 → N} (hf : f ∈ L.sub N) :
    transl N x f = transl N y f := by
  have := L.mem_sub.1 hf _ h
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
def Level.Act.toEnd : T →ₐ[S] Module.End S (L.sub N) where
  toFun t := (transl N (a.op t)).restrict fun _ hf => L.transl_mem (a.mem t) hf
  map_add' s t := LinearMap.ext fun f => Subtype.ext ((Level.Act.congr N (a.add s t) f.2).trans (by simp))
  map_mul' s t := LinearMap.ext fun f => Subtype.ext ((Level.Act.congr N (a.mul s t) f.2).trans (by simp))
  commutes' s := LinearMap.ext fun f => Subtype.ext ((Level.Act.congr N (a.alg s) f.2).trans (by
    rw [AlgHom.commutes]; rfl))
  map_one' := LinearMap.ext fun f => Subtype.ext
    ((Level.Act.congr N (y := 1) (by have := a.alg 1; rwa [map_one, map_one] at this) f.2).trans (by simp))
  map_zero' := LinearMap.ext fun f => Subtype.ext
    ((Level.Act.congr N (y := 0) (by simpa using a.alg 0) f.2).trans (by simp))
instance : Module T (Fn a N) := Module.compHom (L.sub N) (a.toEnd N).toRingHom
theorem Fn.smul_val (t : T) (f : Fn a N) : (t • f).val = transl N (a.op t) f.val := rfl
instance : IsScalarTower S T (Fn a N) := .of_algebraMap_smul fun s f =>
  LinearMap.congr_fun ((a.toEnd N).commutes s) f
theorem transl_left (t : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (x g : 𝒢) :
    transl N t (fun y => f (x * y)) g = transl N t f (x * g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [transl_single, mul_assoc]
variable {Γ : Type} [Group Γ]
def Fn.rho (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) : Representation T Γ (Fn a N) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => f.val ((ι γ)⁻¹ * g), fun k g => by
        show f.val _ = _ • f.val _
        rw [← mul_assoc]; exact f.2 k _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => Fn.ext fun g => (transl_left N _ _ _ _).symm }
  map_one' := LinearMap.ext fun f => Fn.ext fun g => by show f.val _ = f.val g; simp
  map_mul' x y := LinearMap.ext fun f => Fn.ext fun g => by show f.val _ = f.val _; simp [mul_assoc]
abbrev coef (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) : Rep T Γ := Rep.of (Fn.rho a N ι)
abbrev cochains (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) :
    CochainComplex (ModuleCat T) ℕ := groupCohomology.inhomogeneousCochains (coef a N ι)
abbrev coh (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (ι : Γ →* 𝒢) (n : ℕ) : ModuleCat T :=
  groupCohomology (coef a N ι) n
def funRho {T Γ : Type} [CommRing T] [Group Γ] (X : Type) [MulAction Γ X] (M : Rep T Γ) :
    Representation T Γ (X → M.V) where
  toFun γ :=
    { toFun := fun f x => M.ρ γ (f (γ⁻¹ • x))
      map_add' := fun _ _ => by funext x; simp
      map_smul' := fun _ _ => by funext x; simp }
  map_one' := by ext f x; simp
  map_mul' x y := by ext f z; simp [mul_smul]
abbrev funRep {T Γ : Type} [CommRing T] [Group Γ] (X : Type) [MulAction Γ X] (M : Rep T Γ) : Rep T Γ :=
  Rep.of (funRho X M)
def constHom {T Γ : Type} [CommRing T] [Group Γ] (X : Type) [MulAction Γ X] (M : Rep T Γ) : M ⟶ funRep X M :=
  Rep.ofHom ⟨LinearMap.pi fun _ => LinearMap.id, fun _ => rfl⟩
def LocalisationVanishes {T : Type} [CommRing T] (m : Ideal T) (M : Type) [AddCommGroup M] [Module T M] : Prop :=
  ∃ t ∉ m, ∀ x : M, t • x = 0
def dbl (S : Type) [CommRing S] {H : Type} [Group H] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) : MonoidAlgebra S 𝒢 :=
  ∑ᶠ h ∈ MulAction.orbit Kw (δ : H ⧸ Kw), MonoidAlgebra.single (j h.out) 1
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢]
structure Geom (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) : Type 1 where
  D : Type
  [top : TopologicalSpace D]
  [act : MulAction Γ D]
  [cts : ContinuousConstSMul Γ D]
  cell : Nonempty (D ≃ₜ (Fin n → ℝ))
  ori : ∀ m : ℕ, 0 < m → ∀ γ : Γ, Homeomorph.smul γ ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ m)
  cnt : Countable Γ
  cls : ∃ s : Finset 𝒢, ∀ g, ∃ γ, ∃ y ∈ s, y⁻¹ * (ι γ * g) ∈ K
  prop : ∀ C : Set D, IsCompact C → ∀ g g', {γ : Γ | (∃ x ∈ C, γ • x ∈ C) ∧ g'⁻¹ * (ι γ * g) ∈ K}.Finite
  free : ∀ (γ : Γ) (x : D) g, γ • x = x → g⁻¹ * (ι γ * g) ∈ K → γ = 1
  Lin : Type
  Pln : Type
  [actL : MulAction Γ Lin]
  [actP : MulAction Γ Pln]
  inc : Lin → Pln → Prop
  inc_smul : ∀ (γ : Γ) ℓ W, inc ℓ W → inc (γ • ℓ) (γ • W)
  uniq : ∀ ℓ ℓ' W W', ℓ ≠ ℓ' → inc ℓ W → inc ℓ' W → inc ℓ W' → inc ℓ' W' → W = W'
  two : ∀ W, ∃ ℓ ℓ', ℓ ≠ ℓ' ∧ inc ℓ W ∧ inc ℓ' W
  ht : Lin → 𝒢 → D → ℝ
  pos : ∀ ℓ g x, 0 < ht ℓ g x
  cont : ∀ ℓ g, Continuous (ht ℓ g)
  inv : ∀ (γ : Γ) ℓ g x, ht (γ • ℓ) (ι γ * g) (γ • x) = ht ℓ g x
  invK : ∀ ℓ g x, ∀ k ∈ K, ht ℓ (g * k) x = ht ℓ g x
  shift : ∀ h, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, ht ℓ (g * h) x ≤ c * ht ℓ g x
  heightLocallyFinite : ∀ g (C : Set D), IsCompact C → {ℓ | ∃ x ∈ C, ht ℓ g x < 1}.Finite
  span : ∀ g x ℓ ℓ', ℓ ≠ ℓ' → ht ℓ g x < 1 → ht ℓ' g x < 1 → ∃ W, ∀ ℓ'', ht ℓ'' g x < 1 → inc ℓ'' W
  conv₁ : ∀ ℓ g (ε : ℝ), 0 < ε → ∃ (r : ℕ) (φ : D → Fin r → ℝ), Topology.IsEmbedding φ ∧
    Convex ℝ (φ '' {x | ht ℓ g x < ε}) ∧ ∃ x, ht ℓ g x < ε
  conv₂ : ∀ W g (ε : ℝ), 0 < ε → ∃ (r : ℕ) (φ : D → Fin r → ℝ), Topology.IsEmbedding φ ∧
    (∀ ℓ, inc ℓ W → Convex ℝ (φ '' {x | ht ℓ g x < ε})) ∧
    ∀ s : Finset Lin, (∀ ℓ ∈ s, inc ℓ W) → ∃ x, ∀ ℓ ∈ s, ht ℓ g x < ε
  core : ∀ ε : ℝ, 0 < ε → ∃ C : Set D, IsCompact C ∧ ∃ s : Finset 𝒢, ∀ g x, (∀ ℓ, ε ≤ ht ℓ g x) →
    ∃ γ : Γ, γ • x ∈ C ∧ ∃ y ∈ s, y⁻¹ * (ι γ * g) ∈ K
attribute [instance] Geom.top Geom.act Geom.cts Geom.actL Geom.actP
def Geom.Flag {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n) : Type := {p : X.Lin × X.Pln // X.inc p.1 p.2}
instance {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n) : MulAction Γ X.Flag where
  smul γ p := ⟨γ • p.1, X.inc_smul γ _ _ p.2⟩
  one_smul p := Subtype.ext (one_smul Γ p.1)
  mul_smul a b p := Subtype.ext (mul_smul a b p.1)
open Classical in
def cosetCoef {S : Type} [CommRing S] (K : Subgroup 𝒢) (t : MonoidAlgebra S 𝒢) (x : 𝒢) : S :=
  ∑ h ∈ t.coeff.support with x⁻¹ * h ∈ K, t.coeff h
def Transp {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {K : Subgroup 𝒢}
    (a a' : (Level.triv S K).Act T) : Prop := ∀ t x, cosetCoef K (a.op t) x = cosetCoef K (a'.op t) x⁻¹
def TopFin : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (_ : Geom ι K n)
  (Λ : Type) [Field Λ] [Finite Λ] (j : ℕ), Finite (coh (Level.triv Λ K).scalarHeckeAction Λ ι j) ∧
    (n < j → Subsingleton (coh (Level.triv Λ K).scalarHeckeAction Λ ι j))
abbrev toStr {T : Type} [CommRing T] (X : Type) [MulAction Γ X] (M : Rep T Γ) (j : ℕ) :
    groupCohomology M j →ₗ[T] groupCohomology (funRep X M) j :=
  (groupCohomology.map (MonoidHom.id Γ) (constHom X M) j).hom
def TopBd : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ T : Type) [Field Λ] [Finite Λ] [CommRing T] [Algebra Λ T] (a a' : (Level.triv Λ K).Act T) (𝔪 : Ideal T)
  (q r : ℕ), 𝔪.IsPrime → Transp a a' → q + 1 + r = n → LocalisationVanishes 𝔪 (coh a' Λ ι r) →
  (∀ j, LocalisationVanishes 𝔪 (groupCohomology (funRep X.Lin (coef a Λ ι)) j)) →
  (∀ j, LocalisationVanishes 𝔪 (groupCohomology (funRep X.Flag (coef a Λ ι)) j)) →
  LocalisationVanishes 𝔪 (groupCohomology (funRep X.Pln (coef a Λ ι)) q ⧸ LinearMap.range (toStr X.Pln (coef a Λ ι) q)) ∧
  LocalisationVanishes 𝔪 (LinearMap.ker (toStr X.Pln (coef a Λ ι) (q + 1)))
def SubQ (T : Type) [CommRing T] (M M' : Type) [AddCommGroup M] [Module T M] [AddCommGroup M'] [Module T M'] : Prop :=
  ∃ (P : Submodule T M') (f : P →ₗ[T] M), Function.Surjective f
structure IsConjugationCohomology {T : Type} [CommRing T] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (b : ℕ) (B : Rep T (Γ ⧸ N))
    (e : B.V ≃ₗ[T] groupCohomology (Rep.res N.subtype M) b) : Prop where
  conj : ∀ (γ : Γ) (z z' : groupCohomology.cocycles (Rep.res N.subtype M) b),
    (∀ x : Fin b → N, (groupCohomology.iCocycles _ b z' : (Fin b → N) → M.V) x =
      M.ρ γ ((groupCohomology.iCocycles _ b z : (Fin b → N) → M.V) fun i => MulAut.conjNormal γ⁻¹ (x i))) →
    B.ρ (γ : Γ ⧸ N) (e.symm (groupCohomology.π _ b z)) = e.symm (groupCohomology.π _ b z')
def HochschildSerreFiltration : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ),
  ∃ (B : ℕ → Rep T (Γ ⧸ N)) (e : ∀ b, (B b).V ≃ₗ[T] groupCohomology (Rep.res N.subtype M) b),
    (∀ b, IsConjugationCohomology N M b (B b) (e b)) ∧ ∀ n, ∃ F : ℕ → Submodule T (groupCohomology M n), F 0 = ⊥ ∧ F (n + 1) = ⊤ ∧
      ∀ b ≤ n, F b ≤ F (b + 1) ∧
        SubQ T (F (b + 1) ⧸ (F b).submoduleOf (F (b + 1))) (groupCohomology (B b) (n - b))
def ShapiroLemma₃ : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (X : Type) [MulAction Γ X] (x : X) (P : Subgroup Γ)
  (M : Rep T Γ), (∀ y, ∃ γ : Γ, γ • x = y) → (∀ γ, γ ∈ P ↔ γ • x = x) → ∀ j,
  ∃ e : groupCohomology (funRep X M) j ≃ₗ[T] groupCohomology (Rep.res P.subtype M) j,
    ∀ c, e (toStr X M j c) = groupCohomology.map P.subtype (𝟙 _) j c
def FinCoh (p : ℕ) (Γ : Type) [Group Γ] : Prop :=
  ∀ M : Rep (ZMod p) Γ, Finite M.V → ∀ j, Finite (groupCohomology M j)
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
section cup
variable {T Γ : Type} [CommRing T] [Group Γ]
def IsCob (M : Rep T Γ) : (n : ℕ) → ((Fin n → Γ) → M.V) → Prop
  | 0, f => f = 0
  | n + 1, f => ∃ g, (inhomogeneousCochains.d M n).hom g = f
def IsCoc (M : Rep T Γ) (n : ℕ) (f : (Fin n → Γ) → M.V) : Prop := (inhomogeneousCochains.d M n).hom f = 0
def headProd {n : ℕ} (γ : Fin n → Γ) (j : ℕ) : Γ := ((List.ofFn γ).take j).prod
end cup
structure Blocks (Λ V R : Type) [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group R] (b : ℕ) where
  ρ : Representation Λ R V
  σ : ℕ
  s : Fin σ → Module.End Λ V
  orth : CompleteOrthogonalIdempotents s
  comm : ∀ i r, s i * ρ r = ρ r * s i
  four : ∀ i, ∃ e : Fin 4 → V, LinearMap.range (s i) = Submodule.span Λ (Set.range e)
  six : IsUnit (6 : Λ)
  bl : Fin b → Fin σ
  mono : Monotone bl
  φ : MultilinearMap Λ (fun _ : Fin b => V) Λ
  proj : ∀ v, φ (fun j => s (bl j) (v j)) = φ v
  alt : ∀ v i j, i ≠ j → bl i = bl j → v i = v j → φ v = 0
  ξ : R →* Λˣ
  eqv : ∀ r v, φ (fun j => ρ r (v j)) = (ξ r : Λ) * φ v
  v₀ : Fin b → V
  mem : ∀ j, s (bl j) (v₀ j) = v₀ j
  one : φ v₀ = 1
  eig : ∀ (ψ : V [⋀^Fin b]→ₗ[Λ] Λ) r, ψ (fun j => ρ r (v₀ j)) = (ξ r : Λ) * ψ v₀
def IsLatticeSubgroup {Γ : Type} [Group Γ] (Λ : Type) {V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] (N : Subgroup Γ)
    (x : Γ → V) : Prop := ∃ (r : ℕ) (e : Multiplicative (Fin r → ℤ) ≃* N) (B : Module.Basis (Fin r) Λ V),
  ∀ i, B i = x (e (Multiplicative.ofAdd (Pi.single i 1)))
def chRep {Λ Q : Type} [CommRing Λ] [Group Q] (χ : Q →* Λˣ) : Rep Λ Q := Rep.of (k := Λ) (G := Q) (X := Λ)
  { toFun := fun q => (χ q : Λ) • LinearMap.id
    map_one' := by ext; simp
    map_mul' := fun a b => by ext; simp [mul_comm] }
def GrpInj : Prop := ∀ (Λ V Γ Q : Type) [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group Γ] [Group Q] (b q : ℕ)
  (B : Blocks Λ V Q b) (π : Γ →* Q) (x : Γ → V) (χ : Q →* Λˣ) (z : (Fin q → Q) → Λ), Function.Surjective π →
  (∀ g h, x (g * h) = x g + B.ρ (π g) (x h)) → IsLatticeSubgroup Λ π.ker x → IsCoc (chRep χ) q z →
  IsCob (chRep ((χ * B.ξ).comp π)) (b + q) (fun γ =>
    (B.φ (fun j => B.ρ (π (headProd γ j)) (x (γ (Fin.castAdd q j)))) *
      (χ (π (headProd γ b)) * z fun i => π (γ (Fin.natAdd b i))) : Λ)) → IsCob (chRep χ) q z
section comp
variable {S Γ 𝒢 : Type} [CommRing S] [Group Γ] [Group 𝒢] (L : Level S 𝒢) (ι : Γ →* 𝒢)
def stabAt (K : Subgroup 𝒢) (g : 𝒢) : Subgroup Γ := K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp ι)
def toLev (K : Subgroup 𝒢) (g : 𝒢) : stabAt ι K g →* K :=
  ((MulAut.conj g⁻¹).toMonoidHom.comp ι).subgroupComap K
def compRep (g : 𝒢) (N : Type) [AddCommGroup N] [Module S N] : Rep S (stabAt ι L.K g) :=
  Rep.of (k := S) (X := N)
  { toFun := fun γ => (((L.χ (toLev ι L.K g γ))⁻¹ : Sˣ) : S) • LinearMap.id
    map_one' := by ext; simp
    map_mul' := fun a b => by ext; simp [mul_smul] }
end comp
def CompTest : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] (L : Level S 𝒢)
  (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N] (n : ℕ) (z : (Fin n → Γ) → Fn a N)
  (R : Set 𝒢), (∀ g, ∃ γ, ∃ y ∈ R, y⁻¹ * (ι γ * g) ∈ L.K) → IsCoc (coef a N ι) n z →
  ((∀ g ∈ R, IsCob (compRep L ι g N) n fun γ => (z fun i => (γ i).1).val g) → IsCob (coef a N ι) n z) ∧
  ∀ g, IsCoc (compRep L ι g N) n (fun γ => (z fun i => (γ i).1).val g) ∧
    (IsCob (coef a N ι) n z → IsCob (compRep L ι g N) n fun γ => (z fun i => (γ i).1).val g)
def Level.res {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (L : Level S 𝒢) (j : H →* 𝒢) : Level S H :=
  ⟨L.K.comap j, L.χ.comp (j.subgroupComap L.K)⟩
def ResLev : Prop := ∀ (S T Γ 𝒢 H : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] [Group H]
  (L : Level S 𝒢) (a : L.Act T) (j : H →* 𝒢) (ι : Γ →* H) (o : T → MonoidAlgebra S H), Function.Injective j →
  (∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ L.ideal) → ∃ a' : (L.res j).Act T, a'.op = o ∧
    ∀ (N : Type) [AddCommGroup N] [Module S N] (n : ℕ),
      ∃ f : coh a N (j.comp ι) n →ₗ[T] coh a' N ι n, Function.Surjective f
structure Strat {S Λ V ΓP ΓM Pa Ma : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
    [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (LP : Level S Pa) (LM : Level S Ma)
    {b : ℕ} (B : Blocks Λ V LM.K b) where
  pr : Pa →* Ma
  sec : Ma →* Pa
  prq : ΓP →* ΓM
  leviSection : ΓM →* ΓP
  projectionSection : ∀ m, pr (sec m) = m
  proj_leviSection : ∀ m, prq (leviSection m) = m
  stratumProjectionRational : ∀ γ, pr (ιP γ) = ιM (prq γ)
  sec_rat : ∀ γ, sec (ιM γ) = ιP (leviSection γ)
  prK : ∀ k ∈ LP.K, pr k ∈ LM.K
  secK : ∀ k ∈ LM.K, sec k ∈ LP.K
  chr : ∀ k : LP.K, algebraMap S Λ (LP.χ k) * B.ξ ⟨pr k, prK k k.2⟩ = algebraMap S Λ (LM.χ ⟨pr k, prK k k.2⟩)
  y : Pa → V
  yK : ∀ g g' (k : LP.K), B.ρ ⟨pr k, prK k k.2⟩ (y (g * k) - y (g' * k)) = y g - y g'
  lat : ∀ m, IsLatticeSubgroup Λ (prq.comp (stabAt ιP LP.K (sec m)).subtype).ker fun γ => y ((ιP γ.1)⁻¹ * sec m) - y (sec m)
def Strat.cup {S Λ V ΓP ΓM Pa Ma : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
    [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma}
    {b : ℕ} {B : Blocks Λ V LM.K b} (X : Strat ιP ιM LP LM B) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ)
    (γ : Fin (b + q) → ΓP) (g : Pa) : Λ :=
  B.φ (fun j => X.y ((ιP (headProd γ (j + 1)))⁻¹ * g) - X.y ((ιP (headProd γ j))⁻¹ * g)) *
    z (fun i => X.prq (γ (Fin.natAdd b i))) (X.pr ((ιP (headProd γ b))⁻¹ * g))
def Strat.Ind {S Λ V ΓP ΓM Pa Ma T : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
    [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] {ιP : ΓP →* Pa} {ιM : ΓM →* Ma} {LP : Level S Pa} {LM : Level S Ma}
    {b : ℕ} {B : Blocks Λ V LM.K b} (X : Strat ιP ιM LP LM B) [CommRing T] [Algebra S T] (aP : LP.Act T)
    (aM : LM.Act T) {q : ℕ} (α : coh aM Λ ιM q →ₗ[T] coh aP Λ ιP (b + q)) : Prop :=
  ∀ z : groupCohomology.cocycles (coef aM Λ ιM) q, ∃ z' : groupCohomology.cocycles (coef aP Λ ιP) (b + q),
    (∀ γ g, Fn.val (a := aP) (N := Λ) ((groupCohomology.iCocycles _ _ z' : (Fin (b + q) → ΓP) → Fn aP Λ) γ) g =
      X.cup (fun γ' => Fn.val (a := aM) (N := Λ)
        ((groupCohomology.iCocycles _ _ z : (Fin q → ΓM) → Fn aM Λ) γ')) γ g) ∧
    α (groupCohomology.π _ _ z) = groupCohomology.π _ _ z'
def CupMap : Prop := ∀ (S Λ V ΓP ΓM Pa Ma T : Type) [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (LP : Level S Pa) (LM : Level S Ma) (b : ℕ)
  (B : Blocks Λ V LM.K b) (X : Strat ιP ιM LP LM B) [CommRing T] [Algebra S T] (aP : LP.Act T) (aM : LM.Act T) (q : ℕ),
  (∀ t, aM.op t - MonoidAlgebra.mapDomain X.pr (aP.op t) ∈ LM.ideal) →
  (∀ t, ∀ h ∈ (aP.op t).coeff.support, ∀ g, X.y (g * h) = X.y g) → ∃ α : _ →ₗ[T] coh aP Λ ιP (b + q), X.Ind aP aM α
def CupInj : Prop := ∀ (S Λ V ΓP ΓM Pa Ma T : Type) [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (LP : Level S Pa) (LM : Level S Ma) (b : ℕ)
  (B : Blocks Λ V LM.K b) (X : Strat ιP ιM LP LM B) [CommRing T] [Algebra S T] (aP : LP.Act T) (aM : LM.Act T) (q : ℕ)
  (α : _ →ₗ[T] coh aP Λ ιP (b + q)), X.Ind aP aM α → Function.Injective α
structure BocksteinRingData {S Λ Pa : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] [Group Pa] (L : Level S Pa) (n : ℕ) where
  S₀ : Subring S
  onto : ∀ c : Λ, ∃ s ∈ S₀, algebraMap S Λ s = c
  u : Sˣ
  pow : u ^ n = 1
  red : algebraMap S Λ u = 1
  chr : (n : Λ) = 0
  r : RingHom.ker (algebraMap S Λ) →ₗ[S] Λ
  r_u : ∀ x : RingHom.ker (algebraMap S Λ), ∀ s : S, x.1 = ((u : S) - 1) * s → r x = algebraMap S Λ s
  r_0 : ∀ x : RingHom.ker (algebraMap S Λ), x.1 ∈ S₀ → r x = 0
  lam : L.K →* Multiplicative (ZMod n)
  χ₀ : L.K →* S₀ˣ
  fac : ∀ k, (L.χ k : S) = (χ₀ k : S₀) * (u : S) ^ (Multiplicative.toAdd (lam k)).val
  ell : Pa → ZMod n
  ellK : ∀ g (k : L.K), ell (g * k) = ell g + Multiplicative.toAdd (lam k)
def Emb : Prop := ∀ (S Λ V ΓP ΓM Pa Ma T : Type) [CommRing S] [CommRing Λ] [Algebra S Λ] [AddCommGroup V] [Module Λ V]
  [Group ΓP] [Group ΓM] [Group Pa] [Group Ma] (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (LP : Level S Pa) (LM : Level S Ma) (b : ℕ)
  (B : Blocks Λ V LM.K (b + 1)) (B' : Blocks Λ V LM.K b) (X : Strat ιP ιM LP LM B) [CommRing T] [Algebra S T]
  (aP : LP.Act T) (aM : LM.Act T) (q n : ℕ) [NeZero n] (Z : BocksteinRingData (Λ := Λ) LP n) (lv : V →ₗ[Λ] Λ),
  B'.ρ = B.ρ → B'.ξ = B.ξ → (∀ v, B.φ v = lv (v 0) * B'.φ (Fin.tail v)) →
  (∀ g g', lv (X.y g - X.y g') = ((Z.ell g - Z.ell g').val : Λ)) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain X.pr (aP.op t) ∈ LM.ideal) →
  (∀ t, ∀ h ∈ (aP.op t).coeff.support, ∀ g, X.y (g * h) = X.y g) →
  ∃ α : coh aM Λ ιM q →ₗ[T] coh aP (RingHom.ker (algebraMap S Λ)) ιP (b + q + 1), Function.Injective α
def FreeAbelianAlternatingCohomology : Prop := ∀ (Λ M : Type) [CommRing Λ] [AddCommGroup M] [Module Λ M] (r b : ℕ)
  (z : (Fin b → Multiplicative (Fin r → ℤ)) → M), IsCoc (Rep.trivial Λ _ M) b z →
  (∃ ψ : (Fin r → ℤ) [⋀^Fin b]→ₗ[ℤ] M, ∀ v, ψ v = ∑ σ : Equiv.Perm (Fin b),
    (σ.sign : ℤ) • z fun i => Multiplicative.ofAdd (v (σ i))) ∧
  (IsCob (Rep.trivial Λ _ M) b z ↔ ∀ v : Fin b → Fin r → ℤ,
    ∑ σ : Equiv.Perm (Fin b), (σ.sign : ℤ) • z (fun i => Multiplicative.ofAdd (v (σ i))) = 0)
def LerayH : Prop := ∀ (Λ Γ Q : Type) [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (W : ℕ → Rep.{0} Λ Q)
  (ω : ∀ b, (Fin b → Γ) → (W b).V), Function.Surjective π → (∀ b, Module.Projective Λ (W b).V) →
  (∀ b, IsCoc (Rep.res π (W b)) b (ω b)) →
  (∀ (M : Type) [AddCommGroup M] [Module Λ M] b,
    (∀ f : (W b).V →ₗ[Λ] M, IsCob (Rep.trivial Λ π.ker M) b (fun γ => f (ω b fun i => (γ i).1)) → f = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ π.ker M) b z → ∃ f : (W b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (z - fun γ => f (ω b fun i => (γ i).1))) →
  ∀ (M : Rep.{0} Λ Q) (b q : ℕ) (z : (Fin q → Q) → ((W b).V →ₗ[Λ] M.V)),
    IsCoc (Rep.of (Representation.linHom (W b).ρ M.ρ)) q z →
    IsCob (Rep.res π M) (b + q) (fun γ => Representation.linHom (W b).ρ M.ρ (π (headProd γ b))
      (z fun i => π (γ (Fin.natAdd b i))) (ω b fun j => γ (Fin.castAdd q j))) →
    IsCob (Rep.of (Representation.linHom (W b).ρ M.ρ)) q z
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
open Finset
def face {α : Type} (i : ℕ) (x : ℕ → α) : ℕ → α := fun k => if k < i then x k else x (k + 1)
def auxiliaryTransform {α : Type} (a : ℕ) (x : ℕ → α) : ℕ → α := fun k => x (a + k)
def hs {G : Type} [Group G] (x : ℕ → G) (n : ℕ) : Fin n → G := fun i => (x i)⁻¹ * x (i + 1)
theorem face_lt {α : Type} {i k : ℕ} (x : ℕ → α) (h : k < i) : face i x k = x k := if_pos h
theorem face_ge {α : Type} {i k : ℕ} (x : ℕ → α) (h : i ≤ k) : face i x k = x (k + 1) := if_neg (by omega)
theorem face_map {α β : Type} (f : α → β) (i : ℕ) (x : ℕ → α) :
    face i (fun k => f (x k)) = fun k => f (face i x k) := by
  funext k; by_cases h : k < i
  · simp [face_lt _ h]
  · simp [face_ge _ (not_lt.1 h)]
section tele
variable {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] {b : ℕ}
def diffPhi (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) : Λ := φ fun j => a (j + 1) - a j
def skipPhi (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) (i : ℕ) : Λ :=
  φ fun j => face i (fun k => a (k + 1) - a k) j
theorem diff_face_zero (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) :
    diffPhi φ (face 0 a) = skipPhi φ a 0 := by
  unfold diffPhi skipPhi
  refine congrArg φ (funext fun j => ?_)
  rw [face_ge _ (Nat.zero_le _), face_ge _ (Nat.zero_le _), face_ge _ (Nat.zero_le _)]
theorem diff_face_last (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) :
    diffPhi φ (face (b + 1) a) = skipPhi φ a b := by
  unfold diffPhi skipPhi
  refine congrArg φ (funext fun j => ?_)
  have := j.2
  rw [face_lt _ (by omega), face_lt _ (by omega), face_lt _ this]
theorem diff_face_mid (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) {i : ℕ} (h : i < b) :
    diffPhi φ (face (i + 1) a) = skipPhi φ a i + skipPhi φ a (i + 1) := by
  classical
  let v : ℕ → V := fun k => a (k + 1) - a k
  let w : Fin b → V := fun j => face (i + 1) v j
  let j0 : Fin b := ⟨i, h⟩
  have e0 : (fun j : Fin b => face (i + 1) a (j + 1) - face (i + 1) a j) =
      Function.update w j0 (v (i + 1) + v i) := by
    funext j
    by_cases hj : j = j0
    · subst hj
      simp only [Function.update_self, j0, v]
      rw [face_ge _ (by omega), face_lt _ (by omega)]
      abel
    · have hne : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      simp only [w]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [face_lt _ (by omega), face_lt _ (by omega), face_lt _ (by omega)]
      · rw [face_ge _ (by omega), face_ge _ (by omega), face_ge _ (by omega)]
  have e1 : Function.update w j0 (v i) = fun j : Fin b => face (i + 1) v j := by
    funext j
    by_cases hj : j = j0
    · subst hj
      simp only [Function.update_self, j0]
      rw [face_lt _ (by omega)]
    · rw [Function.update_of_ne hj]
  have e2 : Function.update w j0 (v (i + 1)) = fun j : Fin b => face i v j := by
    funext j
    by_cases hj : j = j0
    · subst hj
      simp only [Function.update_self, j0]
      rw [face_ge _ (by omega)]
    · have hne : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
      rw [Function.update_of_ne hj]
      simp only [w]
      rcases lt_or_gt_of_ne hne with h1 | h1
      · rw [face_lt _ (by omega), face_lt _ (by omega)]
      · rw [face_ge _ (by omega), face_ge _ (by omega)]
  unfold diffPhi skipPhi
  rw [e0, MultilinearMap.map_update_add, e1, e2]
theorem diff_cocycle (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ) (a : ℕ → V) :
    ∑ i ∈ range (b + 2), (-1 : Λ) ^ i * diffPhi φ (face i a) = 0 := by
  rw [sum_range_succ, sum_range_succ', diff_face_zero, diff_face_last]
  have h : ∀ i ∈ range b, (-1 : Λ) ^ (i + 1) * diffPhi φ (face (i + 1) a) =
      (-1) ^ (i + 1) * skipPhi φ a (i + 1) - (-1) ^ i * skipPhi φ a i := fun i hi => by
    rw [diff_face_mid φ a (mem_range.1 hi), pow_succ]; ring
  rw [sum_congr rfl h, sum_range_sub (fun i => (-1 : Λ) ^ i * skipPhi φ a i), pow_succ]
  ring
end tele
theorem aw {Λ α : Type} [CommRing Λ] (A B : (ℕ → α) → Λ) (a q : ℕ) (x : ℕ → α)
    (hA : ∑ i ∈ range (a + 2), (-1 : Λ) ^ i * A (face i x) = 0)
    (hl : ∀ i, a + 1 ≤ i → A (face i x) = A x) :
    ∑ i ∈ range (a + q + 2), (-1 : Λ) ^ i * (A (face i x) * B (auxiliaryTransform a (face i x))) =
      (-1) ^ a * (A x * ∑ i ∈ range (q + 2), (-1 : Λ) ^ i * B (face i (auxiliaryTransform a x))) := by
  have e : a + q + 2 = (a + 1) + (q + 1) := by omega
  have hL : ∑ i ∈ range (a + 1), (-1 : Λ) ^ i * A (face i x) = (-1) ^ a * A x := by
    have h2 := hA
    rw [sum_range_succ, hl _ le_rfl, pow_succ] at h2
    linear_combination h2
  have hS : ∀ i ∈ range (a + 1), auxiliaryTransform a (face i x) = face 0 (auxiliaryTransform a x) := fun i hi => by
    have := mem_range.1 hi
    funext k
    simp only [auxiliaryTransform]
    rw [face_ge _ (by omega), face_ge _ (by omega)]
    rfl
  have hR : ∀ j, auxiliaryTransform a (face (a + 1 + j) x) = face (j + 1) (auxiliaryTransform a x) := fun j => by
    funext k
    simp only [auxiliaryTransform]
    by_cases h : k < j + 1
    · rw [face_lt _ (by omega), face_lt _ h]
      rfl
    · rw [face_ge _ (by omega), face_ge _ (by omega)]
      rfl
  rw [e, sum_range_add, sum_range_succ' _ (q + 1)]
  have h1 : ∑ i ∈ range (a + 1), (-1 : Λ) ^ i * (A (face i x) * B (auxiliaryTransform a (face i x))) =
      (-1) ^ a * A x * B (face 0 (auxiliaryTransform a x)) := by
    rw [← hL, sum_mul]
    exact sum_congr rfl fun i hi => by rw [hS i hi]; ring
  have h2 : ∑ j ∈ range (q + 1), (-1 : Λ) ^ (a + 1 + j) *
      (A (face (a + 1 + j) x) * B (auxiliaryTransform a (face (a + 1 + j) x))) =
      (-1) ^ a * (A x * ∑ j ∈ range (q + 1), (-1 : Λ) ^ (j + 1) * B (face (j + 1) (auxiliaryTransform a x))) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hl _ (by omega), hR, pow_add, pow_add, pow_add]
    ring
  rw [h1, h2]
  ring
section dF
variable {Λ Γ 𝒢 : Type} [CommRing Λ] [Group Γ] [Group 𝒢]
def dF (ι : Γ →* 𝒢) (n : ℕ) (f : (Fin n → Γ) → 𝒢 → Λ) (γ : Fin (n + 1) → Γ) (g : 𝒢) : Λ :=
  f (fun i => γ i.succ) ((ι (γ 0))⁻¹ * g) +
    ∑ j : Fin (n + 1), (-1 : Λ) ^ ((j : ℕ) + 1) * f (Fin.contractNth j (· * ·) γ) g
theorem contract_hs (x : ℕ → Γ) (n : ℕ) (j : Fin (n + 1)) :
    Fin.contractNth j (· * ·) (hs x (n + 1)) = hs (face (j + 1) x) n := by
  funext k
  simp only [Fin.contractNth, hs]
  rcases lt_trichotomy (k : ℕ) (j : ℕ) with h | h | h
  · rw [if_pos h, face_lt _ (by omega), face_lt _ (by omega)]
    simp
  · rw [if_neg (by omega), if_pos h, face_lt _ (by omega), face_ge _ (by omega)]
    simp [h, mul_assoc]
  · rw [if_neg (by omega), if_neg (by omega), face_ge _ (by omega), face_ge _ (by omega)]
    simp
theorem dF_homogeneous (ι : Γ →* 𝒢) (n : ℕ) (f : (Fin n → Γ) → 𝒢 → Λ) (x : ℕ → Γ) (g : 𝒢) :
    dF ι n f (hs x (n + 1)) ((ι (x 0))⁻¹ * g) =
      ∑ i ∈ range (n + 2), (-1 : Λ) ^ i * f (hs (face i x) n) ((ι (face i x 0))⁻¹ * g) := by
  rw [sum_range_succ', dF, add_comm]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range
      (fun k => (-1 : Λ) ^ (k + 1) * f (hs (face (k + 1) x) n) ((ι (face (k + 1) x 0))⁻¹ * g)) (n + 1)]
    refine sum_congr rfl fun j _ => ?_
    rw [contract_hs, face_lt x (show 0 < (j : ℕ) + 1 by omega)]
  · have e1 : (fun i : Fin n => hs x (n + 1) i.succ) = hs (face 0 x) n := by
      funext i
      simp only [hs, Fin.val_succ]
      rw [face_ge _ (by omega), face_ge _ (by omega)]
    rw [e1, face_ge _ (le_refl 0)]
    simp [hs, mul_assoc]
end dF
end CupProductInjectivity₂
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CupProductInjectivity₂
open Finset
section InitialProduct
variable {Γ : Type} [Group Γ]
theorem headProd_zero {n : ℕ} (γ : Fin n → Γ) : headProd γ 0 = 1 := by simp [headProd]
theorem headProd_succ {n : ℕ} (γ : Fin n → Γ) {j : ℕ} (h : j < n) :
    headProd γ (j + 1) = headProd γ j * γ ⟨j, h⟩ := by
  unfold headProd
  rw [List.prod_take_succ _ _ (by simpa using h)]
  simp
theorem headProd_hs (x : ℕ → Γ) (n : ℕ) {j : ℕ} (h : j ≤ n) : headProd (hs x n) j = (x 0)⁻¹ * x j := by
  induction j with
  | zero => simp [headProd_zero]
  | succ j ih =>
    rw [headProd_succ _ (by omega), ih (by omega)]
    simp [hs, mul_assoc]
theorem hs_headProd {n : ℕ} (γ : Fin n → Γ) : hs (fun k => headProd γ k) n = γ := by
  funext i
  simp [hs, headProd_succ γ i.2]
end InitialProduct
section raw
variable {Λ V ΓP ΓM Pa Ma : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group ΓP] [Group ΓM] [Group Pa]
  [Group Ma] (ιP : ΓP →* Pa) (ιM : ΓM →* Ma) (prq : ΓP →* ΓM) (pr : Pa →* Ma) (y : Pa → V) {b : ℕ}
  (φ : MultilinearMap Λ (fun _ : Fin b => V) Λ)
def multilinearCupCochain {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (γ : Fin (b + q) → ΓP) (g : Pa) : Λ :=
  φ (fun j => y ((ιP (headProd γ (j + 1)))⁻¹ * g) - y ((ιP (headProd γ j))⁻¹ * g)) *
    z (fun i => prq (γ (Fin.natAdd b i))) (pr ((ιP (headProd γ b))⁻¹ * g))
def zh {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (w : ℕ → ΓP) (g : Pa) : Λ :=
  z (hs (fun k => prq (w k)) q) (pr ((ιP (w 0))⁻¹ * g))
theorem cup_hs {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (x : ℕ → ΓP) (g : Pa) :
    multilinearCupCochain ιP prq pr y φ z (hs x (b + q)) ((ιP (x 0))⁻¹ * g) =
      diffPhi φ (fun k => y ((ιP (x k))⁻¹ * g)) * zh ιP prq pr z (auxiliaryTransform b x) g := by
  unfold multilinearCupCochain zh diffPhi
  congr 1
  · refine congrArg φ (funext fun j => ?_)
    have := j.2
    rw [headProd_hs x _ (show (j : ℕ) + 1 ≤ b + q by omega), headProd_hs x _ (show (j : ℕ) ≤ b + q by omega)]
    simp [mul_assoc]
  · have e1 : (fun i : Fin q => prq (hs x (b + q) (Fin.natAdd b i))) = hs (fun k => prq (auxiliaryTransform b x k)) q := by
      funext i
      simp [hs, auxiliaryTransform, add_assoc]
    rw [e1, headProd_hs x _ (by omega)]
    simp [auxiliaryTransform, mul_assoc]
theorem zh_differential (hp : ∀ γ, pr (ιP γ) = ιM (prq γ)) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (w : ℕ → ΓP) (g : Pa) :
    zh ιP prq pr (q := q + 1) (dF ιM q z) w g =
      ∑ i ∈ range (q + 2), (-1 : Λ) ^ i * zh ιP prq pr z (face i w) g := by
  have e : ∀ w : ℕ → ΓP, pr ((ιP (w 0))⁻¹ * g) = (ιM (prq (w 0)))⁻¹ * pr g := fun w => by simp [hp]
  unfold zh
  rw [e, dF_homogeneous ιM q z (fun k => prq (w k))]
  refine sum_congr rfl fun i _ => ?_
  rw [e (face i w), face_map prq i w]
theorem cup_d_hs (hp : ∀ γ, pr (ιP γ) = ιM (prq γ)) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ) (x : ℕ → ΓP) (g : Pa) :
    dF ιP (b + q) (multilinearCupCochain ιP prq pr y φ z) (hs x (b + q + 1)) ((ιP (x 0))⁻¹ * g) =
      (-1) ^ b * multilinearCupCochain ιP prq pr y φ (q := q + 1) (dF ιM q z) (hs x (b + q + 1)) ((ιP (x 0))⁻¹ * g) := by
  let A : (ℕ → ΓP) → Λ := fun x => diffPhi φ (fun k => y ((ιP (x k))⁻¹ * g))
  let B : (ℕ → ΓP) → Λ := fun w => zh ιP prq pr z w g
  have h2 := cup_hs ιP prq pr y φ (q := q + 1) (dF ιM q z) x g
  have hA : ∑ i ∈ range (b + 2), (-1 : Λ) ^ i * A (face i x) = 0 := by
    have := diff_cocycle φ (fun k => y ((ιP (x k))⁻¹ * g))
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    have := face_map (fun t => y ((ιP t)⁻¹ * g)) i x
    simp only [A]
    rw [this]
  have hl : ∀ i, b + 1 ≤ i → A (face i x) = A x := fun i hi => by
    simp only [A, diffPhi]
    refine congrArg φ (funext fun j => ?_)
    have := j.2
    rw [face_lt _ (by omega), face_lt _ (by omega)]
  have h3 := aw A B b q x hA hl
  rw [dF_homogeneous]
  have h1 : ∀ i, multilinearCupCochain ιP prq pr y φ z (hs (face i x) (b + q)) ((ιP (face i x 0))⁻¹ * g) =
      A (face i x) * B (auxiliaryTransform b (face i x)) := fun i => cup_hs ιP prq pr y φ z (face i x) g
  simp_rw [h1]
  have e : b + q + 2 = b + q + 1 + 1 := rfl
  refine h3.trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (-1 : Λ) ^ b * t) h2.symm)
  simp only [zh_differential ιP ιM prq pr hp z (auxiliaryTransform b x) g, A, B]
theorem cup_d (hp : ∀ γ, pr (ιP γ) = ιM (prq γ)) {q : ℕ} (z : (Fin q → ΓM) → Ma → Λ)
    (γ : Fin (b + q + 1) → ΓP) (g : Pa) :
    dF ιP (b + q) (multilinearCupCochain ιP prq pr y φ z) γ g =
      (-1) ^ b * multilinearCupCochain ιP prq pr y φ (q := q + 1) (dF ιM q z) γ g := by
  have h := cup_d_hs ιP ιM prq pr y φ hp z (fun k => headProd γ k) g
  rw [hs_headProd] at h
  simpa only [headProd_zero, map_one, inv_one, one_mul] using h
end raw
section homology
variable {k G : Type} [CommRing k] [Group G]
theorem sc_pi_zero (T : ShortComplex (ModuleCat.{0} k)) (z : T.cycles) :
    T.homologyπ z = 0 ↔ ∃ y, T.f y = T.iCycles z := by
  have hi : Function.Injective T.iCycles := (ModuleCat.mono_iff_injective _).1 inferInstance
  constructor
  · intro h
    have h2 : T.moduleCatHomologyIso.hom.hom (T.homologyπ z) =
        (LinearMap.range T.moduleCatToCycles).mkQ (T.moduleCatCyclesIso.hom.hom z) :=
      congr(($(T.π_moduleCatCyclesIso_hom)).hom z)
    rw [h, map_zero] at h2
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h2.symm
    refine ⟨y, ?_⟩
    have h3 : T.moduleCatLeftHomologyData.i.hom (T.moduleCatCyclesIso.hom.hom z) = T.iCycles z :=
      congr(($(T.moduleCatCyclesIso_hom_i)).hom z)
    rw [← h3, ← hy]
    rfl
  · rintro ⟨y, hy⟩
    have e : z = T.toCycles y := hi (by rw [hy.symm]; exact congr(($(T.toCycles_i)).hom y).symm)
    rw [e]
    exact congr(($(T.toCycles_comp_homologyπ)).hom y)
theorem complex_pi_zero {ι : Type} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} k) c) (i j : ι)
    (hi : c.prev j = i) (z : K.cycles j) : K.homologyπ j z = 0 ↔ ∃ y : K.X i, K.d i j y = K.iCycles j z := by
  subst hi
  exact sc_pi_zero (K.sc j) z
theorem pi_surj (M : Rep k G) (n : ℕ) : Function.Surjective (π M n) := fun c =>
  groupCohomology_induction_on (C := fun c => ∃ z, π M n z = c) c fun z => ⟨z, rfl⟩
theorem pi_zero_iff (M : Rep k G) (n : ℕ) (z : cocycles M n) : π M n z = 0 ↔ IsCob M n (iCocycles M n z) := by
  cases n with
  | zero =>
    refine (complex_pi_zero (inhomogeneousCochains M) 0 0 (CochainComplex.prev_nat_zero) z).trans ?_
    have e : (inhomogeneousCochains M).d 0 0 = 0 := (inhomogeneousCochains M).shape _ _ (by simp)
    rw [e]
    constructor
    · rintro ⟨y, hy⟩
      exact hy.symm
    · intro h
      exact ⟨0, h.symm⟩
  | succ n =>
    refine (complex_pi_zero (inhomogeneousCochains M) n (n + 1) ((ComplexShape.up ℕ).prev_eq' rfl) z).trans ?_
    rw [inhomogeneousCochains.d_def]
    rfl
theorem d_cocycle (M : Rep k G) (n : ℕ) (z : cocycles M n) :
    (inhomogeneousCochains.d M n).hom (iCocycles M n z) = 0 := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains M) n (n + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this
end homology
end CupProductInjectivity₂
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShapiroFreeRep
variable {T Γ : Type} [CommRing T] [Group Γ]

def freeEquiv (Y : Type) [MulAction Γ Y] (hfree : ∀ (γ : Γ) (y : Y), γ • y = y → γ = 1) :
    Γ × MulAction.orbitRel.Quotient Γ Y ≃ Y :=
  Equiv.ofBijective (fun p => p.1⁻¹ • Quotient.out p.2) (by
    constructor
    · rintro ⟨h, q⟩ ⟨h', q'⟩ e
      simp only at e
      have hq : q = q' := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq q']
        apply Quotient.sound
        show Quotient.out q ∈ MulAction.orbit Γ (Quotient.out q')
        refine ⟨h * h'⁻¹, ?_⟩
        show (h * h'⁻¹) • Quotient.out q' = _
        rw [mul_smul, ← e, smul_inv_smul]
      subst hq
      have : (h' * h⁻¹) • Quotient.out q = Quotient.out q := by
        rw [mul_smul, e, smul_inv_smul]
      have h1 := hfree _ _ this
      have : h = h' := by
        have := mul_inv_eq_one.1 h1
        exact this.symm
      rw [this]
    · intro y
      have hy : Quotient.out (Quotient.mk (MulAction.orbitRel Γ Y) y) ∈ MulAction.orbit Γ y :=
        Quotient.mk_out (s := MulAction.orbitRel Γ Y) y
      obtain ⟨γ, hγ⟩ := hy
      refine ⟨(γ, Quotient.mk (MulAction.orbitRel Γ Y) y), ?_⟩
      show γ⁻¹ • _ = y
      rw [← hγ]
      show γ⁻¹ • (γ • y) = y
      simp)

variable (Y : Type) [MulAction Γ Y] (hfree : ∀ (γ : Γ) (y : Y), γ • y = y → γ = 1) (M : Rep T Γ)

abbrev botRep (Y : Type) [MulAction Γ Y] (M : Rep T Γ) : Rep T (⊥ : Subgroup Γ) :=
  Rep.trivial T _ (MulAction.orbitRel.Quotient Γ Y → M.V)

def coindLin : (Y → M.V) ≃ₗ[T] ((botRep Y M).ρ.coindV (⊥ : Subgroup Γ).subtype) where
  toFun F := ⟨fun h q => M.ρ h (F (h⁻¹ • Quotient.out q)), by
    rw [Representation.mem_coindV]
    rintro ⟨g, hg⟩ h
    have : g = 1 := Subgroup.mem_bot.1 hg
    subst this
    simp⟩
  map_add' F G := by
    apply Subtype.ext; funext h q; simp
  map_smul' c F := by
    apply Subtype.ext; funext h q; simp
  invFun φ y := M.ρ ((freeEquiv Y hfree).symm y).1⁻¹ (φ.1 ((freeEquiv Y hfree).symm y).1 ((freeEquiv Y hfree).symm y).2)
  left_inv F := by
    funext y
    have : ((freeEquiv Y hfree).symm y).1⁻¹ • Quotient.out ((freeEquiv Y hfree).symm y).2 = y :=
      (freeEquiv Y hfree).apply_symm_apply y
    simp [this, ← Module.End.mul_apply, ← map_mul]
  right_inv φ := by
    apply Subtype.ext; funext h q
    have : (freeEquiv Y hfree).symm (h⁻¹ • Quotient.out q) = (h, q) :=
      (freeEquiv Y hfree).symm_apply_apply (h, q)
    simp [this, ← Module.End.mul_apply, ← map_mul]

def coindRep : funRep Y M ≅ Rep.coind (⊥ : Subgroup Γ).subtype (botRep Y M) :=
  Rep.mkIso (.mk (coindLin Y hfree M) fun γ => LinearMap.ext fun F => by
    apply Subtype.ext; funext h q
    simp [coindLin, funRho, ← Module.End.mul_apply, ← map_mul]
    show _ = M.ρ (h * γ) (F ((h * γ)⁻¹ • Quotient.out q))
    simp [mul_inv_rev, mul_smul])

theorem free_acyclic {T Γ : Type} [CommRing T] [Group Γ] (Y : Type) [MulAction Γ Y]
    (hfree : ∀ (γ : Γ) (y : Y), γ • y = y → γ = 1) (M : Rep T Γ) (j : ℕ) :
    Subsingleton (groupCohomology (funRep Y M) (j + 1)) := by
  have h0 := isZero_groupCohomology_succ_of_subsingleton (botRep Y M) j
  have h1 := h0.of_iso (groupCohomology.coindIso (botRep Y M) (j + 1))
  have h2 := h1.of_iso ((groupCohomology.functor T Γ (j + 1)).mapIso (coindRep Y hfree M))
  exact ModuleCat.subsingleton_of_isZero h2

end ShapiroFreeRep
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShapiroFreeRep
variable {T Γ : Type} [CommRing T] [Group Γ]

def funMap (X : Type) [MulAction Γ X] {A B : Rep T Γ} (f : A ⟶ B) : funRep X A ⟶ funRep X B :=
  Rep.ofHom ⟨f.hom.toLinearMap.compLeft X, fun γ => LinearMap.ext fun F => by
    funext x
    exact Rep.hom_comm_apply f γ (F _)⟩

def evHom (X : Type) [MulAction Γ X] (x : X) (P : Subgroup Γ) (hP : ∀ γ, γ ∈ P ↔ γ • x = x)
    (M : Rep T Γ) : Rep.res P.subtype (funRep X M) ⟶ Rep.res P.subtype M :=
  Rep.ofHom ⟨LinearMap.proj x, fun p => LinearMap.ext fun F => by
    show M.ρ p (F ((p : Γ)⁻¹ • x)) = M.ρ p (F x)
    rw [(hP _).1 (inv_mem p.2)]⟩

theorem cochains_square {G H : Type} [Group G] [Group H] {A A' : Rep T H} {B B' : Rep T G} (f : G →* H)
    (a : A ⟶ A') (b : B ⟶ B') (φ : Rep.res f A ⟶ B) (ψ : Rep.res f A' ⟶ B')
    (h : (Rep.resFunctor f).map a ≫ ψ = φ ≫ b) :
    groupCohomology.cochainsMap (.id H) a ≫ groupCohomology.cochainsMap f ψ =
      groupCohomology.cochainsMap f φ ≫ groupCohomology.cochainsMap (.id G) b := by
  have h1 := groupCohomology.cochainsMap_comp (MonoidHom.id H) f a ψ
  have h2 := groupCohomology.cochainsMap_comp f (MonoidHom.id G) φ b
  rw [← h1, ← h2]
  exact groupCohomology.cochainsMap_congr (by ext; rfl) (congrArg (fun u => u.hom.toLinearMap) h)

theorem map_square {G H : Type} [Group G] [Group H] {A A' : Rep T H} {B B' : Rep T G} (f : G →* H)
    (a : A ⟶ A') (b : B ⟶ B') (φ : Rep.res f A ⟶ B) (ψ : Rep.res f A' ⟶ B')
    (h : (Rep.resFunctor f).map a ≫ ψ = φ ≫ b) (n : ℕ) :
    groupCohomology.map (.id H) a n ≫ groupCohomology.map f ψ n =
      groupCohomology.map f φ n ≫ groupCohomology.map (.id G) b n :=
  (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (fun u => HomologicalComplex.homologyMap u n) (cochains_square f a b φ ψ h)).trans
      (HomologicalComplex.homologyMap_comp _ _ n))

theorem delta_square {G H : Type} [Group G] [Group H] {S1 : ShortComplex (Rep T H)}
    {S2 : ShortComplex (Rep T G)} (h1 : S1.ShortExact) (h2 : S2.ShortExact) (f : G →* H)
    (a : Rep.res f S1.X₁ ⟶ S2.X₁) (b : Rep.res f S1.X₂ ⟶ S2.X₂) (c : Rep.res f S1.X₃ ⟶ S2.X₃)
    (hab : (Rep.resFunctor f).map S1.f ≫ b = a ≫ S2.f)
    (hbc : (Rep.resFunctor f).map S1.g ≫ c = b ≫ S2.g) (i j : ℕ) (hij : i + 1 = j) :
    groupCohomology.δ h1 i j hij ≫ groupCohomology.map f a j =
      groupCohomology.map f c i ≫ groupCohomology.δ h2 i j hij :=
  HomologicalComplex.HomologySequence.δ_naturality
    (ShortComplex.Hom.mk (groupCohomology.cochainsMap f a) (groupCohomology.cochainsMap f b)
        (groupCohomology.cochainsMap f c) (cochains_square f S1.f S2.f a b hab).symm
        (cochains_square f S1.g S2.g b c hbc).symm :
      S1.map (groupCohomology.cochainsFunctor T H) ⟶ S2.map (groupCohomology.cochainsFunctor T G))
    (groupCohomology.map_cochainsFunctor_shortExact h1)
    (groupCohomology.map_cochainsFunctor_shortExact h2) i j hij

def funShortComplex (X : Type) [MulAction Γ X] (S : ShortComplex (Rep T Γ)) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (funMap X S.f) (funMap X S.g) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro F
    funext x
    exact congrArg (fun u => u.hom (F x)) S.zero)

theorem funShortComplex_shortExact₂ (X : Type) [MulAction Γ X] {S : ShortComplex (Rep T Γ)} (hS : S.ShortExact) :
    (funShortComplex X S).ShortExact := by
  have hr : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
    (hS.exact.map (forget₂ (Rep T Γ) (ModuleCat T))).moduleCat_range_eq_ker
  have hm : Function.Injective S.f.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  have he : Function.Surjective S.g.hom := (Rep.epi_iff_surjective _).1 hS.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep T Γ) (ModuleCat T)),
      ShortComplex.moduleCat_exact_iff_range_eq_ker]
    show LinearMap.range (S.f.hom.toLinearMap.compLeft X) = LinearMap.ker (S.g.hom.toLinearMap.compLeft X)
    simp [LinearMap.range_compLeft, LinearMap.ker_compLeft, hr]
  · exact (Rep.mono_iff_injective _).2 (hm.comp_left (α := X))
  · exact (Rep.epi_iff_surjective _).2 (he.comp_left (α := X))

def constEmbeddingShortComplex (A : Rep T Γ) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (constHom Γ A) (Limits.cokernel.π _) (Limits.cokernel.condition _)

theorem constEmbeddingShortComplex_shortExact (A : Rep T Γ) : (constEmbeddingShortComplex A).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h => congrFun h (1 : Γ)
  epi_g := Limits.coequalizer.π_epi

def curryIso (X : Type) [MulAction Γ X] (A : Rep T Γ) :
    funRep (X × Γ) A ≅ funRep X (funRep Γ A) :=
  Rep.mkIso (.mk (LinearEquiv.curry T A.V X Γ) fun _ => LinearMap.ext fun _ => rfl)

theorem vanish_fun (X : Type) [MulAction Γ X] (A : Rep T Γ) (j : ℕ) :
    Subsingleton (groupCohomology (funRep X (funRep Γ A)) (j + 1)) := by
  have h := free_acyclic (X × Γ) (fun γ y hy => by
    have : γ * y.2 = y.2 := congrArg Prod.snd hy
    simpa using this) A j
  exact ModuleCat.subsingleton_of_isZero
    (((ModuleCat.isZero_iff_subsingleton).2 h).of_iso
      ((groupCohomology.functor T Γ (j + 1)).mapIso (curryIso X A)).symm)

def resIso (P : Subgroup Γ) (A : Rep T Γ) :
    Rep.res P.subtype (funRep Γ A) ≅ funRep Γ (Rep.res P.subtype A) :=
  Rep.mkIso (.mk (LinearEquiv.refl T _) fun _ => LinearMap.ext fun _ => rfl)

theorem vanish_res (P : Subgroup Γ) (A : Rep T Γ) (j : ℕ) :
    Subsingleton (groupCohomology (Rep.res P.subtype (funRep Γ A)) (j + 1)) := by
  have h := free_acyclic (Γ := P) Γ (fun γ y hy => by
    have : (γ : Γ) * y = y := hy
    exact Subtype.ext (by simpa using this)) (Rep.res P.subtype A) j
  exact ModuleCat.subsingleton_of_isZero
    (((ModuleCat.isZero_iff_subsingleton).2 h).of_iso
      ((groupCohomology.functor T P (j + 1)).mapIso (resIso P A)))

theorem five {B C A Z B' C' A' Z' : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup A]
    [AddCommGroup Z] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup A'] [AddCommGroup Z']
    [Module T B] [Module T C] [Module T A] [Module T Z] [Module T B'] [Module T C'] [Module T A']
    [Module T Z'] [Subsingleton Z] [Subsingleton Z']
    (p : B →ₗ[T] C) (d : C →ₗ[T] A) (q : A →ₗ[T] Z) (p' : B' →ₗ[T] C') (d' : C' →ₗ[T] A')
    (q' : A' →ₗ[T] Z') (φB : B →ₗ[T] B') (φC : C →ₗ[T] C') (φA : A →ₗ[T] A')
    (e1 : Function.Exact p d) (e2 : Function.Exact d q) (e1' : Function.Exact p' d')
    (e2' : Function.Exact d' q') (c1 : ∀ b, φC (p b) = p' (φB b)) (c2 : ∀ c, φA (d c) = d' (φC c))
    (sB : Function.Surjective φB) (bC : Function.Bijective φC) : Function.Bijective φA := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨c, rfl⟩ := (e2 a).1 (Subsingleton.elim _ _)
    have h1 : d' (φC c) = 0 := by rw [← c2, ha]
    obtain ⟨b', hb'⟩ := (e1' _).1 h1
    obtain ⟨b, rfl⟩ := sB b'
    have h2 : c = p b := bC.1 (by rw [c1, hb'])
    rw [h2]
    exact (e1 _).2 ⟨b, rfl⟩
  · intro a'
    obtain ⟨c', rfl⟩ := (e2' a').1 (Subsingleton.elim _ _)
    obtain ⟨c, rfl⟩ := bC.2 c'
    exact ⟨d c, c2 c⟩

theorem exact_three {S : ShortComplex (Rep T Γ)} (hS : S.ShortExact) (j : ℕ) :
    Function.Exact (groupCohomology.map (.id Γ) S.g j).hom (groupCohomology.δ hS j (j + 1) rfl).hom :=
  LinearMap.exact_iff.2 (groupCohomology.mapShortComplex₃_exact hS rfl).moduleCat_range_eq_ker.symm

theorem exact_one {S : ShortComplex (Rep T Γ)} (hS : S.ShortExact) (j : ℕ) :
    Function.Exact (groupCohomology.δ hS j (j + 1) rfl).hom (groupCohomology.map (.id Γ) S.f (j + 1)).hom :=
  LinearMap.exact_iff.2 (groupCohomology.mapShortComplex₁_exact hS rfl).moduleCat_range_eq_ker.symm

end ShapiroFreeRep
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShapiroFreeRep
variable {T Γ : Type} [CommRing T] [Group Γ]
variable (X : Type) [MulAction Γ X] (x : X) (P : Subgroup Γ) (hP : ∀ γ, γ ∈ P ↔ γ • x = x)

theorem inv_apply {M : Rep T Γ} {F : X → M.V} (hF : F ∈ (funRep X M).ρ.invariants) (γ : Γ) (y : X) :
    F (γ • y) = M.ρ γ (F y) := by
  have h : (funRho X M γ F) (γ • y) = F (γ • y) := congrFun (hF γ) _
  have h' : M.ρ γ (F (γ⁻¹ • γ • y)) = F (γ • y) := h
  rw [← h', inv_smul_smul]

theorem key_zero (M : Rep T Γ) (c : groupCohomology (funRep X M) 0) :
    (((groupCohomology.H0Iso (Rep.res P.subtype M)).hom
      (groupCohomology.map P.subtype (evHom X x P hP M) 0 c) :
        (Rep.res P.subtype M).ρ.invariants) : M.V) =
    (((groupCohomology.H0Iso (funRep X M)).hom c : (funRep X M).ρ.invariants) : X → M.V) x :=
  groupCohomology.map_H0Iso_hom_f_apply P.subtype (evHom X x P hP M) c

theorem bij_zero (htr : ∀ y : X, ∃ γ : Γ, γ • x = y) (M : Rep T Γ) :
    Function.Bijective (groupCohomology.map P.subtype (evHom X x P hP M) 0).hom := by
  have hα : ∀ u v, (groupCohomology.H0Iso (funRep X M)).hom u =
      (groupCohomology.H0Iso (funRep X M)).hom v → u = v := fun u v h => by
    simpa using congrArg (groupCohomology.H0Iso (funRep X M)).inv h
  have hβ : ∀ u v, (groupCohomology.H0Iso (Rep.res P.subtype M)).hom u =
      (groupCohomology.H0Iso (Rep.res P.subtype M)).hom v → u = v := fun u v h => by
    simpa using congrArg (groupCohomology.H0Iso (Rep.res P.subtype M)).inv h
  constructor
  · intro c c' h
    apply hα
    have h1 := key_zero X x P hP M c
    have h2 := key_zero X x P hP M c'
    have h3 : groupCohomology.map P.subtype (evHom X x P hP M) 0 c =
      groupCohomology.map P.subtype (evHom X x P hP M) 0 c' := h
    rw [h3, h2] at h1
    apply Subtype.ext
    funext y
    obtain ⟨γ, rfl⟩ := htr y
    rw [inv_apply X ((groupCohomology.H0Iso (funRep X M)).hom c).2,
      inv_apply X ((groupCohomology.H0Iso (funRep X M)).hom c').2, h1]
  · intro b
    set m := (groupCohomology.H0Iso (Rep.res P.subtype M)).hom b with hm
    have hmP : ∀ p : P, M.ρ p (m : M.V) = m := fun p => m.2 p
    choose s hs using htr
    have hwd : ∀ (γ γ' : Γ), γ • x = γ' • x → M.ρ γ (m : M.V) = M.ρ γ' m := by
      intro γ γ' h
      have hp : γ'⁻¹ * γ ∈ P := (hP _).2 (by rw [mul_smul, h, inv_smul_smul])
      have := hmP ⟨_, hp⟩
      have e : γ = γ' * (γ'⁻¹ * γ) := by group
      rw [e, map_mul, Module.End.mul_apply]
      exact congrArg (M.ρ γ') this
    let F : X → M.V := fun y => M.ρ (s y) m
    have hF : F ∈ (funRep X M).ρ.invariants := by
      intro γ
      funext y
      show M.ρ γ (M.ρ (s (γ⁻¹ • y)) m) = M.ρ (s y) m
      rw [← Module.End.mul_apply, ← map_mul]
      exact hwd _ _ (by rw [mul_smul, hs, hs, smul_inv_smul])
    refine ⟨(groupCohomology.H0Iso (funRep X M)).inv ⟨F, hF⟩, ?_⟩
    apply hβ
    apply Subtype.ext
    refine (key_zero X x P hP M _).trans ?_
    simp only [Iso.inv_hom_id_apply]
    show M.ρ (s x) m = m
    exact hwd _ 1 (by rw [hs, one_smul]) |>.trans (by simp)

theorem ev_nat {A B : Rep T Γ} (f : A ⟶ B) :
    (Rep.resFunctor P.subtype).map (funMap X f) ≫ evHom X x P hP B =
      evHom X x P hP A ≫ (Rep.resFunctor P.subtype).map f := rfl

theorem bij_all (htr : ∀ y : X, ∃ γ : Γ, γ • x = y) (j : ℕ) : ∀ M : Rep T Γ,
    Function.Bijective (groupCohomology.map P.subtype (evHom X x P hP M) j).hom := by
  induction j with
  | zero => exact bij_zero X x P hP htr
  | succ j ih =>
    intro M
    have hS := constEmbeddingShortComplex_shortExact M
    have hF := funShortComplex_shortExact₂ X hS
    have hR := (Rep.shortExact_res P.subtype).2 hS
    haveI z1 : Subsingleton (groupCohomology (funShortComplex X (constEmbeddingShortComplex M)).X₂ (j + 1)) := vanish_fun X M j
    haveI z2 : Subsingleton (groupCohomology ((constEmbeddingShortComplex M).map (Rep.resFunctor P.subtype)).X₂ (j + 1)) :=
      vanish_res P M j
    have hd := delta_square hF hR P.subtype (evHom X x P hP _) (evHom X x P hP _) (evHom X x P hP _)
      (ev_nat X x P hP _) (ev_nat X x P hP _) j (j + 1) rfl
    have hm := map_square P.subtype (funMap X (constEmbeddingShortComplex M).g) ((Rep.resFunctor P.subtype).map (constEmbeddingShortComplex M).g)
      (evHom X x P hP _) (evHom X x P hP _) (ev_nat X x P hP _) j
    exact five (T := T) _ _ _ _ _ _ (groupCohomology.map P.subtype (evHom X x P hP _) j).hom
      (groupCohomology.map P.subtype (evHom X x P hP _) j).hom
      (groupCohomology.map P.subtype (evHom X x P hP M) (j + 1)).hom
      (exact_three hF j) (exact_one hF j) (exact_three hR j) (exact_one hR j)
      (fun b => congrArg (fun u => u.hom b) hm) (fun c => congrArg (fun u => u.hom c) hd)
      (ih _).2 (ih _)

theorem clause (M : Rep T Γ) (j : ℕ) :
    groupCohomology.map (.id Γ) (constHom X M) j ≫ groupCohomology.map P.subtype (evHom X x P hP M) j =
      groupCohomology.map P.subtype (𝟙 _) j := by
  have := map_square P.subtype (constHom X M) (𝟙 (Rep.res P.subtype M)) (𝟙 _) (evHom X x P hP M) rfl j
  rw [this, groupCohomology.map_id, Category.comp_id]

end ShapiroFreeRep
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
variable {Γ 𝒢 T : Type} [Group Γ] [Group 𝒢] [CommRing T] {ι : Γ →* 𝒢} {K : Subgroup 𝒢} {n : ℕ} (X : Geom ι K n)
def Geom.bdry (M : Rep T Γ) : funRep (X.Lin ⊕ X.Pln) M ⟶ funRep X.Flag M := Rep.ofHom
  ⟨{ toFun := fun f p => f (.inl p.1.1) - f (.inr p.1.2)
     map_add' := fun f g => funext fun p => by simp only [Pi.add_apply]; abel
     map_smul' := fun c f => funext fun p => by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub] },
   fun γ => LinearMap.ext fun f => funext fun p => (map_sub (M.ρ γ) _ _).symm⟩
def Geom.stein (M : Rep T Γ) : Rep T Γ :=
  Rep.of ((funRho X.Flag M).quotient (LinearMap.range (X.bdry M).hom.toLinearMap) fun γ => by
    rintro _ ⟨f, rfl⟩
    exact ⟨(funRho (X.Lin ⊕ X.Pln) M) γ f, LinearMap.congr_fun ((X.bdry M).hom.isIntertwining' γ) f⟩)
def Geom.Conn : Prop := Nonempty X.Lin ∧ ∀ f : X.Lin ⊕ X.Pln → Prop,
  (∀ ℓ W, X.inc ℓ W → (f (.inl ℓ) ↔ f (.inr W))) → ∀ x y, f x → f y
def TopSt : Prop := ∀ (Γ 𝒢 : Type) [Group Γ] [Group 𝒢] (ι : Γ →* 𝒢) (K : Subgroup 𝒢) (n : ℕ) (X : Geom ι K n)
  (Λ : Type) [Field Λ] [Finite Λ] (j : ℕ), X.Conn → Finite (groupCohomology (X.stein (coef (Level.triv Λ K).scalarHeckeAction Λ ι)) j)
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace StratumEmbeddingCup
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
variable {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

theorem transl_post (f : N →ₗ[S] N') (t : MonoidAlgebra S 𝒢) (h : 𝒢 → N) (g : 𝒢) :
    f (transl N t h g) = transl N' t (fun x => f (h x)) g := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single x c => simp [transl_single]

def fnMap (a : L.Act T) (f : N →ₗ[S] N') : Fn a N →ₗ[T] Fn a N' where
  toFun x := ⟨fun g => f (x.val g), fun k g => by
    show f (x.val (g * k)) = (L.χ k).val • f (x.val g)
    rw [show x.val (g * k) = (L.χ k).val • x.val g from x.2 k g, map_smul]⟩
  map_add' x y := Fn.ext fun g => map_add f _ _
  map_smul' t x := Fn.ext fun g => transl_post f _ _ _

theorem fnMap_val (a : L.Act T) (f : N →ₗ[S] N') (x : Fn a N) (g : 𝒢) : (fnMap a f x).val g = f (x.val g) := rfl

def fnHom (a : L.Act T) (f : N →ₗ[S] N') (ι : Γ →* 𝒢) : coef a N ι ⟶ coef a N' ι :=
  Rep.ofHom ⟨fnMap a f, fun _ => rfl⟩

theorem fnHom_val (a : L.Act T) (f : N →ₗ[S] N') (ι : Γ →* 𝒢) (x : Fn a N) (g : 𝒢) :
    Fn.val (a := a) (N := N') ((fnHom a f ι).hom x) g = f (x.val g) := rfl

def evalAt (a : L.Act T) (N : Type) [AddCommGroup N] [Module S N] (g : 𝒢) : Fn a N →+ N where
  toFun x := x.val g
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sign_val (a : L.Act T) (m : ℕ) (x : Fn a N) (g : 𝒢) :
    ((-1 : T) ^ m • x).val g = (-1 : S) ^ m • x.val g := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · rw [h.neg_one_pow, h.neg_one_pow, neg_smul, neg_smul, one_smul, one_smul]
    rfl

section lift
variable {Λ : Type} [CommRing Λ] [Algebra S Λ]

theorem lift_char {K : Subgroup 𝒢} (R : Subring S) (θ : K →* Rˣ) (c : 𝒢 → Λ)
    (hc : ∀ (k : K) g, c (g * k) = algebraMap S Λ ((θ k : R) : S) * c g)
    (onto : ∀ c : Λ, ∃ s ∈ R, algebraMap S Λ s = c) :
    ∃ F : 𝒢 → R, (∀ (k : K) g, F (g * k) = (θ k : R) * F g) ∧ ∀ g, algebraMap S Λ (F g : S) = c g := by
  choose s hs hs' using onto
  let rp : 𝒢 → 𝒢 := fun g => Quotient.out (QuotientGroup.mk g : 𝒢 ⧸ K)
  have hrp : ∀ g, (rp g)⁻¹ * g ∈ K := fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hrk : ∀ g (k : K), rp (g * k) = rp g := fun g k => by
    show Quotient.out _ = Quotient.out _
    congr 1
    exact QuotientGroup.mk_mul_of_mem g k.2
  let κ : 𝒢 → K := fun g => ⟨(rp g)⁻¹ * g, hrp g⟩
  have hκ : ∀ g (k : K), κ (g * k) = κ g * k := fun g k => Subtype.ext (by
    simp [κ, hrk, mul_assoc])
  have hg : ∀ g, g = rp g * (κ g : 𝒢) := fun g => by simp [κ]
  refine ⟨fun g => (θ (κ g) : R) * ⟨s (c (rp g)), hs _⟩, fun k g => ?_, fun g => ?_⟩
  · simp only [hκ, hrk, map_mul, Units.val_mul]
    ring
  · conv_rhs => rw [hg g, hc]
    simp [hs']

end lift
section bock
variable {Λ : Type} [CommRing Λ] [Algebra S Λ] {n : ℕ} [NeZero n] (Z : BocksteinRingData (Λ := Λ) L n) (a : L.Act T)

theorem pow_val_add (u : Sˣ) (hu : u ^ n = 1) (x y : ZMod n) :
    (u : S) ^ (x + y).val = (u : S) ^ x.val * (u : S) ^ y.val := by
  have h : (u : S) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ h).symm

theorem val_char (x : Fn a Λ) (k : L.K) (g : 𝒢) :
    x.val (g * k) = algebraMap S Λ ((Z.χ₀ k : Z.S₀) : S) * x.val g := by
  have h : x.val (g * k) = (L.χ k).val • x.val g := x.2 k g
  rw [h, Algebra.smul_def, Z.fac, map_mul, map_pow, Z.red, one_pow, mul_one]

def characterLift (x : Fn a Λ) : 𝒢 → Z.S₀ := Classical.choose (lift_char Z.S₀ Z.χ₀ x.val (val_char Z a x) Z.onto)

theorem characterLift_mul (x : Fn a Λ) (k : L.K) (g : 𝒢) :
    characterLift Z a x (g * k) = (Z.χ₀ k : Z.S₀) * characterLift Z a x g :=
  (Classical.choose_spec (lift_char Z.S₀ Z.χ₀ x.val (val_char Z a x) Z.onto)).1 k g

theorem algebraMap_characterLift (x : Fn a Λ) (g : 𝒢) : algebraMap S Λ (characterLift Z a x g : S) = x.val g :=
  (Classical.choose_spec (lift_char Z.S₀ Z.χ₀ x.val (val_char Z a x) Z.onto)).2 g

def twistedCharacterLift (x : Fn a Λ) : Fn a S := ⟨fun g => (Z.u : S) ^ (Z.ell g).val * (characterLift Z a x g : S), fun k g => by
  show (Z.u : S) ^ (Z.ell (g * k)).val * (characterLift Z a x (g * k) : S) =
    (L.χ k).val • ((Z.u : S) ^ (Z.ell g).val * (characterLift Z a x g : S))
  rw [Z.ellK, pow_val_add _ Z.pow, characterLift_mul, smul_eq_mul, Z.fac, Subring.coe_mul]
  ring⟩

theorem twistedCharacterLift_val (x : Fn a Λ) (g : 𝒢) :
    (twistedCharacterLift Z a x).val g = (Z.u : S) ^ (Z.ell g).val * (characterLift Z a x g : S) := rfl

theorem algebraMap_twistedCharacterLift (x : Fn a Λ) (g : 𝒢) : algebraMap S Λ ((twistedCharacterLift Z a x).val g) = x.val g := by
  rw [twistedCharacterLift_val, map_mul, map_pow, Z.red, one_pow, one_mul, algebraMap_characterLift]

def fnKer (w : Fn a S) (hw : ∀ g, algebraMap S Λ (w.val g) = 0) : Fn a (RingHom.ker (algebraMap S Λ)) :=
  ⟨fun g => ⟨w.val g, hw g⟩, fun k g => Subtype.ext (w.2 k g)⟩

variable (Λ) in
abbrev fnSeq (a : L.Act T) (ι : Γ →* 𝒢) : ShortComplex (Rep T Γ) :=
  ShortComplex.mk (fnHom a (RingHom.ker (algebraMap S Λ)).subtype ι) (fnHom a (Algebra.linearMap S Λ) ι) (by
    ext x
    exact Fn.ext (a := a) (N := Λ) fun g => (Fn.val (a := a) (N := RingHom.ker (algebraMap S Λ)) x g).2)

include Z in
theorem sc_shortExact (ι : Γ →* 𝒢) : (fnSeq Λ a ι).ShortExact where
  exact := (forget₂ (Rep T Γ) (ModuleCat T)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
      ⟨fnKer a x fun g => congrArg (fun w : Fn a Λ => w.val g) hx, Fn.ext (a := a) (N := S) fun g => rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 fun x y h => Fn.ext (a := a) fun g => Subtype.ext
    (congrArg (fun w : Fn a S => w.val g) h)
  epi_g := (Rep.epi_iff_surjective _).2 fun x => ⟨twistedCharacterLift Z a x, Fn.ext (a := a) (N := Λ) (algebraMap_twistedCharacterLift Z a x)⟩

end bock
end StratumEmbeddingCup
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def DiesAdicLift : Prop := ∀ (O T Γ : Type) [CommRing O] [IsNoetherianRing O] [CommRing T] [Algebra O T] [Group Γ] (ϖ : O)
  (M M' : Rep T Γ) (i : M ⟶ M) (p : M ⟶ M') (h : i ≫ p = 0),
  IsAdicComplete (Ideal.span {ϖ}) O → IsAdicComplete (Ideal.span {algebraMap O T ϖ}) M.V →
  (∀ x, i.hom x = algebraMap O T ϖ • x) →
  (ShortComplex.mk i p h).ShortExact → ∀ j,
  (Module.Finite O (RestrictScalars O T (groupCohomology M' j)) →
    Module.Finite O (RestrictScalars O T (groupCohomology M j))) ∧
  ∀ 𝔪 : Ideal T, 𝔪.IsPrime → algebraMap O T ϖ ∈ 𝔪 → Module.Finite O (RestrictScalars O T (groupCohomology M' j)) →
    LocalisationVanishes 𝔪 (groupCohomology M' j) → LocalisationVanishes 𝔪 (groupCohomology M j)
def CharacterDevissage : Prop := ∀ (S T Γ 𝒢 : Type) [CommRing S] [IsLocalRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  (ι : Γ →* 𝒢) (L : Level S 𝒢) (a : L.Act T) (a₀ : (Level.triv S L.K).Act T) (N : Type) [AddCommGroup N] [Module S N]
  (𝔪 : Ideal T) (j : ℕ), 𝔪.IsPrime → IsArtinian S N → IsNoetherian S N → (∀ k, (L.χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S) →
  (∀ t, a.op t = a₀.op t) →
  (∀ i ≤ j, LocalisationVanishes 𝔪 (coh a₀ (IsLocalRing.ResidueField S) ι i)) → LocalisationVanishes 𝔪 (coh a N ι j)
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem funRep_acyclic {T Γ : Type} [CommRing T] [Group Γ] (Y : Type) [MulAction Γ Y]
    (hfree : ∀ (γ : Γ) (y : Y), γ • y = y → γ = 1) (M : Rep T Γ) (j : ℕ) :
    Subsingleton (groupCohomology (funRep Y M) (j + 1)) :=
  ShapiroFreeRep.free_acyclic Y hfree M j

theorem shapiroLemma_holds : ShapiroLemma₃ := by
  intro T Γ _ _ X _ x P M htr hP j
  refine ⟨LinearEquiv.ofBijective _ (ShapiroFreeRep.bij_all X x P hP htr j M), fun c => ?_⟩
  exact congrArg (fun u => u.hom c) (ShapiroFreeRep.clause X x P hP M j)

end ArithmeticGroupCohomology
end
end
section
open CategoryTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def restrictTo {Γ : Type} [Group Γ] (N : Subgroup Γ) (φ : Γ →* Γ) (hφ : ∀ x ∈ N, φ x ∈ N) : N →* N :=
  (φ.comp N.subtype).codRestrict N fun x => hφ x x.2
def resPair {T Γ : Type} [CommRing T] [Group Γ] (N : Subgroup Γ) (M : Rep T Γ) (φ : Γ →* Γ)
    (hφ : ∀ x ∈ N, φ x ∈ N) (f : Rep.res φ M ⟶ M) :
    Rep.res (restrictTo N φ hφ) (Rep.res N.subtype M) ⟶ Rep.res N.subtype M :=
  Rep.ofHom ⟨f.hom.toLinearMap, fun x => f.hom.isIntertwining' (x : Γ)⟩
def HochschildSerreNatural : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (φ : Γ →* Γ)
  (hφ : ∀ x ∈ N, φ x ∈ N) (f : Rep.res φ M ⟶ M),
  ∃ (B : ℕ → Rep T (Γ ⧸ N)) (e : ∀ b, (B b).V ≃ₗ[T] groupCohomology (Rep.res N.subtype M) b)
    (fB : ∀ b, Rep.res (QuotientGroup.map N N φ hφ) (B b) ⟶ B b),
    (∀ b, IsConjugationCohomology N M b (B b) (e b)) ∧
    (∀ b x, e b ((fB b).hom x) = (groupCohomology.map (restrictTo N φ hφ) (resPair N M φ hφ f) b).hom (e b x)) ∧
    ∀ (n : ℕ) (p : Polynomial T), (∀ b ≤ n, ∀ x,
        Polynomial.aeval (groupCohomology.map (QuotientGroup.map N N φ hφ) (fB b) (n - b)).hom p x = 0) →
      ∀ x, ((Polynomial.aeval (groupCohomology.map φ f n).hom p) ^ (n + 1)) x = 0
def MultiFix : Prop := ∀ (k A V : Type) [CommRing k] [Group A] [AddCommGroup V] [Module k V] (r l : ℕ)
  (_ : A ≃* Multiplicative (Fin r → ℤ)) (φ : A →* A), (∀ a, ∃ c, φ a = a * c ^ l) → (∀ v : V, l • v = 0) → ∀ b x,
  (groupCohomology.map φ (Rep.ofHom (⟨LinearMap.id, fun _ => rfl⟩ :
    (Rep.res φ (Rep.trivial k A V)).ρ.IntertwiningMap (Rep.trivial k A V).ρ)) b).hom x = x
section lat
def klingenParabolic (F : Type) [Field F] : Subgroup (GL (Fin 4) F) where
  carrier := {g | ∀ i, i ≠ 0 → g.val i 0 = 0 ∧ (g⁻¹).val i 0 = 0}
  one_mem' i hi := by simp [hi]
  mul_mem' {a b} ha hb i hi := by
    have key : ∀ x y : GL (Fin 4) F, (∀ j, j ≠ 0 → x.val j 0 = 0) → (∀ j, j ≠ 0 → y.val j 0 = 0) →
        (x.val * y.val) i 0 = 0 := fun x y hx hy => by
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · rw [hx i hi, zero_mul]
      · intro j _ hj; rw [hy j hj, mul_zero]
      · simp
    refine ⟨key a b (fun j hj => (ha j hj).1) (fun j hj => (hb j hj).1), ?_⟩
    rw [_root_.mul_inv_rev]
    exact key b⁻¹ a⁻¹ (fun j hj => (hb j hj).2) (fun j hj => (ha j hj).2)
  inv_mem' {a} ha i hi := ⟨(ha i hi).2, by simpa using (ha i hi).1⟩
end lat
def integralGLFour (O F : Type) [CommRing O] [Field F] [Algebra O F] : Subgroup (GL (Fin 4) F) :=
  (Matrix.GeneralLinearGroup.map (algebraMap O F)).range
def diagPrefix {F : Type} [Field F] (x : Fˣ) (i : ℕ) : GL (Fin 4) F :=
  ⟨Matrix.diagonal fun j : Fin 4 => ((if (j : ℕ) < i then x else 1 : Fˣ) : F),
    Matrix.diagonal fun j : Fin 4 => (((if (j : ℕ) < i then x else 1 : Fˣ)⁻¹ : Fˣ) : F),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr; ext j; simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr; ext j; simp⟩
def heckeI {F A : Type} [Field F] [AddCommGroup A] (K : Subgroup (GL (Fin 4) F)) (x : Fˣ) (i : ℕ)
    (f : GL (Fin 4) F ⧸ K → A) (y : GL (Fin 4) F ⧸ K) : A :=
  ∑ᶠ z ∈ MulAction.orbit K (QuotientGroup.mk (diagPrefix x i) : GL (Fin 4) F ⧸ K),
    f (QuotientGroup.mk (Quotient.out y * Quotient.out z))
def LocalLatticeIdentityGLFour₂ : Prop := ∀ (F O : Type) [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F] (ϖ : Fˣ) (q : ℕ), (∃ u : O, Irreducible u ∧ algebraMap O F u = ϖ) →
  Nat.card (O ⧸ IsLocalRing.maximalIdeal O) = q → 0 < q →
  ∃ (v : GL (Fin 4) F ⧸ integralGLFour O F → GL (Fin 4) F ⧸ integralGLFour O F) (β : GL (Fin 4) F ⧸ integralGLFour O F → (GL (Fin 4) F ⧸ integralGLFour O F) →₀ ℤ),
    v (QuotientGroup.mk 1) = QuotientGroup.mk (diagPrefix ϖ 1)⁻¹ ∧
    (∀ p ∈ klingenParabolic F, ∀ x, v (p • x) = p • v x) ∧ (∀ p ∈ klingenParabolic F, ∀ x y, β (p • x) (p • y) = β x y) ∧
    ∀ (A : Type) [AddCommGroup A] (f : GL (Fin 4) F ⧸ integralGLFour O F → A) (x : GL (Fin 4) F ⧸ integralGLFour O F),
      ((β (v x)).sum fun z c => c • f z) = (β x).sum (fun z c => c • f (v z)) ∧
      ∑ i ∈ Finset.range 5, ((-1 : ℤ) ^ i * (q : ℤ) ^ (i * (i - 1) / 2)) • heckeI (integralGLFour O F) ϖ i (f ∘ v) x =
        (β x).sum (fun z c => c • f (v z)) - (q : ℤ) ^ 3 • (β x).sum (fun z c => c • f z)
end ArithmeticGroupCohomology
end
end
