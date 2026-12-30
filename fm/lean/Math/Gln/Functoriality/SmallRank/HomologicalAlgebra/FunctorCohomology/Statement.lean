import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.EdgeMap
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
section

open CategoryTheory Function
universe u
namespace PerfectRingCohomology
noncomputable section
structure FunctorialCoproduct {C : Type 1} [Category.{0} C] (D : C) where
  L : C ⥤ C
  inl : 𝟭 C ⟶ L
  inr : (Functor.const C).obj D ⟶ L
  univ : ∀ c c' : C, Bijective (β := (c ⟶ c') × (D ⟶ c'))
    fun k : L.obj c ⟶ c' => (inl.app c ≫ k, inr.app c ≫ k)
def kv {p d : ℕ} [Fact p.Prime] {N : Type*} [AddCommGroup N] :
    ∀ (q : ℕ) (_ : Finset (Fin d)) (_ : (Fin (q + 1) → Fin d → ℤ_[p]) → N), N
  | 0, S, φ => if S = ∅ then φ 0 else 0
  | q + 1, S, φ => ∑ j ∈ S, sgn j S •
      kv q (S.erase j) fun y => φ (Fin.cons 0 fun i => Pi.single j 1 + y i)
def Cx.tensor {R : Type} [CommRing R] (K : Cx.{u} R) (S : Type) [CommRing S] [Algebra R S] (M : Type)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] : Cx.{u} S where
  X n := TensorProduct R M (K.X n)
  d n := TensorProduct.AlgebraTensorModule.lTensor S M (K.d n)
  dd n x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m x => simp [K.dd]
    | add x y a b => simp only [map_add, a, b, add_zero]
namespace T
def Slice : Prop := ∀ (C : Type 1) [Category.{0} C] (hX : C ⥤ Type) (k' : hX.Elements ⥤ Type)
  (k : C ⥤ Type) (η : k' ⟶ CategoryOfElements.π hX ⋙ k), IsTot η →
  ∀ (R : Type) [CommRing R] (F : C ⥤ ModuleCat.{0} R) (q : ℕ), Bijective fun x : FunctorExtGroup (FreeAbelianFunctor.obj k) F q =>
    FunctorExtGroup.pb (P := CategoryOfElements.π hX ⋙ FreeAbelianFunctor.obj k) (FreeAbelianFunctor.map η) (FunctorExtGroup.res (CategoryOfElements.π hX) x)
def Adj : Prop := ∀ (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (Λ : C ⥤ C') (π : C' ⥤ C)
  (adj : Λ ⊣ π) (P : Fab C) (R : Type) [CommRing R] (F : C' ⥤ ModuleCat.{0} R) (q : ℕ),
  Bijective fun x : FunctorExtGroup (π ⋙ P) F q =>
    FunctorExtGroup.pb (P' := P) (P := Λ ⋙ π ⋙ P) (Functor.whiskerRight adj.unit P) (FunctorExtGroup.res Λ x)
def Eqv : Prop := ∀ (C C' : Type 1) [Category.{0} C] [Category.{0} C'] (G : C' ⥤ C) [G.IsEquivalence]
  (P : Fab C) (R : Type) [CommRing R] (F : C ⥤ ModuleCat.{0} R) (q : ℕ),
  Bijective (FunctorExtGroup.res G (P := P) (F := F) (q := q))
def ResComp : Prop := ∀ (C C' C'' : Type 1) [Category.{0} C] [Category.{0} C'] [Category.{0} C'']
  (G : C' ⥤ C) (G' : C'' ⥤ C') (P : Fab C) (R : Type) [CommRing R] (F : C ⥤ ModuleCat.{0} R) (q : ℕ)
  (x : FunctorExtGroup P F q), FunctorExtGroup.res (G' ⋙ G) x = FunctorExtGroup.res G' (FunctorExtGroup.res G x) ∧ FunctorExtGroup.res (𝟭 C) x = x
def CoproductAcyclic : Prop := ∀ (C : Type 1) [Category.{0} C] (D : C) (k : FunctorialCoproduct D) (R : Type) [CommRing R]
  (F : C ⥤ ModuleCat.{0} R), (∀ q (x : FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) (k.L ⋙ F) (q + 1)), x = 0) ∧
  ∃ j : F.obj D ≃ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj (ptF C)) (k.L ⋙ F) 0, ∀ b c,
    FunctorExtGroup.ev (h := ptF C ⋙ uliftFunctor.{1}) c ⟨⟨⟩⟩ (j b) = F.map (k.inr.app c) b
def CohomologyFlatBaseChange : Prop := ∀ (R : Type) [CommRing R] (K : Cx.{u} R) (S : Type) [CommRing S] [Algebra R S]
  (M : Type) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Flat R M] (n : ℕ),
  ∃ e : TensorProduct R M (K.H n) ≃ₗ[S] (K.tensor S M).H n, ∀ (m : M) (z : K.Z n)
    (h : m ⊗ₜ[R] z.1 ∈ (K.tensor S M).Z n), e (m ⊗ₜ K.cl n z) = (K.tensor S M).cl n ⟨_, h⟩
def HomogeneousEqInhomogeneousCochains : Prop := ∀ (R : Type) [CommRing R] (p d : ℕ) [Fact p.Prime]
  (N : Sm.{u} R (Fin d → ℤ_[p])) (a : ℕ),
  ∃ e : N.HomogeneousLocallyConstantCochains a ≃ₗ[R] LocallyConstant (Fin a → Fin d → ℤ_[p]) N.N, ∀ φ y, e φ y = φ.1 (Fin.cons 0 y)
def KosCont : Prop := ∀ (R : Type) [CommRing R] (p d : ℕ) [Fact p.Prime]
  (N : Sm.{u} R (Fin d → ℤ_[p])), ∃ κ : Cx.Hom (RingHom.id R) N.cont N.kos,
    (∀ q φ S, (κ.f q φ).1 S = kv q S φ.1) ∧
    ((∃ n : ℕ, ∀ x : N.N, p ^ n • x = 0) → ∀ q, Bijective (κ.H q))
def KosKill : Prop := ∀ (R : Type) [CommRing R] (d : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
  (D u : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)), (∀ i j, Commute (u i) (D j)) →
  ∀ (E : N →ₗ[R] N), E = ∑ j, D j * u j → ∀ e n x, (kosMap h h E e).H n x = 0
def KosReg : Prop := ∀ (R : Type) [CommRing R] (d : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
  (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)) (c : R),
  (∀ k x, (∀ i < k, D i x = 0) → ∃ y, (∀ i < k, D i y = 0) ∧ D k y = c • x) →
  ∀ n, Kill (c ^ d) ((kos D h).H (n + 1))
def KosUnit : Prop := ∀ (R : Type) [CommRing R] (d : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
  (D v w : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)) (hv : ∀ i j, Commute (v i) (v j))
  (h' : ∀ i j, Commute (v i * D i) (v j * D j)) (c : R), (∀ i j, Commute (w i) (w j)) →
  (∀ i j, Commute (v i) (D j) ∧ Commute (w i) (D j) ∧ Commute (v i) (w j)) →
  (∀ j x, v j (w j x) = c • x) →
  ∃ κ : Cx.Hom (RingHom.id R) (kos D h) (kos (fun j => v j * D j) h'),
    (∀ n φ S, (κ.f n φ).1 S = S.noncommProd v (fun i _ j _ _ => hv i j) (φ.1 S)) ∧
    ∀ n, IsoUp (c ^ d) (κ.H n)
def KosEnds : Prop := ∀ (R : Type) [CommRing R] (d : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
  (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)),
  (∀ n, d < n → Subsingleton ((kos D h).H n)) ∧
  (∃ e : (kos D h).H 0 ≃ₗ[R] (⨅ j, LinearMap.ker (D j) : Submodule R N),
    ∀ z, (e ((kos D h).cl 0 z)).1 = z.1.1 ∅) ∧
  ∃ e : (kos D h).H d ≃ₗ[R] N ⧸ (⨆ j, LinearMap.range (D j) : Submodule R N),
    ∀ z, e ((kos D h).cl d z) = Submodule.Quotient.mk (z.1.1 Finset.univ)
def CechUnorderedEqOrdered : Prop := ∀ (R : Type) [CommRing R] (ι : Type) [LinearOrder ι]
  (G : Finset ι ⥤ ModuleCat.{u} R) (n : ℕ), Bijective ((cechOrderedProjection G).H n)
end T
end
end PerfectRingCohomology
end
section

open Function PadicHodge
universe u u'
namespace PerfectRingCohomology
noncomputable section
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {σ : R →+* R'}
section
variable {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃] {a b : R} {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}
theorem IsoUp.mono (h : IsoUp a f) (e : a ∣ b) : IsoUp b f := IsoUpS.mono h e
theorem IsoUp.of_bij (h : Bijective f) (a : R) : IsoUp a f :=
  IsoUpS.mono ((isoUpS_one f).2 h) (one_dvd a)
theorem IsoUp.comp (hf : IsoUp a f) (hg : IsoUp b g) : IsoUp (a * b) (g ∘ₗ f) := by
  refine ⟨fun y e => ?_, fun z => ?_⟩
  · rw [mul_smul]; exact hf.1 _ (by rw [map_smul]; exact hg.1 _ e)
  · obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by rw [LinearMap.comp_apply, hx, map_smul, hy, mul_smul]⟩
theorem IsoUp.of_comp_left (hg : IsoUp b g) (h : IsoUp a (g ∘ₗ f)) : IsoUp (a * b) f := by
  refine ⟨fun y e => ?_, fun z => ?_⟩
  · rw [mul_comm, mul_smul, h.1 y (by rw [LinearMap.comp_apply, e, map_zero]), smul_zero]
  · obtain ⟨x, hx⟩ := h.2 (g z)
    have := hg.1 (f x - a • z) (by rw [map_sub, map_smul, ← hx]; exact sub_self _)
    exact ⟨b • x, by rw [map_smul, mul_comm, mul_smul, ← sub_eq_zero, ← smul_sub, this]⟩
theorem IsoUp.of_comp_right (hf : IsoUp b f) (h : IsoUp a (g ∘ₗ f)) : IsoUp (a * b) g := by
  refine ⟨fun y e => ?_, fun z => ?_⟩
  · obtain ⟨x, hx⟩ := hf.2 y
    rw [mul_smul, ← hx, ← map_smul, h.1 x (by rw [LinearMap.comp_apply, hx, map_smul, e, smul_zero]),
      map_zero]
  · obtain ⟨x, hx⟩ := h.2 z
    exact ⟨b • f x, by rw [map_smul, mul_comm, mul_smul]; exact congrArg _ hx⟩
theorem IsoUp.kill_left (h : IsoUp a f) (k : Kill b N₂) : Kill (a * b) N₁ := fun x => by
  rw [mul_smul]; exact h.1 _ (by rw [map_smul, k])
theorem IsoUp.kill_right (h : IsoUp a f) (k : Kill b N₁) : Kill (a * b) N₂ := fun z => by
  obtain ⟨x, hx⟩ := h.2 z
  rw [mul_comm, mul_smul, ← hx, ← map_smul, k, map_zero]
theorem Kill.ext (e : Exact f g) (h₁ : Kill a N₁) (h₃ : Kill b N₃) : Kill (a * b) N₂ := fun y => by
  obtain ⟨x, hx⟩ := (e (b • y)).1 (by rw [map_smul, h₃])
  rw [mul_smul, ← hx, ← map_smul, h₁, map_zero]
end
section Five
variable {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  {A' B' C' D' : Type*} [AddCommGroup A'] [Module R' A'] [AddCommGroup B'] [Module R' B']
  [AddCommGroup C'] [Module R' C'] [AddCommGroup D'] [Module R' D']
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {h : C →ₗ[R] D} {f' : A' →ₗ[R'] B'} {g' : B' →ₗ[R'] C'}
  {h' : C' →ₗ[R'] D'} {α : A →ₛₗ[σ] A'} {β : B →ₛₗ[σ] B'} {γ : C →ₛₗ[σ] C'} {δ : D →ₛₗ[σ] D'}
  {a b c d : R}
theorem four_inj (e₁ : Exact f g) (e₂ : Exact g h) (e₁' : Exact f' g')
    (s₁ : ∀ x, β (f x) = f' (α x)) (s₂ : ∀ x, γ (g x) = g' (β x)) (s₃ : ∀ x, δ (h x) = h' (γ x))
    (ha : SurjUp a α) (hb : InjUp b β) (hd : InjUp d δ) : InjUp (a * b * d) γ := by
  intro x hx
  obtain ⟨y, hy⟩ := (e₂ (d • x)).1 (by rw [map_smul]; exact hd _ (by rw [s₃, hx, map_zero]))
  obtain ⟨w', hw'⟩ := (e₁' (β y)).1 (by rw [← s₂, hy, map_smulₛₗ, hx, smul_zero])
  obtain ⟨w, hw⟩ := ha w'
  have := congrArg g (hb (a • y - f w) (by rw [map_sub, map_smulₛₗ, s₁, hw, map_smul, hw', sub_self]))
  rw [map_smul, map_sub, e₁.apply_apply_eq_zero, sub_zero, map_smul, hy, map_zero,
    smul_smul, smul_smul] at this
  rw [← this, mul_comm a]
theorem four_surj {f : A →ₗ[R] B} (e₂ : Exact g h) (e₁' : Exact f' g') (e₂' : Exact g' h')
    (s₁ : ∀ x, β (f x) = f' (α x)) (s₂ : ∀ x, γ (g x) = g' (β x)) (s₃ : ∀ x, δ (h x) = h' (γ x))
    (ha : SurjUp a α) (hc : SurjUp c γ) (hd : InjUp d δ) : SurjUp (a * c * d) β := by
  intro z
  obtain ⟨y, hy⟩ := hc (g' z)
  obtain ⟨x, hx⟩ := (e₂ (d • y)).1 (by
    rw [map_smul]; exact hd _ (by rw [s₃, hy, map_smul, e₂'.apply_apply_eq_zero, smul_zero]))
  obtain ⟨w', hw'⟩ := (e₁' (β x - σ (d * c) • z)).1 (by
    rw [map_sub, ← s₂, hx, map_smulₛₗ, hy, map_smul, smul_smul, map_mul, sub_self])
  obtain ⟨w, hw⟩ := ha w'
  refine ⟨a • x - f w, ?_⟩
  rw [map_sub, s₁, hw, map_smulₛₗ, map_smul, hw', smul_sub, sub_sub_cancel, smul_smul, ← map_mul,
    mul_assoc, mul_comm c]
end Five
section Almost
variable {p : ℕ} [Fact p.Prime] [Algebra (Ainf p) R]
theorem exists_root (k : ℕ) (x : Fl p) (h : nF x < 1) : ∃ y : Fl p, nF y < 1 ∧
    algebraMap (Ainf p) R (tm y) ^ k ∣ algebraMap (Ainf p) R (tm x) := by
  obtain ⟨y, rfl⟩ := (iterateFrobeniusEquiv (Fl p) p k).surjective x
  rw [iterateFrobeniusEquiv_def] at h ⊢
  refine ⟨y, ?_, ?_⟩
  · by_contra e
    simp only [nF, map_pow, SubmonoidClass.coe_pow, norm_pow, not_lt] at h e
    exact (one_le_pow₀ e).not_gt h
  · rw [tm, tm, map_pow, map_pow]
    exact pow_dvd_pow _ (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
variable {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
theorem IsAlmostIso.of_pow {f : N →ₗ[R] N'} (k : ℕ)
    (h : ∀ x : Fl p, nF x < 1 → IsoUp (algebraMap (Ainf p) R (tm x) ^ k) f) : IsAlmostIso p f := fun x hx =>
  (exists_root (R := R) k x hx).elim fun y e => (h y e.1).mono e.2
theorem IsAlmostZero.of_pow (k : ℕ)
    (h : ∀ x : Fl p, nF x < 1 → Kill (algebraMap (Ainf p) R (tm x) ^ k) N) : IsAlmostZero p R N := fun x hx =>
  (exists_root (R := R) k x hx).elim fun y e => (h y e.1).mono e.2
theorem IsAlmostIso.comp {N'' : Type*} [AddCommGroup N''] [Module R N''] {f : N →ₗ[R] N'} {g : N' →ₗ[R] N''}
    (hf : IsAlmostIso p f) (hg : IsAlmostIso p g) : IsAlmostIso p (g ∘ₗ f) :=
  IsAlmostIso.of_pow 2 fun x hx => by rw [sq]; exact (hf x hx).comp (hg x hx)
theorem Couple.edge_aIso_of_az (K : Couple.{u} R) (h : ∀ q a, IsAlmostZero p R (K.A (q + 1) a)) (a : ℕ) :
    IsAlmostIso p (K.edge a) := IsAlmostIso.of_pow a fun x hx => K.edge_iso (fun q a => h q a x hx) a
theorem Couple.Hom.aIso_e_of_aIso_f {K : Couple.{u} R} {K' : Couple.{u'} R} (φ : Couple.Hom (RingHom.id R) K K')
    (h : ∀ q a, IsAlmostIso p (φ.f q a)) (q a : ℕ) : IsAlmostIso p (φ.e q a) :=
  IsAlmostIso.of_pow _ fun x hx => φ.fl (fun q a => h q a x hx) q a
theorem Couple.az_E_of_az_row_cohomology (K : Couple.{u} R) (q : ℕ) (h : ∀ b a, b + a = q → IsAlmostZero p R ((K.row b).H a)) :
    IsAlmostZero p R (K.E q 0) := IsAlmostZero.of_pow _ fun x hx => K.kill_abutment_of_kill_row q fun b a e => h b a e x hx
end Almost
namespace Cx
variable {K : Cx.{u} R} {K' : Cx.{u'} R'} {c : R}
def Hom.comp {R'' : Type} [CommRing R''] {K'' : Cx R''} {σ' : R' →+* R''} {σ'' : R →+* R''}
    [RingHomCompTriple σ σ' σ''] (φ : Hom σ K K') (ψ : Hom σ' K' K'') : Hom σ'' K K'' where
  f n := (ψ.f n).comp (φ.f n)
  comm n x := by simp [φ.comm, ψ.comm]
theorem Hom.H_comp {R'' : Type} [CommRing R''] {K'' : Cx R''} {σ' : R' →+* R''} {σ'' : R →+* R''}
    [RingHomCompTriple σ σ' σ''] (φ : Hom σ K K') (ψ : Hom σ' K' K'') (n x) :
    (φ.comp ψ : Hom σ'' K K'').H n x = ψ.H n (φ.H n x) := by
  obtain ⟨z, rfl⟩ := K.cl_surj n x; rfl
theorem Hom.H_congr {φ ψ : Hom σ K K'} {n} (e : ∀ x, φ.f n x = ψ.f n x) (x) : φ.H n x = ψ.H n x := by
  obtain ⟨z, rfl⟩ := K.cl_surj n x
  exact congrArg (K'.cl n) (Subtype.ext (e z.1))
theorem Hom.H_iso (φ : Hom σ K K') (h : ∀ n, IsoUpS c (φ.f n)) (n : ℕ) : IsoUpS (c ^ 2) (φ.H n) := by
  refine ⟨fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := K.cl_surj n x
    rw [← map_smul, cl_eq_zero]
    have hx' : φ.f n z.1 ∈ K'.B n := (K'.cl_eq_zero _).1 hx
    cases n with
    | zero => change c ^ 2 • z.1 = 0; rw [sq, mul_smul, (h 0).1 _ hx', smul_zero]
    | succ n =>
      obtain ⟨y', hy'⟩ := hx'
      obtain ⟨y, hy⟩ := (h n).2 y'
      have := (h _).1 (c • z.1 - K.d n y) (by rw [map_sub, φ.comm, hy, map_smulₛₗ, map_smul, hy', sub_self])
      exact ⟨c • y, by rw [map_smul, Submodule.coe_smul, sq, mul_smul, eq_comm, ← sub_eq_zero,
        ← smul_sub, this]⟩
  · obtain ⟨z, rfl⟩ := K'.cl_surj n z
    obtain ⟨y, hy⟩ := (h n).2 z.1
    refine ⟨K.cl n ⟨c • y, ?_⟩, ?_⟩
    · change K.d n (c • y) = 0
      rw [map_smul]
      exact (h _).1 _ (by rw [φ.comm, hy, map_smul, show K'.d n z.1 = 0 from z.2, smul_zero])
    · refine Eq.trans (congrArg (K'.cl n) (Subtype.ext ?_)) (map_smul (K'.cl n) _ z)
      change φ.f n (c • y) = σ (c ^ 2) • z.1
      rw [map_smulₛₗ, hy, sq, map_mul, mul_smul]
theorem Hom.H_bij (φ : Hom σ K K') (h : ∀ n, Bijective (φ.f n)) (n : ℕ) : Bijective (φ.H n) := by
  have := φ.H_iso (c := 1) (fun n => (isoUpS_one _).2 (h n)) n
  rwa [one_pow, isoUpS_one] at this
theorem Hom.cohomologyMap_eq_of_homotopic {φ ψ : Hom σ K K'} (n : ℕ)
    (e : ∀ x, K.d n x = 0 → φ.f n x - ψ.f n x ∈ K'.B n) (x) : φ.H n x = ψ.H n x := by
  obtain ⟨z, rfl⟩ := K.cl_surj n x
  rw [H_cl, H_cl, ← sub_eq_zero, ← map_sub, cl_eq_zero]
  exact e z.1 z.2
end Cx
open TensorProduct in
theorem cohomologyFlatBaseChange_holds : T.CohomologyFlatBaseChange.{u} := by
  intro R _ K S _ _ M _ _ _ _ _ n
  let i := AlgebraTensorModule.lTensor S M (K.Z n).subtype
  have ex : Exact i ((K.tensor S M).d n) :=
    Module.Flat.lTensor_exact M (LinearMap.exact_subtype_ker_map (K.d n))
  have hi : Injective i := Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  let j : M ⊗[R] K.Z n →ₗ[S] (K.tensor S M).H n :=
    (K.tensor S M).cl n ∘ₗ i.codRestrict _ ex.apply_apply_eq_zero
  let k := AlgebraTensorModule.lTensor S M (K.cl n)
  have hj : Surjective j := fun x => by
    obtain ⟨z, rfl⟩ := Cx.cl_surj _ n x
    obtain ⟨y, hy⟩ := (ex z.1).1 z.2
    exact ⟨y, congrArg _ (Subtype.ext hy)⟩
  have hk : Surjective k := LinearMap.lTensor_surjective M (K.cl_surj n)
  have e : LinearMap.ker k = LinearMap.ker j := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    refine Iff.trans ?_ ((K.tensor S M).cl_eq_zero _).symm
    change _ ↔ i y ∈ _
    cases n with
    | zero =>
      have : Injective k := Module.Flat.lTensor_preserves_injective_linearMap _
        ((injective_iff_map_eq_zero _).2 fun z h => Subtype.ext ((K.cl_eq_zero z).1 h))
      exact (map_eq_zero_iff _ this).trans (map_eq_zero_iff _ hi).symm
    | succ n =>
      let d' : K.X n →ₗ[R] K.Z (n + 1) := (K.d n).codRestrict _ (K.dd n)
      have e' : Exact d' (K.cl (n + 1)) := fun z => (K.cl_eq_zero z).trans
        ⟨fun ⟨w, h⟩ => ⟨w, Subtype.ext h⟩, fun ⟨w, h⟩ => ⟨w, congrArg Subtype.val h⟩⟩
      have e'' : ∀ w, i (d'.lTensor M w) = (K.tensor S M).d n w := fun w =>
        (LinearMap.lTensor_comp_apply M (K.Z (n + 1)).subtype d' w).symm
      exact (Module.Flat.lTensor_exact M e' y).trans
        ⟨fun ⟨w, h⟩ => ⟨w, (e'' w).symm.trans (congrArg i h)⟩,
          fun ⟨w, h⟩ => ⟨w, hi ((e'' w).trans h)⟩⟩
  refine ⟨(k.quotKerEquivOfSurjective hk).symm.trans
    ((Submodule.quotEquivOfEq _ _ e).trans (j.quotKerEquivOfSurjective hj)), fun m z h => ?_⟩
  have : (k.quotKerEquivOfSurjective hk).symm (m ⊗ₜ K.cl n z) = Submodule.Quotient.mk (m ⊗ₜ z) :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearEquiv.trans_apply, this]; rfl
end
end PerfectRingCohomology
end
section

open Function
universe u u' u''
namespace PerfectRingCohomology
noncomputable section
variable {R : Type} [CommRing R] {R' : Type} [CommRing R'] {σ : R →+* R'}
namespace Cx
variable {K₁ : Cx.{u} R} {K₂ : Cx.{u'} R} {K₃ : Cx.{u''} R}
structure ComplexShortExact (f : Hom (RingHom.id R) K₁ K₂) (g : Hom (RingHom.id R) K₂ K₃) : Prop where
  inj : ∀ n, Injective (f.f n)
  ex : ∀ n, Exact (f.f n) (g.f n)
  surj : ∀ n, Surjective (g.f n)
variable {f : Hom (RingHom.id R) K₁ K₂} {g : Hom (RingHom.id R) K₂ K₃} (h : ComplexShortExact f g)
include h
theorem ComplexShortExact.lift {n : ℕ} (z : K₃.Z n) :
    ∃ (y : K₂.X n) (w : K₁.Z (n + 1)), g.f n y = z.1 ∧ f.f _ w.1 = K₂.d n y := by
  obtain ⟨y, hy⟩ := h.surj n z.1
  obtain ⟨w, hw⟩ := (h.ex _ (K₂.d n y)).1 (by rw [g.comm, hy]; exact z.2)
  exact ⟨y, ⟨w, h.inj _ (by rw [f.comm, hw, K₂.dd, map_zero])⟩, hy, hw⟩
theorem ComplexShortExact.uniq {n : ℕ} {y : K₂.X n} {w : K₁.Z (n + 1)} (e : g.f n y ∈ K₃.B n)
    (e' : f.f _ w.1 = K₂.d n y) : K₁.cl _ w = 0 := by
  have : ∃ b ∈ K₂.B n, g.f n (y - b) = 0 := by
    cases n with
    | zero => exact ⟨0, zero_mem _, by rw [sub_zero]; exact e⟩
    | succ n =>
      obtain ⟨x, hx⟩ := e
      obtain ⟨x, rfl⟩ := h.surj n x
      exact ⟨_, ⟨x, rfl⟩, by rw [map_sub, g.comm, hx, sub_self]⟩
  obtain ⟨b, hb, e⟩ := this
  obtain ⟨x, hx⟩ := (h.ex _ _).1 e
  refine (K₁.cl_eq_zero w).2 ⟨x, h.inj _ ?_⟩
  rw [f.comm, hx, map_sub, e', show K₂.d n b = 0 from K₂.B_le n hb, sub_zero]
theorem ComplexShortExact.exδ (n : ℕ) : ∃ δ : K₃.H n →ₗ[R] K₁.H (n + 1), ∀ (z : K₃.Z n) y (w : K₁.Z (n + 1)),
    g.f n y = z.1 → f.f _ w.1 = K₂.d n y → δ (K₃.cl n z) = K₁.cl _ w := by
  choose y w hy hw using fun z : K₃.Z n => h.lift z
  have key : ∀ (z : K₃.Z n) y' (w' : K₁.Z (n + 1)), g.f n y' = z.1 → f.f _ w'.1 = K₂.d n y' →
      K₁.cl _ (w z) = K₁.cl _ w' := fun z y' w' e e' => by
    rw [← sub_eq_zero, ← map_sub]
    refine h.uniq (y := y z - y') (by rw [map_sub, hy, e, sub_self]; exact zero_mem _) ?_
    rw [Submodule.coe_sub, map_sub, map_sub, hw, e']
  let δ : K₃.Z n →ₗ[R] K₁.H (n + 1) :=
    { toFun z := K₁.cl _ (w z)
      map_add' a b := (key _ (y a + y b) (w a + w b) (by rw [map_add, hy, hy]; rfl)
        (by rw [Submodule.coe_add, map_add, map_add, hw, hw])).trans (map_add _ _ _)
      map_smul' c a := (key _ (c • y a) (c • w a) (by rw [map_smul, hy]; rfl)
        (by rw [Submodule.coe_smul, map_smul, map_smul, hw])).trans (map_smul _ _ _) }
  exact ⟨Submodule.liftQ _ δ fun z hz => h.uniq ((hy z).symm ▸ hz) (hw z), key⟩
def ComplexShortExact.δ (n : ℕ) : K₃.H n →ₗ[R] K₁.H (n + 1) := (h.exδ n).choose
theorem ComplexShortExact.δ_cl {n : ℕ} (z : K₃.Z n) (y) (w : K₁.Z (n + 1)) (e : g.f n y = z.1)
    (e' : f.f _ w.1 = K₂.d n y) : h.δ n (K₃.cl n z) = K₁.cl _ w := (h.exδ n).choose_spec z y w e e'
theorem ComplexShortExact.ex₃ (n : ℕ) : Exact (g.H n) (h.δ n) := fun x => by
  obtain ⟨z, rfl⟩ := K₃.cl_surj n x
  obtain ⟨y, w, hy, hw⟩ := h.lift z
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (K₁.cl_eq_zero w).1 ((h.δ_cl z y w hy hw).symm.trans e)
    refine ⟨K₂.cl n ⟨y - f.f n v, ?_⟩, congrArg (K₃.cl n) (Subtype.ext ?_)⟩
    · change K₂.d n _ = 0
      rw [map_sub, ← f.comm, hv, hw, sub_self]
    · change g.f n (y - f.f n v) = _
      rw [map_sub, (h.ex n).apply_apply_eq_zero, sub_zero, hy]
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := K₂.cl_surj n x
    rw [← hx]
    exact (h.δ_cl _ x.1 0 rfl ((map_zero _).trans x.2.symm)).trans (map_zero _)
theorem ComplexShortExact.ex₁ (n : ℕ) : Exact (h.δ n) (f.H (n + 1)) := fun x => by
  obtain ⟨w, rfl⟩ := K₁.cl_surj _ x
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (K₂.cl_eq_zero _).1 e
    refine ⟨K₃.cl n ⟨g.f n y, ?_⟩, h.δ_cl _ y w rfl hy.symm⟩
    change K₃.d n _ = 0
    rw [← g.comm, hy]; exact (h.ex _).apply_apply_eq_zero _
  · rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := K₃.cl_surj n x
    obtain ⟨y, w', hy, hw⟩ := h.lift z
    rw [← hx, h.δ_cl z y w' hy hw]
    exact (K₂.cl_eq_zero _).2 ⟨y, hw.symm⟩
theorem ComplexShortExact.ex₂ (n : ℕ) : Exact (f.H n) (g.H n) := fun x => by
  obtain ⟨y, rfl⟩ := K₂.cl_surj _ x
  refine ⟨fun e => ?_, ?_⟩
  · have e : g.f n y.1 ∈ K₃.B n := (K₃.cl_eq_zero _).1 e
    have : ∃ b ∈ K₂.B n, g.f n (y.1 - b) = 0 := by
      cases n with
      | zero => exact ⟨0, zero_mem _, by rw [sub_zero]; exact e⟩
      | succ n =>
        obtain ⟨x, hx⟩ := e
        obtain ⟨x, rfl⟩ := h.surj n x
        exact ⟨_, ⟨x, rfl⟩, by rw [map_sub, g.comm, hx, sub_self]⟩
    obtain ⟨b, hb, e⟩ := this
    obtain ⟨x, hx⟩ := (h.ex _ _).1 e
    refine ⟨K₁.cl n ⟨x, h.inj _ ?_⟩, ?_⟩
    · rw [f.comm, hx, map_sub, show K₂.d n b = 0 from K₂.B_le n hb, show K₂.d n y.1 = 0 from y.2,
        sub_zero, map_zero]
    · rw [Hom.H_cl, ← sub_eq_zero, ← map_sub, cl_eq_zero]
      change f.f n x - y.1 ∈ _
      rw [hx, sub_sub_cancel_left]; exact neg_mem hb
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := K₁.cl_surj n x
    rw [← hx]
    refine (K₃.cl_eq_zero _).2 ?_
    change g.f n (f.f n x.1) ∈ _
    rw [(h.ex n).apply_apply_eq_zero]; exact zero_mem _
theorem ComplexShortExact.inj₀ : Injective (f.H 0) := (injective_iff_map_eq_zero _).2 fun x e => by
  obtain ⟨x, rfl⟩ := K₁.cl_surj 0 x
  exact (K₁.cl_eq_zero _).2 (h.inj 0 (((K₂.cl_eq_zero _).1 e).trans (map_zero _).symm))
theorem ComplexShortExact.δ_nat {L₁ : Cx R'} {L₂ : Cx R'} {L₃ : Cx R'} {f' : Hom (RingHom.id R') L₁ L₂}
    {g' : Hom (RingHom.id R') L₂ L₃} (h' : ComplexShortExact f' g') (a₁ : Hom σ K₁ L₁) (a₂ : Hom σ K₂ L₂)
    (a₃ : Hom σ K₃ L₃) (e₁ : ∀ n x, a₂.f n (f.f n x) = f'.f n (a₁.f n x))
    (e₂ : ∀ n x, a₃.f n (g.f n x) = g'.f n (a₂.f n x)) (n x) :
    a₁.H _ (h.δ n x) = h'.δ n (a₃.H n x) := by
  obtain ⟨z, rfl⟩ := K₃.cl_surj n x
  obtain ⟨y, w, hy, hw⟩ := h.lift z
  rw [h.δ_cl z y w hy hw]
  exact (h'.δ_cl (a₃.z n z) (a₂.f n y) (a₁.z _ w) ((e₂ n y).symm.trans (congrArg _ hy))
    ((e₁ _ _).symm.trans ((congrArg _ hw).trans (a₂.comm n y)))).symm
end Cx
theorem fs_exact {J : Type} {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : Exact f g) :
    Exact (Finsupp.mapRange.linearMap (α := J) f) (Finsupp.mapRange.linearMap g) := by
  refine fun x => ⟨fun e => ?_, ?_⟩
  · have : ∀ j, ∃ y, f y = x j ∧ (y ≠ 0 → x j ≠ 0) := fun j => by
      by_cases k : x j = 0
      · exact ⟨0, by rw [k, map_zero], fun k => absurd rfl k⟩
      · exact ((h (x j)).1 (DFunLike.congr_fun e j)).imp fun _ e => ⟨e, fun _ => k⟩
    choose y hy hy' using this
    exact ⟨Finsupp.onFinset x.support y fun j k => Finsupp.mem_support_iff.2 (hy' j k),
      Finsupp.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact Finsupp.ext fun j => h.apply_apply_eq_zero (y j)
def Couple.fsum (K : Couple.{u} R) (J : Type) : Couple.{u} R where
  E q a := J →₀ K.E q a
  A q a := J →₀ K.A q a
  r q a := Finsupp.mapRange.linearMap (K.r q a)
  s q a := Finsupp.mapRange.linearMap (K.s q a)
  δ q a := Finsupp.mapRange.linearMap (K.δ q a)
  exA q a := fs_exact (K.exA q a)
  exS q a := fs_exact (K.exS q a)
  exD q a := fs_exact (K.exD q a)
  inj a := Finsupp.mapRange_injective _ (map_zero _) (K.inj a)
theorem lsum_comm {J : Type} {A B A' B' : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] {f : A →ₗ[R] B}
    {f' : A' →ₗ[R] B'} {a : J → A →ₗ[R] A'} {b : J → B →ₗ[R] B'} (e : ∀ j x, b j (f x) = f' (a j x))
    (x : J →₀ A) :
    Finsupp.lsum R b (Finsupp.mapRange.linearMap f x) = f' (Finsupp.lsum R a x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y u v => simp only [map_add, u, v]
  | single j x => simp [e]
def Couple.Hom.fsum {K : Couple.{u} R} {K' : Couple.{u'} R} {J : Type}
    (φ : J → Couple.Hom (RingHom.id R) K K') : Couple.Hom (RingHom.id R) (K.fsum J) K' where
  e q a := Finsupp.lsum R fun j => (φ j).e q a
  f q a := Finsupp.lsum R fun j => (φ j).f q a
  hr q a := lsum_comm fun j => (φ j).hr q a
  hs q a := lsum_comm fun j => (φ j).hs q a
  hδ q a := lsum_comm fun j => (φ j).hδ q a
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
theorem ext_ind {Y : Fab C} (m : ∀ (q : ℕ) (P : Fab C), Ext.{2} P Y q → Prop)
    (h0 : ∀ P u, m 0 P (Ext.mk₀ u))
    (h1 : ∀ q (S : ShortComplex (Fab C)) (h : S.ShortExact) y, m q _ y →
      m (q + 1) _ (h.extClass.comp y (add_comm 1 q))) : ∀ q P x, m q P x := by
  intro q
  induction q with
  | zero => intro P x; obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).2 x; exact h0 P u
  | succ q ih =>
    intro P x
    have := Res.std_proj P 0
    obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ ((Res.std P).ex 0) Y x
      (Ext.eq_zero_of_projective _) (add_comm 1 q)
    exact h1 q _ _ y (ih _ y)
theorem extRestrict_comp {C'' : Type 1} [Category.{0} C''] (G : C' ⥤ C) (G' : C'' ⥤ C') {Y : Fab C} :
    ∀ q P (x : Ext.{2} P Y q), extWhiskerHom (G' ⋙ G) x = extWhiskerHom G' (extWhiskerHom G x) := by
  refine ext_ind _ (fun P u => ?_) fun q S h y e => ?_
  · rw [extWhiskerHom_mk_zero, extWhiskerHom_mk_zero, extWhiskerHom_mk_zero]; rfl
  · rw [extWhiskerHom_comp, extWhiskerHom_comp, extWhiskerHom_comp, e, extWhiskerHom_extClass, extWhiskerHom_extClass]
    exact congrArg (Ext.comp · _ _) (extWhiskerHom_extClass G' (h.map_of_exact (wh G))).symm
theorem extRestrict_id₂ {Y : Fab C} : ∀ q P (x : Ext.{2} P Y q), extWhiskerHom (𝟭 C) x = x := by
  refine ext_ind _ (fun P u => ?_) fun q S h y e => ?_
  · rw [extWhiskerHom_mk_zero]; rfl
  · rw [extWhiskerHom_comp, e, extWhiskerHom_extClass] <;> rfl
theorem resComp : T.ResComp := fun _ _ _ _ _ _ G G' P _ _ _ q x =>
  ⟨extRestrict_comp G G' q P x, extRestrict_id₂ q P x⟩
theorem eqv : T.Eqv := fun _ _ _ _ G _ P R _ F q =>
  have : (wh G).IsEquivalence := (G.asEquivalence.congrLeft (E := AddCommGrpCat.{1})).isEquivalence_inverse
  (wh G).mapExt_bijective_of_preservesProjectiveObjects P ((ab R).obj F) q
theorem adj : T.Adj := by
  intro C C' _ _ Λ π adj P R _ F q
  let r := Res.std P
  let φ : Res.Hom r ((r.wh π).wh Λ) :=
    ⟨fun a => Functor.whiskerRight adj.unit (r.X a), fun a => Functor.whiskerRight adj.unit (r.Z a),
      fun a => NatTrans.ext (funext fun c => ((r.π a).naturality (adj.unit.app c)).symm),
      fun a => NatTrans.ext (funext fun c => (r.ι a).naturality (adj.unit.app c))⟩
  let ψ : Couple.Hom (RingHom.id R) _ _ := ((r.wh π).resolutionCoupleRestrict Λ F).comp (φ.resolutionCouplePullback (Λ ⋙ F))
  have A := adj.whiskerLeft AddCommGrpCat.{1}
  refine ψ.bijective_abutment_of_bijective (fun q a => ?_) q 0
  have : Projective (r.X a) := Res.std_proj P a
  cases q with
  | zero =>
    have e : ⇑(ψ.f 0 a) = (FunctorExtGroup.hom (F := Λ ⋙ F)).symm ∘
        (adj.whiskerLeft AddCommGrpCat.{1}).homEquiv (r.X a) ((ab R).obj F) ∘
        FunctorExtGroup.hom (P := π ⋙ r.X a) (F := F) := by
      funext x
      refine (FunctorExtGroup.hom (F := Λ ⋙ F)).eq_symm_apply.2 ((FunctorExtGroup.functorExtGroup_hom_pullback _ _).trans ?_)
      exact congrArg (φ.x a ≫ ·) (FunctorExtGroup.hom_res Λ x)
    rw [e]
    exact (AddEquiv.bijective _).comp ((Equiv.bijective _).comp (AddEquiv.bijective _))
  | succ q =>
    have : Projective (π ⋙ r.X a) := A.map_projective (r.X a) inferInstance
    exact ⟨fun x y _ => (FunctorExtGroup.proj (P := π ⋙ r.X a) x).trans (FunctorExtGroup.proj (P := π ⋙ r.X a) y).symm,
      fun y => ⟨0, (FunctorExtGroup.proj (P := r.X a) _).trans (FunctorExtGroup.proj (P := r.X a) y).symm⟩⟩
def Bas.init {c₀ : C} (h : IsInitial c₀) : Bas (ptF C ⋙ CategoryTheory.uliftFunctor.{1}) :=
  Bas.corep (h := ptF C) c₀ ⟨⟩ fun c => ⟨fun _ _ _ => h.hom_ext _ _, fun _ => ⟨h.to c, rfl⟩⟩
def FunctorialCoproduct.Λ {D : C} (k : FunctorialCoproduct D) : C ⥤ Under D where
  obj c := Under.mk (Y := k.L.obj c) (k.inr.app c)
  map f := Under.homMk (k.L.map f) ((k.inr.naturality f).symm.trans (Category.id_comp _))
  map_id c := Under.UnderMorphism.ext (k.L.map_id c)
  map_comp f g := Under.UnderMorphism.ext (k.L.map_comp f g)
theorem FunctorialCoproduct.bij {D : C} (k : FunctorialCoproduct D) (c : C) (e : Under D) :
    Bijective fun f : k.Λ.obj c ⟶ e => (k.inl.app c ≫ f.right : c ⟶ e.right) :=
  ⟨fun f g h => Under.UnderMorphism.ext ((k.univ c e.right).1
      (Prod.ext h ((Under.w f).trans (Under.w g).symm))),
    fun g => ((k.univ c e.right).2 (g, e.hom)).elim fun f h =>
      ⟨Under.homMk f (congrArg Prod.snd h), congrArg Prod.fst h⟩⟩
def FunctorialCoproduct.adj {D : C} (k : FunctorialCoproduct D) : k.Λ ⊣ Under.forget D := Adjunction.mkOfHomEquiv
  { homEquiv c e := Equiv.ofBijective _ (k.bij c e)
    homEquiv_naturality_left_symm f g := by
      rw [Equiv.symm_apply_eq]
      have := (Equiv.ofBijective _ (k.bij _ _)).apply_symm_apply g
      refine Eq.trans (congrArg (f ≫ ·) this.symm) ?_
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (k.inl.naturality f)).trans
        (Category.assoc _ _ _))
    homEquiv_naturality_right f g := (Category.assoc _ _ _).symm }
theorem coprAc : T.CoproductAcyclic := by
  intro C _ D k R _ F
  have b := Bas.init (Under.mkIdInitial (X := D))
  have H := adj C (Under D) k.Λ (Under.forget D) k.adj (FreeAbelianFunctor.obj (ptF C)) R (Under.forget D ⋙ F)
  refine ⟨fun q x => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := (H (q + 1)).2 x
    have : Projective (Under.forget D ⋙ FreeAbelianFunctor.obj (ptF C)) := b.proj
    rw [FunctorExtGroup.proj y]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  · let e := ((Bas.init (Under.mkIdInitial (X := D))).eqv (Under.forget D ⋙ F)).trans
      (LinearEquiv.funUnique PUnit.{2} R (F.obj D))
    let e' := LinearEquiv.ofBijective (FunctorExtGroup.pb (P' := FreeAbelianFunctor.obj (ptF C))
      (P := k.Λ ⋙ Under.forget D ⋙ FreeAbelianFunctor.obj (ptF C)) (F := k.Λ ⋙ Under.forget D ⋙ F) (q := 0)
      (Functor.whiskerRight k.adj.unit (FreeAbelianFunctor.obj (ptF C))) ∘ₗ
        FunctorExtGroup.res k.Λ (P := Under.forget D ⋙ FreeAbelianFunctor.obj (ptF C)) (F := Under.forget D ⋙ F)) (H 0)
    refine ⟨e.symm.trans e', fun b c => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective b
    refine (congrArg (fun y => FunctorExtGroup.ev (h := ptF C ⋙ uliftFunctor.{1}) (F := k.L ⋙ F) c ⟨⟨⟩⟩ (e' y))
      (e.symm_apply_apply x)).trans ?_
    refine (FunctorExtGroup.functorExtGroup_eval_pullback (h' := ptF C ⋙ uliftFunctor.{1}) (F := k.L ⋙ F)
      (h := k.Λ ⋙ ptF (Under D) ⋙ uliftFunctor.{1})
      (Functor.whiskerRight k.adj.unit (ptF C ⋙ uliftFunctor.{1})) c ⟨⟨⟩⟩
      (FunctorExtGroup.res k.Λ (P := Under.forget D ⋙ FreeAbelianFunctor.obj (ptF C)) (F := Under.forget D ⋙ F) x)).trans ?_
    refine (FunctorExtGroup.ev_res (h := ptF (Under D) ⋙ uliftFunctor.{1}) k.Λ c ⟨⟨⟩⟩ x).trans ?_
    exact FunctorExtGroup.ev_nat (h := ptF (Under D) ⋙ uliftFunctor.{1}) (c := Under.mk (𝟙 D))
      (Under.homMk (V := k.Λ.obj c) (k.inr.app c) (Category.id_comp _)) ⟨⟨⟩⟩ x
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Function
namespace PerfectRingCohomology
noncomputable section
variable {C : Type 1} [Category.{0} C] {hX : C ⥤ Type} {R : Type} [CommRing R]
namespace FunctorHomologicalAlgebra
abbrev pr (hX : C ⥤ Type) : hX.Elements ⥤ C := CategoryOfElements.π hX
def Tot {k' : hX.Elements ⥤ Type 1} {k : C ⥤ Type 1} (η : k' ⟶ pr hX ⋙ k) : Prop :=
  (∀ c x x' (y : k'.obj (hX.elementsMk c x)) (y' : k'.obj (hX.elementsMk c x')), η.app (hX.elementsMk c x) y = η.app (hX.elementsMk c x') y' → x = x') ∧
  (∀ e, Injective (η.app e)) ∧ ∀ c (z : k.obj c), ∃ x y, η.app (hX.elementsMk c x) y = z
def sl {k' : hX.Elements ⥤ Type 1} {k : C ⥤ Type 1} (η : k' ⟶ pr hX ⋙ k) (F : C ⥤ ModuleCat.{0} R)
    (q : ℕ) : FunctorExtGroup (Z1.obj k) F q →ₗ[R] FunctorExtGroup (Z1.obj k') (pr hX ⋙ F) q :=
  FunctorExtGroup.pb (P := pr hX ⋙ Z1.obj k) (F := pr hX ⋙ F) (Z1.map η) ∘ₗ FunctorExtGroup.res (pr hX) (P := Z1.obj k) (F := F)
variable {k' : hX.Elements ⥤ Type 1} {k : C ⥤ Type 1} {η : k' ⟶ pr hX ⋙ k}
  (F : C ⥤ ModuleCat.{0} R)
theorem ev_sl (e y) (x : FunctorExtGroup (Z1.obj k) F 0) : FunctorExtGroup.ev e y (sl η F 0 x) = FunctorExtGroup.ev e.1 (η.app e y) x :=
  (FunctorExtGroup.functorExtGroup_eval_pullback η e y _).trans (FunctorExtGroup.ev_res (pr hX) e _ x)
theorem sl0 (h : Tot η) : Bijective (sl η F 0) := by
  refine ⟨fun x x' e => FunctorExtGroup.ev_ext fun c z => ?_, fun w => ?_⟩
  · obtain ⟨a, y, rfl⟩ := h.2.2 c z
    exact (ev_sl F (hX.elementsMk c a) y x).symm.trans ((congrArg _ e).trans (ev_sl F (hX.elementsMk c a) y x'))
  · choose a y hy using h.2.2
    have key : ∀ c x (y' : k'.obj (hX.elementsMk c x)), FunctorExtGroup.ev (hX.elementsMk c (a c _)) (y c (η.app (hX.elementsMk c x) y')) w =
        FunctorExtGroup.ev (hX.elementsMk c x) y' w := by
      intro c x y'
      have e := hy c (η.app (hX.elementsMk c x) y')
      generalize y c (η.app (hX.elementsMk c x) y') = y₀ at e ⊢
      generalize a c (η.app (hX.elementsMk c x) y') = x₀ at y₀ e ⊢
      obtain rfl := h.1 c _ _ _ _ e
      rw [h.2.1 _ e]
    let φ : ∀ c, k.obj c → F.obj c := fun c z => FunctorExtGroup.ev (h := k') (hX.elementsMk c (a c z)) (y c z) w
    refine ⟨FunctorExtGroup.mk0 φ fun {c c'} g z => ?_,
      FunctorExtGroup.ev_ext fun e y' => ?_⟩
    · let g' : hX.elementsMk c (a c z) ⟶ hX.elementsMk c' (hX.map g (a c z)) := ⟨g, rfl⟩
      have : k.map g z = η.app (hX.elementsMk c' (hX.map g (a c z))) (k'.map g' (y c z)) :=
        (congrArg _ (hy c z).symm).trans (NatTrans.naturality_apply η g' _).symm
      rw [this]
      exact (key _ _ _).trans (FunctorExtGroup.ev_nat g' _ w)
    · exact (ev_sl F e y' _).trans ((FunctorExtGroup.ev_mk0 _ _ _ _).trans (key e.1 e.2 y'))
theorem Tot.nv {k₀' : hX.Elements ⥤ Type 1} {k₀ : C ⥤ Type 1} {η₀ : k₀' ⟶ pr hX ⋙ k₀} (h : Tot η)
    (h₀ : Tot η₀) (u : k₀ ⟶ k) (u' : k₀' ⟶ k') (e : u' ≫ η = η₀ ≫ (pr hX).whiskerLeft u) (a : ℕ) :
    Tot (cechNerveMap u u' (pr hX) η₀ η e a) := by
  have e' : ∀ c y, η.app c (u'.app c y) = u.app c.1 (η₀.app c y) :=
    fun c y => congrArg (fun w => w.app c y) e
  refine ⟨fun c x x' y y' k => h₀.1 c x x' (y.1 0) (y'.1 0) (congrArg (fun t => t.1 0) k),
    fun c y y' k => Subtype.ext (funext fun i => h₀.2.1 c (congrArg (fun t => t.1 i) k)),
    fun c z => ?_⟩
  obtain ⟨x, w, hw⟩ := h.2.2 c (u.app c (z.1 0))
  have : ∀ i, ∃ y, η₀.app (hX.elementsMk c x) y = z.1 i ∧ u'.app _ y = w := fun i => by
    obtain ⟨x', y, hy⟩ := h₀.2.2 c (z.1 i)
    have k : η.app (hX.elementsMk c x') (u'.app _ y) = η.app (hX.elementsMk c x) w :=
      (e' _ y).trans ((congrArg _ hy).trans ((z.2 i 0).trans hw.symm))
    obtain rfl := h.1 c _ _ _ _ k
    exact ⟨y, hy, h.2.1 _ k⟩
  choose y hy hy' using this
  exact ⟨x, ⟨y, fun i j => (hy' i).trans (hy' j).symm⟩, Subtype.ext (funext hy)⟩
def cechNerveZeroBasis {I : Type 1} (o : I → C) {k : C ⥤ Type 1} (u : Fr o ⟶ k) : Bas (cechNerveTuples u 0) :=
  ⟨I, o, fun i => ⟨fun _ => ⟨i, 𝟙 _⟩, fun _ _ => rfl⟩, fun c =>
    ⟨fun _ _ e => ((Fr.bas o).bij c).1 (congrArg (fun t => t.1 0) e), fun z =>
      (((Fr.bas o).bij c).2 (z.1 0)).imp fun _ e => Subtype.ext (funext fun i => by
        rw [Fin.fin_one_eq_zero i]; exact e)⟩⟩
def frMap {I : Type 1} (o : I → C) {k : C ⥤ Type 1} (v : ∀ i, k.obj (o i)) : Fr o ⟶ k where
  app _ := TypeCat.ofHom fun z => k.map z.2 (v z.1)
  naturality _ _ _ := by ext z; exact k.map_comp_apply _ _ _
theorem cover (h : Tot η) : ∃ (K : Couple.{2} R) (K' : Couple.{2} R)
    (φ : Couple.Hom (RingHom.id R) K K'), (∀ q, Injective (φ.e q 0) → Injective (sl η F q)) ∧
    (∀ q, Surjective (φ.e q 0) → Surjective (sl η F q)) ∧ (∀ q, Bijective (φ.f (q + 1) 0)) ∧
    ∀ a, ∃ (l' : hX.Elements ⥤ Type 1) (l : C ⥤ Type 1) (θ : l' ⟶ pr hX ⋙ l), Tot θ ∧ ∀ q,
      (Injective (sl θ F q) → Injective (φ.f q a)) ∧ (Surjective (sl θ F q) → Surjective (φ.f q a)) := by
  let o' : (Σ e, k'.obj e) → hX.Elements := fun i => i.1
  let o : (Σ e, k'.obj e) → C := fun i => i.1.1
  let u' : Fr o' ⟶ k' := frMap o' fun i => i.2
  let u : Fr o ⟶ k := frMap o fun i => η.app i.1 i.2
  let η₀ : Fr o' ⟶ pr hX ⋙ Fr o :=
    ⟨fun _ => TypeCat.ofHom fun z => ⟨z.1, z.2.1⟩, fun _ _ _ => rfl⟩
  have e : u' ≫ η = η₀ ≫ (pr hX).whiskerLeft u := by
    ext c z; exact NatTrans.naturality_apply η z.2 _
  have h₀ : Tot η₀ := by
    refine ⟨?_, ?_, fun c z => ⟨hX.map z.2 z.1.1.2, ⟨z.1, ⟨z.2, rfl⟩⟩, rfl⟩⟩
    · rintro c x x' ⟨i, g, hg⟩ ⟨i', g', hg'⟩ k
      obtain ⟨rfl, k'⟩ := Sigma.mk.inj k
      obtain rfl : g = g' := eq_of_heq k'
      exact hg.symm.trans hg'
    · rintro c ⟨i, g, hg⟩ ⟨i', g', hg'⟩ k
      obtain ⟨rfl, k'⟩ := Sigma.mk.inj k
      obtain rfl : g = g' := eq_of_heq k'
      rfl
  have hu' : ∀ c, Surjective (u'.app c) := fun c y => ⟨⟨⟨c, y⟩, 𝟙 _⟩, k'.map_id_apply _ _⟩
  have hu : ∀ c, Surjective (u.app c) := fun c z => by
    obtain ⟨x, y, rfl⟩ := h.2.2 c z
    exact ⟨⟨⟨hX.elementsMk c x, y⟩, 𝟙 _⟩, k.map_id_apply _ _⟩
  refine ⟨_, _, (((nv u hu).res AddCommGrpCat.free).resolutionCoupleRestrict (pr hX) F).comp
    ((nerveResolutionHom _ u hu u' hu' (pr hX) η₀ η e).resolutionCouplePullback (pr hX ⋙ F)), fun _ => id, fun _ => id, fun q => ?_,
    fun a => ⟨_, _, _, h.nv h₀ u u' e a, fun _ => ⟨id, id⟩⟩⟩
  have := (cechNerveZeroBasis o u).proj
  have := (cechNerveZeroBasis o' u').proj
  exact ⟨fun x y _ => (FunctorExtGroup.proj (P := Z1.obj (cechNerveTuples u 0)) x).trans (FunctorExtGroup.proj (P := Z1.obj (cechNerveTuples u 0)) y).symm,
    fun y => ⟨0, (FunctorExtGroup.proj (P := Z1.obj (cechNerveTuples u' 0)) _).trans (FunctorExtGroup.proj (P := Z1.obj (cechNerveTuples u' 0)) y).symm⟩⟩
theorem injUp_one {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') : InjUp 1 f ↔ Injective f := by
  simp only [InjUp, one_smul, injective_iff_map_eq_zero]
theorem surjUp_one {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (f : N →ₗ[R] N') : SurjUp 1 f ↔ Surjective f := by
  simp only [SurjUp, one_smul, map_one, Surjective]
theorem sl_bij (q : ℕ) : ∀ (k' : hX.Elements ⥤ Type 1) (k : C ⥤ Type 1) (η : k' ⟶ pr hX ⋙ k),
    Tot η → Bijective (sl η F q) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  rcases q with _ | q
  · exact fun _ _ _ h => sl0 F h
  have I : ∀ (k' : hX.Elements ⥤ Type 1) (k : C ⥤ Type 1) (η : k' ⟶ pr hX ⋙ k),
      Tot η → Injective (sl η F (q + 1)) := fun k' k η h => by
    obtain ⟨K, K', φ, h₁, -, h₃, h₄⟩ := cover F h
    refine h₁ _ ((injUp_one _).1 ?_)
    rw [← one_pow (M := R) (2 * (q + 1) + 1)]
    refine φ.injUp_of_double_filtration (q + 1) 0 (fun q' a' e e' => (injUp_one _).2 ?_) fun q' a' e e' =>
      (surjUp_one _).2 ?_
    · obtain ⟨_, _, θ, t, h₅⟩ := h₄ a'
      rcases e.lt_or_eq with e | rfl
      · exact (h₅ q').1 (ih q' e _ _ θ t).1
      · obtain rfl : a' = 0 := by omega
        exact (h₃ q).1
    · obtain ⟨_, _, θ, t, h₅⟩ := h₄ a'
      exact (h₅ q').2 (ih q' e _ _ θ t).2
  refine fun k' k η h => ⟨I _ _ _ h, ?_⟩
  obtain ⟨K, K', φ, -, h₂, h₃, h₄⟩ := cover F h
  refine h₂ _ ((surjUp_one _).1 ?_)
  rw [← one_pow (M := R) ((q + 1 + 1) * (q + 1 + 2))]
  refine φ.surjUp_of_double_filtration (q + 1) 0 (fun q' a' e e' => (surjUp_one _).2 ?_) fun q' a' e e' _ =>
    (injUp_one _).2 ?_
  · obtain ⟨_, _, θ, t, h₅⟩ := h₄ a'
    rcases e.lt_or_eq with e | rfl
    · exact (h₅ q').2 (ih q' e _ _ θ t).2
    · obtain rfl : a' = 0 := by omega
      exact (h₃ q).2
  · obtain ⟨_, _, θ, t, h₅⟩ := h₄ a'
    rcases e.lt_or_eq with e | rfl
    · exact (h₅ q').1 (ih q' e _ _ θ t).1
    · exact (h₅ _).1 (I _ _ θ t)
end FunctorHomologicalAlgebra
theorem slice : T.Slice := by
  intro C _ hX k' k η h R _ F q
  refine FunctorHomologicalAlgebra.sl_bij F q (k' ⋙ uliftFunctor.{1}) (k ⋙ uliftFunctor.{1})
    (Functor.whiskerRight η uliftFunctor.{1}) ⟨fun c x x' y y' e => ?_, fun c y y' e => ?_, fun c z => ?_⟩
  · exact congrArg Sigma.fst ((h c).1 (a₁ := ⟨x, y.down⟩) (a₂ := ⟨x', y'.down⟩) (congrArg ULift.down e))
  · exact ULift.ext _ _ (eq_of_heq (Sigma.mk.inj ((h c.1).1 (a₁ := ⟨c.2, y.down⟩)
      (a₂ := ⟨c.2, y'.down⟩) (congrArg ULift.down e))).2)
  · obtain ⟨⟨x, y⟩, e⟩ := (h c).2 z.down
    exact ⟨x, ⟨y⟩, congrArg ULift.up e⟩
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {d : ℕ} {N : Type u} [AddCommGroup N] [Module R N]

theorem sgn_mul_self (j : Fin d) (S : Finset (Fin d)) : sgn j S * sgn j S = 1 := by
  unfold sgn; rw [← mul_pow]; norm_num

theorem sgn_smul_smul (j : Fin d) (S : Finset (Fin d)) (x : N) : sgn j S • sgn j S • x = x := by
  rw [smul_smul, sgn_mul_self, one_smul]

theorem KX_eq_zero_of_lt {n : ℕ} (hn : d < n) (φ : KX R d N n) : φ = 0 :=
  Subtype.ext (funext fun S => φ.2 S fun e => by
    have := S.card_le_univ; simp at this; omega)

variable (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j))

theorem kos_d (n : ℕ) (φ : (kos D h).X n) : ((kos D h).d n φ).1 = totalKoszulDifferential D φ.1 := rfl

theorem z0 (z : (kos D h).Z 0) (j : Fin d) : D j (z.1.1 ∅) = 0 := by
  have := congrFun (congrArg Subtype.val (show (kos D h).d 0 z.1 = 0 from z.2)) {j}
  change totalKoszulDifferential D z.1.1 {j} = 0 at this
  rw [koszulDifferential_apply, Finset.sum_singleton, Finset.erase_singleton] at this
  simpa [sgn, Finset.filter_singleton] using this

def e0 : (kos D h).Z 0 ≃ₗ[R] (⨅ j, LinearMap.ker (D j) : Submodule R N) :=
  LinearEquiv.ofBijective
    { toFun := fun z => ⟨z.1.1 ∅, (Submodule.mem_iInf _).2 (fun j => LinearMap.mem_ker.2 (z0 D h z j))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun a b e => Subtype.ext (Subtype.ext (funext fun S => by
      by_cases hS : S = ∅
      · subst hS; exact congrArg Subtype.val e
      · rw [a.1.2 S (by simpa using hS), b.1.2 S (by simpa using hS)])),
     fun x => ⟨⟨⟨fun S => if S = ∅ then x.1 else 0, fun S hS => if_neg (by simpa using hS)⟩,
      LinearMap.mem_ker.2 (Subtype.ext (funext fun S => by
        change totalKoszulDifferential D _ S = 0
        rw [koszulDifferential_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        show sgn j S • D j (if S.erase j = ∅ then x.1 else 0) = 0
        split_ifs
        · rw [(Submodule.mem_iInf _).1 x.2 j, smul_zero]
        · rw [map_zero, smul_zero]))⟩, Subtype.ext (if_pos rfl : (if (∅ : Finset (Fin d)) = ∅ then x.1 else 0) = x.1)⟩⟩

theorem koszul_boundaries_zero_eq_bot : ((kos D h).B 0).submoduleOf ((kos D h).Z 0) = ⊥ := by
  change (⊥ : Submodule R _).comap _ = ⊥
  simp

abbrev SupOperatorRange : Submodule R N := ⨆ j, LinearMap.range (D j)

theorem exists_sum_eq_of_mem_supOperatorRange {x : N} (hx : x ∈ SupOperatorRange D) : ∃ y : Fin d → N, ∑ j, D j (y j) = x := by
  refine Submodule.iSup_induction (motive := fun x => ∃ y : Fin d → N, ∑ j, D j (y j) = x) _ hx
    ?_ ⟨0, by simp⟩ ?_
  · rintro i _ ⟨a, rfl⟩
    refine ⟨Pi.single i a, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by simp [Finset.sum_add_distrib]⟩

theorem B_univ : ∀ {n} {x : (kos D h).X n}, x ∈ (kos D h).B n → x.1 Finset.univ ∈ SupOperatorRange D
  | 0, x, hx => by
    have : x = 0 := (Submodule.mem_bot R).1 hx
    rw [this]; exact zero_mem _
  | n + 1, x, hx => by
    obtain ⟨y, rfl⟩ := hx
    change totalKoszulDifferential D y.1 Finset.univ ∈ SupOperatorRange D
    rw [koszulDifferential_apply]
    exact Submodule.sum_mem _ fun j _ =>
      zsmul_mem (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ _)) _

theorem top_B : ∀ {n} (_ : n = d) (x : (kos D h).X n), x.1 Finset.univ ∈ SupOperatorRange D → x ∈ (kos D h).B n
  | 0, hn, x, hx => by
    subst hn
    have h0 : x.1 Finset.univ = 0 := by
      have : SupOperatorRange D = ⊥ := by simp [SupOperatorRange]
      rw [this] at hx; exact (Submodule.mem_bot R).1 hx
    have : x = 0 := Subtype.ext (funext fun S => by
      rw [Finset.eq_univ_of_forall (s := S) fun i => i.elim0]; exact h0)
    rw [this]; exact zero_mem _
  | n + 1, hn, x, hx => by
    subst hn
    obtain ⟨y, hy⟩ := exists_sum_eq_of_mem_supOperatorRange D hx
    refine ⟨⟨fun S => ∑ j, if S = Finset.univ.erase j then sgn j Finset.univ • y j else 0,
      fun S hS => Finset.sum_eq_zero fun j _ => if_neg fun e => hS (by
        rw [e, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)⟩, ?_⟩
    apply Subtype.ext; funext S
    by_cases hS : S = Finset.univ
    · subst hS
      change totalKoszulDifferential D (fun S => ∑ j, if S = Finset.univ.erase j then sgn j Finset.univ • y j else 0)
        Finset.univ = x.1 Finset.univ
      rw [koszulDifferential_apply, ← hy]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e =>
        hj ((Finset.erase_inj _ (Finset.mem_univ _)).1 e).symm) (by simp), if_pos rfl, map_zsmul,
        sgn_smul_smul]
    · have hc : S.card ≠ n + 1 := fun e => hS (Finset.eq_univ_of_card S (by simp [e]))
      exact (((kos D h).d n _).2 S hc).trans (x.2 S hc).symm

def gd : (kos D h).Z d →ₗ[R] N ⧸ SupOperatorRange D :=
  (SupOperatorRange D).mkQ ∘ₗ LinearMap.proj (φ := fun _ : Finset (Fin d) => N) Finset.univ ∘ₗ
    (KX R d N d).subtype ∘ₗ ((kos D h).Z d).subtype

def ed : (kos D h).H d ≃ₗ[R] N ⧸ SupOperatorRange D :=
  LinearEquiv.ofBijective (Submodule.liftQ _ (gd D h) fun x hx =>
    LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2 (B_univ D h hx)))
    ⟨(injective_iff_map_eq_zero _).2 fun q hq => by
      obtain ⟨z, rfl⟩ := (kos D h).cl_surj d q
      have : z.1.1 Finset.univ ∈ SupOperatorRange D := (Submodule.Quotient.mk_eq_zero _).1 hq
      exact ((kos D h).cl_eq_zero z).2 (top_B D h rfl _ this),
     fun v => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      refine ⟨(kos D h).cl d ⟨⟨fun S => if S = Finset.univ then x else 0, fun S hS =>
        if_neg fun e => hS (by rw [e]; simp)⟩, KX_eq_zero_of_lt (by omega) _⟩, ?_⟩
      change (SupOperatorRange D).mkQ (if Finset.univ = Finset.univ then x else 0) = _
      rw [if_pos rfl]; rfl⟩

end KoszulComparison

theorem kosEnds : T.KosEnds.{u} := by
  intro R _ d N _ _ D h
  refine ⟨fun n hn => ?_, ⟨(Submodule.quotEquivOfEqBot _ (KoszulComparison.koszul_boundaries_zero_eq_bot D h)).trans (KoszulComparison.e0 D h),
    fun z => by
      show (KoszulComparison.e0 D h ((Submodule.quotEquivOfEqBot _ (KoszulComparison.koszul_boundaries_zero_eq_bot D h)) (Submodule.Quotient.mk z))).1 = _
      rw [Submodule.quotEquivOfEqBot_apply_mk]; rfl⟩, ⟨KoszulComparison.ed D h, fun z => rfl⟩⟩
  have : Subsingleton ((kos D h).X n) := ⟨fun a b => (KoszulComparison.KX_eq_zero_of_lt hn a).trans (KoszulComparison.KX_eq_zero_of_lt hn b).symm⟩
  exact ((kos D h).cl_surj n).subsingleton
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {d : ℕ} {N : Type u} [AddCommGroup N] [Module R N]

theorem sgn_pair {i j : Fin d} {S : Finset (Fin d)} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    sgn i (S.erase j) * sgn j (S.erase i) = -(sgn i S * sgn j S) := by
  rw [sgn_erase hj, sgn_erase hi]
  rcases lt_or_gt_of_ne hij with e | e
  · rw [if_neg (not_lt_of_gt e), if_pos e]; ring
  · rw [if_pos e, if_neg (not_lt_of_gt e)]; ring

variable (D : Fin d → Module.End R N) (u : Fin d → Module.End R N)

def hjf (j : Fin d) (φ : Finset (Fin d) → N) (S : Finset (Fin d)) : N :=
  if j ∈ S then 0 else sgn j (insert j S) • u j (φ (insert j S))

def hk (φ : Finset (Fin d) → N) : Finset (Fin d) → N := ∑ j, hjf u j φ

theorem koszul_homotopy_single_identity (hu : ∀ i j, Commute (u i) (D j)) (j : Fin d) (φ : Finset (Fin d) → N) (S) :
    totalKoszulDifferential D (hjf u j φ) S + hjf u j (totalKoszulDifferential D φ) S = D j (u j (φ S)) := by
  by_cases hj : j ∈ S
  · have h1 : hjf u j (totalKoszulDifferential D φ) S = 0 := if_pos hj
    rw [h1, add_zero, koszulDifferential_apply, Finset.sum_eq_single j]
    · change sgn j S • D j (if j ∈ S.erase j then 0 else
        sgn j (insert j (S.erase j)) • u j (φ (insert j (S.erase j)))) = _
      rw [if_neg (Finset.notMem_erase j S), Finset.insert_erase hj, map_zsmul, sgn_smul_smul]
    · intro i _ hij
      change sgn i S • D i (if j ∈ S.erase i then 0 else _) = 0
      rw [if_pos (Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩), map_zero, smul_zero]
    · intro h; exact absurd hj h
  · set S' := insert j S
    have A : totalKoszulDifferential D (hjf u j φ) S =
        ∑ i ∈ S, -(sgn j S' • sgn i S' • u j (D i (φ (S'.erase i)))) := by
      rw [koszulDifferential_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      have h1 : j ∉ S.erase i := fun h' => hj (Finset.mem_of_mem_erase h')
      change sgn i S • D i (if j ∈ S.erase i then 0 else
        sgn j (insert j (S.erase i)) • u j (φ (insert j (S.erase i)))) = _
      rw [if_neg h1, ← Finset.erase_insert_of_ne (Ne.symm hij)]
      have h2 := sgn_pair (S := S') (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self j S) hij
      rw [Finset.erase_insert hj] at h2
      rw [map_zsmul, smul_smul, h2, ← Module.End.mul_apply, ← (hu j i).eq, Module.End.mul_apply,
        neg_smul, smul_smul, mul_comm]
    have B : hjf u j (totalKoszulDifferential D φ) S = u j (D j (φ S)) +
        ∑ i ∈ S, sgn j S' • sgn i S' • u j (D i (φ (S'.erase i))) := by
      change (if j ∈ S then 0 else sgn j S' • u j (totalKoszulDifferential D φ S')) = _
      rw [if_neg hj, koszulDifferential_apply, Finset.sum_insert hj, Finset.erase_insert hj, map_add, smul_add,
        map_zsmul, sgn_smul_smul, map_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
    rw [A, B, Finset.sum_neg_distrib, ← Module.End.mul_apply, (hu j j).eq, Module.End.mul_apply]
    abel

theorem koszul_homotopy_sum_identity (hu : ∀ i j, Commute (u i) (D j)) (φ : Finset (Fin d) → N) (S) :
    totalKoszulDifferential D (hk u φ) S + hk u (totalKoszulDifferential D φ) S = ∑ j, D j (u j (φ S)) := by
  unfold hk
  rw [map_sum, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => koszul_homotopy_single_identity D u hu j φ S

theorem koszulHomotopy_zero (S : Finset (Fin d)) : hk u (0 : Finset (Fin d) → N) S = 0 := by
  unfold hk hjf; simp

theorem hk_mem {m : ℕ} (φ : KX R d N (m + 1)) : hk u φ.1 ∈ KX R d N m := fun S hS => by
  unfold hk
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold hjf
  split_ifs with hj
  · rfl
  · rw [φ.2 _ (by rw [Finset.card_insert_of_notMem hj]; omega), map_zero, smul_zero]

theorem hk_degree_zero_eq_zero (φ : KX R d N 0) : hk u φ.1 = 0 := funext fun S => by
  unfold hk
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold hjf
  split_ifs with hj
  · rfl
  · rw [φ.2 _ (by rw [Finset.card_insert_of_notMem hj]; omega), map_zero, smul_zero]
end KoszulComparison

theorem kosKill : T.KosKill.{u} := by
  intro R _ d N _ _ D u h hu E hE e n x
  obtain ⟨z, rfl⟩ := (kos D h).cl_surj n x
  rw [Cx.Hom.H_cl, Cx.cl_eq_zero]
  have hz : totalKoszulDifferential D z.1.1 = 0 := congrArg Subtype.val (show (kos D h).d n z.1 = 0 from z.2)
  have key : ∀ S, E (z.1.1 S) = totalKoszulDifferential D (KoszulComparison.hk u z.1.1) S := fun S => by
    have := KoszulComparison.koszul_homotopy_sum_identity D u hu z.1.1 S
    rw [hz, KoszulComparison.koszulHomotopy_zero, add_zero] at this
    rw [this, hE, LinearMap.sum_apply]; rfl
  cases n with
  | zero =>
    have : (kosMap h h E e).z 0 z = 0 := Subtype.ext (Subtype.ext (funext fun S => by
      change E (z.1.1 S) = 0
      rw [key, KoszulComparison.hk_degree_zero_eq_zero u z.1, map_zero]; rfl))
    rw [this]; exact zero_mem _
  | succ m =>
    exact ⟨⟨KoszulComparison.hk u z.1.1, KoszulComparison.hk_mem u z.1⟩, Subtype.ext (funext fun S => (key S).symm)⟩
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {d : ℕ} {N : Type u} [AddCommGroup N] [Module R N]
variable (D : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j)) (c : R)
  (hyp : ∀ k x, (∀ i < k, D i x = 0) → ∃ y, (∀ i < k, D i y = 0) ∧ D k y = c • x)

open scoped Classical in
def Ych (k : Fin d) (x : N) : N :=
  if hx : ∀ i < k, D i x = 0 then Classical.choose (hyp k x hx) else 0

theorem Ych_ker (k : Fin d) (x : N) {i : Fin d} (hi : i < k) : D i (Ych D c hyp k x) = 0 := by
  unfold Ych; split_ifs with hx
  · exact (Classical.choose_spec (hyp k x hx)).1 i hi
  · exact map_zero _

theorem Ych_eq (k : Fin d) (x : N) (hx : ∀ i < k, D i x = 0) : D k (Ych D c hyp k x) = c • x := by
  unfold Ych; rw [dif_pos hx]; exact (Classical.choose_spec (hyp k x hx)).2

theorem cyc_ker {n : ℕ} (ψ : (kos D h).X (n + 1)) (hψ : (kos D h).d (n + 1) ψ = 0) (k : Fin d)
    (hs : ∀ S, (∃ i ∈ S, i < k) → ψ.1 S = 0) (S : Finset (Fin d)) (hS : ∀ i ∈ S, k ≤ i)
    (i : Fin d) (hi : i < k) : D i (ψ.1 S) = 0 := by
  have hiS : i ∉ S := fun e => absurd (hS i e) (not_le_of_gt hi)
  have := congrFun (congrArg Subtype.val hψ) (insert i S)
  change totalKoszulDifferential D ψ.1 (insert i S) = 0 at this
  rw [koszulDifferential_apply, Finset.sum_insert hiS, Finset.erase_insert hiS, Finset.sum_eq_zero, add_zero] at this
  · rw [← sgn_smul_smul i (insert i S) (D i (ψ.1 S)), this, smul_zero]
  · intro l hl
    have hli : l ≠ i := fun e => hiS (e ▸ hl)
    rw [hs _ ⟨i, Finset.mem_erase.2 ⟨Ne.symm hli, Finset.mem_insert_self i S⟩, hi⟩, map_zero,
      smul_zero]

include hyp in
theorem reg_step (n : ℕ) : ∀ j m, m + j = d → ∀ ψ : (kos D h).X (n + 1),
    (kos D h).d (n + 1) ψ = 0 → (∀ S, (∃ i : Fin d, i ∈ S ∧ (i : ℕ) < m) → ψ.1 S = 0) →
    c ^ j • ψ ∈ (kos D h).B (n + 1) := by
  intro j
  induction j with
  | zero =>
    intro m hm ψ _ hs
    have : ψ = 0 := Subtype.ext (funext fun S => by
      by_cases hS : S = ∅
      · subst hS; exact ψ.2 ∅ (by simp)
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hS
        exact hs S ⟨i, hi, by omega⟩)
    rw [this, smul_zero]; exact zero_mem _
  | succ j ih =>
    intro m hm ψ hψ hs
    let k : Fin d := ⟨m, by omega⟩
    have hs' : ∀ S, (∃ i ∈ S, i < k) → ψ.1 S = 0 := fun S ⟨i, hi, e⟩ => hs S ⟨i, hi, e⟩
    let β : (kos D h).X n := ⟨fun S => if k ∉ S ∧ (∀ i ∈ S, k < i) ∧ S.card = n then
      Ych D c hyp k (ψ.1 (insert k S)) else 0, fun S hS => if_neg fun hc => hS hc.2.2⟩
    have hnew : ∀ S, (∃ i : Fin d, i ∈ S ∧ (i : ℕ) < m + 1) → (c • ψ - (kos D h).d n β).1 S = 0 := by
      intro S ⟨i, hiS, hi⟩
      show c • ψ.1 S - totalKoszulDifferential D β.1 S = 0
      by_cases ha : ∃ i ∈ S, i < k
      · obtain ⟨i0, hi0S, hi0⟩ := ha
        rw [hs' S ⟨i0, hi0S, hi0⟩, smul_zero, zero_sub, neg_eq_zero, koszulDifferential_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hl : l < k
        · change sgn l S • D l (if _ then _ else 0) = 0
          split_ifs
          · rw [Ych_ker D c hyp k _ hl, smul_zero]
          · rw [map_zero, smul_zero]
        · change sgn l S • D l (if _ then _ else 0) = 0
          rw [if_neg fun hc => ?_, map_zero, smul_zero]
          have hne : i0 ≠ l := fun e => hl (e ▸ hi0)
          exact absurd (hc.2.1 i0 (Finset.mem_erase.2 ⟨hne, hi0S⟩)) (not_lt_of_gt hi0)
      · push Not at ha
        have hkS : k ∈ S := by
          have : i = k := Fin.ext (by
            have := ha i hiS; rw [Fin.le_def] at this; simp only [k] at this ⊢; omega)
          exact this ▸ hiS
        by_cases hc : S.card = n + 1
        · rw [koszulDifferential_apply, Finset.sum_eq_single k]
          · have h1 : sgn k S = 1 := by
              unfold sgn
              rw [Finset.filter_eq_empty_iff.2 fun x hx => not_lt_of_ge (ha x hx)]; simp
            have h2 : k ∉ S.erase k ∧ (∀ i ∈ S.erase k, k < i) ∧ (S.erase k).card = n :=
              ⟨Finset.notMem_erase k S, fun i hi => lt_of_le_of_ne (ha i (Finset.mem_of_mem_erase hi))
                (Ne.symm (Finset.ne_of_mem_erase hi)), by rw [Finset.card_erase_of_mem hkS]; omega⟩
            change c • ψ.1 S - sgn k S • D k (if _ then _ else 0) = 0
            rw [if_pos h2, Finset.insert_erase hkS, h1, one_smul,
              Ych_eq D c hyp k _ (cyc_ker D h ψ hψ k hs' S ha), sub_self]
          · intro l _ hlk
            change sgn l S • D l (if _ then _ else 0) = 0
            rw [if_neg fun hc => hc.1 (Finset.mem_erase.2 ⟨Ne.symm hlk, hkS⟩), map_zero, smul_zero]
          · intro e; exact absurd hkS e
        · rw [ψ.2 S hc, smul_zero, zero_sub, neg_eq_zero]
          exact ((kos D h).d n β).2 S hc
    have hcy : (kos D h).d (n + 1) (c • ψ - (kos D h).d n β) = 0 := by
      rw [map_sub, map_smul, hψ, (kos D h).dd, smul_zero, sub_zero]
    have := ih (m + 1) (by omega) _ hcy hnew
    have e : c ^ (j + 1) • ψ = c ^ j • (c • ψ - (kos D h).d n β) + (kos D h).d n (c ^ j • β) := by
      rw [map_smul, smul_sub, sub_add_cancel, smul_smul, pow_succ]
    rw [e]
    exact Submodule.add_mem _ this (show _ ∈ LinearMap.range ((kos D h).d n) from ⟨_, rfl⟩)
end KoszulComparison

theorem kosReg : T.KosReg.{u} := by
  intro R _ d N _ _ D h c hyp n x
  obtain ⟨z, rfl⟩ := (kos D h).cl_surj (n + 1) x
  rw [← map_smul, Cx.cl_eq_zero]
  exact KoszulComparison.reg_step D h c hyp n d 0 (by omega) z.1 z.2 fun S ⟨i, _, hi⟩ => absurd hi (Nat.not_lt_zero _)
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {d : ℕ} {N : Type u} [AddCommGroup N] [Module R N]

def CommutingEndProd (v : Fin d → Module.End R N) (hv : ∀ i j, Commute (v i) (v j)) (S : Finset (Fin d)) :
    Module.End R N := S.noncommProd v (fun i _ j _ _ => hv i j)

theorem Vp_eq_apply_Vp_erase (v : Fin d → Module.End R N) (hv) {S : Finset (Fin d)} {j : Fin d} (hj : j ∈ S)
    (x : N) : CommutingEndProd v hv S x = v j (CommutingEndProd v hv (S.erase j) x) := by
  rw [← Module.End.mul_apply]
  exact congrArg (fun f : Module.End R N => f x) (Finset.mul_noncommProd_erase S hj v _).symm

theorem Vp_empty_eq_one (v : Fin d → Module.End R N) (hv) : CommutingEndProd v hv ∅ = 1 := Finset.noncommProd_empty _ _

theorem Vp_insert_eq_mul (v : Fin d → Module.End R N) (hv) {S : Finset (Fin d)} {a : Fin d} (ha : a ∉ S) :
    CommutingEndProd v hv (insert a S) = v a * CommutingEndProd v hv S :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

theorem commute_Vp (v : Fin d → Module.End R N) (hv) (S : Finset (Fin d)) (y : Module.End R N)
    (h : ∀ i, Commute y (v i)) : Commute y (CommutingEndProd v hv S) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ => h i

theorem Vp_Vp_eq_pow_card_smul (v w : Fin d → Module.End R N) (hv) (hw) (c : R) (hvw : ∀ i j, Commute (v i) (w j))
    (hc : ∀ j x, v j (w j x) = c • x) (S : Finset (Fin d)) (x : N) :
    CommutingEndProd w hw S (CommutingEndProd v hv S x) = c ^ S.card • x := by
  induction S using Finset.induction_on generalizing x with
  | empty => rw [Vp_empty_eq_one, Vp_empty_eq_one]; simp
  | insert a S ha ih =>
    have e1 : ∀ y, CommutingEndProd w hw S (v a y) = v a (CommutingEndProd w hw S y) := fun y => by
      rw [← Module.End.mul_apply, ← (commute_Vp w hw S (v a) fun i => hvw a i).eq, Module.End.mul_apply]
    have e2 : ∀ y, w a (v a y) = c • y := fun y => by
      rw [← Module.End.mul_apply, ← (hvw a a).eq, Module.End.mul_apply, hc]
    rw [Vp_insert_eq_mul v hv ha, Vp_insert_eq_mul w hw ha, Module.End.mul_apply, Module.End.mul_apply, e1, ih,
      LinearMap.map_smul, LinearMap.map_smul, e2, smul_smul, Finset.card_insert_of_notMem ha, pow_succ]

theorem H_comp {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (g : Cx.Hom (RingHom.id R) K' K)
    (r : R) (hfg : ∀ n x, g.f n (f.f n x) = r • x) (n : ℕ) (y : K.H n) : g.H n (f.H n y) = r • y := by
  obtain ⟨z, rfl⟩ := K.cl_surj n y
  rw [Cx.Hom.H_cl, Cx.Hom.H_cl, ← map_smul]
  exact congrArg _ (Subtype.ext (hfg n z.1))

variable (D v w : Fin d → Module.End R N) (h : ∀ i j, Commute (D i) (D j))
  (hv : ∀ i j, Commute (v i) (v j)) (hw : ∀ i j, Commute (w i) (w j))

def koszulMulProd (n : ℕ) : KX R d N n →ₗ[R] KX R d N n where
  toFun φ := ⟨fun S => CommutingEndProd v hv S (φ.1 S), fun S hS => by
    show CommutingEndProd v hv S (φ.1 S) = 0; rw [φ.2 S hS, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul _ _ _)

def koszulMulPowProd (c : R) (n : ℕ) : KX R d N n →ₗ[R] KX R d N n where
  toFun φ := ⟨fun S => c ^ (d - S.card) • CommutingEndProd w hw S (φ.1 S), fun S hS => by
    show c ^ (d - S.card) • CommutingEndProd w hw S (φ.1 S) = 0; rw [φ.2 S hS, map_zero, smul_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp only [Submodule.coe_add, Pi.add_apply, map_add, smul_add])
  map_smul' _ _ := Subtype.ext (funext fun _ => by
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]; rw [smul_comm])

end KoszulComparison

theorem kosUnit : T.KosUnit.{u} := by
  intro R _ d N _ _ D v w h hv h' c hw hcomm hc
  have hvD : ∀ i j, Commute (v i) (D j) := fun i j => (hcomm i j).1
  have hwD : ∀ i j, Commute (w i) (D j) := fun i j => (hcomm i j).2.1
  have hvw : ∀ i j, Commute (v i) (w j) := fun i j => (hcomm i j).2.2
  let κ : Cx.Hom (RingHom.id R) (kos D h) (kos (fun j => v j * D j) h') :=
    { f := KoszulComparison.koszulMulProd v hv
      comm := fun n x => Subtype.ext (funext fun S => by
        change KoszulComparison.CommutingEndProd v hv S (totalKoszulDifferential D x.1 S) = totalKoszulDifferential (fun j => v j * D j) (fun S => KoszulComparison.CommutingEndProd v hv S (x.1 S)) S
        rw [koszulDifferential_apply, koszulDifferential_apply, map_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_zsmul, KoszulComparison.Vp_eq_apply_Vp_erase v hv hj, Module.End.mul_apply, ← Module.End.mul_apply (D j),
          (KoszulComparison.commute_Vp v hv _ (D j) fun i => (hvD i j).symm).eq, Module.End.mul_apply]) }
  let lam : Cx.Hom (RingHom.id R) (kos (fun j => v j * D j) h') (kos D h) :=
    { f := KoszulComparison.koszulMulPowProd w hw c
      comm := fun n x => Subtype.ext (funext fun S => by
        change c ^ (d - S.card) • KoszulComparison.CommutingEndProd w hw S (totalKoszulDifferential (fun j => v j * D j) x.1 S) =
          totalKoszulDifferential D (fun S => c ^ (d - S.card) • KoszulComparison.CommutingEndProd w hw S (x.1 S)) S
        rw [koszulDifferential_apply, koszulDifferential_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hc1 : d - (S.erase j).card = d - S.card + 1 := by
          have := S.card_le_univ; simp only [Fintype.card_fin] at this
          rw [Finset.card_erase_of_mem hj]; have := Finset.card_pos.2 ⟨j, hj⟩; omega
        have key : ∀ y, KoszulComparison.CommutingEndProd w hw S ((v j * D j) y) = c • D j (KoszulComparison.CommutingEndProd w hw (S.erase j) y) := fun y => by
          rw [KoszulComparison.Vp_eq_apply_Vp_erase w hw hj, Module.End.mul_apply, ← Module.End.mul_apply (KoszulComparison.CommutingEndProd w hw (S.erase j)) (v j),
            ← (KoszulComparison.commute_Vp w hw _ (v j) fun i => hvw j i).eq, Module.End.mul_apply,
            ← Module.End.mul_apply (KoszulComparison.CommutingEndProd w hw (S.erase j)) (D j),
            ← (KoszulComparison.commute_Vp w hw _ (D j) fun i => (hwD i j).symm).eq, Module.End.mul_apply,
            ← Module.End.mul_apply (w j) (v j), ← (hvw j j).eq, Module.End.mul_apply, hc]
        rw [map_zsmul, key, hc1, map_smul, smul_comm (c ^ (d - S.card)) (sgn j S), smul_smul, pow_succ]) }
  have hlk : ∀ n x, lam.f n (κ.f n x) = c ^ d • x := fun n x => Subtype.ext (funext fun S => by
    change c ^ (d - S.card) • KoszulComparison.CommutingEndProd w hw S (KoszulComparison.CommutingEndProd v hv S (x.1 S)) = c ^ d • x.1 S
    rw [KoszulComparison.Vp_Vp_eq_pow_card_smul v w hv hw c hvw hc, smul_smul, ← pow_add]
    have := S.card_le_univ; simp only [Fintype.card_fin] at this
    rw [Nat.sub_add_cancel this])
  have hkl : ∀ n x, κ.f n (lam.f n x) = c ^ d • x := fun n x => Subtype.ext (funext fun S => by
    change KoszulComparison.CommutingEndProd v hv S (c ^ (d - S.card) • KoszulComparison.CommutingEndProd w hw S (x.1 S)) = c ^ d • x.1 S
    rw [map_smul, KoszulComparison.Vp_Vp_eq_pow_card_smul w v hw hv c (fun i j => (hvw j i).symm)
      (fun j x => by rw [← Module.End.mul_apply, ← (hvw j j).eq, Module.End.mul_apply, hc]),
      smul_smul, ← pow_add]
    have := S.card_le_univ; simp only [Fintype.card_fin] at this
    rw [Nat.sub_add_cancel this])
  refine ⟨κ, fun n φ S => rfl, fun n => ⟨fun y hy => ?_, fun z => ⟨lam.H n z, KoszulComparison.H_comp lam κ _ hkl n z⟩⟩⟩
  rw [← KoszulComparison.H_comp κ lam _ hlk n y, hy, map_zero]
end
end PerfectRingCohomology
end
section

open Function Topology
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {Γ : Type} [AddCommGroup Γ] [TopologicalSpace Γ]

theorem ρ_add (N : Sm.{u} R Γ) (a b : Γ) (x : N.N) :
    N.ρ (.ofAdd (a + b)) x = N.ρ (.ofAdd a) (N.ρ (.ofAdd b) x) := by
  rw [ofAdd_add, map_mul, Module.End.mul_apply]

theorem ρ_zero (N : Sm.{u} R Γ) (x : N.N) : N.ρ (.ofAdd 0) x = x := by
  rw [ofAdd_zero, map_one, Module.End.one_apply]

theorem cons_cont {a : ℕ} (c : Γ) : Continuous fun y : Fin a → Γ => (Fin.cons c y : Fin (a + 1) → Γ) :=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_const
    · simpa using continuous_apply j

variable [IsTopologicalAddGroup Γ]

def homExt (N : Sm.{u} R Γ) {a : ℕ} (ψ : LocallyConstant (Fin a → Γ) N.N) (x : Fin (a + 1) → Γ) :
    N.N := N.ρ (.ofAdd (x 0)) (ψ fun i => x i.succ - x 0)

theorem homExt_lc (N : Sm.{u} R Γ) {a : ℕ} (ψ : LocallyConstant (Fin a → Γ) N.N) :
    IsLocallyConstant (homExt N ψ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Continuous fun y : Fin (a + 1) → Γ => fun i : Fin a => y i.succ - y 0 :=
    continuous_pi fun i => (continuous_apply _).sub (continuous_apply _)
  have h1 : ∀ᶠ y in 𝓝 x, ψ (fun i => y i.succ - y 0) = ψ (fun i => x i.succ - x 0) :=
    ht.continuousAt.preimage_mem_nhds ((ψ.isLocallyConstant.isOpen_fiber _).mem_nhds rfl)
  have hc : Continuous fun y : Fin (a + 1) → Γ => y 0 - x 0 := (continuous_apply _).sub continuous_const
  have h2 : ∀ᶠ y in 𝓝 x, N.ρ (.ofAdd (y 0 - x 0)) (ψ fun i => x i.succ - x 0) =
      ψ fun i => x i.succ - x 0 :=
    hc.continuousAt.preimage_mem_nhds ((N.sm _).mem_nhds (by
      show N.ρ (.ofAdd (x 0 - x 0)) _ = _; rw [sub_self, ρ_zero]))
  filter_upwards [h1, h2] with y e1 e2
  unfold homExt
  rw [e1, show y 0 = x 0 + (y 0 - x 0) by abel, ρ_add, e2]

def homogeneousInhomogeneousEquiv (N : Sm.{u} R Γ) (a : ℕ) : N.HomogeneousLocallyConstantCochains a ≃ₗ[R] LocallyConstant (Fin a → Γ) N.N where
  toFun φ := φ.1.comap ⟨fun y => Fin.cons 0 y, cons_cont 0⟩
  map_add' _ _ := LocallyConstant.ext fun _ => rfl
  map_smul' _ _ := LocallyConstant.ext fun _ => rfl
  invFun ψ := ⟨⟨homExt N ψ, homExt_lc N ψ⟩, fun g y => by
    show N.ρ _ _ = N.ρ _ (N.ρ _ _)
    rw [← ρ_add]
    congr 2
    funext i
    simp [add_sub_add_left_eq_sub]⟩
  left_inv φ := Subtype.ext (LocallyConstant.ext fun x => by
    show N.ρ (.ofAdd (x 0)) (φ.1 (Fin.cons 0 fun i => x i.succ - x 0)) = φ.1 x
    rw [← φ.2]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp)
  right_inv ψ := LocallyConstant.ext fun y => by
    show N.ρ (.ofAdd ((Fin.cons 0 y : Fin (a + 1) → Γ) 0))
      (ψ fun i => (Fin.cons 0 y : Fin (a + 1) → Γ) i.succ - (Fin.cons 0 y : Fin (a + 1) → Γ) 0) = ψ y
    simp [ρ_zero]

theorem homogeneousInhomogeneousEquiv_apply (N : Sm.{u} R Γ) (a : ℕ) (φ : N.HomogeneousLocallyConstantCochains a) (y : Fin a → Γ) :
    homogeneousInhomogeneousEquiv N a φ y = φ.1 (Fin.cons 0 y) := rfl
end KoszulComparison

theorem contInh : T.HomogeneousEqInhomogeneousCochains.{u} := fun _ _ _ _ _ N a => ⟨KoszulComparison.homogeneousInhomogeneousEquiv N a, fun _ _ => rfl⟩
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]

theorem cochainToKoszul_succ (q : ℕ) (S : Finset (Fin d)) (φ : (Fin (q + 2) → Fin d → ℤ_[p]) → M) :
    kv (q + 1) S φ = ∑ j ∈ S, sgn j S •
      kv q (S.erase j) fun y => φ (Fin.cons 0 fun i => Pi.single j 1 + y i) := rfl

theorem cochainToKoszul_zero (S : Finset (Fin d)) (φ : (Fin 1 → Fin d → ℤ_[p]) → M) :
    kv 0 S φ = if S = ∅ then φ 0 else 0 := rfl

theorem cochainToKoszul_map {M' : Type*} [AddCommGroup M'] (f : M →+ M') : ∀ (q : ℕ) (S : Finset (Fin d))
    (φ : (Fin (q + 1) → Fin d → ℤ_[p]) → M), kv q S (fun y => f (φ y)) = f (kv q S φ)
  | 0, S, φ => by rw [cochainToKoszul_zero, cochainToKoszul_zero]; split_ifs <;> simp
  | q + 1, S, φ => by
    rw [cochainToKoszul_succ, cochainToKoszul_succ, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [cochainToKoszul_map f q, map_zsmul]

theorem cochainToKoszul_add : ∀ (q : ℕ) (S : Finset (Fin d)) (φ ψ : (Fin (q + 1) → Fin d → ℤ_[p]) → M),
    kv q S (φ + ψ) = kv q S φ + kv q S ψ
  | 0, S, φ, ψ => by rw [cochainToKoszul_zero, cochainToKoszul_zero, cochainToKoszul_zero]; split_ifs <;> simp
  | q + 1, S, φ, ψ => by
    rw [cochainToKoszul_succ, cochainToKoszul_succ, cochainToKoszul_succ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← smul_add, ← cochainToKoszul_add q]; rfl

theorem kv_map_sub (q : ℕ) (S : Finset (Fin d)) (φ ψ : (Fin (q + 1) → Fin d → ℤ_[p]) → M) :
    kv q S (φ - ψ) = kv q S φ - kv q S ψ := by
  rw [sub_eq_add_neg, cochainToKoszul_add, sub_eq_add_neg]
  congr 1
  exact cochainToKoszul_map (-AddMonoidHom.id M) q S ψ

theorem kv_eq_zero_of_card_ne : ∀ (q : ℕ) (S : Finset (Fin d)) (φ : (Fin (q + 1) → Fin d → ℤ_[p]) → M),
    S.card ≠ q → kv q S φ = 0
  | 0, S, φ, h => by rw [cochainToKoszul_zero, if_neg (by simpa using h)]
  | q + 1, S, φ, h => by
    rw [cochainToKoszul_succ]
    exact Finset.sum_eq_zero fun j hj => by
      have := Finset.card_pos.2 ⟨j, hj⟩
      rw [kv_eq_zero_of_card_ne q _ _ (by rw [Finset.card_erase_of_mem hj]; omega), smul_zero]

def δf {G : Type*} (m : ℕ) (ψ : (Fin m → G) → M) (x : Fin (m + 1) → G) : M :=
  ∑ i : Fin (m + 1), (-1 : ℤ) ^ (i : ℕ) • ψ (x ∘ i.succAbove)

def CochainConeInDirection (j : Fin d) {m : ℕ} (φ : (Fin (m + 1) → Fin d → ℤ_[p]) → M) (y : Fin m → Fin d → ℤ_[p]) : M :=
  φ (Fin.cons 0 fun i => Pi.single j 1 + y i)

def τe (j : Fin d) {m : ℕ} (φ : (Fin m → Fin d → ℤ_[p]) → M) (y : Fin m → Fin d → ℤ_[p]) : M :=
  φ fun i => Pi.single j 1 + y i

theorem C_δ (j : Fin d) {m : ℕ} (φ : (Fin (m + 1) → Fin d → ℤ_[p]) → M) :
    CochainConeInDirection j (δf (m + 1) φ) = τe j φ - δf m (CochainConeInDirection j φ) := by
  funext y
  simp only [CochainConeInDirection, τe, δf, Pi.sub_apply]
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons 0 fun i => Pi.single j 1 + y i : Fin (m + 2) → Fin d → ℤ_[p]) ∘
      (0 : Fin (m + 2)).succAbove = fun i => Pi.single j 1 + y i := by
    funext i; simp
  have hs : ∀ i' : Fin (m + 1), (Fin.cons 0 fun i => Pi.single j 1 + y i : Fin (m + 2) → Fin d → ℤ_[p]) ∘
      i'.succ.succAbove = Fin.cons 0 fun i => Pi.single j 1 + (y ∘ i'.succAbove) i := by
    intro i'; funext k; refine Fin.cases ?_ (fun k' => ?_) k
    · simp
    · simp [Fin.succ_succAbove_succ]
  simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem sgn_swap {i j : Fin d} {S : Finset (Fin d)} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    sgn j S * sgn i (S.erase j) = -(sgn i S * sgn j (S.erase i)) := by
  rw [sgn_erase hj, sgn_erase hi]
  rcases lt_or_gt_of_ne hij with e | e
  · rw [if_neg (not_lt_of_gt e), if_pos e]; ring
  · rw [if_pos e, if_neg (not_lt_of_gt e)]; ring

theorem pair_zero (S : Finset (Fin d)) (H : Fin d → Fin d → M)
    (hH : ∀ i j, i ∈ S → j ∈ S → i ≠ j → H j i + H i j = 0) : ∑ j ∈ S, ∑ i ∈ S.erase j, H j i = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hH i j hx.2.2 hx.1 hx.2.1
  · rintro ⟨j, i⟩ hx _ e
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst e)
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, fun e => hx.2.1 e.symm, hx.1⟩

theorem Q0 (T : Finset (Fin d)) (j : Fin d) (φ : (Fin 1 → Fin d → ℤ_[p]) → M) :
    kv 0 T (δf 0 (CochainConeInDirection j φ)) = kv 0 T φ := by
  rw [cochainToKoszul_zero, cochainToKoszul_zero]
  congr 1
  simp only [δf, CochainConeInDirection]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  congr 1
  funext i
  refine Fin.cases ?_ (fun k => k.elim0) i
  simp

theorem kv_coboundary_succ (m : ℕ) (hQ : ∀ S (φ : (Fin (m + 1) → Fin d → ℤ_[p]) → M),
    ∑ j ∈ S, sgn j S • kv m (S.erase j) (δf m (CochainConeInDirection j φ)) = ∑ j ∈ S, sgn j S • kv m (S.erase j) φ)
    (S : Finset (Fin d)) (φ : (Fin (m + 1) → Fin d → ℤ_[p]) → M) :
    kv (m + 1) S (δf (m + 1) φ) = ∑ j ∈ S, sgn j S • (kv m (S.erase j) (τe j φ) - kv m (S.erase j) φ) := by
  show ∑ j ∈ S, sgn j S • kv m (S.erase j) (CochainConeInDirection j (δf (m + 1) φ)) = _
  simp only [C_δ, kv_map_sub, smul_sub, Finset.sum_sub_distrib, hQ]

theorem Q_succ (q : ℕ) (ih : ∀ S (φ : (Fin (q + 1) → Fin d → ℤ_[p]) → M), kv (q + 1) S (δf (q + 1) φ) =
      ∑ j ∈ S, sgn j S • (kv q (S.erase j) (τe j φ) - kv q (S.erase j) φ))
    (S : Finset (Fin d)) (φ : (Fin (q + 2) → Fin d → ℤ_[p]) → M) :
    ∑ j ∈ S, sgn j S • kv (q + 1) (S.erase j) (δf (q + 1) (CochainConeInDirection j φ)) =
      ∑ j ∈ S, sgn j S • kv (q + 1) (S.erase j) φ := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have : ∀ j ∈ S, sgn j S • kv (q + 1) (S.erase j) (δf (q + 1) (CochainConeInDirection j φ)) -
      sgn j S • kv (q + 1) (S.erase j) φ = ∑ i ∈ S.erase j, (sgn j S * sgn i (S.erase j)) •
        (kv q ((S.erase j).erase i) (τe i (CochainConeInDirection j φ)) - kv q ((S.erase j).erase i) (CochainConeInDirection j φ) -
          kv q ((S.erase j).erase i) (CochainConeInDirection i φ)) := by
    intro j _
    rw [ih, cochainToKoszul_succ, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_sub, smul_smul]; rfl
  rw [Finset.sum_congr rfl this]
  refine pair_zero S _ fun i j hi hj hij => ?_
  have hT : (S.erase i).erase j = (S.erase j).erase i := Finset.erase_right_comm
  have hA : τe j (CochainConeInDirection i φ) = τe i (CochainConeInDirection j φ) := funext fun y => by
    simp only [τe, CochainConeInDirection]; congr 2; funext k; exact add_left_comm _ _ _
  rw [sgn_swap hi hj hij, hT, hA, neg_smul, neg_add_eq_zero]
  congr 1; abel

theorem cochainToKoszul_coboundary (q : ℕ) : ∀ (S : Finset (Fin d)) (φ : (Fin (q + 1) → Fin d → ℤ_[p]) → M),
    kv (q + 1) S (δf (q + 1) φ) = ∑ j ∈ S, sgn j S • (kv q (S.erase j) (τe j φ) - kv q (S.erase j) φ) := by
  induction q with
  | zero => exact kv_coboundary_succ 0 fun S φ => Finset.sum_congr rfl fun j _ => by rw [Q0]
  | succ q ih => exact kv_coboundary_succ (q + 1) (Q_succ q ih)
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem cont_d_apply (N : Sm.{u} R (Fin d → ℤ_[p])) (q : ℕ) (φ : N.HomogeneousLocallyConstantCochains q)
    (y : Fin (q + 2) → Fin d → ℤ_[p]) : ((N.cont).d q φ).1 y = δf (q + 1) (⇑φ.1) y := by
  show ((Cx.alt (fun a => N.HomogeneousLocallyConstantCochains a) N.F N.ff).d q φ).1 y = _
  rw [Cx.alt_d, Submodule.coe_sum]
  exact (map_sum (LocallyConstant.evalAddMonoidHom (Y := N.N) y) _ _).trans
    (Finset.sum_congr rfl fun i _ => rfl)

theorem τe_hom (N : Sm.{u} R (Fin d → ℤ_[p])) {q : ℕ} (φ : N.HomogeneousLocallyConstantCochains q) (j : Fin d) :
    τe j ⇑φ.1 = fun y => N.ρ (.ofAdd (Pi.single j 1)) (φ.1 y) := funext fun y => φ.2 _ y

theorem D_apply (N : Sm.{u} R (Fin d → ℤ_[p])) (j : Fin d) (x : N.N) :
    N.D j x = N.ρ (.ofAdd (Pi.single j 1)) x - x := rfl

def cochainToKoszulMap (N : Sm.{u} R (Fin d → ℤ_[p])) (q : ℕ) : N.HomogeneousLocallyConstantCochains q →ₗ[R] KX R d N.N q where
  toFun φ := ⟨fun S => kv q S φ.1, fun S hS => kv_eq_zero_of_card_ne q S _ hS⟩
  map_add' φ ψ := Subtype.ext (funext fun S => cochainToKoszul_add q S φ.1 ψ.1)
  map_smul' c φ := Subtype.ext (funext fun S =>
    cochainToKoszul_map (DistribSMul.toAddMonoidHom N.N c) q S φ.1)

def cochainToKoszulHom (N : Sm.{u} R (Fin d → ℤ_[p])) : Cx.Hom (RingHom.id R) N.cont N.kos where
  f := cochainToKoszulMap N
  comm q φ := Subtype.ext (funext fun S => by
    change kv (q + 1) S ((N.cont).d q φ).1 = totalKoszulDifferential N.D (fun S => kv q S φ.1) S
    rw [show ⇑((N.cont).d q φ).1 = δf (q + 1) ⇑φ.1 from funext (cont_d_apply N q φ), cochainToKoszul_coboundary, koszulDifferential_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show τe j ⇑φ.1 = fun y => N.ρ (.ofAdd (Pi.single j 1)) (φ.1 y) from funext fun y => φ.2 _ y,
      D_apply]
    congr 2
    exact cochainToKoszul_map (N.ρ (.ofAdd (Pi.single j 1))).toAddMonoidHom q _ _)

theorem cochainToKoszulHom_f (N : Sm.{u} R (Fin d → ℤ_[p])) (q : ℕ) (φ : N.HomogeneousLocallyConstantCochains q) (S : Finset (Fin d)) :
    ((cochainToKoszulHom N).f q φ).1 S = kv q S φ.1 := rfl

theorem D_map {N N' : Sm.{u} R (Fin d → ℤ_[p])} (f : N.N →ₗ[R] N'.N)
    (e : ∀ g x, f (N.ρ g x) = N'.ρ g (f x)) (j : Fin d) (x : N.N) : f (N.D j x) = N'.D j (f x) := by
  rw [D_apply, D_apply, map_sub, e]

theorem cochainToKoszulHom_naturality {N N' : Sm.{u} R (Fin d → ℤ_[p])} (f : N.N →ₗ[R] N'.N)
    (e : ∀ g x, f (N.ρ g x) = N'.ρ g (f x)) (q : ℕ) (φ : N.HomogeneousLocallyConstantCochains q) :
    (cochainToKoszulHom N').f q ((Sm.contMap f e).f q φ) =
      (kosMap N.D_comm N'.D_comm f (D_map f e)).f q ((cochainToKoszulHom N).f q φ) :=
  Subtype.ext (funext fun S => cochainToKoszul_map f.toAddMonoidHom q S φ.1)

def stab (N : Sm.{u} R (Fin d → ℤ_[p])) (v : N.N) : AddSubgroup (Fin d → ℤ_[p]) where
  carrier := {g | N.ρ (.ofAdd g) v = v}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [ρ_add, hb, ha]
  zero_mem' := ρ_zero N v
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← ρ_add, neg_add_cancel, ρ_zero]

theorem stab_all (N : Sm.{u} R (Fin d → ℤ_[p])) (v : N.N) (hv : ∀ j, N.D j v = 0)
    (g : Fin d → ℤ_[p]) : N.ρ (.ofAdd g) v = v := by
  have hj : ∀ j, Pi.single j 1 ∈ stab N v := fun j => sub_eq_zero.1 (hv j)
  have hZ : ∀ z : Fin d → ℤ, (fun i => ((z i : ℤ) : ℤ_[p])) ∈ stab N v := by
    intro z
    have : (fun i => ((z i : ℤ) : ℤ_[p])) = ∑ j, z j • (Pi.single j 1 : Fin d → ℤ_[p]) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ (hj j) _
  have hD : DenseRange (Pi.map fun _ : Fin d => (Int.cast : ℤ → ℤ_[p])) :=
    DenseRange.piMap fun _ => PadicInt.denseRange_intCast
  have hO : IsOpen {x : Fin d → ℤ_[p] | x - g ∈ stab N v} :=
    (N.sm v).preimage (continuous_id.sub continuous_const)
  obtain ⟨z, hz⟩ := hD.exists_mem_open hO ⟨g, by simp only [Set.mem_ofPred_eq, sub_self]; exact zero_mem _⟩
  have := sub_mem (hZ z) hz
  have e : (fun i => ((z i : ℤ) : ℤ_[p])) - (Pi.map (fun _ => (Int.cast : ℤ → ℤ_[p])) z - g) = g := by
    rw [show Pi.map (fun _ => (Int.cast : ℤ → ℤ_[p])) z = fun i => ((z i : ℤ) : ℤ_[p]) from rfl,
      sub_sub_cancel]
  rw [e] at this; exact this

theorem cochainToKoszulHom_H_zero_bijective (N : Sm.{u} R (Fin d → ℤ_[p])) : Bijective ((cochainToKoszulHom N).H 0) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (N.cont).cl_surj 0 x
    rw [Cx.Hom.H_cl, Cx.cl_eq_zero] at hx
    have hx' : ((cochainToKoszulHom N).z 0 z).1 = 0 := hx
    have h0 : kv 0 ∅ z.1.1 = 0 := congrFun (congrArg Subtype.val hx') ∅
    rw [cochainToKoszul_zero, if_pos rfl] at h0
    rw [Cx.cl_eq_zero]
    have : z.1 = 0 := Subtype.ext (LocallyConstant.ext fun x => by
      have e := z.1.2 (x 0) 0
      have hx0 : (fun i : Fin 1 => x 0 + (0 : Fin 1 → Fin d → ℤ_[p]) i) = x := by
        funext i; rw [Subsingleton.elim i 0]; simp
      rw [hx0] at e
      rw [e]
      change N.ρ _ (z.1.1 0) = 0
      rw [h0, map_zero])
    rw [this]; exact zero_mem _
  · intro x
    obtain ⟨w, rfl⟩ := (N.kos).cl_surj 0 x
    have hv : ∀ j, N.D j (w.1.1 ∅) = 0 := z0 N.D N.D_comm w
    let φ : N.HomogeneousLocallyConstantCochains 0 := (homogeneousInhomogeneousEquiv N 0).symm (LocallyConstant.const _ (w.1.1 ∅))
    have hφ : ∀ y, φ.1 y = w.1.1 ∅ := fun y => stab_all N _ hv _
    have hcy : φ ∈ (N.cont).Z 0 := Subtype.ext (LocallyConstant.ext fun y => by
      rw [cont_d_apply]
      simp [δf, Fin.sum_univ_two, hφ]
      rfl)
    refine ⟨(N.cont).cl 0 ⟨φ, hcy⟩, ?_⟩
    rw [Cx.Hom.H_cl]
    congr 1
    refine Subtype.ext (Subtype.ext (funext fun S => ?_))
    change kv 0 S φ.1 = w.1.1 S
    rw [cochainToKoszul_zero]
    split_ifs with hS
    · subst hS; exact hφ 0
    · exact (w.1.2 S (by simpa using hS)).symm
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {R : Type} [CommRing R] {K₁ K₂ K₃ : Cx.{u} R}
  (i : Cx.Hom (RingHom.id R) K₁ K₂) (π : Cx.Hom (RingHom.id R) K₂ K₃)

structure DegreewiseShortExact : Prop where
  inj : ∀ n, Injective (i.f n)
  ex : ∀ n y, π.f n y = 0 → ∃ x, i.f n x = y
  surj : ∀ n, Surjective (π.f n)
  comp : ∀ n x, π.f n (i.f n x) = 0

def Rel (q : ℕ) (z : K₃.X q) (x : K₁.X (q + 1)) : Prop :=
  ∃ y, π.f q y = z ∧ K₂.d q y = i.f (q + 1) x

variable {i π}

theorem Rel_sub {q : ℕ} {z z' : K₃.X q} {x x' : K₁.X (q + 1)} (h : Rel i π q z x)
    (h' : Rel i π q z' x') : Rel i π q (z - z') (x - x') := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨y', hy', ey'⟩ := h'
  exact ⟨y - y', by rw [map_sub, hy, hy'], by rw [map_sub, map_sub, ey, ey']⟩

theorem B_lift (h : DegreewiseShortExact i π) : ∀ {q : ℕ} {b : K₃.X q}, b ∈ K₃.B q → ∃ s ∈ K₂.B q, π.f q s = b
  | 0, b, hb => ⟨0, zero_mem _, by rw [map_zero, show b = 0 from hb]⟩
  | q + 1, b, hb => by
    obtain ⟨t, rfl⟩ := hb
    obtain ⟨s, rfl⟩ := h.surj q t
    exact ⟨K₂.d q s, ⟨s, rfl⟩, π.comm q s⟩

theorem Rel_ex (h : DegreewiseShortExact i π) {q : ℕ} (z : K₃.X q) (hz : K₃.d q z = 0) :
    ∃ x, Rel i π q z x ∧ K₁.d (q + 1) x = 0 := by
  obtain ⟨y, rfl⟩ := h.surj q z
  obtain ⟨x, hx⟩ := h.ex (q + 1) (K₂.d q y) (by rw [π.comm, hz])
  refine ⟨x, ⟨y, rfl, hx.symm⟩, h.inj (q + 2) ?_⟩
  rw [i.comm, hx, K₂.dd, map_zero]

theorem Rel_A (h : DegreewiseShortExact i π) {q : ℕ} (x : K₁.X (q + 1)) (hx : i.f (q + 1) x ∈ K₂.B (q + 1)) :
    ∃ z, K₃.d q z = 0 ∧ Rel i π q z x := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨π.f q y, ?_, ⟨y, rfl, hy⟩⟩
  rw [← π.comm, hy, h.comp]

theorem Rel_B (h : DegreewiseShortExact i π) {q : ℕ} {z : K₃.X q} {x : K₁.X (q + 1)} (hR : Rel i π q z x)
    (hx : x ∈ K₁.B (q + 1)) : ∃ c, K₂.d q c = 0 ∧ π.f q c = z := by
  obtain ⟨y, hy, ey⟩ := hR
  obtain ⟨w, rfl⟩ := hx
  refine ⟨y - i.f q w, ?_, by rw [map_sub, hy, h.comp, sub_zero]⟩
  rw [map_sub, ey, i.comm, sub_self]

theorem Rel_C (h : DegreewiseShortExact i π) {q : ℕ} {z : K₃.X q} {x : K₁.X (q + 1)} (hR : Rel i π q z x)
    (c : K₂.X q) (hc : K₂.d q c = 0) (hzc : z - π.f q c ∈ K₃.B q) : x ∈ K₁.B (q + 1) := by
  obtain ⟨y, hy, ey⟩ := hR
  obtain ⟨s, hs, es⟩ := B_lift h hzc
  obtain ⟨w, hw⟩ := h.ex q (y - c - s) (by rw [map_sub, map_sub, hy, es, sub_self])
  refine ⟨w, h.inj (q + 1) ?_⟩
  have hds : K₂.d q s = 0 := K₂.B_le q hs
  rw [i.comm, hw, map_sub, map_sub, ey, hc, hds, sub_zero, sub_zero]

theorem Rel_nat {L₁ L₂ L₃ : Cx.{u} R} {i' : Cx.Hom (RingHom.id R) L₁ L₂}
    {π' : Cx.Hom (RingHom.id R) L₂ L₃} (κ₁ : Cx.Hom (RingHom.id R) K₁ L₁)
    (κ₂ : Cx.Hom (RingHom.id R) K₂ L₂) (κ₃ : Cx.Hom (RingHom.id R) K₃ L₃)
    (h₁ : ∀ n x, κ₂.f n (i.f n x) = i'.f n (κ₁.f n x)) (h₂ : ∀ n x, κ₃.f n (π.f n x) = π'.f n (κ₂.f n x))
    {q : ℕ} {z : K₃.X q} {x : K₁.X (q + 1)} (hR : Rel i π q z x) :
    Rel i' π' q (κ₃.f q z) (κ₁.f (q + 1) x) := by
  obtain ⟨y, hy, ey⟩ := hR
  exact ⟨κ₂.f q y, by rw [← h₂, hy], by rw [← κ₂.comm, ey, h₁]⟩

def CocycleInjective {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (n : ℕ) : Prop :=
  ∀ x, K.d n x = 0 → f.f n x ∈ K'.B n → x ∈ K.B n

def CocycleSurjective {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (n : ℕ) : Prop :=
  ∀ x', K'.d n x' = 0 → ∃ x, K.d n x = 0 ∧ x' - f.f n x ∈ K'.B n

theorem bij_of {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (n : ℕ) (hi : CocycleInjective f n)
    (hs : CocycleSurjective f n) : Bijective (f.H n) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := K.cl_surj n x
    rw [Cx.Hom.H_cl, Cx.cl_eq_zero] at hx
    exact (K.cl_eq_zero z).2 (hi z.1 z.2 hx)
  · intro x'
    obtain ⟨z', rfl⟩ := K'.cl_surj n x'
    obtain ⟨x, hx, e⟩ := hs z'.1 z'.2
    refine ⟨K.cl n ⟨x, hx⟩, ?_⟩
    rw [Cx.Hom.H_cl, eq_comm, ← sub_eq_zero, ← map_sub, Cx.cl_eq_zero]
    exact e

theorem cocycleInjective_of_injective {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (n : ℕ)
    (hb : Injective (f.H n)) : CocycleInjective f n := fun x hx hf => by
  have : f.H n (K.cl n ⟨x, hx⟩) = 0 := by rw [Cx.Hom.H_cl, Cx.cl_eq_zero]; exact hf
  exact (K.cl_eq_zero ⟨x, hx⟩).1 ((injective_iff_map_eq_zero _).1 hb _ this)

theorem cocycleSurjective_of_surjective {K K' : Cx.{u} R} (f : Cx.Hom (RingHom.id R) K K') (n : ℕ)
    (hb : Surjective (f.H n)) : CocycleSurjective f n := fun x' hx' => by
  obtain ⟨y, hy⟩ := hb (K'.cl n ⟨x', hx'⟩)
  obtain ⟨z, rfl⟩ := K.cl_surj n y
  refine ⟨z.1, z.2, ?_⟩
  rw [Cx.Hom.H_cl, eq_comm, ← sub_eq_zero, ← map_sub, Cx.cl_eq_zero] at hy
  exact hy
end KoszulComparison
end
end PerfectRingCohomology
end
section

open Function Topology
universe u
namespace PerfectRingCohomology
noncomputable section
namespace KoszulComparison
variable {p d : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

theorem tube {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (F : X × Y → Z) (hF : IsLocallyConstant F) (x₀ : X) : ∀ᶠ x in 𝓝 x₀, ∀ y, F (x, y) = F (x₀, y) := by
  have := (isCompact_univ : IsCompact (Set.univ : Set Y)).eventually_forall_of_forall_eventually
    (x₀ := x₀) (P := fun x y => F (x, y) = F (x₀, y)) fun y _ => by
      have h1 : ∀ᶠ z in 𝓝 (x₀, y), F z = F (x₀, y) := (hF.isOpen_fiber _).mem_nhds rfl
      have h2 : ∀ᶠ z in 𝓝 (x₀, y), F (x₀, z.2) = F (x₀, y) :=
        (continuous_const.prodMk continuous_snd).continuousAt.preimage_mem_nhds
          ((hF.isOpen_fiber _).mem_nhds rfl)
      filter_upwards [h1, h2] with z e1 e2
      exact e1.trans e2.symm
  filter_upwards [this] with x hx y
  exact hx y (Set.mem_univ _)

def trI (M : Type u) [AddCommGroup M] [Module R M] (g : Fin d → ℤ_[p]) :
    LocallyConstant (Fin d → ℤ_[p]) M →ₗ[R] LocallyConstant (Fin d → ℤ_[p]) M :=
  LocallyConstant.comapₗ R ⟨fun x => x + g, continuous_id.add continuous_const⟩

theorem translateLocallyConstant_apply (M : Type u) [AddCommGroup M] [Module R M] (g : Fin d → ℤ_[p])
    (f : LocallyConstant (Fin d → ℤ_[p]) M) (x : Fin d → ℤ_[p]) : trI (R := R) M g f x = f (x + g) := rfl

abbrev ind (N : Sm.{u} R (Fin d → ℤ_[p])) : Sm.{u} R (Fin d → ℤ_[p]) where
  N := LocallyConstant (Fin d → ℤ_[p]) N.N
  ρ := { toFun := fun g => trI N.N g.toAdd
         map_one' := LinearMap.ext fun f => LocallyConstant.ext fun x => by
           show f (x + Multiplicative.toAdd 1) = f x
           rw [toAdd_one, add_zero]
         map_mul' := fun a b => LinearMap.ext fun f => LocallyConstant.ext fun x => by
           show f (x + Multiplicative.toAdd (a * b)) = f (x + Multiplicative.toAdd a + Multiplicative.toAdd b)
           rw [toAdd_mul, add_assoc] }
  sm f := isOpen_iff_mem_nhds.2 fun g₀ hg₀ => by
    have := tube (fun z : (Fin d → ℤ_[p]) × (Fin d → ℤ_[p]) => f (z.2 + z.1))
      (f.isLocallyConstant.comp_continuous (continuous_snd.add continuous_fst)) g₀
    filter_upwards [this] with g hg
    refine LocallyConstant.ext fun x => ?_
    show f (x + g) = f x
    have e : f (x + g₀) = f x := congrArg (fun v : LocallyConstant (Fin d → ℤ_[p]) N.N => v x) hg₀
    exact (hg x).trans e

theorem ind_ρ (N : Sm.{u} R (Fin d → ℤ_[p])) (g : Fin d → ℤ_[p]) (f : LocallyConstant (Fin d → ℤ_[p]) N.N)
    (x : Fin d → ℤ_[p]) : (ind N).ρ (.ofAdd g) f x = f (x + g) := rfl

theorem orbit_lc (N : Sm.{u} R (Fin d → ℤ_[p])) (n : N.N) :
    IsLocallyConstant fun x : Fin d → ℤ_[p] => N.ρ (.ofAdd x) n := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x₀
  have : ∀ᶠ x in 𝓝 x₀, N.ρ (.ofAdd (x - x₀)) n = n :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds ((N.sm n).mem_nhds (by
      show N.ρ (.ofAdd (x₀ - x₀)) n = n; rw [sub_self, ρ_zero]))
  filter_upwards [this] with x hx
  rw [show x = x₀ + (x - x₀) by abel, ρ_add, hx]

def iota (N : Sm.{u} R (Fin d → ℤ_[p])) : N.N →ₗ[R] LocallyConstant (Fin d → ℤ_[p]) N.N where
  toFun n := ⟨fun x => N.ρ (.ofAdd x) n, orbit_lc N n⟩
  map_add' a b := LocallyConstant.ext fun _ => by
    show N.ρ _ (a + b) = N.ρ _ a + N.ρ _ b
    exact map_add _ _ _
  map_smul' c n := LocallyConstant.ext fun x => by
    show N.ρ _ (c • n) = c • N.ρ _ n
    exact map_smul _ _ _

theorem iota_apply (N : Sm.{u} R (Fin d → ℤ_[p])) (n : N.N) (x : Fin d → ℤ_[p]) :
    iota N n x = N.ρ (.ofAdd x) n := rfl

theorem iota_inj (N : Sm.{u} R (Fin d → ℤ_[p])) : Injective (iota N) := fun a b e => by
  have := congrArg (fun v : LocallyConstant (Fin d → ℤ_[p]) N.N => v 0) e
  simp only [iota_apply, ρ_zero] at this
  exact this

theorem iota_eqv (N : Sm.{u} R (Fin d → ℤ_[p])) (g : Multiplicative (Fin d → ℤ_[p])) (n : N.N) :
    iota N (N.ρ g n) = (ind N).ρ g (iota N n) := LocallyConstant.ext fun x => by
  show N.ρ (.ofAdd x) (N.ρ g n) = N.ρ (.ofAdd (x + g.toAdd)) n
  rw [ρ_add]; rfl

abbrev smoothModuleQuotient (M : Sm.{u} R (Fin d → ℤ_[p])) (P : Submodule R M.N) (hP : ∀ g, ∀ x ∈ P, M.ρ g x ∈ P) :
    Sm.{u} R (Fin d → ℤ_[p]) where
  N := M.N ⧸ P
  ρ := { toFun := fun g => P.mapQ P (M.ρ g) fun x hx => hP g x hx
         map_one' := LinearMap.ext fun y => by
           obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P y
           simp
         map_mul' := fun a b => LinearMap.ext fun y => by
           obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P y
           simp }
  sm y := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective P y
    refine isOpen_iff_mem_nhds.2 fun g₀ hg₀ => Filter.mem_of_superset
      ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds ((M.sm x).mem_nhds (by
        show M.ρ (.ofAdd (g₀ - g₀)) x = x; rw [sub_self, ρ_zero]))) fun g hg => ?_
    have hg' : M.ρ (.ofAdd (g - g₀)) x = x := hg
    have hg₀' : P.mkQ (M.ρ (.ofAdd g₀) x) = P.mkQ x := hg₀
    show P.mkQ (M.ρ (.ofAdd g) x) = P.mkQ x
    rw [show g = g₀ + (g - g₀) by abel, ρ_add, hg', hg₀']

theorem smoothModuleQuotient_action_mkQ (M : Sm.{u} R (Fin d → ℤ_[p])) (P : Submodule R M.N) (hP) (g) (x : M.N) :
    (smoothModuleQuotient M P hP).ρ g (P.mkQ x) = P.mkQ (M.ρ g x) := rfl

def inducedCokernel (N : Sm.{u} R (Fin d → ℤ_[p])) : Sm.{u} R (Fin d → ℤ_[p]) :=
  smoothModuleQuotient (ind N) (LinearMap.range (iota N)) fun g x ⟨n, hn⟩ => ⟨N.ρ g n, by rw [iota_eqv, hn]⟩

theorem ind_tors (N : Sm.{u} R (Fin d → ℤ_[p])) (n : ℕ) (h : ∀ x : N.N, p ^ n • x = 0)
    (f : LocallyConstant (Fin d → ℤ_[p]) N.N) : p ^ n • f = 0 := LocallyConstant.ext fun x => h (f x)

theorem torsion_cok_pow_smul_eq_zero (N : Sm.{u} R (Fin d → ℤ_[p])) (n : ℕ) (h : ∀ x : N.N, p ^ n • x = 0)
    (y : (inducedCokernel N).N) : p ^ n • y = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ y
  show p ^ n • Submodule.Quotient.mk f = 0
  rw [← Submodule.Quotient.mk_smul, ind_tors N n h f, Submodule.Quotient.mk_zero]
end KoszulComparison
end
end PerfectRingCohomology
end
