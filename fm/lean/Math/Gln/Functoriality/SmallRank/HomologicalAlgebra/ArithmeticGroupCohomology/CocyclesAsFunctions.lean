import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.ShortComplexDuality
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions
variable {T G H : Type} [CommRing T] [Group G] [Group H]

theorem d_hom_iCocycles_eq_zero (A : Rep.{0} T G) (n : ℕ) (z : cocycles A n) :
    (inhomogeneousCochains.d A n).hom (iCocycles A n z) = 0 := by
  have := congr($(HomologicalComplex.iCycles_d (inhomogeneousCochains A) n (n + 1)).hom z)
  rw [inhomogeneousCochains.d_def] at this
  exact this

theorem cob_of_pi (A : Rep.{0} T G) (n : ℕ) (z : cocycles A n) (h : π A n z = 0) :
    IsCob A n (iCocycles A n z) := by
  obtain ⟨y, hy⟩ := (UniformisedCohomology.ShortComplexDuality.pi_eq_zero ((inhomogeneousCochains A).sc n) z).1 h
  cases n with
  | zero =>
    have h0 : ((inhomogeneousCochains A).sc 0).f = 0 := (inhomogeneousCochains A).shape _ _ (by simp)
    show iCocycles A 0 z = 0
    have h1 : ((inhomogeneousCochains A).sc 0).iCycles z = 0 := by rw [← hy, h0]; rfl
    exact h1
  | succ n =>
    have key : ∀ (i : ℕ) (_ : i = n) (y : (inhomogeneousCochains A).X i),
        ∃ g, (inhomogeneousCochains.d A n).hom g = ((inhomogeneousCochains A).d i (n + 1)).hom y := by
      rintro i rfl y
      exact ⟨y, by rw [inhomogeneousCochains.d_def]⟩
    obtain ⟨g, hg⟩ := key _ (by simp) y
    exact ⟨g, hg.trans hy⟩

theorem pi_of_cob (A : Rep.{0} T G) (n : ℕ) (z : cocycles A n) (h : IsCob A n (iCocycles A n z)) :
    π A n z = 0 := by
  cases n with
  | zero =>
    have h1 : z = 0 := (ModuleCat.mono_iff_injective (iCocycles A 0)).1 inferInstance
      (h.trans (map_zero _).symm)
    rw [h1, map_zero]
  | succ n =>
    obtain ⟨b, hb⟩ := h
    have h1 : toCocycles A n (n + 1) b = z := by
      apply (ModuleCat.mono_iff_injective (iCocycles A (n + 1))).1 inferInstance
      have := congr($(HomologicalComplex.toCycles_i (inhomogeneousCochains A) n (n + 1)).hom b)
      rw [inhomogeneousCochains.d_def] at this
      exact Eq.trans this hb
    rw [← h1]
    exact congr($(HomologicalComplex.toCycles_comp_homologyπ (inhomogeneousCochains A) n (n + 1)).hom b)

theorem d_int (A : Rep.{0} T G) (n : ℕ) (c : (Fin n → G) → A.V) (g : Fin (n + 1) → G) :
    (inhomogeneousCochains.d A n).hom c g = A.ρ (g 0) (c fun i => g i.succ) +
      ∑ j : Fin (n + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • c (Fin.contractNth j (· * ·) g) := by
  rw [inhomogeneousCochains.d_hom_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd ((j : ℕ) + 1) with h | h <;> simp [h.neg_one_pow]

def cm (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ) (c : (Fin n → H) → A.V) :
    (Fin n → G) → B.V := fun γ => φ.hom (c (f ∘ γ))

theorem d_cm (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ)
    (c : (Fin n → H) → A.V) :
    (inhomogeneousCochains.d B n).hom (cm f φ n c) = cm f φ (n + 1) ((inhomogeneousCochains.d A n).hom c) := by
  have := congr($((cochainsMap f φ).comm n (n + 1)).hom c)
  rw [inhomogeneousCochains.d_def, inhomogeneousCochains.d_def] at this
  exact this

theorem isCocycle_cochainMap (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ)
    {c : (Fin n → H) → A.V} (h : IsCoc A n c) : IsCoc B n (cm f φ n c) := by
  show (inhomogeneousCochains.d B n).hom _ = 0
  rw [d_cm, show (inhomogeneousCochains.d A n).hom c = 0 from h]
  funext γ
  exact map_zero φ.hom

theorem cob_cm (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ)
    {c : (Fin n → H) → A.V} (h : IsCob A n c) : IsCob B n (cm f φ n c) := by
  cases n with
  | zero =>
    have h0 : c = 0 := h
    subst h0
    funext γ
    exact map_zero φ.hom
  | succ n =>
    obtain ⟨b, rfl⟩ := h
    exact ⟨cm f φ n b, d_cm f φ n b⟩

theorem map_pi (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ) (z : cocycles A n) :
    iCocycles B n (cocyclesMap f φ n z) = cm f φ n (iCocycles A n z) :=
  congr($(HomologicalComplex.cyclesMap_i (cochainsMap f φ) n).hom z)

theorem cob_of_inj (f : G →* H) {A : Rep.{0} T H} {B : Rep.{0} T G} (φ : Rep.res f A ⟶ B) (n : ℕ)
    (hi : Function.Injective (groupCohomology.map f φ n).hom) {c : (Fin n → H) → A.V} (hc : IsCoc A n c)
    (h : IsCob B n (cm f φ n c)) : IsCob A n c := by
  have hz := iCocycles_mk (A := A) c hc
  set z := cocyclesMk (A := A) c hc
  have h1 : π B n (cocyclesMap f φ n z) = 0 := pi_of_cob _ _ _ (by
    rw [map_pi]
    have : (iCocycles A n z : (Fin n → H) → A.V) = c := hz
    rw [this]; exact h)
  have h2 : groupCohomology.map f φ n (π A n z) = 0 := by
    rw [← h1]; exact congr($(π_map f φ n).hom z)
  have h3 : π A n z = 0 := hi (h2.trans (map_zero _).symm)
  have := cob_of_pi A n z h3
  have e : (iCocycles A n z : (Fin n → H) → A.V) = c := hz
  rwa [e] at this

end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions
open ShapiroFreeRep
variable {T Γ : Type} [CommRing T] [Group Γ] (P : Subgroup Γ)

def evC (B : Rep T P) : Rep.res P.subtype (Rep.coind P.subtype B) ⟶ B :=
  Rep.ofHom ⟨(LinearMap.proj (1 : Γ)).comp (Submodule.subtype _), fun p => LinearMap.ext fun f => by
    show f.1 (1 * (p : Γ)) = B.ρ p (f.1 1)
    have := f.2 p 1
    rw [one_mul]
    rw [mul_one] at this
    exact this⟩

theorem coindEval_naturality {A B : Rep T P} (f : A ⟶ B) :
    (Rep.resFunctor P.subtype).map (Rep.coindMap P.subtype f) ≫ evC P B = evC P A ≫ f := rfl

theorem coind_shortExact {S : ShortComplex (Rep T P)} (hS : S.ShortExact) :
    (S.map (Rep.coindFunctor T P.subtype)).ShortExact := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  exact { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
          mono_f := inferInstanceAs (Mono ((Rep.coindFunctor T P.subtype).map S.f))
          epi_g := inferInstanceAs (Epi ((Rep.coindFunctor T P.subtype).map S.g)) }

theorem vanishP (B : Rep T P) (j : ℕ) : Subsingleton (groupCohomology (funRep P B) (j + 1)) :=
  free_acyclic P (fun γ y hy => by simpa using hy) B j

theorem vanishC (B : Rep T P) (j : ℕ) :
    Subsingleton (groupCohomology (Rep.coind P.subtype (funRep P B)) (j + 1)) := by
  haveI := vanishP P B j
  exact ModuleCat.subsingleton_of_isZero
    (((ModuleCat.isZero_iff_subsingleton).2 inferInstance).of_iso (coindIso (funRep P B) (j + 1)))

theorem key_zeroC (B : Rep T P) (c : groupCohomology (Rep.coind P.subtype B) 0) :
    (((H0Iso B).hom (groupCohomology.map P.subtype (evC P B) 0 c) : B.ρ.invariants) : B.V) =
    (((H0Iso (Rep.coind P.subtype B)).hom c : (Rep.coind P.subtype B).ρ.invariants) :
      Representation.coindV P.subtype B.ρ).1 1 :=
  map_H0Iso_hom_f_apply P.subtype (evC P B) c

theorem bijective_map_coindEval_zero (B : Rep T P) :
    Function.Bijective (groupCohomology.map P.subtype (evC P B) 0).hom := by
  have hα : ∀ u v, (H0Iso (Rep.coind P.subtype B)).hom u = (H0Iso (Rep.coind P.subtype B)).hom v → u = v :=
    fun u v h => by simpa using congrArg (H0Iso (Rep.coind P.subtype B)).inv h
  have hβ : ∀ u v, (H0Iso B).hom u = (H0Iso B).hom v → u = v :=
    fun u v h => by simpa using congrArg (H0Iso B).inv h
  have hconst : ∀ (F : (Rep.coind P.subtype B).ρ.invariants) (γ : Γ),
      (F : Representation.coindV P.subtype B.ρ).1 γ = (F : Representation.coindV P.subtype B.ρ).1 1 := by
    intro F γ
    have h := congrArg (fun u : Representation.coindV P.subtype B.ρ => u.1 1) (F.2 γ)
    have h' : (F : Representation.coindV P.subtype B.ρ).1 (1 * γ) = _ := h
    rwa [one_mul] at h'
  constructor
  · intro c c' h
    apply hα
    have h1 := key_zeroC P B c
    have h2 := key_zeroC P B c'
    have h3 : groupCohomology.map P.subtype (evC P B) 0 c = groupCohomology.map P.subtype (evC P B) 0 c' := h
    rw [h3, h2] at h1
    apply Subtype.ext
    apply Subtype.ext
    funext γ
    rw [hconst, hconst _ γ, h1]
  · intro b
    set m := (H0Iso B).hom b with hm
    have hmP : ∀ p : P, B.ρ p (m : B.V) = m := fun p => m.2 p
    let F : Representation.coindV P.subtype B.ρ := ⟨fun _ => (m : B.V), fun p _ => (hmP p).symm⟩
    have hF : F ∈ (Rep.coind P.subtype B).ρ.invariants := fun γ => rfl
    refine ⟨(H0Iso (Rep.coind P.subtype B)).inv ⟨F, hF⟩, ?_⟩
    apply hβ
    apply Subtype.ext
    refine (key_zeroC P B _).trans ?_
    simp only [Iso.inv_hom_id_apply]
    rfl

theorem bijective_map_coindEval (j : ℕ) : ∀ B : Rep T P,
    Function.Bijective (groupCohomology.map P.subtype (evC P B) j).hom := by
  induction j with
  | zero => exact bijective_map_coindEval_zero P
  | succ j ih =>
    intro B
    have hS := constEmbeddingShortComplex_shortExact B
    have hC := coind_shortExact P hS
    haveI z1 : Subsingleton (groupCohomology ((constEmbeddingShortComplex B).map (Rep.coindFunctor T P.subtype)).X₂ (j + 1)) :=
      vanishC P B j
    haveI z2 : Subsingleton (groupCohomology (constEmbeddingShortComplex B).X₂ (j + 1)) := vanishP P B j
    have hd := delta_square hC hS P.subtype (evC P _) (evC P _) (evC P _)
      (coindEval_naturality P _) (coindEval_naturality P _) j (j + 1) rfl
    have hm := map_square P.subtype (Rep.coindMap P.subtype (constEmbeddingShortComplex B).g) (constEmbeddingShortComplex B).g
      (evC P _) (evC P _) (coindEval_naturality P _) j
    exact five (T := T) _ _ _ _ _ _ (groupCohomology.map P.subtype (evC P _) j).hom
      (groupCohomology.map P.subtype (evC P _) j).hom
      (groupCohomology.map P.subtype (evC P B) (j + 1)).hom
      (exact_three hC j) (exact_one hC j) (exact_three hS j) (exact_one hS j)
      (fun b => congrArg (fun u => u.hom b) hm) (fun c => congrArg (fun u => u.hom c) hd)
      (ih _).2 (ih _)

theorem coind_cob (B : Rep T P) (n : ℕ) {c : (Fin n → Γ) → (Rep.coind P.subtype B).V}
    (hc : IsCoc _ n c) (h : IsCob B n (cm P.subtype (evC P B) n c)) : IsCob _ n c :=
  cob_of_inj P.subtype (evC P B) n (bijective_map_coindEval P n B).1 hc h

end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] {L : Level S 𝒢}
  (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N]

def coefficientRepresentationOverBase : Representation S Γ (Fn a N) where
  toFun γ :=
    { toFun := fun f => Fn.rho a N ι γ f
      map_add' := fun f f' => map_add _ f f'
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => by
    show Fn.rho a N ι 1 f = f
    simp
  map_mul' x y := LinearMap.ext fun f => by
    show Fn.rho a N ι (x * y) f = Fn.rho a N ι x (Fn.rho a N ι y f)
    simp

abbrev coefficientRepOverBase : Rep.{0} S Γ := Rep.of (coefficientRepresentationOverBase a ι N)

theorem d_same (n : ℕ) (c : (Fin n → Γ) → Fn a N) :
    (inhomogeneousCochains.d (coef a N ι) n).hom c = (inhomogeneousCochains.d (coefficientRepOverBase a ι N) n).hom c := by
  funext g
  rw [d_int, d_int]
  rfl

theorem isCocycle_iff_isCocycle_overBase (n : ℕ) (c : (Fin n → Γ) → Fn a N) : IsCoc (coef a N ι) n c ↔ IsCoc (coefficientRepOverBase a ι N) n c := by
  show (inhomogeneousCochains.d (coef a N ι) n).hom c = 0 ↔ (inhomogeneousCochains.d (coefficientRepOverBase a ι N) n).hom c = 0
  rw [d_same]

theorem cob_iff (n : ℕ) (c : (Fin n → Γ) → Fn a N) : IsCob (coef a N ι) n c ↔ IsCob (coefficientRepOverBase a ι N) n c := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    exact ⟨fun ⟨g, h⟩ => ⟨g, (d_same a ι N n g).symm.trans h⟩, fun ⟨g, h⟩ => ⟨g, (d_same a ι N n g).trans h⟩⟩

variable {a N}
theorem mem_stabAt {K : Subgroup 𝒢} {g : 𝒢} {s : Γ} : s ∈ stabAt ι K g ↔ g⁻¹ * ι s * g ∈ K := by
  simp [stabAt, Subgroup.mem_comap]

theorem toLev_val (K : Subgroup 𝒢) (g : 𝒢) (s : stabAt ι K g) :
    ((toLev ι K g s : K) : 𝒢) = g⁻¹ * ι s * g := by
  show (MulAut.conj g⁻¹) (ι s) = _
  simp

theorem Fn.val_mul_level_eq_smul (f : Fn a N) (k : L.K) (g : 𝒢) : f.val (g * k) = (L.χ k).val • f.val g := f.2 k g

theorem Fn.tr (f : Fn a N) (r : 𝒢) (s : stabAt ι L.K r) (x : 𝒢) :
    f.val (x * ((ι s)⁻¹ * r)) = ((L.χ (toLev ι L.K r s))⁻¹ : Sˣ).val • f.val (x * r) := by
  have h := Fn.val_mul_level_eq_smul f (toLev ι L.K r s)⁻¹ (x * r)
  rw [map_inv] at h
  rw [← h]
  congr 1
  simp only [InvMemClass.coe_inv, toLev_val]
  group

def evG (g : 𝒢) : Rep.res (stabAt ι L.K g).subtype (coefficientRepOverBase a ι N) ⟶ compRep L ι g N :=
  Rep.ofHom ⟨{ toFun := fun f : Fn a N => f.val g, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    fun s => LinearMap.ext fun (f : Fn a N) => by
      show f.val ((ι s)⁻¹ * g) = ((L.χ (toLev ι L.K g s))⁻¹ : Sˣ).val • f.val g
      simpa using Fn.tr ι f g s 1⟩

def toC (r : 𝒢) : coefficientRepOverBase a ι N ⟶ Rep.coind (stabAt ι L.K r).subtype (compRep L ι r N) :=
  Rep.ofHom ⟨{
    toFun := fun f : Fn a N => ⟨fun h => f.val ((ι h)⁻¹ * r), fun s h => by
      show Fn.val (a := a) f ((ι ((s : Γ) * h))⁻¹ * r) = ((L.χ (toLev ι L.K r s))⁻¹ : Sˣ).val • f.val ((ι h)⁻¹ * r)
      have := Fn.tr ι f r s (ι h)⁻¹
      rw [← this]
      simp [mul_assoc]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl },
    fun γ => LinearMap.ext fun (f : Fn a N) => by
      apply Subtype.ext
      funext h
      show f.val ((ι γ)⁻¹ * ((ι h)⁻¹ * r)) = f.val ((ι (h * γ))⁻¹ * r)
      simp [mul_assoc]⟩

theorem toCoind_val (r : 𝒢) (f : Fn a N) (h : Γ) :
    ((toC (a := a) (N := N) ι r).hom f).1 h = f.val ((ι h)⁻¹ * r) := rfl

def Eqv (ι : Γ →* 𝒢) (L : Level S 𝒢) (r : 𝒢) (u : Γ → N) : Prop :=
  ∀ (s : stabAt ι L.K r) (h : Γ), u (s * h) = ((L.χ (toLev ι L.K r s))⁻¹ : Sˣ).val • u h

theorem wd {r : 𝒢} {u : Γ → N} (hu : Eqv ι L r u) {h h' : Γ} {k k' : L.K}
    (e : (ι h)⁻¹ * r * k = (ι h')⁻¹ * r * k') : (L.χ k).val • u h = (L.χ k').val • u h' := by
  have e2 := congrArg (fun x => ι h' * x * (k : 𝒢)⁻¹) e
  simp only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at e2
  have hm : r⁻¹ * ι (h' * h⁻¹) * r = ((k' * k⁻¹ : L.K) : 𝒢) := by
    rw [map_mul, map_inv, mul_assoc, mul_assoc, e2]
    simp
  let s : stabAt ι L.K r := ⟨h' * h⁻¹, (mem_stabAt ι).2 (hm ▸ (k' * k⁻¹ : L.K).2)⟩
  have t : toLev ι L.K r s = k' * k⁻¹ := Subtype.ext ((toLev_val ι L.K r s).trans hm)
  have h1 := hu s h
  have h2 : ((s : Γ) * h) = h' := by simp [s]
  rw [h2, t] at h1
  rw [h1, smul_smul, ← Units.val_mul]
  congr 2
  simp [map_mul, map_inv]

section glue
variable {D : Type} (r : D → 𝒢) (cl : 𝒢 → D) (hcl : ∀ q, cl (r q) = q)
  (hinv : ∀ (γ : Γ) g (k : L.K), cl (ι γ * g * k) = cl g)
  (hdec : ∀ g, ∃ (h : Γ) (k : L.K), g = (ι h)⁻¹ * r (cl g) * k)

def doubleCosetGlue (hdec : ∀ g, ∃ (h : Γ) (k : L.K), g = (ι h)⁻¹ * r (cl g) * k) (c : D → Γ → N) (g : 𝒢) : N :=
  (L.χ (hdec g).choose_spec.choose).val • c (cl g) (hdec g).choose

include hcl hinv in
theorem glue_spec (c : D → Γ → N) (hc : ∀ q, Eqv ι L (r q) (c q)) (g : 𝒢) (q : D) (h : Γ) (k : L.K)
    (e : g = (ι h)⁻¹ * r q * k) : doubleCosetGlue ι r cl hdec c g = (L.χ k).val • c q h := by
  have hq : cl g = q := by rw [e, ← map_inv, hinv, hcl]
  subst hq
  exact wd ι (hc _) ((hdec g).choose_spec.choose_spec.symm.trans e)

include hcl hinv in
theorem glue_mem (c : D → Γ → N) (hc : ∀ q, Eqv ι L (r q) (c q)) : doubleCosetGlue ι r cl hdec c ∈ L.sub N := by
  intro k g
  obtain ⟨h, k', e⟩ := hdec g
  rw [glue_spec ι r cl hcl hinv hdec c hc g (cl g) h k' e,
    glue_spec ι r cl hcl hinv hdec c hc (g * k) (cl g) h (k' * k)
      (by rw [Subgroup.coe_mul, ← mul_assoc, ← e]),
    smul_smul, ← Units.val_mul, map_mul, mul_comm]

include hcl hinv in
theorem doubleCosetGlue_apply (c : D → Γ → N) (hc : ∀ q, Eqv ι L (r q) (c q)) (q : D) (h : Γ) :
    doubleCosetGlue ι r cl hdec c ((ι h)⁻¹ * r q) = c q h := by
  rw [glue_spec ι r cl hcl hinv hdec c hc _ q h 1 (by simp)]
  simp

include hdec in
theorem fn_uniq (f f' : Fn a N)
    (h : ∀ q, (toC (a := a) (N := N) ι (r q)).hom f = (toC (a := a) (N := N) ι (r q)).hom f') :
    f = f' := by
  apply Fn.ext
  intro g
  obtain ⟨x, k, e⟩ := hdec g
  have := congrArg (fun u => u.1 x) (h (cl g))
  have h1 : f.val ((ι x)⁻¹ * r (cl g)) = f'.val ((ι x)⁻¹ * r (cl g)) := this
  have hg := Fn.val_mul_level_eq_smul f k ((ι x)⁻¹ * r (cl g))
  have hg' := Fn.val_mul_level_eq_smul f' k ((ι x)⁻¹ * r (cl g))
  rw [← e] at hg hg'
  rw [hg, hg', h1]

end glue
end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] {L : Level S 𝒢}
  (a : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N]

def doubleCosetSetoid (ι : Γ →* 𝒢) (K : Subgroup 𝒢) : Setoid 𝒢 where
  r g g' := ∃ γ, g'⁻¹ * (ι γ * g) ∈ K
  iseqv := ⟨fun g => ⟨1, by simp [K.one_mem]⟩,
    fun {g g'} ⟨γ, h⟩ => ⟨γ⁻¹, by
      have := K.inv_mem h
      simpa [mul_assoc] using this⟩,
    fun {g g' g''} ⟨γ, h⟩ ⟨δ, h'⟩ => ⟨δ * γ, by
      have := K.mul_mem h' h
      simpa [mul_assoc] using this⟩⟩

abbrev cmT {a : L.Act T} {N : Type} [AddCommGroup N] [Module S N] (r : 𝒢) (n : ℕ)
    (c : (Fin n → Γ) → Fn a N) :
    (Fin n → Γ) → (Rep.coind (stabAt ι L.K r).subtype (compRep L ι r N)).V :=
  cm (MonoidHom.id Γ) (A := coefficientRepOverBase a ι N) (B := Rep.coind (stabAt ι L.K r).subtype (compRep L ι r N))
    (toC ι r) n c

theorem part1 (n : ℕ) (z : (Fin n → Γ) → Fn a N) (R : Set 𝒢)
    (hR : ∀ g, ∃ γ, ∃ y ∈ R, y⁻¹ * (ι γ * g) ∈ L.K) (hz : IsCoc (coefficientRepOverBase a ι N) n z)
    (hc : ∀ g ∈ R, IsCob (compRep L ι g N) n fun γ => (z fun i => (γ i).1).val g) :
    IsCob (coefficientRepOverBase a ι N) n z := by
  let cl : 𝒢 → Quotient (doubleCosetSetoid ι L.K) := Quotient.mk _
  have hex : ∀ q : Quotient (doubleCosetSetoid ι L.K), ∃ y ∈ R, cl y = q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ g =>
      obtain ⟨γ, y, hy, h⟩ := hR g
      exact ⟨y, hy, Quotient.sound (Setoid.symm' _ ⟨γ, h⟩)⟩
  choose r hrR hcl using hex
  have hinv : ∀ (γ : Γ) g (k : L.K), cl (ι γ * g * k) = cl g := fun γ g k =>
    Quotient.sound ⟨γ⁻¹, by simp [mul_assoc]⟩
  have hdec : ∀ g, ∃ (h : Γ) (k : L.K), g = (ι h)⁻¹ * r (cl g) * k := by
    intro g
    obtain ⟨γ, hγ⟩ : (doubleCosetSetoid ι L.K).r g (r (cl g)) := Quotient.exact (hcl (cl g)).symm
    exact ⟨γ, ⟨_, hγ⟩, by simp [mul_assoc]⟩
  have hq : ∀ q, IsCob (Rep.coind (stabAt ι L.K (r q)).subtype (compRep L ι (r q) N)) n (cmT ι (r q) n z) := by
    intro q
    refine coind_cob _ _ n (isCocycle_cochainMap (MonoidHom.id Γ) (A := coefficientRepOverBase a ι N) _ n hz) ?_
    have e : cm (stabAt ι L.K (r q)).subtype (evC _ (compRep L ι (r q) N)) n (cmT ι (r q) n z) =
        fun γ => (z fun i => (γ i).1).val (r q) := by
      funext γ
      show Fn.val (z fun i => (γ i).1) ((ι 1)⁻¹ * r q) = _
      rw [map_one, inv_one, one_mul]
    rw [e]
    exact hc _ (hrR q)
  cases n with
  | zero =>
    show z = 0
    funext x
    apply fn_uniq ι r cl hdec
    intro q
    have h0 : cmT ι (r q) 0 z = 0 := hq q
    rw [Pi.zero_apply, map_zero]
    exact congrFun h0 x
  | succ n =>
    have hq' : ∀ q, ∃ g, (inhomogeneousCochains.d (Rep.coind (stabAt ι L.K (r q)).subtype
        (compRep L ι (r q) N)) n).hom g = cmT ι (r q) (n + 1) z := hq
    choose w hw using hq'
    have hE : ∀ x q, Eqv ι L (r q) (fun h => (w q x).1 h) := fun x q s h => (w q x).2 s h
    let W : (Fin n → Γ) → Fn a N := fun x =>
      ⟨doubleCosetGlue ι r cl hdec (fun q h => (w q x).1 h), glue_mem ι r cl hcl hinv hdec _ (hE x)⟩
    refine ⟨W, ?_⟩
    funext x
    apply fn_uniq ι r cl hdec
    intro q
    have h1 : cmT ι (r q) n W = w q := by
      funext y
      apply Subtype.ext
      funext h
      exact doubleCosetGlue_apply ι r cl hcl hinv hdec _ (hE y) q h
    have h2 := d_cm (MonoidHom.id Γ) (A := coefficientRepOverBase a ι N) (toC ι (r q)) n W
    have h3 := (congrArg _ h1).trans (hw q)
    exact (congrFun (h2.symm.trans h3) x)

end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions
variable {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (L : Level S 𝒢) (j : H →* 𝒢)
  {N : Type} [AddCommGroup N] [Module S N]

open Classical in
def extendByZeroLevel (f : H → N) (g : 𝒢) : N :=
  if h : ∃ p : H × L.K, g = j p.1 * p.2 then (L.χ h.choose.2).val • f h.choose.1 else 0

def restrictedLevelElement (m : H) (hm : j m ∈ L.K) : (L.res j).K := ⟨m, hm⟩

theorem sub_res {f : H → N} (hf : f ∈ (L.res j).sub N) (x : H) (m : H) (k : L.K) (hm : j m = k) :
    f (x * m) = (L.χ k).val • f x := by
  have hk : m ∈ (L.res j).K := by
    show j m ∈ L.K
    rw [hm]; exact k.2
  have h1 := hf ⟨m, hk⟩ x
  have h2 : (L.res j).χ ⟨m, hk⟩ = L.χ k := by
    show L.χ _ = _
    congr 1
    exact Subtype.ext hm
  rw [h2] at h1
  exact h1

theorem extendByZeroLevel_apply {f : H → N} (hf : f ∈ (L.res j).sub N) (x : H) (k : L.K) :
    extendByZeroLevel L j f (j x * k) = (L.χ k).val • f x := by
  have h : ∃ p : H × L.K, j x * (k : 𝒢) = j p.1 * p.2 := ⟨(x, k), rfl⟩
  rw [extendByZeroLevel, dif_pos h]
  have e := h.choose_spec
  set p := h.choose
  have hm : j (p.1⁻¹ * x) = ((p.2 * k⁻¹ : L.K) : 𝒢) := by
    have e2 := congrArg (fun y => (j p.1)⁻¹ * y * (k : 𝒢)⁻¹) e
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] at e2
    rw [map_mul, map_inv, e2]
    simp
  have h3 := sub_res L j hf p.1 (p.1⁻¹ * x) _ hm
  rw [mul_inv_cancel_left] at h3
  rw [h3, smul_smul, ← Units.val_mul, map_mul, map_inv]
  simp

theorem extendByZeroLevel_eq_zero (f : H → N) {g : 𝒢} (h : ¬ ∃ (x : H) (k : L.K), g = j x * k) : extendByZeroLevel L j f g = 0 := by
  rw [extendByZeroLevel, dif_neg]
  rintro ⟨p, e⟩
  exact h ⟨p.1, p.2, e⟩

theorem extendByZeroLevel_mem {f : H → N} (hf : f ∈ (L.res j).sub N) : extendByZeroLevel L j f ∈ L.sub N := by
  intro k g
  by_cases h : ∃ (x : H) (k : L.K), g = j x * k
  · obtain ⟨x, k', rfl⟩ := h
    have := extendByZeroLevel_apply L j hf x (k' * k)
    rw [Subgroup.coe_mul, ← mul_assoc] at this
    rw [this, extendByZeroLevel_apply L j hf x k', smul_smul, ← Units.val_mul, map_mul, mul_comm]
  · rw [extendByZeroLevel_eq_zero L j f h, extendByZeroLevel_eq_zero L j f, smul_zero]
    rintro ⟨x, k', e⟩
    refine h ⟨x, k' * k⁻¹, ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc, ← e]
    simp

theorem extendByZeroLevel_comp {f : H → N} (hf : f ∈ (L.res j).sub N) (x : H) : extendByZeroLevel L j f (j x) = f x := by
  have := extendByZeroLevel_apply L j hf x 1
  simpa using this

theorem transl_map (x : MonoidAlgebra S H) (F : 𝒢 → N) (h : H) :
    transl N (MonoidAlgebra.mapDomain j x) F (j h) = transl N x (F ∘ j) h := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [MonoidAlgebra.mapDomain_add, hs, ht]
  | single y c => simp [MonoidAlgebra.mapDomain_single, transl_single]

abbrev J : MonoidAlgebra S H →ₐ[S] MonoidAlgebra S 𝒢 := MonoidAlgebra.mapDomainAlgHom S S j

theorem J_apply (x : MonoidAlgebra S H) : J (S := S) j x = MonoidAlgebra.mapDomain j x := rfl

theorem ideal_map {x : MonoidAlgebra S H} (hx : x ∈ (L.res j).ideal) : J j x ∈ L.ideal := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine Ideal.subset_span ⟨⟨j k, k.2⟩, ?_⟩
    rw [map_sub, J_apply, J_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomain_single, map_one]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul]; exact L.ideal.mul_mem_left _ hx

abbrev UniversalRestrictedLevelModule : Type := MonoidAlgebra S H ⧸
  ((L.res j).ideal : Submodule (MonoidAlgebra S H) (MonoidAlgebra S H))

def f0 (h : H) : UniversalRestrictedLevelModule L j :=
  Submodule.Quotient.mk (MonoidAlgebra.single h (1 : S))

theorem f0_mem : f0 L j ∈ (L.res j).sub (UniversalRestrictedLevelModule L j) := by
  intro k g
  show Submodule.Quotient.mk _ = ((L.res j).χ k).val • Submodule.Quotient.mk _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have : MonoidAlgebra.single (g * k.1) (1 : S) - ((L.res j).χ k).val • MonoidAlgebra.single g (1 : S) =
      MonoidAlgebra.single g (1 : S) *
        (MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 ((L.res j).χ k).val) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    simp [MonoidAlgebra.smul_single]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

theorem transl_f0 (x : MonoidAlgebra S H) :
    transl (UniversalRestrictedLevelModule L j) x (f0 L j) 1 = Submodule.Quotient.mk x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single y c =>
    rw [transl_single, one_mul, f0, ← Submodule.Quotient.mk_smul]
    simp [MonoidAlgebra.smul_single]

theorem ideal_iff (x : MonoidAlgebra S H) : x ∈ (L.res j).ideal ↔ J j x ∈ L.ideal := by
  refine ⟨ideal_map L j, fun h => ?_⟩
  have h1 := L.mem_sub.1 (extendByZeroLevel_mem L j (f0_mem L j)) _ h
  have h2 := transl_map j x (extendByZeroLevel L j (f0 L j)) 1
  have h3 : extendByZeroLevel L j (f0 L j) ∘ j = f0 L j := funext (extendByZeroLevel_comp L j (f0_mem L j))
  rw [h3, transl_f0, ← J_apply, h1] at h2
  exact (Submodule.Quotient.mk_eq_zero _).1 h2.symm

end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocyclesAsFunctions

theorem map_surj {T Γ : Type} [CommRing T] [Group Γ] {A B : Rep.{0} T Γ} (φ : A ⟶ B) (E : B.V →+ A.V)
    (hE : ∀ γ b, E (B.ρ γ b) = A.ρ γ (E b)) (hs : ∀ b, φ.hom (E b) = b) (n : ℕ) :
    Function.Surjective (groupCohomology.map (.id Γ) φ n).hom := by
  intro c
  induction c using groupCohomology_induction_on with
  | h z =>
    have hd : (inhomogeneousCochains.d A n).hom (fun x => E (iCocycles B n z x)) = 0 := by
      funext g
      have h0 := (d_int B n _ g).symm.trans (congrFun (d_hom_iCocycles_eq_zero B n z) g)
      have h1 := congrArg E h0
      rw [Pi.zero_apply, map_zero] at h1
      rw [d_int]
      show _ = (0 : A.V)
      simpa [map_add, map_sum, map_zsmul, hE] using h1
    have hz := iCocycles_mk (A := A) _ hd
    refine ⟨π A n (cocyclesMk _ hd), ?_⟩
    have h2 := congr($(π_map (.id Γ) φ n).hom (cocyclesMk _ hd))
    refine h2.trans (congrArg (π B n) ?_)
    apply (ModuleCat.mono_iff_injective (iCocycles B n)).1 inferInstance
    refine (map_pi (.id Γ) φ n _).trans ?_
    rw [hz]
    funext x
    exact hs _

variable {S T Γ 𝒢 H : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] [Group H]
  {L : Level S 𝒢} (a : L.Act T) (j : H →* 𝒢) (o : T → MonoidAlgebra S H)
  (ho : ∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ L.ideal)

include ho in
theorem mul_mem_levelIdeal {x : MonoidAlgebra S 𝒢} (hx : x ∈ L.ideal) (t : T) : x * J j (o t) ∈ L.ideal := by
  have h := sub_mem (a.mem t x hx) (L.ideal.mul_mem_left x (ho t))
  rw [← mul_sub, sub_sub_cancel] at h
  exact h

def actRes : (L.res j).Act T where
  op := o
  mem t x hx := (ideal_iff L j _).2 (by
    rw [map_mul]
    exact mul_mem_levelIdeal a j o ho ((ideal_iff L j _).1 hx) t)
  add s t := (ideal_iff L j _).2 (by
    have := add_mem (add_mem (sub_mem (a.add s t) (ho (s + t))) (ho s)) (ho t)
    rw [map_sub, map_add, J_apply, J_apply, J_apply]
    convert this using 1
    abel)
  mul s t := (ideal_iff L j _).2 (by
    have := add_mem (add_mem (sub_mem (a.mul s t) (ho (s * t))) (a.mem t _ (ho s)))
      (L.ideal.mul_mem_left (MonoidAlgebra.mapDomain j (o s)) (ho t))
    rw [map_sub, map_mul, J_apply, J_apply, J_apply]
    convert this using 1
    simp only [mul_sub, sub_mul]
    abel)
  alg s := (ideal_iff L j _).2 (by
    have := sub_mem (a.alg s) (ho (algebraMap S T s))
    rw [map_sub, AlgHom.commutes, J_apply]
    convert this using 1
    abel)

variable (ι : Γ →* H) (N : Type) [AddCommGroup N] [Module S N]

def resHom : coef a N (j.comp ι) ⟶ coef (actRes a j o ho) N ι :=
  Rep.ofHom ⟨{
    toFun := fun f : Fn a N => (⟨f.val ∘ j, fun k g => by
      show f.val (j (g * k)) = (L.χ (j.subgroupComap L.K k)).val • f.val (j g)
      rw [map_mul]
      exact f.2 (j.subgroupComap L.K k) (j g)⟩ : Fn (actRes a j o ho) N)
    map_add' := fun _ _ => rfl
    map_smul' := fun t f => Fn.ext fun g =>
      (congrFun (Level.Act.congr N (ho t) f.2) (j g)).trans (transl_map j _ _ g) },
    fun γ => LinearMap.ext fun (f : Fn a N) => Fn.ext fun g => by
      show f.val (((j.comp ι) γ)⁻¹ * j g) = f.val (j ((ι γ)⁻¹ * g))
      simp⟩

theorem extendByZeroLevel_add {f f' : H → N} (hf : f ∈ (L.res j).sub N) (hf' : f' ∈ (L.res j).sub N) (g : 𝒢) :
    extendByZeroLevel L j (f + f') g = extendByZeroLevel L j f g + extendByZeroLevel L j f' g := by
  by_cases h : ∃ (x : H) (k : L.K), g = j x * k
  · obtain ⟨x, k, rfl⟩ := h
    rw [extendByZeroLevel_apply L j (add_mem hf hf'), extendByZeroLevel_apply L j hf, extendByZeroLevel_apply L j hf', Pi.add_apply, smul_add]
  · rw [extendByZeroLevel_eq_zero L j _ h, extendByZeroLevel_eq_zero L j _ h, extendByZeroLevel_eq_zero L j _ h, add_zero]

def extHom : Fn (actRes a j o ho) N →+ Fn a N :=
  AddMonoidHom.mk' (fun f => (⟨extendByZeroLevel L j f.val, extendByZeroLevel_mem L j f.2⟩ : Fn a N)) fun f f' =>
    Fn.ext fun g => extendByZeroLevel_add j N f.2 f'.2 g

theorem ext_eqv (γ : Γ) (f : Fn (actRes a j o ho) N) :
    extHom a j o ho N (Fn.rho _ N ι γ f) = Fn.rho a N (j.comp ι) γ (extHom a j o ho N f) := by
  apply Fn.ext
  intro g
  show extendByZeroLevel L j (Fn.rho _ N ι γ f).val g = extendByZeroLevel L j f.val (((j.comp ι) γ)⁻¹ * g)
  by_cases h : ∃ (x : H) (k : L.K), g = j x * k
  · obtain ⟨x, k, rfl⟩ := h
    have e : ((j.comp ι) γ)⁻¹ * (j x * k) = j ((ι γ)⁻¹ * x) * k := by simp [mul_assoc]
    have h1 := extendByZeroLevel_apply L j (f := (Fn.rho _ N ι γ f).val) (Fn.rho _ N ι γ f).2 x k
    have h2 := extendByZeroLevel_apply L j (f := f.val) f.2 ((ι γ)⁻¹ * x) k
    rw [e]
    exact h1.trans h2.symm
  · rw [extendByZeroLevel_eq_zero L j _ h, extendByZeroLevel_eq_zero L j]
    rintro ⟨x, k, e⟩
    refine h ⟨ι γ * x, k, ?_⟩
    have e2 : g = (j.comp ι) γ * (j x * k) := by rw [← e]; simp
    rw [e2]
    simp [mul_assoc]

theorem res_ext (f : Fn (actRes a j o ho) N) :
    (resHom a j o ho ι N).hom (extHom a j o ho N f) = f :=
  Fn.ext (a := actRes a j o ho) (N := N) fun g => extendByZeroLevel_comp L j f.2 g

theorem res_surj (n : ℕ) :
    Function.Surjective (groupCohomology.map (.id Γ) (A := coef a N (j.comp ι))
      (B := coef (actRes a j o ho) N ι) (resHom a j o ho ι N) n).hom :=
  map_surj _ (extHom a j o ho N) (ext_eqv a j o ho ι N)
    (res_ext a j o ho ι N) n

end CocyclesAsFunctions
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology

theorem compTest : CompTest := by
  intro S T Γ 𝒢 _ _ _ _ _ L a ι N _ _ n z R hR hz
  have hzS := (CocyclesAsFunctions.isCocycle_iff_isCocycle_overBase a ι N n z).1 hz
  exact ⟨fun h => (CocyclesAsFunctions.cob_iff a ι N n z).2 (CocyclesAsFunctions.part1 a ι N n z R hR hzS h), fun g =>
    ⟨CocyclesAsFunctions.isCocycle_cochainMap _ (CocyclesAsFunctions.evG ι g) n hzS,
      fun h => CocyclesAsFunctions.cob_cm _ (CocyclesAsFunctions.evG ι g) n ((CocyclesAsFunctions.cob_iff a ι N n z).1 h)⟩⟩

theorem resLev : ResLev := by
  intro S T Γ 𝒢 H _ _ _ _ _ _ L a j ι o _ ho
  exact ⟨CocyclesAsFunctions.actRes a j o ho, rfl, fun N _ _ n =>
    ⟨(groupCohomology.map (.id Γ) (A := coef a N (j.comp ι)) (B := coef (CocyclesAsFunctions.actRes a j o ho) N ι)
      (CocyclesAsFunctions.resHom a j o ho ι N) n).hom, CocyclesAsFunctions.res_surj a j o ho ι N n⟩⟩

end ArithmeticGroupCohomology
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.SiegelCocycleIndex

theorem contract_mul {H : Type} [Group H] {n : ℕ} (j : Fin (n + 1)) (γ κ : Fin (n + 1) → H)
    (hκ : ∀ i, κ i ∈ Subgroup.center H) :
    Fin.contractNth j (· * ·) (fun i => γ i * κ i) =
      fun k => Fin.contractNth j (· * ·) γ k * Fin.contractNth j (· * ·) κ k := by
  funext k
  simp only [Fin.contractNth]
  split_ifs
  · rfl
  · have := Subgroup.mem_center_iff.1 (hκ (Fin.castSucc k)) (γ k.succ)
    simp only [mul_assoc]
    rw [← mul_assoc (κ _), ← this, mul_assoc]
  · rfl

theorem contractNth_insertNth_eq_mul_mulSingle {C : Type} [Group C] {n : ℕ} (j : Fin n) (c : C) (κ : Fin n → C) :
    Fin.contractNth (Fin.castSucc j) (· * ·) (Fin.insertNth j.succ c κ) = κ * Pi.mulSingle j c := by
  funext k
  rcases lt_trichotomy (k : ℕ) j with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
      show Fin.castSucc k = j.succ.succAbove k from (Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def]; simp; omega)).symm, Fin.insertNth_apply_succAbove]
    have hk : k ≠ j := fun e => by subst e; omega
    simp [hk]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h)]
    have hk : k = j := Fin.ext h
    subst hk
    rw [show Fin.castSucc k = k.succ.succAbove k from (Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def]; simp)).symm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    simp
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
      show k.succ = j.succ.succAbove k from (Fin.succAbove_of_le_castSucc _ _
        (by rw [Fin.le_def]; simp; omega)).symm, Fin.insertNth_apply_succAbove]
    have hk : k ≠ j := fun e => by subst e; omega
    simp [hk]

theorem contract_last {C : Type} {n : ℕ} (op : C → C → C) (c : C) (κ : Fin n → C) :
    Fin.contractNth (Fin.last n) op (Fin.insertNth (Fin.last n) c κ) = κ := by
  funext k
  rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp), Fin.insertNth_last']
  simp

theorem sum_contract {C V : Type} [Group C] [Fintype C] [AddCommGroup V] {n : ℕ} (j : Fin (n + 1))
    (F : (Fin n → C) → V) :
    ∑ κ : Fin (n + 1) → C, F (Fin.contractNth j (· * ·) κ) = Fintype.card C • ∑ κ : Fin n → C, F κ := by
  classical
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · let e : C × (Fin n → C) ≃ (Fin (n + 1) → C) := Fin.insertNthEquiv (fun _ => C) j'.succ
    calc ∑ κ : Fin (n + 1) → C, F (Fin.contractNth (Fin.castSucc j') (· * ·) κ)
        = ∑ x : C × (Fin n → C), F (Fin.contractNth (Fin.castSucc j') (· * ·) (e x)) :=
          (e.sum_comp fun κ => F (Fin.contractNth (Fin.castSucc j') (· * ·) κ)).symm
      _ = ∑ x : C × (Fin n → C), F (x.2 * Pi.mulSingle j' x.1) := Finset.sum_congr rfl fun x _ => by
          show F (Fin.contractNth _ _ (Fin.insertNth _ x.1 x.2)) = _
          rw [contractNth_insertNth_eq_mul_mulSingle]
      _ = ∑ c : C, ∑ κ : Fin n → C, F (κ * Pi.mulSingle j' c) :=
          Fintype.sum_prod_type (fun x : C × (Fin n → C) => F (x.2 * Pi.mulSingle j' x.1))
      _ = ∑ _c : C, ∑ κ : Fin n → C, F κ := Finset.sum_congr rfl fun c _ =>
          Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle j' c : Fin n → C)) F
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]
  · let e : C × (Fin n → C) ≃ (Fin (n + 1) → C) := Fin.insertNthEquiv (fun _ => C) (Fin.last n)
    calc ∑ κ : Fin (n + 1) → C, F (Fin.contractNth (Fin.last n) (· * ·) κ)
        = ∑ x : C × (Fin n → C), F (Fin.contractNth (Fin.last n) (· * ·) (e x)) :=
          (e.sum_comp fun κ => F (Fin.contractNth (Fin.last n) (· * ·) κ)).symm
      _ = ∑ x : C × (Fin n → C), F x.2 := Finset.sum_congr rfl fun x _ => by
          show F (Fin.contractNth _ _ (Fin.insertNth _ x.1 x.2)) = _
          rw [contract_last]
      _ = ∑ _c : C, ∑ κ : Fin n → C, F κ := Fintype.sum_prod_type (fun x : C × (Fin n → C) => F x.2)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ]

theorem sum_tail {C V : Type} [Fintype C] [AddCommGroup V] {n : ℕ} (F : (Fin n → C) → V) :
    ∑ κ : Fin (n + 1) → C, F (fun i => κ i.succ) = Fintype.card C • ∑ κ : Fin n → C, F κ := by
  classical
  let e : C × (Fin n → C) ≃ (Fin (n + 1) → C) := Fin.consEquiv (fun _ => C)
  calc ∑ κ : Fin (n + 1) → C, F (fun i => κ i.succ)
      = ∑ x : C × (Fin n → C), F (fun i => e x i.succ) := (e.sum_comp fun κ => F (fun i => κ i.succ)).symm
    _ = ∑ x : C × (Fin n → C), F x.2 := Finset.sum_congr rfl fun x _ => rfl
    _ = ∑ _c : C, ∑ κ : Fin n → C, F κ := Fintype.sum_prod_type (fun x : C × (Fin n → C) => F x.2)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ]

theorem map_contract {G G' : Type} [Group G] [Group G'] (p : G →* G') {n : ℕ} (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    p ∘ Fin.contractNth j (· * ·) g = Fin.contractNth j (· * ·) (p ∘ g) := by
  funext k
  simp only [Function.comp, Fin.contractNth]
  split_ifs <;> simp

section averaging
variable {Λ Q H : Type} [CommRing Λ] [Group Q] [Group H] (A : Rep.{0} Λ Q) (p : H →* Q) [Fintype p.ker]

def avgKer (u : Λ) (k : ℕ) (φ : (Fin k → H) → A.V) (γ : Fin k → H) : A.V :=
  u ^ k • ∑ κ : Fin k → p.ker, φ (fun i => γ i * (κ i : H))

theorem avg_inv (u : Λ) (k : ℕ) (φ : (Fin k → H) → A.V) {γ γ' : Fin k → H} (h : p ∘ γ = p ∘ γ') :
    avgKer A p u k φ γ = avgKer A p u k φ γ' := by
  classical
  let t : Fin k → p.ker := fun i => ⟨(γ' i)⁻¹ * γ i, by
    have := congrFun h i
    simp only [Function.comp] at this
    simp [MonoidHom.mem_ker, this]⟩
  unfold avgKer
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulLeft t) (fun κ : Fin k → p.ker => φ (fun i => γ' i * (κ i : H)))]
  refine Finset.sum_congr rfl fun κ _ => ?_
  congr 1
  funext i
  simp [t, mul_assoc]

theorem avg_infl (u : Λ) (hu : u * (Fintype.card p.ker : Λ) = 1) (k : ℕ) (c : (Fin k → Q) → A.V) (γ : Fin k → H) :
    avgKer A p u k (fun x => c (p ∘ x)) γ = c (p ∘ γ) := by
  classical
  have e : ∀ κ : Fin k → p.ker, c (p ∘ fun i => γ i * (κ i : H)) = c (p ∘ γ) := fun κ => by
    congr 1
    funext i
    simp [MonoidHom.mem_ker.1 (κ i).2]
  unfold avgKer
  rw [Finset.sum_congr rfl fun κ _ => e κ, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul Λ, smul_smul, Nat.cast_pow, ← mul_pow, hu, one_pow, one_smul]

theorem coe_contract {n : ℕ} (j : Fin (n + 1)) (κ : Fin (n + 1) → p.ker) :
    (fun k => ((Fin.contractNth j (· * ·) κ k : p.ker) : H)) = Fin.contractNth j (· * ·) (fun i => (κ i : H)) := by
  funext k
  simp only [Fin.contractNth]
  split_ifs <;> rfl

theorem avg_d (hc : p.ker ≤ Subgroup.center H) (u : Λ) (hu : u * (Fintype.card p.ker : Λ) = 1) (m : ℕ)
    (φ : (Fin m → H) → A.V) (γ : Fin (m + 1) → H) :
    (inhomogeneousCochains.d (Rep.res p A) m).hom (avgKer A p u m φ) γ =
      avgKer A p u (m + 1) ((inhomogeneousCochains.d (Rep.res p A) m).hom φ) γ := by
  classical
  have key : ∀ x : A.V, u ^ (m + 1) • (Fintype.card p.ker • x) = u ^ m • x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul Λ, smul_smul, pow_succ, mul_assoc, hu, mul_one]
  have t1 : ∀ κ : Fin (m + 1) → p.ker, A.ρ (p (γ 0 * (κ 0 : H))) (φ fun i => γ i.succ * (κ i.succ : H)) =
      A.ρ (p (γ 0)) (φ fun i => γ i.succ * (κ i.succ : H)) := fun κ => by
    rw [map_mul, MonoidHom.mem_ker.1 (κ 0).2, mul_one]
  have t2 : ∀ (j : Fin (m + 1)), ∑ κ : Fin (m + 1) → p.ker,
      φ (Fin.contractNth j (· * ·) fun i => γ i * (κ i : H)) =
      Fintype.card p.ker • ∑ κ : Fin m → p.ker, φ (fun k => Fin.contractNth j (· * ·) γ k * (κ k : H)) := fun j => by
    rw [← sum_contract j (fun κ : Fin m → p.ker => φ (fun k => Fin.contractNth j (· * ·) γ k * (κ k : H)))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [contract_mul j γ (fun i => (κ i : H)) fun i => hc (κ i).2, ← coe_contract]
  have r : ∑ κ : Fin (m + 1) → p.ker, (inhomogeneousCochains.d (Rep.res p A) m).hom φ (fun i => γ i * (κ i : H)) =
      Fintype.card p.ker • A.ρ (p (γ 0)) (∑ κ : Fin m → p.ker, φ fun i => γ i.succ * (κ i : H)) +
      ∑ j : Fin (m + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • (Fintype.card p.ker •
        ∑ κ : Fin m → p.ker, φ (fun k => Fin.contractNth j (· * ·) γ k * (κ k : H))) := by
    rw [Finset.sum_congr rfl fun κ _ => CocyclesAsFunctions.d_int (Rep.res p A) m φ (fun i => γ i * (κ i : H)),
      Finset.sum_add_distrib, Finset.sum_comm]
    congr 1
    · rw [map_sum, ← sum_tail (fun κ : Fin m → p.ker => A.ρ (p (γ 0)) (φ fun i => γ i.succ * (κ i : H)))]
      exact Finset.sum_congr rfl fun κ _ => t1 κ
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum, t2 j]
  rw [CocyclesAsFunctions.d_int]
  unfold avgKer
  rw [r, smul_add, key, Finset.smul_sum (r := u ^ (m + 1))]
  congr 1
  · exact (A.ρ (p (γ 0))).map_smul _ _
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (u ^ (m + 1)), key]

theorem infl_cob {Λ Q H : Type} [CommRing Λ] [Group Q] [Group H] (A : Rep.{0} Λ Q) (p : H →* Q)
    (hp : Function.Surjective p) [Finite p.ker] (hc : p.ker ≤ Subgroup.center H) (hu : IsUnit (Nat.card p.ker : Λ))
    (n : ℕ) (c : (Fin n → Q) → A.V) (h : IsCob (Rep.res p A) n (fun γ => c (p ∘ γ))) : IsCob A n c := by
  classical
  cases n with
  | zero =>
    have h0 : (fun γ : Fin 0 → H => c (p ∘ γ)) = 0 := h
    show c = 0
    funext x
    have := congrFun h0 (fun i => i.elim0)
    rw [show x = p ∘ fun i : Fin 0 => i.elim0 from Subsingleton.elim _ _]
    exact this
  | succ m =>
    obtain ⟨φ, hφ⟩ := h
    let _ := Fintype.ofFinite p.ker
    obtain ⟨v, hv⟩ := hu
    let u : Λ := (v⁻¹ : Λˣ)
    have hu' : u * (Fintype.card p.ker : Λ) = 1 := by
      rw [← Nat.card_eq_fintype_card, ← hv]; exact v.inv_mul
    let s := Function.surjInv hp
    have hs : ∀ q, p (s q) = q := Function.surjInv_eq hp
    have hps : ∀ {k : ℕ} (q : Fin k → Q), p ∘ (s ∘ q) = q := fun q => funext fun i => hs _
    refine ⟨fun q => avgKer A p u m φ (s ∘ q), funext fun q => ?_⟩
    have e1 : c q = (inhomogeneousCochains.d (Rep.res p A) m).hom (avgKer A p u m φ) (s ∘ q) := by
      rw [avg_d A p hc u hu', hφ, avg_infl A p u hu', hps]
    rw [e1, CocyclesAsFunctions.d_int, CocyclesAsFunctions.d_int]
    congr 1
    · show A.ρ (q 0) _ = A.ρ (p (s (q 0))) _
      rw [hs]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine avg_inv A p u m φ ?_
      rw [hps, map_contract, hps]
end averaging

end ArithmeticGroupCohomology.SiegelCocycleIndex
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace CocycleExtensionMap
open CocyclesAsFunctions
variable {T Γ : Type} [CommRing T] [Group Γ] {A B : Rep.{0} T Γ} (E : B.V →+ A.V)
  (hE : ∀ γ b, E (B.ρ γ b) = A.ρ γ (E b))

include hE in
theorem d_ext (n : ℕ) (c : (Fin n → Γ) → B.V) :
    (inhomogeneousCochains.d A n).hom (fun x => E (c x)) = fun x => E ((inhomogeneousCochains.d B n).hom c x) := by
  funext g
  rw [d_int, d_int]
  simp [map_add, map_sum, map_zsmul, hE]

include hE in
theorem cob_ext (n : ℕ) {c : (Fin n → Γ) → B.V} (h : IsCob B n c) : IsCob A n fun x => E (c x) := by
  cases n with
  | zero =>
    have h0 : c = 0 := h
    subst h0
    funext x
    exact map_zero E
  | succ n =>
    obtain ⟨b, rfl⟩ := h
    exact ⟨_, d_ext E hE n b⟩

include hE in
theorem d_extend_cocycle_eq_zero (n : ℕ) (z : cocycles B n) :
    (inhomogeneousCochains.d A n).hom (fun x => E (iCocycles B n z x)) = 0 := by
  rw [d_ext E hE, d_hom_iCocycles_eq_zero]
  funext x
  exact map_zero E

def pushedCocycleClass (n : ℕ) : cocycles B n →+ groupCohomology A n :=
  AddMonoidHom.mk' (fun z => π A n (cocyclesMk _ (d_extend_cocycle_eq_zero E hE n z))) fun z z' => by
    rw [← map_add]
    congr 1
    apply (ModuleCat.mono_iff_injective (iCocycles A n)).1 inferInstance
    refine (iCocycles_mk _ _).trans (Eq.trans ?_ (map_add _ _ _).symm)
    rw [iCocycles_mk, iCocycles_mk]
    funext x
    simp

theorem ker_le (n : ℕ) : (π B n).hom.toAddMonoidHom.ker ≤ (pushedCocycleClass E hE n).ker := by
  intro z hz
  have h1 := cob_of_pi B n z hz
  refine pi_of_cob A n _ ?_
  rw [iCocycles_mk]
  exact cob_ext E hE n h1

theorem pi_surj (n : ℕ) : Function.Surjective (π B n).hom.toAddMonoidHom := fun c => by
  induction c using groupCohomology_induction_on with
  | h z => exact ⟨z, rfl⟩

def extCoh (n : ℕ) : groupCohomology B n →+ groupCohomology A n :=
  AddMonoidHom.liftOfSurjective (π B n).hom.toAddMonoidHom
    (pi_surj n) ⟨pushedCocycleClass E hE n, ker_le E hE n⟩

theorem extCoh_pi (n : ℕ) (z : cocycles B n) :
    extCoh E hE n (π B n z) = π A n (cocyclesMk _ (d_extend_cocycle_eq_zero E hE n z)) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

theorem map_ext {φ : A ⟶ B} (hs : ∀ b, φ.hom (E b) = b) (n : ℕ) (c : groupCohomology B n) :
    (groupCohomology.map (.id Γ) φ n).hom (extCoh E hE n c) = c := by
  induction c using groupCohomology_induction_on with
  | h z =>
    rw [show (groupCohomology.π B n).hom z = π B n z from rfl, extCoh_pi]
    have h2 := congr($(π_map (.id Γ) φ n).hom (cocyclesMk _ (d_extend_cocycle_eq_zero E hE n z)))
    refine h2.trans (congrArg (π B n) ?_)
    apply (ModuleCat.mono_iff_injective (iCocycles B n)).1 inferInstance
    refine (map_pi (.id Γ) φ n _).trans ?_
    rw [iCocycles_mk]
    funext x
    exact hs _

end CocycleExtensionMap
end ArithmeticGroupCohomology
end
end
