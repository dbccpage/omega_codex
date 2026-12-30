import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.Pat.FrameProduct
open CategoryTheory ArtinAllFields.CyclicPatchedModules
open ArtinAllFields.OperatorCalculus (pi piMap)
variable {I : Type} {A M : I → Type} [∀ m, CommRing (A m)] [∀ m, AddCommGroup (M m)] [∀ m, Module (A m) (M m)] {E X Y Z : ∀ m, Cx (A m)}
  {𝔟 : ∀ m, Ideal (A m)} {𝔠 : Ideal (∀ m, A m)} {n g : ℤ} {r p : ℕ}

variable (X Y) in
def productLinearMap (i j : ℤ) : (∀ m, (X m).X i →ₗ[A m] (Y m).X j) →ₗ[∀ m, A m] (pi X).X i →ₗ[∀ m, A m] (pi Y).X j where
  toFun f := ⟨⟨fun x m => f m (x m), fun _ _ => funext fun m => (f m).map_add _ _⟩, fun _ _ => funext fun m => (f m).map_smul _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pl {i j : ℤ} (f : ∀ m, (X m).X i →ₗ[A m] (Y m).X j) : (pi X).X i →ₗ[∀ m, A m] (pi Y).X j := (productLinearMap X Y i j).toFun f

def pm : (∀ m, Mat (X m) (Y m)) →+ Mat (pi X) (pi Y) := .mk' (fun f i j => pl fun m => f m i j) fun _ _ => rfl

theorem mat_piMap (f : ∀ m, X m ⟶ Y m) : mat (piMap f) = pm fun m => mat (f m) := by
  funext i j
  change _ = pl fun m => mat (f m) i j
  obtain rfl | h := eq_or_ne i j
  · simp only [mat_same]; rfl
  · simp only [mat_ne _ h]; rfl

theorem mat_id : mat (𝟙 (pi X)) = pm fun m => mat (𝟙 (X m)) := mat_piMap fun m => 𝟙 (X m)

theorem word_piMat (κ : ∀ m, Cap r → Mat (X m) (X m)) : ∀ η, word (fun c => pm fun m => κ m c) η = pm fun m => word (κ m) η
  | [] => mat_id
  | c :: η => by rw [word, word_piMat κ η]; rfl

theorem piMat_sum {α : Type} (s : ℤ → Finset α) (f : α → ∀ m, Mat (X m) (Y m)) :
    (fun i => ∑ a ∈ s i, pm (f a) i) = pm fun m i => ∑ a ∈ s i, f a m i := by
  funext i j
  rw [Finset.sum_apply]
  exact (map_sum (productLinearMap X Y i j) (fun a m => f a m i j) _).symm.trans (congrArg pl (by funext m; simp))

def frame (Φ : ∀ m, Frame r (E m) (X m)) : Frame r (pi E) (pi X) :=
  ⟨pi fun m => (Φ m).W, fun s => pi fun m => (Φ m).B s, fun s => piMap fun m => (Φ m).incl s, piMap fun m => (Φ m).proj,
    fun s => pm fun m => (Φ m).aug s, pm fun m => (Φ m).Θ, pm fun m => (Φ m).i₀, fun s c => pm fun m => (Φ m).capB s c,
    fun c => pm fun m => (Φ m).capW c, fun c => pm fun m => (Φ m).capX c⟩

def op {Φ : ∀ m, Frame r (E m) (X m)} (f : ∀ m, (Φ m).FrameOperator) : (frame Φ).FrameOperator :=
  ⟨piMap fun m => (f m).onE, piMap fun m => (f m).onX, piMap fun m => (f m).onW, fun s => piMap fun m => (f m).onB s⟩

def opHom (Φ : ∀ m, Frame r (E m) (X m)) : (∀ m, (Φ m).FrameOperator) →* (frame Φ).FrameOperator := ⟨⟨op, rfl⟩, fun _ _ => rfl⟩

theorem isSplit {f : ∀ m, X m ⟶ Y m} {g : ∀ m, Y m ⟶ Z m} (h : ∀ m, IsSplit (f m) (g m)) : IsSplit (piMap f) (piMap g) := by
  refine ⟨congrArg piMap (funext fun m => (h m).1), fun i => ?_⟩
  choose r s a b c using fun m => (h m).2 i
  let P {M N : ∀ m, ModuleCat (A m)} (f : ∀ m, M m ⟶ N m) := OperatorCalculus.piMod.map (X := M) (Y := N) f
  exact ⟨P r, P s, congrArg P (funext a), congrArg P (funext b), congrArg P (funext c)⟩

variable (𝔟 𝔠) in
def IsProd : Prop := 𝔠.FG ∧ ∀ m, 𝔠.map (Pi.evalRingHom A m) = 𝔟 m

section
variable (e : IsProd 𝔟 𝔠)
include e

theorem small {x : ∀ m, M m} : x ∈ 𝔠 • (⊤ : Submodule (∀ m, A m) (∀ m, M m)) ↔ ∀ m, x m ∈ 𝔟 m • (⊤ : Submodule (A m) (M m)) := by
  simp only [← e.2]
  refine ⟨fun h m => Submodule.smul_induction_on h (fun a ha y _ => ?_) fun _ _ => add_mem, OperatorCalculus.CoefficientChange.pi_mem e.1 x⟩
  exact Submodule.smul_mem_smul (r := a m) (Ideal.mem_map_of_mem _ ha) trivial

theorem mem_iff {x : ∀ m, A m} : x ∈ 𝔠 ↔ ∀ m, x m ∈ 𝔟 m := by
  have : x ∈ 𝔠 * ⊤ ↔ ∀ m, x m ∈ 𝔟 m * ⊤ := small e
  simpa using this

theorem piLinearMap_mem_smul_top {i j : ℤ} {f : ∀ m, (X m).X i →ₗ[A m] (Y m).X j} (h : ∀ m, f m ∈ 𝔟 m • (⊤ : Submodule (A m) _)) :
    pl f ∈ 𝔠 • (⊤ : Submodule (∀ m, A m) _) := small_map (productLinearMap X Y i j) ((small e).2 h)

theorem isChainMapMod_product {f : ∀ m, Mat (X m) (Y m)} (h : ∀ m, IsChainMapMod (𝔟 m) n (f m)) : IsChainMapMod 𝔠 n (pm f) := fun i j k => piLinearMap_mem_smul_top e fun m => h m i j k

theorem null {f : ∀ m, Mat (X m) (Y m)} {F} (h : ∀ m, Null (𝔟 m) n (f m)) (k : F = pm f) : Null 𝔠 n F := by
  subst k
  intro i j k
  choose a b h using fun m => h m i j k
  exact ⟨pl a, pl b, piLinearMap_mem_smul_top e h⟩

theorem inter {f : ∀ m, Mat (X m) (Y m)} {a : ∀ m, X m ⟶ X m} {b : ∀ m, Y m ⟶ Y m} (h : ∀ m, Inter (𝔟 m) n (f m) (a m) (b m)) :
    Inter 𝔠 n (pm f) (piMap a) (piMap b) := null e h (by rw [mat_piMap, mat_piMap]; rfl)

theorem inter' {f : ∀ m, X m ⟶ Y m} {a : ∀ m, X m ⟶ X m} {b : ∀ m, Y m ⟶ Y m} (h : ∀ m, Inter (𝔟 m) n (mat (f m)) (a m) (b m)) :
    Inter 𝔠 n (mat (piMap f)) (piMap a) (piMap b) := by
  rw [mat_piMap]; exact inter e h

theorem deriv {D : ∀ m, Derivation ℤ (A m) (A m ⧸ 𝔟 m)} {κ : ∀ m, Mat (X m) (X m)} (h : ∀ m, IsDeriv (D m) (κ m)) :
    ∃ D', IsDeriv (𝔟 := 𝔠) D' (pm κ) ∧ ∀ a b : ∀ m, A m, (∀ m, D m (a m) = Ideal.Quotient.mk _ (b m)) → D' a = Ideal.Quotient.mk _ b := by
  choose d hd using fun (a : ∀ m, A m) m => Ideal.Quotient.mk_surjective (D m (a m))
  have q (a b : ∀ m, A m) : Ideal.Quotient.mk 𝔠 a = Ideal.Quotient.mk 𝔠 b ↔ ∀ m, Ideal.Quotient.mk (𝔟 m) (a m) = Ideal.Quotient.mk _ (b m) := by
    simp only [Ideal.Quotient.eq, mem_iff e, Pi.sub_apply]
  have Q {i} (a b : ∀ m, (X m).X i) : Submodule.Quotient.mk (p := 𝔠 • (⊤ : Submodule (∀ m, A m) _)) a = Submodule.Quotient.mk b ↔
      ∀ m, Submodule.Quotient.mk (p := 𝔟 m • (⊤ : Submodule (A m) _)) (a m) = Submodule.Quotient.mk (b m) := by
    simp only [Submodule.Quotient.eq, small e, Pi.sub_apply]
  choose c c1 c2 using h
  choose k hk using fun i (x : ∀ m, (X m).X i) m => Submodule.Quotient.mk_surjective _ (c m i (x m))
  let D₀ : (∀ m, A m) →+ (∀ m, A m) ⧸ 𝔠 := .mk' (fun a => Ideal.Quotient.mk _ (d a)) fun a b => (q _ (d a + d b)).2 (by simp [hd])
  refine ⟨.mk' D₀.toIntLinearMap fun a b => (q (d (a * b)) (a * d b + b * d a)).2 (by simp [hd, Algebra.smul_def]),
    ⟨fun i => .mk' (fun x => Submodule.Quotient.mk (k i x)) fun (x y : ∀ m, (X m).X i) => (Q (k i (x + y)) (k i x + k i y)).2 (by simp [hk]),
    fun i a b (x : ∀ m, (X m).X i) h => (Q (k i (a • x)) (a • k i x + b • x)).2 fun m => ?_, fun i j x y ij h => (Q _ _).2 fun m => ?_⟩,
    fun a b h => (q _ _).2 fun m => (hd a m).trans (h m)⟩
  · simpa [hk] using c1 m i (a m) (b m) (x m) ((hd _ _).symm.trans ((q (d a) _).1 h m))
  · exact (hk _ _ _).trans (c2 m i j (x m) (y m) ij ((hk _ _ _).symm.trans ((Q (k i x) _).1 h m)))
end

variable {Φ : ∀ m, Frame r (E m) (X m)} {u : Fin (r + 1) → ∀ m, A m} {f : ∀ m, (Φ m).FrameOperator}

theorem iu : IsProd (fun m => ParameterIdeal (u · m)) (ParameterIdeal u) := ⟨Submodule.fg_span (Set.finite_range u), fun _ => map_parameterIdeal_eq_comp _ u⟩

theorem isProd_spanPSupIU : IsProd (fun m => spanPSupIU p (u · m)) (spanPSupIU p u) := ⟨(Submodule.fg_span_singleton _).sup iu.1, fun _ => map_span_prime_sup_parameterIdeal _ p u⟩

theorem laws {Z : ∀ m, Bool → (E m ⟶ E m)} {dZ : ∀ m, Fin (r + 1) → (E m ⟶ E m)} (h : ∀ m, (Φ m).Laws p (u · m) g (Z m) (dZ m)) :
    (frame Φ).Laws p u g (fun s => piMap (Z · s)) fun a => piMap (dZ · a) where
  augmentation_compatibility s := isChainMapMod_product iu fun m => (h m).augmentation_compatibility s
  Theta_isChainMap := isChainMapMod_product iu fun m => (h m).Theta_isChainMap
  iZero_isChainMap := isChainMapMod_product isProd_spanPSupIU fun m => (h m).iZero_isChainMap
  capB_isChainMap s c := isChainMapMod_product isProd_spanPSupIU fun m => (h m).capB_isChainMap s c
  capW_isChainMap c := isChainMapMod_product isProd_spanPSupIU fun m => (h m).capW_isChainMap c
  capX_isChainMap c := isChainMapMod_product isProd_spanPSupIU fun m => (h m).capX_isChainMap c
  cap_incl c := null isProd_spanPSupIU (fun m => (h m).cap_incl c) (by simp only [frame, mat_piMap]; rfl)
  cap_proj c := null isProd_spanPSupIU (fun m => (h m).cap_proj c) (by simp only [frame, mat_piMap]; rfl)
  deriv a := by
    choose D h1 h2 using fun m => (h m).deriv a
    obtain ⟨D', k2, k1⟩ := deriv isProd_spanPSupIU h2
    refine ⟨D', fun b => ?_, k2⟩
    split_ifs with e
    exacts [k1 _ 1 fun m => (h1 m b).trans (if_pos e), k1 _ 0 fun m => (h1 m b).trans (if_neg e)]
  units a := null ⟨Submodule.fg_bot, fun _ => Ideal.map_bot⟩ (fun m => (h m).units a) (by simp only [frame, mat_id]; rfl)
  point := by choose k a b using fun m => (h m).point; exact ⟨pm k, isChainMapMod_product iu a, null iu b (by rw [mat_id]; rfl)⟩
  Θ_incl s := null iu (fun m => (h m).Θ_incl s) (by simp only [frame, mat_piMap]; rfl)
  i₀_Z := null isProd_spanPSupIU (fun m => (h m).i₀_Z) (by simp only [frame, mat_piMap]; rfl)
  mirror η e := by
    choose k a b c using fun m => (h m).mirror η e
    exact ⟨pm k, isChainMapMod_product isProd_spanPSupIU a, null isProd_spanPSupIU b (by simp only [frame, mat_piMap, word_piMat]; rfl),
      null isProd_spanPSupIU c (by simp only [mat_piMap, ← map_zsmul, ← map_sum]; rw [Finset.sum_fn]; rfl)⟩

theorem isBdry (h : ∀ m, (f m).IsBdry (u · m) g) : (op f).IsBdry u g :=
  ⟨inter' iu fun m => (h m).incl, inter' iu fun m => (h m).proj, inter iu fun m => (h m).aug⟩

theorem square {f : ∀ m, X m ⟶ Y m} {a : ∀ m, X m ⟶ X m} {b : ∀ m, Y m ⟶ Y m} (h : ∀ m, a m ≫ f m = f m ≫ b m) : piMap a ≫ piMap f = piMap f ≫ piMap b := by
  simp only [← OperatorCalculus.piMap_comp, h]

theorem isZeta (h : ∀ m, (f m).IsZeta p (u · m) g) : (op f).IsZeta p u g where
  incl s := square fun m => (h m).incl s
  proj := square fun m => (h m).proj
  aug s := by choose c hc k using fun m => (h m).aug s; have := inter iu k; exact ⟨c, Pi.isUnit_iff.2 hc, this⟩
  i₀ := by choose c hc k using fun m => (h m).i₀; have := inter isProd_spanPSupIU k; exact ⟨c, Pi.isUnit_iff.2 hc, this⟩
  capB s c := inter isProd_spanPSupIU fun m => (h m).capB s c
  capW c := inter isProd_spanPSupIU fun m => (h m).capW c
  capX c := inter isProd_spanPSupIU fun m => (h m).capX c

theorem isPolar {b} (h : ∀ m, (f m).IsPolar p (u · m) g b) : (op f).IsPolar p u g b where
  ends s := by
    choose k h1 h2 using fun m => (h m).ends s
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_product isProd_spanPSupIU (h1 · η), null isProd_spanPSupIU h2 ?_⟩
    simp only [frame, word_piMat]
    exact congrArg₂ (· - ·) (mat_piMap _) (piMat_sum (fun i => words r (b i)) fun η m => k m η ∘[g] (Φ m).aug s ∘[deg η] word ((Φ m).capB s) η)
  pole := by
    choose k h1 h2 using fun m => (h m).pole
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_product isProd_spanPSupIU (h1 · η), null isProd_spanPSupIU h2 ?_⟩
    simp only [frame, word_piMat]
    exact congrArg₂ (· - ·) (mat_piMap fun m => (Φ m).proj ≫ (f m).onX)
      (piMat_sum (fun i => words r (b i)) fun η m => word (Φ m).capX η ∘[-g - r] (Φ m).i₀ ∘[g + r - deg η] k m η)

end ArtinAllFields.Pat.FrameProduct
