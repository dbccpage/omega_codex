import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory
variable {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] {E X Y Z : Cx A} {𝔟 : Ideal A}
  {𝔠 : Ideal (ℕ → A)} {n g : ℤ} {r p : ℕ}

abbrev pw (X : Cx A) : Cx (ℕ → A) := OperatorCalculus.pi fun _ : ℕ => X
abbrev ph (f : ℕ → (X ⟶ Y)) : pw X ⟶ pw Y := OperatorCalculus.piMap (Y := fun _ => X) (Y' := fun _ => Y) f

variable (X Y) in
def powerLinearMap (i j : ℤ) : (ℕ → X.X i →ₗ[A] Y.X j) →ₗ[ℕ → A] (pw X).X i →ₗ[ℕ → A] (pw Y).X j where
  toFun f := ⟨⟨fun x m => f m (x m), fun _ _ => funext fun m => (f m).map_add _ _⟩, fun _ _ => funext fun m => (f m).map_smul _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pl {i j : ℤ} (f : ℕ → X.X i →ₗ[A] Y.X j) : (pw X).X i →ₗ[ℕ → A] (pw Y).X j := (powerLinearMap X Y i j).toFun f

def pm : (ℕ → Mat X Y) →+ Mat (pw X) (pw Y) := .mk' (fun f i j => pl fun m => f m i j) fun _ _ => rfl

theorem mat_powerHom (f : ℕ → (X ⟶ Y)) : mat (ph f) = pm fun m => mat (f m) := by
  funext i j
  change _ = pl fun m => mat (f m) i j
  obtain rfl | h := eq_or_ne i j
  · simp only [mat_same]; rfl
  · simp only [mat_ne _ h]; rfl

theorem mat_id : mat (𝟙 (pw X)) = pm fun _ => mat (𝟙 X) := mat_powerHom fun _ => 𝟙 X

theorem word_powerMat (κ : Cap r → Mat X X) : ∀ η, word (fun c => pm fun _ => κ c) η = pm fun _ => word κ η
  | [] => mat_id
  | c :: η => by rw [word, word_powerMat κ η]; rfl

theorem powerMat_sum {α : Type} (s : ℤ → Finset α) (f : α → ℕ → Mat X Y) :
    (fun i => ∑ a ∈ s i, pm (f a) i) = pm fun m i => ∑ a ∈ s i, f a m i := by
  funext i j
  rw [Finset.sum_apply]
  exact (map_sum (powerLinearMap X Y i j) (fun a m => f a m i j) _).symm.trans (congrArg pl (by funext m; simp))

def frame (Φ : Frame r E X) : Frame r (pw E) (pw X) :=
  ⟨pw Φ.W, fun s => pw (Φ.B s), fun s => ph fun _ => Φ.incl s, ph fun _ => Φ.proj, fun s => pm fun _ => Φ.aug s, pm fun _ => Φ.Θ,
    pm fun _ => Φ.i₀, fun s c => pm fun _ => Φ.capB s c, fun c => pm fun _ => Φ.capW c, fun c => pm fun _ => Φ.capX c⟩

def op {Φ : Frame r E X} (f : ℕ → Φ.FrameOperator) : (frame Φ).FrameOperator :=
  ⟨ph fun m => (f m).onE, ph fun m => (f m).onX, ph fun m => (f m).onW, fun s => ph fun m => (f m).onB s⟩

theorem isSplit {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSplit f g) : IsSplit (ph fun _ => f) (ph fun _ => g) := by
  refine ⟨congrArg (fun f => ph fun _ => f) h.1, fun i => ?_⟩
  obtain ⟨r, s, a, b, c⟩ := h.2 i
  let P {M N : ModuleCat A} (f : M ⟶ N) := (OperatorCalculus.piMod (A := fun _ : ℕ => A)).map (X := fun _ => M) (Y := fun _ => N) fun _ => f
  exact ⟨P r, P s, congrArg P a, congrArg P b, congrArg P c⟩

variable [IsNoetherianRing A]
section
variable (e : 𝔠 = 𝔟.map (Pi.constRingHom ℕ A))
include e

theorem small {x : ℕ → M} : x ∈ 𝔠 • (⊤ : Submodule (ℕ → A) (ℕ → M)) ↔ ∀ m, x m ∈ 𝔟 • (⊤ : Submodule A M) := by
  subst e
  constructor
  · refine fun h m => Submodule.smul_induction_on h (fun a ha y _ => ?_) fun _ _ => add_mem
    exact Submodule.smul_mem_smul (r := a m) ((Ideal.map_le_iff_le_comap (f := Pi.constRingHom ℕ A) (I := 𝔟)
      (K := 𝔟.comap (Pi.evalRingHom (fun _ => A) m))).2 le_rfl ha) trivial
  · induction 𝔟, IsNoetherian.noetherian 𝔟 using Submodule.fg_induction generalizing x with
    | singleton a =>
      intro h
      simp only [Ideal.submodule_span_eq, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h
      choose y _ hy using h
      rw [← funext hy]
      exact Submodule.smul_mem_smul (n := y) (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self a)) trivial
    | sup I J _ _ hI hJ =>
      intro h
      simp only [Ideal.map_sup, Submodule.sup_smul, Submodule.mem_sup] at h ⊢
      choose y hy z hz h using h
      exact ⟨y, hI hy, z, hJ hz, funext h⟩

theorem mem_iff {x : ℕ → A} : x ∈ 𝔠 ↔ ∀ m, x m ∈ 𝔟 := by
  have : x ∈ 𝔠 * ⊤ ↔ ∀ m, x m ∈ 𝔟 * ⊤ := small e
  simpa using this

theorem powerLinearMap_mem_smul_top {i j : ℤ} {f : ℕ → X.X i →ₗ[A] Y.X j} (h : ∀ m, f m ∈ 𝔟 • (⊤ : Submodule A _)) : pl f ∈ 𝔠 • (⊤ : Submodule (ℕ → A) _) :=
  small_map (powerLinearMap X Y i j) ((small e).2 h)

theorem isChainMapMod_power {f : ℕ → Mat X Y} (h : ∀ m, IsChainMapMod 𝔟 n (f m)) : IsChainMapMod 𝔠 n (pm f) := fun i j k => powerLinearMap_mem_smul_top e fun m => h m i j k

theorem null {f : ℕ → Mat X Y} {F} (h : ∀ m, Null 𝔟 n (f m)) (k : F = pm f) : Null 𝔠 n F := by
  subst k
  intro i j k
  choose a b h using fun m => h m i j k
  exact ⟨pl a, pl b, powerLinearMap_mem_smul_top e h⟩

theorem inter {f : Mat X Y} {a : ℕ → (X ⟶ X)} {b : ℕ → (Y ⟶ Y)} (h : ∀ m, Inter 𝔟 n f (a m) (b m)) : Inter 𝔠 n (pm fun _ => f) (ph a) (ph b) :=
  null e h (by rw [mat_powerHom, mat_powerHom]; rfl)

theorem inter' {f : X ⟶ Y} {a : ℕ → (X ⟶ X)} {b : ℕ → (Y ⟶ Y)} (h : ∀ m, Inter 𝔟 n (mat f) (a m) (b m)) :
    Inter 𝔠 n (mat (ph fun _ => f)) (ph a) (ph b) := by
  rw [mat_powerHom]; exact inter e h

theorem deriv {D : Derivation ℤ A (A ⧸ 𝔟)} {κ : Mat X X} (h : IsDeriv D κ) : ∃ D' : Derivation ℤ (ℕ → A) ((ℕ → A) ⧸ 𝔠),
    (∀ a b, D a = Ideal.Quotient.mk _ b → D' (fun _ => a) = Ideal.Quotient.mk _ fun _ => b) ∧ IsDeriv D' (pm fun _ => κ) := by
  choose d hd using fun a => Ideal.Quotient.mk_surjective (D a)
  have q (a b : ℕ → A) : Ideal.Quotient.mk 𝔠 a = Ideal.Quotient.mk 𝔠 b ↔ ∀ m, Ideal.Quotient.mk 𝔟 (a m) = Ideal.Quotient.mk 𝔟 (b m) := by
    simp only [Ideal.Quotient.eq, mem_iff e, Pi.sub_apply]
  have Q {i} (a b : ℕ → X.X i) : Submodule.Quotient.mk (p := 𝔠 • (⊤ : Submodule (ℕ → A) _)) a = Submodule.Quotient.mk b ↔
      ∀ m, Submodule.Quotient.mk (p := 𝔟 • (⊤ : Submodule A _)) (a m) = Submodule.Quotient.mk (b m) := by
    simp only [Submodule.Quotient.eq, small e, Pi.sub_apply]
  obtain ⟨c, c1, c2⟩ := h
  choose k hk using fun i x => Submodule.Quotient.mk_surjective _ (c i x)
  let D₀ : (ℕ → A) →+ (ℕ → A) ⧸ 𝔠 := .mk' (fun a => Ideal.Quotient.mk _ (d ∘ a)) fun a b => (q _ (d ∘ a + d ∘ b)).2 (by simp [hd])
  refine ⟨.mk' D₀.toIntLinearMap fun a b => (q (d ∘ (a * b)) (a * d ∘ b + b * d ∘ a)).2 (by simp [hd, Algebra.smul_def]),
    fun a b h => (q _ _).2 fun _ => (hd a).trans h,
    fun i => .mk' (fun x => Submodule.Quotient.mk (k i ∘ x)) fun (x y : ℕ → X.X i) => (Q (k i ∘ (x + y)) (k i ∘ x + k i ∘ y)).2 (by simp [hk]),
    fun i a b (x : ℕ → X.X i) h => (Q (k i ∘ (a • x)) (a • k i ∘ x + b • x)).2 fun m => ?_, fun i j x y ij h => (Q _ _).2 fun m => ?_⟩
  · simpa [hk] using c1 i (a m) (b m) (x m) ((hd _).symm.trans ((q (d ∘ a) _).1 h m))
  · exact (hk _ _).trans (c2 i j (x m) (y m) ij ((hk _ _).symm.trans ((Q (k i ∘ x) _).1 h m)))
end

variable {Φ : Frame r E X} {u : Fin (r + 1) → A} {f : ℕ → Φ.FrameOperator}

omit [IsNoetherianRing A] in
theorem iu : ParameterIdeal (fun a (_ : ℕ) => u a) = (ParameterIdeal u).map (Pi.constRingHom ℕ A) := by
  rw [ParameterIdeal, ParameterIdeal, Ideal.map_span, ← Set.range_comp]; rfl

omit [IsNoetherianRing A] in
theorem spanPSupIU_const_eq_map : spanPSupIU p (fun a (_ : ℕ) => u a) = (spanPSupIU p u).map (Pi.constRingHom ℕ A) := by
  rw [spanPSupIU, spanPSupIU, Ideal.map_sup, iu, Ideal.map_span _ {_}, Set.image_singleton, map_natCast]

theorem laws {Z dZ} (h : Φ.Laws p u g Z dZ) : (frame Φ).Laws p (fun a _ => u a) g (fun s => ph fun _ => Z s) fun a => ph fun _ => dZ a where
  augmentation_compatibility s := isChainMapMod_power iu fun _ => h.augmentation_compatibility s
  Theta_isChainMap := isChainMapMod_power iu fun _ => h.Theta_isChainMap
  iZero_isChainMap := isChainMapMod_power spanPSupIU_const_eq_map fun _ => h.iZero_isChainMap
  capB_isChainMap s c := isChainMapMod_power spanPSupIU_const_eq_map fun _ => h.capB_isChainMap s c
  capW_isChainMap c := isChainMapMod_power spanPSupIU_const_eq_map fun _ => h.capW_isChainMap c
  capX_isChainMap c := isChainMapMod_power spanPSupIU_const_eq_map fun _ => h.capX_isChainMap c
  cap_incl c := null spanPSupIU_const_eq_map (fun _ => h.cap_incl c) (by simp only [frame, mat_powerHom]; rfl)
  cap_proj c := null spanPSupIU_const_eq_map (fun _ => h.cap_proj c) (by simp only [frame, mat_powerHom]; rfl)
  deriv a := by
    obtain ⟨D, h1, h2⟩ := h.deriv a
    obtain ⟨D', k1, k2⟩ := deriv spanPSupIU_const_eq_map h2
    refine ⟨D', fun b => ?_, k2⟩
    have := h1 b
    split_ifs at this ⊢
    exacts [k1 _ 1 this, k1 _ 0 this]
  units a := null Ideal.map_bot.symm (fun _ => h.units a) (by simp only [frame, mat_id]; rfl)
  point := h.point.elim fun k hk => ⟨pm fun _ => k, isChainMapMod_power iu fun _ => hk.1, null iu (fun _ => hk.2) (by rw [mat_id]; rfl)⟩
  Θ_incl s := null iu (fun _ => h.Θ_incl s) (by simp only [frame, mat_powerHom]; rfl)
  i₀_Z := null spanPSupIU_const_eq_map (fun _ => h.i₀_Z) (by simp only [frame, mat_powerHom]; rfl)
  mirror η e := (h.mirror η e).elim fun k hk => ⟨pm fun _ => k, isChainMapMod_power spanPSupIU_const_eq_map fun _ => hk.1,
    null spanPSupIU_const_eq_map (fun _ => hk.2.1) (by simp only [frame, mat_powerHom, word_powerMat]; rfl),
    null spanPSupIU_const_eq_map (fun _ => hk.2.2) (by simp only [mat_powerHom, ← map_zsmul, ← map_sum]; rw [Finset.sum_fn]; rfl)⟩

theorem isBdry (h : ∀ m, (f m).IsBdry u g) : (op f).IsBdry (fun a _ => u a) g :=
  ⟨inter' iu fun m => (h m).incl, inter' iu fun m => (h m).proj, inter iu fun m => (h m).aug⟩

omit [IsNoetherianRing A] in
theorem square {f : X ⟶ Y} {a : ℕ → (X ⟶ X)} {b : ℕ → (Y ⟶ Y)} (h : ∀ m, a m ≫ f = f ≫ b m) : ph a ≫ ph (fun _ => f) = ph (fun _ => f) ≫ ph b := by
  simp only [← OperatorCalculus.piMap_comp, h]

theorem isZeta (h : ∀ m, (f m).IsZeta p u g) : (op f).IsZeta p (fun a _ => u a) g where
  incl s := square fun m => (h m).incl s
  proj := square fun m => (h m).proj
  aug s := by choose c hc k using fun m => (h m).aug s; have := inter iu k; exact ⟨c, Pi.isUnit_iff.2 hc, this⟩
  i₀ := by choose c hc k using fun m => (h m).i₀; have := inter spanPSupIU_const_eq_map k; exact ⟨c, Pi.isUnit_iff.2 hc, this⟩
  capB s c := inter spanPSupIU_const_eq_map fun m => (h m).capB s c
  capW c := inter spanPSupIU_const_eq_map fun m => (h m).capW c
  capX c := inter spanPSupIU_const_eq_map fun m => (h m).capX c

theorem isPolar {b} (h : ∀ m, (f m).IsPolar p u g b) : (op f).IsPolar p (fun a _ => u a) g b where
  ends s := by
    choose k h1 h2 using fun m => (h m).ends s
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_power spanPSupIU_const_eq_map (h1 · η), null spanPSupIU_const_eq_map h2 ?_⟩
    simp only [frame, word_powerMat]
    exact congrArg₂ (· - ·) (mat_powerHom _) (powerMat_sum (fun i => words r (b i)) fun η m => k m η ∘[g] Φ.aug s ∘[deg η] word (Φ.capB s) η)
  pole := by
    choose k h1 h2 using fun m => (h m).pole
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_power spanPSupIU_const_eq_map (h1 · η), null spanPSupIU_const_eq_map h2 ?_⟩
    simp only [frame, word_powerMat]
    exact congrArg₂ (· - ·) (mat_powerHom fun m => Φ.proj ≫ (f m).onX)
      (powerMat_sum (fun i => words r (b i)) fun η m => word Φ.capX η ∘[-g - r] Φ.i₀ ∘[g + r - deg η] k m η)

end ArtinAllFields.CyclicPatchedModules.MovedPoints
