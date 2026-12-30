import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPoint
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.SheetModuleAgreement
open CategoryTheory ArtinAllFields ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev ArtinAllFields.CyclicPatchedModules

section
theorem quot_iff {A : Type} [CommRing A] {X Y : OperatorCalculus.Cx A} {f g : X ⟶ Y} :
    OperatorCalculus.Htpy f g ↔ (HomotopyCategory.quotient _ _).map f = (HomotopyCategory.quotient _ _).map g :=
  ⟨fun h => HomotopyCategory.eq_of_homotopy _ _ h.some, fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩⟩

variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y Y' : OperatorCalculus.Cx A} {z : End Y} {z' : End Y'} {j : ℤ}

theorem pow_comp {f : Y ⟶ Y'} (h : OperatorCalculus.Htpy (z ≫ f) (f ≫ z')) : ∀ n : ℕ, OperatorCalculus.Htpy ((z ^ n : End Y) ≫ f) (f ≫ (z' ^ n : End Y'))
  | 0 => by simp [quot_iff, pow_zero, End.one_def]
  | n + 1 => by
    have a := pow_comp h n
    simp only [quot_iff, Functor.map_comp, pow_succ, End.mul_def] at a h ⊢
    rw [Category.assoc, a, ← Category.assoc, h, Category.assoc]

theorem mul_mem_of_intertwine (h : OperatorCalculus.Cuts x z' j) (hz : OperatorCalculus.Cuts x z j) {a : Y' ⟶ Y} {b : Y ⟶ Y'} {c : A}
    (e1 : OperatorCalculus.Htpy (a ≫ b) (c • 𝟙 Y')) (e2 : OperatorCalculus.Htpy (z ≫ b) (b ≫ z')) {r : R} (hr : r ∈ OperatorCalculus.ideal x z j) : x c * r ∈ OperatorCalculus.ideal x z' j := by
  have k {Y Y' : OperatorCalculus.Cx A} {f g : Y ⟶ Y'} (e : f = g) : OperatorCalculus.Null x (f - g) := OperatorCalculus.Htpy.null x ⟨.ofEq e⟩
  obtain ⟨n, s⟩ := hz.riesz j
  obtain ⟨v, hv⟩ := h.exists_val z'
  have hv' : ∀ m : ℕ, OperatorCalculus.Val x z' j (z' ^ m) (v ^ m) := fun m => by
    induction m with
    | zero => simpa using OperatorCalculus.val_one
    | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul hv (.inr (k rfl))
  have e : OperatorCalculus.Htpy (c • (z' ^ n : End Y') : Y' ⟶ Y') (a ≫ (z ^ n : End Y) ≫ b) := by
    have e3 := pow_comp e2 n
    simp only [quot_iff, Functor.map_comp] at e1 e3 ⊢
    rw [e3, ← Category.assoc, e1, ← Functor.map_comp, Linear.smul_comp, Category.id_comp]
  have hc : OperatorCalculus.Val x z' j (a ≫ (z ^ n : End Y) ≫ b) (x c * v ^ n) := ((hv' n).smul c).congr (k rfl) (OperatorCalculus.Htpy.null x e)
  have m := h.mul_mem_ideal s hc hr
  have u := (h.isUnit hv).pow n
  rw [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
  rw [map_mul, map_mul, map_pow, mul_comm (Ideal.Quotient.mk _ (x c)), mul_assoc, u.mul_right_eq_zero] at m
  rwa [map_mul]
end

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] {Pa : Patched E O}

theorem agree_off (H : Pa.Imports) (hS : S.Full) {δ : S.Tor (n + 1) →ₜ* Γ} {e e' : ℕ → Bool} {y : (ℕ → Iwasawa O Γ) →+* R}
    {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} (hl : ∀ m, ∀ l ∈ w m, IsLetter l) {j : ℤ} {I I' : Ideal R}
    {v : End (OperatorCalculus.pi fun _ : ℕ => (Pa.ch δ).Y (S.ends e (n + 1))) → R} {v' : End (OperatorCalculus.pi fun _ : ℕ => (Pa.ch δ).Y (S.ends e' (n + 1))) → R}
    (D : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) j I v) (D' : OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e' w) j I' v')
    {b : S.𝔸 O (n + 1)} (hb : ∀ J, S.IsFamily J → ¬ (J ∈ S.ends e (n + 1) ↔ J ∈ S.ends e' (n + 1)) → b ∈ S.famIdeal O J) :
    ∃ k : ℕ, ∀ r ∈ I, base y (push O δ b) ^ k * r ∈ I' := by
  obtain ⟨k, f, g, -, gf, com⟩ := H.equiv_off hS (δ := δ) (isSupport_ends e) (isSupport_ends e') hb
  refine ⟨k, fun r hr => ?_⟩
  have word : ∀ z : List (S.LevelClassGroup → Iwasawa O Γ), (∀ l ∈ z, IsLetter l) → OperatorCalculus.Htpy (Pa.on δ e z ≫ f) (f ≫ Pa.on δ e' z) := fun z hz => by
    induction z with
    | nil => simp [quot_iff, Patched.on, Chains.word, End.one_def]
    | cons l z ih =>
      have a := ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
      have b : OperatorCalculus.Htpy ((Pa.ch δ).Z (S.ends e (n + 1)) S l ≫ f) (f ≫ (Pa.ch δ).Z (S.ends e' (n + 1)) S l) :=
        (com (.zeta S le_rfl l (hz l List.mem_cons_self))).1
      simp only [Patched.on, Chains.word, List.map_cons, List.prod_cons, End.mul_def, End.of, quot_iff, Functor.map_comp] at a b ⊢
      rw [Category.assoc, b, ← Category.assoc, a, Category.assoc]
  have kr : ∀ m : ℕ, base y (push O δ b) ^ k * r ∈ I' ⊔ maximalIdeal R ^ m := fun m => by
    let q := Ideal.Quotient.mk (maximalIdeal R ^ m)
    have nil : IsNilpotent ((maximalIdeal R).map q) := ⟨m, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
    obtain ⟨c, i, -⟩ := D _ q nil
    obtain ⟨c', i', -⟩ := D' _ q nil
    have := mul_mem_of_intertwine c' c (c := fun _ : ℕ => push O δ b ^ k)
      (a := OperatorCalculus.piMap fun _ : ℕ => g) (b := OperatorCalculus.piMap fun _ : ℕ => f)
      (by rw [← OperatorCalculus.piMap_comp, ← OperatorCalculus.piMap_id, ← OperatorCalculus.piMap_smul]; exact OperatorCalculus.htpy_piMap fun _ => gf)
      (OperatorCalculus.htpy_piMap fun m => word (w m) (hl m)) (i ▸ Ideal.mem_map_of_mem q hr)
    rw [i'] at this
    have e : q.comp y (fun _ : ℕ => push O δ b ^ k) = q (base y (push O δ b) ^ k) := by
      simp only [← map_pow]; rfl
    rw [e, ← map_mul] at this
    exact Ideal.mem_quotient_iff_mem_sup.1 this
  exact mem_of_mem_sup_pow kr

end ArtinAllFieldsProofs.SheetModuleAgreement
