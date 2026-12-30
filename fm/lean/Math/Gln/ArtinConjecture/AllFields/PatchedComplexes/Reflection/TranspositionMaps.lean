import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Riesz
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Supports
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Reflection.ConjugateWord
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld.Lev ArtinAllFields.CyclicPatchedModules

section
variable {A : Type} [CommRing A] {X Y : ArtinAllFields.CyclicPatchedModules.Cx A}

theorem null_square {R : Type} [CommRing R] {x : A →+* R} {Z : ArtinAllFields.CyclicPatchedModules.Cx A} {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ArtinAllFields.OperatorCalculus.Null x (a ≫ f - f ≫ b)) (k : ArtinAllFields.OperatorCalculus.Null x (b ≫ g - g ≫ c)) : ArtinAllFields.OperatorCalculus.Null x (a ≫ (f ≫ g) - (f ≫ g) ≫ c) := fun i =>
  ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq (((h i).postcomp g).add ((k i).precomp f)) (by simp)

theorem null_prod {R : Type} [CommRing R] {x : A →+* R} {ι : Type} {F : ι → (X ⟶ X)} {G : ι → (Y ⟶ Y)} {f : X ⟶ Y} (l : List ι)
    (h : ∀ a ∈ l, ArtinAllFields.OperatorCalculus.Null x (F a ≫ f - f ≫ G a)) : ArtinAllFields.OperatorCalculus.Null x (PolarWords.wd F l ≫ f - f ≫ PolarWords.wd G l) := fun i => by
  induction l with
  | nil => exact ArtinAllFields.OperatorCalculus.Htpy.null x ⟨.ofEq (show (𝟙 X) ≫ f = f ≫ 𝟙 Y by simp)⟩ i
  | cons a l ih =>
    have k := ih fun b m => h b (List.mem_cons_of_mem a m)
    exact ArtinAllFields.OperatorCalculus.RieszCalculus.of_eq ((k.postcomp (G a)).add ((h a List.mem_cons_self i).precomp (PolarWords.wd F l))) (by simp [PolarWords.wd_cons])

end

variable {A R : Type} [CommRing A] [CommRing R] {X Y : ArtinAllFields.CyclicPatchedModules.Cx A}

theorem null_piMap {y : (ℕ → A) →+* R} {f : ℕ → (X ⟶ Y)} (h : ∀ n, ArtinAllFields.OperatorCalculus.Null (Ideal.Quotient.mk (⊥ : Ideal A)) (f n)) :
    ArtinAllFields.OperatorCalculus.Null y (ArtinAllFields.OperatorCalculus.piMap f) := fun i =>
  ArtinAllFields.OperatorCalculus.rankAt_piMap (u := 1) (𝔞 := ⊥) (by simp) Submodule.fg_bot bot_le fun n _ =>
    (h n i).of_ker (fun a e => by simpa [Ideal.map_bot, Ideal.Quotient.eq_zero_iff_mem] using e) fun a u => by
      obtain ⟨b, e⟩ := u.exists_right_inv
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [← map_mul, ← map_one (Ideal.Quotient.mk (⊥ : Ideal A)), Ideal.Quotient.eq, Ideal.mem_bot, sub_eq_zero] at e
      exact (IsUnit.of_mul_eq_one _ e).map _

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] {Pa : Patched E O}
  {δ : S.Tor (n + 1) →ₜ* Γ} {e : ℕ → Bool} {𝒮 : Set (S.Fam (n + 1))} {v : S.primes} {b : S.𝔸 O (n + 1)}
  {τ : Γ →ₜ* Γ} {w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {y : (ℕ → Iwasawa O Γ) →+* R} {s : R →+* R} {β : R}

theorem exists_maps (H : Pa.Imports) (hS : S.Full) (sup : S.IsSupport 𝒮) (ign : S.Ignores 𝒮 v)
    (hb : ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (n + 1) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I) {π : Equiv.Perm (Fin (n + 1))}
    (deep : v.1.place.IsDeep F.G) (hτ : τ.comp δ = δ.comp (S.perm v π)) :
    ∃ (k k' : ℕ) (a : (Pa.ch δ).Y (S.ends e _) ⟶ (Pa.ch (τ.comp δ)).Y (S.ends e _))
      (c : (Pa.ch (τ.comp δ)).Y (S.ends e _) ⟶ (Pa.ch δ).Y (S.ends e _)),
      ArtinAllFields.OperatorCalculus.Htpy (a ≫ c) ((push O δ b ^ k * push O (τ.comp δ) b ^ k') • 𝟙 _) ∧
      ∀ o : Name S S (Iwasawa O Γ), ArtinAllFields.OperatorCalculus.Null (Ideal.Quotient.mk (⊥ : Ideal (Iwasawa O Γ)))
        ((Pa.ch (τ.comp δ)).op _ o ≫ c - c ≫ (Pa.ch δ).op _ o) := by
  obtain ⟨k, f, g, fg, -, op⟩ := H.equiv_off hS (δ := δ) (isSupport_ends e) sup hb
  obtain ⟨k', f', g', -, gf', op'⟩ := H.equiv_off hS (δ := τ.comp δ) (isSupport_ends e) sup hb
  obtain ⟨h, oph⟩ := (H.at' hS Γ).swap δ 𝒮 v sup ign deep π
  revert f' g' gf' op'
  rw [hτ]
  intro f' g' gf' op'
  refine ⟨k, k', f ≫ h.inv ≫ g', f' ≫ h.hom ≫ g, ?_, fun o =>
    null_square (b := (Pa.ch (δ.comp (S.perm v π))).op 𝒮 o) ?_ (null_square (b := (Pa.ch δ).op 𝒮 o) ?_ ?_)⟩
  · have hi : ArtinAllFields.OperatorCalculus.Htpy (h.inv ≫ h.hom) (𝟙 _) := ⟨h.homotopyInvHomId⟩
    simp only [PolarWords.htpy_iff, Functor.map_comp, Functor.map_smul, CategoryTheory.Functor.map_id] at fg gf' hi ⊢
    simp [reassoc_of% gf', reassoc_of% hi, fg, smul_smul, mul_comm]
  · exact ArtinAllFields.OperatorCalculus.Htpy.null _ (op' o).1
  · refine PolarWords.null_of_null bot_le ?_
    have := oph o
    rw [ArtinAllFields.CyclicPatchedModules.Inter, ← mat_comp, ← mat_comp, ← mat_sub] at this
    exact this
  · exact ArtinAllFields.OperatorCalculus.Htpy.null _ (op o).2

theorem swap_main (H : Pa.Imports) (hS : S.Full) (sup : S.IsSupport 𝒮) (ign : S.Ignores 𝒮 v)
    (hb : ∀ I, S.IsFamily I → ¬ (I ∈ S.ends e (n + 1) ↔ I ∈ 𝒮) → b ∈ S.famIdeal O I)
    (hw : ∀ m, ∀ l ∈ w m, IsLetter l ∧ push O τ ∘ l = l)
    (hs : s.comp y = movedPointPullback y τ) (invol : ∀ r, s (s r) = r) (hβ : β = (base y).pull δ b * s ((base y).pull δ b))
    {π : Equiv.Perm (Fin (n + 1))} (deep : v.1.place.IsDeep F.G) (hτ : τ.comp δ = δ.comp (S.perm v π)) {j : ℤ} {𝔞 val}
    (df : ArtinAllFields.OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) j 𝔞 val) :
    ∃ m : ℕ, (∀ r ∈ 𝔞, β ^ m * s r ∈ 𝔞) ∧
      ∀ f : End (ArtinAllFields.OperatorCalculus.pi fun _ : ℕ => (Pa.ch δ).Y (S.ends e (n + 1))),
        ((∃ q ∉ S, ∃ i, f = ArtinAllFields.OperatorCalculus.seq fun _ => (Pa.ch δ).hecke _ (F.prime q) i) ∨
          ∃ l : ℕ → S.LevelClassGroup → Iwasawa O Γ, (∀ m, IsLetter (l m) ∧ push O τ ∘ l m = l m) ∧ f = ArtinAllFields.OperatorCalculus.seq fun m => (Pa.ch δ).Z _ S (l m)) →
        β ^ m * (s (val f) - val f) ∈ 𝔞 := by
  obtain ⟨k, k', a, c, ac, op⟩ := exists_maps H hS sup ign hb deep hτ
  obtain ⟨L, LZ, Lh⟩ := ((H.at' hS Γ).basic δ (S.ends e _) (isSupport_ends e)).ext τ (τ.comp δ) rfl
  obtain ⟨M, hM⟩ := ArtinAllFields.OperatorCalculus.Lift.exists_pi (Y := fun _ : ℕ => (Pa.ch δ).Y (S.ends e _))
    (Y' := fun _ : ℕ => (Pa.ch (τ.comp δ)).Y (S.ends e _)) id fun _ => L
  let e₀ : Iwasawa O Γ := push O δ b ^ k * push O (τ.comp δ) b ^ k'
  have ab : ArtinAllFields.OperatorCalculus.Null y (ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => a) ≫ ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => c) - Pi.constRingHom ℕ _ e₀ • 𝟙 _) := by
    have h := null_piMap (y := y) (f := fun _ : ℕ => a ≫ c - e₀ • 𝟙 _) fun _ => ArtinAllFields.OperatorCalculus.Htpy.null _ ac
    exact h
  have sq {f : ℕ → End ((Pa.ch δ).Y (S.ends e (n + 1)))}
      (h : ∀ m, ArtinAllFields.OperatorCalculus.Null (Ideal.Quotient.mk (⊥ : Ideal (Iwasawa O Γ))) (L.map (f m) ≫ c - c ≫ f m)) :
      ArtinAllFields.OperatorCalculus.Null y (M.map (ArtinAllFields.OperatorCalculus.seq f) ≫ ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => c) - ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => c) ≫ ArtinAllFields.OperatorCalculus.seq f) := by
    rw [hM]
    have h' := null_piMap (y := y) (f := fun m => L.map (f m) ≫ c - c ≫ f m) h
    have e1 : (ArtinAllFields.OperatorCalculus.piMap fun m => L.map (f m) ≫ c - c ≫ f m) = ArtinAllFields.OperatorCalculus.piMap (fun m => L.map (f m)) ≫ ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => c) - ArtinAllFields.OperatorCalculus.piMap (fun _ : ℕ => c) ≫ ArtinAllFields.OperatorCalculus.piMap f := by
      ext i : 1
      rfl
    rw [e1] at h'
    exact h'
  have zb := sq (f := fun m => Pa.on δ e (w m)) fun m => by
    have ew : L.map (Pa.on δ e (w m)) = PolarWords.wd ((Pa.ch (τ.comp δ)).Z (S.ends e _) S) (w m) := by
      rw [Patched.on, Chains.word, map_list_prod, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun l hl => by
        refine (LZ S le_rfl l (hw m l hl).1).trans ?_
        rw [(hw m l hl).2])
    rw [ew]
    exact null_prod (w m) fun l hl => op (.zeta S le_rfl l (hw m l hl).1)
  obtain ⟨h₁, h₂⟩ := swap_op invol hs M df ab zb
  set u := (base y).pull δ b
  have hy : y (Pi.constRingHom ℕ _ e₀) = u ^ k * s u ^ k' := by
    have e1 : (base y).pull δ b = base y (push O δ b) := rfl
    have e2 : base y (push O (τ.comp δ) b) = s (base y (push O δ b)) := by
      refine ((DFunLike.congr_fun hs (Pi.constRingHom ℕ _ (push O δ b))).trans ?_).symm
      rw [← push_push]; rfl
    change base y e₀ = _
    rw [map_mul, map_pow, map_pow, e2, ← e1]
  have up (r : R) (hr : y (Pi.constRingHom ℕ _ e₀) * r ∈ 𝔞) : β ^ (k + k') * r ∈ 𝔞 := by
    have : β ^ (k + k') * r = u ^ k' * s u ^ k * (y (Pi.constRingHom ℕ _ e₀) * r) := by rw [hy, hβ]; ring
    exact this ▸ 𝔞.mul_mem_left _ hr
  refine ⟨k + k', fun r hr => up _ (h₁ r hr), fun f hf => up _ (h₂ f ?_)⟩
  rcases hf with ⟨q, hq, i, rfl⟩ | ⟨l, hl, rfl⟩
  · exact sq fun _ => by rw [Lh q hq i]; exact op (.hecke q hq i)
  · exact sq fun m => by rw [LZ S le_rfl _ (hl m).1, (hl m).2]; exact op (.zeta S le_rfl _ (hl m).1)

end ArtinAllFieldsProofs.ConjugatedBruhatMaps
