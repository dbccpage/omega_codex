import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.ProductFormula
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Filter Topology NumberField
open ArtinSoluble.Z.K (Af Pl idem box Witt)
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime] {P : Set (Pl E)} {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p}

theorem exists_aux (h : ∀ n : ℕ, n ≠ 0 → ∃ (a b : E) (B : _), IsTest (punct P) B ∧ IsUnit (μ B) ∧
    ∀ y ∈ B, y • pt P (fun _ : Unit => a, fun _ => b) ∈ box .univ 1 (n : E)) : ∃ (Z : Aux P) (Λ : Lim (Witt p)), Λ.L (fun i => μ (Z.B i) ^ 2) = 1 := by
  choose a b B t u k using fun i : ℕ => h i.factorial i.factorial_ne_zero
  have near (e : Af E) (N) (n : N ∈ 𝓝 e) : ∀ᶠ i in atTop, ∀ y ∈ B i, e * pt P (fun _ : Unit => a i, fun _ => b i) () * y ∈ N := by
    obtain ⟨m, m0, s⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box _).mem_iff.1 (Continuous.tendsto' (f := fun z : Unit → Af E => e * z ()) (by fun_prop) 1 e (mul_one _) n)
    filter_upwards [eventually_ge_atTop m] with i l y hy
    rw [mul_assoc, mul_comm _ y]
    exact @s (y • pt P (fun _ : Unit => a i, fun _ => b i)) fun j w x => (k i y hy j w x).trans (by simpa using ArtinSoluble.Z.K.Ad.v_dvd (w := w) (Nat.cast_dvd_cast (α := 𝓞 E) (Nat.dvd_factorial m0.bot_lt l)))
  obtain ⟨L, hL⟩ := ArtinSoluble.Z.K.Witt.exists_lim (p := p) (atTop (α := ℕ))
  choose v hv using fun i => ((u i).pow 2).exists_left_inv
  exact ⟨⟨a, b, B, t, by simpa only [pt_x] using near (idem P), by simpa only [pt_l] using near (idem Pᶜ)⟩,
    ⟨L ∘ₗ .mulLeft _ v, fun x z => hL _ _ (z.mono fun i e => mul_eq_zero_of_right (v i) e)⟩, hL _ _ (.of_forall hv)⟩

theorem exists_family (h : IsSczechRelation P χ μ) (Z : Aux P) (Λ : Lim (Witt p)) (one : Λ.L (fun i => μ (Z.B i) ^ 2) = 1) :
    ∃ c : ∀ (J : Type) [Fintype J] [DecidableEq J], List (Vx E J) → Set (J → Af E) → Witt p,
      (∀ (J : Type) [Fintype J] [DecidableEq J], (aff J P χ).IsCocycle (Fintype.card J) (c J)) ∧
      (∀ (J : Type) [Fintype J] [DecidableEq J] U, Normal (c J · U)) ∧
      (∀ (J₁ J₂ J : Type) [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J] [DecidableEq J] (e : J₁ ⊕ J₂ ≃ J),
        (aff J₁ P χ).IsProd (aff J₂ P χ) (Fintype.card J₁) (c J₁) (c J₂) (c J) (sumVertex e) (sumVec e)) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J], HasSymbol P μ fun s => c J (s.map (·, 0)) := by
  have ex (J : Type) [Fintype J] [DecidableEq J] :
      ∃ c, (lin (Bool ⊕ J) P χ).IsCocycle (Fintype.card (Bool ⊕ J)) c ∧ (∀ U, Normal (c · U)) ∧ HasSymbol P μ c := by
    obtain ⟨c, k, s⟩ := h.exists_lin (Bool ⊕ J)
    exact (exists_normal good_lin k).imp fun _ a => ⟨a.1, a.2.1, symbol_congr a.2.2 s⟩
  choose c k n s using ex
  have k' (J : Type) [Fintype J] [DecidableEq J] : (aff J P χ).IsCocycle (Fintype.card J) (Z.cl Λ (c J)) := (Z.lift J χ).cocycle Λ (by simpa using k J)
  have s' (J : Type) [Fintype J] [DecidableEq J] := symbol_cl Z Λ one (k J).1 (s J)
  have pr {J₁ J₂ J : Type} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] [Fintype J] [DecidableEq J] (e : J₁ ⊕ J₂ ≃ J) :=
    product_formula_extended_cocycle e Z Λ (k J₁).1 (k J₂).1 (k _).1 (k _).closed (n _) (n _)
      ((isProd_iff (k J₂) _ _).1 (lin_prod (wide (rev (wide e))) (k _) (k _) (k _) (s _) (s _) (s _)))
  refine ⟨fun J _ _ => Z.cl Λ (c J), k', fun J _ _ => normal_op Λ (n J), fun J₁ J₂ J _ _ _ _ _ _ e => (isProd_iff (k' J₁) _ (split e)).2 ?_, s'⟩
  have := ((pr (rev e)).coh ((mor_sum P χ (rev e)).coh (coh_of_empty (k' Empty) (s' Empty) (k' J).nil (pr _)))).swap
  refine (congrArg _ ?_).mp this
  funext s U
  simp only [pull, List.map_map, Function.comp_def, sumVertex_rev]; rfl

end ArtinAllFields.Kron.AffineCocycles
