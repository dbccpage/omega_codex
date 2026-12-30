import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.AdjointModule
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime] (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E))

abbrev Mx (m : ℕ) : Type := Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m)

theorem red_add (m : ℕ) (z z' : G → Matrix (Fin p) (Fin p) (OE E)) : ArtinGalois.Sel.red E m (z + z') = ArtinGalois.Sel.red E m z + ArtinGalois.Sel.red E m z' := by
  funext g; ext i j; simp [ArtinGalois.Sel.red]
theorem red_smul (m : ℕ) (c : OE E) (z : G → Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.red E m (c • z) = Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m}) c • ArtinGalois.Sel.red E m z := by
  funext g; ext i j; simp [ArtinGalois.Sel.red]
theorem red_zero (m : ℕ) : ArtinGalois.Sel.red E m (0 : G → Matrix (Fin p) (Fin p) (OE E)) = 0 := by
  funext g; ext i j; simp [ArtinGalois.Sel.red]
theorem red_cut (m : ℕ) (H : Subgroup G) (z : G → Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.red E m (cut H z) = cut H (ArtinGalois.Sel.red E m z) := by
  funext g; ext i j; by_cases h : g ∈ H <;> simp [ArtinGalois.Sel.red, cut, h]

def ReducedSpan (m : ℕ) {d : ℕ} (w : Fin d → G → Matrix (Fin p) (Fin p) (OE E)) : AddSubgroup (G → Mx E m) :=
  (Submodule.span (IntegersModPrimePow₃ E m) (Set.range fun i => ArtinGalois.Sel.red E m (w i))).toAddSubgroup

theorem red_span (m : ℕ) {d : ℕ} (w : Fin d → G → Matrix (Fin p) (Fin p) (OE E)) {y : G → Matrix (Fin p) (Fin p) (OE E)}
    (hy : y ∈ Submodule.span (OE E) (Set.range w)) : ArtinGalois.Sel.red E m y ∈ ReducedSpan E m w := by
  show ArtinGalois.Sel.red E m y ∈ Submodule.span (IntegersModPrimePow₃ E m) _
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => rw [red_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [red_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [red_smul]; exact Submodule.smul_mem _ _ hx

theorem card_Lm (m : ℕ) [Finite (IntegersModPrimePow₃ E m)] {d : ℕ} (w : Fin d → G → Matrix (Fin p) (Fin p) (OE E)) :
    Nat.card (ReducedSpan E m w) ≤ Nat.card (IntegersModPrimePow₃ E m) ^ d := by
  have e : Submodule.span (IntegersModPrimePow₃ E m) (Set.range fun i => ArtinGalois.Sel.red E m (w i)) =
      LinearMap.range (Fintype.linearCombination (IntegersModPrimePow₃ E m) fun i => ArtinGalois.Sel.red E m (w i)) :=
    (Fintype.range_linearCombination _ _).symm
  have h1 : Nat.card (ReducedSpan E m w) = Nat.card (Submodule.span (IntegersModPrimePow₃ E m) (Set.range fun i => ArtinGalois.Sel.red E m (w i))) := rfl
  rw [h1, e]
  calc _ ≤ Nat.card (Fin d → IntegersModPrimePow₃ E m) := Nat.card_le_card_of_surjective _ (LinearMap.surjective_rangeRestrict _)
    _ = _ := by simp [Nat.card_fun]

theorem red_cob (m : ℕ) (x : Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.red E m (fun g => aO E δ r₀ g x - x) = fun g => am E δ r₀ m g (x.map (Ideal.Quotient.mk _)) -
      x.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) := by
  funext g
  simp only [ArtinGalois.Sel.red, aO]
  rw [← adjointAction_map_quotient]; ext i j; simp

theorem z1_red (m : ℕ) (H : Subgroup G) {z : G → Matrix (Fin p) (Fin p) (OE E)}
    (hz : Z1 H (fun g => aO E δ r₀ g) z) : Z1 H (fun g => am E δ r₀ m g) (ArtinGalois.Sel.red E m z) := by
  intro g hg h hh
  simp only [ArtinGalois.Sel.red, hz g hg h hh, aO]
  rw [← adjointAction_map_quotient]; ext i j; simp

theorem lift_ex (m : ℕ) (x : Mx E m) : ∃ y : Matrix (Fin p) (Fin p) (OE E),
    y.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) = x :=
  ⟨fun i j => (Ideal.Quotient.mk_surjective (x i j)).choose, by
    ext i j; exact (Ideal.Quotient.mk_surjective (x i j)).choose_spec⟩

theorem localCondition_cocycle_and_coboundary_mem (F : Fld) (P : Ideal Zb) (m : ℕ) {d : ℕ} (w : Fin d → G → Matrix (Fin p) (Fin p) (OE E))
    (hw : ∀ i, IsContinuousIntegralCocycle E δ r₀ (loc F P) (w i) ∧ cut (loc F P) (w i) = w i)
    (hcob : ∀ x, cut (loc F P) (fun g => aO E δ r₀ g x - x) ∈ Submodule.span (OE E) (Set.range w)) :
    (∀ z ∈ ReducedSpan E m w, Z1 (loc F P) (fun g => am E δ r₀ m g) z ∧ IsLocallyConstantOnSubgroup (loc F P) z ∧ cut (loc F P) z = z) ∧
      ∀ x, cut (loc F P) (fun g => am E δ r₀ m g x - x) ∈ ReducedSpan E m w := by
  refine ⟨fun z hz => ?_, fun x => ?_⟩
  · change z ∈ Submodule.span (IntegersModPrimePow₃ E m) _ at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨z1_red E δ r₀ m _ (hw i).1.1, (hw i).1.2 m, ?_⟩
      rw [← red_cut, (hw i).2]
    | zero =>
      refine ⟨fun g _ h _ => by simp, smoothCochain_const₂ 0, ?_⟩
      funext g; simp [cut]
    | add x y _ _ hx hy =>
      refine ⟨fun g hg h hh => ?_, smoothCochain_map_binary (· + ·) hx.2.1 hy.2.1, ?_⟩
      · simp only [Pi.add_apply, hx.1 g hg h hh, hy.1 g hg h hh, map_add]; abel
      · funext g; by_cases h : g ∈ loc F P
        · simp [cut, h]
        · have e1 := congrFun hx.2.2 g; have e2 := congrFun hy.2.2 g
          simp [cut, h] at e1 e2 ⊢; rw [← e1, ← e2, add_zero]
    | smul c x _ hx =>
      refine ⟨fun g hg h hh => ?_, smoothCochain_map (c • ·) hx.2.1, ?_⟩
      · simp only [Pi.smul_apply, hx.1 g hg h hh, smul_add, am_smul]
      · funext g; by_cases h : g ∈ loc F P
        · simp [cut, h]
        · have e1 := congrFun hx.2.2 g
          simp [cut, h] at e1 ⊢; rw [← e1, smul_zero]
  · obtain ⟨y, rfl⟩ := lift_ex E m x
    have := red_span E m w (hcob y)
    rwa [red_cut, red_cob] at this

end ArtinGaloisProofs.AdjointSelmerVanishing
