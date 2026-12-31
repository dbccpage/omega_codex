import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.PrimeToEllSpan
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage TameTaylorWilesSystems

namespace AutomorphyLifting.Y.DihedralCosetSpan
variable {n c l : ℕ} [Fact l.Prime] {e : Fin n ≃ ZMod l × ZMod c}

theorem coset_span (hl : l ≠ 2) (hc : ¬ l ∣ c) {H : Subgroup (GL (Fin n) (kl l))}
    (w : GL (Fin n) (kl l)) (h2 : ∀ b d, ∃ g ∈ H, Aff e (g * w) (-1) b d)
    (h3 : ∀ i j, i ≠ j → ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val i i ≠ a.val j j) :
    Submodule.span (kl l) {x | ∃ g ∈ H, (g * w).val = x ∧ ¬ l ∣ orderOf (g * w)} = ⊤ := by
  classical
  set S := {x | ∃ g ∈ H, (g * w).val = x ∧ ¬ l ∣ orderOf (g * w)}
  let T : Set (Mat n (kl l)) := {x | ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val = x}
  have ordR : ∀ g : GL (Fin n) (kl l), ∀ b d, Aff e g (-1) b d → ¬ l ∣ orderOf g := fun g b d h dv => by
    obtain ⟨N, hN, hp⟩ := h.ord_refl hl hc
    exact hN (dv.trans (orderOf_dvd_of_pow_eq_one hp))
  have clT : ∀ x ∈ Submonoid.closure T, x ∈ T := fun x hx => by
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, H.one_mem, Aff.one', rfl⟩
    | mul x y _ _ a b =>
      obtain ⟨a, ha, a1, rfl⟩ := a
      obtain ⟨b, hb, b1, rfl⟩ := b
      exact ⟨a * b, H.mul_mem ha hb, by convert a1.mul b1 using 2 <;> simp, rfl⟩
  have stepA : ∀ g ∈ H, ∀ b d, Aff e (g * w) (-1) b d → ∀ z ∈ Algebra.adjoin (kl l) T,
      z * (g * w).val ∈ Submodule.span (kl l) S := fun g hg b d h z hz => by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, a1, rfl⟩ := clT x hx
      have h' := a1.mul h
      rw [one_mul, ← mul_assoc] at h'
      exact Submodule.subset_span ⟨a * g, H.mul_mem ha hg, by simp [mul_assoc], ordR _ _ _ h'⟩
    | zero => simp
    | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
    | smul a x _ b => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a b
  have stepB : ∀ i, single i i (1 : (kl l)) ∈ Algebra.adjoin (kl l) T := fun i => by
    choose! a ha using fun j (hj : j ≠ i) => h3 i j (Ne.symm hj)
    let f : Fin n → Fin n → (kl l) := fun j t =>
      ((a j).val i i - (a j).val j j)⁻¹ * ((a j).val t t - (a j).val j j)
    have hF : ∀ j ∈ Finset.univ.erase i, diagonal (f j) ∈ Algebra.adjoin (kl l) T := fun j hj => by
      have hj := Finset.ne_of_mem_erase hj
      have e1 : diagonal (f j) = ((a j).val i i - (a j).val j j)⁻¹ •
          ((a j).val - algebraMap (kl l) (Mat n (kl l)) ((a j).val j j)) := by
        rw [(ha j hj).2.1.diag]
        ext p q
        by_cases pq : p = q
        · subst pq; simp [f, algebraMap_eq_diagonal]
        · simp [f, algebraMap_eq_diagonal, diagonal_apply_ne _ pq]
      rw [e1]
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (Algebra.subset_adjoin (show (a j).val ∈ T from ⟨a j, (ha j hj).1, (ha j hj).2.1, rfl⟩)) (Subalgebra.algebraMap_mem _ _)) _
    have key : ∀ s : Finset (Fin n), s ⊆ Finset.univ.erase i →
        diagonal (fun t => ∏ j ∈ s, f j t) ∈ Algebra.adjoin (kl l) T := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp only [Finset.prod_empty, diagonal_one]; exact Subalgebra.one_mem _
      | insert a s ha ih =>
        intro hs
        have e2 : diagonal (fun t => ∏ j ∈ insert a s, f j t) =
            diagonal (f a) * diagonal (fun t => ∏ j ∈ s, f j t) := by
          rw [diagonal_mul_diagonal]; congr 1; funext t; rw [Finset.prod_insert ha]
        rw [e2]
        exact Subalgebra.mul_mem _ (hF a (hs (Finset.mem_insert_self a s)))
          (ih ((Finset.subset_insert a s).trans hs))
    have := key _ le_rfl
    convert this using 1
    ext p q
    by_cases pq : p = q
    · subst pq
      by_cases pi : p = i
      · subst pi
        rw [diagonal_apply_eq, Finset.prod_eq_one fun j hj => inv_mul_cancel₀ (sub_ne_zero.2
          (ha j (Finset.ne_of_mem_erase hj)).2.2)]
        simp
      · rw [diagonal_apply_eq, Finset.prod_eq_zero (i := p) (Finset.mem_erase.2 ⟨pi, Finset.mem_univ _⟩)
          (by simp [f])]
        simp [single_apply, Ne.symm pi]
    · rw [diagonal_apply_ne _ pq]; simp only [single_apply]; rw [if_neg (fun h => pq (h.1.symm.trans h.2))]
  have stepC : ∀ i j, single i j (1 : (kl l)) ∈ Submodule.span (kl l) S := fun i j => by
    obtain ⟨g₀, hg, h⟩ := h2 ((e i).1 + (e j).1) ((e i).2 - (e j).2)
    have sA := stepA g₀ hg _ _ h _ (stepB i)
    generalize g₀ * w = g at h sA
    have gij : g.val i j ≠ 0 := h.ne (by ext <;> simp)
    have e1 : single i i (1 : (kl l)) * g.val = g.val i j • single i j 1 := by
      ext p q
      rw [Matrix.mul_apply, Matrix.smul_apply]
      by_cases pi : i = p
      · subst pi
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [single_apply, Ne.symm hb]) (by simp)]
        by_cases jq : j = q
        · subst jq; simp
        · have : g.val i q = 0 := by
            by_contra z; exact jq (h.row (by ring) gij z)
          simp [jq, this, single_apply]
      · simp [pi, single_apply]
    have := Submodule.smul_mem _ (g.val i j)⁻¹ sA
    rwa [e1, smul_smul, inv_mul_cancel₀ gij, one_smul] at this
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => by
    rw [← mul_one (X i j), ← smul_eq_mul, ← smul_single]
    exact Submodule.smul_mem _ _ (stepC i j)

theorem trans_of {A : Subgroup (GL (Fin n) (kl l))} (h2 : ∀ b d, ∃ g ∈ A, Aff e g (-1) b d)
    (b : ZMod l) (d : ZMod c) : ∃ a ∈ A, Aff e a 1 b d := by
  obtain ⟨g, hg, a⟩ := h2 b d
  obtain ⟨g', hg', a'⟩ := h2 0 0
  exact ⟨g * g', A.mul_mem hg hg', by convert a.mul a' using 2 <;> simp⟩

theorem refl_coset {A : Subgroup (GL (Fin n) (kl l))} (h2 : ∀ b d, ∃ g ∈ A, Aff e g (-1) b d)
    {w : GL (Fin n) (kl l)} {s b₀ : ZMod l} {d₀ : ZMod c} (hs : s = 1 ∨ s = -1)
    (hw : Aff e w s b₀ d₀) (b : ZMod l) (d : ZMod c) : ∃ x ∈ A, Aff e (x * w) (-1) b d := by
  rcases hs with rfl | rfl
  · obtain ⟨x, hx, a⟩ := h2 (b + b₀) (d - d₀)
    exact ⟨x, hx, by convert a.mul hw using 2 <;> ring⟩
  · obtain ⟨x, hx, a⟩ := trans_of h2 (b - b₀) (d - d₀)
    exact ⟨x, hx, by convert a.mul hw using 2 <;> ring⟩

theorem diag_coset {A : Subgroup (GL (Fin n) (kl l))} (h2 : ∀ b d, ∃ g ∈ A, Aff e g (-1) b d)
    {w : GL (Fin n) (kl l)} {s b₀ : ZMod l} {d₀ : ZMod c} (hs : s = 1 ∨ s = -1)
    (hw : Aff e w s b₀ d₀) : ∃ x ∈ A, Aff e (x * w) 1 0 0 := by
  rcases hs with rfl | rfl
  · obtain ⟨x, hx, a⟩ := trans_of h2 (-b₀) (-d₀)
    exact ⟨x, hx, by convert a.mul hw using 2 <;> ring⟩
  · obtain ⟨x, hx, a⟩ := h2 b₀ (-d₀)
    exact ⟨x, hx, by convert a.mul hw using 2 <;> ring⟩

theorem pow_coset {Q : Type} [Group Q] {A U : Subgroup Q} (hn : ∀ g ∈ U, ∀ h ∈ A, g * h * g⁻¹ ∈ A)
    {x w : Q} (hx : x ∈ A) (hw : w ∈ U) (N : ℕ) : ∃ y ∈ A, (x * w) ^ N = y * w ^ N := by
  induction N with
  | zero => exact ⟨1, A.one_mem, by simp⟩
  | succ N ih =>
    obtain ⟨y, hy, e⟩ := ih
    refine ⟨y * (w ^ N * x * (w ^ N)⁻¹), A.mul_mem hy (hn _ (U.pow_mem hw N) _ hx), ?_⟩
    rw [pow_succ, e, pow_succ]; simp [mul_assoc]

end AutomorphyLifting.Y.DihedralCosetSpan
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
def AnyWeightLiftingEllSqNotDvd : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 1 < n → l ≠ 2 → ¬ l ^ 2 ∣ n → Fd K → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def DihedralLiftingCMField : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 1 < n → l ≠ 2 → ¬ l ^ 2 ∣ n → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → IsPolarisedLift K R r → HasFiniteInertiaImageAwayFromEll K R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
variable {l : ℕ} [Fact l.Prime]
def IsDihedralMonomial {c : ℕ} (H N : Subgroup G) (u : Rep c (kl l)) : Prop := ∃ (c' : ℕ) (e : Fin c ≃ ZMod l × ZMod c'),
  ¬ l ∣ c' ∧ (u '' H).Finite ∧ (∀ g ∈ H, ∃ s b d, (s = 1 ∨ s = -1) ∧ TameTaylorWilesSystems.Aff e (u g) s b d) ∧
  (∀ b d, ∃ g ∈ N, TameTaylorWilesSystems.Aff e (u g) (-1) b d) ∧
  ∀ i j, i ≠ j → ∃ a ∈ N, TameTaylorWilesSystems.Aff e (u a) 1 0 0 ∧ (u a).val i i ≠ (u a).val j j
def AdequateTensorDihedral : Prop := ∀ (m c l : ℕ) [Fact l.Prime] (H H₀ N : Subgroup G) (r : Rep m (kl l)) (u : Rep c (kl l)),
  l ≠ 2 → 0 < m → IsHom H₀ r → IsHom H u → H₀ ≤ H → (r '' H₀).Finite → Irr H₀ r → Adequate (r '' H₀) → N ≤ H₀ →
  (∀ g ∈ N, r g = 1) → IsDihedralMonomial H N u → Adequate (tn r u '' H₀) ∧ Irr H₀ (tn r u)
def DihedralCyclicFields : Prop := ∀ (l c c' : ℕ) [Fact l.Prime] (K X : Fld), l ≠ 2 → c = l * c' → ¬ l ∣ c' → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → ∃ (D : Set (Ideal Zb)) (L M Mt L₂ : Fld) (σ : Fin c → G),
    IsSplitPlaceSetAwayFromEll l K D ∧ D.Nonempty ∧ FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧ LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFieldsEveryRank c L M Mt L₂ σ ∧
    Step 2 L L₂ ∧ (∀ P ∈ D, (c : Zb) ∉ P ∧ Dec P ≤ Gal (K ⊔ X) ∧ loc K P ≤ Gal L₂ ∧
      ∀ j, ∃ g ∈ loc L P, (σ j)⁻¹ * g ∈ Gal M) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal Mt) ∧
    (∃ B : Finset ℕ, l ∉ B ∧ ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal L ≤ Gal Mt) ∧
    ∃ e : Fin c ≃ ZMod l × ZMod c', (∀ g ∈ Gal L, ∃ s b d, (s = 1 ∨ s = -1) ∧ PolarisedDeformation.hf.ActsAffinelyOnCosets M σ e g s b d) ∧
      ∀ b d, ∃ g ∈ Gal L ⊓ Gal X, PolarisedDeformation.hf.ActsAffinelyOnCosets M σ e g (-1) b d
def ExistsDihedralAuxiliaryCharacter : Prop := ∀ (l c c' e : ℕ) [Fact l.Prime] (b₀ : Bool) (K X : Fld) (ι : Ql l ≃+* ℂ)
  (T : Finset (Ideal Zb)) (w : Bool → HodgeTateWeightFamily l)
  (v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ)
  (ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ), l ≠ 2 → c = l * c' → (∀ b, IsConjugateSymmetricWeights K (2 * e) (w b)) → ¬ l ∣ c' → Fd K →
  FiniteDimensional ℚ X → GalOver (kp K) X → GreenbergWilesCohomology.Reps (kp K) T →
  (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)) →
  (∀ P ∈ T, Spl K P) →
  (∀ b, ∀ P ∈ T, ∀ τ, Induces τ P → (Finset.univ.val.map fun j => v b P j τ) = w b τ) →
  (∀ b, ∀ P ∈ T, ∀ j, IsRep (loc K P) (c1 (ψ b P j)) ∧ PadicHodge.D.cris 1 l K P (c1 (ψ b P j)) ∧
    (PadicHodge.D.dR 1 l K P (c1 (ψ b P j)) fun τ => {v b P j τ}) ∧
    ∀ g ∈ Ine P ⊓ Gal K, red (c1 (ψ b P j)) g = red (c1 (ψ true P j)) g) →
  ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (_ : NumberField Mt) (σ : Fin c → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep c (Ol l)) (χ : Bool → Cusp M (Fin 1)) (χt : Bool → Cusp Mt (Fin 1)), FieldTower₃ K L ∧ LinearlyDisjointFromGalois (kp K) (kp L) X ∧
    LinearlyDisjointFromGalois K L X ∧ LinearlyDisjointFromGalois K Mt X ∧ HarrisFieldsEveryRank _ L M Mt L₂ σ ∧ Step 2 L L₂ ∧ HarrisFieldsEveryRank _ L₂ Mt Mt L₂ σ ∧
    (b₀ = false → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal L) ∧
    (b₀ = true → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ b, ∀ g ∈ loc L P, red (W b) g = 1) ∧
    (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧ ∀ b, AuxiliaryInducedCharacterData L M Mt L₂ σ ι e (w b) ∅ (θ b) (W b) (χ b) ∧
      AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e (w b) ∅ (θ b) (W b) (χt b) ∧
      Irr (Gal L₂ ⊓ Gal X) (red (W b)) ∧ IsDihedralMonomial (Gal L) (Gal L ⊓ Gal X) (red (W b)) ∧
      ∀ P ∈ T, ∀ s ∈ Gal K, ∃ (α : Fin c → G → (Ol l)ˣ)
        (π : Equiv.Perm (Fin c)), (∀ g ∈ loc L (s • P), W b g = TensorProductLifting.dg α g) ∧
        ∀ j, ∀ g ∈ Ine (s • P) ⊓ Gal L, α j g = ψ b P (π j) (s⁻¹ * g * s)
def DihedralFillerPair : Prop := ∀ (l m m' e' : ℕ) [Fact l.Prime] (hB : Bool → HodgeTateWeightFamily l) (Φ : Set (Ideal Zb)) (K : Fld) (ι : Ql l ≃+* ℂ)
  (rB : Bool → Rep m (Ol l)), l ≠ 2 → m = l * m' → IsPlaceCMType l K Φ → ¬ l ∣ m' →
  (∀ b, IsConjugateSymmetricWeights K (m - 1 : ℕ) (hB b)) → Fd K → (∀ b, IsRep (Gal K) (rB b)) →
  (∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris m l K P (rB b) ∧
    PadicHodge.D.dR m l K P (rB b) (hB b)) → (∀ b, Big K (red (rB b))) →
  ∃ (L M Mt L₂ : Fld) (_ : NumberField M) (_ : NumberField Mt) (σ : Fin m → G) (θ : Bool → G → (Ol l)ˣ)
    (W : Bool → Rep m (Ol l)) (χt : Bool → Cusp Mt (Fin 1)) (T₁ : Finset (Ideal Zb)),
    FieldTower₃ K L ∧ HarrisFieldsEveryRank _ L M Mt L₂ σ ∧ Step 2 L L₂ ∧ HarrisFieldsEveryRank _ L₂ Mt Mt L₂ σ ∧
    (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal L ≤ Gal Mt) ∧ (∀ g ∈ Gal L, red (W false) g = red (W true) g) ∧
    (∀ b, AuxiliaryInducedCharacterData L₂ Mt Mt L₂ σ ι e' (fun τ => (hB b τ).map (· + sw Φ τ 0 (2 * e' - (m - 1 : ℕ)))) ∅ (θ b) (W b) (χt b) ∧ Irr (Gal Mt) (red (rB b)) ∧
      IsRep (Gal L) (W b) ∧ IsPolarisedOnTraces₂ (2 * e') (kp L) L (eps l) (gen (W b)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram L P (W b)) ∧
      ∀ b', Big L (red (tn (rB b) (W b'))) ∧ Irr (Gal L₂) (red (tn (rB b) (W b')))) ∧
    GreenbergWilesCohomology.Reps (kp L) T₁ ∧ (∀ P ∈ T₁, (l : Zb) ∈ P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T₁, Same (kp L) P' P) ∧
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P) ∧
    ∀ Q ∈ T₁, simB PadicHodge.D (m * m) l L Q (tn (rB false) (W true)) (tn (rB true) (W false))
structure HarrisWeightSwapData {n : ℕ} (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (s : ℕ) (h : HodgeTateWeightFamily l) (π : Cusp K (Fin n))
    (r R : Rep n (Ol l)) : Prop where
  two : l ≠ 2
  nd : ∃ n', n = l * n' ∧ ¬ l ∣ n'
  odd : Odd s
  ns : ¬ l ∣ s
  bf : IsDefiniteUnitaryBaseField l (n * n) K
  bs : IsDefiniteUnitaryBaseField l (n * s) K
  rg : Rg π
  ap : HasArithmeticProgressionWeights π s
  attachedHarrisRep : IsAttachedHalfExponent π ι (hf n) r
  sph : ∀ P : Ideal Zb, P.IsMaximal → Sph π P
  tgt : Tgt K R r ∅
  big : Big K (red R)
  ht : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris n l K P R ∧ PadicHodge.D.dR n l K P R h ∧ Regular n P h
  harrisWeightSubLt : ∀ τ, ∀ x ∈ h τ, ∀ y ∈ h τ, x - y < s
def HsD : Prop := ∀ (l n s : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] ι h (π : Cusp K (Fin n))
  (r R : Rep n (Ol l)), HarrisWeightSwapData K ι s h π r R → SwO K ι h R
end AutomorphyLifting.Y
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
variable {l n : ℕ} [Fact l.Prime]
structure TotallyRealLiftingHypotheses (F : Fld) (R r : Rep n (Ol l)) : Prop where
  rep : IsRep (Gal F) R
  pol : ∀ g ∈ Gal F, eps l g ^ (n - 1) * (gen R g).val.trace = (gen R g⁻¹).val.trace
  iso : AutomorphyLiftingStatement.Iso (Gal F) (red R) (red r)
  ae : UnrAe F R
  big : Big F (red R)
def AnyWeightLiftingTotallyReal : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql l ≃+* ℂ)
  (π : Cusp F (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), 1 < n → ¬ l ∣ 2 * n → π.dual = π → π.IsRegularAlgebraic →
  IsAttachedHalfExponent π ι (hf n) r → TotallyRealLiftingHypotheses F R r → HasFiniteInertiaImageAwayFromEll F R →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR n l F P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp F (Fin n), π₁.Unitary ∧ π₁.dual = π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def MonodromyLiftingTotallyReal : Prop := ∀ n : ℕ, ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsTotallyReal F]
  (ι : Ql l ≃+* ℂ) (π : Cusp F (Fin n)) (r R : Rep n (Ol l)) (h : HodgeTateWeightFamily l), C < l → 1 < n →
  n * n < (Gal (cyc l)).relIndex (Gal F) → π.dual = π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → TotallyRealLiftingHypotheses F R r →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.IsPotentiallyCrystalline₂ F P R ∧ PadicHodge.D.dR n l F P R h ∧ Regular n P h) →
  ∃ π₁ : Cusp F (Fin n), π₁.Unitary ∧ π₁.dual = π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
def UpT : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql l ≃+* ℂ)
  (π : Cusp F (Fin n)) (r R : Rep n (Ol l)), 1 < n → l ≠ 2 → π.dual = π → π.IsRegularAlgebraic → IsAttachedHalfExponent π ι (hf n) r → TotallyRealLiftingHypotheses F R r →
  ∃ B₀ : Finset (AutomorphicTensorProduct.Pl F), ∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → Fd Q.k ∧ F ≤ Q.k ∧ IsPolarisedLift Q.k R r ∧
    (Gal (cyc l)).relIndex (Gal Q.k) = (Gal (cyc l)).relIndex (Gal F) ∧
    ∃ π' : Cusp Q.k (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ IsAttachedHalfExponent π' ι (hf n) r
def TotallyRealDescent : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql l ≃+* ℂ)
  (R : Rep n (Ol l)) (h : HodgeTateWeightFamily l) (B₀ : Finset (AutomorphicTensorProduct.Pl F)), 1 < n → IsRep (Gal F) R →
  (∀ g ∈ Gal F, eps l g ^ (n - 1) * (gen R g).val.trace = (gen R g⁻¹).val.trace) →
  (∀ Q : TotallyRealFunctoriality.QuadraticTowerSquare F, Q.Spl B₀ → ∃ π : Cusp Q.k (Fin n), Irr (Gal Q.k) (gen R) ∧ IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π h ∧
    IsAttachedHalfExponent π ι (hf n) R) →
  ∃ π₁ : Cusp F (Fin n), π₁.Unitary ∧ π₁.dual = π₁ ∧ π₁.IsRegularAlgebraic ∧ InfinityTypeMatchesHodgeTate ι π₁ h ∧ IsAttachedHalfExponent π₁ ι (hf n) R
end AutomorphyLifting.Y
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage TameTaylorWilesSystems TameTaylorWilesSystems.Ad AutomorphyLifting.AdequateSpanPrimeToEll

namespace AutomorphyLifting.Y
namespace DihedralCosetSpan
variable {m c l : ℕ} [Fact l.Prime]

theorem main (hl : l ≠ 2) (hm : 0 < m) (H H₀ N : Subgroup G) (r : Rep m (kl l)) (u : Rep c (kl l))
    (hr : IsHom H₀ r) (hu : IsHom H u) (hH : H₀ ≤ H) (hf : (r '' H₀).Finite)
    (had : AutomorphyLiftingStatement.Adequate (r '' H₀)) (hN : N ≤ H₀) (h1 : ∀ g ∈ N, r g = 1) (hD : IsDihedralMonomial H N u) :
    IsAdequateSpanning (kroneckerRep₃ r u '' H₀) := by
  obtain ⟨c', e, nc, fu, aff, rfl', sep⟩ := hD
  have hlp : l.Prime := Fact.out
  have hc : 0 < c := (e.symm (0, 0)).pos
  have hu0 : IsHom H₀ u := hu.mono hH
  let Rg := imS H₀ r hr
  let Uc := imS H₀ u hu0
  have had' : AutomorphyLiftingStatement.Adequate (Rg : Set (GL (Fin m) (kl l))) := had
  have fR : Finite Rg := hf.to_subtype
  have fUc : Finite Uc := (fu.subset (Set.image_mono hH)).to_subtype
  let Γ := imS H₀ _ (hu0.prod' hr)
  let A : Subgroup (GL (Fin c) (kl l)) := Γ.comap (MonoidHom.inl _ _)
  have g1 : ∀ x ∈ Γ, x.1 ∈ Uc := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have g2 : ∀ x ∈ Γ, x.2 ∈ Rg := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have gU : ∀ w ∈ Rg, ∃ x ∈ Γ, x.2 = w := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hA : ∀ n ∈ A, ((n, 1) : _) ∈ Γ := fun n hn => hn
  have nUc : A ≤ Uc := fun n hn => g1 _ (hA n hn)
  have fA : Finite A := Finite.of_injective _ (Subgroup.inclusion_injective nUc)
  have mA : ∀ g ∈ N, u g ∈ A := fun g hg => ⟨g, hN hg, Prod.ext rfl (h1 g hg)⟩
  have affU : ∀ w ∈ Uc, ∃ s b d, (s = 1 ∨ s = -1) ∧ Aff e w s b d := by
    rintro _ ⟨a, ha, rfl⟩; exact aff a (hH ha)
  have rf : ∀ b d, ∃ g ∈ A, Aff e g (-1) b d := fun b d => by
    obtain ⟨g, hg, h⟩ := rfl' b d
    exact ⟨u g, mA g hg, h⟩
  have sp : ∀ i j, i ≠ j → ∃ a ∈ A, Aff e a 1 0 0 ∧ a.val i i ≠ a.val j j := fun i j ij => by
    obtain ⟨g, hg, h, h'⟩ := sep i j ij
    exact ⟨u g, mA g hg, h, h'⟩
  obtain ⟨-, -, -, adA, spA⟩ := TameTaylorWilesSystems.adDih c c' l e A hl nc fA (fun g hg => affU g (nUc hg)) rf sp
  have hnorm : ∀ g ∈ Uc, ∀ h ∈ A, g * h * g⁻¹ ∈ A := by
    rintro _ ⟨a, ha, rfl⟩ h hh
    have x : ((u a, r a) : _) ∈ Γ := ⟨a, ha, rfl⟩
    have := Γ.mul_mem (Γ.mul_mem x (hA h hh)) (Γ.inv_mem x)
    show ((u a * h * (u a)⁻¹, 1) : _) ∈ Γ
    simpa using this
  have ind : ¬ l ∣ A.relIndex Uc := idx_of_pow (fun g hg h _ hh => hnorm g hg h hh) fun g hg => by
    obtain ⟨s, b, d, hs, hw⟩ := affU g hg
    obtain ⟨x, hx, dg⟩ := diag_coset rf hs hw
    obtain ⟨M, hM, p⟩ := dg.ord_diag
    obtain ⟨y, hy, q⟩ := pow_coset hnorm hx hg M
    refine ⟨M, hM, ?_⟩
    rw [p] at q
    rw [eq_inv_of_mul_eq_one_right q.symm]
    exact A.inv_mem hy
  have spN : Submodule.span (kl l) ((fun g : GL (Fin c) (kl l) => g.val) '' A) = ⊤ := by
    refine eq_top_mono (Submodule.span_mono ?_) spA
    rintro _ ⟨g, hg, rfl, -⟩
    exact ⟨g, hg, rfl⟩
  have fΓ : Finite Γ := Finite.of_injective
    (fun x : Γ => ((⟨x.1.1, g1 _ x.2⟩ : Uc), (⟨x.1.2, g2 _ x.2⟩ : Rg))) fun x y e =>
      Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  let T := Γ.map (kap (kl l) m c)
  have hT : (T : Set _) = kroneckerRep₃ r u '' H₀ := by
    rw [Subgroup.coe_map]; exact Set.image_image _ (fun g => (u g, r g)) _
  have fT : Finite T := Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have mT : ∀ x ∈ Γ, kap (kl l) m c x ∈ T := fun x hx => ⟨x, hx, rfl⟩
  rw [← hT]
  refine as_of T (fun f hf' g hg => ?_) (fun f hf' => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := hg
    exact core_h1 Γ A Uc Rg g1 g2 gU hA ind adA.1 had'.1 (f ∘ kap (kl l) m c) (fun a ha b hb => by
      simp only [Function.comp, map_mul]; exact hf' _ (mT a ha) _ (mT b hb)) x hx
  · obtain ⟨X, hX⟩ := core_h2 Γ A Uc Rg g1 g2 gU hA ind adA.1 hc hm adA.2.1 spN had'.2.1
      (fun x => sA (kl l) m c (f (kap (kl l) m c x))) fun x hx y hy => by
        obtain ⟨a, ha⟩ := hf' _ (mT x hx) _ (mT y hy)
        have ha' : f (kap (kl l) m c x * kap (kl l) m c y) = f (kap (kl l) m c x) +
            (kap (kl l) m c x).val * f (kap (kl l) m c y) * (kap (kl l) m c x)⁻¹.val + a • 1 := ha
        refine ⟨a, ?_⟩
        beta_reduce
        rw [map_mul (kap (kl l) m c), ha']
        simp only [map_add, map_mul, map_smul, map_one, sA_v, sA_kap_inv_eq_kroneckerProdHom_inv]
    refine ⟨(sA (kl l) m c).symm X, fun g hg => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨a, ha⟩ := hX x hx
    refine ⟨a, (sA (kl l) m c).injective ?_⟩
    have ha' : sA (kl l) m c (f (kap (kl l) m c x)) = _ := ha
    rw [ha']
    simp only [MonoidHom.id_apply, map_add, map_sub, map_mul, map_smul, map_one, sA_v, sA_kap_inv_eq_kroneckerProdHom_inv,
      AlgEquiv.apply_symm_apply]
  · have hs := span_kronecker_eq_top_of_fibres
      {y : Mat m (kl l) × Mat c (kl l) | ∃ x ∈ Γ, (x.2.val, x.1.val) = y ∧ ¬ l ∣ orderOf x.1 ∧
        ¬ l ∣ orderOf x.2} _ (span_of_adequate Rg had') ?_
    · refine eq_top_mono (Submodule.span_mono ?_) hs
      rintro _ ⟨_, ⟨x, hx, rfl, o1, o2⟩, rfl⟩
      refine ⟨kap (kl l) m c x, mT x hx, rfl, fun d => ?_⟩
      have : orderOf (kap (kl l) m c x) ∣ orderOf x.1 * orderOf x.2 := orderOf_dvd_of_pow_eq_one (by
        rw [← map_pow]
        convert map_one (kap (kl l) m c)
        exact Prod.ext (by simp [pow_mul, pow_orderOf_eq_one])
          (by simp [pow_mul', pow_orderOf_eq_one]))
      exact (hlp.dvd_mul.1 (d.trans this)).elim o1 o2
    · rintro _ ⟨g, ⟨a, ha, rfl⟩, rfl, og⟩
      obtain ⟨s, b, d, hs', hw⟩ := aff a (hH ha)
      refine eq_top_mono (Submodule.span_mono ?_) (coset_span hl nc (u a) (refl_coset rf hs' hw) sp)
      rintro _ ⟨n, hn, rfl, on⟩
      have mem : ((n, 1) * (u a, r a) : _) ∈ Γ := Γ.mul_mem (hA n hn) ⟨a, ha, rfl⟩
      exact ⟨_, mem, by simp, by simpa using on, by simpa using og⟩
end DihedralCosetSpan

theorem adT2 : AdequateTensorDihedral := by
  intro m c l _ H H₀ N r u hl hm hr hu hH hf _ had hN h1 hD
  have as : TameTaylorWilesSystems.IsAdequateSpanning (PolarisedDeformation.tn r u '' H₀) := DihedralCosetSpan.main hl hm H H₀ N r u hr hu hH hf had hN h1 hD
  obtain ⟨-, -, -, adequate₂, -⟩ := id as
  exact ⟨adequate₂, TameTaylorWilesSystems.Ad.irr_of_as (r := PolarisedDeformation.tn r u) as⟩
end AutomorphyLifting.Y
end
