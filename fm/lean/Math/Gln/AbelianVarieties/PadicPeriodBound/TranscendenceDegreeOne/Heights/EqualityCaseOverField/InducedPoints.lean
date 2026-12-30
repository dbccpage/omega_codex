import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.IndexEquivalences
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ActionOnModularPoints

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.ER
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical Lf FK
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ ν : ExponentialSizeIndexSets b} (E : Eqv (ι.mul ν) κ)
theorem op_cm (F : Eqv κ κ) (f : Eqv ν ν) (h : ∀ j a q, F j (E j (a, q)) = E j (a, f j q)) (ρ : Rg G ν) (y : S.X ι) :
    S.op (fun j => mx _ (F j)) (cm S E (fun j q => ρ j (f j q)) y) = cm S E ρ y :=
  (om E F _).trans (cm_ext _ E f (fun j a q => (h j a q).symm) (fun _ _ => rfl) y)
theorem cm_inj (ρ : Rg G ν) {y y' : S.X ι} (h : cm S E ρ y = cm S E ρ y') : y = y' := ((lw S).cp_iso ρ).1.injective (op_inj (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E) h)
theorem rename_induced_rename (ρ : Rg G ν) (g g') (y : S.X ι) : S.ren g (cm S E ρ (S.ren g' y)) = cm S E (fun j q => g j * ρ j q * g' j) y := by
  rw [cm, (lw S).rename_operator_comm _ _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E), (lw S).rename_copies_rename₂]
theorem cm_eq {ρ ρ' : Rg G ν} {y : S.X ι} (h : ∀ q : ∀ j, ν.ι j, S.ren (fun j => ρ j (q j)) y = S.ren (fun j => ρ' j (q j)) y) : cm S E ρ y = cm S E ρ' y :=
  have P := piecesStatement_holds _ _ _ S
  congrArg _ (dist_le_zero.1 ((P.le _ _ _ _ 0 (P.cp ρ y) (P.cp ρ' y)).1 (.of_forall fun q => dist_le_zero.2 (h q))))
theorem ex_cm {𝒜 : ℕ → Type} [∀ j, Group (𝒜 j)] (e : ∀ j, ν.ι j ≃ 𝒜 j) (π : ∀ j, 𝒜 j →* G j) (p : ∀ j, κ.ι j → ν.ι j) (hp : ∀ j a q, p j (E j (a, q)) = q)
    (L : ∀ j, 𝒜 j → κ.ι j ≃ κ.ι j) (hL : ∀ j h a q, L j h (E j (a, q)) = E j (a, (e j).symm (h * e j q))) (u : S.X κ)
    (s : S.gr (fun j a => equivFin _ (p j a)) 1 u = u) (l : ∀ h : ∀ j, 𝒜 j, S.op (fun j => mx _ (L j (h j))) (S.ren (fun j => π j (h j)) u) = u) :
    ∃ y, u = cm S E (fun j q => π j (e j q)) y ∧ S.gr (fun j a => equivFin _ (p j a)) (fun j a => (π j (e j (p j a)))⁻¹) u = cm S E 1 y := by
  have W := lw S
  have i : ∀ {j} {a a' : ν.ι j}, (equivFin _ a : ℕ) = equivFin _ a' → a = a' := fun z => (equivFin _).injective (Fin.ext z)
  have f : ∀ r : ∀ j, ν.ι j → G j, IsConstantOnFibres (fun j a => (equivFin _ (p j a) : ℕ)) fun j a => r j (p j a) := fun r j a a' z => congrArg _ (i z)
  have pL : ∀ j h a, p j (L j h a) = (e j).symm (h * e j (p j a)) := fun j h a => by
    obtain ⟨⟨a, q⟩, rfl⟩ := (E j).surjective a
    rw [hL, hp, hp]
  obtain ⟨x, hx⟩ := (W.op_iso _ (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E)).2 (S.gr (fun j a => equivFin _ (p j a)) (fun j a => (π j (e j (p j a)))⁻¹) u)
  obtain ⟨y, rfl⟩ := (mapsIntoStatement_holds _ _ _ S).copy_of_transitive x (fun _ q => equivFin _ q) (fun j => ((e j).symm.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (𝒜 j) (𝒜 j))).range)
    (fun _ _ _ => i) (fun j q q' => ⟨_, ⟨e j q' * (e j q)⁻¹, rfl⟩, by simp⟩) (op_inj (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E) (by
      have := auxiliary_matrix_lemma (S := S) E (f 1) x
      rw [hx, W.gr_gr _ _ _ _ (f fun j q => (π j (e j q))⁻¹) (f 1) (fun _ _ _ z => z)] at this
      rw [hx]
      convert this.symm using 3
      · funext j a; rw [hp j a.1 a.2]
      · exact (one_mul _).symm)) fun g => op_inj (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv E) (by
      choose h hh using fun j => (g j).2
      have a := om (S := S) (ι := ι.mul ν) (κ := ι.mul ν) (fun j => (Equiv.refl _).prodCongr (g j).1) E x
      have a' := om (S := S) E (fun j => L j (h j)) x
      refine a.trans (Eq.trans (congrArg (S.op · x) (funext fun j => congrArg _ (funext fun z => ?_))) (a'.symm.trans ?_))
      · rw [← hh]; exact (hL j _ z.1 z.2).symm
      have f' : ∀ r : ∀ j, ν.ι j → G j, IsConstantOnFibres (fun j a => (equivFin _ (p j (L j (h j) a)) : ℕ)) fun j a => r j (p j a) := fun r j a a' z =>
        congrArg _ (by simpa [pL] using i z)
      rw [hx]
      conv_rhs => rw [← l h, auxiliary_matrix_lemma _ (f fun j q => (π j (e j q))⁻¹)]
      congr 1
      have c := W.grading_rename_compat (fun j a => (equivFin _ (p j (L j (h j) a)) : ℕ)) (fun j a => (π j (e j (p j (L j (h j) a))))⁻¹) 1 (fun j => π j (h j)) u
        fun j a a' z => congrArg (fun q => (π j (e j q))⁻¹) (i z)
      have t := W.gr_gr _ _ 1 _ (f 1) (f' fun j q => (π j (e j q))⁻¹) (fun j a a' z => by simp only [pL, i z]) u
      rw [rename_one_eq_self₂] at c
      rw [s, mul_one] at t
      rw [c, ← t]
      congr 1
      funext j a
      simp [pL])
  refine ⟨y, ?_, hx.symm⟩
  rw [← gr_cm E (f fun j q => π j (e j q)) (fun j a a' q => by simp only [hp, and_self]) y, cm, hx,
    W.gr_gr _ _ _ _ (f fun j q => (π j (e j q))⁻¹) (f fun j q => π j (e j q)) (fun _ _ _ z => z)]
  refine s.symm.trans ?_
  congr 1
  funext j a
  simp
omit E
variable {d : ∀ j, ι.ι j → ℕ}
def GradedBlockCondition (d : ∀ j, ι.ι j → ℕ) (S : UltrafilterModuleSystem b R G) (t : Mat R ι ι) : Prop := S.AsymptoticMatrixCondition t ∧ ∀ j a a', d j a ≠ d j a' → t j a a' = 0
theorem GradedBlockCondition.gr {t : Mat R ι ι} (h : GradedBlockCondition d S t) {ρ} (f : IsConstantOnFibres d ρ) (x) : S.gr d ρ (S.op t x) = S.op t (S.gr d ρ x) :=
  (lw S).gr_op _ _ _ _ _ _ f f h.1 (.of_forall fun j => ⟨fun a a' => ⟨fun z => h.2 _ _ _ z.ne, by split_ifs with z; exacts [rfl, h.2 _ _ _ z]⟩,
    fun a a' z => f j _ _ (not_not.1 (mt (h.2 j a a') z))⟩) x
theorem two {A B P : Mat R ι ι} (a : GradedBlockCondition d S A) (h : GradedBlockCondition d S B) (p : GradedBlockCondition d S P) {ρ σ w : Rg G ι} (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d σ) (f'' : IsConstantOnFibres d w) {r : ∀ j, G j} {z : S.X ι}
    (e : ∀ᶠ j in (b.U : Filter ℕ), P j * A j = A j * (B j * P j) ∧ ∀ x, r j * ρ j x = ρ j x * (σ j x * w j x) * r j) (s : S.gr d 1 z = z) (k : S.gr d w z = z)
    (q : S.op P (S.ren r z) = z) : dist (S.op B (S.gr d σ z)) z ≤ 2 * dist (S.op A (S.gr d ρ z)) z := by
  have W := lw S
  have m : ∀ {x y : Rg G ι}, IsConstantOnFibres d x → IsConstantOnFibres d y → IsConstantOnFibres d (x * y) := fun x y j a a' z => congrArg₂ (· * ·) (x j a a' z) (y j a a' z)
  have g := fun {x y : Rg G ι} (u : IsConstantOnFibres d x) (v : IsConstantOnFibres d y) => W.gr_gr d d x y u v fun _ _ _ z => z
  have c : S.ren r (S.gr d ρ z) = S.gr d (ρ * (σ * w)) (S.ren r z) := by
    have u := W.grading_rename_compat d ρ r 1 z f
    have v := W.grading_rename_compat d _ 1 r z (m f (m f' f''))
    rw [rename_one_eq_self₂] at u v
    rw [u, v]
    exact congrFun (W.gr_congr _ _ _ _ (e.mono fun j e => ⟨fun _ _ => .rfl, funext fun x => by simp [e.2]⟩) (fun j a a' z => by simp only [f j a a' z])
      fun j a a' z => by simp only [m f (m f' f'') j a a' z]) z
  have t : S.op P (S.ren r (S.op A (S.gr d ρ z))) = S.op A (S.gr d ρ (S.op B (S.gr d σ z))) := by
    rw [W.rename_operator_comm _ _ a.1, c, op_sq p.1 a.1 a.1 (h.1.mul p.1) (.of_eq (e.mono fun _ e => e.1)), W.op_mul _ _ h.1 p.1, ← p.gr (m f (m f' f'')), q, h.gr f,
      ← g (m f' f'') f, ← g f'' f', k]
  have o : IsConstantOnFibres d (1 : Rg G ι) := fun _ _ _ _ => rfl
  have i := ((W.gr_tw d ρ f).2.2 (S.op B (S.gr d σ z)) (by rw [Set.mem_setOf_eq, h.gr o, g f' o, one_mul]) z s).1
  rw [← i, ← (W.op_iso _ a.1).1.dist_eq, ← t, two_mul]
  refine (dist_triangle _ z _).trans (add_le_add (le_of_eq ?_) (dist_comm _ _).le)
  conv_lhs => rw [← congrArg (dist _) q]
  rw [(W.op_iso _ p.1).1.dist_eq, (W.rename_iso r).dist_eq]

end TranscendenceDegreeOne.E.ER
