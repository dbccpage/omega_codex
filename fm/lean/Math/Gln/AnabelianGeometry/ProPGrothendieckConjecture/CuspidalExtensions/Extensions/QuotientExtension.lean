import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime]
theorem Pz_map₂ {P F : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] (φ : P →ₜ* F) {y w : P} {u} (h : IsPadicPower₅ p y u w) : IsPadicPower₅ p (φ y) u (φ w) :=
  let ⟨e, a, b, c⟩ := h; ⟨φ.toMonoidHom.comp e, φ.continuous.comp a, congrArg φ b, congrArg φ c⟩
theorem exists_toAdd_eq_ka_of_conj {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] {n : ℕ} {x : Fin (n + 1) → P} (φ : P →ₜ* F) {y : Fin n → F}
    (mk : ProPGrothendieck.IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) (my : ProPGrothendieck.IsProPPuncturedSphereGroup p y) (hF : ∀ U : OpenSubgroup F, ∃ e, U.toSubgroup.index = p ^ e)
    (hy : ∀ i, φ (x i.castSucc) = y i) (h1 : φ (x (Fin.last n)) = 1) {c : MulAut P} {d : MulAut F} (dc : Continuous d) (cd : ∀ q, d (φ q) = φ (c q)) {la} (st : PreservesMarks p x c la) :
    PreservesMarks p y d la ∧ (∀ i i' j k, MarkIndicesDistinct i i' j k → ka p y i i' j k d = ka p x i.castSucc i'.castSucc j.castSucc k.castSucc c) ∧
      (c (x (Fin.last n)) = x (Fin.last n) → la = 1 → ∀ q, d = MulAut.conj q → ∀ i j k l, i ≠ j → i ≠ k → IsMarkDifferenceCharacter p y j k l → (l q).toAdd = ka p x i.castSucc (Fin.last n) j.castSucc k.castSucc c) := by
  obtain ⟨-, u, hu⟩ := st
  have sd : ConjugatesMarksToPowers p y d la fun i => φ (u i.castSucc) := fun i => by simpa [← cd, hy] using Pz_map₂ φ (hu i.castSucc)
  have lf : ∀ j k l, IsMarkDifferenceCharacter p y j k l → IsMarkDifferenceCharacter p x j.castSucc k.castSucc (l.comp φ.toMonoidHom) := fun j k l f => ⟨f.1.comp φ.continuous, fun m => by
    induction m using Fin.lastCases with
    | last => simp [h1, (Fin.castSucc_ne_last _).symm]
    | cast m => simpa [hy] using f.2 m⟩
  obtain ⟨a1, -, -, -, -, a⟩ := markedLine_G1 p P _ x mk hP
  obtain ⟨b1, b2, -, -, -, b⟩ := markedLine_G1 p F _ y my hF
  have o1 : ∀ {y : P}, IsPadicPower₅ p y 1 y := fun {y} => let ⟨_, e, a, b, _⟩ := (a1 y 1).exists; ⟨e, a, b, b⟩
  refine ⟨⟨dc, _, sd⟩, fun i i' j k o => ?_, ?_⟩
  · obtain ⟨l, f⟩ := (b2 j k).exists
    rw [(b _ _ _ _ o).1 d la _ l sd f, (a _ _ _ _ (by simpa [MarkIndicesDistinct] using o)).1 c la u _ hu (lf _ _ _ f)]; rfl
  rintro e rfl q rfl i j k l i1 i2 f
  rw [(a _ _ _ _ (by simp [MarkIndicesDistinct, i1, i2, (Fin.castSucc_ne_last _).symm])).1 c 1 u _ hu (lf _ _ _ f)]
  obtain ⟨t, h⟩ := (cz_holds₂ p P _ x mk hP).1 (Fin.last n) 1 _ (u (Fin.last n)) one_ne_zero o1 (by
    have := (a1 _ _).unique o1 (hu (Fin.last n))
    rw [e] at this
    rw [← inv_mul_cancel_left (u _)⁻¹ (x _ * u _), ← mul_assoc (u _)⁻¹, ← this, inv_inv])
  obtain ⟨s, g⟩ := (cz_holds₂ p F _ y my hF).1 i 1 _ (q⁻¹ * φ (u i.castSucc)) one_ne_zero (hy i ▸ Pz_map₂ φ o1) (by
    have := (b1 _ _).unique (hy i ▸ Pz_map₂ φ o1) (sd i)
    rw [MulAut.conj_apply] at this
    nth_rw 1 [this]; group)
  have h2 := toAdd_eq_mul_of_padicPow g f.1
  rw [f.2, if_neg i1, if_neg i2, sub_self, mul_zero, map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_zero] at h2
  have h3 := eq_one_of_padicPow_one (h1 ▸ Pz_map₂ φ h)
  change _ = (l (φ _)).toAdd - (l (φ _)).toAdd
  rw [h3, h2]; simp
theorem exists_quotient_extension {g n : ℕ} {B G F E P E' : Type} [Group B] [TopologicalSpace B] [Pf B] [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E] [Pf E]
    [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E'] {χ : B →* ℤ_[p]ˣ} {ρ : G →* B} (ρ1 : Continuous ρ) (ρ2 : Function.Surjective ρ) (M : Mx (χ.comp ρ) g n F E) {r : G →* E}
    (A : AddedCusp M r P E') (r1 : Continuous r) (r2 : ∀ s, M.π (r s) = s) (ce : Subgroup.center F = ⊥) (inn : ∀ s, ρ s = 1 → DifferByInner id (KernelConj M (r s))) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (M' : Mx χ g n F D) (r' : G →* D) (A' : AddedCusp M' r' P E'), Continuous r' ∧ (∀ s, M'.π (r' s) = ρ s) ∧
      A'.N.S = A.N.S ∧ A'.N.j = A.N.j ∧ A'.N.π = A.N.π ∧ A'.φ = A.φ := by
  have cl : IsClosed (((ρ.comp M.π.toMonoidHom).ker ⊓ (KernelConj M).ker : Subgroup E) : Set E) := by
    have : (((ρ.comp M.π.toMonoidHom).ker ⊓ (KernelConj M).ker : Subgroup E) : Set E) = {e | ρ (M.π e) = 1} ∩ ⋂ q, {e | e * M.j q * e⁻¹ = M.j q} := Set.ext fun e =>
      and_congr_right' ⟨fun h => Set.mem_iInter.2 fun q => (j_kernelConj M e q).symm.trans (congrArg M.j (DFunLike.congr_fun h q)),
        fun h => MulEquiv.ext fun q => M.inj ((j_kernelConj M e q).trans (Set.mem_iInter.1 h q))⟩
    rw [this]
    exact (isClosed_eq (ρ1.comp M.π.continuous) continuous_const).inter (isClosed_iInter fun q => isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨D, _, _, _, m, ms, mk⟩ := exists_profinite_quotient_ker_eq _ inferInstance cl
  obtain ⟨π, p1, p2⟩ := hs_via (.id D) m.toMonoidHom (ρ.comp M.π.toMonoidHom) continuous_id m.continuous (ρ1.comp M.π.continuous) ms (mk.le.trans inf_le_left)
  replace p2 : ∀ e, π (m e) = ρ (M.π e) := fun e => p2 _ e rfl
  have pj : ∀ q, M.π (M.j q) = 1 := fun q => (M.ex _).2 ⟨q, rfl⟩
  have ji : Function.Injective (m.comp M.j) := (injective_iff_map_eq_one _).2 fun q o => ce.le (Subgroup.mem_center_iff.2 fun s => by
    have := DFunLike.congr_fun ((kernelConj_j_eq_conj M q).symm.trans (mk.le o).2) s
    exact (mul_inv_eq_iff_eq_mul.1 this).symm)
  refine ⟨D, _, _, ‹_›, ⟨M.S, m.comp M.j, ⟨π, p1⟩, ji, ρ2.forall.2 fun s => ⟨m (r s), (p2 _).trans (by rw [r2])⟩, ms.forall.2 fun e => ⟨fun h => ?_, ?_⟩, ms.forall.2 fun e σ h => ?_⟩,
    m.toMonoidHom.comp r, ⟨⟨A.N.S, A.N.j, A.N.π, A.N.inj, A.N.surj, A.N.ex, fun e σ h => ?_⟩, m.comp A.f, A.φ, fun q => congrArg m (A.fj q),
      fun e => (p2 _).trans ((congrArg ρ (A.base e)).trans (p2 _).symm), A.onto, A.ker, A.old, A.orientationCompat, fun s => ?_⟩, m.continuous.comp r1, fun s => (p2 _).trans (by rw [r2]), rfl, rfl, rfl, rfl⟩
  · replace h : ρ (M.π e) = 1 := (p2 e).symm.trans h
    obtain ⟨q, hq⟩ := inn _ h
    obtain ⟨s, hs⟩ := (M.ex (e * (r (M.π e))⁻¹)).1 (by simp [r2])
    refine ⟨s * q, Eq.symm (m.toMonoidHom.eq_iff.2 (mk.ge ⟨by simp [pj, h], MulEquiv.ext fun y => ?_⟩))⟩
    rw [← eq_mul_inv_iff_mul_eq.1 hs]
    simp [kernelConj_j_eq_conj, hq, mul_assoc]
  · rintro ⟨q, h⟩
    rw [← h]
    exact (p2 _).trans ((congrArg ρ (pj q)).trans (map_one ρ))
  · obtain rfl : σ = KernelConj M e := funext fun q => ji ((h q).trans (by simp [j_kernelConj]))
    change M.S.HasCuspExponent _ (χ (π (m e)))
    rw [p2]
    exact M.mark e _ (j_kernelConj M e)
  · change A.N.S.HasCuspExponent σ (χ (π (m _)))
    rw [p2]
    exact A.N.mark e σ h
  · obtain ⟨e, e1, e2, e3⟩ := A.pt s
    refine ⟨e, e1, congrArg m e2, ?_⟩
    change _ = A.N.j (A.N.S.c _ (ofAdd (χ (π (m _)) : ℤ_[p])))
    rw [p2]
    exact e3
end ProPGrothendieck.CuspidalExtension
