import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Defs
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Cap
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Characters
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Level

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Matrix Module

variable {p g n : ℕ} [Fact p.Prime]

section Spaces

variable {Q : Type} [Group Q] [TopologicalSpace Q] (σ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

def cocycleSpace : Submodule (PadicAlgCl p) (Q → Fin n → PadicAlgCl p) where
  carrier := {z | IsCocycle σ z}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp only [Pi.add_apply, h.2, h'.2, mulVec_add]; abel⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x y => by simp [h.2, mulVec_smul]⟩

def coboundarySpace : Submodule (PadicAlgCl p) (Q → Fin n → PadicAlgCl p) :=
  LinearMap.range (LinearMap.pi fun x => (σ x).mulVecLin - .id)

variable {σ}

theorem mem_cocycleSpace {z : Q → Fin n → PadicAlgCl p} : z ∈ cocycleSpace σ ↔ IsCocycle σ z := .rfl

omit [TopologicalSpace Q] in
theorem mem_coboundarySpace {z : Q → Fin n → PadicAlgCl p} :
    z ∈ coboundarySpace σ ↔ ∃ v, z = fun x => σ x *ᵥ v - v :=
  exists_congr fun _ => eq_comm

end Spaces

namespace Pairing

theorem finrank_map_of_injOn {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] {f : V →ₗ[K] W} {S : Submodule K V} (h : Set.InjOn f S) :
    finrank K (S.map f) = finrank K S := by
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj h.injective]

variable {Q : Type} [Group Q] [TopologicalSpace Q] {σ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {a z : Q → Fin n → PadicAlgCl p} {Z : Submodule (PadicAlgCl p) (Q → Fin n → PadicAlgCl p)}

theorem isCrossed_iff : IsCrossed σ z ↔ IsCocycle σ z := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

omit [TopologicalSpace Q] in
theorem contragredient_dotProduct (x : Q) (v w : Fin n → PadicAlgCl p) :
    contragredient σ x⁻¹ *ᵥ v ⬝ᵥ w = v ⬝ᵥ σ x *ᵥ w := by
  simp [contragredient, dotProduct_mulVec, mulVec_transpose]

variable (P : Presentation p g Q)

variable (n) in
def values : (Q → Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p] Fin g ⊕ Fin g → Fin n → PadicAlgCl p :=
  .funLeft _ _ P.gen

variable (σ) in
def relation : (Fin g ⊕ Fin g → Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p :=
  ∑ j, (σ (positive P.gen j) - σ (negative P.gen j)).mulVecLin ∘ₗ .proj j

theorem relation_apply (β : Fin g ⊕ Fin g → Fin n → PadicAlgCl p) :
    relation σ P β = ∑ j, (σ (positive P.gen j) - σ (negative P.gen j)) *ᵥ β j :=
  LinearMap.sum_apply ..

variable (n) in
def capForm : (Q → Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p]
    Dual (PadicAlgCl p) (Fin g ⊕ Fin g → Fin n → PadicAlgCl p) :=
  ∑ j, (dotProductBilin (PadicAlgCl p) (PadicAlgCl p)).compl₁₂
    (LinearMap.proj (φ := fun _ => Fin n → PadicAlgCl p) (positive P.gen j)⁻¹ - .proj (negative P.gen j)⁻¹)
    (.proj j)

theorem capForm_apply (β : Fin g ⊕ Fin g → Fin n → PadicAlgCl p) :
    capForm n P a β = ∑ j, cap P.gen a j ⬝ᵥ β j := by
  rw [capForm, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

variable (σ Z) in
def orthogonal : Submodule (PadicAlgCl p) (Q → Fin n → PadicAlgCl p) :=
  cocycleSpace (contragredient σ) ⊓ (Z.map (values n P)).dualAnnihilator.comap (capForm n P)

theorem mem_orthogonal : a ∈ orthogonal σ Z P ↔
    IsCocycle (contragredient σ) a ∧ ∀ z ∈ Z, evaluate P.gen (fun u v => a u⁻¹ ⬝ᵥ z v) = 0 := by
  simp [orthogonal, mem_cocycleSpace, capForm_apply, evaluate, cap, values]

theorem injOn_values : Set.InjOn (values n P) (cocycleSpace σ) := fun _ h _ h' hz =>
  (isCrossed_iff.2 h).ext (isCrossed_iff.2 h') P.topologicallyGenerates (congrFun hz)

theorem injOn_capForm : Set.InjOn (capForm n P) (cocycleSpace σ) := fun _ h _ h' hz =>
  (isCrossed_iff.2 h).eq_of_cap_eq (isCrossed_iff.2 h') P fun j => dotProduct_eq _ _ fun v => by
    simpa [-Fintype.sum_sum_type, capForm_apply, Pi.single_apply, apply_ite (dotProduct _)] using
      LinearMap.congr_fun hz (Pi.single j v)

variable [IsTopologicalGroup Q] (hσ : IsOpen (σ.ker : Set Q))
include hσ

variable [CompactSpace Q]

theorem isIntegrable_of_isOpen : IsIntegrable p (Fin n → PadicAlgCl p) σ :=
  have := Iwasawa.continuousSMul_padicAlgCl p
  ⟨(Iwasawa.eval p σ hσ).toRingHom, fun _ => (Iwasawa.continuous_eval σ hσ).matrix_mulVec continuous_const,
    Iwasawa.eval_of σ hσ⟩

include P in
theorem exists_fg (h : IsCocycle σ z) :
    ∃ S : Submodule ℤ_[p] (Fin n → PadicAlgCl p), S.FG ∧ ∀ x, z x ∈ S := by
  have := Iwasawa.continuousSMul_padicAlgCl p
  have := σ.ker.quotient_finite_of_isOpen hσ
  let S := Submodule.span ℤ_[p] (Set.range fun i : (Q ⧸ σ.ker) × _ =>
    QuotientGroup.lift _ σ le_rfl i.1 *ᵥ z (P.gen i.2))
  have hS : S.FG := Submodule.fg_span (Set.finite_range _)
  refine ⟨S, hS, (isCrossed_iff.2 h).mem_of_generates P.topologicallyGenerates (S := S.toAddSubgroup)
    (Submodule.isCompact_of_fg hS).isClosed (fun x => ?_)
    (Set.forall_mem_range.2 fun j => Submodule.subset_span ⟨(1, j), by simp⟩)⟩
  exact (Submodule.span_le (p := S.comap ((σ x).mulVecLin.restrictScalars ℤ_[p]))).2 <|
    Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨(x * i.1, i.2), by simp⟩

variable [TotallyDisconnectedSpace Q]

theorem map_values : (cocycleSpace σ).map (values n P) = LinearMap.ker (relation σ P) := by
  ext β
  rw [LinearMap.mem_ker, relation_apply]
  refine ⟨?_, fun hβ => ((isIntegrable_of_isOpen hσ).exists_apply_gen P β hβ).imp fun z h =>
    ⟨isCrossed_iff.1 h.1, funext h.2⟩⟩
  rintro ⟨z, h, rfl⟩
  have h := isCrossed_iff.2 h
  exact (h.sum_smul_apply P.gen).trans (by rw [P.surfaceRelator_gen, h.one])

theorem orthogonal_cocycleSpace : orthogonal σ (cocycleSpace σ) P = coboundarySpace (contragredient σ) := by
  have hc (v) := isCrossed_iff.1 <|
    (isIntegrable_of_isOpen (isOpen_ker_contragredient hσ)).isCrossed_coboundary v
  have key (v) : (relation σ P).dualMap (dotProductEquiv _ _ v) =
      capForm n P fun x => contragredient σ x *ᵥ v - v := LinearMap.ext fun β => by
    simp [-Fintype.sum_sum_type, capForm_apply, cap, relation_apply, contragredient_dotProduct, sub_mulVec,
      dotProduct_sum]
  ext a
  rw [orthogonal, map_values P hσ, ← LinearMap.range_dualMap_eq_dualAnnihilator_ker, mem_coboundarySpace]
  constructor
  · rintro ⟨h, l, hl⟩
    obtain ⟨v, rfl⟩ := (dotProductEquiv _ _).surjective l
    exact ⟨v, injOn_capForm P h (hc v) (hl.symm.trans (key v))⟩
  · rintro ⟨v, rfl⟩
    exact ⟨hc v, _, key v⟩

theorem finrank_add_finrank_orthogonal (h₀ : ∀ v, (fun x => σ x *ᵥ v - v) ∈ Z) (h₁ : Z ≤ cocycleSpace σ) :
    finrank (PadicAlgCl p) Z + finrank (PadicAlgCl p) (orthogonal σ Z P) =
      finrank (PadicAlgCl p) (Fin g ⊕ Fin g → Fin n → PadicAlgCl p) := by
  suffices (orthogonal σ Z P).map (capForm n P) = (Z.map (values n P)).dualAnnihilator by
    rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq (Z.map (values n P)), ← this,
      finrank_map_of_injOn ((injOn_values P).mono h₁),
      finrank_map_of_injOn (S := orthogonal σ Z P) ((injOn_capForm P).mono fun _ h => h.1)]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_right) fun l hl => ?_
  choose w hw using fun j => (dotProductEquiv (PadicAlgCl p) (Fin n)).surjective
    (l ∘ₗ .single (PadicAlgCl p) (fun _ => Fin n → PadicAlgCl p) j)
  have hw (β) : l β = ∑ j, w j ⬝ᵥ β j := by
    conv_lhs => rw [← Finset.univ_sum_single β, map_sum]
    exact Finset.sum_congr rfl fun j _ => (LinearMap.congr_fun (hw j) _).symm
  obtain ⟨a, ha, hcap⟩ := (isIntegrable_of_isOpen (isOpen_ker_contragredient hσ)).exists_cap P w <|
    dotProduct_eq_zero (∑ j, (contragredient σ (P.gen j)⁻¹ - 1) *ᵥ w j) fun v => by
      simpa [-Fintype.sum_sum_type, hw, values, sum_dotProduct, sub_mulVec,
        contragredient_dotProduct] using (Submodule.mem_dualAnnihilator l).1 hl _ ⟨_, h₀ v, rfl⟩
  obtain rfl : capForm n P a = l := LinearMap.ext fun β => by simp only [capForm_apply, hcap, hw]
  exact ⟨a, ⟨isCrossed_iff.1 ha, hl⟩, rfl⟩

theorem comp_mem_orthogonal (hZ : Z ≤ cocycleSpace σ) (φ : Q →ₜ* Q) (hφ : ∀ x, σ (φ x) = σ x)
    (hφZ : ∀ z ∈ Z, ∃ z' ∈ Z, ∀ x, z x = z' (φ x)) (ha : a ∈ orthogonal σ Z P) :
    (fun x => a (φ x)) ∈ orthogonal σ Z P := by
  have := Iwasawa.continuousSMul_padicAlgCl p
  rw [mem_orthogonal] at ha ⊢
  obtain ⟨ha, h₀⟩ := ha
  refine ⟨⟨ha.1.comp φ.continuous, fun x y => by simp [ha.2, contragredient, ← hφ x⁻¹]⟩, fun z' hz' => ?_⟩
  obtain ⟨z, hz, he⟩ := hφZ z' hz'
  have h : IsCocycle σ z := hZ hz
  obtain ⟨S, hS, haS⟩ := exists_fg P (isOpen_ker_contragredient hσ) ha
  obtain ⟨S', hS', hzS⟩ := exists_fg P hσ h
  have hc : IsTwoCocycle fun u v => a u⁻¹ ⬝ᵥ z v :=
    ⟨(ha.1.comp continuous_fst.inv).dotProduct h.1.snd', by simp [(isCrossed_iff.2 h).one],
      fun u v w => by simp [ha.2, h.2, contragredient_dotProduct]⟩
  simpa [he, h₀ z hz] using P.evaluate_map_of_fg φ.toMonoidHom hc
    (hS.map₂ (dotProductBilin ℤ_[p] ℤ_[p]) hS') fun u v =>
      Submodule.apply_mem_map₂ (dotProductBilin ℤ_[p] ℤ_[p]) (haS u⁻¹) (hzS v)

end Pairing

open Pairing

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} {C L : Subgroup Φ.group}

theorem finiteDimensional_cocycleSpace (hg : 1 ≤ g) (hL : IsOpenIn L Φ.kernel)
    (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    FiniteDimensional (PadicAlgCl p) (cocycleSpace σ) :=
  let ⟨P⟩ := Presentation.nonempty_of_isOpenIn hg hL
  .of_injective ((values n P).domRestrict (cocycleSpace σ)) (injOn_values P).injective

theorem le_finrank_cocycleSpace {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (hg : 2 ≤ g)
    (hL : IsOpenIn L Φ.kernel) (hσ : IsOpen (σ.ker : Set L)) (hn : 0 < n) :
    L.relIndex Φ.kernel ≤ finrank (PadicAlgCl p) (cocycleSpace σ) := by
  have := Profinite.compactSpace_of_isClosed (hL.isClosed Φ.isClosed_kernel)
  obtain ⟨P⟩ := Presentation.nonempty_of_isOpenIn (by omega) hL
  refine (Nat.le_mul_of_pos_left _ (by omega : 0 < g - 1)).trans ?_
  generalize (g - 1) * L.relIndex Φ.kernel = d at P
  have h₁ := (LinearMap.range (relation σ P)).finrank_le.trans_eq (finrank_fin_fun _)
  have h₂ := (relation σ P).finrank_range_add_finrank_ker.trans
    (by simp [finrank_pi_fintype] : _ = (d + 1 + (d + 1)) * n)
  rw [← finrank_map_of_injOn (injOn_values P), map_values P hσ]
  nlinarith

theorem IsStableSpace.exists_contragredient {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
    {Z : Submodule (PadicAlgCl p) (L → Fin n → PadicAlgCl p)} (hZ : IsStableSpace C σ Z) (hg : 1 ≤ g)
    (hL : IsOpenIn L Φ.kernel) (hσ : IsOpen (σ.ker : Set L))
    (hC : ∀ c ∈ C, ∀ x : L, ∃ hx : c * x * c⁻¹ ∈ L, σ ⟨_, hx⟩ = σ x) :
    ∃ Z', IsStableSpace C (contragredient σ) Z' ∧
      finrank (PadicAlgCl p) Z' + finrank (PadicAlgCl p) Z =
        finrank (PadicAlgCl p) (coboundarySpace (contragredient σ)) +
          finrank (PadicAlgCl p) (cocycleSpace σ) := by
  have := Profinite.compactSpace_of_isClosed (hL.isClosed Φ.isClosed_kernel)
  obtain ⟨P⟩ := Presentation.nonempty_of_isOpenIn hg hL
  have hle : Z ≤ cocycleSpace σ := hZ.isCocycle
  refine ⟨orthogonal σ Z P, ⟨fun v => ?_, fun _ h => h.1, fun c hc hcL a => ?_⟩, ?_⟩
  · have := (orthogonal_cocycleSpace P hσ).ge (mem_coboundarySpace.2 ⟨v, rfl⟩)
    rw [mem_orthogonal] at this ⊢
    exact ⟨this.1, fun z hz => this.2 z (hle hz)⟩
  · exact comp_mem_orthogonal P hσ hle (Profinite.restrict (Profinite.conjMap c) hcL)
      (fun x => (hC c hc x).2) fun z hz =>
        ⟨_, hZ.conj c⁻¹ (inv_mem hc) (fun x hx => (hC _ (inv_mem hc) ⟨x, hx⟩).1) z hz,
          fun x => congrArg z (Subtype.ext (show x.1 = c⁻¹ * (c * x * c⁻¹) * c⁻¹⁻¹ by group))⟩
  · rw [← orthogonal_cocycleSpace P hσ, add_comm, finrank_add_finrank_orthogonal P hσ hZ.coboundary hle,
      ← finrank_add_finrank_orthogonal P hσ (fun v => hle (hZ.coboundary v)) le_rfl, Nat.add_comm (finrank _ _)]

end MainClauses.AnabelianReciprocity.Tower.Exact
