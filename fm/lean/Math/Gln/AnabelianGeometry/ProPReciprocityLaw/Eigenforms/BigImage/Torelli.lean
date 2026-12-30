import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Assembly

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Topology Module ProP.Count Density Forms.Rigidity Forms.Moduli

variable {p g r : ℕ} [Fact p.Prime] {P G : Type} [Group P] [TopologicalSpace P] [Group G] (α : G →* MulAut P)
  {t : Character p P} (b : Basis (Fin r) (PadicAlgCl p) (Member t))

def actionMatrix (γ : G) : Mat r (PadicAlgCl p) := LinearMap.toMatrix b b (memberAction t (α γ))

theorem trace_actionMatrix (γ : G) : (actionMatrix α b γ).trace = memberTrace t (α γ) :=
  (LinearMap.trace_eq_matrix_trace _ b _).symm

variable [TopologicalSpace G]

variable (p g) in
structure IsSurfaceAction : Prop where
  surface : IsProSurfaceGroup p g P
  genus : 2 ≤ g
  continuous : Continuous fun z : G × P => α z.1 z.2

namespace IsSurfaceAction
variable {α} (hα : IsSurfaceAction p g α)
include hα

omit [Fact p.Prime] in
theorem continuous_apply (γ : G) : Continuous (α γ) := hα.continuous.comp (.prodMk_right γ)

theorem normal : (torelliPart p α).Normal := ⟨fun n hn γ l y => by
  have : l (α γ (α n (α γ⁻¹ y))) = l (α γ (α γ⁻¹ y)) := hn (l.comp ⟨(α γ).toMonoidHom, hα.continuous_apply γ⟩) _
  simpa using this⟩

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]

theorem fixesClass (n : torelliPart p α) (y : P) : FixesClass (α n) y := by_contra fun h =>
  (hα.surface.exists_ne_one_iff.2 h).elim fun l hl => hl (by simp [n.2 l y])

theorem fixesCharacter (ht : IsOpen (t.ker : Set P)) (n : torelliPart p α) : FixesCharacter t (α n) :=
  ⟨hα.continuous_apply n, fun y => Torelli.apply_eq_of_fixesClass (hα.fixesClass n y) t (t.ker.isClosed_of_isOpen ht)⟩

@[simps] def magnus (ht : IsOpen (t.ker : Set P)) : torelliPart p α →* Mat r (PadicAlgCl p) where
  toFun n := actionMatrix α b n
  map_one' := by simp [actionMatrix]
  map_mul' m n := by
    rw [actionMatrix, Subgroup.coe_mul, map_mul, memberAction_mul (hα.fixesCharacter ht m) (hα.fixesCharacter ht n)]
    exact LinearMap.toMatrix_mul ..

variable [IsTopologicalGroup G] [CompactSpace G] {q : G → Prop}

omit [Fact p.Prime] in
theorem exists_level (h : ∀ᶠ γ in 𝓝 1, q γ) : ∃ V : OpenNormalSubgroup P,
    ∀ δ, α δ ∈ Torelli.trivialModulo V.toSubgroup → ∃ γ, q γ ∧ α γ = α δ := by
  have : Nonempty (OpenNormalSubgroup P) := ⟨⊤, Subgroup.normal_top⟩
  refine exists_subset_nhds_of_compactSpace (V := fun V : OpenNormalSubgroup P => {δ | ∀ y, α δ y * y⁻¹ ∈ V})
    (U := {δ | ∃ γ, q γ ∧ α γ = α δ}) (fun V W => ⟨V ⊓ W, fun _ h y => (h y).1, fun _ h y => (h y).2⟩)
    (fun V => ?_) (mem_nhdsSet_iff_forall.2 fun δ hδ => ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => V.isClosed.preimage ((hα.continuous.comp (.prodMk_left y)).mul continuous_const)
  have one : α δ = 1 :=
    MulEquiv.ext fun y => eq_of_forall_mk_eq fun V => Torelli.mem_trivialModulo.1 (Set.mem_iInter.1 hδ V) y
  rw [← map_mul_left_nhds_one, mem_map]
  exact h.mono fun γ hγ => ⟨γ, hγ, by simp [one]⟩

theorem exists_subgroup (h : ∀ᶠ γ in 𝓝 1, q γ) : ∃ (H : Subgroup (torelliPart p α)) (_ : H.Normal),
    H.FiniteIndex ∧ IsPGroup p (torelliPart p α ⧸ H) ∧ ∀ n ∈ H, ∃ γ, q γ ∧ α γ = α n := by
  obtain ⟨W, hW⟩ := hα.exists_level h
  obtain ⟨V, le, hV⟩ := hα.surface.exists_characteristic_le W
  obtain ⟨φ, hφ⟩ : ∃ φ : torelliPart p α →* MulAut (P ⧸ V.toSubgroup), ∀ n (y : P), φ n y = α n y :=
    ⟨.mk' (fun n => QuotientGroup.congr _ _ (α n) <| Subgroup.ext fun y =>
        Subgroup.mem_map_equiv.trans (hV _ (continuous_mulAut_inv (hα.continuous_apply n)) y).symm)
      fun m n => MulEquiv.ext (QuotientGroup.forall_mk.2 fun y =>
        congrArg QuotientGroup.mk (DFunLike.congr_fun (map_mul α m.1 n.1) y)), fun _ _ => rfl⟩
  refine ⟨φ.ker, inferInstance, inferInstance, QuotientGroup.forall_mk.2 fun n => ?_, fun n hn => ?_⟩
  · obtain ⟨k, hk⟩ := Burnside.exists_pow_eq_one (hα.surface.1 V) (β := φ n) <|
      QuotientGroup.forall_mk.2 fun y => Burnside.mem_frattini (hα.surface.1 V) fun χ => χ.eq_iff.1 <| by
        rw [hφ]
        exact Torelli.apply_eq_of_fixesClass (hα.fixesClass n y) (χ.comp (QuotientGroup.mk' _))
          (((isLocallyConstant_mk V).comp χ).isClosed_fiber 1)
    exact ⟨k, (QuotientGroup.eq_one_iff (n ^ p ^ k)).2 ((φ.map_pow _ _).trans hk)⟩
  · have : α n ∈ Torelli.trivialModulo V.toSubgroup :=
      Torelli.mem_trivialModulo.2 fun y => by rw [← hφ, MonoidHom.mem_ker.1 hn, MulAut.one_apply]
    exact hW n fun y => le (this y)

variable (ht : IsOpen (t.ker : Set P)) (dvd : p ∣ r) (pos : 0 < r)
  (gram : HasGram (adjoint fun n : torelliPart p α => memberTrace t (α n)) (r ^ 2 - 1) .univ)
include ht dvd pos gram

theorem isFull : IsFull (𝓝 1) (actionMatrix α b) := fun U hU h => by
  obtain ⟨H, _, _, power, cover⟩ := hα.exists_subgroup h
  refine (clifford p r _ _ H (hα.magnus b ht) Fact.out dvd pos power
    (by simpa only [magnus_apply, trace_actionMatrix] using gram)).2.1 U hU (eventually_principal.2 fun n hn => ?_)
  obtain ⟨γ, hγ, e⟩ := cover n hn
  rwa [magnus_apply, actionMatrix, ← e]

theorem adjoint_conj {a : G} (h : IsLinked (𝓝 1) (actionMatrix α b) fun γ => actionMatrix α b (a⁻¹ * γ * a))
    {n : G} (hn : n ∈ torelliPart p α) :
    adjoint (fun γ => memberTrace t (α γ)) (a * n * a⁻¹) = adjoint (fun γ => memberTrace t (α γ)) n := by
  have normal := hα.normal
  obtain ⟨f, hf⟩ := h
  obtain ⟨H, _, _, power, cover⟩ := hα.exists_subgroup hf
  have := (clifford p r _ _ H (hα.magnus b ht) Fact.out dvd pos power
    (by simpa only [magnus_apply, trace_actionMatrix] using gram)).2.2
    ((hα.magnus b ht).comp (MulAut.conjNormal a⁻¹).toMonoidHom) ⟨f, eventually_principal.2 fun m hm => by
      obtain ⟨γ, hγ, e⟩ := cover m hm
      simpa [actionMatrix, e] using hγ⟩
  simpa [adjoint, trace_actionMatrix, mul_assoc] using congrFun this ⟨_, normal.conj_mem n hn a⟩

end IsSurfaceAction
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
