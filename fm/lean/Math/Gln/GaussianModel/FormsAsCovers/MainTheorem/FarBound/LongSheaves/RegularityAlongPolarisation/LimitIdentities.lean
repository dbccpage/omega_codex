import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Ultrapower

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Diagonal Seeds PartialClassEmbedding Native
open scoped ENNReal

local notation "𝔤" => ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (A : Native X)

abbrev maps : Subring (Module.End A.R A.N) := .centralizer (.range A.y)

variable {A} in
def Lifting (L : A.Limit) : Prop := ∃ F : maps A →+* Module.End L.R L.N, (∀ π, (∀ s, Commute (F π) (L.w s)) ∧ ∀ Z, (L.lim Z).map (F π) = L.lim (Z.map π.1)) ∧
  ∀ π s, π.1 = A.y s → F π = L.w (mk₃ fun _ => s)

theorem exists_lifting : ∃ L : A.Limit, (∀ Γ, A.Full Γ → 𝔤 Γ ⊥ ≠ ∞ → L.Keeps Γ) ∧ Lifting L := by
  obtain ⟨L, sees, has⟩ := A.eventually_keeps.exists
  obtain ⟨w, e⟩ := Native.exists_terms A.y L
  refine ⟨⟨_, _, w, _, has.tends e sees (j := id) (fun _ => rfl) fun _ => rfl⟩, fun _ full fin _ => le_limit sees (gauge_nulls sees X.self.C full fin) fin, ?_⟩
  have k (π : maps A) := nulls_le A.y L (g := fun _ => π.1) fun _ U => le_iInf fun t => share_le A.y (Submodule.map_le_iff_le_comap.2 fun _ m =>
    let ⟨v, e⟩ := t.2 m; ⟨π.1 v, e ▸ LinearMap.congr_fun (π.2 _ ⟨t, rfl⟩) v⟩)
  let G := (onEnd L A.copies).comp ((Pi.constRingHom _ _).comp (maps A).subtype)
  refine ⟨.mk' ⟨⟨fun π => Submodule.mapQ _ _ (G π) (k π), Submodule.linearMap_qext _ (congrArg (nulls A.y L).mkQ.comp G.map_one)⟩,
    fun a b => Submodule.linearMap_qext _ (congrArg (nulls A.y L).mkQ.comp (G.map_mul a b))⟩ fun a b => Submodule.linearMap_qext _ (congrArg (nulls A.y L).mkQ.comp (G.map_add a b)), fun π => ?_,
    fun π s eq => Submodule.linearMap_qext _ ((congrArg (fun u : Module.End A.R A.N => (nulls A.y L).mkQ ∘ₗ onEnd L A.copies fun _ => u) eq).trans (e fun _ => s).symm)⟩
  change (∀ s, Commute (Submodule.mapQ _ _ _ (k π)) (w s)) ∧ ∀ Z, (Native.limit A.y L Z).map (Submodule.mapQ _ _ _ (k π)) = Native.limit A.y L _
  refine ⟨mk₃_surjective.forall.2 fun s => Submodule.linearMap_qext _ ?_, fun Z => by rw [Native.limit, ← Submodule.map_comp, Submodule.mapQ_mkQ, Submodule.map_comp, map_onEnd, Native.limit]⟩
  simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc, e, Submodule.mapQ_mkQ]; simp only [← LinearMap.comp_assoc, e, Submodule.mapQ_mkQ]
  exact congrArg (nulls A.y L).mkQ.comp (Commute.map (x := fun _ => π.1) (y := (A.y <| s ·)) (funext fun q => (π.2 _ ⟨s q, rfl⟩).symm) (onEnd L A.copies))

end FormsAsCovers.Summit.Far.Slow
