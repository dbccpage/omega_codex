import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.BrauerNesbitt
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition

open Module LinearMap Submodule
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection.ClassesLc
variable {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
  {U W C : Submodule ℂ V} {U' W' : Submodule ℂ V'} {A : End ℂ V} {A' : End ℂ V'}

def tr (A : End ℂ V) (U : Submodule ℂ V) : ℂ := if h : ∀ x ∈ U, A x ∈ U then trace ℂ U (A.restrict h) else 0
variable (ρ) in
def Inv (U : Submodule ℂ V) : Prop := ∀ g, ∀ x ∈ U, ρ g x ∈ U
variable (ρ) in
def IsSemisimpleSubspace (W : Submodule ℂ V) : Prop := ∀ U, Inv ρ U → ∃ C, Inv ρ C ∧ C ≤ W ∧ Disjoint U C ∧ W ≤ U ⊔ C
variable (ρ ρ') in
def Hom (c : G → ℂ) (f : V →ₗ[ℂ] V') : Prop := ∀ g x, ρ' g (f x) = c g • f (ρ g x)

theorem Inv.top : Inv ρ ⊤ := fun _ _ _ => trivial
theorem Inv.bot : Inv ρ ⊥ := fun _ _ h => by simp_all
theorem Inv.inf (h : Inv ρ U) (h' : Inv ρ W) : Inv ρ (U ⊓ W) := fun g x a => ⟨h g x a.1, h' g x a.2⟩
theorem Inv.sup (h : Inv ρ U) (h' : Inv ρ W) : Inv ρ (U ⊔ W) := fun g => show U ⊔ W ≤ (U ⊔ W).comap (ρ g) from
  sup_le (fun x a => mem_sup_left (h g x a)) fun x a => mem_sup_right (h' g x a)
variable {c : G → ℂ} {f : V →ₗ[ℂ] V'}
theorem Inv.map (h : Inv ρ U) (H : Hom ρ ρ' c f) : Inv ρ' (U.map f) := by
  rintro g _ ⟨x, a, rfl⟩
  exact H g x ▸ smul_mem _ _ ⟨_, h g x a, rfl⟩
theorem Inv.comap (h : Inv ρ' U') (H : Hom ρ ρ' c f) (c0 : ∀ g, c g ≠ 0) : Inv ρ (U'.comap f) := fun g x a =>
  (U'.smul_mem_iff (c0 g)).1 (H g x ▸ h g _ a)
theorem hom_one : Hom ρ ρ' 1 f ↔ ∀ g x, ρ' g (f x) = f (ρ g x) := by simp [Hom]

theorem semisimple_top_iff : IsSemisimpleSubspace ρ ⊤ ↔ ∀ U, Inv ρ U → ∃ C, IsCompl U C ∧ Inv ρ C := forall₂_congr fun _ _ => exists_congr fun _ =>
  ⟨fun h => ⟨⟨h.2.2.1, codisjoint_iff_le_sup.2 h.2.2.2⟩, h.1⟩, fun h => ⟨h.2, le_top, h.1.1, h.1.2.top_le⟩⟩
theorem IsSemisimpleSubspace.bot : IsSemisimpleSubspace ρ ⊥ := fun _ _ => ⟨⊥, .bot, le_rfl, disjoint_bot_right, bot_le⟩
theorem IsSemisimpleSubspace.sup (h : IsSemisimpleSubspace ρ U) (h' : IsSemisimpleSubspace ρ W) : IsSemisimpleSubspace ρ (U ⊔ W) := fun X hX => by
  obtain ⟨C, a, b, d, e⟩ := h X hX
  obtain ⟨C', a', b', d', e'⟩ := h' _ (hX.sup a)
  exact ⟨C ⊔ C', a.sup a', sup_le_sup b b', d.disjoint_sup_right_of_disjoint_sup_left d', sup_assoc X C C' ▸ sup_le (e.trans le_sup_left) e'⟩
theorem IsSemisimpleSubspace.mono (h : IsSemisimpleSubspace ρ W) (i : Inv ρ U) (le : U ≤ W) : IsSemisimpleSubspace ρ U := fun X hX => by
  obtain ⟨C, a, -, d, e⟩ := h _ (hX.inf i)
  refine ⟨C ⊓ U, a.inf i, inf_le_right, disjoint_def.2 fun x p q => disjoint_def.1 d x ⟨p, q.2⟩ q.1, fun x p => ?_⟩
  obtain ⟨y, q, z, r, rfl⟩ := mem_sup.1 (e (le p))
  exact add_mem_sup q.1 ⟨r, (U.add_mem_iff_right q.2).1 p⟩
theorem IsSemisimpleSubspace.map (h : IsSemisimpleSubspace ρ U) (H : Hom ρ ρ' c f) (c0 : ∀ g, c g ≠ 0) : IsSemisimpleSubspace ρ' (U.map f) := fun X hX => by
  obtain ⟨C, a, b, d, e⟩ := h _ (hX.comap H c0)
  refine ⟨C.map f, a.map H, map_mono b, disjoint_def.2 ?_, (map_mono e).trans (by rw [Submodule.map_sup]; exact sup_le_sup_right (map_comap_le ..) _)⟩
  rintro _ p ⟨x, q, rfl⟩
  rw [disjoint_def.1 d x p q, map_zero]
theorem IsSemisimpleSubspace.sub (h : IsSemisimpleSubspace ρ U) (i : Inv ρ U) : IsSemisimpleSubspace (ρ.subrepresentation U i) ⊤ := fun X hX => by
  have H : Hom (ρ.subrepresentation U i) ρ 1 U.subtype := hom_one.2 fun _ _ => rfl
  obtain ⟨C, a, b, d, e⟩ := h _ (hX.map H)
  refine ⟨C.comap U.subtype, a.comap H (by simp), le_top, disjoint_def.2 fun x p q => Subtype.ext (disjoint_def.1 d _ ⟨x, p, rfl⟩ q), fun x _ => ?_⟩
  obtain ⟨_, ⟨y, q, rfl⟩, z, r, s⟩ := mem_sup.1 (e x.2)
  exact mem_sup.2 ⟨y, q, ⟨z, b r⟩, r, Subtype.ext s⟩
theorem IsSemisimpleSubspace.proj (h : IsSemisimpleSubspace ρ ⊤) (i : Inv ρ U) (j : Inv ρ C) (d : Disjoint U C) : ∃ P : End ℂ V, Hom ρ ρ 1 P ∧ (∀ x, P x ∈ U) ∧ (∀ x ∈ U, P x = x) ∧ ∀ x ∈ C, P x = 0 := by
  obtain ⟨D, a, -, b, e⟩ := h _ (i.sup j)
  have k : IsCompl U (C ⊔ D) := ⟨d.disjoint_sup_right_of_disjoint_sup_left b, codisjoint_iff_le_sup.2 (sup_assoc U C D ▸ e)⟩
  have p x (s : x ∈ U) : projection _ _ k x = x := projection_apply_left k ⟨x, s⟩
  have q x (s : x ∈ C ⊔ D) : projection _ _ k x = 0 := projection_apply_right k ⟨x, s⟩
  refine ⟨projection _ _ k, hom_one.2 fun g x => ?_, fun x => projection_apply_mem .., p, fun x s => q x (mem_sup_left s)⟩
  obtain ⟨y, r, z, s, rfl⟩ := mem_sup.1 (k.2.top_le (mem_top (x := x)))
  simp only [map_add, p y r, q z s, p _ (i g y r), q _ (j.sup a g z s), map_zero]

theorem tr_eq (h : ∀ x ∈ U, A x ∈ U) : tr A U = trace ℂ U (A.restrict h) := dite_eq_left h
theorem tr_bot : tr A ⊥ = 0 := by rw [tr_eq (by simp), Subsingleton.elim (A.restrict _) 0, map_zero]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
theorem trace_congr (e : V ≃ₗ[ℂ] V') (h : ∀ x, A' (e x) = e (A x)) : trace ℂ V A = trace ℂ V' A' := by
  rw [← trace_conj' A e]
  congr 1; ext x; simp [LinearEquiv.conj_apply, ← h]
theorem tr_top : tr A ⊤ = trace ℂ V A := (tr_eq (by simp)).trans (trace_congr topEquiv fun _ => rfl)
theorem tr_map {c : ℂ} (f : V →ₗ[ℂ] V') (c0 : c ≠ 0) (H : ∀ x, A' (f x) = c • f (A x)) (h : ∀ x ∈ U, A x ∈ U) : tr A U = tr A (ker f ⊓ U) + c⁻¹ * tr A' (U.map f) := by
  have k x (a : f x = 0) : f (A x) = 0 := by simpa [a, c0] using (H x).symm
  have h₁ : ∀ x ∈ ker f ⊓ U, A x ∈ ker f ⊓ U := fun x a => ⟨k x a.1, h x a.2⟩
  have h₂ : ∀ x ∈ U.map f, A' x ∈ U.map f := by
    rintro _ ⟨x, a, rfl⟩
    exact H x ▸ smul_mem _ _ ⟨_, h x a, rfl⟩
  rw [tr_eq h, tr_eq h₁, tr_eq h₂, ParameterSlopeDecomposition.trace_add (ker (f.submoduleMap U)) (A.restrict h) fun x a => Subtype.ext (k x (congrArg Subtype.val a)), ← smul_eq_mul, ← map_smul]
  congr 1
  · exact trace_congr ((LinearEquiv.ofEq _ _ (by ext x; simp [Subtype.ext_iff])).trans (comapSubtypeEquivOfLe (inf_le_right : ker f ⊓ U ≤ U))) fun _ => rfl
  · refine trace_congr (quotKerEquivOfSurjective _ (f.submoduleMap_surjective U)) fun x => ?_
    obtain ⟨x, rfl⟩ := mkQ_surjective _ x
    exact Subtype.ext ((inv_smul_eq_iff₀ c0).2 (H x))
theorem tr_inj {c : ℂ} (f : V →ₗ[ℂ] V') (c0 : c ≠ 0) (H : ∀ x, A' (f x) = c • f (A x)) (h : ∀ x ∈ U, A x ∈ U) (d : Disjoint (ker f) U) : tr A' (U.map f) = c * tr A U := by
  rw [tr_map f c0 H h, d.eq_bot, tr_bot, zero_add, mul_inv_cancel_left₀ c0]
omit [FiniteDimensional ℂ V'] in
theorem IsSemisimpleSubspace.compl (h : IsSemisimpleSubspace ρ ⊤) (i : Inv ρ U) (j : Inv ρ W) (le : U ≤ W) : ∃ C, Inv ρ C ∧ Disjoint U C ∧ U ⊔ C = W ∧ ∀ g, tr (ρ g) C = tr (ρ g) W - tr (ρ g) U := by
  obtain ⟨C, a, b, d, e⟩ := h.mono j le_top U i
  obtain rfl : U ⊔ C = W := (sup_le le b).antisymm e
  obtain ⟨P, H, p, q, r⟩ := h.proj a i d.symm
  refine ⟨C, a, d, rfl, fun g => ?_⟩
  have e₁ : ker P ⊓ (U ⊔ C) = U := le_antisymm (fun x s => by
    obtain ⟨y, s₁, z, s₂, rfl⟩ := mem_sup.1 s.2
    have : z = 0 := by simpa [r y s₁, q z s₂] using s.1
    simpa [this]) (le_inf r le)
  have e₂ : (U ⊔ C).map P = C := le_antisymm (map_le_iff_le_comap.2 fun x _ => p x) fun x s => ⟨x, b s, q x s⟩
  rw [tr_map P one_ne_zero (H g) (j g), e₁, e₂]; simp

theorem equiv (h : IsSemisimpleSubspace ρ ⊤) (h' : IsSemisimpleSubspace ρ' ⊤) (e : ∀ g, trace ℂ V (ρ g) = trace ℂ V' (ρ' g)) : ∃ f : V ≃ₗ[ℂ] V', Hom ρ ρ' 1 f.toLinearMap := by
  have s (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (h : IsSemisimpleSubspace ρ ⊤) : IsSemisimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule.1 ⟨fun U => by
      obtain ⟨C, a, b⟩ := semisimple_top_iff.1 h U.toSubmodule fun g x a => U.apply_mem_toSubmodule g a
      exact ⟨⟨C, b⟩, disjoint_iff.2 (Subrepresentation.toSubmodule_injective a.1.eq_bot), codisjoint_iff.2 (Subrepresentation.toSubmodule_injective a.2.eq_top)⟩⟩
  have := s V ρ h
  have := s V' ρ' h'
  have : FiniteDimensional ℂ ρ.asModule := ‹FiniteDimensional ℂ V›
  have : FiniteDimensional ℂ ρ'.asModule := ‹FiniteDimensional ℂ V'›
  obtain ⟨f⟩ := Reciprocity.BrauerNesbitt₃.modules (k := ℂ) (A := MonoidAlgebra ℂ G) _ ρ.asModule ρ'.asModule rfl fun a => by
    change trace ℂ V (ρ.asAlgebraHom a) = trace ℂ V' (ρ'.asAlgebraHom a)
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g c => simp [e]
  refine ⟨f.restrictScalars ℂ, hom_one.2 fun g x => ?_⟩
  rw [← ρ.asAlgebraHom_of, ← ρ'.asAlgebraHom_of]
  exact (f.map_smul (MonoidAlgebra.of ℂ G g) x).symm
theorem exists_hom (h : IsSemisimpleSubspace ρ ⊤) (h' : IsSemisimpleSubspace ρ' ⊤) (i : Inv ρ U) (i' : Inv ρ' U') (e : ∀ g, tr (ρ g) U = tr (ρ' g) U') :
    ∃ f : V →ₗ[ℂ] V', Hom ρ ρ' 1 f ∧ (∀ x ∈ U, f x = 0 → x = 0) ∧ U.map f = U' := by
  obtain ⟨f, H⟩ := equiv ((h.mono i le_top).sub i) ((h'.mono i' le_top).sub i') fun g => (tr_eq (i g)).symm.trans ((e g).trans (tr_eq (i' g)))
  obtain ⟨P, HP, p, q, -⟩ := h.proj i .bot disjoint_bot_right
  have k x (a : x ∈ U) : P.codRestrict U p x = ⟨x, a⟩ := Subtype.ext (q x a)
  refine ⟨U'.subtype ∘ₗ f.toLinearMap ∘ₗ P.codRestrict U p, hom_one.2 fun g x => ?_, fun x a b => by simpa [k x a] using b,
    le_antisymm (map_le_iff_le_comap.2 fun x _ => Subtype.prop _) fun y a => ⟨f.symm ⟨y, a⟩, Subtype.prop _, by simp [k]⟩⟩
  exact (congrArg Subtype.val (hom_one.1 H g (P.codRestrict U p x))).trans (congrArg (fun z => (f z).val) (Subtype.ext (hom_one.1 HP g x)))

end GeneralLinearForms.LocalBijection.ClassesLc
