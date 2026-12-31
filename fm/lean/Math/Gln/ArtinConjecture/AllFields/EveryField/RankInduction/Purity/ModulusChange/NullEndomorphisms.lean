import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
open CategoryTheory
open ArtinAllFields.OperatorCalculus (RankAt)
variable {A : Type} [CommRing A] (u : A) (Y : ArtinAllFields.OperatorCalculus.Cx A) (j : ℤ)

def hp : Submodule A (Y.X j ⟶ Y.X j) where
  carrier := {F | ∃ a b, a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b = F}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by simp only [Preadditive.add_comp, Preadditive.comp_add]; abel⟩
  smul_mem' := by rintro r _ ⟨a, b, rfl⟩; exact ⟨r • a, r • b, by simp⟩

def torsionNullEndomorphisms : Submodule A (End Y) where
  carrier := {f | ∀ j, ∃ c : ℕ, u ^ c • f.f j ∈ hp Y j}
  zero_mem' j := ⟨0, (hp Y j).smul_mem _ (hp Y j).zero_mem⟩
  add_mem' {f g} a b j := by
    obtain ⟨c, a⟩ := a j; obtain ⟨d, b⟩ := b j
    refine ⟨c + d, Set.mem_of_eq_of_mem ?_ (add_mem ((hp Y j).smul_mem (u ^ d) a) ((hp Y j).smul_mem (u ^ c) b))⟩
    show _ • (f.f j + g.f j) = _
    module
  smul_mem' r f a j := (a j).imp fun _ h => Set.mem_of_eq_of_mem (smul_comm _ r (f.f j)) ((hp Y j).smul_mem r h)

variable {u Y j} {F G : Y.X j ⟶ Y.X j} {r : ℤ → ℕ}

theorem hp_comp : F ∈ hp Y j → G ∈ hp Y j → F ≫ G ∈ hp Y j := by
  rintro ⟨a, b, e⟩ ⟨c, d, rfl⟩; exact ⟨F ≫ c, b ≫ Y.d _ _ ≫ d, by simp [← e]⟩

theorem hp_map (f : Y ⟶ Y) : F ∈ hp Y j → f.f j ≫ F ∈ hp Y j ∧ F ≫ f.f j ∈ hp Y j := by
  rintro ⟨a, b, rfl⟩; exact ⟨⟨f.f _ ≫ a, f.f _ ≫ b, by simp⟩, a ≫ f.f _, b ≫ f.f _, by simp⟩

theorem null_mul_mem {f : End Y} (h : f ∈ torsionNullEndomorphisms u Y) (g : End Y) : f * g ∈ torsionNullEndomorphisms u Y ∧ g * f ∈ torsionNullEndomorphisms u Y :=
  ⟨fun j => (h j).imp fun _ m => Set.mem_of_eq_of_mem (Linear.comp_smul ..).symm (hp_map g m).1,
    fun j => (h j).imp fun _ m => Set.mem_of_eq_of_mem (Linear.smul_comp ..).symm (hp_map g m).2⟩

theorem sub_mem_nul_of_homotopy {f g : End Y} (h : Homotopy f g) : f - g ∈ torsionNullEndomorphisms u Y := fun j => ⟨0, h.hom _ _, h.hom _ _, by
  show _ = _ • (f.f j - g.f j)
  rw [h.comm j, dNext_eq _ (show (ComplexShape.up ℤ).Rel j (j + 1) from rfl), prevD_eq _ (show (ComplexShape.up ℤ).Rel (j - 1) j from sub_add_cancel _ _)]
  module⟩

theorem exists_mat (h : Sh.Betti u Y r) (j) : ∃ ψ : (Y.X j ⟶ Y.X j) →ₗ[A] Module.End A (Fin (r j) → A), ∀ f : Y ⟶ Y, ψ (f.f j) ∈ (hp Y j).map ψ → ∃ c : ℕ, u ^ c • f.f j ∈ hp Y j := by
  obtain ⟨k, v, un, a, b, s, t, m⟩ := h j
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero, sub_sub] at m
  have hH : a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b ∈ hp Y j := ⟨_, _, rfl⟩
  generalize a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b = H at m hH
  refine ⟨ModuleCat.homLinearEquiv.toLinearMap ∘ₗ Linear.leftComp A _ t ∘ₗ Linear.rightComp A _ s, fun f ⟨G, hG, e⟩ => ⟨k + k, ?_⟩⟩
  have z : (s ≫ t) ≫ (f.f j - G) ≫ s ≫ t = 0 := by
    have : t ≫ G ≫ s = t ≫ f.f j ≫ s := ModuleCat.hom_ext e
    simp [reassoc_of% this]
  have l : H ≫ (f.f j - G) ∈ hp Y j := by rw [Preadditive.comp_sub]; exact sub_mem (hp_map f hH).2 (hp_comp hH hG)
  have r : (f.f j - G) ≫ H ∈ hp Y j := by rw [Preadditive.sub_comp]; exact sub_mem (hp_map f hH).1 (hp_comp hG hH)
  rw [← sub_add_cancel (f.f j) G, smul_add]
  refine add_mem ((Submodule.smul_mem_iff_of_isUnit _ (show IsUnit (v * v) from un.mul un)).1 ?_) (Submodule.smul_mem _ _ hG)
  generalize f.f j - G = F at z l r
  refine Set.mem_of_eq_of_mem ?_ (sub_mem ((hp Y j).smul_mem (v * u ^ k) (add_mem l r)) (hp_comp hH r))
  simp only [← m, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at z
  linear_combination (norm := module) z

theorem mem_null_of_rankAt_zero [IsNoetherianRing A] [IsLocalRing A] (h : Sh.Betti u Y r) {f : Y ⟶ Y}
    (z : ∀ j, ∃ c : ℕ, ∀ e : ℕ, RankAt (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A ^ (e + 1))) (u ^ c • f) j 0) : f ∈ torsionNullEndomorphisms u Y := fun j => by
  obtain ⟨c, z⟩ := z j
  obtain ⟨ψ, k⟩ := exists_mat h j
  refine (k (u ^ c • f) ?_).elim fun d m => ⟨d + c, by rwa [pow_add, mul_smul]⟩
  generalize u ^ c • f = g at z
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot A, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top, Submodule.mem_iInf]
  intro e
  obtain ⟨v, un, a, b, s, t, m⟩ := z e
  replace un : IsUnit v := (isLocalHom_of_le_jacobson_bot _ ((Ideal.pow_le_self e.succ_ne_zero).trans (IsLocalRing.maximalIdeal_le_jacobson _))).1 _ un
  rw [show s = 0 from ModuleCat.hom_ext (Subsingleton.elim _ _), Limits.zero_comp, sub_zero, sub_sub, Ideal.mk_ker] at m
  replace m := Submodule.smul_top_le_comap_smul_top _ (((hp Y j).map ψ).mkQ ∘ₗ ψ) m
  rw [Submodule.mem_comap, map_sub, map_smul, show (((hp Y j).map ψ).mkQ ∘ₗ ψ) (a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b) = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 ⟨_, ⟨a, b, rfl⟩, rfl⟩, sub_zero, Submodule.smul_mem_iff_of_isUnit _ un] at m
  exact Submodule.smul_mono_left (Ideal.pow_le_pow_right e.le_succ) m

theorem noeth_of_ker {R M : Type} {E : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup M] [Module A M] [IsNoetherian A M] {x : R →+* A} [RingHomSurjective x]
    (L : E →ₛₗ[x] M) {K : Submodule R E} (le : LinearMap.ker L ≤ K) : IsNoetherian R (E ⧸ K) := by
  have : IsNoetherian R (E ⧸ LinearMap.ker L) := isNoetherian_iff'.2
    (Submodule.map_strictMono_of_injective (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ L le_rfl le_rfl))).wellFoundedGT
  exact isNoetherian_iff'.2 (Submodule.comap_strictMono_of_surjective (Submodule.factor_surjective le)).wellFoundedGT

theorem noeth_quot [IsNoetherianRing A] {R ι : Type} {E : Type*} [Finite ι] [CommRing R] [AddCommGroup E] [Module R E] {x : R →+* A} (su : Function.Surjective x) {Y : ι → ArtinAllFields.OperatorCalculus.Cx A}
    (h : ∀ i, Sh.Perf u (Y i)) (ρ : ∀ i, E →ₛₗ[x] End (Y i)) {K : Submodule R E} (le : ∀ a, (∀ i, ρ i a ∈ torsionNullEndomorphisms u (Y i)) → a ∈ K) : IsNoetherian R (E ⧸ K) := by
  choose r h using h
  choose ψ k using fun i => exists_mat (h i)
  have : RingHomSurjective x := ⟨su⟩
  refine noeth_of_ker (x := x) (M := ∀ i : Σ i, (r i).support, Module.End A (Fin (r i.1 i.2) → A)) ⟨⟨fun a i => ψ i.1 i.2 ((ρ i.1 a).f _),
    fun a b => funext fun i => by rw [map_add]; exact map_add (ψ _ _) _ _⟩, fun c a => funext fun i => by dsimp only; rw [map_smulₛₗ]; exact map_smul (ψ _ _) _ _⟩
    fun a z => le a fun i j => k i j _ (Set.mem_of_eq_of_mem ?_ (Submodule.zero_mem _))
  by_cases e : r i j = 0
  · exact LinearMap.ext fun _ => funext fun n => (n.cast e).elim0
  · exact congrFun (LinearMap.mem_ker.1 z) ⟨i, j, Finsupp.mem_support_iff.2 e⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ModulusChange
