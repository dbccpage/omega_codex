import Mathlib
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cross

variable {k : Type} [Field k]

def ray {V : ModuleCat.{0} k} (v : V) : ModuleCat.of k k ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton k V v)

variable (F : ModuleCat.{0} k ⥤ ModuleCat.{0} k) [F.Additive] [F.Linear k]

def assemble (V : ModuleCat.{0} k) : F.obj (.of k k) →ₗ[k] V →ₗ[k] F.obj V :=
  LinearMap.mk₂ k (fun e v => F.map (ray v) e) (by simp) (by simp)
    (fun e v w => by rw [show ray (v + w) = ray v + ray w by ext; simp [ray], F.map_add]; rfl)
    fun c e v => by rw [show ray (c • v) = c • ray v by ext; simp [ray], F.map_smul]; rfl

lemma map_assemble {V W : ModuleCat.{0} k} (f : V ⟶ W) (e v) : F.map f (assemble F V e v) = assemble F W e (f v) := by
  change _ = F.map (ray (f v)) e
  rw [show ray (f v) = ray v ≫ f by ext; simp [ray], F.map_comp]; rfl

lemma assemble_self (e) (c : k) : assemble F (.of k k) e c = c • e := by
  change F.map (ray (V := .of k k) c) e = _
  rw [show ray (V := .of k k) c = c • 𝟙 _ by ext; simp [ray], F.map_smul, F.map_id]; rfl

theorem iso_sum {a : ℕ} (b : Module.Basis (Fin a) k (F.obj (.of k k)))
    (hF : ∀ (V : ModuleCat.{0} k) (J : Type) (l : Filter J) (π : J → (V ⟶ V)), (∀ v, ∀ᶠ j in l, π j v = v) →
      ∀ x, ∀ᶠ j in l, F.map (π j) x = x) : Nonempty (F ≅ ∐ fun _ : Fin a => 𝟭 (ModuleCat.{0} k)) := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ∀ V : ModuleCat.{0} k, (Fin a → V) →ₗ[k] F.obj V, ∀ V v, Φ V v = ∑ j, assemble F V (b j) (v j) :=
    ⟨fun V => ∑ j, assemble F V (b j) ∘ₗ LinearMap.proj j, by simp⟩
  have nat {V W : ModuleCat.{0} k} (f : V ⟶ W) (v) : F.map f (Φ V v) = Φ W fun j => f (v j) := by
    simp only [hΦ, map_sum, map_assemble]
  have bij (V) : Function.Bijective (Φ V) := by
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun v h => funext fun j => (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_
      have := (nat (V := V) (W := .of k k) (ModuleCat.ofHom l) v).symm
      rw [h, map_zero, hΦ] at this
      exact Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => l (v j))
        ((Finset.sum_congr rfl fun j _ => (assemble_self F _ _).symm).trans this) j
    · intro x
      let B := Module.Basis.ofVectorSpace k V
      let c (i) : V ⟶ .of k k := ModuleCat.ofHom (B.coord i)
      obtain ⟨s, hs⟩ := (hF V _ Filter.atTop (fun s : Finset _ => ∑ i ∈ s, c i ≫ ray (B i)) (fun v => by
        filter_upwards [Filter.eventually_ge_atTop (B.repr v).support] with s hs
        conv_rhs => rw [← B.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)]
        simp [c, ray]) x).exists
      change x ∈ LinearMap.range (Φ V)
      have h (e v) : assemble F V e v ∈ LinearMap.range (Φ V) := by
        refine ⟨fun j => b.repr e j • v, ?_⟩
        conv_rhs => rw [← b.sum_repr e]
        simp only [hΦ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [← hs]
      simp only [F.map_sum, F.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply]
      exact sum_mem fun i _ => h _ _
  obtain ⟨P, hP⟩ : ∃ P : ∀ V : ModuleCat.{0} k, Fin a → (F.obj V ⟶ V), ∀ V j v, P V j (Φ V v) = v j :=
    ⟨fun V j => ModuleCat.ofHom (LinearMap.proj j ∘ₗ (LinearEquiv.ofBijective _ (bij V)).symm.toLinearMap), by simp⟩
  let ι (j : Fin a) : 𝟭 _ ⟶ F :=
    { app V := ModuleCat.ofHom (assemble F V (b j))
      naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun v => (map_assemble F f _ v).symm) }
  let π (j : Fin a) : F ⟶ 𝟭 _ :=
    { app V := P V j
      naturality V W f := ModuleCat.hom_ext <| LinearMap.ext fun x => by
        obtain ⟨v, rfl⟩ := (bij V).2 x
        change P W j (F.map f _) = f (P V j _)
        rw [nat, hP, hP] }
  have h1 : ∑ j, π j ≫ ι j = 𝟙 F := by
    ext V x
    obtain ⟨v, rfl⟩ := (bij V).2 x
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Finset.sum_congr rfl fun j _ => congrArg (assemble F V (b j)) (hP V j v)).trans (hΦ V v).symm
  have h2 (i j) : ι i ≫ π j = if j = i then 𝟙 _ else 0 := by
    have h (V : ModuleCat.{0} k) (v : V) : P V j (assemble F V (b i) v) = if j = i then v else 0 := by
      rw [← hP V j fun j => if j = i then v else 0, hΦ, Finset.sum_eq_single i] <;> simp +contextual
    split_ifs at h ⊢ <;> ext V v <;> exact h V v
  refine ⟨∑ j, π j ≫ Sigma.ι (fun _ : Fin a => 𝟭 (ModuleCat.{0} k)) j, Sigma.desc ι, ?_, Sigma.hom_ext _ _ fun i => ?_⟩
  · simpa [Preadditive.sum_comp] using h1
  · simp [Preadditive.comp_sum, reassoc_of% h2, ite_comp]

end ArtinAllFields.GammaSpaceModel.Cross
