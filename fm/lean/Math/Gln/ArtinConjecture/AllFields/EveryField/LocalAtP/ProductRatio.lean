import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct

section
variable {κ R R' M M' I : Type} [Field κ] [AddCommGroup R] [Module κ R] [AddCommGroup R'] [Module κ R'] [AddCommGroup M] [Module κ M]
  [AddCommGroup M'] [Module κ M']

def coordT (l : R →ₗ[κ] κ) : R ⊗[κ] M →ₗ[κ] M := (TensorProduct.lid κ M).toLinearMap ∘ₗ l.rTensor M
@[simp] theorem coordT_tmul (l : R →ₗ[κ] κ) (r) (m : M) : coordT l (r ⊗ₜ m) = l r • m := rfl

theorem coordT_rTensor (l : R' →ₗ[κ] κ) (f : R →ₗ[κ] R') (x : R ⊗[κ] M) : coordT l (f.rTensor M x) = coordT (l ∘ₗ f) x := by
  induction x <;> simp [*]

theorem coordT_lTensor (l : R →ₗ[κ] κ) (f : M →ₗ[κ] M') (x : R ⊗[κ] M) : coordT l (f.lTensor R x) = f (coordT l x) := by
  induction x <;> simp [*]

variable [Module.Finite κ R] [Module.Finite κ R']

theorem sum_coordT (x : R ⊗[κ] M) : ∑ j, Module.finBasis κ R j ⊗ₜ coordT ((Module.finBasis κ R).coord j) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp only [coordT_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, Module.Basis.coord_apply, Module.Basis.sum_repr]
  | add x y a b => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, a, b]

theorem coordT_ext {x y : R ⊗[κ] M} (h : ∀ l, coordT l x = coordT l y) : x = y := by
  rw [← sum_coordT x]; simp only [h, sum_coordT]

def pack (g : I → R ⊗[κ] M) : R ⊗[κ] (I → M) := ∑ j, Module.finBasis κ R j ⊗ₜ fun i => coordT ((Module.finBasis κ R).coord j) (g i)

@[simp] theorem coordT_pack (l) (g : I → R ⊗[κ] M) : coordT l (pack g) = fun i => coordT l (g i) := by
  ext i
  conv_rhs => rw [← sum_coordT (g i)]
  simp [pack]

theorem pack_map (f : R →ₗ[κ] R') {g : I → R ⊗[κ] M} {g' : I → _} (h : ∀ i, g' i = f.rTensor M (g i)) : pack g' = f.rTensor _ (pack g) :=
  coordT_ext fun l => by simp [coordT_rTensor, h]

theorem pack_sub (g g' : I → R ⊗[κ] M) : pack (fun i => g i - g' i) = pack g - pack g' := coordT_ext fun l => by ext; simp

theorem pack_mem (𝓡 : Submodule κ (I → M)) (g : I → R ⊗[κ] M) :
    (∀ l, (fun i => coordT l (g i)) ∈ 𝓡) ↔ ∀ ℓ ∈ 𝓡.dualAnnihilator, LinearMap.lTensor R ℓ (pack g) = 0 := by
  refine ⟨fun h ℓ m => coordT_ext fun l => ?_, fun h l => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun ℓ m => ?_⟩
  · simpa [coordT_lTensor] using (Submodule.mem_dualAnnihilator _).1 m _ (h l)
  · simpa [coordT_lTensor] using congrArg (coordT l) (h ℓ m)
end

variable {V : ℕ → Ideal (𝔹 O D)} {m k b : ℕ} {E : Scal O} {α : E.Λ}

namespace Line
variable {κ : Kind O D} (τ : Line κ S) {I : Type} (χ : I → τ.T.LevelClassGroup →* Oˣ) (G : I → Fun O D)

def piRatio : Ratio O D where
  q := τ.q
  W E := .of E.κ (I → E.W)
  G b _ _ x α := pack fun i => G i _ b _ _ x α
  Γ x α := pack fun i => τ.Γ (χ i) x.sol.mat α

variable {τ χ G}
theorem pi_reg {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (h : ∀ i, (τ.toRatio (χ i) (G i)).Reg V S m b z α) : (τ.piRatio χ G).Reg V S m b z α :=
  ⟨fun f x a c => pack_map (M := E.W) _ fun i => (h i).G f x a c, fun f x y a c d e => pack_map (M := E.W) _ fun i => (h i).Γ f x y a c d e⟩

theorem pi_agree {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (h : ∀ i, (τ.toRatio (χ i) (G i)).Agree V S m b z α) : (τ.piRatio χ G).Agree V S m b z α :=
  fun x a c => congrArg (pack (M := E.W)) (funext fun i => h i x a c)

theorem rootInFirstSummand_piRatio {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ} (h : ∀ i, (τ.toRatio (χ i) (G i)).RootInFirstSummand V S m b z α) : (τ.piRatio χ G).RootInFirstSummand V S m b z α where
  reg := pi_reg fun i => (h i).reg
  reg₁ := pi_reg fun i => (h i).reg₁
  reg₂ := pi_reg fun i => (h i).reg₂
  ord x a c := congrArg (pack (M := E.W)) (funext fun i => (h i).ord x a c)
  face₁ x a c d := congrArg (pack (M := E.W)) (funext fun i => (h i).face₁ x a c d)
  face₂ x a c d e := congrArg (pack (M := E.W)) (funext fun i => (h i).face₂ x a c d e)
  face x a c d := congrArg (pack (M := E.W)) (funext fun i => (h i).face x a c d)
  swap x a c d := congrArg (pack (M := E.W)) (funext fun i => (h i).swap x a c d)
end Line

theorem Ratio.Sound.lower {ρ : Ratio O D} {B : Bases O A} (h : ρ.Sound V S m b B n) (le : k ≤ m) (v : V m ≤ V k) : ρ.Sound V S k b B n := by
  have c {n b} : onC V S m n b ≤ onC V S k n b := sup_le_sup_left (Ideal.map_mono v) _
  have t : turnPairClosureIdeal V S m n b ≤ turnPairClosureIdeal V S k n b := Ideal.span_mono fun r ⟨e, h⟩ => ⟨e, SetLike.le_def.1 (sup_le_sup (α := Ideal (PlainUniversalRing O D Unit (n + n + 1))) (Ideal.map_mono c) (Ideal.map_mono c)) h⟩
  refine ⟨h.main, fun {E} z α l f e r => ?_⟩
  obtain ⟨a, cl⟩ := h.tie z α l f e r
  have reg {n b} {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (h : ρ.Reg V S m b z α) : ρ.Reg V S k b z α := ⟨fun f x a l => h.G f x a (c.trans l), h.Γ⟩
  exact ⟨⟨reg a.reg, reg a.reg₁, reg a.reg₂, a.ord, fun x e l => a.face₁ x e (c.trans l), fun x e l => a.face₂ x e (c.trans l), a.face,
    fun x e i l => a.swap x e i (t.trans l)⟩, fun b' hb j l => cl b' hb j (l.trans le)⟩

end ArtinAllFields.EF.LocalAtP
