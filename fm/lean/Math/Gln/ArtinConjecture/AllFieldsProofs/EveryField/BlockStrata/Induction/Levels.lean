import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.RestrictedSystems
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem isCompactOpenSubgroupAt_lvl (T : Set (Pl K)) {m : ℕ} (hm : m ≠ 0) : IsCompactOpenSubgroupAt T (lvl (M := M) T m) := by
  have : NeZero m := ⟨hm⟩
  have hJ (g : GA K M) : part T g ∈ lvl (M := M) T m ↔ part T g ∈ cong m K M :=
    ⟨fun ⟨_, h, e⟩ => e ▸ Lc.part_mem_cong _ h, fun h => ⟨_, h, by simp [part_part]⟩⟩
  refine ⟨Lc.isCompact_cong.image (Lc.continuous_part _), ?_, by rintro _ ⟨g, -, rfl⟩; simp [part_part]⟩
  convert (Lc.isOpen_cong (p := m) (K := K) (N := M)).preimage (Lc.continuous_part T) using 1
  exact Set.ext hJ

theorem lvl_normal (T : Set (Pl K)) {m : ℕ} (hm : m ≠ 0) :
    ((lvl (M := M) T m).subgroupOf (lvl T 1)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, ey⟩ := Subgroup.mem_subgroupOf.1 hn
  obtain ⟨_, ⟨x, _, rfl⟩, ex⟩ := g.2
  refine Subgroup.mem_subgroupOf.2 ⟨_, ⟨x * y * x⁻¹, (MonoidHom.normal_ker _).conj_mem y hy x, rfl⟩, ?_⟩
  simp only [map_mul, map_inv, ey, ex, Subgroup.coe_mul, Subgroup.coe_inv]

section generic
variable {R Γ I A A' : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']

theorem KillsBy.of_inverse {Φ : Sys R Γ I A} {Ψ : Sys R Γ I A'} (v : Φ.Valid) (w : Ψ.Valid) {f : A → A'} {g : A' → A}
    (hf : Φ.IsMap Ψ id id f) (hg : Ψ.IsMap Φ id id g) (fg : ∀ b, f (g b) = b)
    {q q' : Γ → Γ} {π : I → I} {σ : A → A} {τ : A' → A'} (hσ : Φ.IsMap Φ q π σ) (hτ : Ψ.IsMap Ψ q' π τ)
    (eq : ∀ a, f (σ a) = τ (f a)) {c : R} {e : ℕ} (h : KillsBy Φ (Φ.map Φ π σ) c e) :
    KillsBy Ψ (Ψ.map Ψ π τ) c e := by
  set G := Φ.map Ψ id f
  set H := Ψ.map Φ id g
  have GH : ∀ x, G (H x) = x := LinearMap.congr_fun (Sys.hom_ext (f := G ∘ₗ H) (g := LinearMap.id) fun s hs a ha => by
    have m : g a ∈ Φ.sub s := by simpa using hg.sub s hs a ha
    simp only [G, H, LinearMap.comp_apply, hg.map_of ha, List.map_id, hf.map_of m, fg, LinearMap.id_apply])
  have comm : G ∘ₗ Φ.map Φ π σ = Ψ.map Ψ π τ ∘ₗ G := Sys.hom_ext fun s hs a ha => by
    have m : f a ∈ Ψ.sub s := by simpa using hf.sub s hs a ha
    simp only [G, LinearMap.comp_apply, hσ.map_of ha, hf.map_of (hσ.sub s hs a ha), hf.map_of ha, List.map_id,
      hτ.map_of m, eq]
  intro x hx
  obtain ⟨y, hy⟩ := h (H x) (by rw [(hg.isHom w v).comm, hx, map_zero])
  refine ⟨G y, ?_⟩
  rw [(hf.isHom v w).comm, hy]
  have key : ∀ (j : ℕ) z, G (((Φ.map Φ π σ - c • LinearMap.id : Module.End R Φ.Ch) ^ j) z)
      = ((Ψ.map Ψ π τ - c • LinearMap.id : Module.End R Ψ.Ch) ^ j) (G z) := by
    intro j
    induction j with
    | zero => intro z; rfl
    | succ j ih =>
      intro z
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      congr 1
      have k := LinearMap.congr_fun comm z
      simp only [LinearMap.comp_apply] at k
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, k]
  exact (key e (H x)).trans (congrArg _ (GH x))

end generic

theorem isMap_psi {R : Type} [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (B : Blk N M K) (S : Set (Pl K))
    (δ : Fin N → (Af K)ˣ →* Rˣ) (A₁ A : Set (Pos K)) (k : ℕ) {V V' : Rep.{0} R (GA K M)} (φ : V ⟶ V') :
    (Psi X (blockCoefficients X S δ B V) A₁ A k).IsMap (Psi X (blockCoefficients X S δ B V') A₁ A k) id id (φ.hom ∘ ·) where
  act _ _ := rfl
  lin _ _ := ⟨fun _ _ _ _ => funext fun _ => map_add φ.hom _ _, fun _ _ _ => funext fun _ => map_smul φ.hom _ _⟩
  eqv _ _ _ _ _ := rfl
  sub s _ a m := by
    simp only [List.map_id]
    change a ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change (φ.hom ∘ a) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V'))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m ⊢
      obtain ⟨⟨a₁, b, c, C, hC, e⟩, z⟩ := m
      exact ⟨⟨fun x => (indMap _ φ ⟨_, a₁ x⟩).2, fun u h x => congrArg φ.hom (b u h x),
        c.mono fun _ h x => congrArg φ.hom (h x), C, hC, fun x h => by simp [e x h]⟩,
        mem_vanish.2 fun y hy => by simp [mem_vanish.1 z y hy]⟩
    · rw [if_neg sh, Submodule.mem_bot] at m ⊢
      subst m
      exact funext fun _ => map_zero φ.hom
  null s _ a _ m := by
    simp only [List.map_id]
    change a ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V)) at m
    change (φ.hom ∘ a) ∈ (if Shares s (EndAndLeviPositions.stp N K k) then _ else _ : Submodule R (GA K N → V'))
    by_cases sh : Shares s (EndAndLeviPositions.stp N K k)
    · rw [if_pos sh] at m ⊢
      exact mem_vanish.2 fun y hy => by simp [mem_vanish.1 m y hy]
    · rw [if_neg sh, Submodule.mem_bot] at m ⊢
      subst m
      exact funext fun _ => map_zero φ.hom

theorem unipotentOnCycles_of_iso {R : Type} [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {B : Blk N M K} {S : Set (Pl K)}
    {δ : Fin N → (Af K)ˣ →* Rˣ} {A₁ A : Set (Pos K)} {I₀ : Pos K} {k : ℕ} {u : Kˣ} {n e : ℕ}
    {z : par (EndAndLeviPositions.stp N K k)} {V V' : Rep.{0} R (GA K M)} (f : V ≅ V')
    (h : UnipotentOnCycles X B S δ A₁ A I₀ k u n e z V) : UnipotentOnCycles X B S δ A₁ A I₀ k u n e z V' := by
  have v (W : Rep.{0} R (GA K M)) : (flatB X (blockCoefficients X S δ B W) A₁ A k).Valid := StratumShapiroLemma.valid_flat
  have nr := rad_normal (EndAndLeviPositions.stp N K k)
  exact KillsBy.of_inverse (valid_restrictToSubgroup (v V) _) (valid_restrictToSubgroup (v V') _) (isMap_psi X B S δ A₁ A k f.hom)
    (isMap_psi X B S δ A₁ A k f.inv) (fun b => funext fun x => by change f.hom.hom (f.inv.hom (b x)) = b x; simp)
    (conj_isMap (v V) _ nr z) (conj_isMap (v V') _ nr z) (fun _ => rfl) h

end ArtinAllFieldsProofs.StrataBlockAnnihilation
