import Mathlib
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.MC.ParallelDensity.CommutatorSpan₂
open Matrix Submodule Polynomial
variable {K G ι : Type} [Field K] [Group G] [Fintype ι] [DecidableEq ι] {ρ : G →* Matrix ι ι K}

theorem stable_span {s : Set G} {U : Submodule K (ι → K)} (h : ∀ g ∈ s, ∀ u ∈ U, ρ g *ᵥ u ∈ U) {y} (m : y ∈ Algebra.adjoin K (ρ '' s)) : ∀ u ∈ U, y *ᵥ u ∈ U := by
  induction m using Algebra.adjoin_induction with
  | mem _ m => obtain ⟨g, m, rfl⟩ := m; exact h g m
  | algebraMap r => intro u m; simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using U.smul_mem r m
  | add _ _ _ _ a b => intro u m; rw [add_mulVec]; exact add_mem (a u m) (b u m)
  | mul _ _ _ _ a b => intro u m; rw [← mulVec_mulVec]; exact a _ (b u m)

theorem vecMulVec_mulVec_eq_smul (e f u : ι → K) : vecMulVec e f *ᵥ u = (f ⬝ᵥ u) • e := by simp [vecMulVec_mulVec]

theorem eq_top {s : Set G} (big : Algebra.adjoin K (ρ '' s) = ⊤) {U : Submodule K (ι → K)} (h : ∀ g ∈ s, ∀ u ∈ U, ρ g *ᵥ u ∈ U) {u} (m : u ∈ U) (ne : u ≠ 0) (v) : v ∈ U := by
  obtain ⟨i, (ne : u i ≠ 0)⟩ := Function.ne_iff.1 ne
  simpa [vecMulVec_mulVec_eq_smul, ne] using stable_span h (y := vecMulVec v (Pi.single i (u i)⁻¹)) (big.ge trivial) u m

variable (big : Algebra.adjoin K (ρ '' Set.range (· ^ (Fintype.card ι).factorial)) = ⊤)
include big

theorem of_rank_one (N : Subgroup G) [hN : N.Normal] {a b : ι} (one : single a b 1 ∈ Algebra.adjoin K (ρ '' N)) : Algebra.adjoin K (ρ '' N) = ⊤ := by
  have inv (g) (u : ι → K) : ρ g *ᵥ ρ g⁻¹ *ᵥ u = u := by simp [← map_mul]
  have cj (g) {y} (m : y ∈ Algebra.adjoin K (ρ '' N)) : ρ g⁻¹ * y * ρ g ∈ Algebra.adjoin K (ρ '' N) := by
    induction m using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨h, m, rfl⟩ := m; exact Algebra.subset_adjoin ⟨_, hN.conj_mem' h m g, by simp⟩
    | algebraMap r => rw [← Algebra.commutes, mul_assoc, ← map_mul]; simp
    | add _ _ _ _ a b => rw [mul_add, add_mul]; exact add_mem a b
    | mul x y _ _ a b => convert mul_mem a b using 1; simp [mul_assoc, ← mul_assoc (ρ g), ← map_mul]
  let e (g : G) : ι → K := ρ g⁻¹ *ᵥ Pi.single a 1
  have e0 (g) : e g ≠ 0 := fun z => by have := inv g (Pi.single a 1); rw [show ρ g⁻¹ *ᵥ _ = _ from z] at this; simpa using congrFun this a
  have rk (g) : vecMulVec (e g) (ρ g b) ∈ Algebra.adjoin K (ρ '' N) := by
    convert cj g one using 1; ext; simp [e, vecMulVec_apply, mul_apply, single_apply, ite_and]
  have sep {u : ι → K} (ne : u ≠ 0) : ∃ g, ρ g b ⬝ᵥ u ≠ 0 := by
    by_contra! z
    have k (u) : u ∈ (⨅ g, LinearMap.ker (LinearMap.proj b ∘ₗ (ρ g).mulVecLin)) ↔ ∀ g, (ρ g *ᵥ u) b = 0 := mem_iInf _
    simpa using (k _).1 (eq_top big (fun h _ u m => (k _).2 fun g => by simpa using (k u).1 m (g * h)) ((k u).2 z) ne (Pi.single b 1)) 1
  let St (U : Submodule K (ι → K)) : Prop := (∃ u ∈ U, u ≠ 0) ∧ ∀ g ∈ N, ∀ u ∈ U, ρ g *ᵥ u ∈ U
  have has {U u g} (s : St U) (m : u ∈ U) (ne : ρ g b ⬝ᵥ u ≠ 0) : e g ∈ U := (U.smul_mem_iff ne).1 (vecMulVec_mulVec_eq_smul (e g) _ u ▸ stable_span s.2 (rk g) u m)
  let M := {U // Minimal St U}
  choose u um u0 using fun U : M => U.2.1.1
  choose g ne using fun U => sep (u0 U)
  have same (U V : M) (n : ρ (g U) b ⬝ᵥ u V ≠ 0) : V = U :=
    have s : St (U.1 ⊓ V.1) := ⟨⟨_, ⟨has U.2.1 (um U) (ne U), has V.2.1 (um V) n⟩, e0 _⟩, fun g m u k => ⟨U.2.1.2 g m u k.1, V.2.1.2 g m u k.2⟩⟩
    Subtype.ext ((V.2.eq_of_le s inf_le_right).symm.trans (U.2.eq_of_le s inf_le_left))
  have li : LinearIndependent K u := linearIndependent_iff'.2 fun s c z U m => by
    have := congrArg (ρ (g U) b ⬝ᵥ ·) z
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero] at this
    rw [Finset.sum_eq_single_of_mem U m fun V _ n => by rw [not_not.1 (mt (same U V) n), smul_zero]] at this
    exact (smul_eq_zero.1 this).resolve_right (ne U)
  have := li.finite
  let := Fintype.ofFinite M
  let mv (g : G) (U : Submodule K (ι → K)) := U.comap (ρ g⁻¹).mulVecLin
  have mm (g U u) : u ∈ mv g U ↔ ρ g⁻¹ *ᵥ u ∈ U := .rfl
  have st (g) {U} (s : St U) : St (mv g U) := by
    obtain ⟨⟨u, m, ne⟩, s⟩ := s
    refine ⟨⟨ρ g⁻¹⁻¹ *ᵥ u, by rwa [mm, inv], fun z => ne (by rw [← inv g⁻¹ u, z, mulVec_zero])⟩, fun h k u m => ?_⟩
    simpa [mm, ← map_mul] using s _ (hN.conj_mem' h k g) _ ((mm ..).1 m)
  let _ : MulAction G M := {
    smul g U := ⟨mv g U.1, st g U.2.1, fun V s le u m => by
      simpa [mm, ← map_mul] using U.2.2 (st g⁻¹ s) (fun u m => by simpa [mm, ← map_mul] using le ((mm ..).1 m)) ((mm ..).1 m)⟩
    one_smul U := Subtype.ext (show mv 1 U.1 = _ by ext; simp [mm])
    mul_smul g h U := Subtype.ext (show mv _ U.1 = mv g (mv h U.1) by ext; simp [mm]) }
  have irr {V} (s : St V) (v) : v ∈ V := by
    obtain ⟨U, le, m⟩ := exists_minimal_le_of_wellFoundedLT St V s
    refine le (eq_top big ?_ (um ⟨U, m⟩) (u0 _) v)
    rintro _ ⟨h, rfl⟩ u k
    have : MulAction.toPermHom G M (h⁻¹ ^ (Fintype.card ι).factorial) = 1 := by
      rw [map_pow]
      exact orderOf_dvd_iff_pow_eq_one.1 (orderOf_dvd_card.trans (by rw [Fintype.card_perm]; exact Nat.factorial_dvd_factorial (by simpa using li.fintype_card_le_finrank)))
    have : mv _ U = U := congrArg (fun f : Equiv.Perm M => (f ⟨U, m⟩).1) this
    simpa only [mm, inv_pow, inv_inv] using this.ge k
  have all (g v) : vecMulVec v (ρ g b) ∈ Algebra.adjoin K (ρ '' N) :=
    irr (V := (Algebra.adjoin K (ρ '' N)).toSubmodule.comap ((vecMulVecBilin K K).flip (ρ g b))) ⟨⟨_, rk g, e0 g⟩, fun h k u m => by
      have := mul_mem (Algebra.subset_adjoin (R := K) (Set.mem_image_of_mem ρ k)) (show vecMulVec u (ρ g b) ∈ Algebra.adjoin K (ρ '' N) from m)
      rwa [mul_vecMulVec] at this⟩ v
  have row (v) (y : Matrix ι ι K) : vecMulVec v (y b) ∈ Algebra.adjoin K (ρ '' N) := by
    have m : y ∈ (Algebra.adjoin K (MonoidHom.mrange ρ : Set _)).toSubmodule := Algebra.adjoin_mono (Set.image_subset_range ..) (big.ge trivial)
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
    exact (span_le (p := (Algebra.adjoin K (ρ '' N)).toSubmodule.comap (vecMulVecBilin K K v ∘ₗ (LinearMap.proj b : Matrix ι ι K →ₗ[K] ι → K)))).2 (by rintro _ ⟨g, rfl⟩; exact all g v) m
  refine top_unique fun y _ => ?_
  convert sum_mem fun i (_ : i ∈ Finset.univ) => row (Pi.single i 1) (of fun _ => y i)
  ext; simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

omit big in
theorem single_mem {U : Submodule K (Matrix ι ι K)} {c y : ι → ι → K} (h : ∀ k : ℕ, (of fun i j => c i j ^ k * y i j) ∈ U) {a b} (ne : y a b ≠ 0)
    (once : ∀ i j, y i j ≠ 0 → c i j = c a b → a = i ∧ b = j) : single a b 1 ∈ U := by
  have pol (P : K[X]) : (of fun i j => P.eval (c i j) * y i j) ∈ U := by
    induction P using Polynomial.induction_on' with
    | add _ _ a b => convert add_mem a b using 1; ext; simp [add_mul]
    | monomial k r => convert U.smul_mem r (h k) using 1; ext; simp [mul_assoc]
  convert pol (Lagrange.interpolate (Finset.univ.image c.uncurry) id fun r => if r = c a b then (y a b)⁻¹ else 0) using 1
  ext i j
  erw [of_apply (f := fun i j => _ * y i j), Lagrange.eval_interpolate_at_node (v := id) (i := c i j) _ (Set.injOn_id _) (Finset.mem_image.2 ⟨(i, j), by simp⟩)]
  have := once i j
  rw [single_apply]; grind

omit big in
theorem adjoin_eq (N : Subgroup G) : (Algebra.adjoin K (ρ '' N)).toSubmodule = span K (ρ '' N) :=
  (Algebra.adjoin_eq_span ..).trans (congrArg (fun s : Submonoid (Matrix ι ι K) => span K (s : Set (Matrix ι ι K))) (N.toSubmonoid.map ρ).closure_eq)

variable (L N : Subgroup G) [L.Normal] [N.Normal] (comm : ∀ g ∈ L, ∀ h ∈ L, g * h * g⁻¹ * h⁻¹ ∈ N) {g : G} (mem : g ∈ L) {c : ι → K} (inj : c.Injective) (c0 : ∀ i, c i ≠ 0)
  {a b : ι} (once : ∀ i j, c i / c j = c a / c b → a = i ∧ b = j)
include comm mem inj c0 once

theorem of_diagonal (dg : ρ g = diagonal c) : span K (ρ '' N) = ⊤ := by
  have top := of_rank_one big L <| single_mem (U := (Algebra.adjoin K (ρ '' L)).toSubmodule) (c := fun i _ => c i) (y := fun i j => if i = j then 1 else 0) (a := a) (b := a)
    (fun k => Algebra.subset_adjoin ⟨_, pow_mem mem k, by ext; simp [dg, diagonal_pow, diagonal_apply]⟩) (by simp) fun i j n e => by have := inj e; grind
  obtain ⟨h, m, ne⟩ : ∃ h ∈ L, ρ h a b ≠ 0 := by
    by_contra! z
    exact one_ne_zero ((span_le (p := LinearMap.ker (entryLinearMap K K a b))).2 (Set.image_subset_iff.2 z) ((adjoin_eq L).le (top.ge (x := of fun _ _ => 1) trivial)))
  have hi : ρ h⁻¹ * ρ h = 1 := by simp [← map_mul]
  have cj (k : ℕ) (y : Matrix ι ι K) : (of fun i j => (c i / c j) ^ k * y i j) = ρ (g ^ k) * y * ρ (g ^ k)⁻¹ := by
    have : (of fun i j => (c i / c j) ^ k * y i j) * ρ (g ^ k) = ρ (g ^ k) * y := by
      ext i j; have := c0 j; simp [dg, diagonal_pow, div_pow]; field_simp
    rw [← this, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have one : single a b 1 * ρ h⁻¹ ∈ span K (ρ '' N) := single_mem (U := (span K (ρ '' N)).comap (LinearMap.mulRight K (ρ h⁻¹))) (c := fun i j => c i / c j) (y := ρ h)
    (fun k => subset_span ⟨_, comm _ (pow_mem mem k) h m, by rw [cj]; simp only [map_mul]; rfl⟩) ne fun i j _ => once i j
  obtain ⟨d, nd⟩ : ∃ d, ρ h⁻¹ b d ≠ 0 := by by_contra! z; simpa [mul_apply, z] using congr($hi b b)
  have := single_mem (U := span K (ρ '' N)) (c := fun i j => c i / c j) (y := (single a b 1 * ρ h⁻¹ : Matrix ι ι K)) (a := a) (b := d)
    (fun k => by
      rw [cj]
      exact (span_le (p := (span K (ρ '' N)).comap (LinearMap.mulRight K (ρ (g ^ k)⁻¹) ∘ₗ LinearMap.mulLeft K (ρ (g ^ k))))).2
        (Set.image_subset_iff.2 fun u m => subset_span ⟨_, Subgroup.Normal.conj_mem ‹_› u m (g ^ k), by simp only [map_mul]; rfl⟩) one)
    (by simpa using nd) fun i j n e => by
      obtain rfl : i = a := by_contra fun k => n (by simp [k])
      exact ⟨rfl, inj (by have := c0 i; have := c0 j; have := c0 d; grind)⟩
  rw [← adjoin_eq, of_rank_one big N ((adjoin_eq N).ge this)]; rfl

theorem of_roots (root : ∀ i, (ρ g).charpoly.IsRoot (c i)) : span K (ρ '' N) = ⊤ := by
  have : Nonempty ι := ⟨a⟩
  choose v hv using fun i => ((Module.End.hasEigenvalue_iff_isRoot_charpoly (toLin' (ρ g)) (c i)).2 (by simpa using root i)).exists_hasEigenvector
  obtain ⟨B, rfl⟩ : ∃ B : Module.Basis ι K (ι → K), ⇑B = v :=
    ⟨basisOfLinearIndependentOfCardEqFinrank (Module.End.eigenvectors_linearIndependent' _ c inj v hv) (by simp), by simp⟩
  let e : Matrix ι ι K ≃ₐ[K] Matrix ι ι K := toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv B)
  have im (s) : e.toMonoidHom.comp ρ '' s = e.toAlgHom '' (ρ '' s) := Set.image_comp e ρ s
  have := of_diagonal (ρ := e.toMonoidHom.comp ρ) (by rw [im, Algebra.adjoin_image, big, Algebra.map_top]; exact (AlgHom.range_eq_top _).2 e.surjective) L N comm mem inj c0 once (by
    ext i j
    refine (LinearMap.toMatrixAlgEquiv_apply B (toLin' (ρ g)) i j).trans ?_
    rw [(hv j).apply_eq_smul]; by_cases k : i = j <;> simp [k])
  rw [im] at this
  exact (Submodule.map_eq_top_iff (e := e.toLinearEquiv)).1 ((map_span ..).trans this)

end ArtinAllFields.EF.MC.ParallelDensity.CommutatorSpan₂
