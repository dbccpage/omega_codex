import Gln.AlgebraicGeometry.Flattening.Saturation

open MvPolynomial

universe u

namespace FlatteningTheory

namespace Val

theorem key {R X Y : Type u} [CommRing R] [IsDomain R] [ValuationRing R] [AddCommGroup X]
    [Module R X] [AddCommGroup Y] [Module R Y] (π : X →ₗ[R] X) (hπ : ∀ x, π (π x) = π x)
    (hfg : (LinearMap.range π).FG) (θ : X →ₗ[R] Y)
    (hY : ∀ c : R, c ≠ 0 → ∀ y : Y, c • y = 0 → y = 0) (M : Submodule R X)
    (hM : ∀ v ∈ M, π v ∈ M) (hθ : ∀ v ∈ M, θ v = 0)
    (h : ∀ x, π x = x → θ x = 0 →
      ∃ v ∈ M, x - v ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R X))
    (x : X) (h1 : π x = x) (h2 : θ x = 0) : x ∈ M := by
  have : Module.Finite R (LinearMap.range (θ ∘ₗ π)) := by
    rw [Module.Finite.iff_fg, LinearMap.range_comp]; exact hfg.map _
  have : Module.Flat R (LinearMap.range (θ ∘ₗ π)) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro y ⟨c, hc⟩
    exact Subtype.ext (hY c (nonZeroDivisors.ne_zero c.2) _ (congrArg Subtype.val hc))
  have : Module.Free R (LinearMap.range (θ ∘ₗ π)) := Module.free_of_flat_of_isLocalRing
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (θ ∘ₗ π).rangeRestrict LinearMap.id
    (LinearMap.surjective_rangeRestrict _)
  let q : X →ₗ[R] X := π ∘ₗ (LinearMap.id - s ∘ₗ (θ ∘ₗ π).rangeRestrict)
  have hq : ∀ v, q v = π (v - s ((θ ∘ₗ π).rangeRestrict v)) := fun _ => rfl
  have hq0 : ∀ v, θ (π v) = 0 → q v = π v := by
    intro v hv
    have : (θ ∘ₗ π).rangeRestrict v = 0 := Subtype.ext hv
    rw [hq, this, map_zero, sub_zero]
  have hq1 : ∀ v, θ (q v) = 0 := by
    intro v
    have : θ (π (s ((θ ∘ₗ π).rangeRestrict v))) = θ (π v) :=
      congrArg Subtype.val (LinearMap.congr_fun hs ((θ ∘ₗ π).rangeRestrict v))
    rw [hq, map_sub, map_sub, this, sub_self]
  have hq2 : q ∘ₗ π = q := by
    ext v
    have : (θ ∘ₗ π).rangeRestrict (π v) = (θ ∘ₗ π).rangeRestrict v :=
      Subtype.ext (congrArg θ (hπ v))
    rw [LinearMap.comp_apply, hq, hq, this, map_sub, map_sub, hπ]
  have hle : LinearMap.range q ≤ M := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal R)
      (by rw [← hq2, LinearMap.range_comp]; exact hfg.map _)
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    rintro _ ⟨y, rfl⟩
    have a : π (q y) = q y := hπ _
    obtain ⟨v, hv, hm⟩ := h _ a (hq1 y)
    have b : q y = π v + q (q y - v) := by
      rw [map_sub, hq0 (q y) (by rw [a, hq1]), a, hq0 v (hθ _ (hM v hv))]; abel
    rw [b]
    refine Submodule.add_mem_sup (hM v hv) ?_
    rw [← Submodule.map_top, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hm
  exact hle ⟨x, by rw [hq0 x (by rw [h1, h2]), h1]⟩

theorem homog {n : ℕ} {R : Type u} [CommRing R] (p : MvPolynomial (Fin n) R) :
    ∃ e, ∀ d ≥ e, ∃ h : MvPolynomial (Fin (n + 1)) R, h.IsHomogeneous d ∧
      aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) R) h = p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0, fun d _ => ⟨C a * X 0 ^ d, (isHomogeneous_X_pow _ _).C_mul a, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨e, he⟩ := hp
    obtain ⟨f, hf⟩ := hq
    refine ⟨max e f, fun d hd => ?_⟩
    obtain ⟨a, ha, rfl⟩ := he d (le_of_max_le_left hd)
    obtain ⟨b, hb, rfl⟩ := hf d (le_of_max_le_right hd)
    exact ⟨a + b, ha.add hb, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨e, he⟩ := hp
    refine ⟨e + 1, fun d hd => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
    obtain ⟨a, ha, rfl⟩ := he d (by omega)
    exact ⟨a * X i.succ, ha.mul (isHomogeneous_X _ _), by simp⟩

theorem comp_mem {n r : ℕ} {R : Type u} [CommRing R] (T : Set (Fr n r R))
    (hT : ∀ h ∈ T, ∃ e, ∀ i, (h i).IsHomogeneous e) (d : ℕ) (v : Fr n r R)
    (hv : v ∈ (Submodule.span _ T : Sub n r R)) (g : MvPolynomial (Fin n) R) :
    (homogeneousComponent d).compLeft (Fin r) (g • v) ∈ (Submodule.span _ T : Sub n r R) := by
  induction hv using Submodule.span_induction generalizing g with
  | mem h hh =>
    obtain ⟨e, he⟩ := hT h hh
    induction g using MvPolynomial.induction_on' with
    | monomial β c =>
      have : (homogeneousComponent d).compLeft (Fin r) (monomial β c • h) =
          if d = β.degree + e then monomial β c • h else 0 := by
        funext i
        have := homogeneousComponent_of_mem (m := d)
          ((isHomogeneous_monomial c (rfl : β.degree = _)).mul (he i))
        split_ifs at this ⊢ <;> exact this
      rw [this]
      split_ifs
      exacts [Submodule.smul_mem _ _ (Submodule.subset_span hh), zero_mem _]
    | add p q hp hq => rw [add_smul, map_add]; exact add_mem hp hq
  | zero => rw [smul_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add, map_add]; exact add_mem (hx g) (hy g)
  | smul a x _ hx => rw [smul_smul]; exact hx _

theorem lift {n r : ℕ} {R k : Type u} [CommRing R] [CommRing k] (ρ : R →+* k)
    (hρ : Function.Surjective ρ) (T : Set (Fr n r R)) (z : Fr n r k)
    (hz : z ∈ (Submodule.span _ (fmap ρ '' T) : Sub n r k)) :
    ∃ v ∈ (Submodule.span _ T : Sub n r R), fmap ρ v = z := by
  induction hz using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨v, hv, rfl⟩ := hh
    exact ⟨v, Submodule.subset_span hv, rfl⟩
  | zero => exact ⟨0, zero_mem _, fmap_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, fmap_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := MvPolynomial.map_surjective ρ hρ a
    exact ⟨c • b, Submodule.smul_mem _ _ hb, fmap_smul _ _ _⟩

theorem fin {n r : ℕ} {R k : Type u} [CommRing R] [Field k] (ρ : R →+* k)
    (hρ : Function.Surjective ρ) (H : Set (Fr n r R)) :
    ∃ T : Finset (Fr n r R), (T : Set _) ⊆ H ∧ ∀ x ∈ H,
      ∃ v ∈ (Submodule.span _ (T : Set _) : Sub n r R),
        x - v ∈ RingHom.ker ρ • (⊤ : Submodule R (Fr n r R)) := by
  classical
  obtain ⟨s, hs, hsp⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Submodule.span _ (fmap ρ '' H) : Sub n r k))
  obtain ⟨T, hT, rfl⟩ := Finset.subset_set_image_iff.1 hs
  refine ⟨T, hT, fun x hx => ?_⟩
  rw [Finset.coe_image] at hsp
  obtain ⟨v, hv, hvx⟩ := lift ρ hρ T (fmap ρ x)
    (by rw [← hsp]; exact Submodule.subset_span ⟨x, hx, rfl⟩)
  refine ⟨v, hv, ?_⟩
  have := (fmap_eq_zero_iff ρ (x - v)).1 (by rw [fmap_sub, hvx, sub_self])
  rw [coefIn_iff] at this
  rw [← Submodule.restrictScalars_top R (MvPolynomial (Fin n) R), ← Ideal.smul_restrictScalars]
  exact this

theorem fix {n r : ℕ} {R : Type u} [CommRing R] (d : ℕ) (x : Fr n r R)
    (hx : ∀ i, (x i).IsHomogeneous d) : (homogeneousComponent d).compLeft (Fin r) x = x :=
  funext fun i => (homogeneousComponent_of_mem (hx i)).trans (if_pos rfl)

theorem range_fg (n r : ℕ) (R : Type u) [CommRing R] (d : ℕ) :
    (LinearMap.range ((homogeneousComponent d).compLeft (Fin r) : Fr n r R →ₗ[R] Fr n r R)).FG := by
  have : LinearMap.range ((homogeneousComponent d).compLeft (Fin r) : Fr n r R →ₗ[R] Fr n r R) =
      Submodule.pi Set.univ fun _ : Fin r => homogeneousSubmodule (Fin n) R d := by
    refine le_antisymm ?_ fun x hx => ⟨x, fix d x fun i => hx i trivial⟩
    rintro _ ⟨x, rfl⟩ i -
    exact homogeneousComponent_isHomogeneous d (x i)
  rw [this]
  exact Submodule.fg_pi fun _ => homogeneousSubmodule_fg _ _ _

theorem map_span {n m r : ℕ} {R : Type u} [CommRing R]
    (φ : MvPolynomial (Fin m) R →ₐ[R] MvPolynomial (Fin n) R) (T : Set (Fr m r R)) (v : Fr m r R)
    (hv : v ∈ (Submodule.span _ T : Sub m r R)) : φ.toLinearMap.compLeft (Fin r) v ∈
      (Submodule.span _ (φ.toLinearMap.compLeft (Fin r) '' T) : Sub n r R) := by
  induction hv using Submodule.span_induction with
  | mem h hh => exact Submodule.subset_span ⟨h, hh, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : φ.toLinearMap.compLeft (Fin r) (a • x) = φ a • φ.toLinearMap.compLeft (Fin r) x :=
      funext fun i => map_mul φ a (x i)
    rw [this]; exact Submodule.smul_mem _ _ hx

end Val

theorem rowVal : RowVal.{u} := by
  intro n r R _ _ _ L hL
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R, ∀ p, ∃ e,
      ∀ d ≥ e, ∃ h, h.IsHomogeneous d ∧ φ h = p := ⟨_, Val.homog⟩
  have hmap := Val.map_span (r := r) φ
  have hΦ : ∀ (h : Fr (n + 1) r R) i, φ.toLinearMap.compLeft (Fin r) h i = φ (h i) :=
    fun _ _ => rfl
  generalize φ.toLinearMap.compLeft (Fin r) = Φ at hmap hΦ
  obtain ⟨T, hT, hT'⟩ := Val.fin (IsLocalRing.residue R) IsLocalRing.residue_surjective
    {h : Fr (n + 1) r R | (∃ d, ∀ i, (h i).IsHomogeneous d) ∧ Φ h ∈ L}
  rw [IsLocalRing.ker_residue] at hT'
  have hle : (Submodule.span _ (Φ '' T) : Sub n r R) ≤ L := by
    rw [Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    exact (hT hh).2
  refine Submodule.fg_def.2 ⟨Φ '' T, T.finite_toSet.image _, le_antisymm hle fun w hw => ?_⟩
  choose e he using fun i => hφ (w i)
  choose h hh hw' using fun i => he i (Finset.univ.sup e) (Finset.le_sup (Finset.mem_univ i))
  obtain rfl : Φ h = w := funext fun i => (hΦ h i).trans (hw' i)
  generalize Finset.univ.sup e = d at hh
  have h0 : ∀ x, ((L.restrictScalars R).mkQ ∘ₗ Φ) x = 0 ↔ Φ x ∈ L := fun x =>
    Submodule.Quotient.mk_eq_zero _
  have hc := fun v hv => Val.comp_mem _ (fun h hh => (hT hh).1) d v hv 1
  specialize hmap T
  generalize (Submodule.span _ (T : Set (Fr (n + 1) r R)) : Sub (n + 1) r R) = M at hmap hc hT'
  have key := Val.key ((homogeneousComponent d).compLeft (Fin r))
    (fun x => Val.fix d _ fun i => homogeneousComponent_isHomogeneous d (x i))
    (Val.range_fg (n + 1) r R d) ((L.restrictScalars R).mkQ ∘ₗ Φ) ?_ (M.restrictScalars R) ?_
    (fun v hv => (h0 v).2 (hle (hmap v hv))) ?_ h (Val.fix d h hh) ((h0 h).2 hw)
  · exact hmap h key
  · intro c hc y hy
    obtain ⟨y, rfl⟩ := (L.restrictScalars R).mkQ_surjective y
    rw [← map_smul] at hy
    exact (Submodule.Quotient.mk_eq_zero _).2 (hL c hc y ((Submodule.Quotient.mk_eq_zero _).1 hy))
  · intro v hv
    have := hc v hv
    rwa [one_smul] at this
  · intro x h1 h2
    refine hT' x ⟨⟨d, fun i => ?_⟩, (h0 x).1 h2⟩
    rw [← h1]
    exact homogeneousComponent_isHomogeneous d (x i)

end FlatteningTheory
