import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.AugmentationDecomposition
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition
namespace PadicSections.G.CommutatorQuotient
variable {O : Type} [CommRing O] {Γ Q T : Type} [Group Γ] [Group Q] [Ring T] [Algebra O T]
theorem cls_kill {M : Type} [AddCommGroup M] [Module O M] (h : Q → M) (hh : ∀ s x, h (s * x * s⁻¹) = h x) :
    ∃ L : MonoidAlgebra O Q →ₗ[O] M, (∀ x c, L (MonoidAlgebra.single x c) = c • h x) ∧ ∀ z ∈ CommutatorSubmodule O (MonoidAlgebra O Q), L z = 0 := by
  let L : MonoidAlgebra O Q →ₗ[O] M :=
    { toFun := fun u => Finsupp.linearCombination O h u.coeff
      map_add' := fun a b => by simp
      map_smul' := fun a b => by simp }
  have hL : ∀ x c, L (MonoidAlgebra.single x c) = c • h x := fun x c => by simp [L]
  refine ⟨L, hL, ?_⟩
  have : CommutatorSubmodule O (MonoidAlgebra O Q) ≤ LinearMap.ker L := by
    rw [CommutatorSubmodule, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
    | single x c =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a a' ha ha' => rw [add_mul, mul_add, map_add, map_add, ha, ha']
      | single y d =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, hL, hL, mul_comm c d, ← hh x (y * x)]
        congr 2; group
  exact fun z hz => this hz
theorem cls (m : Γ →* Tˣ) (q : Γ →* Q) (hq : q.range.Normal) (F : Fin 2 → Q)
    (hgen : ∀ H : Subgroup Q, q.range ≤ H → (∀ i, F i ∈ H) → H = ⊤) (φ : Fin 2 → Γ →* Γ) (hφ : ∀ i g, q (φ i g) = F i * q g * (F i)⁻¹)
    (f : Fin 2 → T →ₐ[O] T) (hf : ∀ i g, f i (m g) = m (φ i g)) (a : O) (hk : ∀ g, q g = 1 → ∃ y, (m g : T) - 1 = a • y)
    (d : MonoidAlgebra O Γ) (z : MonoidAlgebra O Q) (H : MonoidAlgebra.mapDomainAlgHom O O q d - a • z ∈ CommutatorSubmodule O (MonoidAlgebra O Q)) :
    ∃ t₀ t₁ w : T, monoidAlgebraLiftUnits O m d - ((f 0 t₀ - t₀) + (f 1 t₁ - t₁)) - a • w ∈ CommutatorSubmodule O T := by
  let S : Submodule O T :=
    { carrier := {y | ∃ t₀ t₁ w : T, y - ((f 0 t₀ - t₀) + (f 1 t₁ - t₁)) - a • w ∈ CommutatorSubmodule O T}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      add_mem' := by
        rintro y y' ⟨t, s, w, h⟩ ⟨t', s', w', h'⟩
        refine ⟨t + t', s + s', w + w', ?_⟩
        convert add_mem h h' using 1
        simp only [map_add, smul_add]; abel
      smul_mem' := by
        rintro c y ⟨t, s, w, h⟩
        refine ⟨c • t, c • s, c • w, ?_⟩
        convert Submodule.smul_mem _ c h using 1
        simp only [map_smul, smul_add, smul_sub, smul_comm a c] }
  have S1 : ∀ y ∈ CommutatorSubmodule O T, y ∈ S := fun y hy => ⟨0, 0, 0, by simpa using hy⟩
  have S2 : ∀ w, a • w ∈ S := fun w => ⟨0, 0, w, by simp⟩
  have S3 : ∀ i t, f i t - t ∈ S := by
    rw [Fin.forall_fin_two]
    exact ⟨fun t => ⟨t, 0, 0, by simp⟩, fun t => ⟨0, t, 0, by simp⟩⟩
  let h : Q → T ⧸ S := fun x => if hx : ∃ g, q g = x then S.mkQ (m hx.choose) else 0
  have h1 : ∀ g, h (q g) = S.mkQ (m g) := by
    intro g
    have hx : ∃ g', q g' = q g := ⟨g, rfl⟩
    simp only [h, dif_pos hx]
    obtain ⟨y, hy⟩ := hk (hx.choose * g⁻¹) (by rw [map_mul, hx.choose_spec]; simp)
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    convert S2 (y * m g) using 1
    rw [← smul_mul_assoc, ← hy]; simp [sub_mul]
  let K : Subgroup Q :=
    { carrier := {s | ∀ x, h (s * x * s⁻¹) = h x}
      one_mem' := fun x => by simp
      mul_mem' := fun {s t} hs ht x => by rw [← ht x, ← hs (t * x * t⁻¹)]; congr 1; group
      inv_mem' := fun {s} hs x => by rw [← hs (s⁻¹ * x * s⁻¹⁻¹)]; congr 1; group }
  have h2 : ∀ s, (∀ g, h (s * q g * s⁻¹) = h (q g)) → s ∈ K := by
    intro s hs x
    by_cases hx : ∃ g, q g = x
    · obtain ⟨g, rfl⟩ := hx; exact hs g
    · have hx' : ¬∃ g, q g = s * x * s⁻¹ := fun h' => hx (by
        have := hq.conj_mem' _ (show s * x * s⁻¹ ∈ q.range from h') s
        simpa [mul_assoc] using this)
      simp only [h, dif_neg hx, dif_neg hx']
  have hK : K = ⊤ := by
    apply hgen
    · rintro _ ⟨s, rfl⟩
      refine h2 _ fun g => ?_
      rw [← map_inv, ← map_mul, ← map_mul, h1, h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact S1 _ (Submodule.subset_span ⟨m (s * g), m s⁻¹, by simp⟩)
    · intro i
      refine h2 _ fun g => ?_
      rw [← hφ, h1, h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hf]
      exact S3 _ _
  obtain ⟨L, L1, L2⟩ := cls_kill (O := O) h fun s => show s ∈ K by rw [hK]; trivial
  have e1 : ∀ d, L (MonoidAlgebra.mapDomainAlgHom O O q d) = S.mkQ (monoidAlgebraLiftUnits O m d) := by
    intro d
    induction d using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g c => simp [L1, h1]
  have e2 := L2 _ H
  obtain ⟨w, hw⟩ := S.mkQ_surjective (L z)
  rw [map_sub, e1, map_smul, ← hw, ← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e2
  have := add_mem e2 (S2 w)
  rw [sub_add_cancel] at this
  exact this
end PadicSections.G.CommutatorQuotient
