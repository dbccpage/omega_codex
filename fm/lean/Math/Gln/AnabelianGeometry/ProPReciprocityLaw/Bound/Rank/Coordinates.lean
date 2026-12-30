import Mathlib

set_option autoImplicit false

open Module Submodule PadicInt

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Rank

section Groups

variable {A M N : Type*} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N]

theorem exists_equivariant (f : A →+ M) (ψ : A →+ N) (h : ∀ y, f y = 0 → ψ y = 0) :
    ∃ F : M → N, ∀ z y, F (z + f y) = F z + ψ y := by
  have : ∀ z : M, ∃ y, f y = z - (z : M ⧸ f.range).out := fun z =>
    QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (z : M ⧸ f.range)).symm
  choose x hx using this
  refine ⟨fun z => ψ (x z), fun z y => ?_⟩
  rw [← sub_eq_zero, ← map_add, ← map_sub]
  apply h
  rw [map_sub, map_add, hx, hx, QuotientAddGroup.mk_add_of_mem z (show f y ∈ f.range from ⟨y, rfl⟩)]
  abel

def LiftsTranslations (F : M → N) : Prop := ∀ t, ∃ w, ∀ z, F (z + w) = F z + t

theorem LiftsTranslations.prodMap {B : Type*} [AddCommGroup B] {F : M → N}
    (h : LiftsTranslations F) (f : A →+ B) (hf : Function.Surjective f) :
    LiftsTranslations (Prod.map F f) := fun t => by
  obtain ⟨w, hw⟩ := h t.1
  obtain ⟨y, hy⟩ := hf t.2
  exact ⟨(w, y), fun z => Prod.ext (hw z.1) (by simp [hy])⟩

theorem LiftsTranslations.exists_equiv [Finite M] {F : M → N} (h : LiftsTranslations F) :
    ∃ (m : ℕ) (E : M ≃ N × Fin (m + 1)), ∀ z, (E z).1 = F z := by
  choose w hw using h
  have h₀ : ∀ z, F (z - w (F z)) = 0 := fun z => by simpa using hw (F z) (z - w (F z))
  let E : M ≃ N × {z // F z = 0} :=
    { toFun := fun z => (F z, ⟨_, h₀ z⟩)
      invFun := fun x => x.2 + w x.1
      left_inv := fun z => sub_add_cancel _ _
      right_inv := fun x => by simp [hw, x.2.2] }
  obtain ⟨_ | m, ⟨e⟩⟩ := Finite.exists_equiv_fin {z // F z = 0}
  · exact (e (E 0).2).elim0
  · exact ⟨m, E.trans ((Equiv.refl N).prodCongr e), fun _ => rfl⟩

end Groups

variable {l : ℕ} [Fact l.Prime] {R : Type} {ϱ : ℕ}

theorem toZModPow_eq_zero {n : ℕ} {x : ℤ_[l]} : toZModPow n x = 0 ↔ (l : ℤ_[l]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]

theorem exists_basis_mem {S : Set (Fin ϱ → ℤ_[l])} {a : ℕ}
    (h : ∀ v, (l : ℤ_[l]) ^ a • v ∈ span ℤ_[l] S) :
    ∃ B : Basis (Fin ϱ) ℤ_[l] (span ℤ_[l] S), ∀ i, (B i).1 ∈ S := by
  have := Module.finitePresentation_of_finite ℤ_[l] (span ℤ_[l] S)
  obtain ⟨κ, x, B, hB⟩ := Module.exists_basis_of_span_of_flat (R := ℤ_[l])
    (Subtype.val : (Subtype.val ⁻¹' S : Set (span ℤ_[l] S)) → _)
    (by rw [Subtype.range_coe, span_span_coe_preimage])
  have hrank : finrank ℤ_[l] (span ℤ_[l] S) = finrank ℤ_[l] (Fin ϱ → ℤ_[l]) :=
    (Submodule.finrank_le _).antisymm <| LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.lsmul _ _ ((l : ℤ_[l]) ^ a)).codRestrict _ h) fun _ _ e =>
        smul_right_injective _ (pow_ne_zero a prime_p.ne_zero) (congrArg Subtype.val e)
  refine ⟨B.reindex (B.indexEquiv (finBasisOfFinrankEq _ _ (hrank.trans (finrank_fin_fun _)))),
    fun i => ?_⟩
  rw [Basis.reindex_apply, hB]
  exact (x _).2

def MovesAlong {m ν : ℕ} (F : (R → ZMod (l ^ m)) → Fin ϱ → ZMod (l ^ ν)) (u : ℕ) (y : R → ℤ_[l])
    (i : Fin ϱ) : Prop :=
  ∃ α : Fin ϱ → ℤ_[l], ∀ (z : R → ZMod (l ^ m)) (X : ℤ),
    F (fun x => z x + toZModPow m ((l : ℤ_[l]) ^ u * y x) * X) =
      fun x => F z x + toZModPow ν ((Pi.single i 1 : Fin ϱ → ℤ_[l]) x + (l : ℤ_[l]) * α x) * X

theorem exists_coordinates (q : (R → ℤ_[l]) →ₗ[ℤ_[l]] Fin ϱ → ℤ_[l]) (S : Set (R → ℤ_[l]))
    {a ν I : ℕ} (u : ℕ) (hI : ν + a ≤ I) (h : ∀ v, (l : ℤ_[l]) ^ a • v ∈ span ℤ_[l] (q '' S)) :
    ∃ F : (R → ZMod (l ^ (u + I))) → Fin ϱ → ZMod (l ^ ν), LiftsTranslations F ∧
      ∀ i, ∃ b ∈ S, ∀ w ∈ span ℤ_[l] S, MovesAlong F u (b + (l : ℤ_[l]) • w) i := by
  obtain ⟨B, hB⟩ := exists_basis_mem h
  let A := (span ℤ_[l] (q '' S)).comap q
  have hA : span ℤ_[l] S ≤ A := span_le.2 fun y hy => subset_span ⟨y, hy, rfl⟩
  let co : A →ₗ[ℤ_[l]] Fin ϱ → ℤ_[l] := B.equivFun.toLinearMap ∘ₗ q.submoduleComap _
  let f : A →+ R → ZMod (l ^ (u + I)) :=
    .mk' (fun y x => toZModPow (u + I) ((l : ℤ_[l]) ^ u * y.1 x)) fun _ _ =>
      funext fun _ => by simp [mul_add]
  let ψ : A →+ Fin ϱ → ZMod (l ^ ν) :=
    .mk' (fun y x => toZModPow ν (co y x)) fun _ _ => funext fun _ => by simp
  obtain ⟨F, hF⟩ := exists_equivariant f ψ fun y hy => by
    have : ∀ x, (l : ℤ_[l]) ^ (ν + a) ∣ y.1 x := fun x => (pow_dvd_pow _ hI).trans <|
      (mul_dvd_mul_iff_left (pow_ne_zero u prime_p.ne_zero)).1 <|
        pow_add (l : ℤ_[l]) u I ▸ toZModPow_eq_zero.1 (congrFun hy x)
    choose v hv using this
    obtain rfl : y = (l : ℤ_[l]) ^ ν • ⟨(l : ℤ_[l]) ^ a • v, by simpa [A] using h (q v)⟩ :=
      Subtype.ext (funext fun x => by simp [hv, pow_add, mul_assoc])
    exact funext fun x => toZModPow_eq_zero.2 (by rw [map_smul]; exact Dvd.intro _ rfl)
  choose b hb hqb using hB
  let b' (i) : A := ⟨b i, hA (subset_span (hb i))⟩
  have hco : ∀ i, co (b' i) = Pi.single i 1 := fun i =>
    (congrArg B.equivFun (Subtype.ext (hqb i))).trans
      (funext fun x => by rw [Basis.equivFun_self, Pi.single_comm, Pi.single_apply])
  refine ⟨F, fun t => ⟨f (∑ i, ((t i).val : ℤ_[l]) • b' i), fun z => ?_⟩,
    fun i => ⟨b i, hb i, fun w hw => ⟨co ⟨w, hA hw⟩, fun z X => ?_⟩⟩⟩
  · rw [hF, add_right_inj]
    funext x
    change toZModPow ν (co _ x) = _
    simp only [map_sum, map_smul, hco, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp [-ZMod.natCast_val, apply_ite, ZMod.natCast_zmod_val]
  · have := hF z (X • (b' i + (l : ℤ_[l]) • ⟨w, hA hw⟩))
    rw [map_zsmul, map_zsmul, zsmul_eq_mul', zsmul_eq_mul'] at this
    refine this.trans (funext fun x => ?_)
    change _ + toZModPow ν (co _ x) * _ = _
    rw [map_add co, map_smul, hco]
    rfl

end MainClauses.AnabelianReciprocity.ProP.Bound.Rank
