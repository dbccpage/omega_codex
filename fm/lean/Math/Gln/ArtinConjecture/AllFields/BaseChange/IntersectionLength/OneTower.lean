import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Rank
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Congruence
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing CutAux
open MvPolynomial (aeval)
variable {p : ℕ} [Fact p.Prime] {W κ Γ Γ₀ Γ₁ Γₙ : Type} [CommRing W] [IsCoef p W] [Field κ] [CharP κ p] [Infinite κ]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀]
  [CommGroup Γ₁] [TopologicalSpace Γ₁] [IsFiniteZpModule p Γ₁] [CommGroup Γₙ] [TopologicalSpace Γₙ] [IsFiniteZpModule p Γₙ] {π : W →+* κ}

namespace One
theorem ker_red (hπ : Function.Surjective π) : RingHom.ker (mapCoeff Γ π) = Ideal.span {(p : Iwasawa W Γ)} := by
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _), ker_eq_maximalIdeal π hπ, IsCoef.maximalIdeal_eq, Ideal.map_span]; simp

theorem red_mem (hπ : Function.Surjective π) {I : Ideal (Iwasawa W Γ)} {a} :
    mapCoeff Γ π a ∈ I.map (mapCoeff Γ π) ↔ a ∈ I ⊔ Ideal.span {(p : Iwasawa W Γ)} := by
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ (mapCoeff_surjective hπ), ker_red hπ]

theorem red_max (hπ : Function.Surjective π) : (maximalIdeal _).map (mapCoeff Γ π) = maximalIdeal _ :=
  map_maximalIdeal_of_surjective _ (mapCoeff_surjective hπ)

theorem embed_of_red (hπ : Function.Surjective π) {I : Ideal (Iwasawa W Γ)} {A : Set Γ}
    (h : maximalIdeal _ ≤ I.map (mapCoeff Γ π) ⊔ augIdeal κ A) : maximalIdeal _ ≤ I ⊔ (maximalIdeal W).map (algebraMap W _) ⊔ augIdeal W A := by
  intro a ha
  rw [← red_max hπ, ← map_augIdeal π, ← Ideal.map_sup] at h
  rw [sup_right_comm, IsCoef.maximalIdeal_eq (O := W), Ideal.map_span]
  simpa using (red_mem hπ).1 (h (Ideal.mem_map_of_mem _ ha))

theorem red_aeval {σ : Type} (t : σ → Γ) (f : MvPolynomial σ W) :
    mapCoeff Γ π (aeval (fun i => of W (t i)) f) = aeval (fun i => of κ (t i)) (f.map π) := by
  induction f using MvPolynomial.induction_on <;> simp_all

theorem mem_max {a : Iwasawa W Γ} : a ∈ maximalIdeal _ ↔ aug W Γ a ∈ maximalIdeal W := (isUnit_iff a).not

theorem aug_aeval {σ : Type} (t : σ → Γ) (f : MvPolynomial σ W) : aug W Γ (aeval (fun i => of W (t i)) f) = MvPolynomial.eval 1 f := by
  induction f using MvPolynomial.induction_on <;> simp_all

theorem push_pow (ν : Γₙ →ₜ* Γ) {M : ℕ} {a} (h : a ∈ maximalIdeal _ ^ M) : push W ν a ∈ maximalIdeal _ ^ M :=
  Ideal.le_comap_pow (push W ν) M (Ideal.pow_right_mono (fun a ha => by rwa [Ideal.mem_comap, mem_max, aug_push, ← mem_max]) M h)

theorem of_mem_max (g : Γ) : of W g - 1 ∈ maximalIdeal _ := by rw [mem_max]; simp

include p in
theorem exists_push_sub (ι : Γ →ₜ* Γ₁) (ν : Γₙ →ₜ* Γ₁) {Λ : Set Γ₁} (h : ∀ g, ∃ a, ∃ b ∈ Λ, ι g = ν a * b) (f : Iwasawa W Γ) :
    ∃ f', push W ι f - push W ν f' ∈ augIdeal W Λ := by
  let d : Γ × Γₙ →ₜ* Γ₁ := ι.coprod ν⁻¹
  let Z := (Subgroup.closure Λ).topologicalClosure.comap d.toMonoidHom
  have : IsFiniteZpModule p Z := .subgroup Z ((Subgroup.isClosed_topologicalClosure _).preimage d.continuous)
  let j : Z →ₜ* Γ × Γₙ := ⟨Z.subtype, continuous_subtype_val⟩
  obtain ⟨z, rfl⟩ := push_surjective (A := W) (φ := (ContinuousMonoidHom.fst _ _).comp j) (fun g => by
    obtain ⟨a, b, hb, e⟩ := h g
    refine ⟨⟨(g, a), Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ?_)⟩, rfl⟩
    change ι g * (ν a)⁻¹ ∈ Λ
    simpa [e] using hb) f
  refine ⟨push W ((ContinuousMonoidHom.snd _ _).comp j) z, ?_⟩
  rw [push_push, push_push]
  refine (Pt.univ W Γ₁).pull_sub_mem (fun a => Ideal.Quotient.eq.1 ((of_div_mem _ _ _).1 ?_)) z
  rw [← augIdeal_topologicalClosure, div_eq_mul_inv]
  exact of_sub_one_mem_augIdeal a.2

theorem sum_mul_tors [Fintype (CommGroup.torsion Γ)] {I : Ideal (Iwasawa W Γ)} {a} (h : a ∈ I ⊔ tors W Γ) :
    a * ∑ t : CommGroup.torsion Γ, of W (t : Γ) ∈ I := by
  refine Submodule.mem_colon_singleton.1 ((sup_le (fun a ha => Submodule.mem_colon_singleton.2 (I.mul_mem_right _ ha))
    (augIdeal_le.2 fun g hg => Submodule.mem_colon_singleton.2 ?_) : _ ≤ (I.colon {∑ t : CommGroup.torsion Γ, of W (t : Γ)} : Ideal _)) h)
  have : of W g * ∑ t : CommGroup.torsion Γ, of W (t : Γ) = ∑ t : CommGroup.torsion Γ, of W (t : Γ) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft ⟨g, hg⟩) _ _ fun _ => by simp
  simp [sub_mul, this]
end One
open One

set_option maxHeartbeats 500000 in
theorem TraceCongr.exists_cut (hπ : Function.Surjective π) {k D n R : ℕ} {ν₀ : Γₙ →ₜ* Γ₀} {ν₁ : Γₙ →ₜ* Γ₁} {g : Γₙ →ₜ* Γₙ}
    {I₀ : Ideal (Iwasawa W Γ₀)} {I₁ Iₙ} (H : TraceCongr k D ν₀ ν₁ g I₀ I₁ Iₙ) (hg : ∀ x, (⇑g)^[p ^ n] x = x) (h₀ : I₀ ≤ maximalIdeal _)
    (top : ∀ k ≤ n, ∃ R, Cuts (Iₙ.map (mapCoeff _ π) ⊔ augIdeal κ (Set.range fun x => (⇑g)^[p ^ k] x / x)) (p ^ k * D) R)
    (cut : Cuts (I₀.map (mapCoeff _ π)) D R) (emb : ∀ f, ∃ f', f - push W ν₀ f' ∈ I₀) :
    ∃ e : Fin D → Iwasawa W Γ₀, (∀ j, e j ∈ maximalIdeal _) ∧
      Order.coheight (I₀ ⊔ Ideal.span (Set.range e) ⊔ Ideal.span {(p : Iwasawa W Γ₀)}) ≤ R ∧
      ∀ h, push W ν₁ h ∈ I₁ → (p : W) ^ k ∣ Algebra.trace W _ (Ideal.Quotient.mk (I₀ ⊔ Ideal.span (Set.range e)) (push W ν₀ h)) := by
  obtain ⟨s, t, ht, H⟩ := H
  rw [cuts_map_iff _ (mapCoeff_surjective hπ), ker_red hπ, cuts_iff] at cut
  obtain ⟨c, hc, hR⟩ := cut
  choose a ha using fun j => emb (c j)
  have ham j : a j ∈ maximalIdeal _ := by
    rw [mem_max, ← aug_push ν₀, ← mem_max]; exact (Submodule.sub_mem_iff_right _ (hc j)).1 (h₀ (ha j))
  obtain ⟨f₀, hf₀, prim⟩ := exists_equivariant_params g hg ht top (fun j => mapCoeff _ π (a j)) (R + 1)
  have near j (f : MvPolynomial (Fin s) W) (e : f.map π = f₀ j) :
      aeval (fun i => of W (t i)) f - a j ∈ maximalIdeal _ ^ (R + 1) ⊔ Ideal.span {(p : Iwasawa W Γₙ)} := by
    rw [← red_mem hπ, Ideal.map_pow, red_max hπ, map_sub, red_aeval, e]; exact hf₀ j
  have : ∀ j, ∃ f : MvPolynomial (Fin s) W, f.map π = f₀ j ∧ MvPolynomial.eval 1 f = 0 := fun j => by
    obtain ⟨f, e⟩ := MvPolynomial.map_surjective π hπ (f₀ j)
    have := (Submodule.sub_mem_iff_left _ (ham j)).1 (sup_le (α := Ideal (Iwasawa W Γₙ)) (Ideal.pow_le_self R.succ_ne_zero)
      ((Ideal.span_singleton_le_iff_mem _).2 (PComplete.mem_maximalIdeal p _)) (near j f e))
    rw [mem_max, aug_aeval, ← ker_eq_maximalIdeal π hπ, RingHom.mem_ker] at this
    exact ⟨f - .C (MvPolynomial.eval 1 f), by simp [e, this], by simp⟩
  choose f hf h1 using this
  have e₀ (f : MvPolynomial (Fin s) W) : aeval (fun i => of W (ν₀ (t i))) f = push W ν₀ (aeval (fun i => of W (t i)) f) := by
    simp [MvPolynomial.comp_aeval_apply]
  have e₁ (f : MvPolynomial (Fin s) W) : aeval (fun i => of W (ν₁ (t i))) f = push W ν₁ (aeval (fun i => of W (t i)) f) := by
    simp [MvPolynomial.comp_aeval_apply]
  have len (e : Fin D → Iwasawa W Γ₀) (he : ∀ j, (p : Iwasawa W Γ₀) ∣ e j - aeval (fun i => of W (ν₀ (t i))) (f j)) :
      Order.coheight (I₀ ⊔ Ideal.span (Set.range e) ⊔ Ideal.span {(p : Iwasawa W Γ₀)}) ≤ R := by
    refine coheight_le_of_le_sup hR (sup_le (le_sup_of_le_left (sup_le_sup_right le_sup_left _)) (CA.span_range_le.2 fun j => ?_))
    obtain ⟨m, hm, _, hz, e1⟩ := Submodule.mem_sup.1 (near j _ (hf j))
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hz
    obtain ⟨y, e2⟩ := he j
    replace e1 := congrArg (push W ν₀) e1
    simp only [map_add, map_sub, map_mul, map_natCast, ← e₀] at e1
    rw [show c j = c j - push W ν₀ (a j) + e j + p * (-y - push W ν₀ z) + -push W ν₀ m by linear_combination e1 - e2]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup (ha j) (Ideal.subset_span ⟨j, rfl⟩))
      (Ideal.mem_span_singleton.2 (dvd_mul_right _ _))) (neg_mem (push_pow ν₀ hm))
  obtain ⟨e, M, he, H⟩ := H f h1 (fun x hx => by
    obtain ⟨m, hm⟩ := prim (red_max (Γ := Γₙ) hπ ▸ Ideal.mem_map_of_mem _ hx)
    rw [sup_right_comm]
    refine ⟨m, (red_mem hπ).1 ?_⟩
    simpa only [Ideal.map_sup, CA.map_span_range, red_aeval, hf, map_pow] using hm)
    fun x hx => by rw [sup_right_comm]; exact ⟨R, pow_le_of_coheight (len _ fun _ => by simp) (Ideal.pow_mem_pow hx R)⟩
  refine ⟨e, fun j => ?_, len e he, fun h hh => ?_⟩
  · refine (Submodule.sub_mem_iff_left _ ?_).1 (Ideal.mem_of_dvd _ (he j) (PComplete.mem_maximalIdeal p _))
    rw [mem_max, aug_aeval, h1]; exact zero_mem _
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin s) W, aeval (fun i => of W (t i)) P - h ∈ maximalIdeal _ ^ (M + R * (1 + k)) := by
    obtain ⟨P, hP⟩ := exists_poly_approx ht (fun i => of_mem_max (W := W) (t i)) (M + R * (1 + k)) h
    exact ⟨aeval (fun i => .X i - 1) P, by simpa only [MvPolynomial.comp_aeval_apply, map_sub, map_one, MvPolynomial.aeval_X] using hP⟩
  have d := H P (by
    simpa [e₁] using Submodule.add_mem_sup hh (push_pow ν₁ (Ideal.pow_le_pow_right (Nat.le_add_right _ _) hP)))
  have := push_pow ν₀ (Ideal.pow_le_pow_right (Nat.le_add_left _ _) hP)
  rw [pow_mul] at this
  replace := Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_right_mono (pow_le_of_coheight (len e he)) _ this)
  rw [pow_one, Ideal.span_singleton_pow, sup_comm, Ideal.mem_span_singleton_sup, map_sub, ← e₀] at this
  obtain ⟨z, i, hi, eq⟩ := this
  rw [show push W ν₀ h = aeval (fun i => of W (ν₀ (t i))) P - p ^ k • z - i by rw [nsmul_eq_mul]; push_cast; linear_combination eq]
  simp only [map_sub, map_nsmul, Ideal.Quotient.eq_zero_iff_mem.2 hi, sub_zero]
  exact d.sub (by simp)

theorem one_tower (hπ : Function.Surjective π) {k D n R r j : ℕ} {ν : Γ₁ →ₜ* Γ₀} {ν₁ : Γₙ →ₜ* Γ₁} {g : Γₙ →ₜ* Γₙ}
    {T I₀ : Ideal (Iwasawa W Γ₀)} {I₁ Iₙ} (H : TraceCongr k D (ν.comp ν₁) ν₁ g I₀ I₁ Iₙ) (hg : ∀ x, (⇑g)^[p ^ n] x = x)
    {u : Fin r → Γ₀} (hI : I₀ = T ⊔ augIdeal W (Set.range u)) (cm : IsCM (_ ⧸ T)) (dim : ringKrullDim (_ ⧸ T) = (D + r + 1 : ℕ))
    (dimX : ¬ ringKrullDim (_ ⧸ T ⊔ tors W Γ₀) ≤ (D + r : ℕ))
    (top : ∀ k ≤ n, ∃ R, Cuts (Iₙ.map (mapCoeff _ π) ⊔ augIdeal κ (Set.range fun x => (⇑g)^[p ^ k] x / x)) (p ^ k * D) R)
    (cut : Cuts (I₀.map (mapCoeff _ π)) D R) (emb : ∀ f, ∃ f', f - push W (ν.comp ν₁) f' ∈ I₀)
    (t₀ : ∀ t : CommGroup.torsion Γ₀, ∃ a, ν.comp ν₁ a = t) (t₁ : ∀ t : CommGroup.torsion Γ₁, ∃ a, ν₁ a = t) {h : Iwasawa W Γₙ}
    (h1 : push W ν₁ h ∈ I₁ ⊔ tors W Γ₁) (h0 : (p : Iwasawa W Γ₀) ^ j ∈ Ideal.span {push W (ν.comp ν₁) h} ⊔ (I₀ ⊔ tors W Γ₀)) :
    p ^ k ≤ p ^ j * Nat.card (CommGroup.torsion Γ₁) * (Nat.card (CommGroup.torsion Γ₀) * R) := by
  have := Fintype.ofFinite (CommGroup.torsion Γ₀)
  have := Fintype.ofFinite (CommGroup.torsion Γ₁)
  have hT : T ≠ ⊤ := fun e => dimX (by rw [e, top_sup_eq, ringKrullDim_eq_bot_of_subsingleton]; exact bot_le)
  obtain ⟨e, he, len, H⟩ := H.exists_cut hπ hg (hI ▸ sup_le (le_maximalIdeal hT) (augIdeal_le.2 fun g _ => of_mem_max g)) top cut emb
  obtain ⟨ρ, ρ0, ρR, tr⟩ := exists_rank (W := W) (PComplete.mem_maximalIdeal p _) (fun a => ⟨aug W Γ₀ a, by rw [mem_max]; simp⟩)
    ((of W).comp (CommGroup.torsion Γ₀).subtype) (J := tors W Γ₀) (congrArg Ideal.span (Set.image_eq_range _ _)) cm
    (e := Sum.elim e fun i => of W (u i) - 1) (by simpa using dim) (by simpa only [Fintype.card_sum, Fintype.card_fin] using dimX)
    (Sum.rec he fun i => of_mem_max _)
    (by rw [hI, Set.Sum.elim_range, Ideal.span_union, augIdeal, ← Set.range_comp, sup_right_comm, sup_assoc]; rfl) len
  choose a₀ ha₀ using t₀
  choose a₁ ha₁ using t₁
  obtain ⟨z, i, hi, eq⟩ := Ideal.mem_span_singleton_sup.1 h0
  obtain ⟨z', hz⟩ := emb z
  have d := H (z' * (h * ∑ t, of W (a₁ t)) * ∑ t, of W (a₀ t)) (by
    simp only [map_mul, map_sum, push_of, ha₁]
    exact I₁.mul_mem_right _ (I₁.mul_mem_left _ (sum_mul_tors h1)))
  have key : push W (ν.comp ν₁) (z' * (h * ∑ t, of W (a₁ t))) - (p ^ j * Nat.card (CommGroup.torsion Γ₁) : ℕ) ∈ I₀ ⊔ tors W Γ₀ := by
    have o t : Ideal.Quotient.mk (I₀ ⊔ tors W Γ₀) (of W (ν.comp ν₁ (a₁ t))) = 1 := Ideal.Quotient.eq.2 (Ideal.mem_sup_right
      (of_sub_one_mem_augIdeal (ν.toMonoidHom.isOfFinOrder (x := ν₁ (a₁ t)) (by rw [ha₁]; exact t.2))))
    rw [← Ideal.Quotient.eq, Nat.cast_mul, Nat.cast_pow, ← eq]
    simp only [map_mul, map_sum, push_of, o, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hi,
      Ideal.Quotient.eq.2 (Ideal.mem_sup_left (T := tors W Γ₀) hz)]
    simp [mul_assoc]
  replace key := sum_mul_tors key
  rw [sub_mul, ← nsmul_eq_mul] at key
  rw [map_mul (push W _), map_sum] at d
  simp only [push_of, ha₀] at d
  rw [Ideal.Quotient.eq.2 (Ideal.mem_sup_left key), map_nsmul, map_nsmul] at d
  erw [tr] at d
  refine (pow_le_of_cast_dvd (W := W) (m := p ^ j * Nat.card (CommGroup.torsion Γ₁) * (Nat.card (CommGroup.torsion Γ₀) * ρ)) ?_ ?_).trans (by gcongr)
  · simp [ρ0, (Fact.out : p.Prime).ne_zero]
  · simpa using d

end ArtinAllFields.BaseChange₃
