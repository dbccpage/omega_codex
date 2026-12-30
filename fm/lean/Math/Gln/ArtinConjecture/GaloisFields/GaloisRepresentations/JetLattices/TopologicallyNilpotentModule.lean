import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.AbstractLattice
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.BoundedAbstractLattice

variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]

theorem noeth_of_fin (T0 : Subalgebra O A) [IsNoetherianRing O] (h : (Subalgebra.toSubmodule T0).FG) :
    IsNoetherianRing T0 := by
  have : Module.Finite O (Subalgebra.toSubmodule T0) := Module.Finite.iff_fg.2 h
  have : Module.Finite O T0 := this
  exact isNoetherian_of_tower O (isNoetherian_of_isNoetherianRing_of_finite O T0)

theorem fin_quot (T0 : Subalgebra O A) (h : (Subalgebra.toSubmodule T0).FG) (q : O)
    (hq : Finite (O ⧸ Ideal.span {q})) : Finite (T0 ⧸ Ideal.span {algebraMap O T0 q}) := by
  obtain ⟨s, hs⟩ := h
  have hsT : ∀ a ∈ s, a ∈ T0 := fun a ha => by
    have : a ∈ Subalgebra.toSubmodule T0 := hs ▸ Submodule.subset_span ha
    exact this
  have hco : ∀ y : T0, ∃ f : A → O, ∑ a ∈ s, f a • a = (y : A) := fun y => by
    have : (y : A) ∈ Submodule.span O (s : Set A) := hs.symm ▸ y.2
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose cf hcf using hco
  let g : T0 ⧸ Ideal.span {algebraMap O T0 q} → (s → O ⧸ Ideal.span {q}) :=
    fun y a => Ideal.Quotient.mk _ (cf (Quotient.out y) a)
  refine Finite.of_injective g fun y y' hyy => ?_
  rw [← Quotient.out_eq y, ← Quotient.out_eq y']
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.eq]
  have hd : ∀ a ∈ s, ∃ d : O, cf (Quotient.out y) a - cf (Quotient.out y') a = q * d := fun a ha => by
    have := congrFun hyy ⟨a, ha⟩
    simp only [g] at this
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at this
    obtain ⟨d, hd⟩ := this
    exact ⟨d, hd⟩
  choose d hd using hd
  have key : Quotient.out y - Quotient.out y' = ∑ a ∈ s.attach, algebraMap O T0 q * (d a.1 a.2 • ⟨a.1, hsT a.1 a.2⟩) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      SetLike.val_smul]
    rw [← hcf, ← hcf, ← Finset.sum_sub_distrib, ← Finset.sum_attach s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← sub_smul, hd a.1 a.2, ← smul_eq_mul, ← Algebra.smul_def, smul_smul, smul_eq_mul]
  rw [key]
  exact Ideal.sum_mem _ fun a _ => Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

variable {T : Type} [CommRing T] [IsLocalRing T] [Algebra T A]

theorem top_nil [IsNoetherianRing O] (T0 : Subalgebra O A) (h : (Subalgebra.toSubmodule T0).FG)
    (hφ : ∀ t : T, algebraMap T A t ∈ T0) (q : O) (hq : Finite (O ⧸ Ideal.span {q})) :
    ∃ K : ℕ, ∀ n : ℕ, ∀ t ∈ maximalIdeal T ^ (K * n), ∃ τ ∈ T0, algebraMap T A t = q ^ n • τ := by
  have := noeth_of_fin T0 h
  have := fin_quot T0 h q hq
  let φT : T →+* T0 := (algebraMap T A).codRestrict T0 hφ
  set I : Ideal T0 := Ideal.span {algebraMap O T0 q}
  have hrad : Ideal.map φT (maximalIdeal T) ≤ I.radical := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => Ideal.Quotient.mk I (φT t) ^ k)
    have key : ∀ a b : ℕ, a < b → Ideal.Quotient.mk I (φT t) ^ a = Ideal.Quotient.mk I (φT t) ^ b →
        φT t ∈ I.radical := by
      intro a b hlt he
      have hu : IsUnit (1 - t ^ (b - a)) :=
        isUnit_one_sub_self_of_mem_nonunits _ ((mem_maximalIdeal _).1 (Ideal.pow_mem_of_mem _ ht _ (by omega)))
      have hu' := hu.map ((Ideal.Quotient.mk I).comp φT)
      have h0 : Ideal.Quotient.mk I (φT t) ^ a * (1 - Ideal.Quotient.mk I (φT t) ^ (b - a)) = 0 := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le, he, sub_self]
      simp only [RingHom.comp_apply, map_sub, map_one, map_pow] at hu'
      have := hu'.mul_left_eq_zero.1 h0
      exact ⟨a, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at this; exact this⟩
    rcases lt_or_gt_of_ne hab with h1 | h1
    · exact key a b h1 he
    · exact key b a h1 he.symm
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  refine ⟨K, fun n t ht => ?_⟩
  have h1 : φT t ∈ I ^ n := by
    have := Ideal.mem_map_of_mem φT ht
    rw [Ideal.map_pow, pow_mul] at this
    have hmono : ∀ m : ℕ, (Ideal.map φT (maximalIdeal T) ^ K) ^ m ≤ I ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, pow_succ]; exact Ideal.mul_mono ih hK
    exact hmono n this
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  obtain ⟨τ, hτ⟩ := h1
  refine ⟨τ, τ.2, ?_⟩
  have := congrArg Subtype.val hτ
  rw [Algebra.smul_def]
  simpa [φT] using this

theorem exists_fg_module_of_topologically_nilpotent (T0 : Subalgebra O A) (h : (Subalgebra.toSubmodule T0).FG) (q : O) (K : ℕ)
    (hK : ∀ n : ℕ, ∀ t ∈ maximalIdeal T ^ (K * n), ∃ τ ∈ T0, algebraMap T A t = q ^ n • τ)
    (N : Submodule T A) (hN : N.FG) :
    ∃ MN : Submodule O A, MN.FG ∧ ∀ n : ℕ, ∀ y ∈ maximalIdeal T ^ (K * n) • N, ∃ m ∈ MN, y = q ^ n • m := by
  obtain ⟨ts, hts⟩ := h
  obtain ⟨ns, hns⟩ := hN
  classical
  refine ⟨Submodule.span O ((ts ×ˢ ns).image fun p => p.1 * p.2 : Finset A), ⟨_, rfl⟩, fun n y hy => ?_⟩
  set MN := Submodule.span O (((ts ×ˢ ns).image fun p => p.1 * p.2 : Finset A) : Set A)
  have hτv : ∀ τ ∈ T0, ∀ v ∈ ns, τ * v ∈ MN := by
    intro τ hτ v hv
    have : τ ∈ Submodule.span O (ts : Set A) := hts.symm ▸ hτ
    clear hτ
    induction this using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Finset.mem_image.2 ⟨(x, v), Finset.mem_product.2 ⟨hx, hv⟩, rfl⟩)
    | zero => simp
    | add x z _ _ hx hz => rw [add_mul]; exact MN.add_mem hx hz
    | smul a x _ hx => rw [smul_mul_assoc]; exact MN.smul_mem a hx
  have hw : ∀ w ∈ N, ∀ r ∈ maximalIdeal T ^ (K * n), ∃ m ∈ MN, r • w = q ^ n • m := by
    intro w hw
    rw [← hns] at hw
    induction hw using Submodule.span_induction with
    | mem v hv =>
      intro r hr
      obtain ⟨τ, hτ, e⟩ := hK n r hr
      refine ⟨τ * v, hτv τ hτ v hv, ?_⟩
      rw [Algebra.smul_def, e, smul_mul_assoc]
    | zero => intro r _; exact ⟨0, MN.zero_mem, by simp⟩
    | add x z _ _ hx hz =>
      intro r hr
      obtain ⟨m, hm, e⟩ := hx r hr
      obtain ⟨m', hm', e'⟩ := hz r hr
      exact ⟨m + m', MN.add_mem hm hm', by rw [smul_add, e, e', smul_add]⟩
    | smul s x _ hx =>
      intro r hr
      obtain ⟨m, hm, e⟩ := hx (r * s) (Ideal.mul_mem_right _ _ hr)
      exact ⟨m, hm, by rw [smul_smul, e]⟩
  induction hy using Submodule.smul_induction_on' with
  | smul r hr w hw' => exact hw w hw' r hr
  | add x _ z _ hx hz =>
    obtain ⟨m, hm, e⟩ := hx
    obtain ⟨m', hm', e'⟩ := hz
    exact ⟨m + m', MN.add_mem hm hm', by rw [e, e', smul_add]⟩

end ArtinGaloisProofs.BoundedAbstractLattice
