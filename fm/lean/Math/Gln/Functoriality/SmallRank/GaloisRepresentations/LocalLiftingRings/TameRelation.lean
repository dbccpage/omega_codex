import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergLocus
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E E' : Cf l} {H : Subgroup G} {ρb : Rep n (kl l)}

structure Alg : Prop where
  oEx : T.OEx
  ptInt : T.PtInt
  extendedUniversalProperty₂ : T.ExtendedUniversalProperty
  univEx : T.UnivEx
  defFld : T.DefFld
  dens : T.Dens
  bc : T.CompleteLocalAlgebraBaseChange
  smDom : T.FormallySmoothLocallyDomain

noncomputable def inc (h : E ≤ E') : OE E →+* OE E' := Subring.inclusion (inf_le_inf_right _ fun _ a => h a)
noncomputable def coefficientRingInclusion₂ (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right
lemma coefficientResidue_eq_residue_inclusion (o : OE E) : rs E o = residue (Ol l) (coefficientRingInclusion₂ E o) := rfl
lemma rs_inc_eq_rs (h : E ≤ E') (o : OE E) : rs E' (inc h o) = rs E o := rfl
lemma res_eq_zero {x : Ol l} : residue (Ol l) x = 0 ↔ ‖(x : Ql l)‖ < 1 := by
  refine ⟨fun h => ?_, res_zero⟩
  rw [residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h
  by_contra c
  have h1 : ‖(x : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2) (not_lt.1 c)
  have x0 : (x : Ql l) ≠ 0 := fun z => by simp [z] at h1
  have : IsUnit x := isUnit_iff_exists_inv.2 ⟨⟨(x : Ql l)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [h1])⟩,
    Subtype.ext (mul_inv_cancel₀ x0)⟩
  rw [← ValuationSubring.valuation_lt_one_iff] at h
  exact h this
lemma coefficientResidue_eq_zero_iff {o : OE E} : rs E o = 0 ↔ ‖(o : Ql l)‖ < 1 := res_eq_zero
lemma push_push {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (f' : B →+* C)
    (ρ : Rep n A) (g : G) : push f' (push f ρ) g = push (f'.comp f) ρ g := by
  ext i j; simp [push]
lemma push_val_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep n A) (g : G) (i j) :
    (push f ρ g).val i j = f ((ρ g).val i j) := rfl
lemma IsHom.isHom_push₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {ρ : Rep n A}
    (h : IsHom H ρ) : IsHom H (push f ρ) := fun a ha b hb => by simp [LocalLiftingRing.push, h a ha b hb]
lemma Cont.push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {𝔞 : Ideal A} {𝔟 : Ideal B}
    (hf : ∀ a ∈ 𝔞, f a ∈ 𝔟) {ρ : Rep n A} (h : Cont H 𝔞 ρ) : Cont H 𝔟 (push f ρ) := fun N => by
  obtain ⟨U, hU, h⟩ := h N
  refine ⟨U, hU, fun g a b i j => ?_⟩
  have := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 hf) N
    (Ideal.map_pow f 𝔞 N ▸ Ideal.mem_map_of_mem f (h g a b i j))
  convert this using 1
  simp [push_val_apply, Matrix.one_apply, apply_ite f]

lemma CompleteNoetherianLocalAlgebra.exists_res (R : CompleteNoetherianLocalAlgebra E) : ∃ π : R.R →+* kl l, (∀ o, π (algebraMap _ _ o) = rs E o) ∧
    ∀ r, π r = 0 ↔ r ∈ maximalIdeal R.R := by
  let a := (residue R.R).comp (algebraMap (OE E) R.R)
  have s : Function.Surjective a := fun y => by
    obtain ⟨r, rfl⟩ := residue_surjective y
    obtain ⟨o, ho⟩ := R.res r
    exact ⟨o, (Ideal.Quotient.eq.2 ho).symm⟩
  have k : RingHom.ker a ≤ RingHom.ker (rs E) := fun o ho => by
    by_contra c
    have h1 : ‖(o : Ql l)‖ = 1 := le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 o.2.2) (not_lt.1 fun z => c (coefficientResidue_eq_zero_iff.2 z))
    have x0 : (o : Ql l) ≠ 0 := fun z => by simp [z] at h1
    have : IsUnit o := isUnit_iff_exists_inv.2 ⟨⟨(o : Ql l)⁻¹, E.inv_mem o.2.1,
      mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [h1])⟩, Subtype.ext (mul_inv_cancel₀ x0)⟩
    exact (this.map a).ne_zero ho
  let b := a.liftOfSurjective s ⟨rs E, k⟩
  refine ⟨b.comp (residue R.R), fun o => RingHom.liftOfRightInverse_comp_apply a _
    (Function.rightInverse_surjInv s) ⟨rs E, k⟩ o, fun r => ?_⟩
  rw [RingHom.comp_apply, map_eq_zero_iff _ b.injective, residue_eq_zero_iff]

lemma isLift_iff {R : CompleteNoetherianLocalAlgebra E} {π : R.R →+* kl l} (h1 : ∀ o, π (algebraMap _ _ o) = rs E o)
    (h2 : ∀ r, π r = 0 ↔ r ∈ maximalIdeal R.R) {ρ : Rep n R.R} :
    IsLift E H ρb (maximalIdeal R.R) ρ ↔ IsHom H ρ ∧ Cont H (maximalIdeal R.R) ρ ∧
      ∀ g ∈ H, push π ρ g = ρb g := by
  refine ⟨fun h => ⟨h.hom, h.cont, fun g hg => ?_⟩, fun h => ⟨h.1, h.2.1, fun g hg i j => ?_⟩⟩
  · ext i j
    obtain ⟨o, a, b⟩ := h.red g hg i j
    rw [← h2, map_sub, h1, sub_eq_zero] at a
    exact a.trans b
  · obtain ⟨o, a⟩ := R.res ((ρ g).val i j)
    refine ⟨o, a, ?_⟩
    rw [← h2, map_sub, h1, sub_eq_zero] at a
    rw [← a, ← h.2.2 g hg]; rfl

lemma nhds_Gal {U : Set G} (h : U ∈ nhds (1 : G)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ (Gal N : Set G) ⊆ U :=
  (krullTopology_mem_nhds_one_iff ℚ Qb U).1 h
lemma Gal_nhds (N : Fld) (h : FiniteDimensional ℚ N) : (Gal N : Set G) ∈ nhds (1 : G) :=
  (isOpen_Gal N).mem_nhds (Gal N).one_mem

lemma IsLift.over {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (h : IsLift E H ρb (maximalIdeal R.R) ρ) :
    Over E H ρb := by
  obtain ⟨π, h1, h2⟩ := R.exists_res
  obtain ⟨a, b, c⟩ := (isLift_iff h1 h2).1 h
  refine ⟨fun x hx y hy => ?_, ?_, fun g hg i j => ?_⟩
  · rw [← c _ hx, ← c _ hy, ← c _ (mul_mem hx hy)]; exact IsHom.isHom_push₂ π a x hx y hy
  · obtain ⟨U, hU, b⟩ := b 1
    obtain ⟨N, f, s⟩ := nhds_Gal hU
    refine ⟨N, f, fun g x y => ?_⟩
    rw [← c g x]
    ext i j
    have := (h2 _).2 (pow_one (maximalIdeal R.R) ▸ b g (s y) x i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [push_val_apply, Matrix.one_apply, apply_ite π] using this
  · obtain ⟨o, -, b⟩ := h.red g hg i j
    exact ⟨o, b⟩
lemma Over.mono (h : E ≤ E') (o : Over E H ρb) : Over E' H ρb :=
  ⟨o.1, o.2.1, fun g hg i j => by
    obtain ⟨x, hx⟩ := o.2.2 g hg i j
    exact ⟨inc h x, hx⟩⟩

lemma Alg.ext (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (h : E ≤ E') (fd : FiniteDimensional ℚ_[l] E)
    (hH : IsClosed (H : Set G)) (u : IsUniv E H ρb R ρ) {A : Type} [CommRing A] [Algebra (OE E') A]
    {𝔞 : Ideal A} {σ : Rep n A} (c : IsAdicComplete 𝔞 A)
    (lam : ∀ o : OE E', ‖(o : Ql l)‖ < 1 → algebraMap _ A o ∈ 𝔞) (s : IsLift E' H ρb 𝔞 σ) :
    ∃ f : R.R →+* A, (∀ o, f (algebraMap _ _ o) = algebraMap _ A (inc h o)) ∧
      (∀ r ∈ maximalIdeal R.R, f r ∈ 𝔞) ∧ ∀ g ∈ H, push f ρ g = σ g := by
  let _ : Algebra (OE E) A := ((algebraMap (OE E') A).comp (inc h)).toAlgebra
  obtain ⟨f, f1, f2⟩ := (a.extendedUniversalProperty₂ l n E H ρb R ρ fd hH u).2 A 𝔞 σ c (fun o ho => lam (inc h o) ho)
    ⟨s.hom, s.cont, fun g hg i j => by
      obtain ⟨o', x, y⟩ := s.red g hg i j
      obtain ⟨o, ho⟩ := u.1.over.2.2 g hg i j
      refine ⟨o, ?_, ho⟩
      have := lam (o' - inc h o) (coefficientResidue_eq_zero_iff.1 (by rw [map_sub, rs_inc_eq_rs, ho, y, sub_self]))
      rw [map_sub] at this
      have z := add_mem x this
      rwa [sub_add_sub_cancel] at z⟩
  exact ⟨f, f.commutes, f1, f2⟩

noncomputable def Alg.self (a : Alg) (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) : CompleteNoetherianLocalAlgebra E :=
  have h := a.oEx l E fd
  letI := h.2.2.1
  letI := h.2.2.2.2.choose
  { R := OE E
    complete := h.2.2.2.2.choose_spec.1
    lam := fun o ho => (h.2.2.2.2.choose_spec.2 o).2 ho
    res := fun r => ⟨r, by simp⟩ }

lemma Alg.self_mem (a : Alg) (fd : FiniteDimensional ℚ_[l] E) (o : OE E) :
    o ∈ maximalIdeal (a.self E fd).R ↔ ‖(o : Ql l)‖ < 1 := (a.oEx l E fd).2.2.2.2.choose_spec.2 o

lemma norm_natCast_lt_one_and_ne_zero : ‖(l : Ql l)‖ < 1 ∧ (l : Ql l) ≠ 0 := by
  refine ⟨?_, by exact_mod_cast (Fact.out : l.Prime).ne_zero⟩
  have := norm_algebraMap' (Ql l) (l : ℚ_[l])
  rw [map_natCast] at this
  rw [this]; exact Padic.norm_p_lt_one

lemma IsRep.near {σ : Rep n (Ol l)} (h : IsRep H σ) {ε : ℝ} (he : 0 < ε) :
    ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ i j, ‖((gen σ g).val - 1) i j‖ < ε := by
  have hc := h.2.continuousWithinAt H.one_mem
  have h1 : (gen σ 1).val = 1 := by rw [h.1.gen.one]; rfl
  have hU : {X : Matrix (Fin n) (Fin n) (Ql l) | ∀ i j, ‖(X - 1) i j‖ < ε} ∈
      nhds (gen σ 1).val := by
    refine IsOpen.mem_nhds ?_ (by simp [h1, he])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨U, a, b⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hc hU)
  exact ⟨U, a, fun g x y => b ⟨x, y⟩⟩

lemma Alg.lift_self (a : Alg) (fd : FiniteDimensional ℚ_[l] E) {σ : Rep n (Ol l)} (h : IsRep H σ)
    (e : ∀ g ∈ H, ∀ i j, (gen σ g).val i j ∈ E) : ∃ σE : Rep n (OE E),
    (∀ g ∈ H, push (coefficientRingInclusion₂ E) σE g = σ g) ∧ IsHom H σE ∧
    Cont H (maximalIdeal (a.self E fd).R : Ideal (OE E)) σE := by
  classical
  let M : ∀ g ∈ H, Matrix (Fin n) (Fin n) (OE E) := fun g hg i j =>
    ⟨(gen σ g).val i j, e g hg i j, ((σ g).val i j).2⟩
  have inj : Function.Injective ((coefficientRingInclusion₂ E).mapMatrix (m := Fin n)) :=
    Matrix.map_injective (Subring.inclusion_injective _)
  have hM : ∀ g hg, (coefficientRingInclusion₂ E).mapMatrix (M g hg) = (σ g).val := fun g hg => rfl
  let σE : Rep n (OE E) := fun g => if hg : g ∈ H then ⟨M g hg, M g⁻¹ (inv_mem hg),
    inj (by rw [map_mul, hM _ hg, hM _ (inv_mem hg), h.1.inv hg, map_one]; simp),
    inj (by rw [map_mul, hM _ hg, hM _ (inv_mem hg), h.1.inv hg, map_one]; simp)⟩ else 1
  have p : ∀ g ∈ H, push (coefficientRingInclusion₂ E) σE g = σ g := fun g hg => by
    ext i j; simp only [σE, push_val_apply, dif_pos hg]; rfl
  have pv : ∀ g ∈ H, (coefficientRingInclusion₂ E).mapMatrix (σE g).val = (σ g).val := fun g hg => by rw [← p g hg]; rfl
  refine ⟨σE, p, fun x hx y hy => Units.ext (inj ?_), fun N => ?_⟩
  · rw [Units.val_mul, map_mul, pv _ hx, pv _ hy, pv _ (mul_mem hx hy), h.1 x hx y hy, Units.val_mul]
  · obtain ⟨U, hU, b⟩ := IsRep.near h (pow_pos (norm_pos_iff.2 (norm_natCast_lt_one_and_ne_zero (l := l)).2) N)
    refine ⟨U, hU, fun g x y i j => ?_⟩
    have v : ((((σE g).val - 1) i j : OE E) : Ql l) = ((gen σ g).val - 1) i j := by
      simp only [σE, dif_pos y, Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> rfl
    have l0 := pow_ne_zero N (norm_natCast_lt_one_and_ne_zero (l := l)).2
    let c : OE E := ⟨((gen σ g).val - 1) i j / (l : Ql l) ^ N,
      E.div_mem (v ▸ (((σE g).val - 1) i j).2.1) (pow_mem (natCast_mem E l) N), mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
        rw [norm_div, norm_pow]; exact (div_le_one (by simpa using norm_pos_iff.2 l0)).2 (b g x y i j).le)⟩
    have : ((σE g).val - 1) i j = c * (l : OE E) ^ N := Subtype.ext (by
      rw [v]; simp [c, div_mul_cancel₀ _ l0])
    have z : c * (l : OE E) ^ N ∈ (maximalIdeal (a.self E fd).R : Ideal (OE E)) ^ N :=
      Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ((a.self_mem fd _).2 (by simpa using norm_natCast_lt_one_and_ne_zero.1)) N)
    exact this ▸ z

end LocalLiftingRing
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {E E' : Cf l} {H : Subgroup G} {ρb : Rep n (kl l)}

lemma fd_sup' (h : FiniteDimensional ℚ_[l] E) (h' : FiniteDimensional ℚ_[l] E') :
    FiniteDimensional ℚ_[l] ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'

lemma lift_of {σ : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb) {σE : Rep n (OE E)} {𝔪 : Ideal (OE E)}
    (p : ∀ g ∈ H, push (coefficientRingInclusion₂ E) σE g = σ g) (h : IsHom H σE) (c : Cont H 𝔪 σE) :
    IsLift E H ρb 𝔪 σE :=
  ⟨h, c, fun g hg i j => ⟨(σE g).val i j, by simp, by rw [← hσ.2 g hg, red, ← p g hg]; rfl⟩⟩

lemma Alg.pt_ex (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (fd : FiniteDimensional ℚ_[l] E)
    (hH : Good l H) (u : IsUniv E H ρb R ρ) {σ : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb) :
    ∃ x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ := by
  obtain ⟨E₁, f₁, e⟩ := a.defFld l n H σ hH hσ.1
  have f := fd_sup' fd f₁
  obtain ⟨σE, p, h, c⟩ := a.lift_self f hσ.1 fun g hg i j => (le_sup_right : E₁ ≤ E ⊔ E₁) (e g hg i j)
  obtain ⟨φ, φ1, -, φ3⟩ := a.ext (A := (a.self _ f).R) le_sup_left fd hH.1 u (a.self _ f).complete
    (a.self _ f).lam (lift_of hσ p h c)
  refine ⟨⟨(OE (E ⊔ E₁)).subtype.comp φ, fun o => congrArg Subtype.val (φ1 o)⟩, fun g hg => ?_⟩
  ext i j
  exact (congrArg (fun M => ((M.val i j : OE (E ⊔ E₁)) : Ql l)) (φ3 g hg)).trans
    (congrArg (fun M => ((M.val i j : Ol l) : Ql l)) (p g hg))

lemma Alg.pt_uniq (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (fd : FiniteDimensional ℚ_[l] E)
    (hH : IsClosed (H : Set G)) (u : IsUniv E H ρb R ρ) {σ σ' : Rep n (Ol l)}
    {x x' : R.R →ₐ[OE E] Ql l} (h : IsPt H ρ (x : R.R →+* Ql l) σ)
    (h' : IsPt H ρ (x' : R.R →+* Ql l) σ') (e : ∀ g ∈ H, σ g = σ' g) : x = x' := by
  ext r
  obtain ⟨i1, ⟨c, c1, hc⟩, -⟩ := a.ptInt l E R x fd
  obtain ⟨i2, ⟨d, d1, hd⟩, -⟩ := a.ptInt l E R x' fd
  have k : ∀ N : ℕ, ‖x r - x' r‖ ≤ |c| ^ N + |d| ^ N := fun N => by
    obtain ⟨b, hb, hr⟩ := (a.extendedUniversalProperty₂ l n E H ρb R ρ fd hH u).1 r N
    have : x b = x' b := by
      refine (Algebra.adjoin_le (S := AlgHom.equalizer x x') ?_) hb
      rintro _ ⟨g, hg, i, j, rfl⟩
      have := congrArg (fun M => M.val i j) ((h g hg).trans ((congrArg _ (e g hg)).trans
        (h' g hg).symm) : push (x : R.R →+* Ql l) ρ g = push (x' : R.R →+* Ql l) ρ g)
      exact this
    have z : x r - x' r = x (r - b) - x' (r - b) := by simp [this]
    rw [z]
    refine (norm_sub_le _ _).trans (add_le_add ((hc N _ hr).trans ?_) ((hd N _ hr).trans ?_)) <;>
      rw [← abs_pow] <;> exact le_abs_self _
  have n1 : ∀ {x : R.R →ₐ[OE E] Ql l} {c : ℝ}, c < 1 →
      (∀ N : ℕ, ∀ r ∈ maximalIdeal R.R ^ N, ‖x r‖ ≤ c ^ N) → |c| < 1 := fun c1 h =>
    abs_lt.2 ⟨by have := h 1 0 (zero_mem _); simp at this; linarith, c1⟩
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (n1 c1 hc)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (n1 d1 hd))) k
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))

lemma Alg.pt_lift (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (fd : FiniteDimensional ℚ_[l] E)
    (u : IsLift E H ρb (maximalIdeal R.R) ρ) {x : R.R →ₐ[OE E] Ql l} {σ : Rep n (Ol l)}
    (h : IsPt H ρ (x : R.R →+* Ql l) σ) : σ ∈ Lifts H ρb :=
  ((a.ptInt l E R x fd).2.2 n H ρb ρ u).2 σ h

lemma exists_scale (c : Ql l) : ∃ a : ℕ, ‖(l : Ql l) ^ a * c‖ ≤ 1 := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_lt_one_and_ne_zero (l := l)).1).mul_const ‖c‖
  rw [zero_mul] at this
  obtain ⟨a, ha⟩ := (this.eventually (eventually_le_nhds one_pos)).exists
  exact ⟨a, by rwa [norm_mul, norm_pow]⟩

lemma Reg.const (c : Ql l) : Reg H ρb fun _ => c := by
  obtain ⟨a, ha⟩ := exists_scale c
  refine ⟨IntermediateField.adjoin _ {c}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral c), fun E h _ R ρ _ => ⟨a, algebraMap (OE E) _
      ⟨_, mul_mem (pow_mem (natCast_mem E l) a) (h (IntermediateField.mem_adjoin_simple_self _ c)),
        mem_padicClosureIntegers_iff_norm_le_one₂.2 ha⟩, fun x σ _ => by rw [AlgHom.commutes]; rfl⟩⟩
lemma Reg.add {f g} (hf : Reg H ρb f) (hg : Reg H ρb g) : Reg H ρb (f + g) := by
  obtain ⟨E₁, f₁, h₁⟩ := hf
  obtain ⟨E₂, f₂, h₂⟩ := hg
  refine ⟨E₁ ⊔ E₂, fd_sup' f₁ f₂, fun E h fd R ρ u => ?_⟩
  obtain ⟨a, r, hr⟩ := h₁ E (le_sup_left.trans h) fd R ρ u
  obtain ⟨b, s, hs⟩ := h₂ E (le_sup_right.trans h) fd R ρ u
  refine ⟨a + b, l ^ b * r + l ^ a * s, fun x σ p => ?_⟩
  simp only [map_add, map_mul, map_pow, map_natCast, ← hr x σ p, ← hs x σ p, Pi.add_apply]; ring
lemma Reg.mul {f g} (hf : Reg H ρb f) (hg : Reg H ρb g) : Reg H ρb (f * g) := by
  obtain ⟨E₁, f₁, h₁⟩ := hf
  obtain ⟨E₂, f₂, h₂⟩ := hg
  refine ⟨E₁ ⊔ E₂, fd_sup' f₁ f₂, fun E h fd R ρ u => ?_⟩
  obtain ⟨a, r, hr⟩ := h₁ E (le_sup_left.trans h) fd R ρ u
  obtain ⟨b, s, hs⟩ := h₂ E (le_sup_right.trans h) fd R ρ u
  refine ⟨a + b, r * s, fun x σ p => ?_⟩
  simp only [map_mul, ← hr x σ p, ← hs x σ p, Pi.mul_apply]; ring
lemma Reg.entry {g : G} (hg : g ∈ H) (i j) : Reg H ρb fun σ => (gen σ g).val i j :=
  ⟨⊥, inferInstance, fun _ _ _ _ ρ _ => ⟨0, (ρ g).val i j, fun x σ p => by
    rw [pow_zero, one_mul]; exact (congrArg (fun M => M.val i j) (p g hg)).symm⟩⟩
def RegularFunctionAlgebra (H : Subgroup G) (ρb : Rep n (kl l)) : Subalgebra (Ql l) (Rep n (Ol l) → Ql l) where
  carrier := {f | Reg H ρb f}
  mul_mem' := Reg.mul
  add_mem' := Reg.add
  algebraMap_mem' := Reg.const

lemma Alg.over_lift (a : Alg) (hH : Good l H) {σ : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ (∀ g ∈ H, ∀ i j, (gen σ g).val i j ∈ E) ∧
      Over E H ρb := by
  obtain ⟨E₁, f₁, e⟩ := a.defFld l n H σ hH hσ.1
  obtain ⟨σE, p, h, c⟩ := a.lift_self f₁ hσ.1 e
  exact ⟨E₁, f₁, e, IsLift.over (R := a.self E₁ f₁) (lift_of hσ p h c)⟩

lemma l_pow_ne (a : ℕ) : (l : Ql l) ^ a ≠ 0 := pow_ne_zero a norm_natCast_lt_one_and_ne_zero.2

lemma Alg.reg_ext (a : Alg) (hH : Good l H) {f} (hf : Reg H ρb f) {σ σ' : Rep n (Ol l)}
    (hσ : σ ∈ Lifts H ρb) (e : ∀ g ∈ H, σ g = σ' g) : f σ = f σ' := by
  obtain ⟨E₀, f₀, h⟩ := hf
  obtain ⟨E₁, f₁, -, o⟩ := a.over_lift hH hσ
  have fd := fd_sup' f₀ f₁
  obtain ⟨R, ρ, u⟩ := a.univEx l n _ H ρb fd hH (o.mono le_sup_right)
  obtain ⟨b, r, hr⟩ := h _ le_sup_left fd R ρ u
  obtain ⟨x, hx⟩ := a.pt_ex fd hH u hσ
  exact mul_left_cancel₀ (l_pow_ne b) ((hr x σ hx).trans (hr x σ' fun g hg => by
    rw [hx g hg, gen, gen, e g hg]).symm)

theorem regAlg (a : Alg) : T.RegAlg := fun _ _ _ _ _ =>
  ⟨Reg.const, fun _ _ => Reg.add, fun _ _ => Reg.mul, fun _ => Reg.entry,
    fun hH _ hf _ hσ _ e => a.reg_ext hH hf hσ e⟩

lemma bar_tmul {A : Type} [CommRing A] [Algebra (OE E) A] (x : A →ₐ[OE E] Ql l) (c : Ql l) (r : A) :
    bar x (c ⊗ₜ r) = c * x r := by simp [bar]

noncomputable def resPt (h : E ≤ E') {A A' : Type} [CommRing A] [CommRing A'] [Algebra (OE E) A]
    [Algebra (OE E') A'] (f : A →+* A') (hf : ∀ o, f (algebraMap _ _ o) = algebraMap _ A' (inc h o))
    (x : A' →ₐ[OE E'] Ql l) : A →ₐ[OE E] Ql l :=
  ⟨(x : A' →+* Ql l).comp f, fun o => by simp [hf]; rfl⟩

lemma IsLift.bc (h : E ≤ E') {R : CompleteNoetherianLocalAlgebra E} {R' : CompleteNoetherianLocalAlgebra E'} {ι : R.R →+* R'.R}
    (h1 : ∀ o, ι (algebraMap _ _ o) = algebraMap (OE E') _ (inc h o))
    (h2 : ∀ r ∈ maximalIdeal R.R, ι r ∈ maximalIdeal R'.R) {ρ : Rep n R.R}
    (u : IsLift E H ρb (maximalIdeal R.R) ρ) : IsLift E' H ρb (maximalIdeal R'.R) (push ι ρ) :=
  ⟨IsHom.isHom_push₂ ι u.hom, u.cont.push ι h2, fun g hg i j => by
    obtain ⟨o, x, y⟩ := u.red g hg i j
    exact ⟨inc h o, by rw [← h1, push_val_apply, ← map_sub]; exact h2 _ x, y⟩⟩

theorem regIff (a : Alg) : T.RegIff := by
  classical
  intro l n _ E H ρb R ρ fd hH u
  refine ⟨fun σ hσ => ?_, ?_, fun c => ?_⟩
  · obtain ⟨x, hx⟩ := a.pt_ex fd hH u hσ
    exact ⟨x, hx, fun y hy => a.pt_uniq fd hH.1 u hy hx fun _ _ => rfl⟩
  · rintro f ⟨E₀, f₀, h⟩
    have fd' := fd_sup' fd f₀
    obtain ⟨R', ι, i1, i2, i3, i4⟩ := a.bc l E (E ⊔ E₀) le_sup_left R fd'
    obtain ⟨R₁, ρ₁, u₁⟩ := a.univEx l n _ H ρb fd' hH (u.1.over.mono le_sup_left)
    obtain ⟨b, r, hr⟩ := h _ le_sup_right fd' R₁ ρ₁ u₁
    obtain ⟨φ, hφ, -⟩ := u₁.2 R' _ (u.1.bc le_sup_left i1 i2)
    have : ∀ r' ∈ Submodule.span (OE (E ⊔ E₀)) (Set.range ι), ∃ c : Ql l ⊗[OE E] R.R,
        ∀ (x : R.R →ₐ[OE E] Ql l) (x' : R'.R →ₐ[OE (E ⊔ E₀)] Ql l), (∀ r, x' (ι r) = x r) →
          x' r' = bar x c := fun r' hr' => by
      induction hr' using Submodule.span_induction with
      | mem _ h => obtain ⟨r, rfl⟩ := h; exact ⟨1 ⊗ₜ r, fun x x' e => by simp [bar_tmul, e]⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨c, p⟩ := p; obtain ⟨d, q⟩ := q
        exact ⟨c + d, fun x x' e => by simp [p x x' e, q x x' e]⟩
      | smul o _ _ p =>
        obtain ⟨c, p⟩ := p
        exact ⟨(o : Ql l) • c, fun x x' e => by rw [map_smul, map_smul, p x x' e]; rfl⟩
    obtain ⟨c, hc⟩ := this _ (i3 (φ r))
    refine ⟨((l : Ql l) ^ b)⁻¹ • c, fun x σ p => ?_⟩
    obtain ⟨x', e⟩ := i4 x
    have := hr (x'.comp φ) σ fun g hg => by
      rw [← p g hg]
      ext i j
      have := congrArg (fun M => M.val i j) (hφ g hg)
      exact (congrArg x' this).trans (e _)
    rw [map_smul, ← hc x x' e, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (l_pow_ne b)]
    exact this
  · let F : Ql l ⊗[OE E] R.R → Rep n (Ol l) → Ql l := fun c σ =>
      if h : ∃ x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ then bar h.choose c else 0
    have hF : ∀ c (x : R.R →ₐ[OE E] Ql l) σ, IsPt H ρ (x : R.R →+* Ql l) σ → F c σ = bar x c :=
      fun c x σ p => by
        have h : ∃ x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ := ⟨x, p⟩
        simp only [F, dif_pos h]
        rw [a.pt_uniq fd hH.1 u h.choose_spec p fun _ _ => rfl]
    refine ⟨F c, ?_, hF c⟩
    induction c using TensorProduct.inductionOn with
    | add c d p q => convert p.add q using 1; ext σ; simp only [F, Pi.add_apply]; split_ifs <;> simp
    | tmul q r =>
      have : Reg H ρb (F (1 ⊗ₜ r)) := ⟨E, fd, fun E' h fd' R' ρ' u' => by
        obtain ⟨φ, φ1, -, φ3⟩ := a.ext h fd hH.1 u R'.complete R'.lam u'.1
        refine ⟨0, φ r, fun x σ p => ?_⟩
        rw [hF _ (resPt h φ φ1 x) σ fun g hg => by
          rw [← p g hg, push, push, ← φ3 g hg]; ext i j; rfl]
        simp [bar_tmul, resPt]⟩
      convert (Reg.const q).mul this using 1
      ext σ
      simp only [F, Pi.mul_apply]; split_ifs <;> simp [bar_tmul]

end LocalLiftingRing
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n n' : ℕ} {E E' : Cf l} {H H' : Subgroup G} {ρb : Rep n (kl l)}

lemma bar_comp {A B : Type} [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra (OE E) B]
    (π : A →ₐ[OE E] B) (x : B →ₐ[OE E] Ql l) (c) :
    bar (x.comp π) c = bar x (Algebra.TensorProduct.map (AlgHom.id (Ql l) (Ql l)) π c) := by
  induction c using TensorProduct.inductionOn with
  | add c d p q => simp [p, q]
  | tmul q r => simp [bar_tmul]

lemma desc_pt {A B : Type} [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra (OE E) B]
    (π : A →ₐ[OE E] B) (s : Function.Surjective π) (x : A →ₐ[OE E] Ql l)
    (h : RingHom.ker π ≤ RingHom.ker x) : ∃ y : B →ₐ[OE E] Ql l, y.comp π = x := by
  refine ⟨(Ideal.Quotient.liftₐ _ x h).comp (Ideal.quotientKerAlgEquivOfSurjective s).symm, ?_⟩
  ext a
  have : (Ideal.quotientKerAlgEquivOfSurjective s).symm (π a) = Ideal.Quotient.mk _ a :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  simp [this]
  rfl

lemma Alg.bridge0 (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} {ρ₁ ρ₂ : Rep n (Ol l)}
    (fd : FiniteDimensional ℚ_[l] E) (hH : Good l H) (u : IsUniv E H (red ρ₁) R ρ)
    {A : Type} [CommRing A] [Algebra (OE E) A] (π : R.R →ₐ[OE E] A) (s : Function.Surjective π)
    {S : Rep n (Ol l) → Prop} (hS : ∀ (x : R.R →ₐ[OE E] Ql l) σ, IsPt H ρ (x : R.R →+* Ql l) σ →
      (RingHom.ker π ≤ RingHom.ker x ↔ S σ)) :
    (∃ x₁ x₂ : A →ₐ[OE E] Ql l, IsPt H ρ (x₁.comp π : R.R →+* Ql l) ρ₁ ∧
      IsPt H ρ (x₂.comp π : R.R →+* Ql l) ρ₂ ∧ OnComp x₁ x₂) ↔ Conn H S ρ₁ ρ₂ := by
  obtain ⟨r1, r2, r3⟩ := regIff a l n E H _ R ρ fd hH u
  let m := Algebra.TensorProduct.map (AlgHom.id (Ql l) (Ql l)) π
  constructor
  · rintro ⟨x₁, x₂, p₁, p₂, 𝔭, h, h₁, h₂⟩
    have := h.1.1
    refine ⟨{σ | ∃ x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ ∧
      𝔭.comap m ≤ RingHom.ker (bar x)}, ?_, ?_, fun f g hf hg e => ?_,
      ⟨_, p₁, fun c hc => (bar_comp π x₁ c).trans (h₁ hc)⟩,
      ⟨_, p₂, fun c hc => (bar_comp π x₂ c).trans (h₂ hc)⟩⟩
    · rintro σ ⟨x, p, -⟩; exact a.pt_lift fd u.1 p
    · rintro σ ⟨x, p, q⟩
      refine (hS x σ p).1 fun r hr => ?_
      have : (1 : Ql l) ⊗ₜ r ∈ 𝔭.comap m := by
        simp [m, Ideal.mem_comap, (RingHom.mem_ker.1 hr : π r = 0)]
      simpa [RingHom.mem_ker, bar_tmul] using q this
    · obtain ⟨c, hc⟩ := r2 f hf
      obtain ⟨d, hd⟩ := r2 g hg
      have : c * d ∈ 𝔭.comap m := by
        by_contra z
        obtain ⟨x, x1, x2⟩ := (a.dens l E R fd).2 _ inferInstance _ z
        obtain ⟨σ, p⟩ := ((a.ptInt l E R x fd).2.2 n H _ ρ u.1).1
        exact x2 (by rw [map_mul, ← hc x σ p, ← hd x σ p]; exact e σ ⟨x, p, x1⟩)
      exact (Ideal.IsPrime.mem_or_mem inferInstance this).imp
        (fun z σ ⟨x, p, q⟩ => (hc x σ p).trans (q z)) fun z σ ⟨x, p, q⟩ => (hd x σ p).trans (q z)
  · rintro ⟨Z, z1, z2, z3, z4, z5⟩
    have : ∀ σ ∈ Z, ∃ y : A →ₐ[OE E] Ql l, IsPt H ρ (y.comp π : R.R →+* Ql l) σ := fun σ h => by
      obtain ⟨x, p, -⟩ := r1 σ (z1 h)
      obtain ⟨y, rfl⟩ := desc_pt π s x ((hS x σ p).2 (z2 σ h))
      exact ⟨y, p⟩
    choose y hy using this
    let 𝔮 : Ideal (Ql l ⊗[OE E] A) := ⨅ (σ) (h : σ ∈ Z), RingHom.ker (bar (y σ h))
    have mem : ∀ c, c ∈ 𝔮 ↔ ∀ σ h, bar (y σ h) c = 0 := fun c => by simp [𝔮, RingHom.mem_ker]
    have ms : Function.Surjective m :=
      Algebra.TensorProduct.map_surjective _ _ Function.surjective_id s
    have : 𝔮.IsPrime := ⟨fun t => by simpa using (mem 1).1 (t ▸ trivial) _ z4, fun {c d} h => by
      obtain ⟨c, rfl⟩ := ms c
      obtain ⟨d, rfl⟩ := ms d
      obtain ⟨f, f1, f2⟩ := r3 c
      obtain ⟨g, g1, g2⟩ := r3 d
      have F := fun σ h => (f2 _ σ (hy σ h)).trans (bar_comp π _ c)
      have G := fun σ h => (g2 _ σ (hy σ h)).trans (bar_comp π _ d)
      exact (z3 f g f1 g1 fun σ t => by rw [F σ t, G σ t, ← map_mul]; exact (mem _).1 h σ t).imp
        (fun z => (mem _).2 fun σ t => (F σ t).symm.trans (z σ t))
        fun z => (mem _).2 fun σ t => (G σ t).symm.trans (z σ t)⟩
    obtain ⟨𝔭, p1, p2⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := 𝔮) bot_le
    exact ⟨y _ z4, y _ z5, hy _ _, hy _ _, 𝔭, p1, fun c h => (mem c).1 (p2 h) _ _,
      fun c h => (mem c).1 (p2 h) _ _⟩

theorem bridge (a : Alg) : T.Bridge := by
  intro l n _ E H ρ₁ ρ₂ R ρ fd hH u
  refine ⟨a.bridge0 fd hH u (AlgHom.id _ _) Function.surjective_id fun x σ _ => ?_,
    a.bridge0 fd hH u (Ideal.Quotient.mkₐ _ _) Ideal.Quotient.mk_surjective fun x σ _ => ?_,
    fun S I q => a.bridge0 fd hH u (Ideal.Quotient.mkₐ _ I) Ideal.Quotient.mk_surjective
      fun x σ p => ?_⟩
  · exact iff_true_intro fun r hr => by rw [show r = 0 from hr]; exact zero_mem _
  · refine iff_true_intro ((Ideal.mk_ker (I := Ifl l R.R)).le.trans (sInf_le ⟨?_, fun r hr => ?_⟩))
    · have := RingHom.ker_isPrime x
      infer_instance
    · rw [RingHom.mem_ker, map_mul, map_natCast] at hr
      exact (mul_eq_zero.1 hr).resolve_left norm_natCast_lt_one_and_ne_zero.2
  · rw [← q.pts x σ p]
    exact Iff.of_eq (congrArg (· ≤ _) (Ideal.mk_ker (I := I)))

lemma Alg.op (a : Alg) (hH' : Good l H') {ρb' : Rep n' (kl l)} (T : Rep n (Ol l) → Rep n' (Ol l))
    (fd : FiniteDimensional ℚ_[l] E)
    (hT : ∀ (A : Type) [CommRing A] (j : OE E →+* A) (𝔞 : Ideal A) (ρ : Rep n A), IsHom H ρ →
      Cont H 𝔞 ρ → (∀ o : OE E, ‖(o : Ql l)‖ < 1 → j o ∈ 𝔞) → ∃ ρ' : Rep n' A, IsHom H' ρ' ∧
      Cont H' 𝔞 ρ' ∧ (∀ π : A →+* kl l, π.comp j = rs E → (∀ g ∈ H, push π ρ g = ρb g) →
        ∀ g ∈ H', push π ρ' g = ρb' g) ∧
      ∀ (x : A →+* Ql l) σ, x.comp j = (OE E).subtype → IsPt H ρ x σ → IsPt H' ρ' x (T σ))
    {f} (hf : Reg H' ρb' f) : Reg H ρb fun σ => f (T σ) := by
  obtain ⟨E₀, f₀, h⟩ := hf
  refine ⟨E ⊔ E₀, fd_sup' fd f₀, fun E' le fd' R ρ u => ?_⟩
  obtain ⟨π, h1, h2⟩ := R.exists_res
  obtain ⟨ρ', p1, p2, p3, p4⟩ := hT R.R ((algebraMap _ _).comp (inc (le_sup_left.trans le))) _ ρ
    u.1.hom u.1.cont fun o ho => R.lam _ ho
  have L : IsLift E' H' ρb' _ ρ' := (isLift_iff h1 h2).2 ⟨p1, p2, p3 π
    (RingHom.ext fun o => h1 _) ((isLift_iff h1 h2).1 u.1).2.2⟩
  obtain ⟨R', ρ'', u'⟩ := a.univEx l n' E' H' ρb' fd' hH' L.over
  obtain ⟨b, r, hr⟩ := h E' (le_sup_right.trans le) fd' R' ρ'' u'
  obtain ⟨φ, hφ, -⟩ := u'.2 R ρ' L
  refine ⟨b, φ r, fun x σ p => hr (x.comp φ) _ fun g hg => ?_⟩
  rw [← p4 x σ (RingHom.ext fun o => x.commutes _) p g hg, push, push, ← hφ g hg]
  ext i j; rfl

lemma one_mod {A : Type} [CommRing A] (J : Ideal A) (M : GL (Fin n) A) :
    (∀ i j, (M.val - 1) i j ∈ J) ↔ Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) M = 1 := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub, sub_eq_zero]
  simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk J)]

lemma gl_over (X : GL (Fin n) (Ol l)) : ∃ (E : Cf l) (Y : GL (Fin n) (OE E)),
    FiniteDimensional ℚ_[l] E ∧ Matrix.GeneralLinearGroup.map (coefficientRingInclusion₂ E) Y = X := by
  let s : Set (Ql l) := Set.range (fun p : Fin n × Fin n => (X.val p.1 p.2 : Ql l)) ∪
    Set.range fun p : Fin n × Fin n => (X⁻¹.val p.1 p.2 : Ql l)
  have : Finite s := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  let E := IntermediateField.adjoin ℚ_[l] s
  have inj : Function.Injective ((coefficientRingInclusion₂ E).mapMatrix (m := Fin n)) :=
    Matrix.map_injective (Subring.inclusion_injective _)
  let A : Matrix (Fin n) (Fin n) (OE E) := fun i j =>
    ⟨X.val i j, IntermediateField.subset_adjoin _ _ (.inl ⟨(i, j), rfl⟩), (X.val i j).2⟩
  let B : Matrix (Fin n) (Fin n) (OE E) := fun i j =>
    ⟨X⁻¹.val i j, IntermediateField.subset_adjoin _ _ (.inr ⟨(i, j), rfl⟩), (X⁻¹.val i j).2⟩
  have a : (coefficientRingInclusion₂ E).mapMatrix A = X.val := rfl
  have b : (coefficientRingInclusion₂ E).mapMatrix B = X⁻¹.val := rfl
  exact ⟨E, ⟨A, B, inj (by rw [map_mul, a, b, map_one]; simp),
    inj (by rw [map_mul, a, b, map_one]; simp)⟩, IntermediateField.finiteDimensional_adjoin
      fun x _ => Algebra.IsIntegral.isIntegral x, Units.ext a⟩

lemma map_map' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (f' : B →+* C)
    (M : GL (Fin n) A) : Matrix.GeneralLinearGroup.map f' (Matrix.GeneralLinearGroup.map f M) =
    Matrix.GeneralLinearGroup.map (f'.comp f) M := by ext i j; rfl
lemma coefficientResidue_eq_comp : rs E = (residue (Ol l)).comp (coefficientRingInclusion₂ E) := rfl
lemma sub_comp : (OE E).subtype = (algebraMap (Ol l) (Ql l)).comp (coefficientRingInclusion₂ E) := rfl
lemma map_dual {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep n A) (g : G) :
    Matrix.GeneralLinearGroup.map f (dual ρ g) = dual (push f ρ) g := by ext i j; rfl
lemma dual_congr {A : Type} [CommRing A] {ρ ρ' : Rep n A} {g g' : G} (h : ρ g = ρ' g') :
    dual ρ g = dual ρ' g' := by ext i j; simp [dual, h]
lemma dual_one {A : Type} [CommRing A] {ρ : Rep n A} {g : G} (h : ρ g = 1) : dual ρ g = 1 := by
  ext i j; simp [dual, h]
lemma IsHom.dual {A : Type} [CommRing A] {ρ : Rep n A} (h : IsHom H ρ) : IsHom H (dual ρ) :=
  fun a ha b hb => Units.ext (by simp [LocalLiftingRing.dual, h a ha b hb, Matrix.transpose_mul])

theorem ops (a : Alg) : T.Ops := by
  intro l n _ H H' hH hH' ρ₀ r₀
  refine ⟨fun X s hs f hf => ?_, fun w hw f => ?_, fun θ hθ f hf => ?_⟩
  · obtain ⟨E, Y, fd, rfl⟩ := gl_over X
    refine a.op hH' (fun σ => cj _ fun g => σ (s⁻¹ * g * s)) fd (fun A _ j 𝔞 ρ h c _ =>
      ⟨cj (Matrix.GeneralLinearGroup.map j Y) fun g => ρ (s⁻¹ * g * s), fun x hx y hy => ?_,
        fun N => ?_, fun π e p g hg => ?_, fun x σ e p g hg => ?_⟩) hf
    · simp only [cj]
      rw [show s⁻¹ * (x * y) * s = s⁻¹ * x * s * (s⁻¹ * y * s) by group, h _ (hs x hx) _ (hs y hy)]
      group
    · obtain ⟨U, hU, c⟩ := c N
      refine ⟨(fun g => s⁻¹ * g * s) ⁻¹' U, ContinuousAt.preimage_mem_nhds (by fun_prop)
        (by simpa using hU), fun g x y => (one_mod _ _).2 ?_⟩
      simp only [cj, map_mul, (one_mod _ _).1 (c _ x (hs g y)), map_inv, mul_one, mul_inv_cancel]
    · have := p _ (hs g hg)
      simp only [push, cj, red, map_mul, map_inv, map_map', e, coefficientResidue_eq_comp] at this ⊢
      rw [this]
    · have := p _ (hs g hg)
      simp only [push, cj, gen, map_mul, map_inv, map_map', e, sub_comp] at this ⊢
      rw [this]
  · obtain ⟨E, fd, e⟩ := a.defFld l n H w hH hw
    obtain ⟨wE, w1, w2, w3⟩ := a.lift_self fd hw e
    have k : ∀ {A B : Type} [CommRing A] [CommRing B] (j : OE E →+* A) (π : A →+* B)
        (t : Ol l →+* B), π.comp j = t.comp (coefficientRingInclusion₂ E) → ∀ g ∈ H,
        Matrix.GeneralLinearGroup.map π (push j wE g) = Matrix.GeneralLinearGroup.map t (w g) :=
      fun j π t e g hg => by rw [← w1 g hg, push, push, map_map', map_map', e]
    have ct : ∀ {A : Type} [CommRing A] {𝔞 : Ideal A} {u v : Rep n A}, Cont H 𝔞 u → Cont H 𝔞 v →
        Cont H 𝔞 (tens u v) := fun c d N => by
      obtain ⟨U, hU, c⟩ := c N
      obtain ⟨V, hV, d⟩ := d N
      refine ⟨U ∩ V, Filter.inter_mem hU hV, fun g x y => (one_mod _ _).2 ?_⟩
      rw [tens, map_kroneckerGL, (one_mod _ _).1 (c g x.1 y), (one_mod _ _).1 (d g x.2 y), kroneckerGL_one₂]
    have cw := fun {A : Type} [CommRing A] (j : OE E →+* A) (𝔞 : Ideal A)
      (h : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → j o ∈ 𝔞) =>
        Cont.push j (fun o ho => h o ((a.self_mem fd o).1 ho)) w3
    refine ⟨a.op hH (fun σ => tens σ w) fd fun A _ j 𝔞 ρ h c lam => ⟨tens ρ (push j wE),
      TensorProductLifting.IsHom.tens h (IsHom.isHom_push₂ j w2), ct c (cw j 𝔞 lam), fun π e p g hg => ?_, fun x σ e p g hg => ?_⟩,
      a.op hH (fun σ => tens w σ) fd fun A _ j 𝔞 ρ h c lam => ⟨tens (push j wE) ρ,
      TensorProductLifting.IsHom.tens (IsHom.isHom_push₂ j w2) h, ct (cw j 𝔞 lam) c, fun π e p g hg => ?_, fun x σ e p g hg => ?_⟩⟩
    · rw [red_tens, push, tens, map_kroneckerGL, k j π _ e g hg, tens, ← p g hg]; rfl
    · rw [gen_tens, push, tens, map_kroneckerGL, k j x _ (e.trans sub_comp) g hg, tens, ← p g hg]; rfl
    · rw [red_tens, push, tens, map_kroneckerGL, k j π _ e g hg, tens, ← p g hg]; rfl
    · rw [gen_tens, push, tens, map_kroneckerGL, k j x _ (e.trans sub_comp) g hg, tens, ← p g hg]; rfl
  · obtain ⟨E, fd, e⟩ := a.defFld l n H _ hH hθ
    obtain ⟨wE, w1, w2, w3⟩ := a.lift_self fd hθ e
    have k : ∀ {A B : Type} [CommRing A] [CommRing B] (j : OE E →+* A) (π : A →+* B)
        (t : Ol l →+* B), π.comp j = t.comp (coefficientRingInclusion₂ E) → ∀ g ∈ H,
        Matrix.GeneralLinearGroup.map π (push j wE g) =
          Matrix.GeneralLinearGroup.map t (dg (fun _ => θ) g) :=
      fun j π t e g hg => by rw [← w1 g hg, push, push, map_map', map_map', e]
    refine a.op hH (fun σ => tw (dual σ) θ) fd (fun A _ j 𝔞 ρ h c lam =>
      ⟨fun g => push j wE g * dual ρ g, fun x hx y hy => ?_, fun N => ?_, fun π e p g hg => ?_,
        fun x σ e p g hg => ?_⟩) hf
    · have inj : Function.Injective (coefficientRingInclusion₂ E) := Subring.inclusion_injective _
      have v : ∀ i k, coefficientRingInclusion₂ E ((wE y).val i k) = Matrix.diagonal (fun _ => (θ y : Ol l)) i k :=
        fun i k => congrArg (fun M => M.val i k) (w1 y hy)
      have cm : ∀ Y : GL (Fin n) A, Y * push j wE y = push j wE y * Y := fun Y => by
        ext i k
        have d : (wE y).val = Matrix.diagonal fun _ => (wE y).val i i := by
          ext b c
          refine congrArg _ (inj ?_)
          rw [v]; by_cases b = c <;> simp [*]
        have : (push j wE y).val = Matrix.diagonal fun _ => j ((wE y).val i i) := by
          change (wE y).val.map j = _
          rw [d, Matrix.diagonal_map (map_zero j)]; simp
        simp [this, mul_comm]
      simp only [IsHom.isHom_push₂ j w2 x hx y hy, IsHom.dual h x hx y hy, mul_assoc]
      rw [← mul_assoc (dual ρ x), cm, mul_assoc]
    · obtain ⟨U, hU, c⟩ := c N
      obtain ⟨V, hV, d⟩ := Cont.push j (fun o ho => lam o ((a.self_mem fd o).1 ho)) w3 N
      refine ⟨U ∩ V, Filter.inter_mem hU hV, fun g x y => (one_mod _ _).2 ?_⟩
      rw [map_mul, (one_mod _ _).1 (d g x.2 y), map_dual, dual_one ((one_mod _ _).1 (c g x.1 y)),
        one_mul]
    · rw [push, map_mul, k j π _ e g hg, map_dual, dual_congr (p g hg), red, tw, map_mul, map_dual]
      rfl
    · rw [push, map_mul, k j x _ (e.trans sub_comp) g hg, map_dual, dual_congr (p g hg), gen, tw, map_mul, map_dual]
      rfl

end LocalLiftingRing
end
section

open scoped TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n n' : ℕ} {E E' : Cf l} {H H' : Subgroup G}
  {ρb ρb' : Rep n (kl l)} {S S' : Rep n (Ol l) → Prop} {ρ₁ ρ₂ : Rep n (Ol l)}

lemma IsLift.congr {A : Type} [CommRing A] [Algebra (OE E) A] {𝔞 : Ideal A} {ρ : Rep n A}
    (h : IsLift E H ρb 𝔞 ρ) (e : ∀ g ∈ H, ρb g = ρb' g) : IsLift E H ρb' 𝔞 ρ :=
  ⟨h.hom, h.cont, fun g hg i j => e g hg ▸ h.red g hg i j⟩
lemma IsUniv.congr {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (h : IsUniv E H ρb R ρ)
    (e : ∀ g ∈ H, ρb g = ρb' g) : IsUniv E H ρb' R ρ :=
  ⟨h.1.congr e, fun A σ s => h.2 A σ (s.congr fun g hg => (e g hg).symm)⟩
lemma Reg.congr {f} (h : Reg H ρb f) (e : ∀ g ∈ H, ρb g = ρb' g) : Reg H ρb' f :=
  h.imp fun _ h => ⟨h.1, fun E a b R ρ u => h.2 E a b R ρ (u.congr fun g hg => (e g hg).symm)⟩
lemma Irred.congr {Z} (h : Irred H ρb Z) (e : ∀ g ∈ H, ρb g = ρb' g) : Irred H ρb' Z :=
  fun f g a b => h f g (a.congr fun g hg => (e g hg).symm) (b.congr fun g hg => (e g hg).symm)
lemma lifts_congr {σ} (h : σ ∈ Lifts H ρb) (e : ∀ g ∈ H, ρb g = ρb' g) : σ ∈ Lifts H ρb' :=
  ⟨h.1, fun g hg => (h.2 g hg).trans (e g hg)⟩
lemma Conn.of {Z} (h1 : Z ⊆ Lifts H ρb) (h2 : ∀ σ ∈ Z, S σ) (h3 : Irred H ρb Z) (a : ρ₁ ∈ Z)
    (b : ρ₂ ∈ Z) : Conn H S ρ₁ ρ₂ :=
  have e := fun g hg => ((h1 a).2 g hg).symm
  ⟨Z, fun _ x => lifts_congr (h1 x) e, h2, h3.congr e, a, b⟩
lemma Conn.symm (h : Conn H S ρ₁ ρ₂) : Conn H S ρ₂ ρ₁ :=
  let ⟨_, a, b, c, d, e⟩ := h; .of a b c e d
lemma Conn.rep₁ (h : Conn H S ρ₁ ρ₂) : IsRep H ρ₁ := let ⟨_, a, _, _, d, _⟩ := h; (a d).1
lemma Conn.rep₂ (h : Conn H S ρ₁ ρ₂) : IsRep H ρ₂ := h.symm.rep₁
lemma Conn.S₁ (h : Conn H S ρ₁ ρ₂) : S ρ₁ := let ⟨_, _, b, _, d, _⟩ := h; b _ d
lemma Conn.S₂ (h : Conn H S ρ₁ ρ₂) : S ρ₂ := h.symm.S₁
lemma Conn.red_eq (h : Conn H S ρ₁ ρ₂) : ∀ g ∈ H, red ρ₂ g = red ρ₁ g :=
  let ⟨_, a, _, _, _, e⟩ := h; (a e).2
lemma Conn.mono (h : Conn H S ρ₁ ρ₂) (m : ∀ σ, IsRep H σ → S σ → S' σ) : Conn H S' ρ₁ ρ₂ :=
  let ⟨Z, a, b, c⟩ := h; ⟨Z, a, fun σ x => m σ (a x).1 (b σ x), c⟩
lemma Conn.refl (h : IsRep H ρ₁) (s : S ρ₁) : Conn H S ρ₁ ρ₁ :=
  ⟨{ρ₁}, by rintro _ rfl; exact ⟨h, fun _ _ => rfl⟩, by simpa, fun f g _ _ => by simp, rfl, rfl⟩
lemma Conn.map (h : Conn H S ρ₁ ρ₂) (T : Rep n (Ol l) → Rep n' (Ol l))
    {S' : Rep n' (Ol l) → Prop} (r : ∀ f, Reg H' (red (T ρ₁)) f → Reg H (red ρ₁) fun σ => f (T σ))
    (t : ∀ σ ∈ Lifts H (red ρ₁), S σ → T σ ∈ Lifts H' (red (T ρ₁)) ∧ S' (T σ)) :
    Conn H' S' (T ρ₁) (T ρ₂) := by
  obtain ⟨Z, a, b, c, d, e⟩ := h
  refine ⟨T '' Z, ?_, ?_, fun f g x y z => ?_, ⟨_, d, rfl⟩, ⟨_, e, rfl⟩⟩
  · rintro _ ⟨σ, x, rfl⟩; exact (t σ (a x) (b σ x)).1
  · rintro _ ⟨σ, x, rfl⟩; exact (t σ (a x) (b σ x)).2
  · simpa using c _ _ (r f x) (r g y) (by simpa using z)
lemma Conn.congr (a : Alg) (hH : Good l H) (h : Conn H S ρ₁ ρ₂) {σ₁ σ₂ : Rep n (Ol l)}
    (e₁ : ∀ g ∈ H, σ₁ g = ρ₁ g) (e₂ : ∀ g ∈ H, σ₂ g = ρ₂ g) (s₁ : S σ₁) (s₂ : S σ₂) :
    Conn H S σ₁ σ₂ := by
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := h
  refine .of (ρb := red ρ₁) (Z := {σ | S σ ∧ ∃ σ₀ ∈ Z, ∀ g ∈ H, σ g = σ₀ g}) ?_ (fun _ h => h.1)
    (fun f g x y z => ?_) ⟨s₁, _, z4, e₁⟩ ⟨s₂, _, z5, e₂⟩
  · rintro σ ⟨-, σ₀, p, q⟩
    exact ⟨TensorProductLifting.IsRep.congr (z1 p).1 q, fun g hg => by rw [← (z1 p).2 g hg, red, red, q g hg]⟩
  · exact (z3 f g x y fun σ p => z σ ⟨z2 σ p, σ, p, fun _ _ => rfl⟩).imp
      (fun w σ ⟨_, σ₀, p, q⟩ => (a.reg_ext hH x (z1 p) fun g hg => (q g hg).symm).symm.trans (w _ p))
      fun w σ ⟨_, σ₀, p, q⟩ => (a.reg_ext hH y (z1 p) fun g hg => (q g hg).symm).symm.trans (w _ p)

lemma isRep_move {σ : Rep n (Ol l)} (h : IsRep H σ) (X : GL (Fin n) (Ol l)) {s : G}
    (hs : ∀ g ∈ H', s⁻¹ * g * s ∈ H) : IsRep H' (cj X fun g => σ (s⁻¹ * g * s)) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · simp only [cj]
    rw [show s⁻¹ * (x * y) * s = s⁻¹ * x * s * (s⁻¹ * y * s) by group, h.1 _ (hs x hx) _ (hs y hy)]
    group
  · simp only [gen, cj, map_mul, Units.val_mul]
    exact (continuousOn_const.mul (h.2.comp (f := fun g => s⁻¹ * g * s) (by fun_prop) hs)).mul
      continuousOn_const
lemma isRep_conjRep₂ {σ : Rep n (Ol l)} (h : IsRep H σ) (X : GL (Fin n) (Ol l)) : IsRep H (cj X σ) := by
  simpa using isRep_move (H' := H) h X (s := 1) (by simp)
lemma conjRep_conjRep₂ {A : Type} [CommRing A] (X Y : GL (Fin n) A) (σ : Rep n A) :
    cj X (cj Y σ) = cj (X * Y) σ := by funext g; simp only [cj]; group
lemma conjRep_one₂ {A : Type} [CommRing A] (σ : Rep n A) : cj 1 σ = σ := by funext g; simp [cj]
lemma isRep_of_conjRep {σ : Rep n (Ol l)} {X : GL (Fin n) (Ol l)} (h : IsRep H (cj X σ)) : IsRep H σ := by
  simpa [conjRep_conjRep₂, conjRep_one₂] using isRep_conjRep₂ h X⁻¹
lemma iso_conjRep₂ {A : Type} [CommRing A] (X : GL (Fin n) A) (σ : Rep n A) : Iso H σ (cj X σ) :=
  ⟨X, fun _ _ => rfl⟩
lemma isRep_dual {σ : Rep n (Ol l)} (h : IsRep H σ) {θ : G → (Ol l)ˣ}
    (hθ : IsRep H (dg (n := n) fun _ => θ)) : IsRep H (tw (dual σ) θ) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · simp only [tw, hθ.1 x hx y hy, IsHom.dual h.1 x hx y hy, mul_assoc]
    rw [← mul_assoc (dual σ x), show dual σ x * dg (fun _ => θ) y = dg (fun _ => θ) y * dual σ x by
      ext i j; simp [diagonalCharacters_val₂, mul_comm], mul_assoc]
  · simp only [gen, tw, map_mul, Units.val_mul]
    refine hθ.2.mul (ContinuousOn.congr (f := fun g => ((gen σ g⁻¹).val).transpose) ?_ fun g hg => ?_)
    · exact (continuous_id.matrix_transpose).comp_continuousOn
        (h.2.comp continuous_inv.continuousOn fun g hg => inv_mem hg)
    · simp only [gen, h.1.inv hg]; rfl

theorem connOps (a : Alg) : T.ConnOps := by
  intro l n _ H H' hH hH' S ρ₁ ρ₂ c
  refine ⟨c.symm, fun X s S' σ₁ σ₂ hs m e₁ e₂ => ?_, fun S₂ S' w₁ w₂ d m => ?_, fun θ S' hθ m => ?_⟩
  · refine (c.map (fun σ => cj X fun g => σ (s⁻¹ * g * s))
      ((ops a l n H H' hH hH' ρ₁ c.rep₁).1 X s hs) fun σ x y => ⟨⟨isRep_move x.1 X hs, fun g hg => ?_⟩,
        m σ _ x.1 y fun _ _ => rfl⟩).congr a hH' e₁ e₂ (m _ _ c.rep₁ c.S₁ e₁) (m _ _ c.rep₂ c.S₂ e₂)
    have := x.2 _ (hs g hg)
    simp only [red, cj, map_mul] at this ⊢
    rw [this]
  · obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c
    obtain ⟨Y, y1, y2, y3, y4, y5⟩ := d
    have rd : ∀ σ ∈ Z, ∀ w ∈ Y, ∀ g ∈ H, red (tens σ w) g = red (tens ρ₁ w₁) g :=
      fun σ x w y g hg => by rw [red_tens, red_tens, tens, tens, (z1 x).2 g hg, (y1 y).2 g hg]
    refine ⟨{t | ∃ σ ∈ Z, ∃ w ∈ Y, t = tens σ w}, ?_, ?_, fun f g hf hg e => ?_,
      ⟨_, z4, _, y4, rfl⟩, ⟨_, z5, _, y5, rfl⟩⟩
    · rintro _ ⟨σ, x, w, y, rfl⟩; exact ⟨TensorProductLifting.IsRep.tens (z1 x).1 (y1 y).1, rd σ x w y⟩
    · rintro _ ⟨σ, x, w, y, rfl⟩; exact m σ w (z1 x).1 (y1 y).1 (z2 σ x) (y2 w y)
    · have L := fun f (hf : Reg H (red (tens ρ₁ w₁)) f) w (y : w ∈ Y) =>
        ((ops a l n H H hH hH ρ₁ (z1 z4).1).2.1 w (y1 y).1 f).1
          (hf.congr fun g hg => (rd _ z4 w y g hg).symm)
      have R := fun f (hf : Reg H (red (tens ρ₁ w₁)) f) σ (x : σ ∈ Z) =>
        ((ops a l n H H hH hH w₁ (y1 y4).1).2.1 σ (z1 x).1 f).2
          (hf.congr fun g hg => (rd σ x _ y4 g hg).symm)
      by_contra t
      push Not at t
      obtain ⟨⟨_, ⟨σ, x, w, y, rfl⟩, p⟩, _, ⟨σ', x', w', y', rfl⟩, q⟩ := t
      have : ∃ v ∈ Y, f (tens σ v) * g (tens σ' v) ≠ 0 := by
        by_contra t
        push Not at t
        exact (y3 _ _ (R f hf σ x) (R g hg σ' x') t).elim (fun z => p (z w y)) fun z => q (z w' y')
      obtain ⟨v, v1, v2⟩ := this
      exact (z3 _ _ (L f hf v v1) (L g hg v v1) fun τ t => e _ ⟨τ, t, v, v1, rfl⟩).elim
        (fun z => left_ne_zero_of_mul v2 (z σ x)) fun z => right_ne_zero_of_mul v2 (z σ' x')
  · refine c.map (fun σ => tw (dual σ) θ) ((ops a l n H H hH hH ρ₁ c.rep₁).2.2 θ hθ)
      fun σ x y => ⟨⟨isRep_dual x.1 hθ, fun g hg => ?_⟩, m σ x.1 y⟩
    simp only [red, tw, map_mul, map_dual]
    exact congrArg _ (dual_congr (x.2 g hg))

lemma Large.mono {k : Fld} {P : Ideal Zb} (h : Large E k P) (e : E ≤ E') : Large E' k P :=
  fun j a b c => e (h j a b c)
lemma Laws.cj {D : PH} (L : Laws D) {k : Fld} {P : Ideal Zb} (t : At l k P) {σ σ' : Rep n (Ol l)}
    (r : IsRep (loc k P) σ) (r' : IsRep (loc k P) σ') (e : Iso (loc k P) (gen σ) (gen σ')) {k' h}
    (le : k ≤ k') (fd : FiniteDimensional ℚ k') (s : D.S k k' P h σ) : D.S k k' P h σ' :=
  have m : loc k' P ≤ loc k P := loc_mono le
  ⟨(L.res n l k k P σ σ' t t le_rfl r r' e).2 h s.1, (L.res n l k' k' P σ σ' ⟨fd, t.2⟩ ⟨fd, t.2⟩
    le_rfl (r.mono m) (r'.mono m) (e.mono m)).1 s.2⟩

theorem simIff (a : Alg) (gl : T.GoodLoc) (lg : T.LargeEx) {D : PH} (L : Laws D) (K : CrystallineQuotientRingExists D) :
    T.SimIff D := by
  intro n l _ k P ρ₁ ρ₂
  constructor
  · rintro ⟨fd, hP, r₁, r₂, h1, h2⟩
    have hH := gl l k P Fact.out fd hP
    refine ⟨fd, hP, ?_⟩
    by_cases hl : (l : Zb) ∈ P
    · obtain ⟨X, -, -, -, h, -, -, k', le, fd', E, R, ρ, I, fE, -, u, q, o⟩ := h2 hl
      exact ⟨X, fun x => (x hl).elim, fun _ => ⟨h, k', le, fd',
        ((bridge a l n E _ _ _ R ρ fE hH u).2.2 _ I q).1 o⟩⟩
    · obtain ⟨X, -, E, R, ρ, fE, u, o⟩ := h1 hl
      exact ⟨X, fun _ => (bridge a l n E _ _ _ R ρ fE hH u).1.1 o, fun x => (hl x).elim⟩
  · rintro ⟨fd, hP, X, h1, h2⟩
    have hH := gl l k P Fact.out fd hP
    have c : Conn (loc k P) (fun _ => True) ρ₁ (cj X ρ₂) := by
      by_cases hl : (l : Zb) ∈ P
      · obtain ⟨_, _, -, -, c⟩ := h2 hl; exact c.mono fun _ _ _ => trivial
      · exact h1 hl
    obtain ⟨E, fE, -, o⟩ := a.over_lift hH (σ := ρ₁) ⟨c.rep₁, fun _ _ => rfl⟩
    obtain ⟨E', fE', lE⟩ := lg l k P fd
    have f := fd_sup' fE fE'
    obtain ⟨R, ρ, u⟩ := a.univEx l n _ _ _ f hH (o.mono le_sup_left)
    have B := bridge a l n _ _ ρ₁ (cj X ρ₂) R ρ f hH u
    have r₂ := isRep_of_conjRep c.rep₂
    refine ⟨fd, hP, c.rep₁, r₂, fun _ => ⟨X, c.red_eq, _, R, ρ, f, u, B.1.2 c⟩, fun hl => ?_⟩
    obtain ⟨h, k', le, fd', d⟩ := h2 hl
    obtain ⟨I, q, -⟩ := K n l k P _ _ R ρ h fd hP hl f (lE.mono le_sup_right) u k' le fd'
    have s₂ := L.cj ⟨fd, hP, hl⟩ c.rep₂ r₂ (iso_conjRep₂ X ρ₂).symm.gen le fd' d.S₂
    exact ⟨X, c.red_eq, ⟨k', le, fd', d.S₁.2⟩, ⟨k', le, fd', s₂.2⟩, h, d.S₁.1, s₂.1, k', le, fd', _, R, ρ,
      I, f, lE.mono le_sup_right, u, q, (B.2.2 _ I q).2 d⟩

theorem crit (ff : T.FunFam) (gl : T.GoodLoc) {D : PH} (si : T.SimIff D) : T.Crit D := by
  intro n l _ k k' P h X 𝒜 ρb ρ t le fd dom cl F e s x x'
  have hH := gl l k P Fact.out t.1 t.2.1
  refine (si n l k P _ _).2 ⟨t.1, t.2.1, 1, fun z => (z t.2.2).elim, fun _ => ⟨h, k', le, fd, ?_⟩⟩
  rw [conjRep_one₂]
  refine .of (ρb := ρb) (Z := Set.range ρ) (by rintro _ ⟨y, rfl⟩; exact F.mem y)
    (by rintro _ ⟨y, rfl⟩; exact s y) (fun f g hf hg z => ?_) ⟨x, rfl⟩ ⟨x', rfl⟩
  have : (⟨_, ff l n _ ρb X 𝒜 ρ hH cl F e f hf⟩ * ⟨_, ff l n _ ρb X 𝒜 ρ hH cl F e g hg⟩ : 𝒜) = 0 :=
    Subtype.ext (funext fun y => by
      have := congrArg (algebraMap (Ql l) ℂ_[l]) (z _ ⟨y, rfl⟩)
      rw [map_mul, map_zero] at this
      exact this)
  have inj := (algebraMap (Ql l) ℂ_[l]).injective
  refine (mul_eq_zero.1 this).imp (fun w => ?_) fun w => ?_ <;> rintro _ ⟨y, rfl⟩ <;>
    exact inj ((congrFun (congrArg Subtype.val w) y).trans (map_zero _).symm)

end LocalLiftingRing
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting IsLocalRing Polynomial

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)}

lemma diag_of_eig {K : Type} [Field K] (M : Matrix (Fin n) (Fin n) K) {d : Fin n → K}
    (hd : Function.Injective d) (h : ∀ j, ∃ v ≠ 0, M *ᵥ v = d j • v) :
    ∃ X : GL (Fin n) K, X.val * M * X⁻¹.val = Matrix.diagonal d := by
  choose v v0 hv using h
  have li : LinearIndependent K v := Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) d hd v
    fun j => ⟨Module.End.mem_eigenspace_iff.2 (hv j), v0 j⟩
  let V : Matrix (Fin n) (Fin n) K := (Matrix.of v)ᵀ
  obtain ⟨Y, hY⟩ : IsUnit V := Matrix.linearIndependent_cols_iff_isUnit.1 li
  have : M * V = V * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrFun (hv j) i
  refine ⟨Y⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, hY, this, ← hY, ← mul_assoc, Units.inv_mul, one_mul]

lemma charpoly_conj {K : Type} [CommRing K] (X : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    (X.val * M * X⁻¹.val).charpoly = M.charpoly := by
  rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj X M

lemma eig_of_root {K : Type} [Field K] {M : Matrix (Fin n) (Fin n) K} {c : K}
    (h : M.charpoly.IsRoot c) : ∃ v ≠ 0, M *ᵥ v = c • v := by
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly] at h
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  exact ⟨v, hv.2, hv.apply_eq_smul⟩

lemma charpoly_unip {K : Type} [Field K] {M : Matrix (Fin n) (Fin n) K} (h : IsNilpotent (M - 1)) :
    M.charpoly = (X - 1) ^ n := by
  have h1 : (M - 1).charpoly = X ^ n := by
    simpa [sub_eq_zero] using (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  have := Matrix.charpoly_sub_scalar (M - 1) (-1)
  rw [h1] at this
  simpa [sub_eq_add_neg] using this

lemma st_e2 {K R : Type} [Field K] [Ring R] [Algebra K R] {q : ℕ} {Φ A B : R} (hB : Commute A B)
    (e1 : Φ * A = A * (q + A * B) * Φ) (i : ℕ) :
    ∃ C, Φ * A ^ i = ((q : K) ^ i • A ^ i + A ^ (i + 1) * C) * Φ := by
  have : ∃ C, Commute A C ∧ Φ * A ^ i = ((q : K) ^ i • A ^ i + A ^ (i + 1) * C) * Φ := by
    induction i with
    | zero => exact ⟨0, Commute.zero_right _, by simp⟩
    | succ i ih =>
      obtain ⟨C, c1, c2⟩ := ih
      refine ⟨(q : K) ^ i • B + (q : K) • C + C * A * B, ((hB.smul_right _).add_right
        (c1.smul_right _)).add_right ((c1.mul_right (Commute.refl A)).mul_right hB), ?_⟩
      rw [pow_succ A i, ← mul_assoc, c2, mul_assoc, e1, ← mul_assoc]
      congr 1
      have : (q : R) = (q : K) • 1 := by simp [Nat.cast_smul_eq_nsmul]
      have c3 : ∀ Y, C * (A * Y) = A * (C * Y) := fun Y => by rw [← mul_assoc, ← c1.eq, mul_assoc]
      simp only [this, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, pow_succ, mul_assoc,
        smul_add, smul_smul, c3, ← c1.eq]
      module
  exact this.imp fun _ h => h.2

lemma st_eig {K : Type} [Field K] {q : ℕ} {Φ : GL (Fin n) K} {A : Matrix (Fin n) (Fin n) K}
    (h1 : IsNilpotent A) (h2 : A ^ (n - 1) ≠ 0) {v y : Fin n → K} {c : K}
    (hv : ∀ x, ∃ (a : K) (y : Fin n → K), x = a • v + A *ᵥ y) (hc : Φ.val *ᵥ v = c • v + A *ᵥ y)
    (e2 : ∀ i : ℕ, ∃ C, Φ.val * A ^ i = ((q : K) ^ i • A ^ i + A ^ (i + 1) * C) * Φ.val) :
    ∀ i < n, ∃ w ≠ 0, Φ.val *ᵥ w = (c * q ^ i) • w := by
  have e3 : ∀ (i : ℕ) x, ∃ z, Φ.val *ᵥ (A ^ i *ᵥ x) - (c * q ^ i) • (A ^ i *ᵥ x) = A ^ (i + 1) *ᵥ z :=
    fun i x => by
      obtain ⟨a, w, rfl⟩ := hv x
      obtain ⟨C, h1⟩ := e2 i
      obtain ⟨C', h2⟩ := e2 (i + 1)
      refine ⟨a • ((q : K) ^ i • y + C *ᵥ (Φ.val *ᵥ v)) + ((q : K) ^ (i + 1) • (Φ.val *ᵥ w) +
        (A * C') *ᵥ (Φ.val *ᵥ w)) - (c * q ^ i) • w, ?_⟩
      have t1 : Φ.val *ᵥ (A ^ i *ᵥ v) = (q : K) ^ i • (c • A ^ i *ᵥ v + A ^ (i + 1) *ᵥ y) +
          A ^ (i + 1) *ᵥ (C *ᵥ (Φ.val *ᵥ v)) := by
        rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec]
        congr 2
        rw [hc, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, pow_succ]
      have t2 : Φ.val *ᵥ (A ^ (i + 1) *ᵥ w) = (q : K) ^ (i + 1) • A ^ (i + 1) *ᵥ (Φ.val *ᵥ w) +
          A ^ (i + 1) *ᵥ ((A * C') *ᵥ (Φ.val *ᵥ w)) := by
        rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_mulVec _ (A ^ (i + 1)) (A * C'), ← mul_assoc, ← pow_succ]
      have t3 : A ^ i *ᵥ (A *ᵥ w) = A ^ (i + 1) *ᵥ w := by rw [Matrix.mulVec_mulVec, pow_succ]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, t1, t2, t3]
      module
  have ne : ∀ i < n, ∃ x, ∀ z, A ^ i *ᵥ x ≠ A ^ (i + 1) *ᵥ z := fun i hi => by
    by_contra t
    push Not at t
    have : ∀ j x, ∃ z, A ^ i *ᵥ x = A ^ (i + j) *ᵥ z := fun j => by
      induction j with
      | zero => exact fun x => ⟨x, rfl⟩
      | succ j ih =>
        intro x
        obtain ⟨z, hz⟩ := ih x
        obtain ⟨z', hz'⟩ := t z
        exact ⟨z', by rw [hz, add_comm i j, pow_add, ← Matrix.mulVec_mulVec, hz', Matrix.mulVec_mulVec,
          ← pow_add]; congr 2; ring⟩
    obtain ⟨N, hN⟩ := h1
    have z : A ^ i = 0 := Matrix.toLin'.injective (LinearMap.ext fun x => by
      obtain ⟨z, hz⟩ := this N x
      rw [Matrix.toLin'_apply, hz, pow_add, hN]; simp)
    exact h2 (by rw [show n - 1 = i + (n - 1 - i) by omega, pow_add, z, zero_mul])
  have eig : ∀ i < n, ∃ w ≠ 0, Φ.val *ᵥ w = (c * q ^ i) • w := fun i hi => by
    let U := LinearMap.range (Matrix.toLin' (A ^ i))
    let F : Module.End K (Fin n → K) := Matrix.toLin' Φ.val - (c * q ^ i) • 1
    have m : ∀ x ∈ U, F x ∈ U := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := e3 i x
      exact ⟨A *ᵥ z, by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← pow_succ, ← hz]; rfl⟩
    by_contra t
    push Not at t
    have inj : Function.Injective (F.restrict m) := (injective_iff_map_eq_zero _).2 fun x hx =>
      Subtype.ext (by_contra fun x0 => t x x0 (sub_eq_zero.1 (by simpa [F] using congrArg Subtype.val hx)))
    obtain ⟨x, hx⟩ := ne i hi
    obtain ⟨⟨_, u, rfl⟩, hu⟩ := LinearMap.injective_iff_surjective.1 inj ⟨_, x, rfl⟩
    obtain ⟨z, hz⟩ := e3 i u
    exact hx z (by rw [← hz]; exact (congrArg Subtype.val hu).symm)
  exact eig

lemma st_charpoly {K : Type} [Field K] [CharZero K] {q : ℕ} (hq : 2 ≤ q) (Φ : GL (Fin n) K)
    {T : Matrix (Fin n) (Fin n) K} (h1 : IsNilpotent (T - 1)) (h2 : (T - 1) ^ (n - 1) ≠ 0)
    (h3 : Φ.val * T = T ^ q * Φ.val) : ∃ a : K,
      Φ⁻¹.val.charpoly = ∏ i : Fin n, (X - C (a * (q : K) ^ (i : ℕ))) := by
  let L := Matrix.toLinAlgEquiv' (R := K) (n := Fin n)
  obtain ⟨B, hB, h⟩ := ResidualImage.pow_sub_one_eq (T - 1) q
  rw [add_sub_cancel] at h
  set A := T - 1 with hA
  have e1 : Φ.val * A = A * (q + A * B) * Φ.val := by rw [← h, hA, mul_sub, h3, sub_mul]; simp
  have nA : IsNilpotent (L A) := h1.map L
  have rA : L A ^ (n - 1) ≠ 0 := fun z => h2 (L.injective (by rw [map_pow, z, map_zero]))
  obtain ⟨v, hv⟩ := ResidualImage.exists_cyc nA (by rwa [Module.finrank_fin_fun])
  have hv : ∀ x, ∃ (a : K) (y : Fin n → K), x = a • v + A *ᵥ y := hv
  obtain ⟨c, y, hc⟩ := hv (Φ.val *ᵥ v)
  have e2 := st_e2 (K := K) hB e1
  have eig := st_eig h1 h2 hv hc e2
  have inv : ∀ {μ : K} {w}, w ≠ 0 → Φ.val *ᵥ w = μ • w → μ ≠ 0 ∧ Φ⁻¹.val *ᵥ w = μ⁻¹ • w :=
    fun {μ w} w0 e => by
      have : w = μ • Φ⁻¹.val *ᵥ w := by
        rw [← Matrix.mulVec_smul, ← e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      have m0 : μ ≠ 0 := fun z => w0 (by rw [this, z, zero_smul])
      exact ⟨m0, by rw [eq_inv_smul_iff₀ m0, ← this]⟩
  have q0 : (q : K) ≠ 0 := by exact_mod_cast (by omega)
  obtain ⟨Y, hY⟩ := diag_of_eig Φ⁻¹.val (d := fun i => (c * q ^ (n - 1))⁻¹ * (q : K) ^ (i : ℕ))
    (fun i j e => by
      obtain ⟨w, w0, hw⟩ := eig (n - 1) (by have := i.2; omega)
      have := mul_left_cancel₀ (inv_ne_zero (inv w0 hw).1) e
      exact Fin.ext (Nat.pow_right_injective hq (by exact_mod_cast this)))
    fun i => by
      obtain ⟨w, w0, hw⟩ := eig (n - 1 - i) (by have := i.2; omega)
      refine ⟨w, w0, (inv w0 hw).2.trans ?_⟩
      have c0 := left_ne_zero_of_mul (inv w0 hw).1
      rw [show (q : K) ^ (n - 1) = q ^ (n - 1 - i) * q ^ (i : ℕ) by
        rw [← pow_add]; congr 1; have := i.2; omega]
      congr 1; field_simp
  exact ⟨_, by rw [← charpoly_conj Y, hY, Matrix.charpoly_diagonal]⟩

lemma eq_one_of {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) {M : GL (Fin n) (Ol l)} {b : ℕ}
    (h1 : Matrix.GeneralLinearGroup.map (residue (Ol l)) M ^ l ^ b = 1)
    (h2 : ∀ ε > (0 : ℝ), ∃ j : ℕ, ∀ i k, ‖((((M ^ p ^ j).val - 1) i k : Ol l) : Ql l)‖ < ε) : M = 1 := by
  have co : ∀ j, Nat.Coprime (p ^ j) (l ^ b) := fun j =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Fact.out).2 hpl)
  have r1 : Matrix.GeneralLinearGroup.map (residue (Ol l)) M = 1 := by
    obtain ⟨j, hj⟩ := h2 1 one_pos
    have : Matrix.GeneralLinearGroup.map (residue (Ol l)) M ^ p ^ j = 1 := by
      rw [← map_pow]
      generalize M ^ p ^ j = Y at hj
      ext i k
      have := res_zero (hj i k)
      rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
      simpa [Matrix.one_apply, apply_ite (residue (Ol l))] using this
    rw [← pow_one (Matrix.GeneralLinearGroup.map _ M), ← (co j).gcd_eq_one]
    exact pow_gcd_eq_one.2 ⟨this, h1⟩
  have r2 : (residue (Ol l)).mapMatrix M.val = 1 := congrArg Units.val r1
  ext i k
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε he => ?_))
  obtain ⟨j, hj⟩ := h2 ε he
  let S := ∑ i ∈ Finset.range (p ^ j), M.val ^ i
  have u : IsUnit S := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, map_sum]
    simp only [map_pow, r2, one_pow, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul (kl l), Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ ?_
    rw [Nat.cast_pow]
    refine pow_ne_zero _ fun z => ?_
    have l0 : (l : kl l) = 0 := by
      rw [← map_natCast (residue (Ol l))]; exact res_zero (by simpa using norm_natCast_lt_one_and_ne_zero.1)
    obtain ⟨x, y, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Fact.out).2 hpl)
    simpa [z, l0] using congrArg (Int.cast : ℤ → kl l) e)
  obtain ⟨S', hS⟩ := u.exists_right_inv
  have e : M.val - 1 = ((M ^ p ^ j).val - 1) * S' := by
    rw [Units.val_pow_eq_pow_val, ← mul_geom_sum, mul_assoc, hS, mul_one]
  have e' : (((M.val - 1) i k : Ol l) : Ql l) =
      ∑ t, ((((M ^ p ^ j).val - 1) i t : Ol l) : Ql l) * (S' t k : Ql l) := by
    rw [e, Matrix.mul_apply]; simp
  rw [zero_add]
  refine le_of_eq_of_le (congrArg norm e') (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg he.le
    fun t _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (S' t k).2)).trans (hj i t).le

lemma tame_rel (tm : T.Tm) {k : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {σ : Rep n (Ol l)} (r : IsRep (loc k P) σ) {g τ : G} {a b : ℕ} (hg : g ∈ loc k P)
    (ha : ∀ x : Zb, g • x - x ^ a ∈ P) (hτ : τ ∈ Ine P ⊓ Gal k)
    (h : red σ (g * τ * g⁻¹ * (τ ^ a)⁻¹) ^ l ^ b = 1) :
    (gen σ g).val * (gen σ τ).val = (gen σ τ).val ^ a * (gen σ g).val := by
  obtain ⟨p, hp, pP⟩ := exists_prime_under P
  have t : τ ∈ loc k P := ⟨Ine_le_Dec P hτ.1, hτ.2⟩
  have m1 := mul_mem (mul_mem hg t) (inv_mem hg)
  have m2 := inv_mem (pow_mem t a)
  have := eq_one_of hp (fun e => hl (by rwa [e] at pP)) h fun ε he => by
    obtain ⟨U, hU, c⟩ := IsRep.near r he
    obtain ⟨N, f, s⟩ := nhds_Gal hU
    obtain ⟨j, hj⟩ := (tm p P N hp hP pP f).1 g a hg.1 ha τ hτ.1
    refine ⟨j, fun i k => ?_⟩
    have := c _ (s hj) (pow_mem (mul_mem m1 m2) _) i k
    rw [gen, r.1.pow (mul_mem m1 m2)] at this
    generalize σ _ ^ p ^ j = Y at this ⊢
    convert this using 2
    by_cases e : i = k <;> simp [e]
  rw [r.1 _ m1 _ m2, r.1 _ (mul_mem hg t) _ (inv_mem hg), r.1 _ hg _ t, r.1.inv hg,
    r.1.inv (pow_mem t a), r.1.pow t, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  simp only [gen, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← map_mul, ← map_pow, this]

end LocalLiftingRing
end
