import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Standard
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A B O : Type} [CommRing W] [IsScal p W] (𝔣 : RankInduction₂.Frame W n S) [CommRing A] [CommRing B] [CommRing O]

set_option maxHeartbeats 800000 in
theorem of_selfNumbering [Algebra ℤ_[p] W] (dp : S.IsDeep) (𝓟 : ∀ (Λ : Type) [CommRing Λ] [IsCNL Λ] [Algebra W Λ] [Algebra ℤ_[p] Λ], Prop) (H : ∀ ν : Purity₃.NumberedSplittingAlgebra 𝔣, 𝓟 ν.Λ) : 𝓟 𝔣.Λ := by
  obtain ⟨Λ, _, _, _, _, _, back, ⟨e⟩⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : Algebra W Λ) (_ : Algebra ℤ_[p] Λ), IsLocalHom (algebraMap W Λ) ∧ (𝓟 Λ → 𝓟 𝔣.Λ) ∧ Nonempty (𝔣.Λ ≃ₐ[W] Λ) :=
    ⟨𝔣.Λ, inferInstance, inferInstance, inferInstance, inferInstance, local_C, id, ⟨.refl⟩⟩
  have m (k) : e (.X k) ∈ maximalIdeal Λ := fun u => X_mem k (.of_map e _ u)
  have no {k} (o : ∀ v i, 𝔣.var k ≠ .a v i) : ¬ ∃ x, ka 𝔣 x = k := by rintro ⟨x, rfl⟩; exact o _ _ (var_aIndex ..)
  obtain ⟨s, l, c, x, -⟩ := ps_ex (algebraMap W Λ) (extend (ka 𝔣) (fun x => (rt fun i => 1 + e (.X (ka 𝔣 (x.1, i)))).coeff x.2) fun k => e (.X k)) fun k => by
    obtain ⟨x, rfl⟩ | o := mem_range_ka_or_var_ne 𝔣 k
    · rw [(ka_injective₂ 𝔣).extend_apply]; exact coeff_rt_mem_maximalIdeal (fun _ => m _) _
    · rw [extend_apply' _ _ _ (no o)]; exact m k
  have h : IsSub 𝔣 e.toRingEquiv s := ⟨fun w => (e.commutes w).trans (c w).symm, fun k o => by rw [x, extend_apply' _ _ _ (no o)]; rfl,
    fun v => by simp only [x, (ka_injective₂ 𝔣).extend_apply]; exact qOf_coeff (isMonicOfDegree_rt _)⟩
  choose δ sm w g using fun i => exists_chr dp (p_of (algebraMap W Λ)) ((𝔣.y.map s).δ i) (fun a => by simpa only [map_sub, map_one] using! map_nonunit s _ (𝔣.small.δ i a))
    (fun v b => bif b then ((𝔣.y.map s).poly v).eval (e (.X (ka 𝔣 (v, i)))) else e (.X (ka 𝔣 (v, i)))) fun v b => by
      cases b
      · exact m _
      · rw [cond_true, ← RingHom.id_apply (Polynomial.eval _ _), map_poly]
        exact sum_mem fun j _ => Ideal.mul_mem_right _ _ (map_nonunit s _ (𝔣.small.η v j))
  have φ (i) (v : Tame S) : (δ i v.φ).1 = 1 + e (.X (ka 𝔣 (v, i))) := g i v false
  obtain ⟨oo, ho⟩ := exists_ringHom_limO s
  let _ := s.toAlgebra
  have : IsScalarTower W 𝔣.Λ Λ := .of_algebraMap_eq fun w => (c w).symm
  have : Module.Finite 𝔣.Λ Λ := h.spec.2.1
  have : Module.Flat 𝔣.Λ Λ := h.spec.2.2
  have : Module.Free 𝔣.Λ Λ := Module.free_of_flat_of_isLocalRing
  exact back (H {
    Λ, oo
    y := { 𝔣.y.map s with δ }
    small := ⟨sm, fun v i => map_nonunit s _ (𝔣.small.η v i)⟩
    nb := ⟨fun v => (y_s 𝔣 s v).trans (by simp only [h.q, sP_rt_eq_esym, φ]; rfl), fun v i => (g i v true).trans (by simp only [φ, add_sub_cancel_left]; rfl)⟩
    same := ⟨w, rfl, rfl⟩
    disc := ⟨e, fun k => ⟨fun v i k => by simp only [φ, add_sub_cancel_left, var_inj 𝔣 (k.trans (var_aIndex 𝔣 (v, i)).symm)], h.off k⟩⟩
    st j := ⟨Ideal.quotientMap _ s ((Ideal.pow_right_mono (map_nonunit s) _).trans (Ideal.le_comap_pow ..)), fun _ => rfl⟩
    ultrapowerMap_lim := (Sh.red_surjective _).forall.2 fun a => by rw [lim_red, ho, ← lim_red]; rfl } :)

theorem mem_of_vars {σ : Type} [Finite σ] [Algebra A B] [Module.Finite A B] (e : MvPowerSeries σ O ≃+* B) (D : Subalgebra A B) (c : ∀ w, e (.C w) ∈ D) (x : ∀ k, e (.X k) ∈ D) (b) : b ∈ D := by
  have fin : Module.Finite D B := .of_restrictScalars_finite A _ _
  have := Fintype.ofFinite σ
  have : (⊤ : Submodule D B) ≤ LinearMap.range (Algebra.linearMap D B) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot fin.1 le_rfl (e.surjective.forall.2 fun a _ => ?_)
    obtain ⟨q, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show a - .C a.constantCoeff ∈ Ideal.span (.range MvPowerSeries.X) by rw [← ker_constantCoeff]; simp)
    rw [eq_add_of_sub_eq' h.symm, map_add, map_sum]
    refine Submodule.add_mem_sup ⟨⟨_, c _⟩, rfl⟩ (sum_mem fun k _ => ?_)
    rw [mul_comm, map_mul]
    refine Submodule.smul_mem_smul (r := (⟨_, x k⟩ : D)) (Ideal.mem_jacobson_bot.2 fun y => (Algebra.IsIntegral.isLocalHom D B).1 _ (.of_map e.symm _ ?_)) trivial
    simp [MvPowerSeries.isUnit_iff_constantCoeff]
  obtain ⟨d, rfl⟩ := this (x := b) trivial
  exact d.2

theorem mem_of_roots (ν : Purity₃.NumberedSplittingAlgebra 𝔣) (D : Subring (OO ν.Λ)) (o : ∀ a, ν.oo a ∈ D) (r : ∀ (v : Tame S) i, Fr.const _ (ν.y.δ i v.φ).1 ∈ D) (b) : b ∈ D := by
  obtain ⟨e₀, e, -, -, φ, c, x, -⟩ := ν.exists_discs
  let _ := ν.oo.toAlgebra
  have : Module.Finite (OO 𝔣.Λ) (OO ν.Λ) := ν.finite_flat.2.1
  refine mem_of_vars (A := OO 𝔣.Λ) e ⟨D.toSubsemiring, o⟩ (fun w => by rw [c]; exact o _) (fun k => ?_) b
  obtain ⟨a, rfl⟩ | a := mem_range_ka_or_var_ne 𝔣 k
  · rw [eq_sub_of_add_eq' (φ a.1 a.2)]; exact D.sub_mem (r _ _) D.one_mem
  · rw [x k a]; exact o _
end RankInduction₂.NumberedRoots

namespace MC.MainConjecturePropagation.Stand
open IsLocalRing ArtinSoluble.CA RankInduction₂ RankInduction₂.Fr Sh.ChartCharacters
open Pat (OO)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {O W R C : Type} [CommRing O] [Algebra ℤ_[p] O] [IsCoef p O] [CommRing W] [IsScal p W]
  [CommRing R] [IsCNL R] [CommRing C] [IsCNL C] {𝔣 : RankInduction₂.Frame W n S} {ν : Purity₃.NumberedSplittingAlgebra 𝔣} [Algebra O ν.Λ] {P : Gal.GPt F n R} {g : 𝕋 (OO W) F n →+* R}
  {δ : ArtinAllFields.Pt (OO O) (S.Tor (n + 1)) (OO ν.Λ)} {f : R →+* C} {𝔰 : Ideal R} [Algebra (OO ν.Λ) C]

theorem descend {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] {o : A →+* B} (fin : o.Finite) {a : B →+* C} {g : A →+* R} [IsLocalHom g] (ov : a.comp o = f.comp g)
    (J : Ideal C) [J.IsPrime] (h : ∀ b, ∃ r, Ideal.Quotient.mk J (f r) = Ideal.Quotient.mk J (a b)) :
    ∃ z : B →+* R ⧸ J.comap f, IsLocalHom z ∧ ∀ b r, z b = Ideal.Quotient.mk _ r ↔ Ideal.Quotient.mk J (a b) = Ideal.Quotient.mk J (f r) := by
  choose r h using h
  have i := Ideal.quotientMap_injective (I := J) (f := f)
  obtain ⟨z, e⟩ : ∃ z : B →+* R ⧸ J.comap f, ∀ b r, z b = Ideal.Quotient.mk _ r ↔ Ideal.Quotient.mk J (a b) = Ideal.Quotient.mk J (f r) :=
    ⟨⟨⟨⟨fun b => Ideal.Quotient.mk _ (r b), i (by simp [h])⟩, fun _ _ => i (by simp [h])⟩, i (by simp [h]), fun _ _ => i (by simp [h])⟩, fun b x => i.eq_iff.symm.trans (h b).congr_left⟩
  have : IsLocalRing (R ⧸ J.comap f) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := J.comap f))
  have c : z.comp o = (Ideal.Quotient.mk _).comp g := RingHom.ext fun x => (e _ _).2 (congrArg _ (RingHom.congr_fun ov x))
  have := eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' o fin.to_isIntegral ((maximalIdeal _).comap z) (by rw [Ideal.comap_comap, c, maximalIdeal_comap]; infer_instance))
  exact ⟨z, ⟨fun a => not_imp_not.1 fun h => this.ge h⟩, e⟩

variable (s : Stand ν P g δ f 𝔰) (h : Sh.IsRep S P) (J : Ideal C) (t : ∀ j, P.t j ∈ J.comap f)
include s h t

theorem diag (i) {w} (m : w ∈ S) (γ : F.G) (d : ↑γ ∈ w.D) : Ideal.Quotient.mk J (algebraMap _ C (Fr.const _ (ν.y.δ i (S.loc w γ)).1)) = Ideal.Quotient.mk J (f (P.χ i γ)) := by
  obtain ⟨Z, _, _, _, a⟩ := s.isAt
  replace t (j) : Ideal.Quotient.mk J ((P.map f).t j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (t j)
  have un {up k} (u : Gal.IsUni up k) (x) : Ideal.Quotient.mk J ((Gal.unipotentConj (P.map f).t k x).y i i) = Ideal.Quotient.mk J (x.y i i) := by
    have := congrArg (Ideal.Quotient.mk J <| · i i) (mul_uconj (t := (P.map f).t) u x)
    simpa only [map_orderMul_diag t, u.2, map_one, one_mul, mul_one] using this
  have mul (x y) : Ideal.Quotient.mk J (f (P.χ i (x * y))) = Ideal.Quotient.mk J (f (P.χ i x)) * Ideal.Quotient.mk J (f (P.χ i y)) :=
    (congrArg (fun e : Gal.El n C => Ideal.Quotient.mk J (e.y i i)) (a.mapIsFlagged.mul x y)).trans (map_orderMul_diag t i)
  obtain ⟨c, hc, e⟩ := F.prime_eq_iff.1 (show F.prime (F.prime w).place = F.prime w by simp)
  lift c to F.G using hc
  have k : c * γ * c⁻¹ ∈ Gal.Dec (F.prime w) := by
    change (c.1 * γ * c.1⁻¹) • (F.prime w).place = _
    rw [← e, mul_smul, inv_smul_smul, mul_smul, show γ.1 • w = w from d]
  rw [← s.chr, ← S.loc_smul c.2, e, show Ideal.Quotient.mk J (f (P.χ i γ)) = Ideal.Quotient.mk J (f (P.χ i (c * γ * c⁻¹))) by rw [mul, mul_comm, ← mul, inv_mul_cancel_left]]
  by_cases v : Gal.Wild (F.prime w)
  · exact (congrArg _ (a.above.wild _ v _ k i).symm).trans (un (a.mapIsFlagged.uni _) _)
  obtain ⟨j, u, e⟩ := a.above.tame _ (S.prime_mem_primes.2 m) v
  exact (congrArg _ ((e _ k).2 i).symm).trans (un u _)

theorem exists_point [J.IsPrime] [IsLocalHom g] :
    ∃ z : OO ν.Λ →+* R ⧸ J.comap f, IsLocalHom z ∧ ∀ b r, z b = Ideal.Quotient.mk _ r ↔ Ideal.Quotient.mk J (algebraMap _ C b) = Ideal.Quotient.mk J (f r) :=
  descend ν.finite_flat.2.1 (g := g.comp 𝔣.ι) s.ov J (NumberedRoots.mem_of_roots 𝔣 ν (((Ideal.Quotient.mk J).comp f).range.comap ((Ideal.Quotient.mk J).comp (algebraMap _ C)))
    (fun a => ⟨g (𝔣.ι a), congrArg (Ideal.Quotient.mk J) (RingHom.congr_fun s.ov a).symm⟩)
    fun v i => ⟨_, (s.diag h J t i (S.mem_primes.1 v.1.2) (Gal.frob v.1.1) (Gal.frob_mem _)).symm⟩)

end ArtinAllFields.EF.MC.MainConjecturePropagation.Stand
