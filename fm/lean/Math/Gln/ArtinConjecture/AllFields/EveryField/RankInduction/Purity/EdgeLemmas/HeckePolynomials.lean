import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaRules
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.OperatorAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.PolynomialHeckeRing
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.DeterminantCharacter
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Polynomial
open scoped ArtinAllFields.EF.RankInduction₂.Fr
open Pat (OO ultraLimitHom StageIndex₂)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W A B R : Type} [CommRing W] [IsScal p W] [CommRing A] [CommRing B] [CommRing R]

theorem finite_ser {O σ : Type} [CommRing O] [IsCNL O] [IsCNL A] {r : ℕ} {a : A →+* Ser O σ} {ι : Ser O (Fin r) →ₐ[O] Ser O σ} (e : A ≃+* Ser O (Fin r))
    (he : ∀ x, a x = ι (e x)) [Algebra A R] (π : Ser O σ →+* R) (c : ∀ x, π (a x) = algebraMap A R x) {N : Submodule A R} (fg : N.FG)
    (m : ∀ i (k : ℕ), π (Ser.X O i ^ k) ∈ N) : ((Ideal.Quotient.mk (RingHom.ker π)).comp a).Finite := by
  let _ := a.toAlgebra
  obtain ⟨M, fg, m⟩ : ∃ M : Submodule A (_ ⧸ RingHom.ker π), M.FG ∧ ∀ i (k : ℕ), Ideal.Quotient.mk _ (Ser.X O i) ^ k ∈ M :=
    let f : (_ ⧸ RingHom.ker π) →ₐ[A] R := ⟨π.kerLift, c⟩
    ⟨N.comap f.toLinearMap, Submodule.fg_of_fg_map_injective f.toLinearMap π.kerLift_injective (fg.of_le (Submodule.map_comap_le _ _)), m⟩
  have := TowerConstituents.noeth_of_vars ι (fun x => ⟨_, he x⟩) fg fun i => by simpa only [pow_one] using m i 1
  have int (i) : IsIntegral A (Ideal.Quotient.mk (RingHom.ker π) (Ser.X O i)) := .of_mem_of_fg (Algebra.adjoin A {_}) (fg.of_le (by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure]; exact Submodule.span_le.2 (Set.range_subset_iff.2 (m i)))) _ (Algebra.self_mem_adjoin_singleton _ _)
  rcases subsingleton_or_nontrivial (_ ⧸ RingHom.ker π) with _ | nt
  · exact .of_surjective _ (surjective_to_subsingleton _)
  suffices ∀ (Q : Type) [CommRing Q], IsCNL Q → ∀ q : Ser O σ →+* Q, Surjective q → (∀ i, (q.comp a).IsIntegralElem (q (Ser.X O i))) → (q.comp a).Finite from
    this _ (Ser.isCompleteNoetherianLocal_series_quotient (Ideal.Quotient.nontrivial_iff.1 nt)) _ Ideal.Quotient.mk_surjective int
  intro Q _ _ q su int
  have := IsLocalHom.of_surjective q su
  have : IsLocalHom a := ⟨fun x u => by rw [he] at u; simpa using (u.of_map ι _).map e.symm⟩
  have sc (o) : a (e.symm (algebraMap O _ o)) = algebraMap O _ o := by simp [he]
  refine finite_of_radical (maximalIdeal A) _ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _)) ?_)
    (residue_surjective.forall.2 (su.forall.2 fun x => ⟨e.symm (algebraMap O _ (Ser.const O x)), .symm (Ideal.Quotient.eq.2 ?_)⟩))
  swap; · rw [RingHom.comp_apply, sc, ← map_sub]; exact map_nonunit q _ (Ser.sub_const_mem_max x)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨le, pr⟩ => su.forall.2 fun x k => ?_
  have con {c} (k : q (a c) ∈ maximalIdeal Q) : q (a c) ∈ P := Ideal.le_comap_of_map_le le fun u => k ((u.map a).map q)
  have var (i) : q (Ser.X O i) ∈ P := by
    obtain ⟨f, mo, z⟩ := int i
    have m := map_nonunit q _ (Ser.X_mem i)
    generalize q (Ser.X O i) = x at z m
    by_contra no
    have (k : ℕ) : ∀ f : A[X], f.eval₂ (q.comp a) x ∈ P → q (a (f.coeff k)) ∈ P := by
      have st (f : A[X]) (h : f.eval₂ (q.comp a) x ∈ P) : q (a (f.coeff 0)) ∈ P ∧ f.divX.eval₂ (q.comp a) x ∈ P := by
        rw [← f.divX_mul_X_add, eval₂_add, eval₂_mul_X, eval₂_C] at h
        have := con ((Ideal.add_mem_iff_right _ (Ideal.mul_mem_left _ _ m)).1 (le_maximalIdeal pr.ne_top h))
        exact ⟨this, (pr.mem_or_mem ((P.add_mem_iff_left this).1 h)).resolve_right no⟩
      induction k with
      | zero => exact fun f h => (st f h).1
      | succ k ih => exact fun f h => by simpa using ih _ (st f h).2
    exact pr.one_notMem (by simpa [mo.leadingCoeff] using this f.natDegree f (z ▸ zero_mem _))
  have h := (Ideal.span_le (I := P.comap q)).2 (Set.range_subset_iff.2 var) (Ser.sub_const_mem x)
  rw [Ideal.mem_comap, map_sub, ← sc] at h
  exact (P.sub_mem_iff_left (con ((Submodule.sub_mem_iff_right _ k).1 (le_maximalIdeal pr.ne_top h)))).1 h

open CategoryTheory in
theorem fg_carry {E : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx A} {r j} (be : Sh.Betti 1 Y r) (ψ : A →+* R) {Y' : ArtinAllFields.OperatorCalculus.Cx R} {a : E → (Y' ⟶ Y')} {b : E → (Y ⟶ Y)} {val : E → R}
    (e : ∃ e : (ArtinAllFields.OperatorCalculus.tens ψ).cx.obj Y ≅ Y', Sh.Carries e.hom (fun T => (ArtinAllFields.OperatorCalculus.tens ψ).cx.map (b T)) a) (h : ∃ c : RankInduction₂.Vec Y' j, ∀ T, c.val (a T) = val T) :
    letI := ψ.toAlgebra; ∃ N : Submodule A R, N.FG ∧ ∀ T, val T ∈ N := by
  obtain ⟨e, k⟩ := e
  obtain ⟨c, h⟩ := h
  obtain ⟨c', v⟩ := InductionComplexes.vec_iso c e.symm
  refine (ThetaCoefficients.exists_fg be c').imp fun N m => ⟨m.1, fun T => ?_⟩
  rw [← h, ← (v (a T) ((ArtinAllFields.OperatorCalculus.tens ψ).cx.map (b T)) _).1]
  · exact m.2 _
  · rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; first | exact k T | exact (k T).symm

variable [Algebra ℤ_[p] W] {𝔣 : RankInduction₂.Frame W n S} {𝔫 : Sh.Num D.K} {g : 𝕋 (OO W) D.K n →+* R}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp in
theorem fg_has (dp : S.IsDeep) {val} (h : 𝔣.Has (𝔣.ord 𝔫) g val) : ∃ _ : Algebra (OO 𝔣.Λ) R, (∀ x, g (𝔣.ι x) = algebraMap _ R x) ∧
    ∃ N : Submodule (OO 𝔣.Λ) R, N.FG ∧ ∀ x ∈ ThetaCoefficients.graph 𝔣 𝔫, g x.2 ∈ N := by
  obtain ⟨r, be⟩ := ThetaCoefficients.betti (𝔣 := 𝔣) (𝔫 := 𝔫) dp (.id _)
  obtain ⟨N, fg, m⟩ := fg_carry be (g.comp 𝔣.ι) (InductionComplexes.point S 𝔫 _ _ _ (g.comp 𝔣.x) (by rw [RingHom.id_comp, RankInduction₂.Frame.x, RingHom.comp_assoc])) h.2
  exact ⟨(g.comp 𝔣.ι).toAlgebra, fun _ => rfl, N, fg, fun ⟨U, t⟩ k => by rw [← ThetaCoefficients.val_graph h k]; exact m U⟩

theorem poly_of_fg [Algebra (OO 𝔣.Λ) R] (c : ∀ x, g (𝔣.ι x) = algebraMap _ R x) {N : Submodule (OO 𝔣.Λ) R} (fg : N.FG) (m : ∀ x ∈ ThetaCoefficients.graph 𝔣 𝔫, g x.2 ∈ N)
    (k : rel₀ _ n S ≤ RingHom.ker g) (r) : ∃ x ∈ ThetaCoefficients.graph 𝔣 𝔫, g x.2 = g r := by
  obtain ⟨E, hE⟩ : ∃ E : Subring (𝕋 (OO W) D.K n), ∀ t, t ∈ E ↔ ∃ x ∈ ThetaCoefficients.graph 𝔣 𝔫, x.2 = t := ⟨(ThetaCoefficients.graph 𝔣 𝔫).map (RingHom.snd _ _), fun _ => .rfl⟩
  have hι (a) : 𝔣.ι a ∈ E := by
    obtain ⟨a, rfl⟩ := Sh.Tot.ultralimit_surjective a
    exact (hE _).2 ⟨_, Subring.subset_closure (.inr ⟨Sh.red _ a, rfl⟩), congrArg 𝔣.ι (NumberedRoots.lim_red a)⟩
  have hv (v : TamePrime D.K) (m : v.1 ∉ S.primes) (i) : (uT _ D.K n).rev v i ∈ E := (hE _).2 ⟨_, Subring.subset_closure (.inl ⟨v, i, m, rfl⟩), rfl⟩
  have mem {t} (h : t ∈ E) : g t ∈ N := let ⟨x, a, b⟩ := (hE t).1 h; b ▸ m x a
  obtain ⟨e, he⟩ := 𝔣.exists_equiv
  have fin := finite_ser e he g c fg fun i j => by
    by_cases o : PurityFamilies.IsNonHeckeCoordinate S i
    · obtain ⟨a, h⟩ := PurityFamilies.exists_sub_mem_of_isNonHeckeCoordinate 𝔣 o
      rw [g.map_pow, ← (RingHom.sub_mem_ker_iff g).1 (k h), ← g.map_pow]; exact mem (E.pow_mem (hι _) _)
    simp only [PurityFamilies.IsNonHeckeCoordinate, not_forall] at o
    obtain ⟨v, i, rfl, o⟩ := o
    exact mem (E.pow_mem (ThetaCoefficients.a_mem E (fun _ => hv v o _) i) _)
  obtain ⟨s, h, e⟩ := PurityFamilies.generates 𝔣 fin 1 r E hι hv
  obtain ⟨x, hx, rfl⟩ := (hE s).1 h
  exact ⟨x, hx, ((RingHom.sub_mem_ker_iff g).1 (sup_le k (Ideal.pow_le_self one_ne_zero) e)).symm⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas.DeterminantCharacter
