import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts.RegularPoint
noncomputable section
namespace ArtinAllFields.EF.Sh.ChartCharacters
open scoped Classical
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
open Fld.Lev
open EisensteinLadder.FlagFilling (ch)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ B R : Type} [CommRing Λ] [CommRing B] [CommRing R] [IsCNL Λ] [IsCNL B] [IsCNL R]
  {P : GPt F n Λ} {𝔰 : Ideal Λ}

theorem _root_.ArtinAllFields.EF.Sh.AutomorphicLocus.exists_above (O : Type) [CommRing O] (h : IsRep S P) (dp : S.IsDeep) (φ : Λ →+* B) [IsLocalHom φ] (f : B →+* R)
    (cm : (maximalIdeal R).comap (f.comp φ) = 𝔰) (ht : ∀ j, P.t j ∈ 𝔰) (span : ∃ c ∉ 𝔰, ∀ m, c • m ∈ Submodule.span Λ (Set.range fun g => (P.x g).y))
    (ap : ∀ v : Tame S, Pairwise fun i l => P.χ i (frob v.1.1) - P.χ l (frob v.1.1) ∉ 𝔰) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : IsCNL Z) (j : B →+* Z) (g : Z →+* R) (ψ : _ → S.H →* Z), IsLocalHom j ∧ g.comp j = f ∧ Chars P (j.comp φ) ψ ∧
      (∀ i a, ψ i a - 1 ∈ maximalIdeal Z) ∧ (∀ (v : Tame S) i, residue R (g (ψ i v.φ)) = residue R (f.comp φ (P.χ i (frob v.1.1)))) ∧
      ∀ x : ArtinAllFields.Pt O (S.Tor (n + 1)) Z, ch x = ψ → (∀ a i, residue R (f.comp φ (P.χ i a)) = residue R (g (x.chr (S.glob i (S.toCl a))))) →
      (P.map (g.comp (j.comp φ))).Above (x.map g) := by
  have inj (v : Tame S) : Function.Injective fun i => residue R (f.comp φ (P.χ i (frob v.1.1))) := fun i l e =>
    by_contra fun ne => ap v ne (cm.le (by rw [Ideal.mem_comap, map_sub]; exact Ideal.Quotient.eq.1 e))
  choose r sp res using fun v : Tame S => exists_split (t := f.comp φ ∘ P.t) (y := (P.x (frob v.1.1)).y.map (f.comp φ))
    (fun j => (residue_eq_zero_iff _).2 (cm.ge (ht j))) (inj v)
  have rt (v : Tame S) : (P.mat (frob v.1.1)).charpoly.map (f.comp φ) = ∏ i, (X - C (r v i)) := by rw [← Matrix.charpoly_map, GPt.mat, map_toMat, (sp v).roots]
  obtain ⟨Z, _, _, j, g, z, _, ig, rfl, hz⟩ := exists_adjoin (N := n + 1) f (fun a : Tame S × _ => r a.1 a.2) fun (v, i) =>
    ⟨(P.mat (frob v.1.1)).charpoly.map φ, (Matrix.charpoly_monic _).map _,
      by rw [eval₂_map, ← eval_map, rt, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
      by rw [Polynomial.map_map, ← Matrix.charpoly_map, GPt.mat, map_toMat, res_y h]; simp [Matrix.charpoly_one]⟩
  obtain ⟨ψ, c, sm, fr⟩ := exists_chars (j.comp φ) h dp (r := fun v i => z (v, i)) (fun _ _ => (hz _).2) (fun v q q' e i => ig <| by
    obtain ⟨k, -, H⟩ := (sp v).flag
    rw [hom_eval₂, hom_eval₂, (hz _).1, ← eval_map, ← eval_map, ← RingHom.comp_assoc, ← (H _ ⟨_, 0⟩ rfl).2, ← (H _ ⟨_, 0⟩ rfl).2, ← map_pol, ← map_pol, e])
    fun v => Polynomial.map_injective g ig (by rw [Polynomial.map_map, ← RingHom.comp_assoc, rt]; simp [Polynomial.map_prod, hz])
  obtain rfl : r = fun v i => g (ψ i v.φ) := by simp only [fr, hz]
  refine ⟨Z, _, ‹_›, j, g, ψ, ‹_›, rfl, c, sm, res, ?_⟩
  rintro x rfl dg
  refine ⟨fun j => cm.ge (ht j), ?_, fun v w a m i => by rw [P.δ_map]; exact ((c.map g).wild v w a m i).symm, fun v m w => ?_, fun a i => Ideal.Quotient.eq.1 (dg a i)⟩
  · obtain ⟨d, nd, H⟩ := span
    have u : IsUnit (g.comp (j.comp φ) d) := not_not.1 fun m => nd (cm.le m)
    generalize g.comp (j.comp φ) = f at u
    have k {m} (a : m ∈ Submodule.span Λ (.range fun g => (P.x g).y)) : m.map f ∈ Submodule.span R (.range fun g => ((P.map f).x g).y) := by
      induction a using Submodule.span_induction with
      | mem _ m => obtain ⟨g, rfl⟩ := m; exact Submodule.subset_span ⟨g, rfl⟩
      | zero => simp
      | add _ _ _ _ a b => rw [Matrix.map_add _ f.map_add]; exact add_mem a b
      | smul _ _ _ a => rw [Matrix.map_smul' _ _ _ f.map_mul]; exact Submodule.smul_mem _ _ a
    refine top_unique ((Matrix.stdBasis R _ _).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun (i, l) => (Submodule.smul_mem_iff_of_isUnit _ u).1 ?_)))
    simpa [Matrix.stdBasis_eq_single] using k (H (.single i l 1))
  · refine (sp ⟨⟨v, m⟩, w⟩).flag.imp fun k => .imp_right fun H a ha => ?_
    obtain ⟨u, e⟩ := exists_poly h dp ⟨⟨v, m⟩, w⟩ ha
    exact (H _ _ (e.map (g.comp (j.comp φ)))).imp_right fun d i => (d i).trans ((eval_map ..).trans ((c.map g).tame ⟨⟨v, m⟩, w⟩ a ha u e i).symm)

end ArtinAllFields.EF.Sh.ChartCharacters
