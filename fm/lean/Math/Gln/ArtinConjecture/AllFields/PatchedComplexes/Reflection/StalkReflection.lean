import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Support
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.RigidSpaces.Etale
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields ArtinAllFields.Fld.Lev ArtinAllFields.CyclicPatchedModules

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {S : F.Lev} {N : ℕ}

theorem perm_swap (v : S.primes) (i j : Fin N) (t : S.Tor N) :
    S.perm v (.swap i j) t = t * S.coroot v.1 i j (S.proj v (t j / t i)) := by
  refine funext fun l => S.ext_proj fun u => ?_
  change S.proj u (S.part {v}ᶜ (t l) * S.part {v} (t ((Equiv.swap i j)⁻¹ l))) =
    S.proj u (t l * (Pi.mulSingle (M := fun _ : Fin N => S.H) i (S.incl v (S.proj v (t j / t i))) l /
      Pi.mulSingle (M := fun _ : Fin N => S.H) j (S.incl v (S.proj v (t j / t i))) l))
  simp only [map_mul, map_div, S.proj_part, Equiv.swap_inv, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases e : u = v
  · subst e
    rcases eq_or_ne l i with rfl | hi
    · rcases eq_or_ne j l with rfl | hj
      · simp
      · simp [hj.symm, hj]
    · rcases eq_or_ne l j with rfl | hj
      · simp [hi, hi.symm]
      · simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
  · have k : S.proj u (S.incl v (S.proj v (t j) / S.proj v (t i))) = 1 := S.proj_incl_of_ne (fun h => e (Subtype.ext h)) _
    simp only [e, not_false_eq_true, if_true, if_false, mul_one]
    rcases eq_or_ne l i with rfl | hi <;> rcases eq_or_ne l j with rfl | hj <;> simp_all

theorem perm_perm (v : S.primes) (i j : Fin N) : (S.perm v (.swap i j)).comp (S.perm v (.swap i j)) = .id _ :=
  ContinuousMonoidHom.ext fun t => funext fun l => S.ext_proj fun u => by
    change S.proj u (S.part {v}ᶜ (S.part {v}ᶜ (t l) * S.part {v} (t ((Equiv.swap i j)⁻¹ l))) *
      S.part {v} (S.part {v}ᶜ (t ((Equiv.swap i j)⁻¹ l)) * S.part {v} (t ((Equiv.swap i j)⁻¹ ((Equiv.swap i j)⁻¹ l))))) = S.proj u (t l)
    by_cases e : u = v <;> simp [S.proj_part, e]

variable {O R : Type} [CommRing O] [ArtinAllFields.IsCoef p O] [CommRing R] [IsCNL R]

theorem reflection {y : (ℕ → S.𝔸 O N) →+* R} (st : ArtinAllFields.IsStalk p (base y) (residue R)) (hp : (p : R) ∈ maximalIdeal R)
    (v : S.primes) (i j : Fin N) {I : Ideal R} (hI : I = (augIdeal O (Set.range (S.coroot v i j))).map (base y)) (ne : I ≠ ⊤) :
    ∃ s : R →+* R, s.comp y = movedPointPullback y (S.perm v (.swap i j)) ∧ (∀ r, s (s r) = r) ∧ ∀ r, s r - r ∈ I := by
  let φ : S.𝔸 O N →+* S.𝔸 O N := (push O (S.perm v (.swap i j))).toRingHom
  have hφ (a) : φ a - a ∈ augIdeal O (Set.range (S.coroot v i j)) := by
    have := (ArtinAllFields.Pt.univ O (S.Tor N)).pull_sub_mem (φ := S.perm v (.swap i j)) (ψ := .id _)
      (J := augIdeal O (Set.range (S.coroot v i j))) (fun t => ?_) a
    · simpa [ArtinAllFields.Pt.pull_apply, ArtinAllFields.Pt.univ, φ, push_id] using this
    · rw [perm_swap, show ContinuousMonoidHom.id (S.Tor N) t = t from rfl, map_mul, Units.val_mul, ← mul_sub_one]
      exact Ideal.mul_mem_left _ _ (of_sub_one_mem_augIdeal ⟨_, rfl⟩)
  have φφ (a) : φ (φ a) = a := by
    change push O _ (push O _ a) = a
    rw [push_push, perm_perm, push_id]
  have IM : I ≤ maximalIdeal R := le_maximalIdeal ne
  have hy (a) : base y (φ a) - base y a ∈ I := by rw [hI, ← map_sub]; exact Ideal.mem_map_of_mem _ (hφ a)
  have hm (f : ℕ → S.𝔸 O N) : movedPointPullback y (S.perm v (.swap i j)) f - y f ∈ I := by
    obtain ⟨g, hg⟩ : (augIdeal O (Set.range (S.coroot v i j))).FG := IsNoetherian.noetherian _
    have h (n) : φ (f n) - f n ∈ Submodule.span (S.𝔸 O N) (g : Set (S.𝔸 O N)) := by
      have := hφ (f n); rwa [← hg] at this
    choose c hc using fun n => Submodule.mem_span_finset.1 (h n)
    have e : (fun n => φ (f n)) - f = ∑ a ∈ g, (fun n => c n a) * Pi.constRingHom ℕ _ a := funext fun n => by
      simp [← (hc n).2, Finset.sum_apply]
    change y (fun n => φ (f n)) - y f ∈ I
    rw [← map_sub, e, map_sum, hI]
    refine Ideal.sum_mem _ fun a ha => ?_
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (base y) (hg ▸ Submodule.subset_span ha))
  have hk : RingHom.ker (residue R) = maximalIdeal R := Ideal.mk_ker
  have : IsAdicComplete (RingHom.ker (residue R)) R := hk ▸ inferInstance
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := st.etale.lift (residue R) residue_surjective ⟨1, by rw [pow_one, ← map_natCast (residue R)]; exact (residue_eq_zero_iff _).2 hp⟩
    ((base y).comp φ) (residue R) (RingHom.ext fun a => (Ideal.Quotient.eq.2 (IM (hy a))).symm)
  have sm (r) : s r - r ∈ maximalIdeal R := Ideal.Quotient.eq.1 (DFunLike.congr_fun s2 r)
  have hr : (p : R) ∈ (maximalIdeal R).radical := Ideal.le_radical hp
  have : ArtinAllFields.FFinite p O := .of_completeNoetherianLocal p O
  refine ⟨s, (ArtinAllFields.PEtale.pi p (S.𝔸 O N) ℕ).ext (maximalIdeal R) hr ?_ fun f => ?_, fun r => ?_, fun r => ?_⟩
  · exact s1.trans (RingHom.ext fun a => rfl)
  · have := sub_mem (sm (y f)) (IM (hm f))
    rwa [sub_sub_sub_cancel_right] at this
  · refine DFunLike.congr_fun (st.etale.ext (maximalIdeal R) hr (x := s.comp s) (y := .id R) (RingHom.ext fun a => ?_) fun r => ?_) r
    · have e (a) : s (base y a) = base y (φ a) := DFunLike.congr_fun s1 a
      change s (s (base y a)) = base y a
      rw [e, e, φφ]
    · have := add_mem (sm (s r)) (sm r)
      rwa [sub_add_sub_cancel] at this
  · have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ne
    have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
    have : IsHausdorff (maximalIdeal (R ⧸ I)) (R ⧸ I) := .of_isLocalRing (maximalIdeal (R ⧸ I)) (R ⧸ I) (maximalIdeal.isMaximal _).ne_top
    refine Ideal.Quotient.eq.1 (DFunLike.congr_fun (st.etale.ext (maximalIdeal (R ⧸ I)) ?_ (x := (Ideal.Quotient.mk I).comp s)
      (y := Ideal.Quotient.mk I) (RingHom.ext fun a => ?_) fun r => ?_) r)
    · rw [← map_natCast (Ideal.Quotient.mk I)]
      exact Ideal.le_radical (map_nonunit _ _ hp)
    · refine Ideal.Quotient.eq.2 ?_
      change s (base y a) - base y a ∈ I
      rw [show s (base y a) = base y (φ a) from DFunLike.congr_fun s1 a]
      exact hy a
    · rw [RingHom.comp_apply, ← map_sub]
      exact map_nonunit _ _ (sm r)

end ArtinAllFieldsProofs.ConjugatedBruhatMaps
