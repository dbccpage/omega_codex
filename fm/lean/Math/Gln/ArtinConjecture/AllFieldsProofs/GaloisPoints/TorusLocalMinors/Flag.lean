import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.Diagonalization
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.LocalCharacters
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YTorus2
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {O A R : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] {ι : O →+* A} {f : A →+* R}
  {P : GPt F n A} {x : Pt O (S.Tor (n + 1)) R}

theorem toTorus_data (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : A →+* B) (g : B →+* R) (δ : S.Tor (n + 1) →* Bˣ), j.Finite ∧
      g.comp j = f ∧ (P.map j).HasChars b S δ ∧ (∀ a, (δ a).1 - 1 ∈ maximalIdeal B) ∧ ∀ a, (x.chr a : R) = g (δ a) := by
  obtain ⟨B, _, _, j, g, δ, hj, hg, hc, hs, rfl⟩ := hx
  refine ⟨B, _, ‹_›, j, g, δ, hj, hg, hc, hs, fun a => ?_⟩
  have hp : (p : B) ∈ maximalIdeal B := by
    rw [← map_natCast j]; exact map_maximal_le hj (Ideal.mem_map_of_mem j h.p_mem)
  rw [Pt.coe_chr_map, Pt.chr_ofChr (j.comp ι) (η := δ) ⟨_, inferInstance, hp, hs⟩]

theorem chr_wild (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x) {v : F.Prime} (hv : Wild v) {g : F.G} (hg : g ∈ Dec v)
    (i : Fin (n + 1)) : (x.chr (S.emb i (S.loc v.place g))).1 = (P.map f).δ v i g := by
  obtain ⟨B, _, _, j, gB, δ, hj, rfl, hc, hs, hchr⟩ := toTorus_data h hx
  rw [hchr, hc.wild v hv g hg i, GPt.δ_map, GPt.δ_map, RingHom.comp_apply]

theorem eigen_data (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x) {v : F.Prime} (hvS : v ∈ S.primes) (hv : Deep v) :
    ∃ u : F.G → A[X],
      (∀ g ∈ Dec v, aeval (Ot.of (f ∘ P.t) ((P.map f).x (frob v)).y) ((u g).map f) = Ot.of (f ∘ P.t) ((P.map f).x g).y) ∧
      ((P.map f).mat (frob v)).charpoly = ∏ i, (X - C (x.chr (S.emb i (S.loc v.place (frob v)))).1) ∧
      ∀ g ∈ Dec v, ∀ i, (x.chr (S.emb i (S.loc v.place g))).1 =
        ((u g).map f).eval (x.chr (S.emb i (S.loc v.place (frob v)))).1 := by
  obtain ⟨B, _, _, j, gB, δ, hj, rfl, hc, hs, hchr⟩ := toTorus_data h hx
  have hη : ∀ i, P.η v i ∈ maximalIdeal A := fun i => mem_η h v i
  have hc1 : (P.mat (frob v)).charpoly.map (residue A) = (X - 1) ^ (n + 1) := by
    rw [← Matrix.charpoly_map]
    have : (P.mat (frob v)).map (residue A) = 1 := by
      ext i l
      have he : residue A ((P.x (frob v)).y i l) = (1 : Mat n (ResidueField A)) i l := by
        rw [← sub_eq_zero]
        have := (residue_eq_zero_iff _).2 (mem_y h (frob v) i l)
        simpa [map_sub, Matrix.one_apply, apply_ite (residue A)] using this
      simp only [GPt.mat, Matrix.map_apply, toMat_apply, map_mul, he]
      by_cases hil : i = l <;> simp [hil]
    rw [this, Matrix.charpoly_one, Fintype.card_fin]
  obtain ⟨u, hu⟩ := exists_isEigen (v := v) h.p_mem (Matrix.charpoly_monic _) hc1 hη b hv
  refine ⟨u, fun g hg => ?_, ?_, fun g hg i => ?_⟩
  · have := congrArg (twistedBaseChange P.t (gB.comp j)) (h.aeval_eigen hv hu hg)
    rwa [otMap_aeval, otMap_of] at this
  · rw [GPt.mat_map, Matrix.charpoly_map, ← map_map, ← Matrix.charpoly_map, ← GPt.mat_map, hc.roots v hvS hv,
      Polynomial.map_prod]
    simp [hchr]
  · rw [hchr, hchr, chr_eq_eval h hvS hv hj hc hs hu i hg, hom_eval₂, eval_map]

theorem exists_flag_deep [IsLocalRing R] (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x) (ht : ∀ j, f (P.t j) ∈ maximalIdeal R)
    (ho : (P.map f).InOrder S x.chr (maximalIdeal R)) {w : F.Prime} (hw : w ∈ S.primes) (hd : Deep w)
    (hs : (P.map f).Sep w) :
    ∃ k, IsUni false k ∧ ∀ g ∈ Dec w, (unipotentConj (P.map f).t k ((P.map f).x g)).y ∈ Gal.tri n R true ∧
      ∀ i, (unipotentConj (P.map f).t k ((P.map f).x g)).y i i = x.chr (S.emb i (S.loc w.place g)) := by
  obtain ⟨u, hu, hc, he⟩ := eigen_data h hx hw hd
  obtain ⟨k, hk, hq⟩ := exists_flag (t := f ∘ P.t) ht ((P.map f).x (frob w)).y
    (fun i => (x.chr (S.emb i (S.loc w.place (frob w)))).1) hc (fun i => ho w hw hd i) (fun i l hil => by
      have hu := hs hil
      simp only at hu ⊢
      rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero] at hu ⊢
      have e : ∀ m, residue R (x.chr (S.emb m (S.loc w.place (frob w)))).1 = residue R ((P.map f).χ m (frob w)) :=
        fun m => Ideal.Quotient.eq.2 (ho w hw hd m)
      rwa [e i, e l])
  refine ⟨k, hk, fun g hg => ?_⟩
  obtain ⟨a1, a2⟩ := hq ((u g).map f)
  rw [hu g hg, LinearEquiv.symm_apply_apply] at a1 a2
  exact ⟨a1, fun i => (a2 i).trans (he g hg i).symm⟩

end ArtinAllFieldsProofs.YTorus2
