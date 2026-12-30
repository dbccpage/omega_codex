import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SymbolDerivations.Constants
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem eq_top_of_gens {S : F.Lev} (hS : S.IsDeep) (Es : Subgroup S.H) (hE : IsClosed (Es : Set S.H))
    (wild : ∀ v : F.Prime, Wild v → ∀ g ∈ Dec v, S.loc v.place g ∈ Es)
    (fr : ∀ v ∈ S.primes, Deep v → S.loc v.place (frob v) ∈ Es) (ta : ∀ v ∈ S.primes, Deep v → S.loc v.place (tau v) ∈ Es) (a : S.H) :
    a ∈ Es := by
  obtain ⟨c, hc, rfl⟩ := S.exists_prod_loc a
  refine prod_mem fun v _ => ?_
  obtain w | d := hS _ (S.mem_primes.1 v.2)
  · exact wild v.1 w ⟨c v, (hc v).2⟩ (hc v).1
  let K : Subgroup (𝔾 p) := v.1.place.D ⊓ F.G
  let H : Subgroup (𝔾 p) := (Es.comap (S.locHom v.1.place).toMonoidHom).map K.subtype
  have hK : IsClosed (K : Set (𝔾 p)) := v.1.place.isClosed_D.inter (OpenSubgroup.isClosed F.K)
  have hH : IsClosed (H : Set (𝔾 p)) := by
    rw [Subgroup.coe_map]
    exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ (hE.preimage (S.locHom v.1.place).continuous)
  have mem {g : 𝔾 p} (hg : g ∈ K) (h : S.loc v.1.place g ∈ Es) : g ∈ H := ⟨⟨g, hg⟩, h, rfl⟩
  have hf : ↑(frob v.1) ∈ H := mem ⟨frob_mem v.1, (frob v.1).2⟩ (fr v.1 v.2 d)
  have nw : ¬ Wild v.1 := Deep.not_wild d
  have ht : ↑(tau v.1) ∈ H := mem ⟨tau_mem nw, (tau v.1).2⟩ (ta v.1 v.2 d)
  have hI : v.1.place.I ⊓ F.G ≤ H := (isTau_tau nw).1.I_le d.1 hH ht
  have hx : c v ∈ H := by
    rw [← SetLike.mem_coe, ← hH.closure_eq, mem_closure_iff_nhds]
    intro U hU
    have h1 : (c v * ·) ⁻¹' U ∈ nhds (1 : 𝔾 p) := (continuous_const_mul (c v)).continuousAt.preimage_mem_nhds (by simpa using hU)
    obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset h1
    obtain ⟨k, y, hy, e⟩ := Place.Aux.approxK (K := F.K) (isFrob_frob v.1) (hc v) M.field
    exact ⟨y, by simpa using hM e, by simpa using mul_mem (pow_mem hf k) (hI hy)⟩
  obtain ⟨⟨g, hg⟩, h, e⟩ := hx
  obtain rfl : g = c v := e
  exact h

theorem kills_chr {O A R : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] [IsLocalRing R] {n : ℕ} {b : Frame F}
    {S : F.Lev} {P : GPt F n A} {ι : O →+* A} {f : A →+* R} {x : Pt O (S.Tor (n + 1)) R} (h : IsLocPt b S P) (hS : S.IsDeep)
    (hx : P.ToTorus b S ι f x) (ho : (P.map f).InOrder S x.chr (maximalIdeal R)) (hd : ∀ w ∈ S.primes, Deep w → (P.map f).Sep w)
    (ξ : Derivation ℤ A A) (D : Derivation ℤ R R) (hD : ∀ a, D (f a) = f (ξ a))
    (hδ : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, ξ (P.δ v i g) = 0) (hη : ∀ w i, ξ (P.η w i) = 0)
    (hc : ∀ g i, ξ ((P.mat g).charpoly.coeff i) = 0) (a : S.Tor (n + 1)) : D (x.chr a).1 = 0 := by
  classical
  obtain ⟨hch, -⟩ := hx.chars h.p_mem
  obtain ⟨B, _, _, j, g, δ, hj, hg, -, hδ1, rfl⟩ := hx
  have hp : (p : B) ∈ maximalIdeal B := by
    algebraize [j]
    have : Module.Finite A B := hj
    have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) (maximalIdeal B)
    have e := IsLocalRing.eq_maximalIdeal this
    have hA : (p : A) ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).2 h.p_mem
    rw [← e, Ideal.mem_comap, map_natCast] at hA
    exact hA
  have small : Pt.Small p δ := ⟨maximalIdeal B, inferInstance, hp, hδ1⟩
  have echr (a) : (((Pt.ofChr (j.comp ι) δ).map g).chr a : R) = g (δ a).1 := by rw [Pt.coe_chr_map, Pt.chr_ofChr _ small]
  obtain ⟨E, hE, mem⟩ := exists_isClosed_kills (p := p) ξ f j hj hp g hg ((D : R →+ R).comp g.toAddMonoidHom)
    (fun a b => by simp [Derivation.leibniz]) (fun a => by simp [← hD, ← RingHom.congr_fun hg]) δ hδ1
  have mem' (a) : a ∈ E ↔ D (((Pt.ofChr (j.comp ι) δ).map g).chr a).1 = 0 := by rw [mem, echr]; rfl
  have fr (v) (m : v ∈ S.primes) (d : Deep v) (i) :
      D (((Pt.ofChr (j.comp ι) δ).map g).chr (S.emb i (S.loc v.place (frob v)))).1 = 0 :=
    der_root D (fun i => (((Pt.ofChr (j.comp ι) δ).map g).chr (S.emb i (S.loc v.place (frob v)))).1) (fun k => by
      have : ((P.map f).mat (frob v)).charpoly.coeff k = f ((P.mat (frob v)).charpoly.coeff k) := by
        rw [← Polynomial.coeff_map, ← Matrix.charpoly_map]; rw [GPt.mat_map]
      rw [← hch.roots v m d, this, hD, hc, map_zero]) (fun i l ne => by
      by_contra u
      refine (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ ?_ (hd v m d ne))
      have := Ideal.add_mem _ (Ideal.sub_mem _ ((IsLocalRing.mem_maximalIdeal _).2 u) (ho v m d i)) (ho v m d l)
      convert this using 1; ring) i
  rw [← mem', ← Finset.univ_prod_mulSingle a]
  refine prod_mem fun i _ => ?_
  refine eq_top_of_gens hS (E.comap (S.emb i).toMonoidHom) (hE.preimage (S.emb i).continuous) (fun v w g m => ?_)
    (fun v m d => (mem' _).2 (fr v m d i)) (fun v m d => ?_) (a i)
  · refine (mem' (S.emb i (S.loc v.place g))).2 ?_
    rw [hch.wild v w g m i]
    rw [GPt.δ_map]
    rw [hD, hδ v w g m i, map_zero]
  · refine (mem' (S.emb i (S.loc v.place (tau v)))).2 ?_
    rw [hch.chart v m d i]
    have e (c) : (P.map f).η v c = f (P.η v c) := rfl
    have hr := fr v m d i
    generalize (((Pt.ofChr (j.comp ι) δ).map g).chr (S.emb i (S.loc v.place (frob v)))).1 = r at hr ⊢
    simp [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hr, hD, hη, e]

end ArtinAllFieldsProofs.DerivationDualNumbers
