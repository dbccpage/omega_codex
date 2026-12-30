import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.GenericPoint
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.FlaggedSolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Dictionary
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.EdgeDivisor.FarPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.EdgeDivisor.Block
noncomputable section
namespace ArtinAllFields.EF.Sh.RegularPoints
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {O : Type} [CommRing O] [IsScal p O]
  {𝔭 𝔶 : Ideal (𝒰 O D.K n)} {i l : Fin (n + 1)}

theorem Model.high_edge (M : Model S 𝔭) (h : IsBase A 𝔶) (le : 𝔭 ≤ 𝔶) (lev : D.IsLevel A.set S) (hS : S.Large) (lt : i < l) {P} (eP : ((uS O D.K n).map M.f).toLoc = P)
    (split : ∀ u g, (P.c u g).y i l = 0 ∧ (P.c u g).y l i = 0) (tors : ∀ (u : WildPrime D.K) (g : Dec u.1), ↑g ∈ Tors u.1 → P.c u g = 1)
    (free : ∀ v, Wild v → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) (acc : M.z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0) :
    ∀ᶠ T in high A, ∀ h : S ≤ T, (i.1 + 1 = l.1 → T.IsLink ((M.z.at h).characterRatioPrimes i l)) ∧ (i.1 + 1 < l.1 → T.zeta ∉ (M.z.at h).characterRatioPrimes i l) := by
  subst eP
  have dp : ∀ v ∈ S.primes, Wild v ∨ Deep v := fun v m => (lev.mem _ (S.mem_primes.1 m)).imp_right deep_of_mem
  have dS : S.IsDeep := Setting.Cls.Level.isDeep (A := A) ⟨S, lev⟩
  have sep' (w : D.K.Prime) (hw : Wild w ∨ w.place ∈ A.set) : ∃ g ∈ Dec w, M.Q.χ i g ≠ M.Q.χ l g :=
    hw.elim (free w) fun a => ⟨_, frob_mem w, fun e => h.sep a lt.ne (le (M.eq_iff.1 e))⟩
  have sep (U : D.K.Lev) (levU : D.IsLevel A.set U) (w) (m : w ∈ U.primes) : ∃ g ∈ Dec w, M.Q.χ i g ≠ M.Q.χ l g :=
    sep' w (levU.mem _ (U.mem_primes.1 m))
  have hd : ∀ w ∈ S.primes, ∃ g ∈ Dec w, M.z.pt.χ i g ≠ M.z.pt.χ l g := by rw [M.χ_eq]; exact sep S lev
  have := (spots_prime M.zero i l).1
  by_cases adj : i.1 + 1 = l.1
  ·
    have hc : i.1 + 1 ≤ n := by omega
    obtain ⟨ψ, _, t, x⟩ := ArtinAllFieldsProofs.NearDiagonalBlock.exists_block O hc M.sol dp M.t M.char (small M.f)
      (fun v g a a' ne => by
        have v0 : sh i.1 (0 : Fin 2) = i := Fin.ext (RankInduction₂.Summands₂.sh_val hc 0)
        have v1 : sh i.1 (1 : Fin 2) = l := Fin.ext ((RankInduction₂.Summands₂.sh_val hc (1 : Fin 2)).trans adj)
        match a, a', ne with
        | 0, 0, ne => exact absurd rfl ne
        | 1, 1, ne => exact absurd rfl ne
        | 0, 1, _ => rw [v0, v1]; exact (split v g).1
        | 1, 0, _ => rw [v0, v1]; exact (split v g).2)
      tors
    have v0 : sh i.1 (0 : Fin 2) = i := Fin.ext (RankInduction₂.Summands₂.sh_val hc 0)
    have v1 : sh i.1 (1 : Fin 2) = l := Fin.ext ((RankInduction₂.Summands₂.sh_val hc (1 : Fin 2)).trans adj)
    let z : Point (Y 1 (Gal.Frame.std D.K .univ) S) := ⟨(algebraMap M.B M.z.k).comp ψ⟩
    have ker : z.ker = RingHom.ker ψ := RingHom.ker_comp_of_injective ψ (IsFractionRing.injective M.B M.z.k)
    have h0 : I0 1 _ S ≤ z.ker :=
      I0_le_iff.2 ⟨ker.ge ((map_natCast ψ p).trans M.char), funext fun j => ker.ge (RingHom.mem_ker.2 (congrFun t j))⟩
    have px (g) : (z.pt.x g).y = (M.Q.x g).y.submatrix (sh i.1) (sh i.1) :=
      (congrArg (fun X : Mat 1 M.B => X.map (algebraMap M.B M.z.k)) (x g)).trans rfl
    have hs : z.pt.Spans := ArtinAllFieldsProofs.NearDiagonalBlock.spans_sub hc (M.spans h le) px
    have χ0 (g) : z.pt.χ 0 g = M.Q.χ i g := (congrFun (congrFun (px g) 0) 0).trans (by rw [Matrix.submatrix_apply, v0]; rfl)
    have χ1 (g) : z.pt.χ 1 g = M.Q.χ l g := (congrFun (congrFun (px g) 1) 1).trans (by rw [Matrix.submatrix_apply, v1]; rfl)
    have ψ0 (g) : ψ ((upt 1 _ S).χ 0 g) = M.φ ((upt n _ S).χ i g) :=
      (congrFun (congrFun (x g) 0) 0).trans (by rw [M.φ_χ, Matrix.submatrix_apply, v0]; rfl)
    have ψ1 (g) : ψ ((upt 1 _ S).χ 1 g) = M.φ ((upt n _ S).χ l g) :=
      (congrFun (congrFun (x g) 1) 1).trans (by rw [M.φ_χ, Matrix.submatrix_apply, v1]; rfl)
    have : PComplete p M.B := .of_mem (maximalIdeal M.B) (by rw [M.char]; exact zero_mem _)
    have eS : z.characterRatioPrimes 0 1 = M.z.characterRatioPrimes i l :=
      ArtinAllFieldsProofs.NearDiagonalBlock.spots_eq ψ M.φ ker (Ideal.ext fun _ => M.mem_ker) h0 M.zero M.char ψ0 ψ1
    have := (spots_prime h0 0 1).1
    have eC : z.corank 0 1 = M.z.corank i l := by
      rw [← corank_spots dS hS h0 (show (0 : Fin 2) < 1 from Nat.one_pos)
          (fun w m => (sep S lev w m).imp fun g hg => hg.imp_right fun ne => by rwa [χ0, χ1]),
        ← corank_spots dS hS M.zero lt hd]
      simp only [eS]
    have hp := high_pos (i := 0) (l := 1) lev hS h0 hs Nat.one_pos
      (fun w hw => (sep' w hw).imp fun g hg => hg.imp_right fun ne => by rwa [χ0, χ1])
      (by rw [eC, if_pos (show (0 : Fin 2).1 + 1 = (1 : Fin 2).1 from rfl)]; rwa [if_pos adj] at acc)
    filter_upwards [hp] with U H hU
    refine ⟨fun _ => ?_, fun e => absurd adj e.ne⟩
    have := (H hU).1 rfl
    rwa [spots_at h0 hU, eS, ← spots_at M.zero hU] at this
  ·
    filter_upwards [far_isLevel.filter_mono high_le] with U hU hle
    refine ⟨fun e => absurd e adj, fun _ => ?_⟩
    have free' (V : D.K.Lev) (levV : D.IsLevel A.set V) (w) (m : w ∈ V) : ¬ S.Collides (M.z.characterRatioPrimes i l) w := fun c => by
      obtain ⟨g, hg, ne⟩ := sep V levV (D.K.prime w) (V.prime_mem_primes.2 m)
      exact ne (M.χ_eq ▸ (collides_spots M.zero w).1 c g hg)
    rw [spots_at M.zero hle, BaseChange₃.zeta_mem_down hle fun w m _ => free' U hU.1 w m]
    refine ArtinAllFieldsProofs.NearDiagonalBlock.zeta_notMem (free' S lev) ((corank_spots dS hS M.zero lt hd).trans ?_)
    rw [if_neg adj] at acc
    omega

end ArtinAllFields.EF.Sh.RegularPoints
