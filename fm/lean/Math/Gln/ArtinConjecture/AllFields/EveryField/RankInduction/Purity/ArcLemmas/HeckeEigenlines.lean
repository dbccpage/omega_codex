import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LineHeckePoint
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
open CategoryTheory IsLocalRing Gal Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open PurityFamilies hiding ev
open scoped Fr
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 Y : Ideal (𝒰 (OO W) D.K n)}

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.blkWild Sh.Num.ordWild Frame.cxR
set_option maxHeartbeats 600000

variable {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {ρ : OO 𝔣.Λ →+* B} {Z : Set (𝔣.Ops 𝔫)} {e : 𝔣.Ops 𝔫 →₀ B} {val : 𝔣.Ops 𝔫 → B} {T : 𝔣.Ops 𝔫}

theorem exists_theta_fraction_of_thetaValue {s : _ →+* R} (k : Y ≤ RingHom.ker s) {g : _ →+* R} (ov : ∀ r, g r = s (data _ _ n r)) {x} (h : 𝔣.ThVal (hecke Y) g T x) :
    (∃ a c, IsUnit (s c) ∧ 𝔣.ThU Y T a c ∧ s c * x = s a) ∧ ∀ a c, 𝔣.ThU Y T a c → s c * x = s a := by
  obtain ⟨a, c, t, u, e⟩ := h
  simp only [ov] at u e
  refine ⟨⟨_, _, u, fun a' c' t' => ?_, e⟩, fun a' c' h => u.mul_left_cancel ?_⟩
  · have key {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) {a c a' c' x} (t : f c * x = f a) (t' : f c' * x = f a') : f (a * c' - a' * c) = 0 := by
      simp only [map_sub, map_mul, ← t, ← t']; ring
    rw [← map_mul, ← map_mul, ← map_sub]
    exact (Ex.ker_gen (hecke Y)).le (key _ t t')
  · have := k (h a c t)
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul] at this
    linear_combination s c' * e - this

variable (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (supp : ∀ T ∈ e.support, T ∈ 𝔣.polys Z)
  (crit : ∃ c : Vec (𝔣.cxR τ ρ).X (Sh.top (n + 1) 𝔫.K), c.IsProj (OrdinaryComplexParts.act _ e) ∧ ∀ T, c.val (OrdinaryComplexParts.op _ T) = val T)
include hZ supp crit

theorem rules : val 0 = 0 ∧ val 1 = 1 ∧ ∀ v i T, val (T * 𝔫.hecke _ S _ v i) = val (𝔫.hecke _ S _ v i) * val T ∧ val (𝔫.hecke _ S _ v i * T) = val (𝔫.hecke _ S _ v i) * val T := by
  obtain ⟨x, l, one, hv, ex, el⟩ := PurityFamilies.exists_eigen hZ supp crit
  exact ⟨by rw [← hv, RingHom.map_zero]; exact l.map_zero, by rw [← hv, rep_one, one], fun v i T =>
    ⟨by rw [← hv, rep_mul, ex, LinearMap.map_smul, l.map_smul, hv, smul_eq_mul], by rw [← hv, rep_mul, el, hv]⟩⟩

theorem on_of {G : _ →+* B} (h : G.comp 𝔣.ι = ρ) (eig : ∀ v : TamePrime D.K, v.1 ∉ S.primes → ∀ i, G ((uT _ D.K n).rev v i) = val (𝔫.hecke _ S _ v.1 i)) : 𝔣.CutsOutRankOneEigenmodule τ G e val := by
  subst h
  exact on_iff.2 ⟨fun v m i T => by rw [eig v m]; exact (rules hZ supp crit).2.2 v i T, crit⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ScalarCompressions
