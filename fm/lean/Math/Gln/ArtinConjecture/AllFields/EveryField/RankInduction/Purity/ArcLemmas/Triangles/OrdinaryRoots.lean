import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteTriangle
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcTriangles
open IsLocalRing Gal
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] {D : Setting p} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem faces_inv (C : Cut n) (hb : b + 2 * D.b ≤ C.k) (h : C.c + b + D.N ≤ n + 1) (𝔈 m) : (block 𝔱 h).Inv 𝔱.𝔫.X (faces S 𝔱 C 𝔈 m) := by
  have k {N k k' : ℕ} (e : k + k' = N) (B : Sh.Blk N D.N 𝔱.𝔫.K) (h : ∀ v ∈ B.V, B.o v + D.N ≤ k ∨ k ≤ B.o v) : B.Inv 𝔱.𝔫.X (𝔱.𝔫.faces k k' S 𝔈 m) := by
    subst e; exact Sh.Face.blk_inv (𝔱.𝔫.isLev S m) h 𝔈
  have : C.edge + 1 + (n - C.edge) = n + 1 ∧ (C.c + b + (2 * D.b + 1) ≤ C.edge + 1 ∨ C.edge + 1 ≤ C.c + b) := by
    have := C.sum
    unfold Cut.c Cut.edge; cases C.first <;> simp only [cond] <;> omega
  exact k this.1 _ fun _ _ => this.2

section
variable {𝔣 : Frame W n S} (ν : NumberedSplittingAlgebra 𝔣)

theorem st_alg (j a) : ν.st j (algebraMap 𝔣.Λ _ a) = algebraMap ν.Λ _ (algebraMap _ _ a) := (ν.st j).commutes a

theorem ok (dp : S.IsDeep) : ν.y.st.Ok := ν.small.ok dp fun u => IsScal.p_mem (O := W) <| by
  obtain ⟨e, -⟩ := ν.disc
  simpa only [map_natCast] using (u.map e.symm).map MvPowerSeries.constantCoeff

theorem st_padic (dp : S.IsDeep) (j z) : ν.st j (algebraMap ℤ_[p] _ z) = algebraMap _ _ z := by
  have {A : Type} [CommRing A] (st : Sh.IsSt p A) (f g : ℤ_[p] →+* A) : f z = g z := by
    obtain ⟨_, _, n⟩ := st
    rw [ArtinSoluble.padicHom_unique n.not_isUnit f g]
  exact this ((ok ν dp).ring j) ((ν.st j).toRingHom.comp (algebraMap _ _)) _

theorem st_δ (i : StageIndex₂) (k) (v : WildPrime D.K) (g) : ν.st i.1 ((𝔣.y.st.at_ i).δ k (S.loc v.1.place g)) = (ν.y.st.at_ i).δ k (S.loc v.1.place g) := by
  have e := ν.same.δ k (S.loc v.1.place g)
  rw [show S.part {v | Wild v.1} (S.loc v.1.place g) = S.loc v.1.place g from S.ext_proj fun u => by
    rw [S.proj_part]; split_ifs with m
    · rfl
    · rw [S.loc_place, S.proj_incl_of_ne fun e => m (show Wild u.1 from e ▸ v.2)]] at e
  exact (st_alg ν i.1 _).trans (congrArg (fun u : ν.Λˣ => algebraMap ν.Λ (Sh.TruncatedStageRing ν.Λ i.1) u) e.symm)

def value (f : OO ν.Λ →+* B) : 𝔣.Λ →+* B := (f.comp ν.oo).comp ((Sh.lim 𝔣.Λ).comp (algebraMap _ _))

theorem value_eq (f : OO ν.Λ →+* B) (a) : value ν f a = f.comp (Sh.lim _) (algebraMap ν.Λ _ (algebraMap _ _ a)) :=
  congrArg f ((ν.ultrapowerMap_lim _).trans (congrArg (Sh.lim ν.Λ) (funext fun i => st_alg ν i.1 a)))

theorem value_w {f : OO ν.Λ →+* B} (w : f (ν.oo 𝔣.wInLimitRing) = 0) : value ν f (.X 𝔣.w) = value ν f 0 :=
  (congrArg (f.comp ν.oo) (Sh.lim_red 𝔣.Λ fun _ => .X 𝔣.w)).trans (w.trans (map_zero _).symm)

variable (𝔱) in
theorem value_δ (h : b + D.N ≤ n + 1) {f : OO ν.Λ →+* B} (wt : 𝔣.weightIdeal₂ (blk D b) ≤ RingHom.ker (f.comp ν.oo)) (u) (a : Fin D.N)
    (γ : Dec (𝔱.V.idx u).1.1) (m : γ.1.1 ∈ (𝔱.V.idx u).1.1.place.I) : value ν f (𝔣.y.δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place γ.1)) =
      value ν f (algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h a)).val) := by
  have {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z] {l : X →+* Y} {ι : Y →+* Z} {I : Ideal Z} {g : Y →+* B} (le : I.comap ι ≤ RingHom.ker g) {a b}
      (e : (Ideal.Quotient.mk I).comp (ι.comp l) a = (Ideal.Quotient.mk I).comp (ι.comp l) b) : g (l a) = g (l b) :=
    (RingHom.sub_mem_ker_iff g).1 (le (by simpa [Ideal.Quotient.eq] using e))
  exact this (l := Sh.lim 𝔣.Λ) wt (InductionComplexes.weights 𝔱 h 𝔣 Ideal.mk_ker.ge u a γ m)
end

theorem st_roots (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (dp : S.IsDeep) (b) (i : StageIndex₂) (u k) : ν.st _ (𝔱.roots n b S i u k) = 𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a =>
    ((ν.y.st.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ *
      Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a)) u k := by
  have {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (q k : ℕ) (e : ℤ) {x y : Aˣ} {x' y' : Bˣ} (a : φ x = x') (b : φ y = y') :
      φ (q ^ k * ((x ^ e)⁻¹ * y).1) = q ^ k * ((x' ^ e)⁻¹ * y').1 := by
    have : Units.map φ.toMonoidHom (x ^ e)⁻¹ = (x' ^ e)⁻¹ := by rw [map_inv, map_zpow, show Units.map φ.toMonoidHom x = x' from Units.ext a]
    rw [Units.val_mul, map_mul, map_mul, b, map_pow, map_natCast, ← this]; rfl
  exact this (ν.st i.1).toRingHom _ _ _ (st_δ ν i _ _ _) (st_padic ν dp _ _)

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas.ArcTriangles
