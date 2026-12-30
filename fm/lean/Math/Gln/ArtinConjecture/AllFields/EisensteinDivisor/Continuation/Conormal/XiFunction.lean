import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.RestrictionAbove
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.XiFunction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open scoped FamilyConstruction

theorem ConormalRestriction.xi (I : Th.ComplexesTheorems) (G : Th.IsGalois S j) (σ : Spot Th S j) {A R : Type} [CommRing A] [IsCNL A] [PComplete p A] [CommRing R] [IsCNL R]
    (l : σ.Λ →+* R) [IsLocalHom l] {P : GPt F j A} {f : Pt A S.LevelClassGroup R} (fl : IsFlagged S A P) {ρ : MatRep F.G (Fin (j + 1)) A}
    (ρ_eq : ∀ g, ρ g = P.mat g) (ab : (P.map (f.comp (algebraMap A _))).Above ((σ.δ.map (l.comp σ.π)).pull (head S (j + 1) _)))
    (x₀ : Pt O (S.Tor (j + 1)) A) [IsLocalHom x₀]
    (joint : ((x₀.germ S.LevelClassGroup).map f).map (residue R) = ((σ.δ.map (l.comp σ.π)).pull ((head S (j + 1) _).coprod (S.glob j.succ)⁻¹)).map (residue R))
    (tw : ∀ c, l (σ.π (σ.δ (of O (S.emb j.succ (S.sec c⁻¹))))) = f (of A c)) :
    ∃ M M₁ : MatRep F.G (Fin (j + 1)) (Iwasawa A S.LevelClassGroup), (∀ g, M g = of A (S.toCl g) • (ρ g).map (algebraMap A _)) ∧
      (∀ g, M₁ g = padicIntHom p A (F.ε g) • M g) ∧ Ideal.span {l σ.eis.L} = (M.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f ∧
      Ideal.span {l σ.eis.L₁} = (M₁.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f := by
  have : PComplete p R := .of_mem (maximalIdeal _) (map_natCast l p ▸ (FamilyConstruction.mem_max l).2 (PComplete.mem_maximalIdeal p _))
  have : IsCNL (Iwasawa A S.LevelClassGroup) := by constructor
  have : IsLocalHom (x₀.germ S.LevelClassGroup) := ⟨fun μ u => .of_map (prodEquiv O _ _) μ (.of_map (mapCoeff S.LevelClassGroup x₀) _ u)⟩
  have near := Sh.near_low σ.eis_le σ.sp1
  have cen : ((FamilyConstruction.low σ).map l).centre = (σ.δ.pull (head S (j + 1) _)).centre := by rw [Pt.centre_map, Pt.centre_map]
  have on := I.on_map σ.large (FamilyConstruction.on_low σ I) (g := l) (.of_complete (cen ▸ near.seed))
  have gl (c : S.LevelClassGroup) : head S (j + 1 + 1) _ (S.glob (.last _) c)⁻¹ = S.glob j.succ c⁻¹ := by rw [← map_inv]; exact Sh.head_emb (by omega) _ _
  have key (e : S.LevelClassGroup →* ℤ_[p]ˣ) (s : ℕ) (hs : p ∣ s) (he : ∀ g, (e (S.toCl g) : ℤ_[p]) = 1 + s * F.dε g) :
      ∃ M : MatRep F.G (Fin (j + 1)) (Iwasawa A S.LevelClassGroup), (∀ g, M g = padicIntHom p A (e (S.toCl g)) • of A (S.toCl g) • (ρ g).map (algebraMap A _)) ∧
      Ideal.span {l (σ.eis.L + s * σ.eis.L')} = (M.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f := by
    have one (R : Type) [CommRing R] [IsLocalRing R] [PComplete p R] (c : S.LevelClassGroup) : padicIntHom p R (e c) - 1 ∈ maximalIdeal R := by
      rw [← S.toCl_out c, he, map_add, map_one, add_sub_cancel_left, map_mul, map_natCast]
      exact Ideal.mem_of_dvd _ ((Nat.cast_dvd_cast hs).mul_right _) (PComplete.mem_maximalIdeal p R)
    obtain ⟨y, fst, val, snd, res⟩ := FamilyConstruction.exists_val (x := (σ.δ.map (l.comp σ.π)).pull (head S (j + 1 + 1) _)) σ.θ
      (by rw [Sh.head_trunc]; exact on.near.over cen.le) ((Units.map (padicIntHom p R).toMonoidHom).comp e) (one R) s (fun g => by simp [he])
    replace fst : y.fst = (FamilyConstruction.low σ).map l := fst.trans (Sh.head_trunc _)
    replace snd (c : S.LevelClassGroup) : (y.snd.chr c : R) = padicIntHom p R (e c) * f (of A c) := by rw [snd, Pt.chr_pull, gl, ← tw, mul_comm]; rfl
    obtain ⟨M, hM, eq⟩ := FamilyConstruction.exists_xi (A := Iwasawa A S.LevelClassGroup) (f := f) (y := y)
      (fl.map (algebraMap A (Iwasawa A S.LevelClassGroup)) (by simp only [ringJacobson_eq_maximalIdeal]; exact fun _ => (FamilyConstruction.mem_max _).2) (algebraMap A _) fun _ => rfl)
      (PComplete.mem_maximalIdeal p _) (fun C _ _ q _ => fst ▸ above_map ab q) σ.large (by rw [fst, Pt.centre_map]; exact FamilyConstruction.chain_low σ) I
      (G.katz S (.refl S) (fun _ a b => (b a).elim) σ.katz) (fst ▸ on) (fst ▸ cen.le) (x₀.germ S.LevelClassGroup) (by
        rw [res, joint, Pt.pull_pull]
        refine congrArg (Pt.map · _) (Pt.pull_congr _ fun t => ?_)
        change Pt.chr _ (head S _ _ (S.trunc _ t.1 * (S.glob _ t.2)⁻¹)) = Pt.chr _ (head S _ _ t.1 * (S.glob _ t.2)⁻¹)
        rw [map_mul, map_mul, map_mul, gl, map_inv, ← Pt.chr_pull, ← Pt.chr_pull, Sh.head_trunc, Pt.chr_pull])
      (fun c fin => by
        have lo : (tors O _).map σ.δ ≤ RingHom.ker σ.π := σ.ker ▸ le_sup_of_le_left (le_sup_of_le_right (Ideal.map_mono le_sup_left))
        rw [Ideal.map_le_iff_le_comap] at lo
        have t : σ.π (σ.δ (of O (S.emb j.succ (S.sec c⁻¹)))) = 1 :=
          congrArg Units.val ((Pt.augIdeal_le_ker (σ.δ.map σ.π)).1 lo _ ((S.glob j.succ).toMonoidHom.isOfFinOrder fin.inv))
        obtain ⟨η, hη, -, -, z, -⟩ := F.exists_cyc
        have := F.ε_eq (S.out c)
        rw [(z _).1 (SelmerMatrixPencil.torsion_padic (hη S) (by rwa [S.toCl_out])), Units.val_one, left_eq_add, mul_eq_zero] at this
        rw [snd, ← tw, t, ← S.toCl_out c, he, this.resolve_left F.cast_q_ne_zero]; simp)
      ((Units.map (padicIntHom p _).toMonoidHom).comp e * univChar A S.LevelClassGroup)
      (fun c u => one A c (by simpa [← map_padicIntHom₂ (algebraMap A (Iwasawa A S.LevelClassGroup)), -map_padicIntHom₂] using u.map (aug A S.LevelClassGroup))) fun c => by rw [snd]; simp
    refine ⟨M, fun g => ?_, ?_⟩
    · rw [hM, ← smul_assoc, Algebra.smul_def (padicIntHom p A _), map_padicIntHom₂, GPt.mat_map, ρ_eq]; rfl
    · rw [← eq, val, Sh.L_head σ.θ (g := l.comp σ.π) near on.near le_rfl, aug_mapCoeff, ← Fld.Lev.map_int _ Fld.Lev.isFn_dε, map_add, map_mul, map_natCast,
        σ.L_eq, σ.L'_eq]; rfl
  obtain ⟨M, hM, eq⟩ := key 1 0 (dvd_zero _) (by simp)
  obtain ⟨e, he⟩ : ∃ e : S.LevelClassGroup →* ℤ_[p]ˣ, ∀ g, e (S.toCl g) = F.ε g := ⟨_, S.desc_toCl (χ := (F.ε : F.G →* ℤ_[p]ˣ)) S.has_ε⟩
  obtain ⟨M₁, hM₁, eq₁⟩ := key e F.q SelmerMatrixPencil.p_dvd_q fun g => he g ▸ F.ε_eq g
  simp only [MonoidHom.one_apply, Units.val_one, map_one, one_smul, Nat.cast_zero, zero_mul, add_zero] at hM eq
  exact ⟨M, M₁, hM, fun g => by rw [hM₁, hM, he], eq, by rwa [Eis.L₁, σ.q_eq]⟩

end ArtinAllFields.EisensteinContinuation₃
