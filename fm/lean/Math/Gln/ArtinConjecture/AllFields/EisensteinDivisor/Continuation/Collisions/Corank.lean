import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.Reflection
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Collisions.SelmerRank
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open ArtinSoluble.Iwasawa
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)} {w : F.Prime}

section
variable {σ : Spot Th T j} (fam : σ.Family b)

noncomputable def closedPt : Point (Iwasawa fam.A T.LevelClassGroup) := Point.comap ⟨residue σ.Λ⟩ fam.f

def low (a : Fin (j + 1)) : Fin (n + 2) := a.castLE (by omega)

theorem fam_χ (a g) : residue _ (σ.π (σ.δ.chr (T.glob (low a) (T.toCl g)))) = residue _ (fam.f (algebraMap _ _ (fam.P.χ a g))) := by
  have t0 (i) := (residue_eq_zero_iff _).2 (fam.above.t_mem i)
  have diag (x y i) : residue _ (triangularAlgebraMul (fam.P.map (fam.f.comp (algebraMap fam.A _))).t x y i i) = residue _ (x i i) * residue _ (y i i) := by
    rw [← Matrix.map_apply (f := residue σ.Λ), map_orderMul, show residue σ.Λ ∘ (fam.P.map (fam.f.comp (algebraMap fam.A _))).t = 0 from funext t0]
    exact triangularAlgebraMul_zero_diag ..
  have := chr_sum (f := (residue _).comp (fam.f.comp (algebraMap fam.A _))) fam.pt σ.deep t0 (fam.torus.map (residue _)) (fun w hw d i => by
    obtain ⟨k, uk, hk⟩ := fam.above.tame w hw d.not_wild
    have one := congrArg (residue _) ((hk 1 (one_mem _)).2 i)
    simp only [unipotentConj, groupMul_y_eq_algebraMul, diag, show ((fam.P.map (fam.f.comp (algebraMap fam.A _))).x 1).y i i = 1 by simp [fam.pt.one],
      show T.loc w.place (1 : F.G) = 1 from (T.locHom _).map_one, map_one, mul_one, Units.val_one] at one
    rw [torusCoordinate_map, rt, ← (hk _ (frob_mem w)).2]
    simp only [unipotentConj, groupMul_y_eq_algebraMul, diag]
    rw [mul_right_comm, one, one_mul]; rfl) a (fam.hypU.artin_section (T.toCl g))
  rwa [Pt.coe_chr_map, Pt.coe_chr_map, Pt.chr_pull, Sh.head_emb (by omega)] at this

theorem exists_diag (a : Fin (j + 1)) : ∃ ρ : MatRep F.G Unit (closedPt fam).k, (∀ g, ρ g () () = fam.M.base (closedPt fam).k g a a) ∧
    IsChar T (Iwasawa fam.A T.LevelClassGroup) ρ (T.ratios σ.δ.centre (low a) j.succ) := by
  obtain ⟨x₀, r, _, -, same, jt⟩ := fam.joint
  let φ : Pt ℤ_[p] T.LevelClassGroup (Iwasawa fam.A T.LevelClassGroup) := ((x₀.germ T.LevelClassGroup).pull ((T.glob a).prod (.id _))).zp
  have e : (φ.map fam.f).map (residue _) = (((σ.δ.map σ.π).map (residue _)).pull (T.glob (low a) / T.glob j.succ)).zp := by
    rw [← Pt.padicIntPoint_map, ← Pt.map_pull, jt, Pt.map_pull, Pt.pull_pull, ← Pt.padicIntPoint_map, ← Pt.map_pull, ← Pt.map_pull]
    refine congrArg (fun x : Pt O T.LevelClassGroup (ResidueField σ.Λ) => x.zp) (Pt.pull_congr _ fun c => ?_)
    rw [ArtinAllFields.Sheet.glob_div, map_mul]
    refine (map_mul _ (head T _ _ (r (T.emb a (T.sec c)))) _).trans (congrArg (· * _) (Units.ext ((same _).trans ?_)))
    rw [Sh.head_emb (by omega)]; rfl
  have e (μ) : residue _ (φ.map fam.f μ) = residue _ (σ.π ((σ.δ.pull (T.glob (low a) / T.glob j.succ)).zp μ)) := RingHom.congr_fun e μ
  refine ⟨(uRep T).map ((closedPt fam).f.comp φ), fun g => ?_, φ, pt_local φ fun c u => ?_, Ideal.ext fun μ => ?_, rfl⟩
  · change residue _ (φ.map fam.f (uRep T g () ())) = residue _ (fam.f (fam.M g a a))
    have tw := RingHom.congr_fun fam.twist (of O (T.toCl g))
    rw [RingHom.comp_apply, mapCoeff_of, ← Pt.coe_chr (Pt.map _ _), Pt.coe_chr_map, Pt.chr_pull] at tw
    rw [e, uRep_apply, ← Pt.coe_chr, Pt.character_padicIntPoint, Pt.chr_pull, ArtinAllFields.Sheet.glob_div, fam.M_apply, fam.ρ_eq, GPt.mat, toMat_apply, wt_self, one_mul]
    simp only [map_mul, Units.val_mul]
    rw [tw, mul_comm]
    exact congrArg _ (fam_χ fam a g)
  · rw [Pt.character_padicIntPoint, Pt.chr_pull, Pt.coe_chr, Pt.germ_of] at u
    have : IsUnit (x₀ (of O (T.glob a c) - 1)) := by simpa [-isUnit_map_iff, Pt.coe_chr] using u.map (aug fam.A T.LevelClassGroup)
    simpa [-isUnit_map_iff] using this.of_map.map (aug O _)
  · change residue _ (φ.map fam.f μ) = 0 ↔ _
    rw [e, residue_eq_zero_iff]
    exact mem_max σ.π

theorem fam_tri (g) (a c : Fin (j + 1)) (lt : c < a) : fam.M.base (closedPt fam).k g a c = 0 := by
  change residue _ (fam.f (fam.M g a c)) = 0
  have : residue _ (fam.f (algebraMap fam.A _ (fam.P.t ⟨c, by omega⟩))) = 0 := (residue_eq_zero_iff _).2 (fam.above.t_mem _)
  rw [fam.M_apply, fam.ρ_eq, GPt.mat, toMat_apply, wt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨c, by omega⟩), if_pos ⟨le_rfl, lt⟩]
  simp only [map_mul, this, zero_mul, mul_zero]

theorem corank_le_closed (y : Point σ.Λ) : fam.corank y ≤ fam.corank ⟨residue σ.Λ⟩ := by
  obtain ⟨k, B, u, h⟩ := fam.exists_matrix
  rw [fam.corank_eq h, fam.corank_eq h]
  exact null_mono _ ((le_maximalIdeal_of_isPrime y.ker).trans ker_residue.ge)
end

variable {𝒜 : Base O (n + 1) b S} {z : Point 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z.ker) {i : Fin (n + 2)} {V : Finset F.Prime}

include 𝒱 in
theorem I0_le_ker : I0 _ b S ≤ (z.comap 𝒜.ι).ker := (Ideal.map_le_iff_le_comap (f := 𝒜.ι) (K := z.ker)).1 ((I0_le 𝒱).trans 𝒱.centre.le)

theorem le_corank (sep : ∀ w ∈ T.primes, Deep w → (z.comap 𝒜.ι).pt.Sep w) :
    (z.comap 𝒜.ι).corank j.castSucc j.succ ≤ 𝒱.fam.corank ⟨residue 𝒱.σ.Λ⟩ := by
  have h0 : I0 _ b T ≤ ((z.comap 𝒜.ι).at 𝒱.le).ker := Ideal.span_le.2 fun x m => I0_le_ker 𝒱 (Ideal.subset_span (by
    obtain rfl | ⟨i, rfl⟩ := m <;> simp))
  obtain ⟨ρ, e, ch⟩ := exists_diag 𝒱.fam (.last _)
  obtain ⟨ℓ, rep, hℓ⟩ := exists_ratioRep h0 j.castSucc j.succ
  rw [(ratios_eq 𝒱).1] at ch
  rw [← corank_at (I0_le_ker 𝒱) 𝒱.le 𝒱.σ.deep, corank_eq_selmerCorank h0 𝒱.σ.deep Fin.castSucc_lt_succ
    (fun w hw d => by rw [Point.pt_at]; exact sub_ne_zero.1 (sep w hw d Fin.castSucc_lt_succ.ne).ne_zero) ℓ hℓ, ← ch.selmerCorank_eq h0 rep hℓ]
  have base {A : Type} [CommRing A] [IsCNL A] {ρ : MatRep F.G (Fin (j + 1)) A} (h : ρ.IsRep A T.set) (y : Point A) := h.base y.k
  refine selmerCorank_last_le ?_ (base 𝒱.fam.isRep _) ch.isRep (fam_tri 𝒱.fam) e
  exact (residue_eq_zero_iff _).2 (𝒱.fam.smooth.2.1 0)

theorem corank_of_coranks {y : Point (Y n b T)} (h0 : I0 n b T ≤ y.ker) (ok : Ok n b T) (h : y.coranks = n) {a c} (lt : a < c) :
    y.corank a c = if a.1 + 1 = c.1 then 1 else 0 := by
  have le (c a : Fin (n + 1)) (_ : a ∈ Finset.Iio c) : (if a.1 + 1 = c.1 then 1 else 0) ≤ y.corank a c := by
    split_ifs with k
    exacts [corank_pos h0 ok (.inl k), Nat.zero_le _]
  refine ((Finset.sum_eq_sum_iff_of_le (le c)).1 ((Finset.sum_eq_sum_iff_of_le fun c _ => Finset.sum_le_sum (le c)).1 (Eq.trans ?_ h.symm)
    c (Finset.mem_univ _)) a (Finset.mem_Iio.2 lt)).symm
  have (c : Fin n) (a : Fin (n + 1)) : a.1 + 1 = c.succ.1 ↔ a = c.castSucc := by simp [Fin.ext_iff]
  simp only [Fin.sum_univ_succ, this, Finset.sum_ite_eq']
  simp

theorem corank_le (sp : ((z.comap 𝒜.ι).at 𝒱.le).Special V i j.succ) (deep : ∀ v ∈ V, Deep v → (z.comap 𝒜.ι).coranks = n + 1)
    (y : Point 𝒱.σ.Λ) : 𝒱.fam.corank y ≤ 2 := by
  choose ρ e ch using exists_diag 𝒱.fam
  rw [(ratios_eq 𝒱).1] at ch
  have key (a) (lt : a < j.succ) (ℓ : MatRep F.G Unit ((z.comap 𝒜.ι).at 𝒱.le).k) (hℓ : ∀ g, ℓ g () () = ((z.comap 𝒜.ι).at 𝒱.le).pt.ratio a j.succ g) :
      selmerCorank (Y (n + 1) b T) T ℓ ≤ (if a.1 + 1 = j.succ.1 then 1 else 0) + if a = i then 1 else 0 := by
    have only {w} (hw : w ∈ T.primes) (d : Deep w) (k) := only_of_mild sp.toMild hw lt (collides_of_frob sp.le d k)
    by_cases! k : ∀ w ∈ T.primes, Deep w → ((z.comap 𝒜.ι).at 𝒱.le).pt.χ a (frob w) ≠ ((z.comap 𝒜.ι).at 𝒱.le).pt.χ j.succ (frob w)
    · rw [← corank_eq_selmerCorank sp.le 𝒱.σ.deep lt k ℓ hℓ]
      obtain rfl | ne := eq_or_ne a i
      · exact sp.corank_le.trans (by rw [if_pos rfl]; split_ifs <;> rfl)
      · exact (sp.corank a _ lt (by simpa)).trans_le (Nat.le_add_right ..)
    obtain ⟨v, hv, d, k⟩ := k
    obtain ⟨m, rfl, -⟩ := only hv d k
    rw [if_pos rfl, ← corank_of_coranks (I0_le_ker 𝒱) 𝒱.ready.toOk (deep v m d) lt, ← corank_at (I0_le_ker 𝒱) 𝒱.le 𝒱.σ.deep]
    exact selmerCorank_le_succ sp.le 𝒱.σ.deep lt hℓ hv d fun w hw d k => Finset.card_le_one.1 sp.card _ (only hw d k).1 _ m
  refine (corank_le_closed 𝒱.fam y).trans ((selmerCorank_le_sum (fun a => (ch a).isRep) (fam_tri 𝒱.fam) e).trans ?_)
  refine (Finset.sum_le_sum (g := fun a => (if a = Fin.last _ then 1 else 0) + if a = ⟨i, sp.lt⟩ then 1 else 0) fun a _ => ?_).trans
    (by simp [Finset.sum_add_distrib])
  obtain ⟨ℓ, rep, hℓ⟩ := exists_ratioRep sp.le (low a) j.succ
  rw [(ch a).selmerCorank_eq sp.le rep hℓ]
  exact (key (low a) a.2 ℓ hℓ).trans (by simp [Fin.ext_iff, low])

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
