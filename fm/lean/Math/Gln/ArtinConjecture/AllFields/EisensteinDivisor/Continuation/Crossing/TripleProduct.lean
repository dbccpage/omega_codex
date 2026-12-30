import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.Conjugation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.JordanBlockPole
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Above
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.XiFunction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.BasicPoints.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.Algebra
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.SectionFive.SpecialPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']
open scoped PlainPoints

@[local simp] theorem t_map (P : GPt F n R) (f : R → R') : (P.map f).t = f ∘ P.t := rfl

theorem isUnit_quot [IsLocalRing R] {P : GPt F (n + 1) R} (t : ∀ j, ¬ IsUnit (P.t j)) {w}
    (inv : P.χ (.last _) (frob w)⁻¹ * P.χ (.last _) (frob w) = 1) (s : P.Sep w) : IsUnit (P.quot (frob w) - 1).det := by
  convert isUnit_det (t := Fin.init P.t) (funext fun _ => (residue_eq_zero_iff _).2 (t _)) (X := P.χ (.last _) (frob w)⁻¹ • InitialPoints₂.top (P.x (frob w)).y - 1)
    (fun a => (residue_ne_zero_iff_isUnit _).2 ?_) using 2
  · show _ = toMatLin _ _
    rw [map_sub, map_smul]; exact congrArg _ (toMat_one _).symm
  have := (IsUnit.of_mul_eq_one _ inv).mul (s a.castSucc_ne_last)
  rw [mul_sub, inv] at this
  simpa [GPt.χ] using this

theorem χ_inv {P : GPt F (n + 1) A} (h : IsLocPt b S P) (z : P.t (.last n) = 0) (f : A →+* R) (g) : (P.map f).χ (.last _) g⁻¹ * (P.map f).χ (.last _) g = 1 := by
  obtain ⟨χ, e⟩ := h.exists_last z
  simp [← map_mul, ← (e _).1]

section
variable (P : GPt F (n + 1) R) (f : R →+* R')
theorem quot_map (g) : (P.map f).quot g - 1 = f.mapMatrix (P.quot g - 1) := by
  rw [map_sub, map_one]; congr 1; ext; simp [GPt.quot, toMat_apply, map_wt, Fin.comp_init]
theorem col_map (g) : (P.map f).col g = f ∘ P.col g := by ext; simp [GPt.col, GPt.entry]
theorem row_map (g) : (P.map f).row g = f ∘ P.row g := by ext; simp [GPt.row, GPt.lastRow, map_wt, Fin.comp_init]

abbrev ϑ := thetaAt P.col P.row P.colSplit P.rowSplit P.corner

theorem ϑ_map {v} (u : ¬ Wild v → IsUnit (P.quot (frob v) - 1).det) (g) : ϑ (P.map f) v g = f (ϑ P v g) := by
  have a : (P.map f).rowSplit v = f ∘ P.rowSplit v := by ext; simp [GPt.rowSplit, GPt.lastRow, map_wt, Fin.comp_init, ← map_unipotentInverse]
  have c : (P.map f).colSplit v = f ∘ P.colSplit v := by
    unfold GPt.colSplit; split_ifs with w <;> ext i; · simp
    rw [Function.comp, f.map_mulVec, quot_map, col_map, inv_eq_left_inv (B := f.mapMatrix (P.quot (frob v) - 1)⁻¹)]; · rfl
    rw [← map_mul, nonsing_inv_mul _ (u w), map_one]
  simp [thetaAt, a, c, col_map, row_map, apply_ite f, f.map_dotProduct, GPt.corner]
end

theorem exists_arrows [Algebra A R] {P : GPt F (n + 1) A} (h : IsLocPt b S P) (z : P.t (.last n) = 0) (hS : S.IsDeep) {Q} (e : Q = P.map (algebraMap A R))
    (u : ∀ w ∈ S.primes, Deep w → IsUnit (Q.quot (frob w) - 1).det) : ∃ M : MatRep F.G (Fin (n + 1)) R, ⇑M = Q.quot ∧ M.IsRep A S.set ∧
    IsArrow A S M Q.col Q.colSplit false ∧ IsArrow A S M.dual Q.row Q.rowSplit true ∧ IsCorner A S Q.col Q.row Q.corner := by
  subst e
  have z' : algebraMap A R (P.t (.last n)) = 0 := by rw [z, map_zero]
  have fl := isFlaggedPoint_map h (algebraMap A R)
  rw [IsFlaggedPoint, toAlgebra_algebraMap] at fl
  obtain ⟨M, e, r, c, a, k, s⟩ := fl.exists_arrows z'
  refine ⟨M, e, by first | exact r h.2 | exact r, ⟨c, fun v m up g hg => ?_⟩, a, k⟩
  by_cases w : Wild v; · exact s v w up g hg
  have d := InitialPoints₂.deep_of_mem hS m w
  rw [e]; exact h.col_split _ z' d ((isUnit_iff_isUnit_det _).2 (u v m d)) hg

theorem exists_factor [Nontrivial R] {P : GPt F n A} {ι : O →+* A} {f : A →+* R} {x} (h : IsLocPt b S P) (hx : P.ToTorus b S ι f x) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : B →+* R) (k : A →+* B) (y : Pt O _ B), Function.Injective g ∧ IsLocalHom k ∧ IsLocalHom y ∧
      g.comp k = f ∧ y.map g = x := by
  obtain ⟨B, _, _, j, g, δ, fin, rfl, -, one, rfl⟩ := hx
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top g)
  have s := Ideal.Quotient.mk_surjective (I := RingHom.ker g)
  have : IsCNL (B ⧸ RingHom.ker g) := isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have : IsLocalHom j := ((local_hom_TFAE j).out 5 1).1 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' j fin.to_isIntegral (maximalIdeal B)))
  have hp : (p : B) ∈ maximalIdeal B := map_natCast j p ▸ map_nonunit j _ h.2
  have : IsLocalHom (Pt.ofChr (j.comp ι) δ) := ⟨fun μ u => (Iwasawa.isUnit_iff ..).2 <| not_not.1 fun n => by
    obtain ⟨r, e⟩ := Ideal.mem_span_singleton.1 (IsCoef.maximalIdeal_eq.le n)
    have o : (Units.map (residue B).toMonoidHom).comp δ = 1 := MonoidHom.ext fun a => Units.ext (Ideal.Quotient.eq.2 (one a))
    have z : (p : ResidueField B) = 0 := (residue_eq_zero_iff _).2 hp
    refine (u.map (residue B)).ne_zero ?_
    rw [← Pt.map_apply, Pt.ofChr_map _ _ ⟨_, inferInstance, hp, one⟩ (by rw [o]; exact ⟨⊥, inferInstance, z, by simp⟩), o]
    simp [e, z]⟩
  exact ⟨_, _, inferInstance, g.kerLift, (Ideal.Quotient.mk _).comp j, (Ideal.Quotient.mk _).comp (Pt.ofChr (j.comp ι) δ), g.kerLift_injective, RingHom.isLocalHom_comp _ _,
    RingHom.isLocalHom_comp _ _, rfl, rfl⟩

variable {σ : Spot Th S j} (fam : σ.Family b)

variable (σ) in
theorem chain_low : EisensteinLadder.IsChainPt (PlainPoints.low σ).centre := by
  rw [Pt.centre_map]
  refine ⟨σ.f1, σ.deep, σ.large, (Sh.near_low σ.eis_le σ.sp1).seed, fun a c e => ?_⟩
  rw [Sh.ratios_head _ PlainPoints.lle]; exact (σ.sp1.link _ _ e (PlainPoints.castLE_lt_succ c).ne).zeta_mem

theorem chr_f (g) : fam.f.chr (S.toCl g) = PlainPoints.gl σ j.succ g⁻¹ := Units.ext <| by
  have := DFunLike.congr_fun fam.twist (Iwasawa.of O (S.toCl g))
  rw [RingHom.comp_apply, Iwasawa.mapCoeff_of, ← Pt.coe_chr, ← Pt.coe_chr, ← Pt.map_pull, Pt.chr_pull] at this
  rw [this, map_inv]; exact congrArg _ (map_inv _ _)

theorem M_map (h : σ.Λ →+* R) (g) : fam.M.map (h.comp fam.f) g = h (PlainPoints.gl σ j.succ g⁻¹) • ((PlainPoints.pt fam).map h).mat g := by
  show (fam.M g).map (h.comp fam.f) = _
  rw [fam.M_eq, fam.ρ_eq, ← chr_f fam]; ext; simp [Pt.coe_chr, -RingHom.coe_comp]; rfl

theorem isGalois (H : Imports F Th n) (σ : Spot Th S j) : Th.IsGalois S j := H.ih F (.inl rfl) S σ.deep σ.large _ j.is_le

theorem exists_over {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [FFinite p A] [PComplete p A] [IsCNL R] [CharP (ResidueField R) p]
    {f : A →+* R} {x : Pt O Γ R} (x₀ : Pt O Γ A) (l : IsLocalHom x₀) (c : ∀ c, x (algebraMap O _ c) = f (x₀ (algebraMap O _ c)))
    (e : (x₀.map f).map (residue R) = x.map (residue R)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : B →+* R) (k : A →+* B) (y : Pt O Γ B), IsLocalHom k ∧ IsLocalHom y ∧ g.comp k = f ∧ y.map g = x := by
  have sm : Pt.Small p x₀.chr := ⟨_, inferInstance, PComplete.mem_maximalIdeal p A, fun a => by
    rw [Pt.coe_chr, ← x₀.map_one, ← map_sub]; exact map_nonunit x₀ _ fun u => by simpa using u.map (Iwasawa.aug O Γ)⟩
  have eq : (Pt.ofChr (.id A) x₀.chr).comp (Iwasawa.mapCoeff Γ (x₀.comp (algebraMap O _))) = x₀ :=
    (Pt.ofChr_eq _ sm (by simp) (by simp [Pt.ofChr_of _ sm])).trans (Pt.ofChr_chr x₀ sm)
  have := FFinite.of_completeNoetherianLocal p O
  obtain ⟨g, a, k, -⟩ := FamilyConstruction.exists_iwasawa_point_joint_lift (p := p) (residue_surjective (R := R)) (r := .id _) Function.surjective_id (x₀.comp (algebraMap O _)) f x
    ((residue R).comp (f.comp (Pt.ofChr (.id A) x₀.chr))) c (by simp)
    fun μ => (congrArg (fun y : Pt O Γ A => residue R (f (y μ))) eq).trans (DFunLike.congr_fun e μ)
  refine ⟨Iwasawa A Γ, _, {}, g, _, _, inferInstance, ⟨fun μ u => (Iwasawa.isUnit_iff ..).2 ?_⟩, a, k⟩
  have := u.map (Iwasawa.aug A Γ)
  rw [Iwasawa.aug_mapCoeff] at this
  exact .of_map (x₀.comp (algebraMap O _)) _ this

variable (σ) in
def pair : Pt O (S.Tor (j + 1) × S.LevelClassGroup) σ.Λ := (σ.δ.map σ.π).pull ((head S (j + 1) _).coprod (S.glob j.succ)⁻¹)

theorem pair_fst : (pair σ).fst = PlainPoints.low σ := by
  rw [pair, Pt.fst, Pt.pull_pull, Pt.map_pull]; exact congrArg (fun φ => (σ.δ.pull φ).map σ.π) (by ext1; simp)

theorem pair_snd (g) : (pair σ).snd.chr (S.toCl g) = PlainPoints.gl σ j.succ g⁻¹ := by
  rw [pair, Pt.chr_pull, Pt.chr_pull]; exact congrArg (σ.δ.map σ.π).chr (show _ = S.glob j.succ (S.toCl g⁻¹) by simp; rfl)

theorem exists_joint : ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (g : B →+* σ.Λ) (k : _ →+* B) (y : Pt O _ B),
    IsLocalHom k ∧ IsLocalHom y ∧ g.comp k = fam.f ∧ y.map g = pair σ := by
  obtain ⟨x₀, κ, l, -, hκ, e⟩ := fam.joint
  have := FamilyConstruction.charΛ σ
  have := FFinite.of_completeNoetherianLocal p fam.A
  refine exists_over (x₀.germ S.LevelClassGroup) ⟨fun μ u => (local_pull l (ContinuousMonoidHom.fst (S.Tor (j + 1)) S.LevelClassGroup)).1 μ ?_⟩ (fun c => ?_) ?_
  · rw [← Pt.germ_aug]; exact u.map (Iwasawa.aug fam.A S.LevelClassGroup)
  · rw [← Pt.map_apply (x₀.germ S.LevelClassGroup), e]; simp [pair, Pt.pull_apply, Pt.map_apply]
  simp only [e, pair, ← Pt.map_pull]
  refine Pt.pull_congr _ fun a => Units.ext ?_
  simp only [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.coprod_toFun, map_mul, Units.val_mul, Pt.coe_chr_map, hκ]

theorem above_near (H : Imports F Th n) [IsLocalRing R] (h : σ.Λ →+* R) (le : S.eis O _ ≤ ((PlainPoints.low σ).map h).centre) :
    ((PlainPoints.pt fam).map h).Above ((PlainPoints.low σ).map h) := by
  obtain ⟨B, _, _, g, k, y, _, l, ek, e⟩ := exists_joint fam
  have t (i) : h ((PlainPoints.pt fam).t i) ∈ maximalIdeal R := by
    obtain ⟨a, m, d⟩ : ∃ a ∈ S.U, tail (PlainPoints.low σ) i a ∣ fam.f (algebraMap _ _ (fam.P.t i)) := by
      have ab := fam.above
      rw [← ek] at ab ⊢
      exact tail_dvd (isGalois H σ) (chain_low σ) (x₀ := y.fst) (local_pull l _) (f := g) (by rw [← pair_fst, ← e]; rfl)
        ((fam.pt.map (algebraMap _ (Iwasawa fam.A S.LevelClassGroup))).map k) ab i
    refine Ideal.mem_of_dvd _ (map_dvd h d) ?_
    rw [tail, Pt.coe_chr, ← (PlainPoints.low σ).map_one, ← map_sub]
    refine (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem (I := ((PlainPoints.low σ).map h).centre)).1 <| Subgroup.pi_mem_of_mulSingle_mem (H := MonoidHom.ker _) _ fun k =>
      Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 <| (Fld.Lev.eis_le_iff.1 le).2 k _ (by split_ifs <;> simp [m])
  have t' (i) := (residue_eq_zero_iff _).2 (t i)
  refine above_map fam.above h t fun g i => (residue_eq_zero_iff _).1 ?_
  rw [map_sub, map_sub, sub_eq_zero]
  exact (CollisionDescent.chr_sum fam.pt σ.deep (by exact t') (fam.torus.map ((residue R).comp h))
    (fun w m _ i => above_loc fam.above (fun v => EisensteinLadder.Lo.uni_map (fam.pt.uni v) _) ((residue R).comp h) (fun l _ => t' l) m (frob_mem w)) i
    (fam.hypU.artin_section (S.toCl g))).symm

variable {fam} (H : Imports F Th n) [IsLocalRing R] {ψ : σ.Λ →+* R} {γ} (tr : fam.IsTriple ψ γ) (good : σ.eis.Good ((maximalIdeal R).comap ψ))
  (c : EisensteinLadder.IsChainPt ((PlainPoints.low σ).map ψ).centre) {f : B →+* R} {y : Pt O _ B} (l : IsLocalHom y) (e : y.map f = (σ.δ.map σ.π).map ψ)
  {Q : GPt F (j + 1) B} (h : IsLocPt b S Q) (z : Q.t (.last _) = 0) (ab : (Q.map f).Above (((σ.δ.map σ.π).map ψ).pull (head S _ _)))
  (sep : ∀ w ∈ S.primes, Deep w → (Q.map f).Sep w) (a a' : S.U₀)
include H tr good c l e h z ab sep

theorem mul_lastTriple_comm_of_artinian [IsArtinianRing R] : γ a * (Q.map f).lastTriple S a' = γ a' * (Q.map f).lastTriple S a := by
  let _ := f.toAlgebra
  obtain ⟨M, eM, -, a1, a2, a3⟩ := exists_arrows h z σ.deep (Q := Q.map f) rfl fun w m d => isUnit_quot ab.t_mem (χ_inv h z f _) (sep w m d)
  obtain ⟨B', _, _, f', k, y', _, l', ek, e'⟩ := exists_joint fam
  have fst : ((pair σ).map ψ).fst = (PlainPoints.low σ).map ψ := by rw [← pair_fst]; rfl
  have snd (g) : (((pair σ).map ψ).snd.chr (S.toCl g)).1 = ψ (PlainPoints.gl σ j.succ g⁻¹) := by rw [← pair_snd, Pt.snd, Pt.map_pull, Pt.coe_chr_map]
  have eP : ((fam.P.map (algebraMap _ (Iwasawa fam.A S.LevelClassGroup))).map k).map (ψ.comp f') = (PlainPoints.pt fam).map ψ := by rw [PlainPoints.pt, ← ek]; rfl
  have ext := tr_extend (γ := fun a : S.U₀ => (Q.map f).lastTriple S a) (ρ := fam.M.map (ψ.comp fam.f)) fam.f1 fam.l1 k (f := ψ.comp f')
  rw [RingHom.comp_assoc, ek] at ext
  refine Tr.cross ((ext (letI := (ψ.comp fam.f).toAlgebra; fam.isRep.base R)).1 ?_) tr good a a'
  refine Tr.transfer (isGalois H σ) (y := (pair σ).map ψ) (f := f) (ρ := M) (by rwa [fst]) (local_pull l ((head S (j + 1) _).coprod (S.glob j.succ)⁻¹))
    (by rw [← Pt.map_pull, e, Pt.map_pull, pair]) (h.trunc z) ?_ (fun g => ?_) l' (by rw [← e']; rfl) ((fam.pt.map (algebraMap _ (Iwasawa fam.A S.LevelClassGroup))).map k)
    (by rw [eP, fst]; exact above_near fam H ψ c.seed.eis_le) (fun g => by rw [eP, snd, M_map]) ⟨_, _, _, _, _, a1, a2, a3, fun _ => rfl⟩
  · have := InitialPoints₂.above_trunc (b := b) ab ((congrArg f z).trans f.map_zero) fun v => EisensteinLadder.Lo.uni_map (h.uni v) f
    rw [Sh.head_trunc, GPt.trunc_map] at this
    rw [fst]; exact this
  rw [eM, snd, ← GPt.trunc_map, GPt.quot, GPt.χ_map, above_last fam.hypU h z ab, Pt.chr_pull,
    show head S _ (n + 2) (S.glob (.last (j + 1)) _) = _ from Sh.head_emb (by omega) _ _]; rfl

theorem cross [IsNoetherianRing R] : γ a * (Q.map f).lastTriple S a' = γ a' * (Q.map f).lastTriple S a := by
  refine sub_eq_zero.1 <| mem_of_forall_artinianLocal_mem_map (I := ⊥) fun C _ _ _ q _ => ?_
  have k (a) : q ((Q.map f).lastTriple S a) = (Q.map (q.comp f)).lastTriple S a := (map_sum ..).trans <| Finset.sum_congr rfl fun v _ =>
    (ϑ_map _ q (fun w => isUnit_quot ab.t_mem (χ_inv h z f _) (sep _ v.2 (InitialPoints₂.deep_of_mem σ.deep v.2 w))) _).symm
  rw [Ideal.map_bot, Ideal.mem_bot, map_sub, sub_eq_zero, map_mul, map_mul, k, k]
  rw [← maximalIdeal_comap q] at good
  rw [← Pt.centre_map _ q] at c
  exact mul_lastTriple_comm_of_artinian H (tr.map q) good c l (f := q.comp f) (congrArg (Pt.map · q) e) h z (above_local ab q)
    (fun w m d i k ne => by simpa [GPt.χ] using (sep w m d ne).map q) a a'

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
