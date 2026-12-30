import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Pushforward
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Standard
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Partition
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.AutomorphicLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Fr IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {W O Q k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing O] [IsCoef p O] [CommRing Q]
  [Field k] {𝔣 : RankInduction₂.Frame W n S} (ν : Purity₃.NumberedSplittingAlgebra 𝔣) {𝔭 𝔷 : Ideal (𝒰 (OO W) D.K n)}

open CategoryTheory
variable {W₀ : Type} [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] {𝒪 : OrdTh D.E W₀} {𝔫 : Sh.Num D.K}
seal Sh.Num.cx Sh.Num.op Sh.Num.sharp Sh.Num.ordWild

theorem indep_mod {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] {m} {a : A} {r : Fin m → A} (h : RegularLocalRings.Indep (Fin.cons a r : Fin (m + 1) → A))
    (ρ : B →+* A ⧸ Ideal.span {a}) {s : Fin m → B} (e : ∀ i, ρ (s i) = Ideal.Quotient.mk _ (r i)) (su : Surjective ρ) : RegularLocalRings.Indep s := by
  have : Nontrivial (A ⧸ Ideal.span {a}) := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top (h.mem 0))
  have sq := Ideal.Quotient.mk_surjective (I := .span {a})
  have := IsLocalRing.of_surjective' _ sq
  have := IsLocalHom.of_surjective _ sq
  have := IsLocalHom.of_surjective _ su
  refine indep_of_map ρ ⟨fun i => (e i ▸ map_nonunit (Ideal.Quotient.mk (.span {a})) (r i) (h.mem i.succ) :), sq.comp_left.forall.2 fun c k i => ?_⟩
  simp only [Function.comp_apply, e, ← map_mul, ← map_sum] at k
  rw [← map_maximalIdeal_of_surjective _ sq, ← Ideal.map_pow, Ideal.mem_quotient_iff_mem_sup, sup_comm, Ideal.mem_span_singleton_sup] at k
  obtain ⟨d, b, m, k⟩ := k
  exact map_nonunit (Ideal.Quotient.mk (.span {a})) (c i) (h.indep (Fin.cons (-d) c) (by simpa [Fin.sum_univ_succ, ← k]) i.succ)

variable (n 𝒪) in
def mass (large : S.Large) (a : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup) : S.𝔸 (OO W₀) (n + 1) := (Iwasawa.proj a.1 (PerfectComplexOperators.eisMeas n 𝒪.real.imports large)).coeff a.2

theorem coeff_map {A : Type} [CommRing A] (f : A →+* Q) (μ : Iwasawa A S.LevelClassGroup) (U q) : (Iwasawa.proj U (Iwasawa.mapCoeff _ f μ)).coeff q = f ((Iwasawa.proj U μ).coeff q) := by
  first | rfl | simp

theorem coset_eq (a : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup) : (fun h : S.LevelClassGroup => if h / a.2 ∈ a.1 then (1 : Q) else 0) = PerfectComplexOperators.cell Q (a.2 : S.LevelClassGroup ⧸ a.1.toSubgroup) := by
  ext; simp [PerfectComplexOperators.cell, QuotientGroup.eq_iff_div_mem]

theorem map_eq_mul_of_has (s : 𝒰 (OO W) D.K n →+* k) (line : 𝔣.IsLine 𝔫 (RankInduction₂.hecke (RingHom.ker s))) {θ} (h : 𝔣.Has (𝔣.ord 𝔫) (s.comp (data (OO W) D.K n).toRingHom) θ) {T a b}
    (th : 𝔣.ThU (RingHom.ker s) T a b) : s a = s b * θ T := by
  have := line.prime
  obtain ⟨φ, hφ⟩ : ∃ φ : _ →+* k, ∀ a, φ (RankInduction₂.gen (RankInduction₂.hecke (RingHom.ker s)) a) = s (data _ _ n a) := exists_frac (s.comp (data (OO W) D.K n).toRingHom) fun _ => .rfl
  rw [show s.comp _ = φ.comp (RankInduction₂.gen _) from (RingHom.ext hφ).symm] at h
  obtain ⟨a', b', nb, e⟩ := den_gen _ (𝔣.theta (RankInduction₂.hecke (RingHom.ker s)) T)
  have k₁ := congrArg φ e
  have k₂ : s _ = 0 := th a' b' e
  simp only [φ.map_mul, s.map_mul, s.map_sub, hφ] at k₁ k₂
  rw [line.unique φ h, Function.comp_apply]
  exact mul_left_cancel₀ (a := s (data _ _ n b')) nb (by linear_combination k₂ - s b * k₁)

variable {ν} [Algebra W₀ ν.Λ] [IsScalarTower W₀ W ν.Λ] [∀ j, Module.Finite W₀ (TruncatedStageRing ν.Λ j)] {δ : ArtinAllFields.Pt (OO W₀) (S.Tor (n + 1)) (OO ν.Λ)} (dp : S.IsDeep) (large : S.Large)
  (un : ν.y.st.Under (Sh.lim _) δ) (hδ : ∀ i a, δ (Iwasawa.of _ (S.emb i a)) = Fr.const _ (ν.y.δ i a).1) {z : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → 𝔣.Ops 𝔫}
  (hz : ∀ a, IsKatz 𝔣 𝒪 a (z a)) {φ : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → 𝒰 (OO W) D.K n} (ser : ∀ a, IsSer δ (mass n 𝒪 large a) (φ a)) (ap : Apart S 𝔷)
include dp un hδ hz ser ap

set_option maxHeartbeats 800000 in
theorem nonempty_stalk (c : ChainAt S (WeakLink S) 𝔷) : Nonempty (Stalk 𝔣 z φ 𝔷) := by
  have := c.prime
  obtain ⟨Q, _, _, _, u, _, -, rfl⟩ := exists_quot c.sol
  obtain ⟨ψ, _, nb, dg, sd⟩ := c.exists_numbers (OO W₀) large (fun _ => id) u rfl
  obtain ⟨F, -, l⟩ := exists_lies ν dp c.sol nb
  obtain ⟨K, _, _, i, inj⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (i : Q →+* K), Function.Injective i :=
    ⟨AlgebraicClosure (FractionRing Q), inferInstance, inferInstance, (algebraMap (FractionRing Q) _).comp (algebraMap _ _),
      by rw [RingHom.coe_comp]; exact (RingHom.injective _).comp (IsFractionRing.injective _ _)⟩
  have := charP_of_injective_ringHom inj p
  obtain ⟨e₀, E, -, hX, -, sub⟩ := ν.exists_discs
  obtain ⟨tf, -⟩ := ν.flat dp δ hδ
  have ov (a) : F (ν.oo a) = u (data _ _ n (𝔣.ι a)) := RingHom.congr_fun l.ov a
  have w : data _ _ n (𝔣.ι (Fr.const _ (.X 𝔣.w))) = (uS (OO W) D.K n).w :=
    (congrArg _ ((𝔣.ι_X _).trans (congrArg _ 𝔣.var_w))).trans (congrArg (·.w) (map_data (O := OO W) (F := D.K) (n := n)))
  obtain ⟨B₀, B, _, _, _, _, y, f, f', h, κ, _, _, _, st, cl, fl, hf, eq, res, ret⟩ := exists_pair (hasCoords hδ dp) tf (i.comp F)
    (by rw [RingHom.comp_apply, ov, w, show u _ = 0 from c.w, i.map_zero]) ((map_ne_zero_iff i inj).2 (l.disc dg ap)) E (k := 𝔣.w)
    (by rw [sub.off _ (by simp [𝔣.var_w]), ← hX]; rfl) ν.oo ν.finite_flat.2.2 (w₀ := Pat.ultraLimitHom 𝔣.Λ fun _ => .X 𝔣.w) rfl
  replace hf (a) : (show FrameRingQuotient 𝔣 →+* B from f') (toRw 𝔣 a) = f (ν.oo a) := hf a
  replace res (a) : κ (f a) = i (F a) := RingHom.congr_fun res a
  have hy (μ) : h (y μ) = f (δ μ) := (RingHom.congr_fun eq μ).symm
  have ce : RingHom.ker (δ.map F) = y.centre := Ideal.ext fun μ => show F (δ μ) = 0 ↔ ¬ IsUnit (y μ) by
    rw [← isUnit_map_iff h, ← isUnit_map_iff κ, hy, res, isUnit_iff_ne_zero, not_not, map_eq_zero_iff i inj]
  obtain ⟨_, r, e, -, ind, part, val⟩ := 𝔫.hasPart_weak 𝒪 (ν.isOk dp) (isLim_lim ν.Λ) (fun a => (hz a).push ν dp) large ν.numbered un (f := f)
    (by rw [NumberedRoots.disc_map, NumberedRoots.lim_const, ← isUnit_map_iff κ, res]; exact ((map_ne_zero_iff i inj).2 (l.disc dg ap)).isUnit)
    ⟨ce ▸ (sd _ (l.characters_map_eq_of_lies hδ)).1, st, cl⟩ eq (Ideal.map_le_iff_le_comap.2 fun μ m => (hy μ).trans ((congrArg f (tf m)).trans f.map_zero))
  replace ind : RegularLocalRings.Indep (h ∘ r) := by
    obtain ⟨ρ, k⟩ := ret _ ((Ideal.Quotient.mk (.span {↑p})).comp (Ideal.Quotient.mk ((tors (OO W₀) _).map y))) ((map_natCast _ p).symm.trans (Ideal.Quotient.mk_singleton_self _))
      fun μ m => congrArg (Ideal.Quotient.mk _) (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem y m))
    exact indep_mod ind ρ (fun _ => RingHom.congr_fun k _) (by rintro ⟨⟨a⟩⟩; exact ⟨_, RingHom.congr_fun k a⟩)
  have := ind.quotient
  refine ⟨B, K, f', fl, κ, i.comp u, RingHom.ker_comp_of_injective _ inj, fun a => (congrArg κ (hf a)).trans (by rw [res, ov]; rfl), _, ind.isRegular,
    (Ideal.Quotient.isDomain_iff_prime _).1 (RegularLocalRings.isDomain _), e, ne_zero_of_eq_one ?_, fun 𝔭 _ sol int C _ _ γ up units x hx => ?_⟩
  · have := congrArg (ResidueField.lift κ) val
    have s (a) := ser a l dg
    unfold mass at s
    simpa only [ResidueField.lift_residue_apply, map_finsuppSum, map_mul, map_list_prod, List.map_map, Function.comp_def, coeff_map, res, s, map_one, RingHom.comp_apply] using this
  · refine part_frame ν dp part γ up (interior_of ν sol int ((residue C).comp (γ.comp f)) (fun a z => by_contra fun m => ?_) (RingHom.comp_assoc ..).symm)
      fun a => (RingHom.congr_fun hx a).trans (congrArg γ (hf _))
    exact (residue_ne_zero_iff_isUnit _).2 (units a m) ((congrArg (fun b => residue C (γ b)) (hf a)).trans z)

set_option maxHeartbeats 800000 in
theorem theta_seed (c : ChainAt S S.IsLink 𝔷) (span : ∃ c ∉ 𝔷, ∀ m, c • m ∈ Submodule.span (𝒰 (OO W) D.K n) (Set.range fun g => ((uS (OO W) D.K n).x g).y))
    (Y) (w : Purity₃.Btw (Cond.all (OO W) n {} S) Y 𝔷) (int : Purity₃.Interior S (RankInduction₂.hecke Y)) (line : 𝔣.IsLine 𝔫 (RankInduction₂.hecke Y)) (l a b) (th : 𝔣.ThU Y (z l) a b) : a - b * φ l ∈ 𝔷 := by
  obtain ⟨R, k, _, _, _, s, f, g, rfl, rfl, ov, disc, hon, res, hk⟩ := exists_on hδ large c ap dp 𝒪.real.partI (𝒪.partIII D.f1 dp large n).fills w span
  have := w.prime
  obtain ⟨tf, -⟩ := ν.flat dp δ hδ
  obtain ⟨r, e, v, _, sp, -, -, part, su, -, -, -, hv, -, -, eis, -⟩ := 𝔫.hasPart 𝒪 large (ν.isOk dp) ν.numbered (isLim_lim ν.Λ) un (f := f) hon.1.seed
    (fun μ m => (congrArg f (tf m)).trans f.map_zero) (by rwa [NumberedRoots.disc_map, NumberedRoots.lim_const])
  replace ov (a) : g.comp f (ν.oo a) = (g.comp s).comp (data (OO W) D.K n).toRingHom (𝔣.ι a) := congrArg g (RingHom.congr_fun ov a)
  obtain ⟨θ, has, val⟩ := has_of_part ν dp part su g (fun i => (congrArg g ((sp.trans hon.2).le (Ideal.subset_span ⟨i, rfl⟩))).trans g.map_zero)
    (fun z => line.char ((map_natCast ((g.comp s).comp (data (OO W) D.K n).toRingHom) p).trans z))
    (interior_of ν (le_sup_left.trans w.ge) int ((residue k).comp (g.comp f)) (fun a z => (ov a).symm.trans ((map_eq_zero (residue k)).1 z)) (RingHom.comp_assoc ..).symm) _ ov
    fun u m i => ⟨_, ⟨rfl, .inr (.inl ⟨_, m, i, rfl⟩)⟩, congrArg g ((sub_eq_zero.1 (hon.2.le (hv _ m i))).trans (hk u m i))⟩
  obtain ⟨la, apx, ae⟩ := (hz l).push ν dp
  rw [coset_eq] at apx
  have k₁ := map_eq_mul_of_has _ line has th
  rw [val _ _ _ ⟨rfl, .inl (Submonoid.subset_closure ⟨_, la, PerfectComplexOperators.letter_cell _, apx, rfl⟩)⟩ ae] at k₁
  have k₂ := eis _ la (PerfectComplexOperators.letter_cell _) apx
  rw [PerfectComplexOperators.integ_cell, coeff_map, ← mass, res _ _ (ser l)] at k₂
  rw [Ideal.mem_comap, ← residue_eq_zero_iff, s.map_sub, s.map_mul, (residue R).map_sub, (residue R).map_mul, ← k₂, ← (residue R).map_mul, ← (residue R).map_sub, residue_eq_zero_iff]
  exact le_maximalIdeal (RingHom.ker_ne_top g) ((RingHom.sub_mem_ker_iff g).2 (k₁.trans (g.map_mul ..).symm))

end ArtinAllFields.EF.Sh.AutomorphicLocus
